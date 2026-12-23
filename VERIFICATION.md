# Proof obligations and reproducibility

## Evidence by claim

| Claim | Current evidence | Remaining work |
| --- | --- | --- |
| Quadratic sharp bound, attainment, distribution | Upstream [Solution.lean](https://github.com/agerko1729/hilbert-16-quadratic/blob/01071278ca1967fa0933a0a9ba58d9a193069f71/Solution.lean), theorem `QuadraticODE.Palomar.bound` | Replay against the pinned source in a fresh build |
| Allowed monomials, reversibility, time scaling and divergence | Lean exponent correspondence and support. SymPy polynomial identities in 12 free coefficients and two offsets | Lift parity to the polynomial identity and normalize coordinates |
| Axis avoidance | Written proof, §1 of the note | Prove `AxisAvoidance` without hypotheses on the cycles |
| Angle obstruction | Written proof, §2 | Formalize reflection action, degree, Hamiltonian case and flux argument |
| Quadrant correspondence | Written proof, §3 | Prove `BranchTransfer` with the upstream strong isolation definition |
| Sharp bound and attainment in square coordinates | Conditional implication `sharp_of_claim` in [SquareReduction.lean](SquareReduction.lean) | Supply both analytic proofs and audit the full import of the upstream proof |
| Seven patterns | Written proof in §4 and [Lean proof of the prefix arithmetic](FiniteCases.lean) | Formalize separation, strict nesting and the geometry of both cuts |
| Explicit example | Enclosures traced to upstream lemmas, exact checks of coordinate margins, signs, powers, and expanded coefficients | Extract all four enclosures into Lean and prove the count for `example16` |

The exact script checks the consequences of the quoted enclosure bounds. It does not derive those bounds or integrate trajectories. The script compares a direct formula with a separate transcription of the upstream tuple. Both transcriptions need human review. The count of circles in the schematic is a consistency check only.

## Three levels of Lean verification

### 1. Exponents and pattern arithmetic

From the repository root with elan installed, run

```sh
lean --trust=0 -DwarningAsError=true FiniteCases.lean
```

[Lean 4.35.0 checked all seven results](https://github.com/Autio/reversible-quintics/actions/runs/51312299162/job/158514340468). The axiom reports list only `propext`, `Classical.choice` and `Quot.sound` or no axioms at all. The input to `seven_patterns` consists of inequalities on two sorted nest sizes, plus the 3 + 1 equality rule. The input to `sweep_iff` describes prefixes of BAAA and AAAB. Both the restrictions and the existence of these geometric cuts require separate proofs for actual periodic orbits.

### 2. Square reduction against the quadratic statement

```sh
lake update
lake exe cache get
lake build +FourCycles.Statement
lake env lean --trust=0 SquareReduction.lean
```

This path imports the exact definitions of `cycles` and `Claim` without building the proof of the quadratic theorem. [The checked run](https://github.com/Autio/reversible-quintics/actions/runs/51313205232/job/158517433180) reports only the three standard axioms for `projection`, `count` and `sharp_of_claim`. Its final statement explicitly displays the three arguments.

```lean
ReversibleQuintics.sharp_of_claim (bound : QuadraticODE.Claim)
    (avoid : ReversibleQuintics.AxisAvoidance)
    (transfer : ReversibleQuintics.BranchTransfer) : ReversibleQuintics.SharpSquareBound
```

The square projection identity and the compactness of each periodic orbit require none of those arguments. The count formula uses the two analytic assumptions. The sharp upper bound and attainment also use the quadratic claim.

### 3. Full upstream proof and wrapper

With enough disk space for Mathlib and the upstream development, run

```sh
lake update
lake exe cache get
lake build ReversibleQuintics
lake env lean --trust=0 ReversibleQuintics.lean
lake env leanchecker --fresh ReversibleQuintics
```

The dependency is Gerko's commit `01071278ca1967fa0933a0a9ba58d9a193069f71`. Its Lake file pins Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The wrapper imports `Solution` for the upstream proof. The smaller build imports `FourCycles.Statement` for the definitions. Retain the first successful manifest and build log with the release.

Check the full theorem type as well as the axiom report. Even if the only reported axioms are `propext`, `Classical.choice` and `Quot.sound`, the wrapper theorem still takes two arguments. A green build would certify that implication alone. The separate Lean workflow is manual because of the size of the upstream proof. A full replay of the wrapper with the entire upstream proof has yet to be verified.

## Review priorities

1. Check that the axis argument excludes all isolated crossing orbits, including a nonhyperbolic one.
2. Check both directions of isolation transfer. A periodic orbit meeting a nearby open set need not stay in one branch. Use a short transversal as in the note. Gerko's `FourCycles/CycleIsolation.lean` handles quadratic fields specifically.
3. Check that cutting away an outer disk keeps every selected inner disk and never creates an isolated crossing orbit.
4. Check the source coordinates and the wall offset against `FourCycles/Shi.lean` and `FourCycles/FourLower.lean`. A swap of coordinates or a rounded power of ten changes the example.

## Data

In `checks/coefficients.json` each record gives exponents of x and y and a signed rational coefficient as a string. Missing monomials have zero coefficient. Use exact rational arithmetic when parsing. The code was tested on Python 3.9.6 with SymPy 1.14.0.
