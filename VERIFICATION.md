# Checking the proofs

If you want to check the drop from sixteen to twelve, start with [`shi_staircase`](Witness.lean). It counts the thresholds strictly to the right of the cut. The word “strictly” decides what happens at contact. [Step 4](#4-a-rational-example-and-a-one-parameter-family) lists the statements for that example.

For the upper bound of sixteen, the key distinction is between counting the copies and bounding the number of original cycles. The first step works for any quadratic field, before we use Gerko’s theorem. The second uses his bound of four.

For the two ways of getting twelve and the full list of seven groupings, see [step 5](#5-seven-groupings-in-a-single-family).

## Which claims have been checked?

| Claim | Current evidence | Remaining work |
| --- | --- | --- |
| Quadratic sharp bound, attainment, distribution | Upstream [Solution.lean](https://github.com/agerko1729/hilbert-16-quadratic/blob/01071278ca1967fa0933a0a9ba58d9a193069f71/Solution.lean), theorem `QuadraticODE.Palomar.bound` | Independent review of the upstream statement |
| Allowed monomials, reversibility, time scaling and divergence | Lean exponent correspondence and support. SymPy polynomial identities in 12 free coefficients and two offsets | Lift parity to the polynomial identity and normalize coordinates |
| Axis avoidance | [Lean proof of axisAvoidance](Axis.lean) | Extend from the square family to arbitrary reversing lines |
| Angle obstruction | Written proof, §2 | Formalize reflection action, degree, Hamiltonian case and flux argument |
| Quadrant correspondence | [Lean proof of branchTransfer](Transfer.lean) with strong isolation | Independent audit of the statement |
| Sharp bound and attainment in square coordinates | [Unconditional theorem sharp_square_bound](ReversibleQuintics.lean) and [fresh replay](https://github.com/Autio/reversible-quintics/actions/runs/51319683149) | Independent audit of scope |
| Seven groupings by enclosed equilibrium | [Proof of the upper restriction, all seven realizations and the paired intervals](Nests.lean) | The statement concerns the square construction. The reduction from arbitrary axes remains on paper. |
| Explicit example | [Lean proof of example16_eq and example16_count](Witness.lean) including the four enclosures | Independent comparison with the printed field |
| One varying offset | [Lean proof of shi_staircase, shi_intervals and square_spectrum](Witness.lean) | The four numerical thresholds are unspecified |

[The Python script](scripts/check.py) takes the bounds on the coordinates as inputs and checks that the chosen shifts leave enough room. It also compares two ways of writing the same polynomial. To see where the coordinate bounds themselves come from, read [Witness.lean](Witness.lean). Counting the circles drawn by the interactive page only tests the diagram.

## Running the checks

### 1. Exponents and pattern arithmetic

From the repository root with elan installed, run

```sh
lean --trust=0 -DwarningAsError=true FiniteCases.lean
```

[Lean 4.35.0 checked all seven results](https://github.com/Autio/reversible-quintics/actions/runs/51312299162/job/158514340468). The axiom reports list only `propext`, `Classical.choice` and `Quot.sound` or no axioms at all. In `seven_patterns` we assume bounds on two nest sizes and the rule that four cycles split as 3 + 1. In `sweep_iff`, A denotes a member of the triple and B the separate cycle. Reading BAAA or AAAB one letter at a time gives seven different pictures in all. Showing that the actual curves occur in those orders is a geometric question.

### 2. Analytic transfer and exact count

```sh
lake update
lake exe cache get
lake build +Transfer
lake env lean --trust=0 Transfer.lean
```

[The analytic verification run](https://github.com/Autio/reversible-quintics/actions/runs/51319125130) checks both analytic lemmas and the count. The axiom reports for the following declarations contain only `propext`, `Classical.choice` and `Quot.sound`. In the namespace `ReversibleQuintics` the relevant types are

```lean
axisAvoidance : AxisAvoidance
branchTransfer : BranchTransfer
exact_count (a : Point) (v : VF) (hv : quadratic v) :
  (cycles (pull a v)).encard = 4 * (visible a v).encard
sharp_from_quadratic (bound : QuadraticODE.Claim) : SharpSquareBound
```

[SquareReduction.lean](SquareReduction.lean) defines the propositions and proves the abstract counting step. [Transfer.lean](Transfer.lean) supplies the two analytic arguments. The count theorem uses no numerical upper bound. The sharpness theorem uses the quadratic bound and attainment in `QuadraticODE.Claim`.

Why is [LocalIsolation.lean](LocalIsolation.lean) needed? A second closed curve could pass near the cycle and then leave the quadrant. Its preimage under the continuous signed square root is closed. Inside the open box this set locally follows the quadratic flow by uniqueness and a change of time. The [local isolation lemma](LocalIsolation.lean) forces it to meet the original quadratic cycle. Lifting the common point and applying uniqueness upstairs identifies the competing curve with the given one. This argument uses Gerko’s return sections and strict return monotonicity.

### 3. The sharp upper bound

With enough disk space for Mathlib and the upstream development, run

```sh
lake update
lake exe cache get
lake build ReversibleQuintics
lake env lean --trust=0 ReversibleQuintics.lean
lake env leanchecker --fresh ReversibleQuintics
```

The dependency is Gerko's commit `01071278ca1967fa0933a0a9ba58d9a193069f71`. Its Lake file pins Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The wrapper imports `Solution` for the upstream proof. The smaller build imports `FourCycles.Statement` for the definitions.

[The full run on 23 December 2026](https://github.com/Autio/reversible-quintics/actions/runs/51319683149) built the pinned proof, checked the wrapper with `--trust=0` and passed `leanchecker --fresh`. The wrapper supplies `Palomar.bound` to `sharp_from_quadratic`, producing

```lean
ReversibleQuintics.sharp_square_bound : ReversibleQuintics.SharpSquareBound
```

The [recorded axiom report](checks/lean.txt) lists only `propext`, `Classical.choice` and `Quot.sound`. The result includes existence of a field attaining sixteen. For the stronger statement about enclosed equilibria, see step 5.

### 4. A rational example and a one-parameter family

After the build in step 3 run

```sh
lake env lean --trust=0 Witness.lean
```

The [v0.2.0 run](https://github.com/Autio/reversible-quintics/actions/runs/51336394634) checks the example against Gerko’s full proof. The repository also contains [selected output](checks/witness.txt) and [a list of proofs adapted from Gerko’s files](THIRD_PARTY.md).

| Theorem | Scope |
| --- | --- |
| `example16_eq` | The formula in the note, including the sign and exponent of the perturbation |
| `shi_decomposition` | Three small cycles and one separated by the polygon bound, with no others |
| `example16_count` | Sixteen isolated cycles for the exact field on page 4 |
| `left_injective` | Distinct minima of the first coordinate on the four cycles |
| `shi_staircase` | A set of four real thresholds. For every real cut, the count is four times the number of thresholds strictly above it |
| `shi_four_interval` | Four cycles on the entire closed interval from 1/100 through 2/100 |
| `shi_intervals` | Every total persists on a closed interval with distinct rational endpoints |
| `square_spectrum` | Every count in the square family occurs at some rational offset of the same field |

The proof gives rational endpoints for each count by showing that suitable numbers exist. It doesn’t calculate all of them. The interval $[1/100,2/100]$ for four cycles is one we can write down. Only the horizontal shift varies, so the proof says nothing about changing the coefficients independently.

### 5. Seven groupings in a single family

After step 3 run these commands from the repository root. The first writes the checked module that the second imports.

```sh
lake env lean --trust=0 -o .lake/build/lib/lean/Witness.olean Witness.lean
lake env lean --trust=0 Nests.lean
```

[Check the run](https://github.com/Autio/reversible-quintics/actions/runs/51348545685) · [Axiom reports](checks/nests.txt) · [Read the argument](NOTE.md#both-kinds-of-twelve-with-a-single-parameter)

| Statement | What to look for |
| --- | --- |
| `fourth_dips`, `high_cut`, `low_cut` | A downward ray from the separate equilibrium reaches far enough below the three small cycles to separate them by a horizontal line. |
| `paired_sweep` | At the two parameter values the selected sets differ by exactly the same fourth curve. This persists on intervals with rational endpoints. |
| `branch_nest_iff`, `mark_lift` | A whole-plane homeomorphism extends each signed inverse branch. The proof uses bounded connected components and checks uniqueness of the enclosed equilibrium. |
| `paired_profiles`, `explicit_pair` | Both ways of getting twelve occur. There is also a concrete pair giving twelve and sixteen. |
| `square_profiles` | Every quadratic field and both offsets are allowed. Each quadrant splits into at most two groups of sizes at most three and one, sorted by size. |
| `all_seven`, `universal_sweep` | Every allowed grouping occurs on an interval in the same polynomial family. |

In `profile`, two cycles belong together when they enclose the same equilibrium. The theorem says nothing about stability or the paths of separatrices. It also leaves the passage from two arbitrary reflecting lines to this coordinate system outside Lean.

## Where a second reading would help

* Check the coordinate order against `FourCycles/Shi.lean` and `FourCycles/FourLower.lean`. Shi’s $y$ comes first. The sign of the tiny perturbation matters too.
* In [§3 of the note](NOTE.md#3-exact-reduction-to-a-quadratic-field), check the case where a nearby periodic orbit leaves the quadrant. The definition of isolation rules out even a single visit to a sufficiently small neighborhood.
* Compare the two cuts in §4. In one direction the separate loop enters first. In the other direction it comes last. Both arguments rely on strict containment.

[Corrections and earlier references](https://github.com/Autio/reversible-quintics/issues/1) are welcome.

## Data

In `checks/coefficients.json` each record gives exponents of x and y and a signed rational coefficient as a string. Missing monomials have zero coefficient. Use exact rational arithmetic when parsing. The code was tested on Python 3.9.6 with SymPy 1.14.0.
