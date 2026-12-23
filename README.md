# Sixteen limit cycles in reversible quintics

**Research draft · v0.1 · 23 December 2026**

[![Exact polynomial and pattern checks](https://github.com/Autio/reversible-quintics/actions/workflows/checks.yml/badge.svg?branch=main)](https://github.com/Autio/reversible-quintics/actions/workflows/checks.yml) [![Conditional reduction](https://github.com/Autio/reversible-quintics/actions/workflows/reduction.yml/badge.svg?branch=main)](https://github.com/Autio/reversible-quintics/actions/workflows/reduction.yml)

[Interactive atlas](https://autio.github.io/ai-science/reversible-quintics/) · [Four-page paper](paper.pdf) · [Proof and sources](NOTE.md) · [Lean arithmetic](FiniteCases.lean) · [Square reduction](SquareReduction.lean) · [Verification status](VERIFICATION.md) · [Rational coefficients](checks/coefficients.json)

When can an isolated periodic orbit coexist with two different line reflections that reverse time? We propose a sharp answer for real planar polynomial fields of degree at most five. If a limit cycle exists, the two axes must be perpendicular. The possible totals are **0, 4, 8, 12 and 16**. At the maximum every quadrant has three cycles nested around one equilibrium and a separate cycle around another. The full classification awaits independent review and formal verification.

![Seven possible arrangements, from no cycles to four copies of a triple nest and one separate cycle](figures/atlas.svg)

For **twelve cycles**, try switching between `3` and `2+1` in the [atlas](https://autio.github.io/ai-science/reversible-quintics/). In both cases each quadrant contains three closed curves. In the first they all surround the same point. In the second one sits apart from the other two. This is why the five totals correspond to seven arrangements.

## What is new here?

[Alex Gerko's quadratic theorem](https://github.com/agerko1729/hilbert-16-quadratic/tree/01071278ca1967fa0933a0a9ba58d9a193069f71) supplies the bound of four, attainment and the three-plus-one equality case. The four-copy construction goes back to Christopher and Lloyd. Our proposed result combines those ingredients with an obstruction for nonperpendicular axes, an upper bound covering all orbits and a construction of every nesting pattern from one quadratic example. See the [prior work and references](NOTE.md#attribution-and-scope). Independent review and priority remain open.

With perpendicular axes, the equations reduce by parity to

$$
\dot x=yP(x^2,y^2),\qquad \dot y=xQ(x^2,y^2),\qquad \deg P,\deg Q\le2.
$$

Squaring both coordinates gives the same quadratic flow in each quadrant, with a change of time. A periodic orbit crossing a reversing axis belongs to a family, so cannot contribute an isolated cycle. The [explicit example](NOTE.md#an-explicit-rational-quintic-with-sixteen-limit-cycles) uses a translated version of Gerko's rational field. This bound applies only to the stated symmetry class.

## Reproduce the exact calculations

Use Python 3.9 or later in a fresh virtual environment.

```sh
python3 -m pip install -r requirements.txt
python3 scripts/atlas.py
python3 scripts/check.py
```

[Recorded output](checks/results.txt) covers the polynomial identities, all 12 allowed coefficients, the stored rational quintic, enclosure margins and the finite pattern table. The diagrams encode containment. No numerical integration or floating-point threshold is used.

## What Lean checks

**[FiniteCases.lean](FiniteCases.lean)** runs with Lean 4.35.0 and its standard library alone. It proves the exponent correspondence in every odd degree, lists the six admissible monomials of the first quintic component and checks that the two cut orders give exactly seven distinct patterns and five totals under the stated arithmetic restrictions. [View the successful run](https://github.com/Autio/reversible-quintics/actions/runs/51312299162).

```sh
lean --trust=0 FiniteCases.lean
```

**[SquareReduction.lean](SquareReduction.lean)** uses the [upstream statement](https://github.com/agerko1729/hilbert-16-quadratic/blob/01071278ca1967fa0933a0a9ba58d9a193069f71/FourCycles/Statement.lean). The count theorem takes two analytic hypotheses. `AxisAvoidance` says an isolated cycle lies in an open quadrant. `BranchTransfer` says the squaring map preserves isolation in both directions. Given these and Gerko’s quadratic claim, [Lean checked the deduction](https://github.com/Autio/reversible-quintics/actions/runs/51313205232) of the bound and attainment in square coordinates in `sharp_of_claim`.

**[ReversibleQuintics.lean](ReversibleQuintics.lean)** connects the reduction to Gerko’s proof. The two analytic hypotheses remain open. The angle obstruction and the geometry of the cuts are written arguments. See the [verification guide](VERIFICATION.md) for what each run establishes.

## Review requested

[Open a review issue](https://github.com/Autio/reversible-quintics/issues/new) with a counterexample, prior reference or proof correction. Please identify the exact line of argument and state what would change. Two particularly useful checks are

1. Does the [axis-crossing argument](NOTE.md#1-a-limit-cycle-avoids-every-reversing-axis) cover a nonhyperbolic closed orbit?
2. Can a different periodic orbit meet a neighborhood of a lifted cycle while leaving its quadrant? The [return-map argument](NOTE.md#3-exact-reduction-to-a-quadratic-field) addresses this stronger notion of isolation.

Lean contributions can target either hypothesis in `SquareReduction.lean`. Use the original definition of `QuadraticODE.cycles`, keep the theorem statement intact and include the axiom report for the new lemma.

OpenAI Codex developed the argument and prepared the materials under human direction. The cited authors have not been asked to endorse this draft.
