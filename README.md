# Sixteen limit cycles in reversible quintics

Take a differential equation with sixteen isolated closed orbits. Change one number until some of them disappear. How many are left after the first drop?

For the equation here, the answer is **twelve**. The orbits come in groups of four, one copy in each quadrant. That explains why we lose at least four. It takes a little more work to see why we can’t lose eight at once.

[Move the line in the diagram](https://autio.github.io/ai-science/reversible-quintics/#cut). Start with it all the way to the left. Each time it touches a new loop, the count falls by four, from 16 to 12 to 8 to 4 to 0. Every count lasts for a whole interval.

[![The count falls by four at each of four distinct thresholds. The lower count applies at contact.](figures/counts.png)](https://autio.github.io/ai-science/reversible-quintics/#cut)

The orange dots show what happens at contact. We know the order of the four drops. We don’t know their exact positions, so the spacing in the picture is arbitrary.

## Where the four copies come from

Start with a quadratic system $\dot u=P(u,v)$, $\dot v=Q(u,v)$ that has four limit cycles. A limit cycle is a nonconstant closed orbit with a neighborhood that no other closed orbit enters. We count the curve once, whichever way it runs.

Here’s how to turn that quadratic system into a quintic one.

```math
u=x^2+c,\qquad v=y^2-20{,}000{,}001,\qquad
\dot x=yP(u,v),\qquad \dot y=xQ(u,v).
```

Why that enormous number? It puts the lower boundary below all four curves in [Gerko’s version of Shi’s example](NOTE.md#an-explicit-rational-quintic-with-sixteen-limit-cycles). That leaves just the vertical line $u=c$ to worry about.

For a loop entirely to the right of that line, we can take either sign of each square root. The four choices give four isolated closed orbits, one in each quadrant. At contact one of the roots vanishes. A periodic orbit that meets a reversing axis has other periodic orbits arbitrarily close to it, so it can’t count as a limit cycle.

## Could two loops go at once?

They’d have to have the same leftmost coordinate. At the left tip of each loop the horizontal velocity is zero. Call the two tips $(u,v)$ and $(u,w)$. For this particular equation, subtracting the two velocities gives

```math
0=P(u,v)-P(u,w)=(v-w)(1+v+w-bu).
```

Three loops lie in the square $|u|,|v|<0.01$. Since $24<b\le 25$, the second factor is positive there. So $v=w$. The two tips would be the very same point, and two different orbits can’t pass through the same point. The fourth loop sits well to the right of the other three.

That’s the short argument on [page 5 of the paper](https://autio.github.io/ai-science/reversible-quintics/paper.pdf#page=5). For two concrete checks, $c=-1$ gives sixteen cycles, and every $c$ from $0.01$ through $0.02$ gives four.

## The bound of sixteen

Sixteen is the maximum for the whole family obtained by squaring and shifting the coordinates of a quadratic field. [Alex Gerko’s theorem](https://github.com/agerko1729/hilbert-16-quadratic/tree/01071278ca1967fa0933a0a9ba58d9a193069f71) gives the upper bound of four for the quadratic field. The [counting proof](Transfer.lean) explains why the four copies account for every limit cycle. The bound of sixteen is specific to this construction. General quintic systems can have more.

There’s a second question about how the loops sit inside one another. Try switching between `3` and `2+1` in the [diagram](https://autio.github.io/ai-science/reversible-quintics/). Both give twelve cycles. In one picture all three loops in a quadrant go around the same point. In the other, one sits off to the side.

![Seven proposed arrangements of limit cycles in four quadrants](figures/atlas.svg)

The [research note](NOTE.md) argues that these seven pictures exhaust the possibilities for planar polynomial fields of degree at most five with two reversing reflections. Lean checks the counts for the square construction. The argument about the angle between arbitrary reflecting lines and the geometry of the seven pictures are still on paper.

## Where to find each proof

| Question | Lean files |
| --- | --- |
| Why a crossing orbit can’t be isolated | [Axis.lean](Axis.lean) |
| What happens to time in each quadrant | [Clock.lean](Clock.lean) and [Branches.lean](Branches.lean) |
| Why a nearby orbit can’t spoil isolation by leaving the quadrant | [LocalIsolation.lean](LocalIsolation.lean) and [Transfer.lean](Transfer.lean) |
| Why sixteen is the best possible bound | [SquareReduction.lean](SquareReduction.lean) and [ReversibleQuintics.lean](ReversibleQuintics.lean) |
| The exact example and the four distinct transitions | [Witness.lean](Witness.lean), especially `left_injective`, `shi_staircase` and `shi_intervals` |
| The arithmetic behind the seven pictures | [FiniteCases.lean](FiniteCases.lean) |

The [verification guide](VERIFICATION.md) gives the build commands and the assumptions behind each result. GitHub has the [full replay of the bound](https://github.com/Autio/reversible-quintics/actions/runs/51319683149) and the [check of the example in v0.2.0](https://github.com/Autio/reversible-quintics/actions/runs/51336394634).

To check the algebra and regenerate the nesting diagram, use Python 3.9 or later in a virtual environment.

```sh
python3 -m pip install -r requirements.txt
python3 scripts/atlas.py
python3 scripts/check.py
```

The [coefficients](checks/coefficients.json) are exact fractions. A perturbation in the quadratic field is only $10^{-336}$ in magnitude. Rounding it to zero changes the system. You can compare the output with [the recorded checks](checks/results.txt).

## Earlier work

Christopher and Lloyd used the four-copy construction in 1995. We’d particularly like to know of an earlier paper that follows the count as the line moves, including the instant it touches each loop. [These are the references we found](NOTE.md#attribution-and-scope). A page number or a link in [issue #1](https://github.com/Autio/reversible-quintics/issues/1) would help.

This is a [research draft](paper.pdf), dated 23 December 2026. Petri Mikael Autio directed the project. OpenAI Codex developed the argument, wrote the Lean proofs and prepared the text. [Gerko’s contribution and the proofs adapted here](THIRD_PARTY.md) are credited separately.

## License

The original work in this repository is available under the [MIT + NO CLAUDE License (MITNC-1.0)](LICENSE). It permits commercial use and excludes Anthropic and the other parties defined in section 2. Alex Gerko’s upstream material retains its [0BSD license](THIRD_PARTY.md).
