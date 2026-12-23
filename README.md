# Sixteen limit cycles in reversible quintics

Take a differential equation with sixteen isolated closed orbits. Slide a vertical line across the four loops in the [drawing](https://autio.github.io/ai-science/reversible-quintics/#cut). How many orbits are left after the first drop?

For the equation here, the answer is **twelve**. The orbits come in groups of four, one copy in each quadrant. That explains why we lose at least four. It takes a little more work to see why we can’t lose eight at once.

Start with the line all the way to the left. Each time it touches a new loop, the count falls by four, from 16 to 12 to 8 to 4 to 0. Every count lasts for a whole interval.

[![The count falls by four at each of four distinct thresholds. The lower count applies at contact.](figures/counts.png)](https://autio.github.io/ai-science/reversible-quintics/#cut)

The orange dots show what happens at contact. We know the order of the four drops. We don’t know their exact positions, so the spacing in the picture is arbitrary.

[What if we add a third mirror?](#what-happens-if-we-add-a-third-mirror) A new four-page note follows the question into degree six.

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

## Both kinds of twelve

[Compare the two pictures side by side](https://autio.github.io/ai-science/reversible-quintics/#paired). Moving the horizontal line as well gives us two ways to get twelve cycles with the *same* quadratic field. We can keep the three loops around the origin, or keep just two of those and add the separate loop around $(1,0)$. The following formula does both with one parameter.

```math
M=20{,}000{,}002,\qquad c(t)=t(M+t),\qquad d(t)=t-\frac1{200{,}000}.
```

In the equation above, use $u=x^2+c(t)$ and $v=y^2+d(t)$. Try $t=0$ and $t=-M$ on paper. Both give the vertical line $u=0$. Each of the small loops surrounds the origin, so none lies strictly to the right of that line. The separate loop stays to the right. Only the horizontal line decides whether it counts.

Now pair any sufficiently small $t$ with $t'=-M-t$. Multiplying out gives $c(t')=c(t)$. The same small loops survive at both settings. For $|t|\le10^{-6}$ and $-1\le c(t)\le 0.02$, the separate loop drops out at $t$ and returns at $t'$.

| Small loops kept | At $t$, per quadrant | At $t'$, per quadrant | Total cycles at the two settings |
| ---: | --- | --- | --- |
| 0 | Empty | One separate loop | 0 and 4 |
| 1 | One loop | Two separate loops | 4 and 8 |
| 2 | A nested pair | A pair and a separate loop | 8 and 12 |
| 3 | Three nested loops | Three nested loops and a separate loop | 12 and 16 |

There are eight entries and seven pictures because a single loop looks the same whichever equilibrium it surrounds. Every row holds on a whole interval of $t$ with rational endpoints. For an explicit example, $t=-10^{-7}$ gives twelve and its companion gives sixteen. We haven’t computed all the endpoints.

[Page 6](https://autio.github.io/ai-science/reversible-quintics/paper.pdf#page=6) explains the choice of constants. [Nests.lean](Nests.lean) proves that every square construction has the same count and grouping by enclosed equilibrium as some interval of this one family. Stability and the shape of the curves are separate questions.

## The bound of sixteen

Sixteen is the maximum for the whole family obtained by squaring and shifting the coordinates of a quadratic field. [Alex Gerko’s theorem](https://github.com/agerko1729/hilbert-16-quadratic/tree/01071278ca1967fa0933a0a9ba58d9a193069f71) gives the upper bound of four for the quadratic field. The [counting proof](Transfer.lean) explains why the four copies account for every limit cycle. The bound of sixteen is specific to this construction. General quintic systems can have more.

There’s a second question about how the loops sit inside one another. Try switching between `3` and `2+1` in the [diagram](https://autio.github.io/ai-science/reversible-quintics/). Both give twelve cycles. In one picture all three loops in a quadrant go around the same point. In the other, one sits off to the side.

![Seven groupings of cycles by enclosed equilibrium](figures/atlas.svg)

What if we start with the two reflections and no formula? [NormalForm.lean](NormalForm.lean) gets the formula from the way the velocities change sign. [AffineAxes.lean](AffineAxes.lean) lets us put the two perpendicular mirrors anywhere in the plane. Lean checks the bound and the seven groupings in these coordinates. The [argument that rules out other angles for a quintic](NOTE.md#2-two-axes-must-be-perpendicular-if-a-limit-cycle-exists) is still on paper.

## What happens if we add a third mirror?

A quintic loses every limit cycle. Raise the degree to six, and a field with three equally spaced reversing lines can have a limit cycle again. **If it has one, it has exactly six.** The mirrors give the first six copies. To see why there’s no room for a seventh, we use a classical uniqueness theorem for Liénard equations.

[Try changing the number of mirrors](https://autio.github.io/ai-science/reversible-quintics/#six) or read the [four-page companion note](mirrors.pdf). For $m$ equally spaced reversing lines through a point, $m\ge 2$, the proposed least degree for a limit cycle is

$$d_{\min}(m)=\max(2m-1,m+3).$$

At degree seven with four prescribed lines, the possible counts are zero and eight. For larger $m$ the formula gives the first degree at which cycles occur. It leaves the maximum count open.

The six-cycle argument works independently of the quadratic bound. [Dihedral.lean](Dihedral.lean) checks the reflections, the change of time and the substitution that produces the Liénard equation. The proof of the threshold and the six-cycle conclusion still needs independent review. [Here are the exact limits of the checks](VERIFICATION.md#7-more-than-two-mirrors).

## Where to find each proof

| Question | Lean files |
| --- | --- |
| Why a crossing orbit can’t be isolated | [Axis.lean](Axis.lean) |
| What happens to time in each quadrant | [Clock.lean](Clock.lean) and [Branches.lean](Branches.lean) |
| Why a nearby orbit can’t spoil isolation by leaving the quadrant | [LocalIsolation.lean](LocalIsolation.lean) and [Transfer.lean](Transfer.lean) |
| How two reflections force the polynomial form | [NormalForm.lean](NormalForm.lean) and [AffineAxes.lean](AffineAxes.lean) |
| Why sixteen is the best possible bound | [SquareReduction.lean](SquareReduction.lean) and [ReversibleQuintics.lean](ReversibleQuintics.lean) |
| The exact example and the four distinct transitions | [Witness.lean](Witness.lean), especially `left_injective`, `shi_staircase` and `shi_intervals` |
| Why the same family gives all seven groupings | [Nests.lean](Nests.lean), especially `paired_profiles`, `square_profiles` and `universal_sweep` · [Lean run](https://github.com/Autio/reversible-quintics/actions/runs/51348545685) |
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

Christopher and Lloyd used the four-copy construction in 1995. Has anyone used a single polynomial path through the offsets to get all seven groupings in the same quadratic example? [These are the references we found](NOTE.md#attribution-and-scope). A page number or a link in [issue #1](https://github.com/Autio/reversible-quintics/issues/1) would help.

This is a [research draft](paper.pdf), dated 23 December 2026. Petri Mikael Autio directed the project. OpenAI Codex developed the argument, wrote the Lean proofs and prepared the text. [Gerko’s contribution and the proofs adapted here](THIRD_PARTY.md) are credited separately.

## License

The original work in this repository is available under the [MIT + NO CLAUDE License (MITNC-1.0)](LICENSE). It permits commercial use and excludes Anthropic and the other parties defined in section 2. Alex Gerko’s upstream material retains its [0BSD license](THIRD_PARTY.md).
