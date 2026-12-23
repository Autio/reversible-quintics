# Sixteen limit cycles and seven nesting patterns for quintics with two reversing reflections

*Draft of 23 December 2026*

There are two questions here. How many limit cycles can a quintic system with two reversing reflections have? And how many different ways can those cycles be nested?

For perpendicular axes the [Lean proof](AffineAxes.lean) starts with two pointwise identities on the velocities of a polynomial field. It derives the square form, transfers the count through the change of coordinates and checks the seven groupings by enclosed equilibrium in those coordinates. The step that forces an arbitrary pair of mirrors to be perpendicular in degree five remains a written proof. See [the verification guide](VERIFICATION.md) for precise statements.

The [companion paper](mirrors.pdf) gives a second argument for the right angle and follows the other angles into higher degrees. For three equally spaced mirrors the first possible degree is six. At that degree there can be only zero or six cycles.

## Statement

Let $F$ be a real planar polynomial vector field of total degree at most five. A line is a **reversing axis** if its Euclidean reflection $R$ satisfies

```math
F(Rz)=-DR\,F(z).
```

In other words, if $z(t)$ is a solution, then so is $Rz(-t)$. We count each isolated nonconstant periodic orbit once, regardless of its starting point or parametrization. A nest of size $j$ consists of $j$ nested cycles surrounding the same equilibrium. Separate nests in the table have disjoint outer disks.

**Proposed theorem.** Suppose $F$ has at least two distinct reversing axes. If there is a limit cycle, there are exactly two reversing axes and they are perpendicular. The sharp upper bound is **16**. For perpendicular axes the following table is exhaustive, and every entry is attained. The four quadrants always have the same pattern.

| Total | Cycles per quadrant | Nest sizes in one quadrant |
| ---: | ---: | --- |
| 0 | 0 | empty |
| 4 | 1 | 1 |
| 8 | 2 | 2 or 1 + 1 |
| 12 | 3 | 3 or 2 + 1 |
| 16 | 4 | 3 + 1 |

The table records only which curves enclose which others. Two pictures count as the same if they differ only in stability, orientation or separatrix connections. The symmetry assumption matters. Unrestricted quintics can have more than sixteen cycles.

## Proof

### 1. A limit cycle avoids every reversing axis

At a point fixed by a reflection the velocity is perpendicular to the axis, unless the point is an equilibrium. A nonconstant periodic solution cannot pass through an equilibrium. A periodic orbit meeting the axis therefore crosses transversely, and has another crossing because it returns to its starting side. Use two consecutive crossings of one primitive traversal.

Start nearby on the same axis. Continuous dependence of the flow on a compact time interval and transversality give a nearby second crossing. Reflecting the segment in the axis and reversing time completes it to a periodic solution. Uniqueness makes the pieces agree at the joins. The original orbit meets a sufficiently small starting segment only once, so the nearby starting points give different orbit images arbitrarily close to it. This rules out isolation. The argument does not assume hyperbolicity. See also [3].

### 2. Two axes must be perpendicular if a limit cycle exists

Put $D=\operatorname{div}F$. Taking the trace of the differentiated reversibility identity gives $D(Rz)=-D(z)$. Thus $D$ vanishes along every reversing axis and has degree at most four. If $D$ vanishes identically, the field has a global Hamiltonian on the plane. A periodic orbit is a compact regular level component. Flowing it for a short time along $\nabla H/\lVert\nabla H\rVert^2$ gives neighboring closed regular level curves, so no such orbit is isolated.

Two parallel axes generate a nonzero translation normal to them, under which $D$ is invariant. A polynomial periodic in that direction is constant in it. Oddness then forces $D=0$.

For intersecting axes move the intersection to the origin. If the axes are not perpendicular, reflecting one in the other gives a third distinct reversing axis. Consider all axes obtained by conjugating the two reflections in the group they generate. They all pass through the origin. Five or more force $D=0$ by divisibility by their distinct linear equations.

In the remaining case let $m=3$ or $4$ be the number of these axes. Write $D=L A$, where $L$ is the product of their linear equations with unit normals and $\deg A\le 4-m$. Each generating reflection permutes these lines and takes $L$ to $\pm L$. At a nonzero point on its own axis the product has a simple zero and changes sign across that axis, so the sign is minus. Hence $A$ is invariant under both reflections. An affine-linear function invariant under their nontrivial rotation is constant. If that constant is nonzero, $D$ has strict constant sign on each open sector. By step 1 a limit cycle lies in one sector. Its disk lies there too by convexity of the sector. The divergence integral on that disk cannot vanish, whereas the field is tangent to its boundary. This contradiction proves the assertion. Three distinct axes necessarily include a parallel or nonperpendicular pair.

### 3. Exact reduction to a quadratic field

Take the perpendicular axes to be the coordinate axes. The two identities force the first component to be even in $x$ and odd in $y$, and the second to be odd in $x$ and even in $y$. Equivalently,

```math
\dot x=yP(x^2,y^2),\qquad \dot y=xQ(x^2,y^2),\qquad
\deg P,\deg Q\le 2.
```

To extract $P$ directly from the first component $f$, take a quarter of $f(x,y)+f(-x,y)-f(x,-y)-f(-x,-y)$. It equals $f$ by the two velocity identities. Applied term by term, it kills all monomials except those even in $x$ and odd in $y$. Dividing these by $y$ and halving the remaining exponents gives $P$. Interchange the parities to get $Q$. This argument works even with an input degree ceiling of six. In general [Parity.reduce](NormalForm.lean) takes degree at most $2n+2$ to degree at most $n$.

Every field of this form has the stated reversibilities. Write $V=(P,Q)$. In each open quadrant the map $S(x,y)=(x^2,y^2)$ is a diffeomorphism onto $U=(0,\infty)^2$ and

```math
\frac{d}{dt}S(x,y)=2xy\,V(S(x,y)).
```

The scalar has constant nonzero sign on each quadrant. Its absolute value is bounded away from zero on a compact periodic orbit there. It changes the period and may reverse orientation.

There is a small trap here. A second closed orbit might come near our orbit and then leave the quadrant. To deal with this, choose a short transverse arc and a thin neighborhood of one circuit entirely inside the quadrant. The local first-return germs for corresponding orbits are conjugate, with inversion when $xy<0$. A periodic orbit is isolated exactly when its return fixed point is isolated. Indeed accumulation of fixed points gives nearby periodic orbits, and any nearby periodic orbit meeting a sufficiently short transverse arc meets it only once per primitive traversal. The latter follows since crossings have the same direction along the arc while successive intersections of an oriented Jordan curve with a transverse segment alternate direction. A flow box and continuous dependence take points near any part of the orbit to that arc. Thus we can rule out every other periodic orbit that meets a sufficiently small neighborhood, as required by Gerko’s definition of isolation.

Thus, writing $\mathcal C$ for the set of limit cycles,

```math
|\mathcal C(F)|=4\,|\{C\in\mathcal C(V): C\subset U\}|.
```

The correspondence respects interiors and nesting. Each bounded disk stays in its quadrant, and the same holds in $U$. The quadratic bound in [1] gives at most four per quadrant. At equality the two nest sizes are three and one. For the other rows, quadratic periodic disks each enclose one equilibrium, there are at most two occupied nests, and each has size at most three [1, Lemmas 2.1–2.2 and Theorem 1.1]. This proves exhaustiveness.

**How the formal proof handles isolation.** The proof of [local isolation](LocalIsolation.lean) works in any open set containing an isolated quadratic cycle. Consider a closed set that locally contains the trajectories through its points inside that open set. If this set passes sufficiently near the cycle it must hit a short transverse section. Take a nearest hit to the central fixed point. If one return lands closer, minimality fails. If the return lands farther away, monotonicity and continuity give a closer preimage, also a contradiction. Thus the closed set meets the cycle. Applied to the inverse image of a competing closed curve under the signed square root, this argument controls even curves leaving the quadrant. The [Lean proof](Transfer.lean) uses the return sections developed by Gerko [1].

### 4. How to obtain all seven arrangements

Use the example below. Three cycles lie near the origin and the fourth lies to their right. By the equality case of [1], three cycles are nested and the fourth is separate. The coordinate bounds below tell us which is which. A vertical line between $u=1/100$ and $u=3/100$ separates the three small curves from the fourth, and separates their interiors as well.

Write $K_1,K_2,K_3$ for the nested closed disks, starting with the smallest, and $B$ for the separate disk. Put $w=v+20{,}000{,}001$ so that all four disks lie in $w>0$. We can now make the two cuts quite explicitly. In each change of coordinates we also transform the velocity by the linear part of the change.

* In coordinates $(u-c,w)$, decrease $c$ from the right. The disk $B$ is the first to lie entirely in the positive quadrant. Next come $K_1,K_2,K_3$, in that order. This gives the empty picture, then $1$, $1+1$, $2+1$ and $3+1$.
* In coordinates $(c-u,w)$, increase $c$ from the left. The three nested disks enter before $B$. This gives the two missing pictures, $2$ and $3$.

Why can we get between successive disks? Each smaller disk lies strictly inside the next one, so its minimum first coordinate is strictly larger and its maximum is strictly smaller. Choose each cut between consecutive extrema. Sections 1 and 3 rule out any extra limit cycle from a curve that meets the cut.

An affine change of coordinates preserves degree. The quadratic example has degree exactly two. Indeed, scaling a periodic orbit of an affine field about its time average, which is an equilibrium, would give arbitrarily close periodic orbits. After the square substitution the quadratic terms give terms of degree five. Thus all seven arrangements occur already in degree five.

## An explicit rational quintic with sixteen limit cycles

Use Gerko's perturbation of Shi's example in its stored coordinate order $(u,v)=(y_{\rm Shi},x_{\rm Shi})$. Define

```math
\nu=-10^{-336},\quad a=5-10^{-56},\quad b=25-9\cdot10^{-56}+8\cdot10^{-168}.
```

```math
P(u,v)=v(1+v-bu)-\nu u(u-1),\qquad Q(u,v)=u(u-1)+(\nu+au)v-10v^2.
```

Put $u=x^2-1$ and $v=y^2-20{,}000{,}001$. The witness is

```math
\dot x=yP(u,v),\qquad \dot y=xQ(u,v).
```

Keep the powers of ten as fractions. For example, rounding $a$ to $5$ would erase the perturbation $10^{-56}$.

Here is why these particular offsets suffice. The upstream proof of [Shi.primary](https://github.com/agerko1729/hilbert-16-quadratic/blob/01071278ca1967fa0933a0a9ba58d9a193069f71/FourCycles/Shi.lean) uses three disjoint open barrier bands. In [StarAnnulus](https://github.com/agerko1729/hilbert-16-quadratic/blob/01071278ca1967fa0933a0a9ba58d9a193069f71/FourCycles/StarAnnulus.lean), `nest_in_annulus` places the corresponding curves at radius below $R=2/10^{14}$. The coordinate estimate `Data.axes` used in `annulus_compact` bounds each absolute coordinate by that radius. The time rescaling in [StarCycles](https://github.com/agerko1729/hilbert-16-quadratic/blob/01071278ca1967fa0933a0a9ba58d9a193069f71/FourCycles/StarCycles.lean) leaves the images unchanged.

The fourth curve comes from the translated set $K$ in [FourLower](https://github.com/agerko1729/hilbert-16-quadratic/blob/01071278ca1967fa0933a0a9ba58d9a193069f71/FourCycles/FourLower.lean). After translation, `floor_bound` gives $u\ge 3/100$, while the left guard gives $v\ge-20{,}000{,}000$. All four curves therefore lie strictly in the image of each shifted square branch. The quadratic upper bound and step 3 give exactly sixteen isolated cycles of the displayed quintic. No count of nonisolated periodic orbits is asserted.

Knowing there are four cycles tells us nothing about their coordinates. That is why we use the intermediate estimates in Gerko’s proof. [Witness.lean](Witness.lean) keeps the coordinate estimates in the formal proof, matches the displayed expression to the stored field and proves the count. See the [upstream attribution](THIRD_PARTY.md).

## One parameter gives every total

Keep $P,Q$ and $v$ as above. Write $F_c$ for the quintic obtained with $u=x^2+c$. For every quadratic cycle $C$ of this fixed field let $m(C)$ be its minimum first coordinate. The minimum exists by compactness. All four curves clear the fixed horizontal boundary. The exact counting identity gives

```math
N(c)=4\,|\{C:m(C)>c\}|.
```

The strict inequality matters. A curve touching the boundary does not give an isolated cycle under the square construction.

Could the count jump straight from sixteen to eight? That would require two different cycles to have the same leftmost coordinate. Three cycles lie in the square $|u|,|v|<1/100$. At any leftmost point of a periodic trajectory, its horizontal velocity vanishes. For leftmost points $(u,v)$ and $(u,w)$ at the same horizontal coordinate, subtraction gives

```math
0=P(u,v)-P(u,w)=(v-w)(1+v+w-bu).
```

Since $24<b\le25$, the second factor is strictly greater than $73/100$. Thus $v=w$. Uniqueness of solutions identifies the two orbits. The fourth cycle lies in $u\ge3/100$, so its minimum differs from the other three.

It follows that, in increasing order of $c$, the count is $16,12,8,4,0$. Each total holds on a nondegenerate closed interval with rational endpoints by density of the rationals. For example $c=-1$ gives sixteen, and throughout $[1/100,2/100]$ the separate cycle alone qualifies, giving four. Each rational offset gives rational coefficients. The $y^5$ coefficient in the first component is one for every $c$.

Varying $c$ with the horizontal cut fixed is enough for all five counts. In §4 we used a second orientation to obtain both arrangements of twelve. Here is another way to do it. The [slider](https://autio.github.io/ai-science/reversible-quintics/#cut) illustrates the order in which the loops meet the first cut. Its scale is arbitrary.

## Both kinds of twelve with a single parameter

The two cuts in §4 give a fairly short way to draw the seven pictures. There is also a way to get all seven **without changing the axes or the underlying quadratic field**. It uses both offsets, linked by a polynomial in one variable.

Set $M=20{,}000{,}002$ and keep the polynomials $P,Q$ from the rational example. Use

```math
c(t)=t(M+t),\qquad d(t)=t-1/200{,}000,\qquad
u=x^2+c(t),\quad v=y^2+d(t).
```

The field is still $(yP(u,v),xQ(u,v))$. In particular, its first component has coefficient one on $y^5$. Every rational $t$ gives a quintic with rational coefficients.

### A cut that misses just the separate loop

Write $B$ for the quadratic cycle about $(1,0)$. The three cycles about zero have $|v|<10^{-6}$ by the annulus estimate. To find a point low down on $B$, take the downward ray from the equilibrium. Since $B$ surrounds $(1,0)$, it meets that ray at $(1,-s)$ for some $s>0$. At this point the inner ellipse in [Gerko’s trapping region](https://github.com/agerko1729/hilbert-16-quadratic/blob/01071278ca1967fa0933a0a9ba58d9a193069f71/FourCycles/ShiPolygon.lean) gives

```math
24s^2\ge(1/10{,}000)^2,\qquad s>10^{-5}.
```

Thus **any** horizontal boundary $-10^{-5}\le d\le-10^{-6}$ excludes $B$ and clears all three small loops. A boundary $d\le-20{,}000{,}001$ clears all four. This is the content of `fourth_dips`, `high_cut` and `low_cut` in [Witness.lean](Witness.lean).

### Why pair the parameter values?

Take $t'=-M-t$. The identity $c(t')=(-M-t)(-t)=c(t)$ keeps the vertical line fixed. When $|t|\le10^{-6}$, the horizontal line $d(t)$ is in the first band and $d(t')$ in the second. On this window $c$ is strictly increasing. Its image contains $[-1,0.02]$. Restrict attention to that smaller range so the vertical line always clears $B$.

The small loops have three distinct left edges in this range. Between them we can keep any number $n$ from zero through three, with the **same set** of loops throughout a closed interval of positive length. The intermediate value theorem and monotonicity pull each interval back to an interval of $t$. Choose two distinct rational endpoints in its interior. Reflecting the interval via $t\mapsto -M-t$ again gives rational endpoints.

At $t$ the count is $4n$. At $t'$ it is $4(n+1)$. The small loops are exactly the same quadratic orbits at both settings. Their lifts in the plane need not coincide. For example $t=-10^{-7}$ keeps all three small loops and excludes $B$. The paired value keeps all four. The theorem `explicit_pair` checks this example in [Nests.lean](Nests.lean).

### What the seven profiles mean

For each quadrant, group its limit cycles by the equilibrium they surround. Here “surround” means the point lies in a bounded connected component of the complement. This is the definition in [1]. A group of size zero needs no equilibrium. Sort the two group sizes, larger first. [Nests.lean](Nests.lean) proves that every square construction has a profile $(n,k)$ with

```math
0\le k\le n\le3,\qquad k\le 1.
```

To justify the grouping, extend a chosen signed square root in each coordinate from the open box to the whole line using $\pm(\sqrt{x}-\sqrt{-x})$, with the real square root taken as zero for negative inputs. This gives a homeomorphism of the plane. It carries bounded complementary components to bounded components. Any point surrounded by a curve in the box is itself in the box, since the two negative coordinate rays from it meet the curve. There both multiplying coordinates are nonzero and the equilibrium condition transfers in both directions. Each quadratic cycle surrounds exactly one equilibrium by [1]. Hence the lifted cycle does too.

Gerko’s nest alternatives give one group of size at most three and at most one other cycle. Removing loops by the two cuts preserves those bounds. Conversely the paired intervals realize $(n,0)$ and $(n,1)$ for every $0\le n\le3$. The singletons $(0,1)$ and $(1,0)$ agree after sorting, leaving seven profiles. The theorem `universal_sweep` matches each square pullback to an interval in this family with its count and profile. It does not assert topological conjugacy of the flows, classify stability or separatrices, or formalize the angle argument for arbitrary axes.

## Attribution and scope

Christopher and Lloyd introduced the replication method in 1995. Kooij and Zegeling [2] give the two-axis system and the shifted square substitution. Li, Chan and Chung [5, Lemma 2] obtain four copies of existing cycles in a class of perturbed Hamiltonian systems for a sufficiently large shift. Eshkobilov, Kadyrov and Mamayusupov [4] study general replication bounds. Gerko [1] supplies the sharp quadratic bound, the equality case and a formalized four-cycle example.

We are also looking for earlier work on realizing all seven groupings along one polynomial path of offsets. Our first question concerned what happens as a single shift varies through **all** real values. In particular, does an earlier paper give the count at contact and show that the four changes occur separately for the same example? A search of GitHub, arXiv, Hexagon and web-indexed papers through 23 December 2026 turned up no such statement. We may have missed one. [A reference would be welcome](https://github.com/Autio/reversible-quintics/issues/1).

Petri Mikael Autio directed this project. OpenAI Codex developed the argument and prepared the text and formalization.

1. Alex Gerko, [*Four Limit Cycles for Planar Quadratic Vector Fields*](https://hexagonmath.org/2612.01431v1), especially Lemmas 2.1–2.2 and Theorem 1.1. [Pinned Lean proof](https://github.com/agerko1729/hilbert-16-quadratic/blob/01071278ca1967fa0933a0a9ba58d9a193069f71/Solution.lean) and [geometric definitions](https://github.com/agerko1729/hilbert-16-quadratic/blob/01071278ca1967fa0933a0a9ba58d9a193069f71/FourCycles/Orbits.lean).
2. R. E. Kooij and A. Zegeling, [*Coexistence of Centers and Limit Cycles in Polynomial Systems*](https://doi.org/10.1216/rmjm/1022009285), Rocky Mountain J. Math. 30 (2000), §8, especially (8.2) and the construction attributed there to C. J. Christopher and N. G. Lloyd (1995).
3. B. Coll, A. Gasull and R. Prohens, [*On the abundance of limit cycles for simple planar systems*](https://arxiv.org/abs/2612.28828), pp. 26–27, for the axis-crossing argument in a related family.
4. O. Eshkobilov, S. Kadyrov and K. Mamayusupov, [*Limit-Cycle Replication via Chebyshev Pullbacks and a Quadratic Ceiling for Separable Schemes*](https://arxiv.org/abs/2604.12883), especially the return-map discussion and Theorem 1.
5. J. Li, H. S. Y. Chan and K. W. Chung, [*Some Lower Bounds for H(n) in Hilbert’s 16th Problem*](https://citeseerx.ist.psu.edu/document?doi=409c0d6a87b776426015ccdd9fcfcc683ebda848&repid=rep1&type=pdf#page=4), Qualitative Theory of Dynamical Systems 3 (2003), 345–360, especially pp. 348–349.
