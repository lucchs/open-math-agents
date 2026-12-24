# growth-constant-polyiamonds-honeycomb-site-animals: certified enclosure

Problem: https://lefttosolve.com/physics/p/growth-constant-polyiamonds-honeycomb-site-animals

`run.py` proves the rigorous bound

  `2.85 <= lambda_T <= 3.59 = 359/100`

with exact integer/rational arithmetic.  The upper end `3.59` is strictly below
Bui's 2025 bound `1+2z+3z^2 = 3.6107186...` (`2z^3+z^2-1=0`), and below the
previous computer bound `3.6108`.  The lower end `2.85` is the known refereed
lower bound: Bui (2023) proved supermultiplicativity and gives
`lambda_T >= T(75)^(1/75) = 2.8578... > 2.85`.  Thus the printed interval
`["2.85", "3.59"]` is a rigorous enclosure; the exact value remains open.

## Method: refined finite-state Bui decomposition

The honeycomb lattice (sites = unit triangles) is represented by integer
coordinates `(a,b)` (actual point `(8*sqrt(3)*a, 8*b)`).  Valid sites satisfy
`a+b` even and `b mod 3 in {0,1}`.  A rooted type is a finite forbidden set `F`
of sites relative to a fixed root `0` (colour 0).  Let `S_F(n)` count connected
sets of `n` sites that contain `0` and avoid `F`; set `S_F(0)=1`.

A canonical set `F` has at least one neighbour of `0` in `D0` forbidden, so it
has at most two allowed neighbours.  The root deletion decomposes any animal
`P` of type `F` as follows.

* 0 allowed neighbours: `P = {0}` only, so `S_F(x) = 1+x`.
* 1 allowed neighbour `d`: `P\{0}` is empty or is a single connected animal
  rooted at `d`, avoiding `(F-d) U {-d}`.  This gives coefficientwise
  `S_F(n) <= S_child(n-1)`.
* 2 allowed neighbours `d1,d2`: partition a connected spanning tree of
  `P\{0}` so that one side contains `d1` (if present) and the other contains
  `d2` (if present).  Each child avoids the parent forbidden set, the parent
  root, and the sibling root.  Hence, for `n>=1`,
  `S_F(n) <= sum_{i+j=n-1} S_{F1}(i) S_{F2}(j)`.

For a child rooted at a colour-1 vertex `d`, the isometry
`p -> R60(p-d)`, `R60(a,b)=((a-b)/2,(3a+b)/2)`, maps its local lattice to the
canonical colour-0 lattice.  We truncate the transformed guaranteed forbidden
set to graph radius `R=5` around the child root and canonicalize under the
6-element point group of the root (`R120`, `Sv`).  Starting from Bui's type
(g) (`F = {(-1,-3),(0,-2),(1,-3),(2,-2)}`), closure under these two rules
gives exactly 85 states.  The truncation only removes known forbidden vertices,
so it weakens the count (valid for an upper bound).  Taking `R=3` recovers the
qualitative Bui g/h/k system (numerically 3.61068); retaining radius 5 keeps
more inherited forbidden vertices and lowers the numerical fixed point to
about `3.58713`.

## Injectivity and exact supersolution

**Injectivity.**  Let `Q = P\{0}`.  Every component of `Q` must contain a
neighbour of `0`, and a type-`F` state has at most the two allowed neighbours
`d1,d2`.  If `d1,d2 in P` lie in the same connected component of `Q`, take a
spanning tree of that component and delete any edge on the unique `d1`-`d2`
path.  The two resulting trees give disjoint connected sets `A` containing
`d1` and `B` containing `d2` with `A U B = Q`.  (If `d1,d2` lie in different
components, these are the only components of `Q`, so take them as `A` and `B`;
if one neighbour is absent, `Q` has at most one component, so take it as the
present side and the empty set for the other side.)  Thus `A` contains `d1`
whenever `d1 in P`, and `B` contains
`d2` whenever `d2 in P`; in particular `d2` is not in `A` and `d1` is not in
`B`, so each child excludes the sibling root.  For each state `F`, fix a
deterministic rule that chooses the lexicographically least such split `(A,B)`
(or the unique child for one allowed neighbour).  From the pair `(A,B)` and
the fixed root `0` one recovers `P={0} U A U B`, so `P -> (A,B)` is injective.
The child maps `A -> g(R60(A-d))` are bijections on rooted animals; the
point-group canonicalization is also a bijection.  Therefore the
coefficientwise convolution inequalities above hold for all `n`, and the
generating functions satisfy `S_F(x) <= 1 + x S_child(x)` (one child) or
`S_F(x) <= 1 + x S_a(x) S_b(x)` (two children).

**Reduction from fixed polyiamonds.**  Order vertices lexicographically by
`(b,a)` (compare `b` first, then `a`).  A direct check gives

    F_g in (b,a) order:       (-3,-1), (-2,0), (-3,1), (-2,2),
    R60^{-1}(F_g) = {(-2,0), (-1,-1), (-1,-3), (0,-4)},
    R60^{-1}(F_g) in (b,a):   (0,-2), (-1,-1), (-3,-1), (-4,0).

Every listed pair is strictly below `(0,0)` (either first entry `b<0`, or
`b=0` and second entry `a<0`), for both `F_g` and `R60^{-1}(F_g)`.  Translate
any fixed polyiamond `P` so that its `(b,a)`-least site is at `(0,0)` as a
relative coordinate; translation preserves this order, so every site of `P` is
`>= (0,0)`.  If the least site has colour 0, `P` avoids `F_g` and is counted by
`G_n`.  If it has colour 1, the relative lattice is the colour-1-rooted one;
`R60` maps it to the canonical colour-0 lattice, and `P` avoids
`R60^{-1}(F_g)` because that set lies strictly below `(0,0)`, so the rotated
copy avoids `F_g` and is also counted by `G_n`.  Hence `T(n) <= 2 G_n`; the
constant factor 2 does not change the exponential growth rate.

**Exact witness.**  With `r = 359/100`, `x = 1/r = 100/359`,
`D = 10^6`, `run.py` computes integers `M_i` by monotonically iterating
`U_i = M_i/D` upward from 0 and then checks by exact integer multiplication:

* 0 children: `U_i >= 1 + x`;
* 1 child: `U_i >= 1 + x U_child`;
* 2 children: `U_i >= 1 + x U_a U_b`.

All 85 inequalities pass (code asserts `RP*M_i*D >= RP*D^2 + RQ*...`).
For a finite-iterate dominance proof, let `a_i(n) = [x^n] S_i(x)` and define
polynomials `g_i^(t)(x)` by `g_i^(0) = 0` and

* 0 children: `g_i^(t) = 1 + x`;
* 1 child: `g_i^(t) = 1 + x g_child^(t-1)`;
* 2 children: `g_i^(t) = 1 + x g_a^(t-1) g_b^(t-1)`.

Induction on `n` gives `a_i(n) <= [x^n] g_i^(n+1)` for every state `i` and
size `n`.  At `x = 100/359`, the 85 inequalities say `U_i` is a supersolution
of the same recursion, so `g_i^(t)(1/r) <= U_i` for every `t` by induction on
`t` (base `t=0` is `0 <= U_i`).  Since all coefficients are nonnegative,

    a_i(n) <= [x^n] g_i^(n+1)(x) <= g_i^(n+1)(1/r) r^n <= U_i r^n.

Thus every state series has radius of convergence at least `r = 359/100`, so
the growth rate of every state, in particular the base type (g), is at most
`359/100`.  Combined with `T(n) <= 2 G_n`, this gives `lambda_T <= 359/100`.
A constant factor does not affect the exponential growth rate.

## Small-n sanity check

`run.py` independently enumerates fixed polyiamonds on this exact honeycomb
coordinate model up to size 8 and asserts the counts
`[2, 3, 6, 14, 36, 94, 250, 675]`, matching OEIS A001420 / the problem
statement.  This checks the coordinate, adjacency, colour, and translation
canonicalization conventions used by the type construction.

## Parameters and run time

R=5, 85 states, D=10^6, r=359/100=3.59.  All computations use Python integers
and `fractions.Fraction` only (no floats, no network).  Expected run time is
well under one second and memory is a few MB.
