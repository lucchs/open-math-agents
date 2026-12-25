# Certified upper bound 3.588 for the polyiamond growth constant

## Claim

The growth constant `lambda_T` of fixed polyiamonds lies in

```
[2.8578, 3.588]
```

The lower endpoint is the published bound of Bui (2023) [1], obtained from
supermultiplicativity and the known count `T(75)`, i.e. `lambda_T >=
T(75)^(1/75) >= 2.8578`. This lower end is **cited, not recomputed**:
`run.py` recounts no `T(n)`, so it does not certify the lower end; the
proof in this folder is the upper end only, which is what the contract
allows for a one-sided bound. The upper endpoint `3.588` is proved here; it
improves the previously best upper bound `1 + 2z + 3z^2 = 3.6107186...`
(`2z^3 + z^2 = 1`) of Bui (2025) [2]. The method is a refinement of the
recurrence idea of [2]: instead of three local types, we use all local
types obtained by remembering forbidden cells within distance 5 of a
rooted animal (970 types), and we certify the resulting system of
recurrence inequalities by an explicit rational supersolution, checked
in exact arithmetic by `run.py`.

## Setup

Use the dual picture: polyiamond cells are vertices of the honeycomb
lattice. Cells are encoded `(i, j, o)` with `o in {0, 1}` and neighbours

```
(i, j, 0): (i, j, 1), (i-1, j, 1), (i, j-1, 1)
(i, j, 1): (i, j, 0), (i+1, j, 0), (i, j+1, 0)
```

so every cell has 3 neighbours, all of opposite orientation, and
translations `(i, j) -> (i+a, j+b)` preserve the lattice and the
orientation. `T(n)` is the number of connected sets of `n` cells up to
translation.

A **type** is a pair `t = (o, S)` where the root is normalised to
`(0, 0, o)` and `S` is a set of forbidden cells, all within graph
distance `R = 5` of the root, not containing the root. Let `f_t(n)`
count the connected sets `P` of `n >= 1` cells that contain the root and
avoid `S`, and put

```
G_t(x) = 1 + sum_{n>=1} f_t(n) x^n
```

(the `1` represents an empty branch). The initial type is `(0, {})`.

For `n >= 2`, `T(n) <= f_(0,{}) (n)`: every translation class of
connected `n`-sets contains a cell of orientation 0 (neighbours flip
orientation and `n >= 2`), translating such a cell to the root gives a
set counted by `f_(0,{}) (n)`, and distinct classes give distinct sets.
Hence an exponential bound `f_(0,{}) (n) <= C alpha^n` implies
`lambda_T <= alpha`.

## The recurrence inequality

Fix a type `t = (o, S)` with root `c`, and let `v_1, ..., v_k` be the
neighbours of `c` not in `S` (`k <= 3`). Let `P` be counted by `f_t(n)`.

Remove `c`. Every component of `P \ {c}` contains at least one `v_i`
(a path from the component to `c` in `P` ends at a neighbour of `c`,
which lies in `P` and hence is not in `S`). Partition `P \ {c}` into
connected parts `A_1, ..., A_k` such that `A_i` is empty if `v_i` is not
in `P`, and otherwise `A_i` is connected and contains `v_i` but no other
`v_j`. Such a partition exists: in each component take a spanning tree
and partition the tree into connected parts each containing exactly one
of the marked vertices `v_i` in that component, by leaf induction
(remove a leaf; if it is marked and other marked vertices remain, it
forms its own part; if it is unmarked, attach it to its neighbour's
part; if it is the only marked vertex, the whole tree is one part).

Each nonempty `A_i` is a connected set containing `v_i` and avoiding
`S`, the old root `c`, and the sibling neighbours `v_j`, `j != i`.
Translate so that `v_i` becomes the root `(0, 0, o_i)`, and forget
(drop) forbidden cells at graph distance more than `R = 5` from the new
root. Dropping forbidden cells only enlarges the counted family, so
`A_i` is counted by `f_{t_i}(|A_i|)` for the resulting type `t_i`,
computed exactly as in the `closure` function of `run.py`. Starting
from the initial type and iterating this branch operation reaches only
finitely many types (forbidden sets are subsets of the radius-5 ball);
`run.py` enumerates the reachable closure, which has 970 types.

The map `P -> (A_1, ..., A_k)` is injective (the union of the parts
plus `c` is `P`), and `|A_1| + ... + |A_k| = n - 1`. Therefore,
coefficientwise for `x >= 0`,

```
G_t(x) <= 1 + x * prod_i G_{t_i}(x)        for every type t.    (*)
```

Note what is being overcounted, all in the safe direction: the parts
are counted independently (their disjointness beyond the forbidden
siblings is forgotten), and forbidden cells farther than distance 5
from a branch root are forgotten.

## Rational supersolution certificate

Let `alpha = 3.588` and `x = 1/alpha`. `run.py` contains explicit
positive rationals `g_t = CERT[t] / 10^9`, one per type, and verifies in
exact rational arithmetic (`fractions.Fraction`) that

```
g_t >= 1 + x * prod_i g_{t_i}              for every type t.    (**)
```

(The certificate was found numerically, by solving the equality system
and perturbing along `(I - J)^{-1} 1`; its provenance is irrelevant,
since `run.py` checks (**) exactly. The smallest margin in (**) is
about `9.5e-7`.)

From (*) and (**) we get `f_t(n) <= g_t alpha^n` for all `t` and `n`,
by a partial-sum induction. Write `a_t(0) = 1`, `a_t(n) = f_t(n)` for
`n >= 1`, and `S_t(N) = sum_{n<=N} a_t(n) x^n`. We show `S_t(N) <= g_t`
for all `N` by induction on `N`. For `N = 0` this is `1 <= g_t`, which
follows from (**). For `N >= 1`, (*) gives

```
S_t(N) <= 1 + x * sum_{m<=N-1} [coeff of prod_i G_{t_i}] x^m
       <= 1 + x * prod_i S_{t_i}(N-1)
       <= 1 + x * prod_i g_{t_i}
       <= g_t,
```

using nonnegativity of all coefficients for the second inequality and
the induction hypothesis for the third. Hence
`f_t(n) x^n <= S_t(n) <= g_t`, i.e. `f_t(n) <= g_t alpha^n`.

Applied to the initial type, `T(n) <= g alpha^n` for `n >= 2`, so
`lambda_T <= alpha = 3.588`.

## Reproduce

```
python3 run.py
```

Standard library only, deterministic, well under a second. It
regenerates the 970 types, verifies (**) in exact rational arithmetic,
and prints `{"interval": ["2.8578", "3.588"]}` as its last line.
Progress goes to stderr; stdout holds the interval only.

Both printed endpoints come from the constants `LOWER = 2.8578` and
`ALPHA = 897/250` at the top of `run.py`, via an exact decimal
conversion, so the printed interval cannot drift away from the one
certified. `run.py` asserts `Fraction(hi) == ALPHA` and `LOWER < ALPHA`.
The upper end 3.588 is not the best this method reaches: solving the
system exactly at radius 5 gives about 3.58718, and 3.588 leaves a
margin of about 9.5e-7 in (**).

## References

[1] V. Bui, *The number of polyiamonds is supermultiplicative*,
Electron. J. Combin. 30(4) (2023), P4.38. Lower bound
`lambda_T >= T(75)^(1/75) >= 2.8578`.

[2] V. Bui, *A short proof of an upper bound on the growth constant of
polyiamonds*, arXiv:2510.06806 (2025). Previous upper bound
`lambda_T <= 1 + 2z + 3z^2 = 3.6107186...`, `2z^3 + z^2 = 1`, by a
three-type version of the recurrence method refined here.

[3] G. Barequet, G. Rote, M. Shalah, *An improved upper bound on the
growth constant of polyiamonds*, Acta Math. Univ. Comenianae 88 (2019),
429-436. Upper bound `3.6108` by a dominating-sequence method.
