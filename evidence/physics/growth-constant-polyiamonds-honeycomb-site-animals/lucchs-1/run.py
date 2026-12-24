"""Certified upper bound for the growth constant of fixed polyiamonds.

Problem: growth-constant-polyiamonds-honeycomb-site-animals
(https://lefttosolve.com/physics/p/growth-constant-polyiamonds-honeycomb-site-animals).

The honeycomb lattice is represented by integer coordinates (a,b) with actual
point (8*sqrt(3)*a, 8*b).  Valid vertices satisfy a+b even and b mod 3 in
{0,1}; color is b mod 3.  All arithmetic in this file is exact integer
arithmetic.  It builds 85 rooted local types (forbidden sets inside graph
radius 5), closes the type system under the exact two-child / one-child root
decomposition, and verifies an exact rational supersolution U = M / 10**6 for
the growth factor r = 359/100 = 3.59.  The final line is one JSON interval.

The lower endpoint 2.85 is the known refereed lower bound (Bui 2023 gives
lambda >= 2.8578 > 2.85).  The computed upper endpoint is below
1+2z+3z^2 = 3.6107186... (Bui 2025).
"""

import json
from collections import deque
from fractions import Fraction

# Neighbour directions for the two bipartite vertex colours.
D0 = [(-1, 1), (1, 1), (0, -2)]
D1 = [(1, -1), (-1, -1), (0, 2)]


def in_V(p):
    a, b = p
    return (a + b) % 2 == 0 and b % 3 in (0, 1)


def in_V1(p):
    a, b = p
    return (a + b) % 2 == 0 and b % 3 in (0, 2)


def color(p):
    # For p in V, colour is 0 if b mod 3 == 0, otherwise 1.
    return p[1] % 3


def nbrs(p):
    d = D0 if color(p) == 0 else D1
    return [(p[0] + a, p[1] + b) for a, b in d]


def ball(R):
    """All honeycomb vertices at graph distance at most R from (0,0)."""
    dist = {(0, 0): 0}
    q = deque([(0, 0)])
    while q:
        p = q.popleft()
        if dist[p] >= R:
            continue
        for r in nbrs(p):
            if r not in dist:
                dist[r] = dist[p] + 1
                q.append(r)
    return set(dist)


def apply_map(M, p):
    a, b = p
    if M == "id":
        return (a, b)
    if M == "r120":
        return (-(a + b) // 2, (3 * a - b) // 2)
    if M == "r240":
        a1, b1 = -(a + b) // 2, (3 * a - b) // 2
        return (-(a1 + b1) // 2, (3 * a1 - b1) // 2)
    if M == "sv":
        return (-a, b)
    if M == "svr120":
        return apply_map("sv", apply_map("r120", p))
    if M == "svr240":
        return apply_map("sv", apply_map("r240", p))
    if M == "r60":
        # Isometry from a colour-1 rooted lattice to the canonical colour-0 root.
        return ((a - b) // 2, (3 * a + b) // 2)
    raise ValueError(M)


# Point group of the honeycomb fixing a colour-0 vertex and preserving V.
GROUP = ["id", "r120", "r240", "sv", "svr120", "svr240"]


def canon(F):
    """Canonical representative of a forbidden set under the point group."""
    imgs = []
    for M in GROUP:
        imgs.append(tuple(sorted(apply_map(M, p) for p in F)))
    return min(imgs)


def make_state(F):
    F = set(F)
    assert (0, 0) not in F
    for p in F:
        assert in_V(p), p
    return canon(F)


def transition(F, B):
    """Return (kind, child_states) for a canonical forbidden set F."""
    allowed = [d for d in D0 if d not in F]
    if len(allowed) == 0:
        return ("k0", [])
    if len(allowed) == 1:
        d = allowed[0]
        I = set()
        for p in F:
            I.add((p[0] - d[0], p[1] - d[1]))
        I.add((-d[0], -d[1]))  # parent root is absent from the child
        J = set(apply_map("r60", p) for p in I)
        J = {p for p in J if p in B}  # truncate to radius R
        return ("k1", [make_state(J)])
    if len(allowed) == 2:
        d1, d2 = sorted(allowed)
        children = []
        for d, sib in ((d1, d2), (d2, d1)):
            I = set()
            for p in F:
                I.add((p[0] - d[0], p[1] - d[1]))
            I.add((-d[0], -d[1]))          # parent root absent
            I.add((sib[0] - d[0], sib[1] - d[1]))  # sibling root absent
            J = set(apply_map("r60", p) for p in I)
            J = {p for p in J if p in B}
            children.append(make_state(J))
        return ("k2", children)
    raise ValueError(("more than two allowed neighbours", allowed, F))


def build_types(R):
    B = ball(R)
    # Bui's type (g): root at (0,0), forbidden crosses F_g.
    Fg = {(-1, -3), (0, -2), (1, -3), (2, -2)}
    base = make_state(Fg)
    states = {base: 0}
    order = [base]
    transitions = {}
    q = deque([base])
    while q:
        F = q.popleft()
        kind, children = transition(set(F), B)
        transitions[F] = (kind, children)
        for c in children:
            if c not in states:
                states[c] = len(order)
                order.append(c)
                q.append(c)
    return states, order, transitions, base


def brute_force_T(nmax):
    """Count fixed polyiamonds up to translation for sizes 1..nmax."""
    def canonical(S):
        vmin = min(S)
        rep = (0, 0) if vmin[1] % 3 == 0 else (1, 1)
        t = (rep[0] - vmin[0], rep[1] - vmin[1])
        return tuple(sorted((a + t[0], b + t[1]) for a, b in S))

    sets = {canonical(((0, 0),)), canonical(((1, 1),))}
    counts = [len(sets)]
    for _ in range(1, nmax):
        nxt = set()
        for S in sets:
            Sset = set(S)
            for p in S:
                for q in nbrs(p):
                    if q not in Sset:
                        nxt.add(canonical(Sset | {q}))
        sets = nxt
        counts.append(len(sets))
    return counts


def ceil_div(n, d):
    return (n + d - 1) // d


def main():
    # Small-n sanity check of the lattice model.
    assert brute_force_T(8) == [2, 3, 6, 14, 36, 94, 250, 675]

    R = 5
    states, order, transitions, base = build_types(R)
    n = len(order)
    assert n == 85

    # Transition table as indices in order[].
    idx = []
    for F in order:
        kind, children = transitions[F]
        idx.append((kind, [states[c] for c in children]))

    # Exact rational supersolution witness:
    #   U_i = M_i / D, growth factor r = RP / RQ = 359 / 100,
    # satisfying U_i >= 1 + (RQ/RP) * product(children U).
    # Iterate the monotone map starting from 0, rounding up exactly.
    RP, RQ, D = 359, 100, 10 ** 6
    M = [0] * n
    for _ in range(100000):
        newM = [0] * n
        maxdiff = 0
        for i, (kind, ch) in enumerate(idx):
            if kind == "k0":
                v = D + ceil_div(RQ * D, RP)
            elif kind == "k1":
                v = D + ceil_div(RQ * M[ch[0]], RP)
            else:
                v = D + ceil_div(RQ * M[ch[0]] * M[ch[1]], RP * D)
            newM[i] = v
            d = abs(v - M[i])
            if d > maxdiff:
                maxdiff = d
        M = newM
        if maxdiff == 0:
            break
    else:
        raise AssertionError("supersolution iteration did not converge")

    # Exact integer verification of every supersolution inequality:
    # RP * M_i * D >= RP * D^2 + RQ * M_child ... (times D for k1).
    for i, (kind, ch) in enumerate(idx):
        lhs = RP * M[i] * D
        if kind == "k0":
            rhs = RP * D * D + RQ * D * D
        elif kind == "k1":
            rhs = RP * D * D + RQ * M[ch[0]] * D
        else:
            rhs = RP * D * D + RQ * M[ch[0]] * M[ch[1]]
        assert lhs >= rhs, (i, kind, ch)

    hi = Fraction(RP, RQ)
    assert hi == Fraction("3.59")
    lo = Fraction("2.85")
    assert lo < hi

    def exact_decimal(q):
        scaled = q * 100
        assert scaled.denominator == 1
        v = scaled.numerator
        sign = "-" if v < 0 else ""
        v = abs(v)
        return f"{sign}{v // 100}.{v % 100:02d}"

    print(json.dumps({"interval": [exact_decimal(lo), exact_decimal(hi)]}))


if __name__ == "__main__":
    main()
