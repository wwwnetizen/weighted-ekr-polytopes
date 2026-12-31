"""Numerical check for Question 10.1 and for the counts of optimal families in Section 6 and
Remark 7.5, in floating point.  Needs numpy, scipy, networkx.   Run: python scan_check.py"""
import itertools
import numpy as np, networkx as nx
from scipy.spatial import ConvexHull

def polytope(V):
    """Faces (as vertex sets) and solid-angle weights at the centroid of conv(V)."""
    V = np.array(V, float); hull = ConvexHull(V); o = V.mean(0); vol = 0; c = 0
    for t in hull.simplices:
        d = abs(np.linalg.det(V[t] - o)); vol += d; c = c + d*(V[t].sum(0) + o)/4
    c = c/vol; F, w = {}, {}
    for t, e in zip(hull.simplices, hull.equations):
        k = tuple(np.round(e, 6) + 0.0); r, s, u = V[t] - c
        R, S, U = map(np.linalg.norm, (r, s, u))
        F.setdefault(k, set()).update(int(i) for i in t)
        w[k] = w.get(k, 0) + 2*np.arctan2(abs(np.linalg.det([r, s, u])),
                                          R*S*U + r@s*U + s@u*R + u@r*S)/(4*np.pi)
    return [frozenset(F[k]) for k in F], np.array([w[k] for k in F])

def families(F, w):
    """All maximal intersecting families: (weight, is it a star, its faces)."""
    G = nx.Graph(); G.add_nodes_from(range(len(F)))
    G.add_edges_from((i, j) for i in range(len(F)) for j in range(i) if F[i] & F[j])
    return [(w[k].sum(), bool(frozenset.intersection(*[F[i] for i in k])), k) for k in nx.find_cliques(G)]

def optimal(V):
    fam = families(*polytope(V)); m = max(f[0] for f in fam)
    best = [f for f in fam if f[0] > m - 1e-9]
    return len(best), sum(f[1] for f in best)

def octahedron(x, y, z): return [[x,0,0], [-1,0,0], [0,y,0], [0,-1,0], [0,0,z], [0,0,-1]]

r = 1 + 2**.5
rhomb = sorted({p for s in itertools.product((1, -1), repeat=3)
                for p in itertools.permutations((s[0], s[1], s[2]*r))})
print("rhombicuboctahedron: optimal families, stars among them:", *optimal(rhomb))
F, w = polytope(rhomb)
other = [k for m, star, k in families(F, w) if not star]
assert len(other) == 8 and all(sorted(len(F[i]) for i in k) == [3, 4, 4, 4] and
    all(len(F[i] & F[t]) == 2 for t in k if len(F[t]) == 3 for i in k if i != t) for k in other)
print("  the other ones are a triangle with its three neighbours across edges")
for t in (1.01, 1.5, 3, 30, 1000):
    print(f"P(1,t,t), t = {t}: optimal families, stars among them:", *optimal(octahedron(1, t, t)))

def gap(x, t):
    fam = families(*polytope(octahedron(x, t, t)))
    return max(f[0] for f in fam if f[1]) - max(f[0] for f in fam if not f[1])
grid = np.concatenate([1 + np.geomspace(1e-4, 1, 120), np.geomspace(2.01, 1e4, 150)])
for x in (1.01, 1.1, 1.5, 2, 4, 10, 30, 100, 300, 1000):
    s = np.sign([gap(x, t) for t in grid]); i = np.flatnonzero(np.diff(s))
    assert s[0] > 0 > s[-1]
    print(f"P({x},t,t), 1.0001 <= t <= 10000: {len(i)} switch, between t = {grid[i[0]]:.4f} and {grid[i[0]+1]:.4f}")
