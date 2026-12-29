"""Lists all maximal intersecting families of faces of the 18 Platonic and
Archimedean solids, sorted by how many triangles, squares, ... they contain.
Needs: pip install numpy scipy networkx.   Run: python uniform_check.py"""
import itertools
from collections import Counter
import numpy as np, networkx as nx
from scipy.spatial import ConvexHull
from scipy.optimize import minimize
f = (1 + 5**.5)/2; q = 2**.5

def pts(*vs, even=False):
    """All sign changes and all (or all even) permutations of the given points."""
    P = [(0,1,2),(1,2,0),(2,0,1)] + ([] if even else [(0,2,1),(2,1,0),(1,0,2)])
    return np.array(sorted({tuple(np.round([v[i]*s[i] for i in p], 12) + 0.0)
        for v in vs for s in itertools.product([1,-1], repeat=3) for p in P}))

def snub_cube():
    t = max(np.roots([1,-1,-1,-1]), key=lambda z: z.real).real; b = (1, 1/t, t)
    return np.array([[s[i]*b[p[i]] for i in range(3)] for p in itertools.permutations(range(3))
        for s in itertools.product([1,-1], repeat=3)
        if (sum(x > 0 for x in s) % 2 == 0) == (np.linalg.det(np.eye(3)[list(p)]) > 0)])

def rot(a, w):
    a = np.array(a, float)/np.linalg.norm(a)
    K = np.array([[0,-a[2],a[1]],[a[2],0,-a[0]],[-a[1],a[0],0]])
    return np.eye(3) + np.sin(w)*K + (1 - np.cos(w))*K@K

def snub_dodecahedron():
    """Orbit of a point under the 60 rotations, with five equal shortest distances."""
    G = [np.eye(3)]
    for A in G:
        for h in (rot((0,1,f), 2*np.pi/5), rot((1,1,1), 2*np.pi/3)):
            if not any(np.allclose(A@h, C) for C in G): G.append(A@h)
    G = np.array(G); rng = np.random.default_rng(0)
    d = lambda x: np.sort(np.linalg.norm(G@(x/np.linalg.norm(x)) - x/np.linalg.norm(x), axis=1))[1:]
    while True:
        r = minimize(lambda x: np.var(d(x)[:5])/np.mean(d(x)[:5])**2, rng.normal(size=3),
                     method="Nelder-Mead", options=dict(xatol=1e-13, fatol=1e-26, maxiter=6000))
        if r.fun < 1e-18 and d(r.x)[0] > .1 and d(r.x)[5] > 1.05*d(r.x)[4]:
            return G@(r.x/np.linalg.norm(r.x))

solids = {
 "tetrahedron": np.array([v for v in pts((1,1,1)) if np.prod(v) > 0]),
 "cube": pts((1,1,1)), "octahedron": pts((1,0,0)),
 "dodecahedron": pts((1,1,1),(0,1/f,f), even=True), "icosahedron": pts((0,1,f), even=True),
 "truncated tetrahedron": np.array([v for v in pts((3,1,1)) if np.prod(v) > 0]),
 "cuboctahedron": pts((1,1,0)), "truncated cube": pts((q-1,1,1)),
 "truncated octahedron": pts((0,1,2)), "rhombicuboctahedron": pts((1,1,1+q)),
 "truncated cuboctahedron": pts((1,1+q,1+2*q)), "snub cube": snub_cube(),
 "icosidodecahedron": pts((0,0,f),(.5,f/2,f*f/2), even=True),
 "truncated dodecahedron": pts((0,1/f,2+f),(1/f,f,2*f),(f,2,f+1), even=True),
 "truncated icosahedron": pts((0,1,3*f),(1,2+f,2*f),(f,2,2*f+1), even=True),
 "rhombicosidodecahedron": pts((1,1,f**3),(f*f,f,2*f),(2+f,0,f*f), even=True),
 "truncated icosidodecahedron": pts((1/f,1/f,3+f),(2/f,f,1+2*f),(1/f,f*f,3*f-1),(2*f-1,2,2+f),(f,3,2*f), even=True),
 "snub dodecahedron": snub_dodecahedron()}

def weight(n, r):
    """Share of the sphere covered by a regular n-gon, side 1, circumradius r of the solid."""
    k = np.sqrt(1 - 1/(4*r*r))
    return (2*np.pi - 2*n*np.arccos(np.cos(np.pi/n)/k))/(4*np.pi)

for name, V in solids.items():
    eqs = {tuple(np.round(e, 6) + 0.0): e for e in ConvexHull(V).equations}
    F = [frozenset(np.where(abs(V@e[:3] + e[3]) < 1e-6)[0]) for e in eqs.values()]
    sides = Counter(map(len, F)); edges = sum(n*c for n, c in sides.items())//2
    D = np.linalg.norm(V[:,None] - V[None], axis=2)
    ends = np.concatenate([np.sort(D[np.ix_(list(x), list(x))], 1)[:,1:3].ravel() for x in F])
    assert np.ptp(ends) < 1e-6*ends.mean() and len(V) - edges + len(F) == 2
    w = {n: weight(n, np.linalg.norm(V[0])/ends.mean()) for n in sides}
    assert abs(sum(sides[n]*w[n] for n in w) - 1) < 1e-9
    G = nx.Graph(); G.add_nodes_from(range(len(F)))
    G.add_edges_from((i, j) for i in range(len(F)) for j in range(i) if F[i] & F[j])
    kind = lambda K: tuple(sorted(Counter(len(F[i]) for i in K).items()))
    star, = {kind([i for i in range(len(F)) if v in F[i]]) for v in range(len(V))}
    non = Counter(kind(K) for K in nx.find_cliques(G) if not frozenset.intersection(*[F[i] for i in K]))
    W = lambda k: sum(c*w[n] for n, c in k); say = lambda k: " + ".join(f"{c}x{n}-gon" for n, c in k)
    print(f"{name}: star {say(star)} = {W(star):.4f}")
    for k in sorted(non, key=W, reverse=True): print(f"    non-star {say(k)} = {W(k):.4f}  ({non[k]} families)")
    if not non: print("    no maximal non-star family")
