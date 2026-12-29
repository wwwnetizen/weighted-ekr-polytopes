"""Recomputes the numerical examples of the paper.  Needs numpy, scipy, networkx.
Run: python examples_check.py"""
import numpy as np, networkx as nx
from scipy.spatial import ConvexHull

def solve(V):
    """Best star S, best intersecting family M and the face weights for conv(V)."""
    V = np.array(V, float); hull = ConvexHull(V); o = V.mean(0); vol = 0; c = 0
    for t in hull.simplices:
        d = abs(np.linalg.det(V[t] - o)); vol += d; c = c + d*(V[t].sum(0) + o)/4
    c = c/vol
    planes = {}
    for t, e in zip(hull.simplices, hull.equations):
        planes.setdefault(tuple(np.round(e, 7) + 0.0), []).append(t)
    F, w = [], []
    for ts in planes.values():
        total = 0
        for t in ts:                       # van Oosterom and Strackee
            r, s, u = V[t] - c; R, S_, U = map(np.linalg.norm, (r, s, u))
            total += 2*np.arctan2(abs(np.linalg.det([r, s, u])),
                                  R*S_*U + r@s*U + s@u*R + u@r*S_)
        F.append(frozenset(np.unique(ts))); w.append(total/(4*np.pi))
    w = np.array(w); assert abs(w.sum() - 1) < 1e-9
    G = nx.Graph(); G.add_nodes_from(range(len(F)))
    G.add_edges_from((i, j) for i in range(len(F)) for j in range(i) if F[i] & F[j])
    M = max(w[k].sum() for k in nx.find_cliques(G))
    S = max(w[[i for i, f in enumerate(F) if v in f]].sum() for v in range(len(V)))
    return S, M, dict(sorted(((tuple(int(x) for x in sorted(f)), round(float(x), 6)) for f, x in zip(F, w))))

def ngon(n, r, z, turn=0):
    a = 2*np.pi*np.arange(n)/n + turn
    return np.c_[r*np.cos(a), r*np.sin(a), 0*a + z]

if __name__ == "__main__":
    S, M, w = solve(np.r_[ngon(3, 1/3**.5, .5), ngon(3, 1/3**.5, -.5)])
    print(f"triangular prism, edges 1: S={S:.6f} M={M:.6f}", w)
    S, M, w = solve(np.r_[ngon(4, 1, .25), ngon(4, 3, -.25, np.pi/4)])
    print(f"antiprism, radii 1 and 3, height 1/2: S={S:.4f} M={M:.4f}", w)
    for t in (1.5, 2.5):
        S, M, _ = solve([[3,0,0],[-1,0,0],[0,t,0],[0,-1,0],[0,0,t],[0,0,-1]])
        print(f"P(3,{t},{t}): S={S:.4f} M={M:.4f}")
    for t in (1.2, 1.5, 2, 3, 6):
        S, M, _ = solve([[1,0,0],[-1,0,0],[0,t,0],[0,-1,0],[0,0,t],[0,0,-1]])
        print(f"P(1,{t},{t}): M-S={M-S:.1e}")
