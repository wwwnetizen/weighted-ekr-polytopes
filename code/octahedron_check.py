"""Exact and interval-arithmetic check of the octahedron in Proposition 8.8.
Needs: pip install mpmath.   Run: python octahedron_check.py

First, in integers: the eight sign triples are the facets and 0 is an interior point.
Then, for opposite faces F, F' write the solid angles seen from 0 as 2*atan2(N,D) and
2*atan2(N',D').  Both half-angles lie in (0,pi), so the sign of h = N*D' - N'*D is the
sign of the difference of the two solid angles."""
from itertools import product
from mpmath import iv, mp
iv.dps = 30; mp.dps = 30

V = {(0, 1): (3, 0, -3), (1, 1): (1, 3, -3), (2, 1): (-2, -2, 3),
     (0, -1): (-2, 3, 1), (1, -1): (1, -3, 2), (2, -1): (3, 2, -1)}

def dot(a, b): return sum(x*y for x, y in zip(a, b))
def sub(a, b): return tuple(x - y for x, y in zip(a, b))
def cross(a, b):
    return (a[1]*b[2] - a[2]*b[1], a[2]*b[0] - a[0]*b[2], a[0]*b[1] - a[1]*b[0])
def corners(s): return [V[i, s[i]] for i in range(3)]

for s in product((1, -1), repeat=3):
    a, b, c = corners(s)
    n = cross(sub(b, a), sub(c, a))
    d = dot(n, a)
    if d < 0: n, d = tuple(-x for x in n), -d
    assert d > 0                                                  # 0 is strictly inside
    assert all(dot(n, V[i, -s[i]]) < d for i in range(3))         # so is every other vertex
print("the eight sign triples are the facets, 0 is an interior point: proved")

def ND(s):
    a, b, c = corners(s)
    x, y, z = (iv.sqrt(iv.mpf(dot(v, v))) for v in (a, b, c))
    return abs(dot(a, cross(b, c))), x*y*z + dot(a, b)*z + dot(a, c)*y + dot(b, c)*x

name = lambda s: "".join("+" if k > 0 else "-" for k in s)
for s in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)):
    t = tuple(-k for k in s)
    (N, D), (N1, D1) = ND(s), ND(t)
    assert (N*D1 - N1*D).a > 0
    # D is an interval and atan2(N,D) decreases in D, so its two ends bound the weight.
    w = [[mp.atan2(n, mp.mpf(e))/(2*mp.pi) for e in (d.b, d.a)] for n, d in ((N, D), (N1, D1))]
    r = [{mp.nstr(mp.floor(x*10**4 + 0.5)/10**4, 4) for x in y} for y in w]
    assert all(len(x) == 1 for x in r)                            # the rounding is certain
    print(f"({name(s)}) is larger than ({name(t)}): proved, weights", *(x.pop() for x in r))
