"""Interval-arithmetic check of the switch on P(3,t,t), 1 <= t <= 3.
Needs: pip install mpmath.   Run: python switch_check.py

For opposite faces F, F' write the solid angles as 2*atan2(N,D) and
2*atan2(N',D').  Both half-angles lie in (0,pi), so the sign of
h = N*D' - N'*D  is the sign of p(F) - p(F').  Every number below is an
interval that is guaranteed to contain the true value."""
from mpmath import iv, mpf as M
iv.dps = 30

class J:
    """An interval together with an interval for its t-derivative."""
    def __init__(s, v, d=0): s.v = iv.mpf(v); s.d = iv.mpf(d)
    @staticmethod
    def w(o): return o if isinstance(o, J) else J(o)
    def __add__(a, b): b = J.w(b); return J(a.v + b.v, a.d + b.d)
    __radd__ = __add__
    def __neg__(a): return J(-a.v, -a.d)
    def __sub__(a, b): return a + (-J.w(b))
    def __rsub__(a, b): return J.w(b) - a
    def __mul__(a, b): b = J.w(b); return J(a.v*b.v, a.d*b.v + a.v*b.d)
    __rmul__ = __mul__
    def sqrt(a): r = iv.sqrt(a.v); return J(r, a.d/(2*r))

def dot(a, b): return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]

def ND(s, t):
    """N and D for the face with signs s (all vectors multiplied by 4)."""
    p = [J(3), t, t]
    c = [J(2), t - 1, t - 1]              # 4 * centroid
    a, b, g = r = [[(4*p[k] if s[k] > 0 else J(-4)) - c[k] if j == k else -c[j]
                    for j in range(3)] for k in range(3)]
    n = [dot(x, x).sqrt() for x in r]
    N = (a[0]*(b[1]*g[2] - b[2]*g[1]) - a[1]*(b[0]*g[2] - b[2]*g[0])
         + a[2]*(b[0]*g[1] - b[1]*g[0]))
    if N.v.b < 0: N = -N
    elif not N.v.a > 0: return None       # sign unclear: interval too wide
    return N, n[0]*n[1]*n[2] + dot(a, b)*n[2] + dot(b, g)*n[0] + dot(g, a)*n[1]

def h(s, t):
    x, y = ND(s, t), ND([-k for k in s], t)
    return None if x is None or y is None else x[0]*y[1] - y[0]*x[1]

def certify(s, lo, hi, test, depth=0):
    """Cut [lo,hi] into pieces until the test holds on each one."""
    H = h(s, J(iv.mpf([lo, hi]), 1))
    if H is not None and test(H): return 1
    if depth > 22: raise RuntimeError("undecided")
    m = (lo + hi)/2
    return certify(s, lo, m, test, depth + 1) + certify(s, m, hi, test, depth + 1)

pos = lambda H: H.v.a > 0
neg = lambda H: H.v.b < 0
decreasing = lambda H: H.d.b < 0
a, b = M('1.95'), M('2.05')
certify([1, 1, 1], M(1), M(3), pos);    print("p(+++) > p(---) on [1,3]          proved")
certify([1, 1, -1], M(1), M(3), pos);   print("p(++-) > p(--+) on [1,3]          proved")
certify([1, -1, -1], M(1), a, pos);     print("p(+--) > p(-++) on [1,1.95]       proved")
certify([1, -1, -1], a, b, decreasing); print("h decreasing on [1.95,2.05]       proved")
certify([1, -1, -1], b, M(3), neg);     print("p(+--) < p(-++) on [2.05,3]       proved")
assert pos(h([1, -1, -1], J(iv.mpf('1.99115767'), 1)))
assert neg(h([1, -1, -1], J(iv.mpf('1.99115768'), 1)))
print("so there is exactly one switch, and 1.99115767 < t* < 1.99115768")
