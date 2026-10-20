from curves import *

def det(a, b): return a.real*b.imag - a.imag*b.real

def seg_inter(p0, p1, q0, q1):
    """intersection parameters (s,t) of segments p0p1, q0q1 (complex), or None"""
    d1, d2 = p1 - p0, q1 - q0
    den = det(d1, d2)
    if abs(den) < 1e-15: return None
    w = q0 - p0
    s = det(w, d2)/den; t = det(w, d1)/den
    if 0 <= s < 1 and 0 <= t < 1: return (s, t)
    return None

class CutSystem:
    def __init__(self, P, phik=0.9, tilt=0.1, off=0.07):
        self.P = P; self.phik = phik
        psi = P.e*phik
        f1 = holeI_pt(P, phik); d1 = cmath.exp(1j*psi)
        # R1: from f1 radially (about 1) to the outer circle
        tR = self._hit(1 + 0j, d1)
        self.R1 = [f1, 1 + tR*d1]
        f3 = holeIII_pt(P, phik); d3 = cmath.exp(-1j*psi)
        m3 = -1 + 0.12*d3
        tdown = math.sqrt(RO**2 - m3.real**2)
        self.R3 = [f3, m3, complex(m3.real, -tdown)]
        assert m3.real < -0.5
        d2 = cmath.exp(1j*(PI/2 + tilt)); c0 = off + 0j
        tt = self._hit_line(c0, d2)
        self.K2 = [c0 - tt*d2, c0 + tt*d2]   # directed by d2 (lower to upper)
    def _hit(self, c, d):
        # t>0 with |c + t d| = RO
        b = 2*(c.real*d.real + c.imag*d.imag); cc = abs(c)**2 - RO**2
        return (-b + math.sqrt(b*b - 4*cc))/2
    def _hit_line(self, c, d):
        b = 2*(c.real*d.real + c.imag*d.imag); cc = abs(c)**2 - RO**2
        return (-b + math.sqrt(b*b - 4*cc))/2   # assumes c near 0, symmetric-ish
    def p_letters(self, z0, z1):
        out = []
        for name, poly, pos in (('R1', self.R1, 'L'), ('R3', self.R3, 'R')):
            for i in range(len(poly) - 1):
                r = seg_inter(z0, z1, poly[i], poly[i+1])
                if r:
                    dd = det(poly[i+1] - poly[i], z1 - z0)
                    if pos == 'L': out.append((r[0], 'a' if dd > 0 else 'A'))
                    else: out.append((r[0], 'a' if dd < 0 else 'A'))
        r = seg_inter(z0, z1, self.K2[0], self.K2[1])
        if r:
            dd = det(self.K2[1] - self.K2[0], z1 - z0)
            out.append((r[0], 'b' if dd > 0 else 'B'))
        out.sort()
        return [l for _, l in out]
    def b_letters(self, p0, p1):
        (f0, x0), (f1, x1) = p0, p1
        out = []
        lo, hi = min(f0, f1), max(f0, f1)
        k0 = math.ceil((lo - self.phik)/(2*PI)); k1 = math.floor((hi - self.phik)/(2*PI))
        for k in range(k0, k1 + 1):
            fk = self.phik + 2*PI*k
            if fk == f0 or fk == f1: raise ValueError('degenerate band crossing')
            s = (fk - f0)/(f1 - f0); x = x0 + s*(x1 - x0)
            if -1 < x < 1:
                up = (f1 > f0)
                out.append((s, 'a' if (up == (self.P.e > 0)) else 'A'))
        out.sort()
        return [l for _, l in out]
    def boundary_angles(self):
        th1 = cmath.phase(self.R1[-1]) % (2*PI)
        th3 = cmath.phase(self.R3[-1]) % (2*PI)
        thu = cmath.phase(self.K2[1]) % (2*PI)
        thl = cmath.phase(self.K2[0]) % (2*PI)
        return [(th1, 'a'), (thu, 'b'), (th3, 'A'), (thl, 'B')]

def inv(l): return l.swapcase()

def reduce_word(w):
    st = []
    for l in w:
        if st and st[-1] == inv(l): st.pop()
        else: st.append(l)
    return ''.join(st)

def cyc_reduce(w):
    w = reduce_word(w)
    while len(w) >= 2 and w[0] == inv(w[-1]): w = w[1:-1]
    return w

def same_conj(u, v):
    u, v = cyc_reduce(u), cyc_reduce(v)
    return len(u) == len(v) and (u in v + v)

def curve_word(C, curve):
    w = []
    for i in range(len(curve) - 1):
        p, q = curve[i], curve[i+1]
        if p[0] == 'P' and q[0] == 'P': w += C.p_letters(p[1], q[1])
        elif p[0] == 'B' and q[0] == 'B': w += C.b_letters((p[1], p[2]), (q[1], q[2]))
        # chart jumps contribute nothing
    return w

B0 = -0.3
def bpath_word(C, a0, a1, ccw):
    """letters for moving along the outer circle from angle a0 to a1 (unwrapped appropriately)"""
    ang = C.boundary_angles()
    w = []
    if ccw:
        lo, hi = a0, a1
        while hi < lo: hi += 2*PI
        hits = []
        for th, l in ang:
            for k in range(-2, 3):
                t = th + 2*PI*k
                if lo < t < hi: hits.append((t, l))
        hits.sort(); w = [l for _, l in hits]
    else:
        hi, lo = a0, a1
        while lo > hi: lo -= 2*PI
        hits = []
        for th, l in ang:
            for k in range(-2, 3):
                t = th + 2*PI*k
                if lo < t < hi: hits.append((-t, inv(l)))
        hits.sort(); w = [l for _, l in hits]
    return w

def arc_loop_word(C, arc):
    zs = arc[0][1]; ze = arc[-1][1]
    a_s = cmath.phase(zs); a_e = cmath.phase(ze)
    w = bpath_word(C, B0, a_s, True) + curve_word(C, arc) + bpath_word(C, a_e, B0, False)
    return reduce_word(w)
