from solve import *

def chart_vec(P, p, q):
    """direction of the step p->q in its chart, as a complex number, in an oriented chart frame"""
    if p[0] == 'P': return q[1] - p[1]
    return P.e*complex(q[1] - p[1], q[2] - p[2])   # band chart oriented by e*(dphi^dx): flip via conj-like sign

def chart_pt(p):
    return p[1] if p[0] == 'P' else complex(p[1], p[2])

def crossings(P, L, Cc):
    """transverse crossings of polyline L with closed polyline Cc: list of (iL+s, iC+t, sign)"""
    res = []
    for i in range(len(L) - 1):
        p, q = L[i], L[i+1]
        if p[0] != q[0]: continue
        for j in range(len(Cc) - 1):
            r_, s_ = Cc[j], Cc[j+1]
            if r_[0] != s_[0] or r_[0] != p[0]: continue
            if p[0] == 'P':
                hit = seg_inter(p[1], q[1], r_[1], s_[1])
                if hit:
                    d = det(s_[1] - r_[1], q[1] - p[1])
                    res.append((i + hit[0], j + hit[1], 1 if d > 0 else -1))
            else:
                for k in range(-4, 5):
                    sh = 2*PI*k
                    a0 = complex(p[1], p[2]); a1 = complex(q[1], q[2])
                    b0 = complex(r_[1] + sh, r_[2]); b1 = complex(s_[1] + sh, s_[2])
                    hit = seg_inter(a0, a1, b0, b1)
                    if hit:
                        d = P.e*det(b1 - b0, a1 - a0)
                        res.append((i + hit[0], j + hit[1], 1 if d > 0 else -1))
    res.sort()
    return res

def piece_word(C, poly, t0, t1):
    """letters of poly between parameters t0 < t1 (parameter = segment index + fraction)"""
    w = []
    i0, i1 = int(math.floor(t0)), int(math.floor(t1))
    for i in range(i0, min(i1 + 1, len(poly) - 1)):
        p, q = poly[i], poly[i+1]
        if p[0] != q[0]: continue
        s0 = max(0.0, t0 - i); s1 = min(1.0, t1 - i)
        if s1 <= s0: continue
        if p[0] == 'P':
            z0 = p[1] + (q[1] - p[1])*s0; z1 = p[1] + (q[1] - p[1])*s1
            w += C.p_letters(z0, z1)
        else:
            f0 = p[1] + (q[1] - p[1])*s0; f1 = p[1] + (q[1] - p[1])*s1
            x0 = p[2] + (q[2] - p[2])*s0; x1 = p[2] + (q[2] - p[2])*s1
            w += C.b_letters((f0, x0), (f1, x1))
    return w

def loop_word_from(C, Cc, t, direction):
    n = len(Cc) - 1
    if direction > 0:
        return piece_word(C, Cc, t, n) + piece_word(C, Cc, 0, t)
    w = piece_word(C, Cc, t, n) + piece_word(C, Cc, 0, t)
    return [inv(l) for l in reversed(w)]

def twisted_word(P, C, L, Cc, delta):
    xs = crossings(P, L, Cc)
    w = []; last = 0.0
    for (tl, tc, sg) in xs:
        w += piece_word(C, L, last, tl)
        w += loop_word_from(C, Cc, tc, delta*sg)
        last = tl
    w += piece_word(C, L, last, len(L) - 1)
    return w, len(xs)

def twisted_arc_loop(P, C, arc, Cc, delta):
    zs = arc[0][1]; ze = arc[-1][1]
    w, n = twisted_word(P, C, arc, Cc, delta)
    full = bpath_word(C, B0, cmath.phase(zs), True) + w + bpath_word(C, cmath.phase(ze), B0, False)
    return reduce_word(full), n

def candidate_c(P, extra):
    """floor C_cap' trace c1 with its band crossing given `extra` additional full turns"""
    LN = lambda q: levelNormal(P, 'floor', q)
    uIII, uI = tube_u_range('floor')
    q1 = Ppiece([LN(z) for z in seg_pts(-1+RH+0j, 1-RH+0j)])
    fs = rim_phi(P, uI, True); fe = rim_phi(P, uIII, True) + 2*PI*extra
    band = [('B', fs + (fe - fs)*k/N, -1 + 2*k/N) for k in range(N+1)]
    return q1 + band + [q1[0]]

if __name__ == '__main__':
    for eS in (1, -1):
        for eN in (1, -1):
            P = Params(eS, eN); C = CutSystem(P)
            f = floor_curves(P); c = ceil_curves(P)
            A1f, A2f = arc_loop_word(C, f['a1']), arc_loop_word(C, f['a2'])
            for extra in (-1, 1):
                Cc = candidate_c(P, extra)
                cw = cyc_reduce(curve_word(C, Cc))
                for delta in (1, -1):
                    w1, n1 = twisted_arc_loop(P, C, c['a1'], Cc, delta)
                    w2, n2 = twisted_arc_loop(P, C, c['a2'], Cc, delta)
                    ok = (w1 == A1f and w2 == A2f)
                    print(f'eS={eS:2d} eN={eN:2d} extra={extra:2d} delta={delta:2d} curve={cw:8s} '
                          f'#x=({n1},{n2}) T(a1c)={w1:10s} vs {A1f:8s}  T(a2c)={w2:12s} vs {A2f:10s} {"MATCH" if ok else ""}')
