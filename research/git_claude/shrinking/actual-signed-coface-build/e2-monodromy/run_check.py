# Reproduces the E2 window monodromy check (see E2-MONODROMY.md).
from twist import *
def candidate(P, extra):
    LN = lambda q: levelNormal(P, 'floor', q)
    uIII, uI = tube_u_range('floor')
    n = 397; z0, z1 = -1+RH+0j, 1-RH+0j
    q1 = Ppiece([LN(z0 + (z1 - z0)*k/n + 0.013j*math.sin(PI*k/n)) for k in range(n+1)])
    fs = rim_phi(P, uI, True); fe = rim_phi(P, uIII, True) + 2*PI*extra
    m = 389
    band = [('B', fs + (fe - fs)*k/m + 0.017*math.sin(PI*k/m), -1 + 2*k/m) for k in range(m+1)]
    return q1 + band + [q1[0]]
for eS in (1, -1):
    for eN in (1, -1):
        W, dl, sols = analyse(eS, eN)
        P = Params(eS, eN); C = CutSystem(P)
        f = floor_curves(P); c = ceil_curves(P)
        A1f, A2f = arc_loop_word(C, f['a1']), arc_loop_word(C, f['a2'])
        print(f'eS={eS:2d} eN={eN:2d} boundary={dl} monodromy Y={sols} Y(boundary)={[apply(Y, dl) for Y in sols]}')
        for extra in (-1, 1):
            Cc = candidate(P, extra)
            for delta in (1, -1):
                w1, _ = twisted_arc_loop(P, C, c['a1'], Cc, delta)
                w2, _ = twisted_arc_loop(P, C, c['a2'], Cc, delta)
                if w1 == A1f and w2 == A2f:
                    print(f'    EXACT: Y = twist along (floor C_cap trace + {extra:+d} band turn), insertion direction delta={delta:+d}'
                          f' ({"left" if delta < 0 else "right"} twist in the model orientation)')
