from model import *

N = 400  # samples per piece

def seg_pts(z0, z1, n=N): return [z0 + (z1 - z0)*k/n for k in range(n+1)]

def Ppiece(pts): return [('P', z) for z in pts]

def lin(a, b, t): return a + (b - a)*t

def x_of_u(u, uL, uR):
    # x = -1 at u = uL (hole I side), +1 at u = uR (hole III side), linear
    return -1 + 2*(u - uL)/(uR - uL)

def floor_curves(P):
    LN = lambda q: levelNormal(P, 'floor', q)
    uIII, uI = tube_u_range('floor')
    out = {}
    # a1: 8 -> 1+RH (real), rim (outer) u: uI -> uIII, -1-RH -> -8
    p1 = Ppiece([LN(z) for z in seg_pts(8+0j, 1+RH+0j)])
    band = [('B', rim_phi(P, u, False), x_of_u(u, uI, uIII)) for u in [lin(uI, uIII, k/N) for k in range(N+1)]]
    p3 = Ppiece([LN(z) for z in seg_pts(-1-RH+0j, -8+0j)])
    out['a1'] = p1 + band + p3
    out['a2'] = Ppiece([LN(z) for z in seg_pts(8j, -8j)])
    # c1: -1+RH -> 1-RH (real), rim (inner) u: uI -> uIII, back to start
    q1 = Ppiece([LN(z) for z in seg_pts(-1+RH+0j, 1-RH+0j)])
    bandc = [('B', rim_phi(P, u, True), x_of_u(u, uI, uIII)) for u in [lin(uI, uIII, k/N) for k in range(N+1)]]
    out['c1'] = q1 + bandc + [q1[0]]
    # c2: cross-section of tube A at the arch top
    utop = (uI + uIII)/2
    out['c2'] = [('B', 2*PI*k/N, x_of_u(utop, uI, uIII)) for k in range(N+1)]
    # junction checks
    chk = [(p1[-1][1], holeI_pt(P, band[0][1])), (holeIII_pt(P, band[-1][1]), p3[0][1]),
           (q1[-1][1], holeI_pt(P, bandc[0][1])), (holeIII_pt(P, bandc[-1][1]), q1[0][1])]
    for a, b in chk: assert abs(a - b) < 1e-9, (a, b)
    return out

def ceil_curves(P):
    LN = lambda q: levelNormal(P, 'ceil', q)
    uI, uIII = tube_u_range('ceil')
    hI = P.bc(1j)   # ceiling hole I position
    out = {}
    out['a1'] = Ppiece([LN(z) for z in seg_pts(8+0j, -8+0j)])
    p1 = Ppiece([LN(z) for z in seg_pts(8*hI, (1+RH)*hI)])
    band = [('B', rim_phi(P, u, False), x_of_u(u, uI, uIII)) for u in [lin(uI, uIII, k/N) for k in range(N+1)]]
    p3 = Ppiece([LN(z) for z in seg_pts(-(1+RH)*hI, -8*hI)])
    a2 = p1 + band + p3
    if abs(a2[0][1] - 8j) > 1e-9: a2 = list(reversed(a2))
    assert abs(a2[0][1] - 8j) < 1e-9
    out['a2'] = a2
    ubot = (uI + uIII)/2
    out['c1'] = [('B', 2*PI*k/N, x_of_u(ubot, uI, uIII)) for k in range(N+1)]
    q1 = Ppiece([LN(z) for z in seg_pts(-(1-RH)*hI, (1-RH)*hI)])
    bandc = [('B', rim_phi(P, u, True), x_of_u(u, uI, uIII)) for u in [lin(uI, uIII, k/N) for k in range(N+1)]]
    out['c2'] = q1 + bandc + [q1[0]]
    chk = [(p1[-1][1], holeI_pt(P, band[0][1])), (holeIII_pt(P, band[-1][1]), p3[0][1]),
           (q1[-1][1], holeI_pt(P, bandc[0][1])), (holeIII_pt(P, bandc[-1][1]), q1[0][1])]
    for a, b in chk: assert abs(a - b) < 1e-9, (a, b)
    return out
