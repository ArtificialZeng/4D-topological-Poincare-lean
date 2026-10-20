# Explicit model of F_model = refPants ∪ band, curves, and pi_1 words via a cut system.
import cmath, math
PI = math.pi
RH = 1/32          # hole radius
RO = 8.0           # outer radius

def clamp01(t): return max(0.0, min(1.0, t))
def twCut(r): return clamp01((0.25 - r)/(3/16))
def rotCut(r): return clamp01((4 - r)/2)

class Params:
    def __init__(self, eS, eN):
        self.eS, self.eN = eS, eN
        self.e = eS*eN
    def bc(self, w): return w.conjugate() if self.eS == -1 else w

def holeTwist(c, om, q):
    return c + cmath.exp(1j*om*twCut(abs(q - c)))*(q - c)

def innerRotBy(P, phi, q):
    return P.bc(cmath.exp(-1j*phi*rotCut(abs(q)))*P.bc(q))

def sigI(th): return (th + 3*PI - 0.75)/4
def sigIII(th): return (9*PI - 0.75 - th)/4

def level_data(P, which):
    if which == 'floor':
        th = 2*PI - 0.25; AI = 0.0; conn = 0.0
    else:
        th = 0.25; AI = PI/2; conn = PI/2
    omI = -(P.eS*(AI + 2*sigI(th) - conn))
    omIII = -(P.eS*(PI + AI - 2*sigIII(th) - conn))
    return th, AI, conn, omI, omIII

def levelNormal(P, which, q):
    th, AI, conn, omI, omIII = level_data(P, which)
    q1 = innerRotBy(P, conn, q)
    # holeShear is the identity at both levels (holeMod = 1)
    q2 = holeTwist(-1, omIII, q1)
    return holeTwist(1, omI, q2)

def vR(th): return (th - PI + 0.75)/4
def vL(th): return (th - PI - 0.75)/4

def tube_u_range(which):
    if which == 'floor':
        th = 2*PI - 0.25
        uIII = vR(th); uI = PI - vL(th)        # tube A: u from uIII (hole III) to uI (hole I)
        return uIII, uI
    else:
        th = 0.25
        uI = PI - vL(th); uIII = vR(th) + 2*PI  # tube B: u from uI (hole I) to uIII (hole III)
        return uI, uIII

# band coordinates: ('B', phi, x), x in [-1,1]; x=-1 glued to hole I: 1+RH e^{i e phi}; x=+1 to hole III: -1+RH e^{-i e phi}
def holeI_pt(P, phi): return 1 + RH*cmath.exp(1j*P.e*phi)
def holeIII_pt(P, phi): return -1 + RH*cmath.exp(-1j*P.e*phi)

def rim_phi(P, u, inner): return P.eN*(2*u + (PI if inner else 0.0))
