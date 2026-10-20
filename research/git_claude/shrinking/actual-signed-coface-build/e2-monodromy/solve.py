from words import *
from itertools import product

def apply(Y, w):
    out = []
    for l in w:
        if l in Y: out += list(Y[l])
        else: out += list(inv_word(Y[l.swapcase()]))
    return reduce_word(out)

def inv_word(w): return ''.join(inv(l) for l in reversed(w))

def analyse(eS, eN, phik=0.9):
    P = Params(eS, eN); C = CutSystem(P, phik=phik)
    f = floor_curves(P); c = ceil_curves(P)
    W = {}
    W['a1f'] = arc_loop_word(C, f['a1']); W['a2f'] = arc_loop_word(C, f['a2'])
    W['a1c'] = arc_loop_word(C, c['a1']); W['a2c'] = arc_loop_word(C, c['a2'])
    W['c1f'] = cyc_reduce(curve_word(C, f['c1'])); W['c2f'] = cyc_reduce(curve_word(C, f['c2']))
    W['c1c'] = cyc_reduce(curve_word(C, c['c1'])); W['c2c'] = cyc_reduce(curve_word(C, c['c2']))
    gam = [('B', 2*PI*k/N, 0.0) for k in range(N+1)]
    W['gamma'] = cyc_reduce(curve_word(C, gam))
    dl = reduce_word(bpath_word(C, B0, B0 + 2*PI - 1e-9, True))
    # solve Y(a1c) = a1f, Y(a2c) = a2f over short words for Y(a), Y(b)
    letters = 'aAbB'
    def words_upto(n):
        res = ['']
        for L in range(1, n+1):
            for t in product(letters, repeat=L):
                w = ''.join(t)
                if reduce_word(w) == w: res.append(w)
        return res
    cand = words_upto(4)
    sols = []
    for ya in cand:
        if not ya: continue
        for yb in cand:
            if not yb: continue
            Y = {'a': ya, 'b': yb}
            if apply(Y, W['a1c']) == W['a1f'] and apply(Y, W['a2c']) == W['a2f']:
                sols.append(Y)
    return W, dl, sols

if __name__ == '__main__':
    for eS in (1, -1):
        for eN in (1, -1):
            W, dl, sols = analyse(eS, eN)
            print('eS', eS, 'eN', eN, 'boundary', dl, W)
            for Y in sols:
                print('   Y =', Y, ' Y(boundary) =', apply(Y, dl),
                      ' Y(c1c)~c1f', same_conj(apply(Y, W['c1c']), W['c1f']) or same_conj(apply(Y, W['c1c']), inv_word(W['c1f'])),
                      ' Y(c2c)~c2f', same_conj(apply(Y, W['c2c']), W['c2f']) or same_conj(apply(Y, W['c2c']), inv_word(W['c2f'])))
