"""Review aids only. Neither polygonal crossings nor the figure is Lean evidence."""
from pathlib import Path
import os
import json
import numpy as np

W = Path(__file__).resolve().parent
os.environ['MPLCONFIGDIR'] = str(W / 'evidence/matplotlib-config')
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

def coordinates(t, negative=False, delta=0., exponent=0, reflected=False):
    u = delta*np.cos(exponent*t)
    v = delta*np.sin(exponent*t) * (-1 if reflected else 1)
    x = (1+u)*np.cos(t)
    y = (1+u)*np.sin(t)
    alpha = 1.5*np.pi*x
    a = .5+y/8
    h = ((-1 if negative else 1)*x*y+v)/8
    return np.stack((a*np.cos(alpha), a*np.sin(alpha), h), axis=1)

def diagnostic(negative, exponent, reflected, n=1800):
    t = np.linspace(.000123, 2*np.pi+.000123, n, endpoint=False)
    s = t+.00021
    a = coordinates(t, negative)
    b = coordinates(s, negative, .01, exponent, reflected)
    da = np.roll(a, -1, axis=0)-a
    db = np.roll(b, -1, axis=0)-b
    det = lambda u, v: u[..., 0]*v[..., 1]-u[..., 1]*v[..., 0]
    crossings = []
    for start in range(0, n, 100):
        aa, dd = a[start:start+100, None, :], da[start:start+100, None, :]
        e = det(dd, db[None, :, :])
        d = b[None, :, :]-aa
        nz = np.abs(e)>1e-15
        la = np.divide(det(d, db[None, :, :]), e, out=np.full(e.shape, -1.), where=nz)
        mu = np.divide(det(d, dd), e, out=np.full(e.shape, -1.), where=nz)
        mask = nz & (la>0) & (la<1) & (mu>0) & (mu<1)
        for i, j in np.argwhere(mask):
            h = aa[i, 0, 2]+la[i, j]*dd[i, 0, 2]-(b[j, 2]+mu[i, j]*db[j, 2])
            crossings.append(dict(t=float(t[start+i]), s=float(s[j]),
                                  height_difference=float(h), sign=int(np.sign(e[i, j]*h))))
    return dict(negative=negative, exponent=exponent, reflected=reflected, samples=n,
                crossings=crossings, half_signed_sum=sum(x['sign'] for x in crossings)/2)

results = []
for negative in [False, True]:
    correction = 2 if negative else -2
    results += [diagnostic(negative, 0, False),
                diagnostic(negative, correction, False),
                diagnostic(negative, correction, True)]
(W / 'evidence/framing-diagnostic-recheck.json').write_text(json.dumps(dict(
    proof=False, scope='Numerical polygonal crossing diagnostic in an explicit annular cylindrical chart. No linking theorem in S3 asserted.',
    radius=.01, results=results), indent=2)+'\n')

fig, axes = plt.subplots(2, 2, figsize=(10, 8), layout='constrained', height_ratios=[3, 2])
t = np.linspace(0, 2*np.pi, 5000)
t0 = np.arccos(2/3)
for column, negative in enumerate([False, True]):
    ax = axes[0, column]
    p = coordinates(t, negative)
    ax.add_patch(plt.Circle((0, 0), .27, color='#f1f2f5'))
    ax.text(0, 0, 'annular\nhole', ha='center', va='center', color='#737780', fontsize=10)
    ax.plot(p[:, 0], p[:, 1], color='#183b61', linewidth=2.2)
    for tc in [t0, np.pi-t0, np.pi+t0, 2*np.pi-t0]:
        segment = coordinates(np.linspace(tc-.035, tc+.035, 100), negative)
        if coordinates(np.array([tc]), negative)[0, 2]>0:
            ax.plot(segment[:, 0], segment[:, 1], color='white', linewidth=7)
            ax.plot(segment[:, 0], segment[:, 1], color='#c24e38', linewidth=2.5)
    for upper in [False, True]:
        y = (-1 if not upper else 1)*np.sqrt(5)/3
        a = .5+y/8
        ax.annotate('y = '+('+' if upper else '−')+'√5/3', (-a, 0), (-.71, .12 if upper else -.16),
                    fontsize=9, arrowprops=dict(arrowstyle='-', color='#777'))
    ax.set_title('negative = '+str(negative).lower()+'; height '+('−xy/8' if negative else '+xy/8'))
    ax.set_aspect('equal')
    ax.set_xlim(-.76, .69)
    ax.set_ylim(-.67, .67)
    ax.axis('off')
    zoom = axes[1, column]
    for tc in [t0, np.pi-t0]:
        segment = coordinates(np.linspace(tc-.08, tc+.08, 400), negative)
        zoom.plot(segment[:, 0], segment[:, 1], color='#183b61', linewidth=2.2)
    for tc in [t0, np.pi-t0]:
        if coordinates(np.array([tc]), negative)[0, 2]>0:
            segment = coordinates(np.linspace(tc-.025, tc+.025, 200), negative)
            zoom.plot(segment[:, 0], segment[:, 1], color='white', linewidth=7)
            zoom.plot(segment[:, 0], segment[:, 1], color='#c24e38', linewidth=2.5)
    center = -(.5+np.sqrt(5)/24)
    zoom.set_xlim(center-.012, center+.012)
    zoom.set_ylim(-.11, .11)
    zoom.set_title('Upper crossing: horizontal zoom (red = higher)', fontsize=9)
    zoom.set_xlabel('a cos(α)')
    zoom.set_ylabel('a sin(α)')
fig.suptitle('Independent annular clasp — review aid, not a Whitehead recognition proof', fontsize=12)
fig.savefig(W / 'evidence/independent-annular-diagram.png', dpi=190)
plt.close(fig)
print([(r['negative'], r['exponent'], r['reflected'], r['half_signed_sum']) for r in results])
