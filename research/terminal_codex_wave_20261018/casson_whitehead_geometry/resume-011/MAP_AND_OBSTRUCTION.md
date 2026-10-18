# Constructed formulas and exact failure of globalization

Put sigma=0 or1 for the side, eps=1 or-1 for the original plumbing sign,

    h(t)=min(1,8*min(t,1-t)),
    k_b,s(t)=eps*(4/3)*(t-sigma-h(t)*(t-1/2)).

The first constructed homeomorphism of R×C is

    P_b,s(X,Y+i c) =
      (sigma+3X/4, 1/2+Y/8+i*(k_b,s(sigma+3X/4)*Y-c)/8).

Its actual inverse is

    X=(4/3)*(t-sigma), Y=8 Re(w)-4,
    c=k_b,s(t)*Y-8 Im(w).

The polar normal chart is a homeomorphism from
Circle × {v:C | -1<Re(v)} to {(X,Y+i c) | X+iY != 0}, with

    X+iY=(1+Re(v))*q, c=Im(v),
    q=(X+iY)/|X+iY|, v=(|X+iY|-1)+i c.

This controls the whole normal disk, not just its central curve. Composing
these formulas gives exactly the pre-existing mixedBand on every original
Band parameter. whole_band_recovery proves the full inverse on that SAME
mixedBand.

The physical source reader first applies the inverse of the original
signedSwap when side=true, then divides both complex coordinates by the norm
of the first, and rescales the normal by2/25. Thus it cancels the actual
positive Euclidean normalization in the cross-gauge boundary formula.
original_physical_band_placement is the resulting literal equality on
boundaryMap(originalBallBand), for both signs and sides and ALL disk points.
No formula for the chosen dumbbell straightening is used.

This first formula cannot be used on both complete feet: at the actual
first foot parameter y=0,n=0 it gives t=-3/4. The theorem
first_foot_time_obstruction proves that exact value.

The second construction replaces x by the corner coordinates

    (u,d)=(max(x,0),min(x,0)), inverse x=u+d,
    u>=0, d<=0, u*d=0.

Use common signed x=orientation(side)*X, t=sigma+orientation(side)*3u/4,
and the same invertible transverse formula with coefficient k_b,s(t).
This is bentPlacement, an actual homeomorphism R×C ≃ Corner×C with inverse.
It agrees with the entire mixedBand, including every rim point. On x<=0 it
has t=sigma and the identical normal formula on BOTH feet,

    w=1/2+Y/8-i*c/8.

normalizedFootInput_common proves that both ORIGINAL normalized full feet
indeed provide the same (X,Y,c), using original signedSwap and the fixed
commonFootPhase. bentPlacement_actual_full_foot proves the complete formula.
This repairs the time defect, but it does not solve the foot placement.

The residual failure is exact and uniform. For every original foot point,
Y comes from base(footTorus p), hence |Y|<=101/100. The candidate foot normal
therefore has Re(w)>=37/100. In contrast the actual RBody contains (r,w)=(1,0),
the zero-normal point used by the reference generator. Surjectivity alone
rules out ANY whole-foot homeomorphism retaining this attempted normal
formula. no_whole_foot_with_attempted_normal is a compiled theorem, with no
recognition or linking assumption. The attempted chart cannot be treated as
a global G, even though its entire band restrictions and coordinate inverse
are correct.

# Next construction still required

A new extension must change the transverse placement on the opposite
half-circles of the two whole feet, while preserving the complete retained
band disks and their rims. Merely clipping time or introducing inward radial
depth cannot fix the proved normal-coordinate range obstruction.

The explicit source foot is (y,n) in [-3,3]×D(1/8). Its end disks are y=+/-3;
its actual generator disk is

    y(u)=(7/16)cos(u/2)-u/4,
    n(v)=(1/8)exp(i*(pi/2+v)).

The next smaller geometric construction, if working through a foot map,
would be a single whole-ball map T from this actual cylinder to the actual
radial cap: both entire end disks must land in the fixed target end disks,
and the entire finite generator disk must land in the actual reference
generator disk with an explicitly extendable disk action. The latter action
need not be the identity. T must also send the whole cylinder rim to the
cap boundary. None of these restrictions may be inferred from a chosen
one-disk straightening. They must be made compatible with the band placement
and its ambient complement extension; a foot map alone would still not prove
recognition.

The native JordanDiskMove machinery can move planar Jordan disks with support
in a proved connected open region; native smooth isotopy extension needs an
actual isotopy and embedding/velocity hypotheses. Neither provides this
simultaneous thick relative comparison without further geometric construction.
No such theorem is assumed here, and no new smooth atlas is introduced.

This run does not close the requested ambient map. There is no contradiction
to the accepted finite comparison, independent candidate, or original theorem.
