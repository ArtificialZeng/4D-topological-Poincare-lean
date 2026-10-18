# Fixed round-three construction

The consumer is the same actual full setwise solid-torus pair on
`FiniteSingleCancellation.Filled sign`. It is not yet proved. All earlier
rounds remain frozen. This file records a particular construction being
attempted; no existence assertion below is an input certificate.

The construction is compression of an actual once-punctured-torus page in
the parent boundary, followed by a normal neighborhood of the resulting disk
in the filled sphere. The full original outer solid torus must be retained.

1. On the local crossing, put `epsilon = +1` for false and `-1` for true,
   and `c = pi` for false and `0` for true. With the EXISTING physical local
   angles `(alpha,beta)`, the page is `beta + epsilon*alpha = c` modulo `2*pi`.
   The literal local tube coordinates satisfy
   `beta + epsilon*alpha = c + v`; hence its real diameter `v = 0` is the
   intended page strip. This must be verified on the actual tube, including
   both ports, rather than inferred from its core.
2. On the actual outside pair-of-pants, try a unit normal phase graph `f(z)`.
   On BOTH inner circles its value must be
   `exp(i*c) * phase(z-center)^(-epsilon)`. Along the outside generator strip
   it must equal the EXISTING `exp(i*normalAngle(t,u,0))`. Add the radial
   normal segment in the actual outer marking to end at its core. This is
   intended to give an embedded once-punctured torus containing the entire
   real-diameter annulus of the actual tube. Its construction and global
   embedding have not been established.
3. Remove that real-diameter annulus together with the open attaching tube.
   In the actual attached zero-kink child, cap the two resulting longitude
   circles by the full disks at normal parameters `+r` and `-r`. Their whole
   boundary equations, including the transverse-circle parameter of the
   surgery torus, are checked in `ActualSurgeryBoundary.lean`.
4. Only after proving that this gives a locally flat embedded disk in the
   filled S3, construct its three-dimensional normal neighborhood containing
   the whole retained torus. A sphere homeomorphism with that full torus image,
   and then its Alexander extension, would complete the target. Neither map
   is supplied by the roof-torus completions.

This route does not require an unknown pair homeomorphism to preserve the
current co-core or the old cancellation coordinates. A chart on the known
unmarked ball is used solely to check that the actual replacement boundary
solid torus and compression caps really lie in its sphere.
