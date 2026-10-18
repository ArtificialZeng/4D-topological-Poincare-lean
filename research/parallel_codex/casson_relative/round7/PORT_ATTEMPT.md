# Exact remaining closed-port construction (not yet proved)

Immediate consumer: ambient plane charts at the two whole old page/port
circles off the closed attaching tube, then a formal complete cover together
with A6 and the checked round-seven charts. This is an attempted positive
construction, not a neighborhood input or a full-pair obstruction.

The actual canonical `GlobalPlumbingBoundarySeam.boundarySeamChart negative b`
is an open embedding from its literal annulus times the radius-normal circle
into the original plumbing boundary. Its low branch is the actual signed
local tube; its high branch is the actual outside piece. Both full port
faces agree in the original quotient. Reuse it rather than a new seam model.

Let p=portRadius=1/4, w=BoundarySeam.width=1/32, and

```
A = {x : Complex | p-w < |x| < p+w}
q(x) = max(p,|x|)/|x| * x
Z_b(x) = center(b) + q(x)
P_b(x) = GeneratorOutsideSurface.surfacePhase negative (Z_b(x)).
```

The base Z_b(x) is an actual outside-base point: p<=|q(x)|<p+w,
|Z_b(x)|<1+p+w<3, and its distance from the other center is at least
2-(p+w)>p. No Tietze or extension witness is needed here. All denominators
are positive on A. Hence P_b is an explicit continuous phase on the whole
annulus.

For |x|>=p, q(x)=x, so P_b is exactly the actual outside page phase. For
|x|<=p, q(x)=p*phase(x), and the existing WHOLE `surfacePhase_port` equation
must give

```
P_b(x) = exp(phaseConstant) *
  (if negative then phase(x) else phase(x)^(-1)).
```

That is exactly the old local Hopf page's normal phase at x. The remaining
Lean proof must retain both signs and the signed swap for b=true; it must
not merely check the central tube arc. On the low branch this phase field
uses a fixed first angular coordinate; its Hopf phase is nevertheless the
same `phaseConstant+epsilon*v` as the already proved weighted local chart.
The base/tangential coordinate changes on overlaps must be calculated,
rather than declaring that both parametrizations coincide.

Now the candidate actual map is

```
(x,v) -> boundarySeamChart negative b
  (x, normalRadius * P_b(x) * exp(v)),  |v|<1.
```

Its v=0 slice must be proved equal to the ENTIRE old marked page in this
source: use the high branch's outside graph equation and the low branch's
actual Hopf product. The old full port equation identifies them at |x|=p.
The map is injective by the existing seam-chart injection, its unchanged
base x, and small-interval exponential injection. Restrict its open source
away from the actual closed attaching tube, compose the proved sphereParent,
and apply the already used invariance-of-domain construction. Every such
new open chart must satisfy membership in the entire old finiteSpanningDisk
iff its transverse coordinate is zero. These steps have NOT been completed
in round seven and are not reported as a theorem.

A formal coverage proof must then classify kept points on the closed tube
as the original real-end seam points already in A6's cap charts, and combine
the old complete compact piece cover with all actual charts. Finally a
coherent whole-disk product/normal neighborhood must be constructed from
these compatible charts, including its boundary half-plane charts. A list
of local charts alone must not be renamed a coherent normal neighborhood.
Full retained closed solid-torus comparison and an actual S3 map/inverse
remain after that. No framing or Casson standardness is inferred here.
