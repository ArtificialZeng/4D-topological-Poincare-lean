# Actual remaining disk charts

Immediate consumer: the entire OLD finiteSpanningDisk must have actual ambient
plane charts in its interior and half-plane charts on its original boundary;
then a coherent whole-disk normal neighborhood and whole attaching-torus pair.

Use the checked A6 caps/seams; do not rebuild them. Start with actual outer
boundary half-plane charts, because this is the part a phase-only family
cannot supply. In the actual outerMark chart use a real angular interval
around each original outer base point, and the genuine transverse normal map
`w=(u+i*v)*surfacePhase(outerBase z)`, with |u|,|v|<normalRadius/4. Negative u
is an ambient continuation beyond the disk boundary, positive u is the old
radial annulus, and varying v moves the original center. The whole old disk
must be characterized here by `v=0 and 0<=u`, excluding its outside graph
(normal norm=normalRadius), local piece (disjoint outer torus), and caps
(protected tube avoids entire outer collar). Invariance of domain then gives
an OPEN S3 chart and a literal half-plane, rather than a strip fixed at the
center. No moving filling radius is required for these local charts.

Continue to the outer-rim corner by joining the outside normal-circle graph
to the outer radial annulus in the actual parent boundary, retaining the rim.
Away from ports and closed tube, outside phase charts use unchanged base
and `surfacePhase(z)*exp(v)`. Local phase charts must use the literal
weighted angle increments `epsilon*weight(sigma)*v` and
`(1-weight(sigma))*v`; full signed closed-port equations must be retained.
These are concrete constructions to prove, not hypotheses/certificates.

The full coherent neighborhood and whole retained-torus comparison remain
unproved until all remaining charts/overlaps and the ambient extension exist.
