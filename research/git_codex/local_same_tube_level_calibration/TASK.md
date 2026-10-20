# CX-LOCAL-SAME-TUBE-LEVEL-CALIBRATION

Exclusive Codex scope research/git_codex/local_same_tube_level_calibration/.
No Git/index/Engine, old16/old tube/reference/other-writer source changes or
old module rebuild. Use actual existing RegularArcTube and real smooth IFT bank.

Inputs: original Euclidean4 smooth T2 M, actual T:RegularArcTube D p q,
smooth f:M->Real, t0∈Icc01 and real deriv(fun t=>f(T.center t))t0 !=0.
Produce genuine C∞ PartialDiffeomorph Psi:ArcModel->ArcModel around(t0,0),
epsilon>0,r>0, whole |t-t0|<epsilon, normv<=r rectangle in its real source,
forall z in source Psi z∈SAME T.chart.source, (Psi z).2=z.2 and
f(T.chart(Psi z))=f(T.center z.1), and Psi(t,0)=(t,0) throughout the interval.
Thus compose Psi with SAME old chart; never reselect T or its core/normal frame.
No desired retiming/inverse/frame/block-invertibility/rectangle input.

Actual method: G=(f∘T.chart,normal) smooth only on true open oldchart.source.
Prove its block derivative injective from nonzero actual axis derivative, then
surjective by actual finite dimension, hence invoke real smooth IFT. Construct
H=(f∘T.center,normal) from scalarIFT, and Psi=H.trans G.symm on its actual
common open source. Derive normal/height laws from true inverse, axis equality
from actual injectivity and exact old T.axis, and uniform positive small
rectangle from genuine openness. No partly defined map is globally smooth.

Consumer: locally neat original fixed-level tube foot with SAME normal labels.
Global endpoint stitching, full relativehandle, Whitney framing/DET, product
and original Poincare completion remain separate. Read contract integration/
coord/dispatch/local-same-tube-level-calibration/BRIEF.md. Parent-supplied old
tube source commit d74fcc3 is consumed without Git verification or rebuild.
