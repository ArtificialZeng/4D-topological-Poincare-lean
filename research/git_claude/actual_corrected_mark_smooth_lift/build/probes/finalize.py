import sys
P, S = sys.argv[1], sys.argv[2]
s = open(P + '/L.lean').read()
doc = '''
/-!
# CL-ACTUAL-CORRECTED-MARK-SMOOTH-LIFT: proof

The child-side B2 supplier: the ORIGINAL corrected solid-torus marking in the SAME actual outside coordinates.

- **Smooth lifts.** `lift m (t,w) = (t, e^{2πi m t} w)` is `ContDiff ℝ ∞` on all of `ℝ × ℂ`
  (`contDiff_circleExp` through `Circle.coe_exp` and `Complex.contDiff_exp`). `lift (-m)` is its two-sided inverse
  (`Circle.exp_add`).
- **Smooth physical pair.** `physical sign = (outerRadius n • e^{2πit}, (lift (correction sign) (t,w)).2)` is
  `ContDiff ℝ ∞`.
- **Literal marking.** These consume the canonical formulas; `closedSolidTorusTwist` is not reproved.
  - `twist_base`: `markingTwist_base`, `circleCoordinate_symm_coe`, `phaseCoordinate_real`.
  - `twist_normal`: `markingTwist_normal_parameter`, `phaseCoordinate_real`, `Circle.exp_intCast_mul`.
- **Representative.** `correctedMark = outsideInclusion ∘ FiniteKinkPorts.outerMark ∘ markingTwist` holds by `rfl`.
  Its physical pair is `physical sign (t,w)`.
- **Radius and boundary.** Preserved, by `markingTwist_norm` and `markingTwist_boundary_iff`.

NOT claimed: a smooth structure on the concave-boundary Stage, K1 reference zero framing, K3 relative Euler
identification, Whitney/DET, Casson standardness, 4.3.
-/
'''
s = s.replace('import Mathlib.Analysis.SpecialFunctions.ExpDeriv\n', 'import Mathlib.Analysis.SpecialFunctions.ExpDeriv\n' + doc, 1)
open(S + '/source/CorrectedMarkSmoothLift.lean', 'w').write(s)
open(P + '/L.lean', 'w').write(s)
print('ok')
