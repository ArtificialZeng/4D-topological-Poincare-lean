import sys
P, S = sys.argv[1], sys.argv[2]
s = open(P + '/Z.lean').read()
doc = '''
/-!
# CL-ACTUAL-TERMINAL-ATTACHING-CIRCLES: second step, the exact zero-time collision

For the SAME literal terminal circle `γ` (`(γ z).val = stageBlock T N N le_rfl v (coreCircle (T.sign N v) k z)`),
root's sealed `actualProjection` at the top level is the original block core retraction at time one
(`projection_val`: `actualRay_zero`, `actualRay_local`, top `localRay = blockRay`, `blockRay (b,0) = homotopyFun (1,b)`).

For a NEGATIVE kink (`T.sign N v k = true`) this is NOT injective:
- the circle's first half is the original local center arc `oldLocalCore true t` (canonical
  `coreProjection_first_half`, with `coreCircle_eq_original`);
- its local coordinates are `shear (s,0,0)` with `s = longitudinal true t = π/2 − 1/8 + t(π + 1/4)`. For `t = 1/4` and
  `t = 1/2`, `s` lies in the middle phase `[π/2, 3π/2]`, where `shear (s,0,0) = (0,s,s)` is the corner torus
  `‖z‖ = ‖w‖ = normalRadius`;
- the ACTUAL time-one axes retraction there is exactly `0` (`polar_equal_retraction_zero`), so both parameters map to
  the same local point (`local_collision`);
- hence `actualProjection (γ (1/8)) = actualProjection (γ (1/4))`, while `1/8 ≠ 1/4` in `loopCircle`.

No circle or ray is changed and no projection-injection input is used. Positive-sign ports are NOT treated here and
remain OPEN.
-/
'''
s = s.replace('import Poincare4D.LocalArcProjection\n', 'import Poincare4D.LocalArcProjection\n' + doc, 1)
open(S + '/source/TerminalZeroTime.lean', 'w').write(s)
open(P + '/Z.lean', 'w').write(s)
print('ok')
