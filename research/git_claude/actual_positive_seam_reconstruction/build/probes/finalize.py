import sys
P, S = sys.argv[1], sys.argv[2]
s = open(P + '/Q.lean').read()
doc = '''
/-!
# CL-ACTUAL-POSITIVE-SEAM-RECONSTRUCTION: proof

The inverse half of my committed radial rim formulas (`29618909f`, same `radialMark`). At strictly positive time, an
ACTUAL hit of the original solid torus by an original ray comes from a rim base, with the SAME time and every angular
parameter. The only hypotheses are the point equality and `t ≠ 0`.

- **Normalization** (internal). For a point `a` with nonzero normal:
  - `clock a := ‖a.2‖ / normalRadius ≠ 0` (`clock_ne_zero`);
  - `rimBase a := (a.1, (normalRadius/‖a.2‖) • a.2)` lies on the rim (`rimBase_mem`);
  - `radialMark (clock a) (rimBase a) = a` (`radialMark_rimBase`).
- **Nonzero normal.** Apply the FORWARD formula (`parent_seam`, `child_block_seam` or `child_global_seam`) at
  `(rimBase a, clock a)`, then actual positive-time injectivity:
  - root's `globalRay_injOn_positive` (sealed `GlobalPortCylinder`);
  - or the block MC's `positiveRay_injective` through `blockRay_positive` (`blockRay_inj_positive`).

  This gives `b = b'` and `t = clock a`.
- **Zero normal** (impossible). The hit point is an actual spine point:
  - the corrected mark: the core boundary circle ⊆ core (`correctedMark_zero_mem_core`);
  - the explicit attaching map: the tube's zero-normal circle `center = 0` is the port ray at time `1`
    (`attach_zero_mem_spine`).

  This contradicts root's `globalRay_time_zero_of_core` or the block `positiveRay_away`.
- **Clock uniqueness** (`clock_unique`). Normal norms give `s·normalRadius = t·normalRadius`, so `s = t`; then cancel the
  nonzero scalar `t`. The hypothesis `s ≠ 0` is not needed, since `s = t` is derived.

No replacement marking, abstract MC, saturation, reconstruction or success input. NOT claimed: the Stage positive-time
injectivity (root's), the full Stage MC, framing, infinite Casson/DET/product, the original theorem.
-/
'''
s = s.replace('import GlobalPortCylinder\n', 'import GlobalPortCylinder\n' + doc, 1)
open(S + '/source/PositiveSeamReconstruction.lean', 'w').write(s)
open(P + '/Q.lean', 'w').write(s)
print('ok')
