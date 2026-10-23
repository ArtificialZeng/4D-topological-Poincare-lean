import sys
P, S = sys.argv[1], sys.argv[2]
s = open(P + '/I.lean').read()
doc = '''
/-!
# CL-ACTUAL-STAGE-POSITIVE-INJECTION: proof

For EVERY original `T` and `N`, root's SEALED glued `actualRay` (`f6be9c053`) is injective on `{p | p.2 ≠ 0}`.

1. **Reduction.** Root's `piece_cover` and `actualRay_local`: both base points are local pieces `indexIn i a`, and the
   rays are `stageBlock d v (localRay d v (a,s))`. Order the levels `d ≤ e` (`le_total`).
2. **Same level** (`same_level`, injective `stageBlock`). `localRay` is injective at positive times (`localRay_inj`):
   - below the top, root's `globalRay_injOn_positive` on the literal cut;
   - at the top, my `blockRay_inj_positive`.
3. **Adjacent level** (`adjacent_level`, then canonical `adjacent_block_equal_iff`). One `a₀` has parent value
   `explicitAttachMap a₀` and child value `correctedMark a₀`.
   - My `parent_reconstruct` and `child_global_reconstruct`/`child_block_reconstruct` (`71a2a46e9`) give rim bases
     `c`, `u` with `a₀ = radialMark s c = radialMark t u`.
   - `clock_unique` gives `s = t` and `c = u`.
   - `complete_corrected_seam` at `c` identifies the two Stage base points.
4. **Far levels** never meet (`far_levels`).

No injection, avoidance, seam-reconstruction, compatibility, MC, chart or framing premise. NOT claimed: avoidance,
cover and negative fields (root's), the full Stage MC, infinite Casson, DET, the original theorem.
-/
'''
s = s.replace('import PositiveSeamReconstruction\n', 'import PositiveSeamReconstruction\n' + doc, 1)
open(S + '/source/StagePositiveInjection.lean', 'w').write(s)
open(P + '/I.lean', 'w').write(s)
print('ok')
