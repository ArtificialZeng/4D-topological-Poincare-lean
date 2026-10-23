# Original native clean columns on the same chosen source chart

Task: CX-ACTUAL-ORIGINAL-NATIVE-CLEAN-COLUMNS, integration contract `73a081909`.
Author: Codex, subagent `relative_three_stage_next`; no model-version inference.

## Mathematical result

`Poincare4D.ActualOriginalNativeCleanColumns.originalNativeCleanColumnsTarget_holds`
proves the frozen `originalNativeCleanColumnsTarget` with no extra theorem arguments.
`actual_original_native_clean_columns` states the entire original telescope explicitly.

The actual original ambient half-space-modeled four-manifold, two sphere-tube charts,
original arcs and matched Whitney collar, prepared disk and the same cleared sphere
produce one and the same source partial diffeomorphism `c` and open real neighborhood
`J` of `[-1,1]`. All preceding primitive conclusions remain: closedness of the cleared
sphere, smoothness and half-disk rank of the original global half-disk representative,
shared open boundary formula, full original fibers and source germs, and avoidance of
the cleared sphere by the open diameter.

On this SAME `c/J`, for every `t` in the CLOSED interval `[-1,1]`, the disk radial real
column, disk radial imaginary column and cleared-sheet imaginary column are linearly
independent in the actual native tangent space. These are genuine derivatives of the
specified original maps, not a new assumed clean frame.

## Proof mechanism

1. Reuse the original stationary source chart and its all-real formula
   `c.symm(t) = gammaL((t+1)/2)`. Shrink its open real neighborhood using the actual
   clearing source germs, exactly as in the earlier primitive producer. No second
   unrelated source chart is chosen.
2. Use the actual half-disk/radial tangent transport to identify the disk range with
   the original lens-disk plane and prove its rank. Use the original cleared-source
   chart tangent supplier to identify the cleared range with the original stationary
   sheet and prove its local smoothness and rank.
3. Apply the original CLOSED stationary sheet intersection theorem, including its
   independently established corner endpoint formulas.
4. Differentiate the genuine shared formula on the OPEN neighborhood `J` along the
   real axis, deriving equality of the first columns. Injectivity makes this common
   column nonzero. It lies in the intersection line, so its span equals the earlier
   original-arc-velocity span; no artificial numerical velocity factor is assumed.
5. Invoke the already proved three-column linear-algebra result.

## Retained original inputs and honest boundary

The target retains `RichBoundaryGeometry W`, the original sphere/arc conclusion,
`ProtectedGenericDisk W.collar F N`, and the explicitly named `BoundaryAgreement`
for the same cleared sphere and the actual round disk map. These are not silently
removed here. The separate original clearing assembler supplies that agreement in
its original-data application. This module adds no successful rank, clean-intersection,
common-column or endpoint assumptions.

The result supplies the native independence premise for the next actual local adapted
chart construction. It does not yet construct that chart, produce a prescribed
Whitney framing, an embedded Whitney disk, an ambient isotopy, the Disk Embedding
Theorem, infinite Casson standardness, or the final four-dimensional Poincare theorem.
No global smoothness of `cleared` is asserted: local smoothness is derived from its
actual source germ wherever used.

## Validation and provenance

Lean 4.35.0, actual source-bound compilation receipts; failed attempts retained.
Expanded raw type is checked definitionally equal to the frozen target and Main.
The owned declaration gate includes private/generated declarations and rejects new
axioms, unsafe/partial declarations, implementation replacements, or transitive axioms
outside `propext`, `Classical.choice`, and `Quot.sound`. The gate reports ALL 7 / PRIVATE 0 / GENERATED 1. All five owned modules compile
with exit code 0 and zero warnings; exact receipts are in `VERIFICATION.json`. This is author validation, not an independent semantic review.
No supplier was rebuilt and no foreign worktree/source was modified.

`environment/environment.json` preserves an inherited template's administrative
`task` label for receipt immutability; task authority and mathematical identity are
the present contract, `TARGET_FREEZE.json`, and `VERIFICATION.json`. The executable,
LEAN_PATH and all successful source/environment/object receipts are pinned.

Direct central proof pins: half-disk tangent transport `12a18690e0f69b790872046c87d000d9dfe99971`; cleared-source chart tangent `131bd0389ce3f7ccf06cafc73eb0c93dec15bd70`; closed stationary intersection `b43972ec0e688c1b998e2bd36ac55bb24788b97d`; three-column algebra `d3d6db5569f82ebce89633e1d83af3ceca40b408`.
