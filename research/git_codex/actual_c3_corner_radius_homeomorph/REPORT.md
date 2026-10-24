# CX-RESUME-C3-RADIUS-HOMEOMORPH — AUTHOR VERIFIED

The original imported `Poincare4D.ActualC3CornerFormula.cornerRadii` has an explicit homeomorphism between the exact requested open source and image, including the corner r = 1/8. No smoothness assertion is made about its original coordinates.

## Frozen contract and actual result

Target freeze commit `cbd15a03b`, genuinely compiled `RadiusTarget-001` before Core.

- Source: `{(t,r) : ℝ × ℝ | 0 < t ∧ t < 1/4 ∧ 0 < r ∧ r < 1/4}`.
- Image: `{(a,b) | 3/32 < min a b ∧ min a b < 1/8 ∧ max a b < 1/4}`.
- Actual forward value: the imported `cornerRadii`, without redefinition.
- Actual inverse value: `(1 - 8 * min a b, 1/8 + (b-a)/(2 - 8 * min a b))`.
- Both sets open. Witnesses `(1/8,1/8)` and `(7/64,7/64)` independently verified in Target.
- `radiusHomeomorph : radiusSource ≃ₜ radiusTarget`.
- `radiusHomeomorph_apply` and `radiusHomeomorph_symm_apply` identify both functions by reflexivity.
- `radiusHomeomorphTarget_holds` has the literal frozen target type with no assumptions.
- `radiusHomeomorph_exact` consumes it through the unchanged raw consumer.

All names above are in `Poincare4D.ActualC3CornerRadiusHomeomorph`. Import `RadiusMain`; own objects must precede the supplier paths recorded in environment/environment.json.

## Proof mechanism

Split r ≤ 1/8 versus r ≥ 1/8, including equality in both. The original pair has minimum `(1-t)/8` and second-minus-first `(1+t)(r-1/8)`. These two quantities determine an ordered real pair. They yield both inverse identities. Strict source bounds yield precisely the requested image bounds; image bounds give a positive inverse denominator and strict source bounds. The forward map is continuous by max continuity. The inverse is continuous on the exact image because its denominator is positive. These proofs construct the actual subtype homeomorphism.

## Actual verification

Official pinned Lean 4.35.0. Final receipts: `RadiusTarget-001`, `RadiusCore-002`, `RadiusMain-001`, `AuditRadius-001`, each exit 0, zero warnings, no watchdog event. The first Core attempt failed on an openness proof and emitted tactic/deprecation warnings; that development record is preserved and not counted as a passing receipt.

Strict all-owned gate covers 44 declarations (0 private, 17 generated); transitive producer closure 13,337 constants. Only propext, Classical.choice, Quot.sound. No owned axioms, unsafe, partial or implementedBy; no unsafe constant in the producer closure. Gate checks the exact frozen producer type and actual use of the imported cornerRadii, radiusInverse and radiusHomeomorph. Source/log/object/environment digests checked against final receipts; see VERIFICATION.json. No redundant upstream recompilation.

## Mathematical scope and next consumer

Freedman 1982 printed pp.385/388: source-coordinate repair needed for the literal C3 parametrization. This result removes the elementary radius-coordinate obstacle, not the full immersed-surface construction. Root's `actual_c3_corner_source_chart` must transport these coordinates to the SAME glued original disk and show the SAME original map has the required native smooth/rank behavior. Global seam, negative sign, prescribed framing, Whitney disk/DET, Casson standardness and the whole Poincaré theorem are not supplied here. No input assumes those conclusions.

Status AUTHOR_VERIFIED; independent semantic acceptance is not claimed. No public push. Only the assigned new codex-3 scope was changed; the pre-existing untracked normal-quotient manifest was untouched.
