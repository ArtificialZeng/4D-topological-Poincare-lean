# CX-ACTUAL-PLUMBING-MAPPING-CYLINDER handoff

Proof commit: `457b8b907b45b4f9bd7712c577fdfe391948b613`.

Status: AUTHOR_VERIFIED. Original frozen target proved; this is authored work, not independent review. Official Lean 4.35.0, 9 final receipts, zero warnings, ALL 90 / private 0 / generated 20, exact raw/frozen target definition equality, standard-three-axiom and safety gates passed. Source-bound receipts: `VERIFICATION.json`; final audit: `build/AuditPlumbingCylinder-001.json` and `.log`.

Import `PlumbingCylinderFibers` or `PlumbingCylinderRaw` using this scope's `objects/`. Namespace `Poincare4D.ActualPlumbingMappingCylinder`.

Delivered:
- `signedPlumbingCylinder` and `_eq`: actual signed local positive boundary × `(0,1]` to the actual axes complement, with pointwise original reversed homotopy formula.
- `boundaryProjection`, `cylinderRealization`: exact original zero projection and continuous closed-time cylinder.
- `cylinderRealization_eq_iff`: full zero/positive fiber classification.
- `cylinder_port`, `cylinder_port_normal`, `actual_port_seam`: all actual signed port parameters, exact time-scaled normal coordinate and actual local/outside quotient coherence.
- `signedPlumbingCylinderTarget_holds` / raw `actual_signed_plumbing_cylinder`: no added success premise.

Next consumer: B's `actual_kinky_block_mapping_cylinder`, together with root's actual outside-normal cylinder. These author-compiled outputs are usable immediately. Whole finite block mapping-cylinder presentation, its further geometric control, arbitrary Casson standardness, DET and the original Poincare theorem remain unproved by this package.

All failed attempts are preserved; no supplier rebuilds, foreign scope edits, new model invocation or push. CD index released after this handoff commit; only this scope was staged.
