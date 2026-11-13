# HANDOFF — LEAD-CL-PARENT-COLLAR (2026-11-13) — FINAL

Original theorem: INCOMPLETE. Nothing here constructs a ParentCollar / SeamCollar / SmoothStage.

## Status per deliverable
1. PLAN.md — corrected parent-collar formula (trace branch, junction formula), estimate E, why it gives
   injectivity / open image / smooth inverse / boundary. DONE (design; status words inside).
2. source/PCollStatements.lean — frozen, official PCollStatements-001 exit 0, STATEMENT_FREEZE.sha256.
3. PCollEstimate-001 (E), PCollInj-001 (injectivity), PCollHomeo-001 (open image + continuous inverse of the
   corner map), PCollSanity-001 — all exit 0.
4. PCollAudit-001 exit 0 (throwing audit), REPORT.md, this file.

## Proved (exact names, namespace Poincare4D.ParentCollarLead)
pcollEstimate_holds : pcollEstimateTarget; pcollInj_holds : pcollInjTarget;
pcollCornerHomeo_holds : pcollCornerHomeoTarget; collarRealR_zero, jLocalR_zero, jWeightR_zero, jPolarR_zero,
regDepth_core, regDepth_pos_annulus.

## Open (frozen Props, uninhabited) and sizes for a Codex worker
| target | lines | notes |
|---|---:|---|
| admissible profile exists (`IsProfile λ δ (1/4) κ`) | 60–120 | `c·smoothTransition((s−δ)/ε)`; Lipschitz by compactness |
| `pcollCornerSmoothTarget` | 300–500 | C^∞ of `collarCoordR` on `regRegion`; derivative invertible (triangular + contraction ≤ 1/2); IFT inverse = `cornerQ` (PCollHomeo) |
| `pcollA3OutsideTarget` | 150–250 | `gammaJacobian_holds`, `∂ normalAngle/∂ Im ζ = 1`, IFT |
| `pcollA3JunctionTarget` | 600–1000 | adapt `JunctionBlend.strong_mono` with `D̃`; compute `c_J`; design-level risk |
| A1 corner chart as open embedding of the block (needed to transport the corner result) | 200–300 | `collarRadialInv` |
| `pcollA2Target` (assemble `ParentCollar`: regions, continuity at the core, periodicity, off-tube margins at `δ+ε`) | 500–800 | tube separation at `δ+ε` UNVERIFIED |
| `pcollParentHalfTarget` (plug into frozen `SeamCollar.parent`/`seam`/`parentChart_*`) | 200–300 | needs A0 |

Key lemma names to reuse: `cornerFwd`, `collarCoordR_eq`, `cornerInv_fwd`, `fwd_inv`, `cornerInv_re_lip`,
`regDepth_lip`, `phi_lip`, `rStar`, `cornerQ`, `image_slab`, `cornerQ_left`, `continuous_cornerInv_comp`.
Probe/receipt hygiene: no failed official builds; 13 failed probes total (max 9 in one lineage).

# REVISION 2 (started 2026-11-13)
Status: step 0 — reading review. Revision-1 files untouched.
- R2 step 1 design chosen: in the junction box subtract phi(X)*(D̃ − D) from the BASE radius row of jLocalR (phi = cutoff at scale eta0 ≫ κ), so the radial jump is s(2R−3/2)X + D̃ (same depth as the width). Numeric check in dev/num/ next.
- R2 step 1 numerics DONE: dev/num/jcone2.py (+_out.txt), jcone2_more.py (+_out.txt). Rev1 positive sign: det sign changes and 87 collisions (reproduces review); rev2 all four (sign, junction): constant det sign, 0 collisions. Next: Lean 1D/2D lemma PCollConeModel.
- R2 item 1 Lean: source/PCollConeModel.lean (coneModel_strictAnti, both signs, 2D injectivity) — see build/PCollConeModel-*.json.
- R2 item 2: source/PCollStatementsR2.lean frozen (STATEMENT_FREEZE_R2.sha256); rev-1 file unchanged (hash re-checked).
- R2 sanity: source/PCollR2Sanity.lean (core preservation of jPolarR2 for every profile; untouched off the box) — build/PCollR2Sanity-*.json
- R2 audit: source/PCollAuditR2.lean — build/PCollAuditR2-*.json. Next: PLAN_R2.md (DAG), REPORT.md.

## REVISION 2 — FINAL STATUS
- Item 1 DONE: redesign (jCut·(D̃−D) in the base radius), numerics dev/num/jcone2*.py (+ outputs), Lean model lemma PCollConeModel-001 exit 0.
- Item 2 DONE: PCollStatementsR2-001 exit 0, STATEMENT_FREEZE_R2.sha256 (86fce1c4…); PCollR2Sanity-001 exit 0. Accepted theorems unchanged (corner map unchanged).
- Item 3 NOT PROVED (estimate 1050–1600 lines): DAG J0–J4 in PLAN_R2.md §3 for a Codex worker.
- Item 4 DONE: PCollAuditR2-001 exit 0; REPORT.md (revision 2 section); PLAN.md erratum.
- Open (frozen, uninhabited): pcollA3JunctionTargetR2, pcollA2TargetR2, pcollParentHalfTargetR2, pcollCornerSmoothTarget, pcollA3OutsideTarget. Superseded: pcollA2Target, pcollA3JunctionTarget, pcollParentHalfTarget.
- Original theorem INCOMPLETE.
