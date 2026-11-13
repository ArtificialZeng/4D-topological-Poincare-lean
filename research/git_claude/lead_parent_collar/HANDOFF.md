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
