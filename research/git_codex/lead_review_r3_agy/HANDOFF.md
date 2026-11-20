# HANDOFF — LEAD-R16-AGY-REVIEW-R3

Scope: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_review_r3_agy`

## Deliverables
- `REVIEW_ROW34_R3.md` — independent review of `lead_row34_contract_r3` (Verdict: **ACCEPT WITH CHANGES**).
- `REVIEW_B2_R3.md` — independent review of `lead_h2_b2_chain_r16` R3 & R3b (Verdict: **REJECT** both `B2CStatementsR3.lean` files; **ACCEPT WITH CHANGES** `active_window/source/B2CStatementsR3b.lean` — active-window repair is **sound** and re-opens none of the four breaks).
- `REVIEW_H5_BELTS.md` — independent review of `lead_row11_frame_r16` (`frozen_h5_active_b_impossible`, `R11F.R2`, `h5TargetAt_of_leaves`, `LANE_STATUS.md`) against `H345Leaves.lean` / `H345Motion.lean` / `PortH6.ActionR4` (Verdict: **ACCEPT WITH CHANGES**).
- `SUMMARY.md` — ≤ 30-line executive summary of all verdicts, mandatory edits, and top three false leaves.

## Compiled Counter-Instance Probes
- `probe_row34/dev/probe/ReviewRow34Counter.lean` (run 007, exit 0, 13 s, zero `sorry`):
  - `restrictOrientedCharts`, `restrictRow3Geometry`, `not_capInteriorSmoothing_of_aspherical_nbhd`, `not_torusCompressionBridge_of_aspherical_nbhd` (chart-domain refutation of universal A9 cap/bridge targets).
  - `reparametrizeSubTower`, `vCrease_not_C1_halfSpace` (V-crease refutation of universal `graftTarget` over `TopologicalSubTower`).
- `probe_h5/dev/probe/ReviewH5Port.lean` (run 001, exit 0, 14 s, zero `sorry`):
  - `h345_h5Read_active_b_impossible` (`IsEmpty (H5ReadR4 Pk H)` at any active B tower, emptying `H345Certificate`).
  - `r2_port_legacy_support_impossible`, `h345_liveWholeMotion_legacy_support_impossible` (refutation of `R11FPort.lean:27` `hs` and `H345.LiveWholeMotionLeaf` on off-track B towers via `H45.Sanity.legacy_support_rejected`).

## Decisions Required by the Lead
1. **Row 3–4 R3:** Apply the chart-domain restriction to A9 cap/bridge and B4a, add block-interior smoothness (or canonical specialization) to `SubTower`/`graftTarget`, and add thinned-root provenance (or `actualGraft` specialization) to `Graft`/`graftPi1Target` before dispatching proofs.
2. **B2 R3b:** Promote `B2CStatementsR3b.lean` to a standalone pure-statements file with `REFREEZE_NOTE_R3b.md` + `B2CAuditR3b` and retire both `B2CStatementsR3.lean` files.
3. **H5 / H345 / H6:** Migrate `H345.H5ReadR4` and `PortH6.ActionR4` off `FinalBeltDataR4` to fixation-free `R11F.R2.BeltData`, replace legacy `K⁺`-only `LiveWholeMotionLeaf.support` / `WhitneyActionR3.Bsupport` with `BsupportR2`, and bind `R11F.R2` to canonical `R10F.H4R4.H4Output` / `H345.H4ReadR4`.
