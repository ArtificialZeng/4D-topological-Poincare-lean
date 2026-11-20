# Round 16 Independent Review Summary (Row 3–4 R3, B2 R3/R3b, H5 Belts)

## Verdicts
1. **Row 3–4 R3 (`lead_row34_contract_r3`):** **ACCEPT WITH CHANGES** — core records and B4b/B7a/B8a proofs are sound, but universal A9 cap/bridge, B4a, B7b, and B7c quantify over degenerate/false inputs (only `SubTower`, `RestrictedTower`, `CollarTorusPush` have unconditional actual inhabitants).
2. **B2 Collar-Band (`lead_h2_b2_chain_r16`):** **REJECT** both `B2CStatementsR3.lean` files (whole-collar `G.V = S.V` makes `B2S7R3` vacuous at physical horizontal marks); **ACCEPT WITH CHANGES** `active_window/source/B2CStatementsR3b.lean` — `B2CActiveStripBand` is **sound** and re-opens none of the four breaks.
3. **H5 Belts (`lead_row11_frame_r16`):** **ACCEPT WITH CHANGES** — `frozen_h5_active_b_impossible` is 100% genuine on actual active B towers (and empties `H345.H5ReadR4`) and `R11F.R2.BeltData` is right, but `R11F.R2` does not yet feed `H345`/`PortH6` and legacy `K⁺`-only whole-motion support remains refuted.

## Mandatory Edits
- **Row 3–4 (`R3CRow3.lean:31,33`; `A9AGlobalWindows.lean:145-147,205-218`):** Restrict `torusCompressionBridgeTarget`, `CapInteriorSmoothingTarget`, `ParallelCapWhitneyPairingTarget` to `E` with interior chart coverage / `RootChartsCompatible`, or dispatch only on the chosen compatible `E`.
- **Row 3–4 (`R3CRow3.lean:65,90-94,101-105`):** Add interior chart coverage / `RootChartsCompatible` to `lemma31MovesTarget`/`lemma31Target` (and add `0 < (crossings a).count` to `MovedCores` to avoid Wall `μ` in B5).
- **Row 3–4 (`R3CGraft.lean:20,43-46,49-62`):** Add block-interior smoothness to `SubTower` (or specialize `graftTarget` to `B7A.topologicalSubTower`), and add thinned-root provenance to `Graft` (or specialize `graftPi1Target` to `actualGraft`).
- **Row 3–4 (`R3CCollars.lean:41-42`):** Fix stale doc-comment claiming boundary tangent planes.
- **B2 (`active_window/source/B2CStatementsR3b.lean:1`, `active_window/`):** Make R3b a standalone pure-statements file (inlining `AdmissibleInputR3`, `AdmissibleState`, `B2CActiveStripBand`), add `REFREEZE_NOTE_R3b.md` + throwing `B2CAuditR3b`, and complete compiled `OneCrossing` + nonempty-`A.side` non-vacuity checks.
- **H5 (`H456H6.lean:269,272`; `H345Motion.lean:45,48,70-75`; `R11FPort.lean:26-57`):** Migrate `PortH6.ActionR4` and `H345.H5ReadR4` to fixation-free `R11F.R2.BeltData`/`FinalPairing`; replace legacy `K⁺`-only `support` with `BsupportR2`; drop legacy `RemainingGeometryR3.whitney_formula` for `WhitneyFormulaLeaf`; derive whole-motion `hb`/`hl` from Casson + Whitney laws.
- **H5 (`R11FLeavesR2.lean:15`; `R11FFrameR2.lean:15`):** Re-index `R11F.R2` on canonical `R10F.H4R4.H4Output`/`H345.H4ReadR4` (completing `R11FCanonicalH5`) and decide `XJoined.transported_sheet` (`R11FLeaves.lean:115-117`) vs post-B `XDisk`.

## Three Leaves Most Likely to Be False (Compiled Probes)
1. **`Row34R3.graftTarget` (`R3CGraft.lean:49-53`):** Non-smooth topological `SubTower` reparametrization (`reparametrizeSubTower`) puts a V-crease `{x₃ ≤ |x₀|}` on `∂⁺(J a)` off the depth-0 seam collar (`pasted_off_strip`), refuted by `vCrease_not_C1_halfSpace` (`probe_row34/dev/probe/ReviewRow34Counter.lean`).
2. **`Row34R3.CapInteriorSmoothingTarget` / `torusCompressionBridgeTarget` (`A9AGlobalWindows.lean:145,205`):** Restricting `E.charts.regular` to an aspherical neighborhood of `E.core ∪ E.torus` refutes both (`restrictRow3Geometry`, `not_capInteriorSmoothing_of_aspherical_nbhd`, `not_torusCompressionBridge_of_aspherical_nbhd`).
3. **`H345.LiveWholeMotionLeaf` (`H345Motion.lean:70-75`) / `R11FPort` `hs` (`R11FPort.lean:27`)** (and un-migrated `H345.H5ReadR4` / `H345Certificate`): Legacy `K⁺`-only support is refuted on off-track B towers (`ReviewH5Port.h345_liveWholeMotion_legacy_support_impossible`, `r2_port_legacy_support_impossible`, `h345_h5Read_active_b_impossible`, `probe_h5/dev/probe/ReviewH5Port.lean`).
