# CL-RESUME-JUNCTION-LOCAL-INVERSE: report

## Header

- Contract: integration `741305814`. ACK `49faee1c7`. Freeze `3ea4e5517`.
- Author identity on all commits: `Claude proof engineer <claude@local.invalid>`.
- Owner: Claude-Q, same session and model. No new model, no edit to any supplier, no push.
- Not duplicated: Codex-2's angular IFT and compact cover, and root's whole-C3 assembly.

## Result

`Poincare4D.ActualJunctionLocalInverse.junctionLocalInverseTarget_holds :
Poincare4D.ActualJunctionTrackPieceCover.junctionLocalInverseTarget` is PROVED, with EXACTLY Codex-2's frozen type.
- The target is imported from Codex-2's objects (`957e7cdf6`, `JunctionLocalInverseTarget-001`, sha `a7d39795…`), not copied. The gate checks that it lives in Codex-2's module `JunctionLocalInverseTarget`.
- There is no added premise and no replacement of the original map.
- The raw consumer gives `junctionLocalInverse_exact`.

**What is proved.** Take any `T`, `w`, `j` and `ε > 0`. There is `δ = min (min (r/2) (1/100)) (jEta/2)`, with `0 < δ < t₁` and `δ < 1/8`. For EVERY `t ≤ δ` (`t = 0` included) and `τ` with `|τ - jTau j| ≤ δ` on the LOCAL half (`0 ≤ jSide j (τ - jTau j)`, the endpoint included), let `q = junctionReadout T w j t τ ht`, the actual `lChartDiffeo.symm` of the literal original `truncC3Map` value. Then:
- `q ∈ fSrc` and `fMap ⟨q, _⟩ =` the literal value;
- `q.1.im ≤ 0`;
- `(jPolarC (jNeg T w) j q).2 = (π/2 : ℂ)`, EXACTLY;
- `dist q (endpointCoord j 0) < ε`.

## Phase normalisation (verified BEFORE any proof; the specification IS consistent with the originals)

The full computation is in `FREEZE.md`.
- **Track near the junction.** On the local half the actual track patch point is `(A e^{iθ}, B e^{iθ})`, with constant end-piece angle `θ`: `π/2` at the left end (both signs), and `π/2`/`3π/2` at the right end (positive/negative sign).
- **Port maps.** The left port map is the identity. The right port map is `signedSwap`, i.e. swap plus `conj` for the negative sign, and `conj(r e^{i3π/2}) = r e^{iπ/2}`.
- **Angles.** So the junction polar angles are `α = argAt (π/2) (r e^{iπ/2}) = π/2`, and `θ' = π/2 + ε π/2 - phase = 0` for both signs (`ε = 1`, phase `π`; `ε = -1`, phase `0`). There is no counter-computation.

## Proof

1. **Containment and ε (topology; no explicit inverse).**
   - `Y (0, jTau j) = φ (endpointCoord j 0)` by Codex-2's committed `endpoint_readout`.
   - `trackG` is the literal track through a time clamp and is continuous (`continuous_truncC3Map`).
   - `φ.target ∩ φ.symm ⁻¹' ball (endpointCoord j 0) ε` is open (`open_target`, `contMDiffOn_invFun`).
   - So a square of radius `r` around `(0, jTau j)` maps into it, which gives `q ∈ source` and `φ q = Y` (`right_inv`).
2. **Track as a parent patch point (`track_port`).** My `fullLocalArcTarget_holds` gives `Y = blockIn T 1 v (localInclusion k p)`. My arc pieces (`arc_left`/`arc_right`, valid for `δ ≤ 1/100`) give constant angles, and `big_radius_bounds` gives a large radius in `(normalRadius, 1/2)`.
   - The port-disk point is `diskPoint p = (c + R e^{iπ/2}, ((1-t)/8) e^{iπ/2})`. At the right port this uses `twist_right`.
3. **`q.1.im ≤ 0`.**
   - `t > 0`: the small radius `(1-t)/8 < normalRadius`, so `localInclusion p` is parent-interior (`localInclusion_interior_iff`), and `jChart_eq_parent_interior` gives `q.1.im < 0`.
   - `t = 0`: `seam_readout` (`jChart_parent` at `Im = 0`, `eam_jPoint`, `track_zero` through `arc_realization`, `original_attach_arc`) shows that the seam point `(τ, 0)` is a chart preimage of the literal value. So `q = (τ, 0)` by `left_inv`.
4. **Exact phase.**
   - `jChart_parent` and `blockIn` injectivity (`isEmbedding_blockIn`) give `cdisk ⟨jDisk c (jPolarC q)⟩ = localInclusion p`; `cdisk_diskPoint` gives `cdisk ⟨diskPoint p⟩ = localInclusion p`.
   - Then `cdisk_injective` gives `jDisk c (jPolarC q) = diskPoint p`, and `jDiskInv_jDisk` (`jPolarC_OK`) gives `jPolarC q = jDiskInv c (diskPoint p)`.
   - Its angles are `(π/2, 0)` by `argAt_polar` (`jDiskInv_angles`).

## Receipts

All receipts: Lean 4.35, environment `ecebcf2f8f8d…`, zero warnings, watchdog clear. Each olean hash equals the committed `objects/`.

| receipt | exit | source | olean | peak |
|---|---|---|---|---|
| JunctionLocalInvFreeze-001 (freeze; imports the target) | 0 | 87b37980c1a9 | c3aab45f95b0 | 4.28 GB |
| JunctionLocalInvProof-001 | 0 | 67874e318026 | 8323336787a6 | 4.41 GB |
| AuditJunctionLocalInv-001 | 0 | 79b180d6aec1 | f5fbbcacb3ee | 5.02 GB |

- **Gate.**
  - ALL28 (1 + 26 + 1; 5 of them generated, 0 private), std3, owned and transitive safety, closure 83101.
  - TARGET-MODULE is `JunctionLocalInverseTarget` (Codex-2's, not owned).
  - SUPPLIED ×2 with Codex-2's exact frozen type.
  - CONSUMES ×4: target → `track_port`, `track_port` → `fullLocalArcTarget_holds`, target → `seam_readout`, target → `endpoint_readout`.
- **USES (27 direct suppliers, all in the producer closure).**
  - Codex-2: `endpoint_readout`, `endpoint_mem`.
  - Mine: `fullLocalArcTarget_holds`, `original_attach_arc`, `arc_realization`, `arcLongitudinal_eq`, `localCoordinates_false_axis`/`_true_left`/`_true_right`.
  - Atlas: `jChart_parent`, `jChart_eq_parent_interior`, `localInclusion_interior_iff`, `eam_jPoint`, `cdisk_injective`, `cdisk_le`, `patchCoord_diskPoint`, `diskPoint_dist`, `jDiskInv_jDisk`, `jPolarC_OK`, `jPP_mem`, `argAt_polar`.
  - Blocks: `isEmbedding_blockIn`.
  - Chart API: `lChartDiffeo_source`, `lChartDiffeo_apply`, `PartialDiffeomorph.contMDiffOn_invFun`, `PartialDiffeomorph.open_target`.
  - Track: `continuous_truncC3Map`.
- **Environment.**
  - My objects directory, my `actual_full_local_arc_track_formula/objects` (`9ca5a5378`), then Codex-2's COMMITTED `actual_junction_track_piece_cover` LEAN_PATH verbatim (1112 entries).
  - Codex-2's objects are untouched: no `git status` changes under their `objects/`.
  - **Object/import location.** Prepend `research/git_claude/actual_junction_local_inverse/objects` and `…/actual_full_local_arc_track_formula/objects` to Codex-2's path, then `import JunctionLocalInvProof`, namespace `Poincare4D.ActualJunctionLocalInverse`.
- **Probes.** See `PROBE_PROVENANCE.md`: 19 runs.
  - Two were TIME-killed. The cause was an implicit-argument unification, located by a heartbeat-limited bisection and fixed with explicit arguments.
  - Bisection stubs exist only in probe files.

## Remaining scope (NOT claimed)

- This leaf gives the LOCAL-half inverse readout with arbitrarily small chart-coordinate control and the exact phase. Codex-2's angular IFT and compact cover, and root's `fullC3ImageCover_of_junction` assembly, are separate.
- Not claimed: a full C3 cover or immersion, Whitney/DET, the original theorem. The original theorem remains OPEN.
