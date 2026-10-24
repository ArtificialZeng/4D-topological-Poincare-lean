# REPORT — CL-ACTUAL-TRUNCATED-C3-INCIDENCE (integration `69edef73b`)

- Author: Claude-Q (`agent/claude-q`), exclusive scope `research/git_claude/actual_truncated_third_core_incidence/`.
- Commits: ACK `7b620ac9e`; freeze `516373f64` (BEFORE the proof); **proof `5f3988c1a`**.
- Status: AUTHOR_VERIFIED. Independent semantic acceptance is a later milestone. No push.
- Source: Freedman 1982 pp. 385 and 388, Lemma 4.2's extended third core and its dual torus.

## Proved (exact frozen types, no premise beyond the tree data)

**`truncatedExtendedC3IncidenceTarget_holds`.** The complete type of the review proposal (`39d951e87`). For every
`T`, `hT` and depth-two `w`, with `(v,j) = T.children 1 w`:
- **One compact source** `SourceDisk ⊕ {(t,z) : I × ThirdCircle | t ≤ 1/4}` (`t₁ = 1/4`).
- **One continuous map `truncC3Map` into the SAME `ieSet T v`**, with:
  - `fVal ∘ f ∘ inl = blockIn T 2 w ∘ coreDisk`, the literal child core disk;
  - `fVal ∘ f ∘ inr = thirdCoreTrack`, root's literal attachment track.
- The literal time-zero seam: `thirdCoreTrack T w 0 z = blockIn T 2 w (coreDisk z)`.
- Phases `u = crossingAngles.1` and `β = exp(iπ)·crossingAngles.2`, so that `((u:ℂ), −(β:ℂ)) = crossingAngles`.
- **`OriginalSingleTorusIncidence (ieMarkedChart T v hT j) u β f (inr (1/8, z₀))`** for THIS `f` and the ORIGINAL
  marked chart.

No footprint membership, torus incidence, replacement image or desired `f` is an input.

**`truncatedC3LedgerTarget_holds`, the real consumer.** For every `δ`, `ρ`, the same original data, and root's complete
single-sphere opposing ledger for this very `f`. This is root's `twoLiftOpposingLedgerTarget_holds` (`cbcec10a7`) fed
precisely `f`, its compactness, `Continuous f` and the proved incidence.

## Proof

1. **Seam** (`track_zero_seam`): `homotopyFun_zero`, the corrected depth-1↔2 seam `seam_one`, `markingTwist_center`,
   `← core_outerCircle`. This is the depth-1↔2 copy of `attachCylinder_zero`.
2. **The same footprint**, via the frozen seam-atlas clauses of `saSet ⊆ ieSet`.
   - Core interior (`‖x‖ < R`): `pushOffInterior_holds` and `pushOff_zero`, then the depth-2 interior clause.
   - Core boundary: the seam, then `seam_mem_saSet` at normal `0`.
   - Track for `0 < t ≤ 1/4`: `track_props` (`t > 0` is off `boundarySet`), then the depth-1 interior clause.
   - Track at `t = 0`: the seam.
   - Membership in `T₃ − C₁₋₂`: `depth2_mem` for the disk; `child_point_not_mem_lowSpine` with `track_props`
     (`t < 1` is off `C₂(v)`) for the track.
3. **Incidence.**
   - By `incoming_marked_chart_unit`, a unit marked point is `innerTorPoint (Z₁, Z₂)`.
   - Disk points never equal it: the torus point is `blockIn T 1 v` of an interior chart point (`innerChart_holds`,
     `innerOpenPoint_eq`, `chart_not_boundary`), and `child_ne_parent` applies.
   - Track points equal it iff `t = 1/8`, `z = z₀` and `(Z₁,Z₂) = crossingAngles`, by root's
     `thirdCoreTrackTarget_holds` (`724f370fc`, consumed, NOT re-proved).
   - So the unique incidence is `((u,−β), inr (1/8, z₀))`. It lies strictly inside the source because `1/8 < 1/4`.
4. Compactness: closed ball ⊕ a closed subset of `I × sphere`. Continuity: `continuous_sum_dom` with `blockIn`,
   `coreDisk`, `continuous_homotopyFun` and `explicitAttachMap`.

## Evidence

Official 4.35 receipts, all exit 0, zero warnings, std3, under one environment `db3e560f…`. Each receipt's source,
olean and environment hash equals the live file.

| receipt | source sha256 | olean sha256 |
|---|---|---|
| `build/TruncatedC3Target-001.json` (frozen) | `135b6370…` | `8d4157a6…` |
| `build/TruncatedC3Incidence-001.json` | `3016d152…` | `20c8b09e…` |
| `build/GateTruncatedC3-001.json` | `f88fafb4…` | `a8906fca…` |

**Gate:**
- ALL49 owned declarations over 3 modules (private 0, generated 16), all std3; no owned axiom, unsafe, partial or
  implementedBy;
- transitive closure 89,529;
- `SUPPLIED` with the EXACT frozen types for both targets;
- frozen raw consumers on the real producers;
- 17 direct USES, including `thirdCoreTrackTarget_holds`, `twoLiftOpposingLedgerTarget_holds`,
  `incoming_marked_chart_unit`, `child_ne_parent`, `seam_one`, `seam_mem_saSet`, `pushOffInterior_holds` and
  `track_props`.

**Root pins** (`SUPPLIER_PINS.json`): the live oleans of `ThirdCoreTrackTarget`/`ThirdCoreTrackMain` (`724f370fc`) and
`TwoLiftOpposingLedgerTarget`/`TwoLiftOpposingLedgerMain` (`cbcec10a7`) equal their receipts, and each source equals its
commit blob.

**Environment:** own objects, then root's committed LEAN_PATH verbatim, so every non-owned module resolves exactly as in
root's builds. Probes 001–005 are retained, including one failure (`PROBE_PROVENANCE.md`).

## Not claimed / remaining (OPEN)

- The `Sum` source counts seam points twice. It is NOT the final native smooth source or an embedded extended core.
- Native: a charted 2-manifold structure on an original extended-core source, `MDifferentiableAt`, and
  `NativeSheetTransverse` at the hit, i.e. the tangent unit and oriented coefficient. Root owns the moving-source
  derivative and native atlas transport; that is not duplicated here.
- The other ramified C3 pieces (other kinks or children) against the produced sphere and caps.
- Generic perturbation, a finite signed/π₁-labelled residual ledger, Whitney loops, framed embedded Whitney disks, DET.
- This local result is NOT a full DET. The original theorem is OPEN.
