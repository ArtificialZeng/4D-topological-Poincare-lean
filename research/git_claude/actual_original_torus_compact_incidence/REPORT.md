# CL-RESUME-ORIGINAL-TORUS-COMPACT-INCIDENCE: report

## Header

- Contract: integration `ce600d2e7`. ACK `9ee610cc2`. Freeze `ec9a11591`.
- Author identity on all commits: `Claude proof engineer <claude@local.invalid>`.
- Owner: Claude-Q, same session and model. No other scope, no new model, no push.
- Not duplicated: Codex-4's protected germ, Codex-3's controlled homotopy and relative immersion, and root's global extension (a consumer).
- Source: Freedman 1982, Lemma 4.2, p. 388.

## Result

`Poincare4D.ActualOriginalTorusCompactIncidence.torusCompactIncidenceTarget_holds : torusCompactIncidenceTarget` is PROVED. The literal raw consumer gives `torusCompactIncidence_exact`.

**Setting.** Every original `T`, `hT`, `w` (both signs, through the parent sign), under the native `lChartedSpace`/`lIsManifold`, with:
- `c = ieMarkedChart T v hT j`;
- `E = c '' unitTorus`, the WHOLE marked torus (`‖p.1‖ = ‖p.2‖ = 1`);
- `K = OriginalExpandedDisk T w`;
- `z0 = ↑(originalDiskGluing T w (originalHit T w))`.

**Proved.**
1. `IsCompact E`, `IsClosed E` and `z0 ∈ K`.
2. For ANY `F : ℂ → ieSet T v` with the literal original gluing identity `∀ x, F (originalDiskGluing T w x) = truncC3Map T w x`, which includes root's global extension:
   - **Pointwise:** `∀ z ∈ K, F z ∈ E ↔ z = z0`.
   - **Full parameter uniqueness:** `OriginalSingleTorusIncidence c (crossingAngles neg).1 (-(crossingAngles neg).2) (F|K) (originalDiskGluing (originalHit))`. These are the SAME disk, hit point and original angles as root's `originalDiskIncidenceTarget`.
   - **Compact-open controls:** for every OPEN `V ∋ z0`, `IsCompact (K \ V)`, `IsOpen Eᶜ` and `MapsTo F (K \ V) Eᶜ`.
3. No incidence, compactness or avoidance conclusion is an input.

## Proof

1. **The torus is in the marked chart source (`unitTorus_subset_source`).** Both norms equal `1`, so the torus lies in `annulus (collarWidth/2)` (`collarWidth = 1/32`), which is `markPE.source`. `markFwd_wSrc` with `lChartDiffeo_source` puts its `markFwd` image in the source of the composed `lChartDiffeo`.
2. **Compact and closed (`isCompact_torusImage`).** `unitTorus = sphere 0 1 ×ˢ sphere 0 1` is compact, and `c` is continuous on its source (`contMDiffOn_toFun`). So `E` is compact by `image_of_continuousOn`, and closed because `ieSet` is `T2`.
3. **Transfer to ANY `F`.** `originalDiskSourceTarget_holds` makes `originalDiskGluing` a quotient map, hence SURJECTIVE. So `F|K = f`, the map of `originalDiskIncidenceTarget_holds`, by funext. Its ORIGINAL `OriginalSingleTorusIncidence` transfers verbatim, with parameter uniqueness.
4. **Pointwise and controls.**
   - `F z ∈ E` gives `c p = F z = f ⟨z, _⟩` for some `p` on the torus, and uniqueness gives `z = z0`.
   - Conversely `F z0 = c (u, -β)`, with `(u, -β)` on the torus.
   - `K \ V` is compact (`closedBall` compact, minus an open set), `Eᶜ` is open, and `MapsTo` follows from the iff.

## Receipts

All receipts: Lean 4.35, environment `7ef6254f382e…`, zero warnings, watchdog clear. Each olean hash equals the committed `objects/`.

| receipt | exit | source | olean | peak |
|---|---|---|---|---|
| OrigTorusIncTarget-001 (frozen) | 0 | f24d44afd1b7 | b93c57bffcb1 | 4.05 GB |
| OrigTorusInc-001 | 0 | ead5d1e2e29e | d095be65a136 | 4.08 GB |
| AuditOrigTorusInc-001 | 0 | 2240584326d7 | 55466315cbbe | 4.79 GB |

- **Gate.**
  - ALL13 (5 + 7 + 1; 3 of them generated, 0 private), std3, owned and transitive safety, closure 83261.
  - SUPPLIED ×2 with the exact frozen type.
  - CONSUMES: target → `isCompact_torusImage` → `unitTorus_subset_source`, and target → `originalDiskIncidenceTarget_holds`.
- **USES (11 direct suppliers, all in the producer closure).**
  - Root: `originalDiskIncidenceTarget_holds`, `originalDiskSourceTarget_holds`.
  - Marked chart and atlas: `ieMarkedChart`, `markFwd_wSrc`, `lChartDiffeo_source`, `PartialDiffeomorph.contMDiffOn_toFun`.
  - Mathlib: `isCompact_sphere`, `IsCompact.image_of_continuousOn`, `IsCompact.isClosed`, `ProperSpace.isCompact_closedBall`, `IsQuotientMap.surjective`.
- **Environment.**
  - My objects directory, then root's COMMITTED `actual_original_disk_foldback` LEAN_PATH verbatim (the real consumer `f9ae55d95`/`917658ea5`; 843 entries). No library was rebuilt.
  - **Object/import location.** Prepend `research/git_claude/actual_original_torus_compact_incidence/objects`, then `import OrigTorusInc`, namespace `Poincare4D.ActualOriginalTorusCompactIncidence`.
- **Probes.** See `PROBE_PROVENANCE.md`: 6 runs, two failed (names and parentheses).

## Scope (NOT claimed)

- This proves that the actual once-intersecting torus applies to controlled smoothing: compactness, the unique incidence, and the compact-open controls for any extension `F` of the original gluing.
- Not claimed: Whitney/DET, the full algebraic dual, the original theorem. The original theorem remains OPEN.
