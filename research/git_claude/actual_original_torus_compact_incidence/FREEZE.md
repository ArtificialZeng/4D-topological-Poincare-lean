# Freeze: CL-RESUME-ORIGINAL-TORUS-COMPACT-INCIDENCE

- **Build.** `source/OrigTorusIncTarget.lean` is built as `build/OrigTorusIncTarget-001.json`: exit 0, zero warnings, std3. It is byte-identical to probe run `001` and is committed BEFORE any proof.
- **Environment.** My objects directory, then root's COMMITTED `actual_original_disk_foldback` LEAN_PATH verbatim (the real consumer `f9ae55d95`/`917658ea5`; 843 entries). The target imports only `OriginalDiskIncidenceTarget`. The module names `OrigTorusInc*` were checked unused.
- **Target `torusCompactIncidenceTarget`.** For all `T`, `hT`, `w`, under the native `lChartedSpace`/`lIsManifold`, let `c = ieMarkedChart T v hT j`, `E = c '' unitTorus` (`unitTorus = {p | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1}`, the WHOLE marked torus), `K = OriginalExpandedDisk T w` and `z0 = ↑(originalDiskGluing T w (originalHit T w))`. Then:
  - `IsCompact E`, `IsClosed E` and `z0 ∈ K`;
  - for ALL `F : ℂ → ieSet T v` with `∀ x, F (originalDiskGluing T w x) = truncC3Map T w x`:
    - `∀ z ∈ K, F z ∈ E ↔ z = z0`;
    - `OriginalSingleTorusIncidence c (crossingAngles neg).1 (-(crossingAngles neg).2) (fun y : OriginalExpandedDisk T w => F y) (originalDiskGluing T w (originalHit T w))`, the SAME `u`/`β` and point as root's `originalDiskIncidenceTarget`;
    - `∀ V`, `IsOpen V → z0 ∈ V → IsCompact (K \ V) ∧ IsOpen Eᶜ ∧ MapsTo F (K \ V) Eᶜ`.
- There is no avoidance, incidence or compactness premise. The literal raw consumer is `torusCompactIncidenceExactRaw`.
