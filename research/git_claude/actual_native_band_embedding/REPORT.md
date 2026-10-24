# REPORT — CL-ACTUAL-NATIVE-BAND-EMBEDDING

- Contract: integration `dd33c490c`.
- Author: Claude-Q (`agent/claude-q`), exclusive scope `research/git_claude/actual_native_band_embedding/`.
- Commits: ACK `60debdd18`, freeze `06b7e05ae` (committed BEFORE the proof), proof `ec0811eef`.
- The review delta, done first: `eb83419f8`.
- Status: AUTHOR_VERIFIED.

## Theorems (`source/NativeBandEmbedding.lean`)

| theorem | line | statement |
|---|---|---|
| `nativeBandEmbeddingTarget_holds : ActualNativeBandEmbeddingNext.nativeBandEmbeddingTarget` | `:86` | the whole target |
| `exact_consumer` | `:91` | the frozen raw consumer |
| `nativeBand_closedEmbedding sign k r s (hr : 0 < r) (hrs : r < s)` | `:69` | `IsClosedEmbedding (nativeBand sign k r s)` on the whole `loopCircle × I`; endpoints kept, `s = 1` allowed |
| `nativeBand_disjoint sign k k' r s r' s' (hk : k ≠ k') …` | `:74` | `Disjoint (range (nativeBand sign k r s)) (range (nativeBand sign k' r' s'))` |
| `nativeBand_eq_positiveRay` | `:50` | `nativeBand p = positiveRay sign (⟨coreCircle sign k p.1, originalTube_mem_positive …⟩, ⟨convexComb r s p.2,_,_⟩)`, by `rfl` |
| `nativeBand_injective` | `:57` | injectivity |
| `clock_pos` | `:30` | the clock is positive |
| `clock_injective` | `:38` | the clock is injective |

The object is the EXACT block-native `ActualTerminalCompactChartCover.nativeBand`, not a new band definition. Its only
premises are `0 < r` and `r < s`; disjointness also needs `k ≠ k'` and `0 < r' < s'`. There is no injection,
embedding or disjointness input. The zero height stays excluded: at time 0 the collapse to the core is NOT injective
(my `04813b84e`).

## Proof

1. **Identification, by `rfl`.**
   - `nativeBand p = homotopyFun (symm (convexComb r s p.2), coreCircle k p.1)` is LITERALLY root's
     `positiveRay sign (b, τ) = blockRay sign (b, unitTime τ)`.
   - Here `b` is the original circle point, positive by root's `originalTube_mem_positive`.
   - `τ = convexComb r s p.2 ∈ (0,1]`, since `(1−v)r + vs ≥ r > 0`.
   - No Stage shadow is reconstructed.
2. **Injectivity.** Root's `positiveRay_injective` gives equal circle points and equal clock values. Then canonical
   `injective_coreCircle` and `clock_injective` give `(u − v)(s − r) = 0` with `s ≠ r`.
3. **Closed embedding.** Root's `nativeBand_continuous` and Mathlib `Continuous.isClosedEmbedding`, using the compact
   `loopCircle × I` and the T2 original quotient.
4. **Disjointness.** A common point would give equal `positiveRay` values, hence equal original circle points of ports
   `k` and `k'`. That contradicts canonical `disjoint_tubes`.

## Evidence

- **Official 4.35 builds** (root `09707401c` `actual_native_multiband_avoidance` LEAN_PATH verbatim, own objects
  prepended). All exit 0, zero warnings:

  | build | source sha256 | olean sha256 |
  |---|---|---|
  | Target-001 | `838b1c51…` | `cf5bfc6b…` |
  | Raw-001 | `39d9bc86…` | `871f55dc…` |
  | Proof-001 | `eca741d8…` | `9dfa6b90…` |
  | Gate-001 | `f6b2d06c…` | `46522d69…` |

  Each receipt's source and olean hash equals the live file.
- **Gate-001**, derived from my `06f540abb` gate:
  - ALL11 owned declarations (private 0, generated 0), every one std3;
  - no owned axiom, unsafe, partial or implementedBy declaration;
  - closure 42,731, no unsafe constant;
  - `@exactRaw`;
  - 8 direct USES: `positiveRay_injective`, `positiveRay`, `originalTube_mem_positive`, `injective_coreCircle`,
    `disjoint_tubes`, `nativeBand_continuous`, `nativeBand`, `Continuous.isClosedEmbedding`.
- **Efficiency clause: direct pins only.**
  - Root `b8153fb6f` (`TerminalCompactChartTarget/Core`), root `dbd9f7237` (`KinkyBlockCylinderInjection/Descent`) and
    root `9c0060d97` (`AttachingCoreNDRTarget`).
  - For each, the olean equals its receipt, and the receipt's source equals both the commit blob and the live file.
  - Canonical `ExplicitFiniteGeneratorTubes` is used directly.
- **Probes.** `PROBE_PROVENANCE.md`; runs 001–003, all passing, all retained.

## Consumer and scope

Root's `CX-ACTUAL-RELATIVE-NATIVE-ANNULAR-AVOIDANCE` can treat the actual band as EMBEDDED (`IsClosedEmbedding`) when
an inverse ambient isotopy moves it with both boundary circles fixed. Distinct ports give disjoint bands. This is the
p389 annular prerequisite only.

NOT claimed: changed `C_j` arcs, 4.3, DET. The original theorem is OPEN.
