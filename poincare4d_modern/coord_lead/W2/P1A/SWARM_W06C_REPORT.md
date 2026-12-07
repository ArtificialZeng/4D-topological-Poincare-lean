# Swarm Whitney 06C Report — Explicit 4D Smoothing Homeomorphism (`SwarmW06SmoothingHomeo`)

**Owner:** AGY Worker #6  
**Date:** 2026-12-06  
**Target module:** `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney06C_ExplicitHomeo4D.lean`  
**Status:** **COMPILED, GATED, ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`, ZERO anonymous `instance`, ZERO warnings.**

---

## 1. Artifact Metadata & Build Verification

| Metric | Value |
| --- | --- |
| Source file | `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney06C_ExplicitHomeo4D.lean` |
| Line count | `2327` |
| SHA-256 | `201248c5f95157d2c70a037750a48551a0324134afe0a0a5e329e9a4fd674163` |
| Compiled `.olean` | `.lake/build/lib/lean/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney06C_ExplicitHomeo4D.olean` (`13,743,024` bytes, Dec 6 18:49 local) |
| Build command | `PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney06C_ExplicitHomeo4D` |
| Build result | `Build completed successfully (3702 jobs).` (exit `0`, `0` warnings / `0` errors in 06C) |
| Hygiene grep (`\b(sorry\|admit\|axiom\|instance)\b`) | `0` matches |
| `#print axioms` (all 16 exported declarations) | Strictly `[propext, Classical.choice, Quot.sound]` |

---

## 2. Independent Gate Results (`coord_lead/tools/gate_file.sh`)

All gate runs executed against `.lake/build/lib/lean` with `GATE_SCRATCH=/tmp/gate_w06c`:

1. **`Poincare4DModern.Core.swarmW06C_smoothingHomeo_smoothCollar`**
   - `WALK root=Poincare4DModern.Core.swarmW06C_smoothingHomeo_smoothCollar visited=30957`
   - `WALK axioms=[Quot.sound, propext, Classical.choice]`
   - `WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []`
   - `exit=0`

2. **`Poincare4DModern.Core.swarmW06C_pieceExcision_of_cleanParabCharts`**
   - `WALK root=Poincare4DModern.Core.swarmW06C_pieceExcision_of_cleanParabCharts visited=37450`
   - `WALK axioms=[propext, Quot.sound, Classical.choice]`
   - `WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []`
   - `exit=0`

3. **`Poincare4DModern.Core.swarmW06C_parabBox_to_smoothBox_homeo`**
   - `WALK root=Poincare4DModern.Core.swarmW06C_parabBox_to_smoothBox_homeo visited=31139`
   - `WALK axioms=[Quot.sound, propext, Classical.choice]`
   - `WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []`
   - `exit=0`

---

## 3. Mathematical Construction (Resolving Both Creases)

Module 06 (`SwarmWhitney06_SmoothingHomeo4D.lean`) identified two creases preventing direct application of Boost's parabola-lens excision to a `C^∞` outer collar:
1. the PL sheet crease `max 0 (± lam * s)` in `boostAnnulusObstacle lam`;
2. the `x₁² + |x₂|` box crease on `boostParabBox r₀` (together with the square/disc normal corner in `(x₀, x₃)`).

Module 06C resolves **both** creases explicitly in 4D Euclidean coordinates:

### 3.1 Explicit `C^∞` Smooth Collar Model (`swarmW06CSmoothCollarEmb r₀ η`)
- Replaces the creased radial function `boostParabRadius z = z₁² + |z₂|` with the globally `C^∞` level function
  `swarmW06CSmoothRadius η z = z₁² + √(z₂² + η²)` (`0 < η ≤ r₀ / 4`).
- Maps annulus handle coordinates `(u, v) ∈ Euc 2 × Euc 2` with `r = ‖u‖ > 1/8` and `ρ = 1 + 2 r₀ (r - 3/4)` via:
  - `x₀ = r₀ v₀`, `x₃ = r₀ v₁`,
  - `x₁ = (√(ρ - η) / r) * u₀`,
  - `x₂ = (√(ρ - η) / r) * √(ρ + η - x₁²) * u₁`.
- **Exact closed-form `C^∞` inverse** `swarmW06CSmoothCollarInv r₀ η`, proving:
  - `swarmW06C_smoothRadius_emb`: `swarmW06CSmoothRadius η (F_sm x) = 1 + 2 r₀ (‖u‖ - 3/4)` identically;
  - `swarmW06C_contDiffOn_smoothCollarEmb` and `swarmW06C_contDiffOn_smoothCollarInv`: both `ContDiffOn ℝ ∞`;
  - `swarmW06C_bijective_fderiv_smoothCollarEmb`: everywhere bijective `fderiv` on `swarmW06CAnnulusDomain` (`{‖u‖ > 1/8}`, which contains all of `outerCollarAnnulus` and `boostAnnulusOpen δ`);
  - `swarmW06C_isOpenEmbedding_smoothCollarEmb`: `IsOpenEmbedding` on `boostAnnulusOpen δ`;
  - `swarmW06C_smoothCollarEmb_subset_thickening`: image of `boostAnnulusOpen δ` lies inside `Metric.thickening (4 * r₀) parabLensBdry4D`;
  - `swarmW06C_parabCorner_mem_smoothBox`: both Whitney corners `(0, ±1, 0, 0)` lie strictly inside `swarmW06CSmoothCollarEmb r₀ η '' boostAnnulusBox`;
  - `swarmW06C_mem_modelObstacle_iff_sheets`: on `Metric.thickening c parabLensBdry4D` (`0 < c`), `swarmW04BModelObstacle c` coincides identically with `Set.range parabSheetF ∪ Set.range parabSheetG`.

### 3.2 Exact Sheet Pullback Profile & Explicit 4D Homeomorphism
- Pullback of `parabSheetF` and `parabSheetG` through `swarmW06CSmoothCollarEmb r₀ η` yields the exact closed-form symmetric smooth profile
  `swarmW06CSmoothProfile r₀ η s = (2 / r₀) * (η + (D_η s)⁻¹ - 1)`,
  where `D_η s = 1 - (1 - η) s² - s √(2 η + (1 - η)² s²)` (`swarmW06CDenom`), proved strictly decreasing on `[-1, 1]` and strictly positive on `[-1, 1/2]`, with closed-form exit latitudes `s₁ < s₂ < 1/2` (`swarmW06CSmoothExitS`) where `φ_sm s₁ = 1` and `φ_sm s₂ = 1 + δ` (`swarmW06C_smoothProfile_valid`).
- **General profile smoothing theorem (`swarmW06C_smoothingHomeo_of_profile`)**: for ANY profile satisfying `SwarmW06CProfile δ s₁ s₂ φ` and ANY `4 ≤ lam`:
  1. Constructs the odd strictly increasing latitude homeomorphism `τ : Icc (-1) 1 ≃ₜ Icc (-1) 1` (`swarmW06CTauHomeo`) matching `(0, 1/lam, (1+δ)/lam)` to `(0, s₁, s₂)` via `g(u) = (φ u - φ (-u)) / (1 - φ (-u))` on `[0, s₁]` and `φ u / lam` on `[s₁, s₂]`.
  2. Lifts `τ` to `BoundaryS1 ≃ₜ BoundaryS1` (`swarmW06CS1Homeo`).
  3. Applies the piecewise-linear tent shift `swarmW06CTentShift 0 (φ (-|s'|))` on the `v₁` coordinate (fixing `(-∞, -1] ∪ [1, ∞)` pointwise, hence preserving `a4CubeBox 1` and `a4CubeOpen (1 + δ)`), yielding `swarmW06CCubeSmoothingHomeo`.
  4. Conjugates through `boostAnnulusToCube` to obtain the explicit `g : boostAnnulusOpen δ ≃ₜ boostAnnulusOpen δ` proving `SwarmW06SmoothingHomeo δ lam Z`.

---

## 4. Exported Theorems & Module 06 Plug-Ins

- **`swarmW06C_smoothingHomeo_of_profile`**: General `SwarmW06SmoothingHomeo δ lam Z` for any symmetric continuous profile `SwarmW06CProfile δ s₁ s₂ φ`.
- **`swarmW06C_smoothingHomeo_smoothCollar`**: Concrete unconditional theorem discharging
  `SwarmW06SmoothingHomeo δ lam (swarmW06CSmoothCollarEmb r₀ η ⁻¹' swarmW04BModelObstacle c)`
  for all `0 < r₀ ≤ 1/4`, `0 < η ≤ r₀/4`, `0 < δ ≤ 1/4`, `4 ≤ lam`, `4 * r₀ ≤ c`.
- **`swarmW06C_parabBox_to_smoothBox_homeo`**: Direct parabola-space homeomorphism
  `boostParabOpen r₀ δ ≃ₜ (swarmW06CSmoothCollarEmb r₀ η '' boostAnnulusOpen δ)`
  carrying `boostParabBox r₀` onto `swarmW06CSmoothCollarEmb r₀ η '' boostAnnulusBox` and preserving `swarmW04BModelObstacle c`.
- **`swarmW06C_excision_of_cleanParabCharts`**: Plugs `swarmW06C_smoothingHomeo_smoothCollar` directly into `swarmW06Excision_of_smoothCollar`.
- **`swarmW06C_excision_of_profile`**: Plugs `swarmW06C_smoothingHomeo_of_profile` directly into `swarmW06Excision_of_smoothCollar` (usable if Module 04F supplies any other symmetric smooth collar profile).
- **`swarmW06C_pieceExcision_of_cleanParabCharts`**: Literal `P1APreparedStage3Output_piece.excision` constructor via `swarmW06PieceExcision_of_smoothCollar`.

---

## 5. Honest Scope & Remaining Dependency

- **Discharged here:** The entire Euclidean smoothing obligation `SwarmW06SmoothingHomeo` of Module 06 (both for our concrete `C^∞` collar embedding `swarmW06CSmoothCollarEmb` into Module 04B's `swarmW04BModelObstacle c` and for any general symmetric monotone profile `SwarmW06CProfile`), together with direct plug-in constructors into `swarmW06Excision_of_smoothCollar` and `swarmW06PieceExcision_of_smoothCollar`.
- **Still external (Module 04F / Stage 3 producer):** Constructing the manifold-level `Stage3CleanDualOutput` with smooth outer collars `S.outerCollar k` matching `Φ_col k ∘ swarmW06CSmoothCollarEmb (r₀ k) (η k)` (or any `SwarmW06CProfile`) together with open-embedding, local-finiteness, pairwise-disjointness, and control-diameter hypotheses on the shrunk collar neighborhoods.
- **Exclusive write compliance:** Only created `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney06C_ExplicitHomeo4D.lean` and `coord_lead/W2/P1A/SWARM_W06C_REPORT.md`; no frozen or peer-owned files were modified.
