import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.WallTrappedMorseComplex5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Unconditional 5D Wall-Trapped Morse–Smale Orientations, Sphere Transport & Global Spread-2 Transversality
(Milnor *Lectures on the h-Cobordism Theorem* §§3–7; Hirsch Ch. 3; Freedman–Quinn §§7.6–7.7)

This module unconditionally discharges the core geometric ingredients of
`WallTrappedMorseComplex5D.WallTrappedMorseTraceData` and `WallTrappedMorseSmaleData` for EVERY
`S : WallTrappedSelfIndexedStructure hU D eU δ`:

1. **Part 1 — Unconditional Product Orientation (`CappedInterior U`) & Regular-Level Induced 4D Orientation**:
   - **`smoothOrientation_of_product_interval`**: lifts ANY `SmoothOrientation 4 P` canonically to
     `SmoothOrientation 5 (CappedInterior U)`, agreeing identically on every product chart
     `mkCappedInteriorChart U f` and preserving local constancy on maximal-atlas charts.
   - **`regularLevel_chartAt_eq_dropCoord5`**, **`regularLevel_val_fderiv_injective`**, and
     **`contMDiffOn_regularLevel_subtype_mk`**: proves the smooth immersion and universal
     submanifold properties of `SmoothCappedCylinder5D.regularLevelChartedSpace`.
   - **`inducedRegularLevelOrientation_4d_general`** & **`inducedRegularLevelOrientation_4d`**:
     canonically induces a genuine, chart-invariant, locally-constant `SmoothOrientation 4` on
     EVERY smooth regular 4D level `{x : X // g x = c}` (in particular on ALL 5 intermediate levels
     `S.intermediateLevel k`, `k : Fin 5`) from ANY ambient `SmoothOrientation 5`.

2. **Part 2 — Unconditional Wall-Trapped Descending & Ascending Sphere Transport on ALL 5 Intermediate Levels**:
   - Uniform `C^∞` stereographic sphere embeddings `stereographicSphereEmb d r` covering
     `Metric.sphere (0 : Euc (d + 1)) r` across ALL dimensions `d : ℕ` (including `d = 0`!).
   - Unconditional adaptation of `S.X_self` in disjoint wall-free Morse balls, Milnor same-index
     separation (`k + (3 - k) = 3 < 4` via `WallTrappedSelfIndex5D.exists_wall_preserving_separating_flow_5d`),
     `morseHyperbolicProd` conservation avoidance, and wall-trapped downward/upward transport to
     `S.intermediateLevel k`, producing **`exists_wallTrapped_flowed_spheres_on_intermediateLevel`**
     and **`exists_wallTrapped_slabCount_spheres_on_intermediateLevel`** trapped in the EXACT sharp
     directional windows `S.descendingWindow n` and `S.ascendingWindow m`.

3. **Part 3 — Unconditional Global Infinite-Slab Exact Spread-2 Kupka–Smale Perturbation**:
   - **`exists_global_spreadTwo_kupkaSmale_on_intermediateLevel`**: perturbs EVERY descending sphere
     family in slab `n` inside `S.descendingWindowOnLevel k n` simultaneously against all nearby
     ascending spheres (`|m - n| ≤ 2`) while preserving exact spread-2 trapping and disjointness
     for all `|m - n| > 2` — yielding simultaneous global transversality and finite intersections
     for ALL `n, m : ℕ` with ZERO infinite diffeomorphism composition!
   - **`exists_unconditional_global_transverse_morse_spheres_all_levels`**: chains Parts 1, 2, and 3
     directly on `(S, orientP)` across ALL 5 intermediate levels `M_{1/2}..M_{9/2}`.

4. **Part 4 — Assembly Bridges to `WallTrappedMorseTraceData` / `WallTrappedMorseSmaleData`,
   Folded Middle-Level Spheres & Non-Vacuity Witness**:
   - Diffeomorphism invariance `signedInterCount4D_comp_orientPres_diffeo`, direct builders
     `wallTrappedMorseTraceData_of_unperturbed_and_d2` and
     `wallTrappedMorseTraceData_of_baseOrient_and_d2`.
   - Canonical index unpackings `foldedRank2SigmaEquiv` / `foldedRank3SigmaEquiv` and
     `exists_folded_disjoint_middleLevel_spheres_of_embedded` assembling folded disjoint locally
     finite belt/attaching spheres on `M_{5/2}`.
   - Concrete non-vacuity witness `nonvacuity_wallTrapped_morseSmale_unconditional_5d` verifying
     induced 4D hyperplane orientation (`signedInterCount4D = 1`), 2-sphere stereographic coverage,
     global infinite `ℕ`-indexed spread-2 Kupka–Smale transversality, and nonzero folded ranks.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function DirectSum
open Poincare4DModern.Core Poincare4DModern.Algebra Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

/-! ## Part 1 — Unconditional Product Orientation & Regular-Level Induced 4D Orientation -/

section InducedOrientations

/-- Sign of a nonzero real number as `+1` or `-1` in `ℤ` (matching `SmoothOrientation`). -/
private def orientSign (r : ℝ) : ℤ :=
  if 0 < r then 1 else -1

private lemma orientSign_eq_pm_one (r : ℝ) : orientSign r = 1 ∨ orientSign r = -1 := by
  unfold orientSign; split_ifs <;> simp

private lemma orientSign_mul_self (r : ℝ) : orientSign r * orientSign r = 1 := by
  rcases orientSign_eq_pm_one r with h | h <;> simp [h]

private lemma orientSign_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    orientSign (a * b) = orientSign a * orientSign b := by
  unfold orientSign
  rcases lt_or_gt_of_ne ha with ha_lt | ha_gt <;>
    rcases lt_or_gt_of_ne hb with hb_lt | hb_gt
  · have hpos : 0 < a * b := mul_pos_of_neg_of_neg ha_lt hb_lt
    have h1 : ¬ 0 < a := not_lt.mpr ha_lt.le
    have h2 : ¬ 0 < b := not_lt.mpr hb_lt.le
    simp [hpos, h1, h2]
  · have hneg : ¬ 0 < a * b := not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg ha_lt.le hb_gt.le)
    have h1 : ¬ 0 < a := not_lt.mpr ha_lt.le
    simp [hneg, h1, hb_gt]
  · have hneg : ¬ 0 < a * b := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos ha_gt.le hb_lt.le)
    have h2 : ¬ 0 < b := not_lt.mpr hb_lt.le
    simp [hneg, ha_gt, h2]
  · have hpos : 0 < a * b := mul_pos ha_gt hb_gt
    simp [hpos, ha_gt, hb_gt]

private lemma orientSign_inv {a : ℝ} (ha : a ≠ 0) : orientSign a⁻¹ = orientSign a := by
  unfold orientSign
  rcases lt_or_gt_of_ne ha with hlt | hgt
  · have h1 : ¬ 0 < a := not_lt.mpr hlt.le
    have h2 : ¬ 0 < a⁻¹ := not_lt.mpr (inv_neg''.mpr hlt).le
    simp [h1, h2]
  · simp [hgt, inv_pos.mpr hgt]

private lemma orientSign_of_pos {a : ℝ} (ha : 0 < a) : orientSign a = 1 := by
  simp [orientSign, ha]

/-- Upper-triangular block linear endomorphism on `Euc 5` corresponding under `euc4ProdRealIsoEuc5`
to `(u, t) ↦ (A u + t • u₀, lam * t)`. -/
private def euc5UpperBlock (A : Euc4 →L[ℝ] Euc4) (u₀ : Euc4) (lam : ℝ) : Euc 5 →L[ℝ] Euc 5 :=
  (LinearMap.mk
    (AddHom.mk
      (fun z : Euc 5 =>
        euc4ProdRealIsoEuc5
          (A (euc4ProdRealIsoEuc5.symm z).1 + (euc4ProdRealIsoEuc5.symm z).2 • u₀,
            lam * (euc4ProdRealIsoEuc5.symm z).2))
      (fun z₁ z₂ => by
        simp only [map_add, Prod.fst_add, Prod.snd_add, add_smul, mul_add]
        rw [← map_add euc4ProdRealIsoEuc5]
        congr 1; apply Prod.ext
        · simp only [Prod.fst_add]; abel
        · rfl))
    (fun r z => by
      simp only [map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, RingHom.id_apply]
      rw [← map_smul euc4ProdRealIsoEuc5]
      congr 1; apply Prod.ext
      · simp [smul_add]
      · simp [smul_eq_mul]; ring)).toContinuousLinearMap

/-- Exact determinant of `euc5UpperBlock A u₀ lam`: equals `lam * det A` (computed via Laplace
expansion along the last row `Fin.last 4`!). -/
private lemma det_euc5UpperBlock (A : Euc4 →L[ℝ] Euc4) (u₀ : Euc4) (lam : ℝ) :
    LinearMap.det (euc5UpperBlock A u₀ lam).toLinearMap = lam * LinearMap.det A.toLinearMap := by
  let b4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let b5 := (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b5, ← LinearMap.det_toMatrix b4]
  let M : Matrix (Fin 5) (Fin 5) ℝ := LinearMap.toMatrix b5 b5 (euc5UpperBlock A u₀ lam).toLinearMap
  have hM_entry : ∀ i j : Fin 5,
      M i j = (euc5UpperBlock A u₀ lam (EuclideanSpace.single j (1 : ℝ))) i := fun i j => by
    simp [M, b5, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  have hlast_row : ∀ j : Fin 5, M (Fin.last 4) j = if j = Fin.last 4 then lam else 0 := fun j => by
    rw [hM_entry]
    fin_cases j <;>
      simp [euc5UpperBlock, euc4ProdRealIsoEuc5, EuclideanSpace.single]
  have hsub : M.submatrix (Fin.last 4).succAbove (Fin.last 4).succAbove =
      LinearMap.toMatrix b4 b4 A.toLinearMap := by
    ext i j
    rw [Matrix.submatrix_apply, hM_entry, LinearMap.toMatrix_apply]
    have hsymm : euc4ProdRealIsoEuc5.symm (EuclideanSpace.single ((Fin.last 4).succAbove j) (1 : ℝ)) =
        (EuclideanSpace.single j (1 : ℝ), 0) := by
      apply Prod.ext
      · ext r; fin_cases j <;> fin_cases r <;>
          simp [euc4ProdRealIsoEuc5, Fin.succAbove, EuclideanSpace.single]
      · fin_cases j <;>
          simp [euc4ProdRealIsoEuc5, Fin.succAbove, EuclideanSpace.single]
    have hrhs : (b4.repr (A.toLinearMap (b4 j))) i = A (EuclideanSpace.single j (1 : ℝ)) i := by
      simp [b4, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
    rw [hrhs]
    change (euc4ProdRealIsoEuc5
      (A (euc4ProdRealIsoEuc5.symm (EuclideanSpace.single ((Fin.last 4).succAbove j) (1 : ℝ))).1 +
        (euc4ProdRealIsoEuc5.symm (EuclideanSpace.single ((Fin.last 4).succAbove j) (1 : ℝ))).2 • u₀,
        lam * (euc4ProdRealIsoEuc5.symm (EuclideanSpace.single ((Fin.last 4).succAbove j) (1 : ℝ))).2))
      ((Fin.last 4).succAbove i) = A (EuclideanSpace.single j (1 : ℝ)) i
    rw [hsymm, zero_smul, add_zero, mul_zero]
    fin_cases i <;> rfl
  change Matrix.det M = lam * Matrix.det (LinearMap.toMatrix b4 b4 A.toLinearMap)
  rw [Matrix.det_succ_row M (Fin.last 4)]
  rw [Finset.sum_eq_single (Fin.last 4)]
  · rw [hlast_row (Fin.last 4), ite_eq_left rfl, hsub]
    norm_num
  · intro j _ hj
    rw [hlast_row j, ite_eq_right hj]
    simp
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Helper: Jacobian transition `e₂ ∘ e₁.symm` between two maximal-atlas charts has nonzero
determinant and satisfies the exact inverse-determinant identity. -/
private lemma transition_fderiv_det_ne_zero {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓘(ℝ, Euc m)) ∞ M]
    {e₁ e₂ : OpenPartialHomeomorph M (Euc m)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    {p : M} (hp₁ : p ∈ e₁.source) (hp₂ : p ∈ e₂.source) :
    ContDiffAt ℝ ∞ (e₂ ∘ e₁.symm) (e₁ p) ∧
    (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).comp (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ p)) =
      ContinuousLinearMap.id ℝ (Euc m) ∧
    LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap ≠ 0 := by
  have htr : ∀ (f₁ f₂ : OpenPartialHomeomorph M (Euc m)),
      f₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M →
      f₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M →
      p ∈ f₁.source → p ∈ f₂.source →
      ContDiffAt ℝ ∞ (f₂ ∘ f₁.symm) (f₁ p) := fun f₁ f₂ hf₁ hf₂ h1 h2 => by
    have hmd : ContMDiffAt (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ (f₂ ∘ f₁.symm) (f₁ p) :=
      ((contMDiffOn_of_mem_maximalAtlas hf₂).contMDiffAt
        (f₂.open_source.mem_nhds (by rwa [f₁.left_inv h1]))).comp (f₁ p)
        ((contMDiffOn_symm_of_mem_maximalAtlas hf₁).contMDiffAt
          (f₁.open_target.mem_nhds (f₁.map_source h1)))
    exact contMDiffAt_iff_contDiffAt.mp hmd
  have h12 := htr e₁ e₂ he₁ he₂ hp₁ hp₂
  have h21 := htr e₂ e₁ he₂ he₁ hp₂ hp₁
  have hid : (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).comp (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ p)) =
      ContinuousLinearMap.id ℝ (Euc m) := by
    have hev : (e₂ ∘ e₁.symm) ∘ (e₁ ∘ e₂.symm) =ᶠ[𝓝 (e₂ p)] id := by
      have hopen : IsOpen (e₂.target ∩ e₂.symm ⁻¹' e₁.source) :=
        e₂.continuousOn_symm.isOpen_inter_preimage e₂.open_target e₁.open_source
      have hmem : e₂ p ∈ e₂.target ∩ e₂.symm ⁻¹' e₁.source :=
        ⟨e₂.map_source hp₂, by rwa [Set.mem_preimage, e₂.left_inv hp₂]⟩
      filter_upwards [hopen.mem_nhds hmem] with u hu
      simp only [Function.comp_apply, id_eq]
      rw [e₁.left_inv hu.2, e₂.right_inv hu.1]
    have h1 : HasFDerivAt (e₂ ∘ e₁.symm) (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)) ((e₁ ∘ e₂.symm) (e₂ p)) := by
      simpa [Function.comp_apply, e₂.left_inv hp₂] using (h12.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (e₁ ∘ e₂.symm) (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ p)) (e₂ p) :=
      (h21.differentiableAt (by simp)).hasFDerivAt
    exact ((h1.comp (e₂ p) h2).congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id (e₂ p))
  have hdet_ne : LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap ≠ 0 := by
    intro h0
    have hdet := congrArg (fun L : Euc m →L[ℝ] Euc m => LinearMap.det L.toLinearMap) hid
    change LinearMap.det ((fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap.comp
      (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ p)).toLinearMap) =
      LinearMap.det (LinearMap.id : Euc m →ₗ[ℝ] Euc m) at hdet
    rw [LinearMap.det_comp, h0, zero_mul, LinearMap.det_id] at hdet
    exact zero_ne_one hdet
  exact ⟨h12, hid, hdet_ne⟩

private lemma transition_fderiv_comp {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓘(ℝ, Euc m)) ∞ M]
    {e₀ e₁ e₂ : OpenPartialHomeomorph M (Euc m)}
    (he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M)
    {p : M} (hp₀ : p ∈ e₀.source) (hp₁ : p ∈ e₁.source) (hp₂ : p ∈ e₂.source) :
    fderiv ℝ (e₂ ∘ e₀.symm) (e₀ p) =
      (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).comp (fderiv ℝ (e₁ ∘ e₀.symm) (e₀ p)) := by
  have h21 := (transition_fderiv_det_ne_zero he₁ he₂ hp₁ hp₂).1
  have h10 := (transition_fderiv_det_ne_zero he₀ he₁ hp₀ hp₁).1
  have hev : (e₂ ∘ e₀.symm) =ᶠ[𝓝 (e₀ p)] (e₂ ∘ e₁.symm) ∘ (e₁ ∘ e₀.symm) := by
    have hopen : IsOpen (e₀.target ∩ e₀.symm ⁻¹' e₁.source) :=
      e₀.continuousOn_symm.isOpen_inter_preimage e₀.open_target e₁.open_source
    have hmem : e₀ p ∈ e₀.target ∩ e₀.symm ⁻¹' e₁.source :=
      ⟨e₀.map_source hp₀, by rwa [Set.mem_preimage, e₀.left_inv hp₀]⟩
    filter_upwards [hopen.mem_nhds hmem] with u hu
    simp only [Function.comp_apply]
    rw [e₁.left_inv hu.2]
  have h1 : HasFDerivAt (e₂ ∘ e₁.symm) (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)) ((e₁ ∘ e₀.symm) (e₀ p)) := by
    simpa [Function.comp_apply, e₀.left_inv hp₀] using (h21.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (e₁ ∘ e₀.symm) (fderiv ℝ (e₁ ∘ e₀.symm) (e₀ p)) (e₀ p) :=
    (h10.differentiableAt (by simp)).hasFDerivAt
  exact ((h1.comp (e₀ p) h2).congr_of_eventuallyEq hev).fderiv

/-- Every maximal-atlas 4D chart `f` on `P` lifts to a maximal-atlas 5D chart
`mkCappedInteriorChart U f` on `CappedInterior U`. -/
lemma mkCappedInteriorChart_mem_maximalAtlas
    {P : Type*} [TopologicalSpace P] [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    (U : Set P) {f : OpenPartialHomeomorph P Euc4}
    (hf : f ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ P) :
    mkCappedInteriorChart U f ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ (CappedInterior U) := by
  have hmem_cd : ∀ {f₁ f₂ : OpenPartialHomeomorph P Euc4},
      f₁.symm ≫ₕ f₂ ∈ contDiffGroupoid ∞ (𝓘(ℝ, Euc4)) →
      ContDiffOn ℝ ∞ (mkCappedInteriorChart U f₂ ∘ (mkCappedInteriorChart U f₁).symm)
        ((mkCappedInteriorChart U f₁).symm ≫ₕ mkCappedInteriorChart U f₂).source := by
    intro f₁ f₂ hf12
    have hcd12 : ContDiffOn ℝ ∞ (f₂ ∘ f₁.symm) (f₁.symm ≫ₕ f₂).source := by
      simpa [contDiffPregroupoid, Function.comp_def] using hf12.1
    let g : Euc 5 → Euc 5 := fun z =>
      euc4ProdRealIsoEuc5 ((f₂ ∘ f₁.symm) (euc4ProdRealIsoEuc5.symm z).1,
        (euc4ProdRealIsoEuc5.symm z).2)
    have hg_cd : ContDiffOn ℝ ∞ g
        ((mkCappedInteriorChart U f₁).symm ≫ₕ mkCappedInteriorChart U f₂).source := by
      have hfst : ContDiffOn ℝ ∞ (fun z : Euc 5 => (f₂ ∘ f₁.symm) (euc4ProdRealIsoEuc5.symm z).1)
          ((mkCappedInteriorChart U f₁).symm ≫ₕ mkCappedInteriorChart U f₂).source := by
        refine hcd12.comp
          (contDiff_fst.comp euc4ProdRealIsoEuc5.symm.contDiff).contDiffOn ?_
        intro z hz
        rcases hz with ⟨hz_tgt, hz_src⟩
        change z ∈ (mkCappedInteriorChart U f₁).target at hz_tgt
        change (mkCappedInteriorChart U f₁).symm z ∈ (mkCappedInteriorChart U f₂).source at hz_src
        rw [mkCappedInteriorChart_target] at hz_tgt
        rw [mkCappedInteriorChart_source] at hz_src
        have hfst_eq : ((mkCappedInteriorChart U f₁).symm z).1.1.1 =
            f₁.symm (euc4ProdRealIsoEuc5.symm z).1 := rfl
        refine ⟨hz_tgt.1, ?_⟩
        simpa [hfst_eq] using hz_src
      have hsnd : ContDiffOn ℝ ∞ (fun z : Euc 5 => (euc4ProdRealIsoEuc5.symm z).2)
          ((mkCappedInteriorChart U f₁).symm ≫ₕ mkCappedInteriorChart U f₂).source :=
        (contDiff_snd.comp euc4ProdRealIsoEuc5.symm.contDiff).contDiffOn
      exact euc4ProdRealIsoEuc5.contDiff.comp_contDiffOn (hfst.prodMk hsnd)
    refine hg_cd.congr fun z hz => ?_
    rcases hz with ⟨hz_tgt, _⟩
    change z ∈ (mkCappedInteriorChart U f₁).target at hz_tgt
    have hht : (((mkCappedInteriorChart U f₁).symm z).1.1.2 : ℝ) = z 4 :=
      mkCappedInteriorChart_symm_height U f₁ hz_tgt
    change euc4ProdRealIsoEuc5 (f₂ (((mkCappedInteriorChart U f₁).symm z).1.1.1),
      (((mkCappedInteriorChart U f₁).symm z).1.1.2 : ℝ)) = g z
    rw [hht]
    rfl
  intro e' he'
  rcases he' with ⟨f', hf', rfl⟩
  have hcomp := hf f' hf'
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa [contDiffPregroupoid, Function.comp_def] using hmem_cd hcomp.1
  · simpa [contDiffPregroupoid, Function.comp_def] using hmem_cd hcomp.1.symm
  · simpa [contDiffPregroupoid, Function.comp_def] using hmem_cd hcomp.2
  · simpa [contDiffPregroupoid, Function.comp_def] using hmem_cd hcomp.2.symm

/-- Exact derivative of a product-chart transition on `CappedInterior U`: equals `euc5UpperBlock`
of the base 4D transition derivative with `u₀ = 0, lam = 1`. -/
private lemma fderiv_mkCappedInteriorChart_transition
    {P : Type*} [TopologicalSpace P] [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    (U : Set P) {f₁ f₂ : OpenPartialHomeomorph P Euc4}
    (hf₁ : f₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ P)
    (hf₂ : f₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ P)
    {w : CappedInterior U} (hw₁ : w.1.1.1 ∈ f₁.source) (hw₂ : w.1.1.1 ∈ f₂.source) :
    fderiv ℝ (mkCappedInteriorChart U f₂ ∘ (mkCappedInteriorChart U f₁).symm)
        (mkCappedInteriorChart U f₁ w) =
      euc5UpperBlock (fderiv ℝ (f₂ ∘ f₁.symm) (f₁ w.1.1.1)) 0 1 := by
  let e₁ := mkCappedInteriorChart U f₁
  let e₂ := mkCappedInteriorChart U f₂
  have hw₁' : w ∈ e₁.source := by rwa [mkCappedInteriorChart_source]
  have htr4 := (transition_fderiv_det_ne_zero hf₁ hf₂ hw₁ hw₂).1
  let g : Euc 5 → Euc 5 := fun z =>
    euc4ProdRealIsoEuc5 ((f₂ ∘ f₁.symm) (euc4ProdRealIsoEuc5.symm z).1,
      (euc4ProdRealIsoEuc5.symm z).2)
  have hev : (e₂ ∘ e₁.symm) =ᶠ[𝓝 (e₁ w)] g := by
    filter_upwards [e₁.open_target.mem_nhds (e₁.map_source hw₁')] with z hz
    have hht : ((e₁.symm z).1.1.2 : ℝ) = z 4 := mkCappedInteriorChart_symm_height U f₁ hz
    change euc4ProdRealIsoEuc5 (f₂ ((e₁.symm z).1.1.1), ((e₁.symm z).1.1.2 : ℝ)) = g z
    rw [hht]
    rfl
  have hfst_fd : HasFDerivAt (fun z : Euc 5 => (f₂ ∘ f₁.symm) (euc4ProdRealIsoEuc5.symm z).1)
      ((fderiv ℝ (f₂ ∘ f₁.symm) (f₁ w.1.1.1)).comp
        ((ContinuousLinearMap.fst ℝ Euc4 ℝ).comp euc4ProdRealIsoEuc5.symm.toContinuousLinearMap))
      (e₁ w) := by
    have hlin : HasFDerivAt (fun z : Euc 5 => (euc4ProdRealIsoEuc5.symm z).1)
        ((ContinuousLinearMap.fst ℝ Euc4 ℝ).comp euc4ProdRealIsoEuc5.symm.toContinuousLinearMap)
        (e₁ w) :=
      ((ContinuousLinearMap.fst ℝ Euc4 ℝ).comp euc4ProdRealIsoEuc5.symm.toContinuousLinearMap).hasFDerivAt
    have hval : (euc4ProdRealIsoEuc5.symm (e₁ w)).1 = f₁ w.1.1.1 := by
      simp [e₁, mkCappedInteriorChart_apply]
    have h2 : HasFDerivAt (f₂ ∘ f₁.symm) (fderiv ℝ (f₂ ∘ f₁.symm) (f₁ w.1.1.1))
        (euc4ProdRealIsoEuc5.symm (e₁ w)).1 := by
      rw [hval]; exact (htr4.differentiableAt (by simp)).hasFDerivAt
    exact h2.comp (e₁ w) hlin
  have hsnd_fd : HasFDerivAt (fun z : Euc 5 => (euc4ProdRealIsoEuc5.symm z).2)
      ((ContinuousLinearMap.snd ℝ Euc4 ℝ).comp euc4ProdRealIsoEuc5.symm.toContinuousLinearMap)
      (e₁ w) :=
    ((ContinuousLinearMap.snd ℝ Euc4 ℝ).comp euc4ProdRealIsoEuc5.symm.toContinuousLinearMap).hasFDerivAt
  have hg_fd : HasFDerivAt g (euc5UpperBlock (fderiv ℝ (f₂ ∘ f₁.symm) (f₁ w.1.1.1)) 0 1) (e₁ w) := by
    have hcomp := euc4ProdRealIsoEuc5.hasFDerivAt.comp (e₁ w) (hfst_fd.prodMk hsnd_fd)
    have hg_eq : g = euc4ProdRealIsoEuc5 ∘ fun x =>
        ((f₂ ∘ f₁.symm) (euc4ProdRealIsoEuc5.symm x).1, (euc4ProdRealIsoEuc5.symm x).2) := rfl
    rw [hg_eq]
    convert hcomp using 1
    apply ContinuousLinearMap.ext
    intro v
    simp [euc5UpperBlock]
  exact (hg_fd.congr_of_eventuallyEq hev).fderiv

/-- **Unconditional Product Orientation on `CappedInterior U`**:
ANY smooth 4D orientation `orientP : SmoothOrientation 4 P` canonically induces a genuine smooth
5D orientation `SmoothOrientation 5 (CappedInterior U)`! -/
def smoothOrientation_of_product_interval
    {P : Type*} [TopologicalSpace P] [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    (U : Set P) (orientP : SmoothOrientation 4 P) :
    SmoothOrientation 5 (CappedInterior U) :=
  let rawSign : OpenPartialHomeomorph (CappedInterior U) (Euc 5) → CappedInterior U → ℤ :=
    fun e w =>
      orientSign (LinearMap.det (fderiv ℝ (e ∘ (chartAt (Euc 5) w).symm)
          (chartAt (Euc 5) w w)).toLinearMap) *
        orientP.chartSign (chartAt Euc4 w.1.1.1) w.1.1.1
  have hcompat :
      ∀ e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ (CappedInterior U),
      ∀ e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ (CappedInterior U),
      ∀ w ∈ e₁.source, w ∈ e₂.source →
        rawSign e₂ w =
          (if 0 < LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ w)).toLinearMap then 1 else -1) *
            rawSign e₁ w := fun e₁ he₁ e₂ he₂ w hw₁ hw₂ => by
    let e₀ := chartAt (Euc 5) w
    have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ (CappedInterior U) :=
      IsManifold.chart_mem_maximalAtlas w
    have hw₀ : w ∈ e₀.source := mem_chart_source (Euc 5) w
    have hcomp := transition_fderiv_comp he₀ he₁ he₂ hw₀ hw₁ hw₂
    have hdet21 := (transition_fderiv_det_ne_zero he₁ he₂ hw₁ hw₂).2.2
    have hdet10 := (transition_fderiv_det_ne_zero he₀ he₁ hw₀ hw₁).2.2
    have hdet_mul : LinearMap.det (fderiv ℝ (e₂ ∘ e₀.symm) (e₀ w)).toLinearMap =
        LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ w)).toLinearMap *
          LinearMap.det (fderiv ℝ (e₁ ∘ e₀.symm) (e₀ w)).toLinearMap := by
      rw [hcomp]; exact LinearMap.det_comp _ _
    change orientSign (LinearMap.det (fderiv ℝ (e₂ ∘ e₀.symm) (e₀ w)).toLinearMap) *
        orientP.chartSign (chartAt Euc4 w.1.1.1) w.1.1.1 =
      orientSign (LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ w)).toLinearMap) *
        (orientSign (LinearMap.det (fderiv ℝ (e₁ ∘ e₀.symm) (e₀ w)).toLinearMap) *
          orientP.chartSign (chartAt Euc4 w.1.1.1) w.1.1.1)
    rw [hdet_mul, orientSign_mul hdet21 hdet10, mul_assoc]
  have hmk :
      ∀ {f : OpenPartialHomeomorph P Euc4},
        f ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ P →
      ∀ {w : CappedInterior U}, w.1.1.1 ∈ f.source →
        rawSign (mkCappedInteriorChart U f) w = orientP.chartSign f w.1.1.1 := by
    intro f hf w hw
    let f₀ := chartAt Euc4 w.1.1.1
    have hf₀ : f₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ P :=
      IsManifold.chart_mem_maximalAtlas w.1.1.1
    have hw₀ : w.1.1.1 ∈ f₀.source := mem_chart_source Euc4 w.1.1.1
    have hfd := fderiv_mkCappedInteriorChart_transition U hf₀ hf hw₀ hw
    change orientSign (LinearMap.det (fderiv ℝ (mkCappedInteriorChart U f ∘
        (mkCappedInteriorChart U f₀).symm) (mkCappedInteriorChart U f₀ w)).toLinearMap) *
        orientP.chartSign f₀ w.1.1.1 = orientP.chartSign f w.1.1.1
    rw [hfd, det_euc5UpperBlock, one_mul]
    exact (orientP.chartSign_compat f₀ hf₀ f hf w.1.1.1 hw₀ hw).symm
  { chartSign := rawSign
    chartSign_eq_pm_one := fun e _ w _ => by
      have h1 := orientSign_eq_pm_one (LinearMap.det (fderiv ℝ (e ∘ (chartAt (Euc 5) w).symm)
        (chartAt (Euc 5) w w)).toLinearMap)
      have h2 := orientP.chartSign_eq_pm_one (chartAt Euc4 w.1.1.1)
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) w.1.1.1)
        w.1.1.1 (mem_chart_source Euc4 w.1.1.1)
      change orientSign (LinearMap.det (fderiv ℝ (e ∘ (chartAt (Euc 5) w).symm)
          (chartAt (Euc 5) w w)).toLinearMap) *
          orientP.chartSign (chartAt Euc4 w.1.1.1) w.1.1.1 = 1 ∨
        orientSign (LinearMap.det (fderiv ℝ (e ∘ (chartAt (Euc 5) w).symm)
          (chartAt (Euc 5) w w)).toLinearMap) *
          orientP.chartSign (chartAt Euc4 w.1.1.1) w.1.1.1 = -1
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num
    chartSign_compat := hcompat
    chartSign_locallyConstant := fun e he w₀ hw₀ => by
      let f₀ := chartAt Euc4 w₀.1.1.1
      have hf₀ : f₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ P :=
        IsManifold.chart_mem_maximalAtlas w₀.1.1.1
      let e₀ := mkCappedInteriorChart U f₀
      have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ (CappedInterior U) :=
        mkCappedInteriorChart_mem_maximalAtlas U hf₀
      have hw₀_e₀ : w₀ ∈ e₀.source := by
        rw [mkCappedInteriorChart_source]; exact mem_chart_source Euc4 w₀.1.1.1
      have htr_cd : ContDiffOn ℝ ∞ (e ∘ e₀.symm) (e₀.target ∩ e₀.symm ⁻¹' e.source) := by
        have hmd : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ (e ∘ e₀.symm)
            (e₀.target ∩ e₀.symm ⁻¹' e.source) :=
          (contMDiffOn_of_mem_maximalAtlas he).comp
            ((contMDiffOn_symm_of_mem_maximalAtlas he₀).mono Set.inter_subset_left)
            Set.inter_subset_right
        exact contMDiffOn_iff_contDiffOn.mp hmd
      let U_tgt : Set (Euc 5) := e₀.target ∩ e₀.symm ⁻¹' e.source
      have hUtgt_open : IsOpen U_tgt := e₀.continuousOn_symm.isOpen_inter_preimage e₀.open_target e.open_source
      have hdet_cont : ContinuousOn
          (fun z : Euc 5 => LinearMap.det (fderiv ℝ (e ∘ e₀.symm) z).toLinearMap) U_tgt := by
        have hfd_cont : ContinuousOn (fderiv ℝ (e ∘ e₀.symm)) U_tgt :=
          (htr_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_fderiv_of_isOpen hUtgt_open le_rfl
        have hmat_cont : Continuous (fun L : Euc 5 →L[ℝ] Euc 5 => LinearMap.det L.toLinearMap) := by
          have hmat : Continuous (fun L : Euc 5 →L[ℝ] Euc 5 =>
              LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis
                (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis L.toLinearMap) := by
            refine continuous_pi fun i => continuous_pi fun j => ?_
            have hEq : (fun L : Euc 5 →L[ℝ] Euc 5 =>
                LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis
                  (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis L.toLinearMap i j) =
                fun L => (L (EuclideanSpace.single j (1 : ℝ))) i := by
              funext L
              simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
            rw [hEq]
            exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
              (ContinuousLinearMap.apply ℝ (Euc 5) (EuclideanSpace.single j (1 : ℝ))).continuous
          have hdet_eq : (fun L : Euc 5 →L[ℝ] Euc 5 => LinearMap.det L.toLinearMap) =
              fun L => Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis
                (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis L.toLinearMap) := by
            funext L; exact (LinearMap.det_toMatrix _ L.toLinearMap).symm
          rw [hdet_eq]; exact hmat.matrix_det
        exact hmat_cont.comp_continuousOn hfd_cont
      have hdet0_ne : LinearMap.det (fderiv ℝ (e ∘ e₀.symm) (e₀ w₀)).toLinearMap ≠ 0 :=
        (transition_fderiv_det_ne_zero he₀ he hw₀_e₀ hw₀).2.2
      have hmem0 : e₀ w₀ ∈ U_tgt := ⟨e₀.map_source hw₀_e₀, by rwa [Set.mem_preimage, e₀.left_inv hw₀_e₀]⟩
      have hsign_ev : ∀ᶠ z in 𝓝 (e₀ w₀),
          orientSign (LinearMap.det (fderiv ℝ (e ∘ e₀.symm) z).toLinearMap) =
            orientSign (LinearMap.det (fderiv ℝ (e ∘ e₀.symm) (e₀ w₀)).toLinearMap) := by
        rcases lt_or_gt_of_ne hdet0_ne with hlt | hgt
        · filter_upwards [(hdet_cont.continuousAt (hUtgt_open.mem_nhds hmem0)).eventually (Iio_mem_nhds hlt)] with z hz
          simp [orientSign, not_lt.mpr hz.le, not_lt.mpr hlt.le]
        · filter_upwards [(hdet_cont.continuousAt (hUtgt_open.mem_nhds hmem0)).eventually (Ioi_mem_nhds hgt)] with z hz
          simp [orientSign, hz, hgt]
      have hproj_cont : Continuous (fun w : CappedInterior U => w.1.1.1) :=
        continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
      have hev_sign_w := (e₀.continuousOn.continuousAt (e₀.open_source.mem_nhds hw₀_e₀)).eventually hsign_ev
      have hev_orientP := hproj_cont.continuousAt.eventually
        (orientP.chartSign_locallyConstant f₀ hf₀ w₀.1.1.1 (mem_chart_source Euc4 w₀.1.1.1))
      filter_upwards [e.open_source.mem_nhds hw₀, e₀.open_source.mem_nhds hw₀_e₀, hev_sign_w, hev_orientP] with w hw hwe₀ hsw hP
      have hwf₀ : w.1.1.1 ∈ f₀.source := by rwa [mkCappedInteriorChart_source] at hwe₀
      have hc1 := hcompat e₀ he₀ e he w hwe₀ hw
      have hc0 := hcompat e₀ he₀ e he w₀ hw₀_e₀ hw₀
      rw [hc1, hc0, hmk hf₀ hwf₀, hmk hf₀ (mem_chart_source Euc4 w₀.1.1.1)]
      change orientSign (LinearMap.det (fderiv ℝ (e ∘ e₀.symm) (e₀ w)).toLinearMap) * orientP.chartSign f₀ w.1.1.1 =
        orientSign (LinearMap.det (fderiv ℝ (e ∘ e₀.symm) (e₀ w₀)).toLinearMap) * orientP.chartSign f₀ w₀.1.1.1
      rw [hsw, hP] }

/-- **Exact Product-Chart Compatibility of `smoothOrientation_of_product_interval`**:
For EVERY maximal-atlas chart `f` on `P` and EVERY `w ∈ (mkCappedInteriorChart U f).source`,
`(smoothOrientation_of_product_interval U orientP).chartSign (mkCappedInteriorChart U f) w` equals
`orientP.chartSign f w.1.1.1` (completely independent of the choice of base chart `chartAt`)! -/
theorem smoothOrientation_of_product_interval_apply_mkChart
    {P : Type*} [TopologicalSpace P] [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    (U : Set P) (orientP : SmoothOrientation 4 P)
    {f : OpenPartialHomeomorph P Euc4}
    (hf : f ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ P)
    {w : CappedInterior U} (hw : w.1.1.1 ∈ f.source) :
    (smoothOrientation_of_product_interval U orientP).chartSign (mkCappedInteriorChart U f) w =
      orientP.chartSign f w.1.1.1 := by
  let f₀ := chartAt Euc4 w.1.1.1
  have hf₀ : f₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ P :=
    IsManifold.chart_mem_maximalAtlas w.1.1.1
  have hw₀ : w.1.1.1 ∈ f₀.source := mem_chart_source Euc4 w.1.1.1
  have hfd := fderiv_mkCappedInteriorChart_transition U hf₀ hf hw₀ hw
  change orientSign (LinearMap.det (fderiv ℝ (mkCappedInteriorChart U f ∘
      (mkCappedInteriorChart U f₀).symm) (mkCappedInteriorChart U f₀ w)).toLinearMap) *
      orientP.chartSign f₀ w.1.1.1 = orientP.chartSign f w.1.1.1
  rw [hfd, det_euc5UpperBlock, one_mul]
  exact (orientP.chartSign_compat f₀ hf₀ f hf w.1.1.1 hw₀ hw).symm

/-- **Local Constancy Preservation for `smoothOrientation_of_product_interval`**:
`(smoothOrientation_of_product_interval U orientP).chartSign e` is locally constant on EVERY
maximal-atlas chart `e` of `CappedInterior U`! -/
theorem smoothOrientation_of_product_interval_locallyConstant
    {P : Type*} [TopologicalSpace P] [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    (U : Set P) (orientP : SmoothOrientation 4 P)
    (_hlocP : ∀ f ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ P, ∀ x ∈ f.source,
      ∀ᶠ y in 𝓝 x, orientP.chartSign f y = orientP.chartSign f x)
    {e : OpenPartialHomeomorph (CappedInterior U) (Euc 5)}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ (CappedInterior U))
    {w₀ : CappedInterior U} (hw₀ : w₀ ∈ e.source) :
    ∀ᶠ w in 𝓝 w₀,
      (smoothOrientation_of_product_interval U orientP).chartSign e w =
        (smoothOrientation_of_product_interval U orientP).chartSign e w₀ :=
  (smoothOrientation_of_product_interval U orientP).chartSign_locallyConstant e he w₀ hw₀

/-! ### Part 1B — Immersion & Universal Submanifold Property of `regularLevelChartedSpace` -/

/-- **Slice-Chart Projection Identity for `regularLevelChartedSpace`**:
At every point `p` of a smooth regular level `{x : X // g x = c}`, the canonical slice chart
`(regularLevelChartedSpace hg hreg).chartAt p` is definitionally `dropCoord5 j ∘ chartAt (Euc 5) p.1 ∘ Subtype.val`
for a coordinate index `j : Fin 5` with `∂_j (g ∘ chartAt⁻¹) ≠ 0`! -/
theorem regularLevel_chartAt_eq_dropCoord5
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Euc 5) X]
    [IsManifold (𝓘(ℝ, Euc 5)) ∞ X]
    {g : X → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {c : ℝ} (hreg : ∀ x : X, g x = c → ¬ IsCriticalPt 5 g x)
    (p : {x : X // g x = c}) :
    let _ := regularLevelChartedSpace hg hreg
    ∃ j : Fin 5, ∀ x : {x : X // g x = c},
      chartAt Euc4 p x = dropCoord5 j (chartAt (Euc 5) p.1 x.1) := by
  intro _
  have hex : ∃ j : Fin 5,
      fderiv ℝ (g ∘ (chartAt (Euc 5) p.1).symm) (chartAt (Euc 5) p.1 p.1)
        (EuclideanSpace.single j (1 : ℝ)) ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : fderiv ℝ (g ∘ (chartAt (Euc 5) p.1).symm) (chartAt (Euc 5) p.1 p.1) = 0 := by
      ext v
      have hv : v = ∑ j : Fin 5, v j • EuclideanSpace.single j (1 : ℝ) := by
        ext i; simp [EuclideanSpace.single, Pi.single_apply]
      rw [hv, map_sum]
      exact Finset.sum_eq_zero fun j _ => by simp [h j]
    exact hreg p.1 p.2 ((isCriticalPt_iff_chart (IsManifold.chart_mem_maximalAtlas p.1)
      (mem_chart_source (Euc 5) p.1) ((hg p.1).of_le (by norm_num))).mpr h0)
  exact ⟨hex.choose, fun _ => rfl⟩

/-- **Universal Smooth Submanifold Property of `regularLevelChartedSpace` (Pointwise)**:
Any `C^∞` map `α : M' → X` into the ambient 5-manifold `X` whose values lie in `{x : X // g x = c}`
lifts automatically to a `C^∞` map `M' → {x : X // g x = c}` with respect to
`regularLevelChartedSpace hg hreg`! -/
theorem contMDiffAt_regularLevel_subtype_mk
    {d : ℕ} {M' : Type*} [TopologicalSpace M'] [ChartedSpace (Euc d) M']
    [IsManifold (𝓘(ℝ, Euc d)) ∞ M']
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Euc 5) X]
    [IsManifold (𝓘(ℝ, Euc 5)) ∞ X]
    {g : X → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {c : ℝ} (hreg : ∀ x : X, g x = c → ¬ IsCriticalPt 5 g x)
    {α : M' → {x : X // g x = c}} {x₀ : M'}
    (hα : ContMDiffAt (𝓘(ℝ, Euc d)) (𝓘(ℝ, Euc 5)) ∞ (fun z => (α z).1) x₀) :
    let _ := regularLevelChartedSpace hg hreg
    ContMDiffAt (𝓘(ℝ, Euc d)) (𝓘(ℝ, Euc4)) ∞ α x₀ := by
  let _ := regularLevelChartedSpace hg hreg
  obtain ⟨j, hj⟩ := regularLevel_chartAt_eq_dropCoord5 hg hreg (α x₀)
  rw [contMDiffAt_iff]
  refine ⟨(Topology.IsInducing.continuousAt_iff (g := Subtype.val) (f := α) ⟨rfl⟩).mpr hα.continuousAt, ?_⟩
  have hα_chart := (contMDiffAt_iff.mp hα).2
  have hcomp : ContDiffWithinAt ℝ ∞
      (dropCoord5 j ∘ (extChartAt (𝓘(ℝ, Euc 5)) (α x₀).1 ∘ (fun z => (α z).1) ∘
        (extChartAt (𝓘(ℝ, Euc d)) x₀).symm))
      (Set.range (𝓘(ℝ, Euc d))) (extChartAt (𝓘(ℝ, Euc d)) x₀ x₀) :=
    (dropCoord5 j).contDiff.contDiffAt.comp_contDiffWithinAt _ hα_chart
  refine hcomp.congr_of_eventuallyEq ?_ ?_
  · refine Filter.Eventually.of_forall fun u => ?_
    change chartAt Euc4 (α x₀) (α ((chartAt (Euc d) x₀).symm u)) =
      dropCoord5 j (chartAt (Euc 5) (α x₀).1 (α ((chartAt (Euc d) x₀).symm u)).1)
    exact hj _
  · change chartAt Euc4 (α x₀) (α ((chartAt (Euc d) x₀).symm (chartAt (Euc d) x₀ x₀))) =
      dropCoord5 j (chartAt (Euc 5) (α x₀).1 (α ((chartAt (Euc d) x₀).symm (chartAt (Euc d) x₀ x₀))).1)
    exact hj _

/-- **Universal Smooth Submanifold Property of `regularLevelChartedSpace` (On Open Sets)**:
Any `ContMDiffOn ∞` map `α : M' → {x : X // g x = c}` on an open set `U ⊆ M'` whose ambient
composition `Subtype.val ∘ α` is `ContMDiffOn ∞` on `U` is `ContMDiffOn ∞` into the smooth
4-manifold `{x : X // g x = c}`! -/
theorem contMDiffOn_regularLevel_subtype_mk
    {d : ℕ} {M' : Type*} [TopologicalSpace M'] [ChartedSpace (Euc d) M']
    [IsManifold (𝓘(ℝ, Euc d)) ∞ M']
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Euc 5) X]
    [IsManifold (𝓘(ℝ, Euc 5)) ∞ X]
    {g : X → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {c : ℝ} (hreg : ∀ x : X, g x = c → ¬ IsCriticalPt 5 g x)
    {α : M' → {x : X // g x = c}} {U : Set M'} (hU : IsOpen U)
    (hα : ContMDiffOn (𝓘(ℝ, Euc d)) (𝓘(ℝ, Euc 5)) ∞ (fun z => (α z).1) U) :
    let _ := regularLevelChartedSpace hg hreg
    ContMDiffOn (𝓘(ℝ, Euc d)) (𝓘(ℝ, Euc4)) ∞ α U := by
  intro _ x hx
  exact (contMDiffAt_regularLevel_subtype_mk hg hreg
    (hα.contMDiffAt (hU.mem_nhds hx))).contMDiffWithinAt

/-- **Immersion Property of `Subtype.val : {x : X // g x = c} → X`**:
In ANY maximal-atlas 4D chart `e` on `{x : X // g x = c}` and ANY maximal-atlas 5D chart `E` on `X`,
the differential `fderiv ℝ (E ∘ Subtype.val ∘ e.symm) (e p)` is **INJECTIVE**! -/
theorem regularLevel_val_fderiv_injective
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace (Euc 5) X] [IsManifold (𝓘(ℝ, Euc 5)) ∞ X]
    {g : X → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {c : ℝ} (hreg : ∀ x : X, g x = c → ¬ IsCriticalPt 5 g x)
    {p : {x : X // g x = c}}
    {e : OpenPartialHomeomorph {x : X // g x = c} Euc4}
    {E : OpenPartialHomeomorph X (Euc 5)}
    (he :
      let _ := regularLevelChartedSpace hg hreg
      let _ := (regular_level_is_smooth_4manifold hg hreg).1
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ {x : X // g x = c})
    (hE : E ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ X)
    (hp_e : p ∈ e.source) (hp_E : p.1 ∈ E.source) :
    Function.Injective (fderiv ℝ (E ∘ Subtype.val ∘ e.symm) (e p)) := by
  let _ := regularLevelChartedSpace hg hreg
  let _ := (regular_level_is_smooth_4manifold hg hreg).1
  have hval_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc 5)) ∞ (Subtype.val : {x : X // g x = c} → X) :=
    (regular_level_is_smooth_4manifold hg hreg).2
  let e₀ := chartAt Euc4 p
  let E₀ := chartAt (Euc 5) p.1
  have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ {x : X // g x = c} :=
    IsManifold.chart_mem_maximalAtlas p
  have hE₀ : E₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ X :=
    IsManifold.chart_mem_maximalAtlas p.1
  have hp₀ : p ∈ e₀.source := mem_chart_source Euc4 p
  have hpE₀ : p.1 ∈ E₀.source := mem_chart_source (Euc 5) p.1
  -- Step 1: In canonical charts `(E₀, e₀)`, `dropCoord5 j ∘ (E₀ ∘ Subtype.val ∘ e₀.symm) = id` near `e₀ p`!
  obtain ⟨j, hj⟩ := regularLevel_chartAt_eq_dropCoord5 hg hreg p
  have hcd₀ : ContDiffAt ℝ ∞ (E₀ ∘ Subtype.val ∘ e₀.symm) (e₀ p) := by
    have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc 5)) ∞ (E₀ ∘ Subtype.val ∘ e₀.symm) (e₀ p) :=
      ((contMDiffOn_of_mem_maximalAtlas hE₀).contMDiffAt
        (E₀.open_source.mem_nhds (by simp only [Function.comp_apply, e₀.left_inv hp₀]; exact hpE₀))).comp (e₀ p)
        ((hval_sm (e₀.symm (e₀ p))).comp (e₀ p)
          ((contMDiffOn_symm_of_mem_maximalAtlas he₀).contMDiffAt
            (e₀.open_target.mem_nhds (e₀.map_source hp₀))))
    exact contMDiffAt_iff_contDiffAt.mp hmd
  have hleft_inv₀ : (dropCoord5 j).comp (fderiv ℝ (E₀ ∘ Subtype.val ∘ e₀.symm) (e₀ p)) =
      ContinuousLinearMap.id ℝ Euc4 := by
    have hev : (dropCoord5 j) ∘ (E₀ ∘ Subtype.val ∘ e₀.symm) =ᶠ[𝓝 (e₀ p)] id := by
      filter_upwards [e₀.open_target.mem_nhds (e₀.map_source hp₀)] with u hu
      simp only [Function.comp_apply, id_eq]
      rw [← hj (e₀.symm u), e₀.right_inv hu]
    have h1 := (dropCoord5 j).hasFDerivAt.comp (e₀ p) (hcd₀.differentiableAt (by simp)).hasFDerivAt
    exact (h1.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id (e₀ p))
  have hinj₀ : Function.Injective (fderiv ℝ (E₀ ∘ Subtype.val ∘ e₀.symm) (e₀ p)) := by
    intro u₁ u₂ hEq
    have h := congrArg (dropCoord5 j) hEq
    have h1 := DFunLike.congr_fun hleft_inv₀ u₁
    have h2 := DFunLike.congr_fun hleft_inv₀ u₂
    simpa using h1.symm.trans (h.trans h2)
  -- Step 2: Chain-rule factor `fderiv (E ∘ Subtype.val ∘ e.symm) = J_X ∘ D₀ ∘ J_M` with `J_X, J_M` bijective!
  have htr_X := transition_fderiv_det_ne_zero hE₀ hE hpE₀ hp_E
  have htr_M := transition_fderiv_det_ne_zero he he₀ hp_e hp₀
  have htr_M_inv := transition_fderiv_det_ne_zero he₀ he hp₀ hp_e
  have htr_X_inv := transition_fderiv_det_ne_zero hE hE₀ hp_E hpE₀
  have hfactor : fderiv ℝ (E ∘ Subtype.val ∘ e.symm) (e p) =
      (fderiv ℝ (E ∘ E₀.symm) (E₀ p.1)).comp
        ((fderiv ℝ (E₀ ∘ Subtype.val ∘ e₀.symm) (e₀ p)).comp (fderiv ℝ (e₀ ∘ e.symm) (e p))) := by
    have hopen_u : IsOpen (e.target ∩ e.symm ⁻¹' (e₀.source ∩ Subtype.val ⁻¹' E₀.source)) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target
        (e₀.open_source.inter (E₀.open_source.preimage continuous_subtype_val))
    have hmem_u : e p ∈ e.target ∩ e.symm ⁻¹' (e₀.source ∩ Subtype.val ⁻¹' E₀.source) :=
      ⟨e.map_source hp_e, by rw [Set.mem_preimage, e.left_inv hp_e]; exact ⟨hp₀, hpE₀⟩⟩
    have hev : (E ∘ Subtype.val ∘ e.symm) =ᶠ[𝓝 (e p)]
        (E ∘ E₀.symm) ∘ ((E₀ ∘ Subtype.val ∘ e₀.symm) ∘ (e₀ ∘ e.symm)) := by
      filter_upwards [hopen_u.mem_nhds hmem_u] with u hu
      simp only [Function.comp_apply]
      rw [e₀.left_inv hu.2.1, E₀.left_inv hu.2.2]
    have h1 : HasFDerivAt (e₀ ∘ e.symm) (fderiv ℝ (e₀ ∘ e.symm) (e p)) (e p) :=
      (htr_M.1.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (E₀ ∘ Subtype.val ∘ e₀.symm) (fderiv ℝ (E₀ ∘ Subtype.val ∘ e₀.symm) (e₀ p))
        ((e₀ ∘ e.symm) (e p)) := by
      simpa [Function.comp_apply, e.left_inv hp_e] using (hcd₀.differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (E ∘ E₀.symm) (fderiv ℝ (E ∘ E₀.symm) (E₀ p.1))
        (((E₀ ∘ Subtype.val ∘ e₀.symm) ∘ (e₀ ∘ e.symm)) (e p)) := by
      simpa [Function.comp_apply, e.left_inv hp_e, e₀.left_inv hp₀] using
        (htr_X.1.differentiableAt (by simp)).hasFDerivAt
    exact ((h3.comp (e p) (h2.comp (e p) h1)).congr_of_eventuallyEq hev).fderiv
  have hinj_X : Function.Injective (fderiv ℝ (E ∘ E₀.symm) (E₀ p.1)) := by
    intro v₁ v₂ hEq
    have h1 := DFunLike.congr_fun htr_X_inv.2.1 v₁
    have h2 := DFunLike.congr_fun htr_X_inv.2.1 v₂
    have h3 := congrArg (fderiv ℝ (E₀ ∘ E.symm) (E p.1)) hEq
    simpa using h1.symm.trans (h3.trans h2)
  have hinj_M : Function.Injective (fderiv ℝ (e₀ ∘ e.symm) (e p)) := by
    intro u₁ u₂ hEq
    have h1 := DFunLike.congr_fun htr_M_inv.2.1 u₁
    have h2 := DFunLike.congr_fun htr_M_inv.2.1 u₂
    have h3 := congrArg (fderiv ℝ (e ∘ e₀.symm) (e₀ p)) hEq
    simpa using h1.symm.trans (h3.trans h2)
  rw [hfactor]
  exact hinj_X.comp (hinj₀.comp hinj_M)

/-! ### Part 1C — Unconditional Regular-Level Induced Orientation (`inducedRegularLevelOrientation_4d`) -/

/-- Outward coordinate gradient vector of `g` in a 5D chart `E` at `x`:
`n_E(j) = ∂_j (g ∘ E.symm) (E x)`. -/
private def levelNormalVec {X : Type*} [TopologicalSpace X]
    (g : X → ℝ) (E : OpenPartialHomeomorph X (Euc 5)) (x : X) : Euc 5 :=
  WithLp.toLp 2 fun j : Fin 5 => fderiv ℝ (g ∘ E.symm) (E x) (EuclideanSpace.single j (1 : ℝ))

/-- Framed tangent-plus-normal linear map `Euc 5 →L[ℝ] Euc 5` at `p ∈ {g = c}` in charts `(E, e)`:
`(u, t) ↦ D(E ∘ Subtype.val ∘ e.symm)(e p)(u) + t • levelNormalVec g E p.1`. -/
private def levelFrameCLM {X : Type*} [TopologicalSpace X]
    (g : X → ℝ) (c : ℝ)
    (E : OpenPartialHomeomorph X (Euc 5))
    (e : OpenPartialHomeomorph {x : X // g x = c} Euc4)
    (p : {x : X // g x = c}) : Euc 5 →L[ℝ] Euc 5 :=
  (fderiv ℝ (E ∘ Subtype.val ∘ e.symm) (e p)).comp
      ((ContinuousLinearMap.fst ℝ Euc4 ℝ).comp euc4ProdRealIsoEuc5.symm.toContinuousLinearMap) +
    ((ContinuousLinearMap.snd ℝ Euc4 ℝ).comp euc4ProdRealIsoEuc5.symm.toContinuousLinearMap).smulRight
      (levelNormalVec g E p.1)

private lemma levelNormalVec_pairing {X : Type*} [TopologicalSpace X]
    (g : X → ℝ) (E : OpenPartialHomeomorph X (Euc 5)) (x : X) :
    fderiv ℝ (g ∘ E.symm) (E x) (levelNormalVec g E x) = ‖levelNormalVec g E x‖ ^ 2 := by
  have hv : levelNormalVec g E x =
      ∑ j : Fin 5, (levelNormalVec g E x j) • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, Real.norm_eq_abs, sq_abs, sq]
  rfl

private lemma levelNormalVec_norm_sq_pos
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Euc 5) X] [IsManifold (𝓘(ℝ, Euc 5)) ∞ X]
    {g : X → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {E : OpenPartialHomeomorph X (Euc 5)} (hE : E ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ X)
    {x : X} (hx : x ∈ E.source) (hreg : ¬ IsCriticalPt 5 g x) :
    0 < ‖levelNormalVec g E x‖ ^ 2 := by
  have hne : levelNormalVec g E x ≠ 0 := by
    intro h0
    apply hreg
    rw [isCriticalPt_iff_chart hE hx ((hg x).of_le (by norm_num))]
    ext v
    have hv : v = ∑ j : Fin 5, v j • EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [EuclideanSpace.single, Pi.single_apply]
    rw [hv, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : levelNormalVec g E x j = 0 := congrArg (fun u : Euc 5 => u j) h0
    rw [map_smul]
    have hj' : fderiv ℝ (g ∘ E.symm) (E x) (EuclideanSpace.single j (1 : ℝ)) = 0 := hj
    rw [hj', smul_zero]
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

private lemma fderiv_g_comp_level_val_eq_zero
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace (Euc 5) X] [IsManifold (𝓘(ℝ, Euc 5)) ∞ X]
    {g : X → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {c : ℝ} (hreg : ∀ x : X, g x = c → ¬ IsCriticalPt 5 g x)
    {p : {x : X // g x = c}}
    {e : OpenPartialHomeomorph {x : X // g x = c} Euc4}
    {E : OpenPartialHomeomorph X (Euc 5)}
    (he :
      let _ := regularLevelChartedSpace hg hreg
      let _ := (regular_level_is_smooth_4manifold hg hreg).1
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ {x : X // g x = c})
    (hE : E ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ X)
    (hp_e : p ∈ e.source) (hp_E : p.1 ∈ E.source) (u : Euc4) :
    fderiv ℝ (g ∘ E.symm) (E p.1) (fderiv ℝ (E ∘ Subtype.val ∘ e.symm) (e p) u) = 0 := by
  let _ := regularLevelChartedSpace hg hreg
  let _ := (regular_level_is_smooth_4manifold hg hreg).1
  have hval_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc 5)) ∞ (Subtype.val : {x : X // g x = c} → X) :=
    (regular_level_is_smooth_4manifold hg hreg).2
  have h1_cd : ContDiffAt ℝ ∞ (g ∘ E.symm) (E p.1) :=
    (contDiffOn_comp_chart_symm le_rfl hE hg).contDiffAt (E.open_target.mem_nhds (E.map_source hp_E))
  have h2_cd : ContDiffAt ℝ ∞ (E ∘ Subtype.val ∘ e.symm) (e p) := by
    have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc 5)) ∞ (E ∘ Subtype.val ∘ e.symm) (e p) :=
      ((contMDiffOn_of_mem_maximalAtlas hE).contMDiffAt
        (E.open_source.mem_nhds (by simp only [Function.comp_apply, e.left_inv hp_e]; exact hp_E))).comp (e p)
        ((hval_sm (e.symm (e p))).comp (e p)
          ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
            (e.open_target.mem_nhds (e.map_source hp_e))))
    exact contMDiffAt_iff_contDiffAt.mp hmd
  have hopen : IsOpen (e.target ∩ e.symm ⁻¹' (Subtype.val ⁻¹' E.source)) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target (E.open_source.preimage continuous_subtype_val)
  have hmem : e p ∈ e.target ∩ e.symm ⁻¹' (Subtype.val ⁻¹' E.source) :=
    ⟨e.map_source hp_e, by rw [Set.mem_preimage, Set.mem_preimage, e.left_inv hp_e]; exact hp_E⟩
  have hev : (g ∘ E.symm) ∘ (E ∘ Subtype.val ∘ e.symm) =ᶠ[𝓝 (e p)] fun _ => c := by
    filter_upwards [hopen.mem_nhds hmem] with z hz
    simp only [Function.comp_apply]
    rw [E.left_inv hz.2]
    exact (e.symm z).2
  have h1 : HasFDerivAt (g ∘ E.symm) (fderiv ℝ (g ∘ E.symm) (E p.1)) ((E ∘ Subtype.val ∘ e.symm) (e p)) := by
    simpa [Function.comp_apply, e.left_inv hp_e] using (h1_cd.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (E ∘ Subtype.val ∘ e.symm) (fderiv ℝ (E ∘ Subtype.val ∘ e.symm) (e p)) (e p) :=
    (h2_cd.differentiableAt (by simp)).hasFDerivAt
  have hzero := ((h1.comp (e p) h2).congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_const c (e p))
  exact DFunLike.congr_fun hzero u

/-- `levelFrameCLM g c E e p` is always bijective (hence has nonzero determinant). -/
private lemma levelFrameCLM_bijective_and_det_ne_zero
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace (Euc 5) X] [IsManifold (𝓘(ℝ, Euc 5)) ∞ X]
    {g : X → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {c : ℝ} (hreg : ∀ x : X, g x = c → ¬ IsCriticalPt 5 g x)
    {p : {x : X // g x = c}}
    {e : OpenPartialHomeomorph {x : X // g x = c} Euc4}
    {E : OpenPartialHomeomorph X (Euc 5)}
    (he :
      let _ := regularLevelChartedSpace hg hreg
      let _ := (regular_level_is_smooth_4manifold hg hreg).1
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ {x : X // g x = c})
    (hE : E ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ X)
    (hp_e : p ∈ e.source) (hp_E : p.1 ∈ E.source) :
    Function.Bijective (levelFrameCLM g c E e p) ∧
      LinearMap.det (levelFrameCLM g c E e p).toLinearMap ≠ 0 := by
  have hinj : Function.Injective (levelFrameCLM g c E e p).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hz' : fderiv ℝ (E ∘ Subtype.val ∘ e.symm) (e p) (euc4ProdRealIsoEuc5.symm z).1 +
        (euc4ProdRealIsoEuc5.symm z).2 • levelNormalVec g E p.1 = 0 := by
      simpa [levelFrameCLM] using hz
    have hL := congrArg (fderiv ℝ (g ∘ E.symm) (E p.1)) hz'
    rw [map_add, map_smul, smul_eq_mul, map_zero,
      fderiv_g_comp_level_val_eq_zero hg hreg he hE hp_e hp_E, zero_add,
      levelNormalVec_pairing] at hL
    have hpos := levelNormalVec_norm_sq_pos hg hE hp_E (hreg p.1 p.2)
    have ht0 : (euc4ProdRealIsoEuc5.symm z).2 = 0 :=
      (mul_eq_zero.mp hL).resolve_right hpos.ne'
    rw [ht0, zero_smul, add_zero] at hz'
    have hu0 : (euc4ProdRealIsoEuc5.symm z).1 = 0 :=
      regularLevel_val_fderiv_injective hg hreg he hE hp_e hp_E (hz'.trans (map_zero _).symm)
    have hpair : euc4ProdRealIsoEuc5.symm z = 0 := Prod.ext hu0 ht0
    have h0 := congrArg euc4ProdRealIsoEuc5 hpair
    simpa [map_zero] using h0
  have hbij : Function.Bijective (levelFrameCLM g c E e p).toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hdet_ne : LinearMap.det (levelFrameCLM g c E e p).toLinearMap ≠ 0 := by
    rw [det_ne_zero_iff_range_eq_top]
    exact LinearMap.range_eq_top.mpr hbij.2
  exact ⟨hbij, hdet_ne⟩

/-- Exact transformation of `det (levelFrameCLM g c E e p)` under change of 5D chart `E₁ ↦ E₂`:
multiplies by `λ * det D(E₂ ∘ E₁⁻¹)` with `λ > 0`! -/
private lemma levelFrameCLM_orientSign_change_5d_chart
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace (Euc 5) X] [IsManifold (𝓘(ℝ, Euc 5)) ∞ X]
    {g : X → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {c : ℝ} (hreg : ∀ x : X, g x = c → ¬ IsCriticalPt 5 g x)
    {p : {x : X // g x = c}}
    {e : OpenPartialHomeomorph {x : X // g x = c} Euc4}
    {E₁ E₂ : OpenPartialHomeomorph X (Euc 5)}
    (he :
      let _ := regularLevelChartedSpace hg hreg
      let _ := (regular_level_is_smooth_4manifold hg hreg).1
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ {x : X // g x = c})
    (hE₁ : E₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ X)
    (hE₂ : E₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ X)
    (hp_e : p ∈ e.source) (hp_E₁ : p.1 ∈ E₁.source) (hp_E₂ : p.1 ∈ E₂.source) :
    orientSign (LinearMap.det (levelFrameCLM g c E₂ e p).toLinearMap) =
      orientSign (LinearMap.det (fderiv ℝ (E₂ ∘ E₁.symm) (E₁ p.1)).toLinearMap) *
        orientSign (LinearMap.det (levelFrameCLM g c E₁ e p).toLinearMap) := by
  let _ := regularLevelChartedSpace hg hreg
  let _ := (regular_level_is_smooth_4manifold hg hreg).1
  have hval_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc 5)) ∞ (Subtype.val : {x : X // g x = c} → X) :=
    (regular_level_is_smooth_4manifold hg hreg).2
  let J : Euc 5 →L[ℝ] Euc 5 := fderiv ℝ (E₂ ∘ E₁.symm) (E₁ p.1)
  have htr12 := transition_fderiv_det_ne_zero hE₁ hE₂ hp_E₁ hp_E₂
  have htr21 := transition_fderiv_det_ne_zero hE₂ hE₁ hp_E₂ hp_E₁
  have hJ_bij : Function.Bijective J := by
    refine ⟨fun v₁ v₂ hEq => ?_, fun w => ⟨fderiv ℝ (E₁ ∘ E₂.symm) (E₂ p.1) w, ?_⟩⟩
    · have h1 := DFunLike.congr_fun htr21.2.1 v₁
      have h2 := DFunLike.congr_fun htr21.2.1 v₂
      have h3 := congrArg (fderiv ℝ (E₁ ∘ E₂.symm) (E₂ p.1)) hEq
      simpa [J] using h1.symm.trans (h3.trans h2)
    · simpa [J] using DFunLike.congr_fun htr12.2.1 w
  -- Chain rule for `D(E₂ ∘ Subtype.val ∘ e.symm) = J ∘ D(E₁ ∘ Subtype.val ∘ e.symm)`!
  have hD_comp : fderiv ℝ (E₂ ∘ Subtype.val ∘ e.symm) (e p) =
      J.comp (fderiv ℝ (E₁ ∘ Subtype.val ∘ e.symm) (e p)) := by
    have hD1_cd : ContDiffAt ℝ ∞ (E₁ ∘ Subtype.val ∘ e.symm) (e p) := by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc 5)) ∞ (E₁ ∘ Subtype.val ∘ e.symm) (e p) :=
        ((contMDiffOn_of_mem_maximalAtlas hE₁).contMDiffAt
          (E₁.open_source.mem_nhds (by simp only [Function.comp_apply, e.left_inv hp_e]; exact hp_E₁))).comp (e p)
          ((hval_sm (e.symm (e p))).comp (e p)
            ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
              (e.open_target.mem_nhds (e.map_source hp_e))))
      exact contMDiffAt_iff_contDiffAt.mp hmd
    have hopen : IsOpen (e.target ∩ e.symm ⁻¹' (Subtype.val ⁻¹' E₁.source)) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target (E₁.open_source.preimage continuous_subtype_val)
    have hmem : e p ∈ e.target ∩ e.symm ⁻¹' (Subtype.val ⁻¹' E₁.source) :=
      ⟨e.map_source hp_e, by rw [Set.mem_preimage, Set.mem_preimage, e.left_inv hp_e]; exact hp_E₁⟩
    have hev : (E₂ ∘ Subtype.val ∘ e.symm) =ᶠ[𝓝 (e p)]
        (E₂ ∘ E₁.symm) ∘ (E₁ ∘ Subtype.val ∘ e.symm) := by
      filter_upwards [hopen.mem_nhds hmem] with z hz
      simp only [Function.comp_apply]
      rw [E₁.left_inv hz.2]
    have h1 : HasFDerivAt (E₂ ∘ E₁.symm) J ((E₁ ∘ Subtype.val ∘ e.symm) (e p)) := by
      simpa [J, Function.comp_apply, e.left_inv hp_e] using (htr12.1.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (E₁ ∘ Subtype.val ∘ e.symm) (fderiv ℝ (E₁ ∘ Subtype.val ∘ e.symm) (e p)) (e p) :=
      (hD1_cd.differentiableAt (by simp)).hasFDerivAt
    exact ((h1.comp (e p) h2).congr_of_eventuallyEq hev).fderiv
  -- Chain rule for `dg`: `fderiv (g ∘ E₁.symm) (E₁ p.1) = fderiv (g ∘ E₂.symm) (E₂ p.1) ∘ J`!
  have hdg_comp : fderiv ℝ (g ∘ E₁.symm) (E₁ p.1) =
      (fderiv ℝ (g ∘ E₂.symm) (E₂ p.1)).comp J := by
    have hg2_cd : ContDiffAt ℝ ∞ (g ∘ E₂.symm) (E₂ p.1) :=
      (contDiffOn_comp_chart_symm le_rfl hE₂ hg).contDiffAt (E₂.open_target.mem_nhds (E₂.map_source hp_E₂))
    have hopen : IsOpen (E₁.target ∩ E₁.symm ⁻¹' E₂.source) :=
      E₁.continuousOn_symm.isOpen_inter_preimage E₁.open_target E₂.open_source
    have hmem : E₁ p.1 ∈ E₁.target ∩ E₁.symm ⁻¹' E₂.source :=
      ⟨E₁.map_source hp_E₁, by rwa [Set.mem_preimage, E₁.left_inv hp_E₁]⟩
    have hev : (g ∘ E₁.symm) =ᶠ[𝓝 (E₁ p.1)] (g ∘ E₂.symm) ∘ (E₂ ∘ E₁.symm) := by
      filter_upwards [hopen.mem_nhds hmem] with z hz
      simp only [Function.comp_apply]
      rw [E₂.left_inv hz.2]
    have h1 : HasFDerivAt (g ∘ E₂.symm) (fderiv ℝ (g ∘ E₂.symm) (E₂ p.1)) ((E₂ ∘ E₁.symm) (E₁ p.1)) := by
      simpa [Function.comp_apply, E₁.left_inv hp_E₁] using (hg2_cd.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (E₂ ∘ E₁.symm) J (E₁ p.1) :=
      (htr12.1.differentiableAt (by simp)).hasFDerivAt
    exact ((h1.comp (E₁ p.1) h2).congr_of_eventuallyEq hev).fderiv
  -- Express `levelNormalVec g E₂ p.1 = (J.comp (levelFrameCLM g c E₁ e p)) z₀`!
  have hF1 := levelFrameCLM_bijective_and_det_ne_zero hg hreg he hE₁ hp_e hp_E₁
  obtain ⟨z₀, hz₀⟩ := (hJ_bij.2.comp hF1.1.2) (levelNormalVec g E₂ p.1)
  let u₀ : Euc4 := (euc4ProdRealIsoEuc5.symm z₀).1
  let lam : ℝ := (euc4ProdRealIsoEuc5.symm z₀).2
  have hn₂_eq : levelNormalVec g E₂ p.1 =
      J (fderiv ℝ (E₁ ∘ Subtype.val ∘ e.symm) (e p) u₀ + lam • levelNormalVec g E₁ p.1) := by
    simpa [levelFrameCLM, u₀, lam] using hz₀.symm
  -- Pair with `fderiv (g ∘ E₂.symm) (E₂ p.1)` to prove `0 < lam`!
  have hlam_pos : 0 < lam := by
    have hL := congrArg (fderiv ℝ (g ∘ E₂.symm) (E₂ p.1)) hn₂_eq
    have hcomp_apply : ∀ v : Euc 5,
        fderiv ℝ (g ∘ E₂.symm) (E₂ p.1) (J v) = fderiv ℝ (g ∘ E₁.symm) (E₁ p.1) v := fun v => by
      rw [hdg_comp]; rfl
    rw [hcomp_apply, map_add, map_smul, smul_eq_mul,
      fderiv_g_comp_level_val_eq_zero hg hreg he hE₁ hp_e hp_E₁, zero_add,
      levelNormalVec_pairing, levelNormalVec_pairing] at hL
    have hp1 := levelNormalVec_norm_sq_pos hg hE₁ hp_E₁ (hreg p.1 p.2)
    have hp2 := levelNormalVec_norm_sq_pos hg hE₂ hp_E₂ (hreg p.1 p.2)
    nlinarith
  -- Factor `levelFrameCLM g c E₂ e p = J.comp ((levelFrameCLM g c E₁ e p).comp (euc5UpperBlock id u₀ lam))`!
  have hfact : levelFrameCLM g c E₂ e p =
      J.comp ((levelFrameCLM g c E₁ e p).comp (euc5UpperBlock (ContinuousLinearMap.id ℝ Euc4) u₀ lam)) := by
    apply ContinuousLinearMap.ext
    intro z
    have hblk : euc4ProdRealIsoEuc5.symm (euc5UpperBlock (ContinuousLinearMap.id ℝ Euc4) u₀ lam z) =
        ((euc4ProdRealIsoEuc5.symm z).1 + (euc4ProdRealIsoEuc5.symm z).2 • u₀,
          lam * (euc4ProdRealIsoEuc5.symm z).2) := by
      change euc4ProdRealIsoEuc5.symm (euc4ProdRealIsoEuc5
        ((euc4ProdRealIsoEuc5.symm z).1 + (euc4ProdRealIsoEuc5.symm z).2 • u₀,
          lam * (euc4ProdRealIsoEuc5.symm z).2)) = _
      exact euc4ProdRealIsoEuc5.symm_apply_apply _
    change fderiv ℝ (E₂ ∘ Subtype.val ∘ e.symm) (e p) (euc4ProdRealIsoEuc5.symm z).1 +
        (euc4ProdRealIsoEuc5.symm z).2 • levelNormalVec g E₂ p.1 =
      J (fderiv ℝ (E₁ ∘ Subtype.val ∘ e.symm) (e p)
          (euc4ProdRealIsoEuc5.symm (euc5UpperBlock (ContinuousLinearMap.id ℝ Euc4) u₀ lam z)).1 +
        (euc4ProdRealIsoEuc5.symm (euc5UpperBlock (ContinuousLinearMap.id ℝ Euc4) u₀ lam z)).2 •
          levelNormalVec g E₁ p.1)
    rw [hblk, hD_comp, hn₂_eq]
    simp only [ContinuousLinearMap.comp_apply, map_add, map_smul, smul_add, smul_smul, mul_comm lam]
    abel
  have hdet_eq : LinearMap.det (levelFrameCLM g c E₂ e p).toLinearMap =
      LinearMap.det J.toLinearMap *
        (LinearMap.det (levelFrameCLM g c E₁ e p).toLinearMap * lam) := by
    rw [hfact]
    change LinearMap.det (J.toLinearMap.comp ((levelFrameCLM g c E₁ e p).toLinearMap.comp
      (euc5UpperBlock (ContinuousLinearMap.id ℝ Euc4) u₀ lam).toLinearMap)) = _
    rw [LinearMap.det_comp, LinearMap.det_comp, det_euc5UpperBlock]
    have hid_det : LinearMap.det (ContinuousLinearMap.id ℝ Euc4).toLinearMap = 1 := LinearMap.det_id
    rw [hid_det, mul_one]
  rw [hdet_eq, orientSign_mul htr12.2.2 (mul_ne_zero hF1.2 hlam_pos.ne'),
    orientSign_mul hF1.2 hlam_pos.ne', orientSign_of_pos hlam_pos, mul_one]

/-- Exact transformation of `det (levelFrameCLM g c E e p)` under change of 4D chart `e₁ ↦ e₂`:
multiplies by `det D(e₁ ∘ e₂⁻¹)` (same sign as `det D(e₂ ∘ e₁⁻¹)`)! -/
private lemma levelFrameCLM_orientSign_change_4d_chart
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace (Euc 5) X] [IsManifold (𝓘(ℝ, Euc 5)) ∞ X]
    {g : X → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {c : ℝ} (hreg : ∀ x : X, g x = c → ¬ IsCriticalPt 5 g x)
    {p : {x : X // g x = c}}
    {e₁ e₂ : OpenPartialHomeomorph {x : X // g x = c} Euc4}
    {E : OpenPartialHomeomorph X (Euc 5)}
    (he₁ :
      let _ := regularLevelChartedSpace hg hreg
      let _ := (regular_level_is_smooth_4manifold hg hreg).1
      e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ {x : X // g x = c})
    (he₂ :
      let _ := regularLevelChartedSpace hg hreg
      let _ := (regular_level_is_smooth_4manifold hg hreg).1
      e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ {x : X // g x = c})
    (hE : E ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ X)
    (hp₁ : p ∈ e₁.source) (hp₂ : p ∈ e₂.source) (hp_E : p.1 ∈ E.source) :
    orientSign (LinearMap.det (levelFrameCLM g c E e₂ p).toLinearMap) =
      orientSign (LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap) *
        orientSign (LinearMap.det (levelFrameCLM g c E e₁ p).toLinearMap) := by
  let _ := regularLevelChartedSpace hg hreg
  let _ := (regular_level_is_smooth_4manifold hg hreg).1
  have hval_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc 5)) ∞ (Subtype.val : {x : X // g x = c} → X) :=
    (regular_level_is_smooth_4manifold hg hreg).2
  have htr12 := transition_fderiv_det_ne_zero he₁ he₂ hp₁ hp₂
  have htr21 := transition_fderiv_det_ne_zero he₂ he₁ hp₂ hp₁
  have hD_comp : fderiv ℝ (E ∘ Subtype.val ∘ e₂.symm) (e₂ p) =
      (fderiv ℝ (E ∘ Subtype.val ∘ e₁.symm) (e₁ p)).comp (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ p)) := by
    have hD1_cd : ContDiffAt ℝ ∞ (E ∘ Subtype.val ∘ e₁.symm) (e₁ p) := by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc 5)) ∞ (E ∘ Subtype.val ∘ e₁.symm) (e₁ p) :=
        ((contMDiffOn_of_mem_maximalAtlas hE).contMDiffAt
          (E.open_source.mem_nhds (by simp only [Function.comp_apply, e₁.left_inv hp₁]; exact hp_E))).comp (e₁ p)
          ((hval_sm (e₁.symm (e₁ p))).comp (e₁ p)
            ((contMDiffOn_symm_of_mem_maximalAtlas he₁).contMDiffAt
              (e₁.open_target.mem_nhds (e₁.map_source hp₁))))
      exact contMDiffAt_iff_contDiffAt.mp hmd
    have hopen : IsOpen (e₂.target ∩ e₂.symm ⁻¹' e₁.source) :=
      e₂.continuousOn_symm.isOpen_inter_preimage e₂.open_target e₁.open_source
    have hmem : e₂ p ∈ e₂.target ∩ e₂.symm ⁻¹' e₁.source :=
      ⟨e₂.map_source hp₂, by rwa [Set.mem_preimage, e₂.left_inv hp₂]⟩
    have hev : (E ∘ Subtype.val ∘ e₂.symm) =ᶠ[𝓝 (e₂ p)]
        (E ∘ Subtype.val ∘ e₁.symm) ∘ (e₁ ∘ e₂.symm) := by
      filter_upwards [hopen.mem_nhds hmem] with z hz
      simp only [Function.comp_apply]
      rw [e₁.left_inv hz.2]
    have h1 : HasFDerivAt (E ∘ Subtype.val ∘ e₁.symm) (fderiv ℝ (E ∘ Subtype.val ∘ e₁.symm) (e₁ p))
        ((e₁ ∘ e₂.symm) (e₂ p)) := by
      simpa [Function.comp_apply, e₂.left_inv hp₂] using (hD1_cd.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (e₁ ∘ e₂.symm) (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ p)) (e₂ p) :=
      (htr21.1.differentiableAt (by simp)).hasFDerivAt
    exact ((h1.comp (e₂ p) h2).congr_of_eventuallyEq hev).fderiv
  have hfact : levelFrameCLM g c E e₂ p =
      (levelFrameCLM g c E e₁ p).comp (euc5UpperBlock (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ p)) 0 1) := by
    apply ContinuousLinearMap.ext
    intro z
    have hblk : euc4ProdRealIsoEuc5.symm (euc5UpperBlock (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ p)) 0 1 z) =
        (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ p) (euc4ProdRealIsoEuc5.symm z).1,
          (euc4ProdRealIsoEuc5.symm z).2) := by
      change euc4ProdRealIsoEuc5.symm (euc4ProdRealIsoEuc5
        (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ p) (euc4ProdRealIsoEuc5.symm z).1 +
          (euc4ProdRealIsoEuc5.symm z).2 • (0 : Euc4),
          1 * (euc4ProdRealIsoEuc5.symm z).2)) = _
      rw [euc4ProdRealIsoEuc5.symm_apply_apply, smul_zero, add_zero, one_mul]
    change fderiv ℝ (E ∘ Subtype.val ∘ e₂.symm) (e₂ p) (euc4ProdRealIsoEuc5.symm z).1 +
        (euc4ProdRealIsoEuc5.symm z).2 • levelNormalVec g E p.1 =
      fderiv ℝ (E ∘ Subtype.val ∘ e₁.symm) (e₁ p)
          (euc4ProdRealIsoEuc5.symm (euc5UpperBlock (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ p)) 0 1 z)).1 +
        (euc4ProdRealIsoEuc5.symm (euc5UpperBlock (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ p)) 0 1 z)).2 •
          levelNormalVec g E p.1
    rw [hblk, hD_comp, ContinuousLinearMap.comp_apply]
  have hF1 := levelFrameCLM_bijective_and_det_ne_zero hg hreg he₁ hE hp₁ hp_E
  have hdet_eq : LinearMap.det (levelFrameCLM g c E e₂ p).toLinearMap =
      LinearMap.det (levelFrameCLM g c E e₁ p).toLinearMap *
        LinearMap.det (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ p)).toLinearMap := by
    rw [hfact]
    change LinearMap.det ((levelFrameCLM g c E e₁ p).toLinearMap.comp
      (euc5UpperBlock (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ p)) 0 1).toLinearMap) = _
    rw [LinearMap.det_comp, det_euc5UpperBlock, one_mul]
  have hdet_inv : LinearMap.det (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ p)).toLinearMap =
      (LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap)⁻¹ := by
    have hprod := congrArg (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) htr12.2.1
    change LinearMap.det ((fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap.comp
      (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ p)).toLinearMap) =
      LinearMap.det (LinearMap.id : Euc4 →ₗ[ℝ] Euc4) at hprod
    rw [LinearMap.det_comp, LinearMap.det_id] at hprod
    exact eq_inv_of_mul_eq_one_right hprod
  rw [hdet_eq, orientSign_mul hF1.2 htr21.2.2, hdet_inv, orientSign_inv htr12.2.2, mul_comm]

private def levelChartSign
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace (Euc 5) X] [IsManifold (𝓘(ℝ, Euc 5)) ∞ X]
    (orientX : SmoothOrientation 5 X)
    {g : X → ℝ} {c : ℝ}
    (e : OpenPartialHomeomorph {x : X // g x = c} Euc4) (p : {x : X // g x = c}) : ℤ :=
  orientX.chartSign (chartAt (Euc 5) p.1) p.1 *
    orientSign (LinearMap.det (levelFrameCLM g c (chartAt (Euc 5) p.1) e p).toLinearMap)

private lemma levelChartSign_eq_of_chart
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace (Euc 5) X] [IsManifold (𝓘(ℝ, Euc 5)) ∞ X]
    (orientX : SmoothOrientation 5 X)
    {g : X → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {c : ℝ} (hreg : ∀ x : X, g x = c → ¬ IsCriticalPt 5 g x)
    {p : {x : X // g x = c}}
    {e : OpenPartialHomeomorph {x : X // g x = c} Euc4}
    {E : OpenPartialHomeomorph X (Euc 5)}
    (he :
      let _ := regularLevelChartedSpace hg hreg
      let _ := (regular_level_is_smooth_4manifold hg hreg).1
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ {x : X // g x = c})
    (hE : E ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ X)
    (hp_e : p ∈ e.source) (hp_E : p.1 ∈ E.source) :
    levelChartSign orientX e p =
      orientX.chartSign E p.1 *
        orientSign (LinearMap.det (levelFrameCLM g c E e p).toLinearMap) := by
  let _ := regularLevelChartedSpace hg hreg
  let _ := (regular_level_is_smooth_4manifold hg hreg).1
  let E₀ := chartAt (Euc 5) p.1
  have hE₀ : E₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ X := IsManifold.chart_mem_maximalAtlas p.1
  have hp₀ : p.1 ∈ E₀.source := mem_chart_source (Euc 5) p.1
  have hchgX : orientX.chartSign E p.1 =
      orientSign (LinearMap.det (fderiv ℝ (E ∘ E₀.symm) (E₀ p.1)).toLinearMap) *
        orientX.chartSign E₀ p.1 :=
    orientX.chartSign_compat E₀ hE₀ E hE p.1 hp₀ hp_E
  have hchgF := levelFrameCLM_orientSign_change_5d_chart hg hreg he hE₀ hE hp_e hp₀ hp_E
  change orientX.chartSign E₀ p.1 *
      orientSign (LinearMap.det (levelFrameCLM g c E₀ e p).toLinearMap) = _
  rw [hchgX, hchgF]
  have hsq : orientSign (LinearMap.det (fderiv ℝ (E ∘ E₀.symm) (E₀ p.1)).toLinearMap) *
      orientSign (LinearMap.det (fderiv ℝ (E ∘ E₀.symm) (E₀ p.1)).toLinearMap) = 1 :=
    orientSign_mul_self _
  calc orientX.chartSign E₀ p.1 *
        orientSign (LinearMap.det (levelFrameCLM g c E₀ e p).toLinearMap)
      = (orientSign (LinearMap.det (fderiv ℝ (E ∘ E₀.symm) (E₀ p.1)).toLinearMap) *
          orientSign (LinearMap.det (fderiv ℝ (E ∘ E₀.symm) (E₀ p.1)).toLinearMap)) *
        (orientX.chartSign E₀ p.1 *
          orientSign (LinearMap.det (levelFrameCLM g c E₀ e p).toLinearMap)) := by rw [hsq, one_mul]
    _ = _ := by ring

private lemma levelChartSign_locallyConstant
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace (Euc 5) X] [IsManifold (𝓘(ℝ, Euc 5)) ∞ X]
    (orientX : SmoothOrientation 5 X)
    {g : X → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {c : ℝ} (hreg : ∀ x : X, g x = c → ¬ IsCriticalPt 5 g x)
    {e : OpenPartialHomeomorph {x : X // g x = c} Euc4}
    (he :
      let _ := regularLevelChartedSpace hg hreg
      let _ := (regular_level_is_smooth_4manifold hg hreg).1
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ {x : X // g x = c})
    {p₀ : {x : X // g x = c}} (hp₀ : p₀ ∈ e.source) :
    ∀ᶠ p in 𝓝 p₀, levelChartSign orientX e p = levelChartSign orientX e p₀ := by
  let _ := regularLevelChartedSpace hg hreg
  let _ := (regular_level_is_smooth_4manifold hg hreg).1
  have hval_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc 5)) ∞ (Subtype.val : {x : X // g x = c} → X) :=
    (regular_level_is_smooth_4manifold hg hreg).2
  let E₀ := chartAt (Euc 5) p₀.1
  have hE₀ : E₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ X := IsManifold.chart_mem_maximalAtlas p₀.1
  have hp₀_E : p₀.1 ∈ E₀.source := mem_chart_source (Euc 5) p₀.1
  let V : Set {x : X // g x = c} := e.source ∩ Subtype.val ⁻¹' E₀.source
  have hV_open : IsOpen V := e.open_source.inter (E₀.open_source.preimage continuous_subtype_val)
  have hp₀_V : p₀ ∈ V := ⟨hp₀, hp₀_E⟩
  let U_e : Set Euc4 := e.target ∩ e.symm ⁻¹' (Subtype.val ⁻¹' E₀.source)
  have hUe_open : IsOpen U_e :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target (E₀.open_source.preimage continuous_subtype_val)
  have hmap_cd : ContDiffOn ℝ ∞ (E₀ ∘ Subtype.val ∘ e.symm) U_e := by
    have hmd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc 5)) ∞ (E₀ ∘ Subtype.val ∘ e.symm) U_e :=
      (contMDiffOn_of_mem_maximalAtlas hE₀).comp
        (hval_sm.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas he).mono Set.inter_subset_left))
        Set.inter_subset_right
    exact contMDiffOn_iff_contDiffOn.mp hmd
  have hD_cont : ContinuousOn (fun p : {x : X // g x = c} => fderiv ℝ (E₀ ∘ Subtype.val ∘ e.symm) (e p)) V :=
    ((hmap_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_fderiv_of_isOpen hUe_open le_rfl).comp
      (e.continuousOn.mono Set.inter_subset_left) fun p hp =>
        ⟨e.map_source hp.1, by rw [Set.mem_preimage, Set.mem_preimage, e.left_inv hp.1]; exact hp.2⟩
  have hg_cd : ContDiffOn ℝ ∞ (g ∘ E₀.symm) E₀.target := contDiffOn_comp_chart_symm le_rfl hE₀ hg
  have hn_cont : ContinuousOn (fun p : {x : X // g x = c} => levelNormalVec g E₀ p.1) V := by
    let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc 5 :=
      (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
    have hE0_V : ContinuousOn (fun p : {x : X // g x = c} => E₀ p.1) V :=
      E₀.continuousOn.comp continuous_subtype_val.continuousOn fun p hp => hp.2
    have hfd_cont : ContinuousOn (fderiv ℝ (g ∘ E₀.symm)) E₀.target :=
      (hg_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_fderiv_of_isOpen E₀.open_target le_rfl
    have hfd_V : ContinuousOn (fun p : {x : X // g x = c} => fderiv ℝ (g ∘ E₀.symm) (E₀ p.1)) V :=
      hfd_cont.comp hE0_V fun p hp => E₀.map_source hp.2
    have hpi : ContinuousOn (fun p : {x : X // g x = c} => fun j : Fin 5 =>
        fderiv ℝ (g ∘ E₀.symm) (E₀ p.1) (EuclideanSpace.single j (1 : ℝ))) V :=
      continuousOn_pi.mpr fun j =>
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp_continuousOn hfd_V
    exact toEuc.continuous.comp_continuousOn hpi
  have hF_cont : ContinuousOn (fun p : {x : X // g x = c} => levelFrameCLM g c E₀ e p) V := by
    have h1 : ContinuousOn (fun p : {x : X // g x = c} =>
        (fderiv ℝ (E₀ ∘ Subtype.val ∘ e.symm) (e p)).comp
          ((ContinuousLinearMap.fst ℝ Euc4 ℝ).comp euc4ProdRealIsoEuc5.symm.toContinuousLinearMap)) V :=
      (((ContinuousLinearMap.compL ℝ (Euc 5) Euc4 (Euc 5)).flip
        ((ContinuousLinearMap.fst ℝ Euc4 ℝ).comp euc4ProdRealIsoEuc5.symm.toContinuousLinearMap)).continuous).comp_continuousOn
        hD_cont
    have h2 : ContinuousOn (fun p : {x : X // g x = c} =>
        ((ContinuousLinearMap.snd ℝ Euc4 ℝ).comp euc4ProdRealIsoEuc5.symm.toContinuousLinearMap).smulRight
          (levelNormalVec g E₀ p.1)) V :=
      ((ContinuousLinearMap.smulRightL ℝ (Euc 5) (Euc 5))
        ((ContinuousLinearMap.snd ℝ Euc4 ℝ).comp euc4ProdRealIsoEuc5.symm.toContinuousLinearMap)).continuous.comp_continuousOn
        hn_cont
    exact h1.add h2
  have hdet_clm : Continuous (fun L : Euc 5 →L[ℝ] Euc 5 => LinearMap.det L.toLinearMap) := by
    have hmat : Continuous (fun L : Euc 5 →L[ℝ] Euc 5 =>
        LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis L.toLinearMap) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      have hEq : (fun L : Euc 5 →L[ℝ] Euc 5 =>
          LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis L.toLinearMap i j) =
          fun L => (L (EuclideanSpace.single j (1 : ℝ))) i := by
        funext L
        simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
      rw [hEq]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (ContinuousLinearMap.apply ℝ (Euc 5) (EuclideanSpace.single j (1 : ℝ))).continuous
    have hdet_eq : (fun L : Euc 5 →L[ℝ] Euc 5 => LinearMap.det L.toLinearMap) =
        fun L => Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis L.toLinearMap) := by
      funext L; exact (LinearMap.det_toMatrix _ L.toLinearMap).symm
    rw [hdet_eq]; exact hmat.matrix_det
  have hdet_cont : ContinuousAt
      (fun p : {x : X // g x = c} => LinearMap.det (levelFrameCLM g c E₀ e p).toLinearMap) p₀ :=
    (hdet_clm.comp_continuousOn hF_cont).continuousAt (hV_open.mem_nhds hp₀_V)
  have hdet0_ne := (levelFrameCLM_bijective_and_det_ne_zero hg hreg he hE₀ hp₀ hp₀_E).2
  have hev_sign : ∀ᶠ p in 𝓝 p₀,
      orientSign (LinearMap.det (levelFrameCLM g c E₀ e p).toLinearMap) =
        orientSign (LinearMap.det (levelFrameCLM g c E₀ e p₀).toLinearMap) := by
    rcases lt_or_gt_of_ne hdet0_ne with hlt | hgt
    · filter_upwards [hdet_cont.eventually (Iio_mem_nhds hlt)] with p hp
      simp [orientSign, not_lt.mpr hp.le, not_lt.mpr hlt.le]
    · filter_upwards [hdet_cont.eventually (Ioi_mem_nhds hgt)] with p hp
      simp [orientSign, hp, hgt]
  have hev_X := continuous_subtype_val.continuousAt.eventually
    (orientX.chartSign_locallyConstant E₀ hE₀ p₀.1 hp₀_E)
  filter_upwards [hV_open.mem_nhds hp₀_V, hev_sign, hev_X] with p hpV hs hX
  rw [levelChartSign_eq_of_chart orientX hg hreg he hE₀ hpV.1 hpV.2,
    levelChartSign_eq_of_chart orientX hg hreg he hE₀ hp₀ hp₀_E,
    hX, hs]

/-- **UNCONDITIONAL Regular-Level Induced 4D Orientation (`inducedRegularLevelOrientation_4d_general`)**:
For ANY smooth metrizable second-countable 5-manifold `X`, ANY smooth orientation
`orientX : SmoothOrientation 5 X`, ANY `C^∞` function `g : X → ℝ`, and ANY regular value `c : ℝ`,
constructs the canonical, chart-invariant **`SmoothOrientation 4 {x : X // g x = c}`** on the
smooth regular 4-manifold `{x : X // g x = c}` (with `regularLevelChartedSpace hg hreg`)! -/
def inducedRegularLevelOrientation_4d_general
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace (Euc 5) X] [IsManifold (𝓘(ℝ, Euc 5)) ∞ X]
    (orientX : SmoothOrientation 5 X)
    {g : X → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {c : ℝ} (hreg : ∀ x : X, g x = c → ¬ IsCriticalPt 5 g x) :
    let _ := regularLevelChartedSpace hg hreg
    let _ := (regular_level_is_smooth_4manifold hg hreg).1
    SmoothOrientation 4 {x : X // g x = c} :=
  let _ := regularLevelChartedSpace hg hreg
  let _ := (regular_level_is_smooth_4manifold hg hreg).1
  { chartSign := levelChartSign orientX
    chartSign_eq_pm_one := fun e _ p _ => by
      have h1 := orientX.chartSign_eq_pm_one (chartAt (Euc 5) p.1)
        (IsManifold.chart_mem_maximalAtlas p.1) p.1 (mem_chart_source (Euc 5) p.1)
      have h2 := orientSign_eq_pm_one
        (LinearMap.det (levelFrameCLM g c (chartAt (Euc 5) p.1) e p).toLinearMap)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [levelChartSign, h1, h2]
    chartSign_compat := fun e₁ he₁ e₂ he₂ p hp₁ hp₂ => by
      have hE₀ : chartAt (Euc 5) p.1 ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ X :=
        IsManifold.chart_mem_maximalAtlas p.1
      have hchg := levelFrameCLM_orientSign_change_4d_chart hg hreg he₁ he₂ hE₀ hp₁ hp₂
        (mem_chart_source (Euc 5) p.1)
      change orientX.chartSign (chartAt (Euc 5) p.1) p.1 *
          orientSign (LinearMap.det (levelFrameCLM g c (chartAt (Euc 5) p.1) e₂ p).toLinearMap) =
        orientSign (LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap) *
          (orientX.chartSign (chartAt (Euc 5) p.1) p.1 *
            orientSign (LinearMap.det (levelFrameCLM g c (chartAt (Euc 5) p.1) e₁ p).toLinearMap))
      rw [hchg]; ring
    chartSign_locallyConstant := fun e he p₀ hp₀ =>
      levelChartSign_locallyConstant orientX hg hreg he hp₀ }

/-- **5D Ambient-Chart Independence of `inducedRegularLevelOrientation_4d_general`**:
For EVERY ambient maximal-atlas 5D chart `E` containing `p.1` and EVERY 4D chart `e` containing `p`,
`(inducedRegularLevelOrientation_4d_general orientX hg hreg).chartSign e p` equals
`orientX.chartSign E p.1 * orientSign (det (levelFrameCLM g c E e p))`! -/
theorem inducedRegularLevelOrientation_4d_general_eq_of_chart
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace (Euc 5) X] [IsManifold (𝓘(ℝ, Euc 5)) ∞ X]
    (orientX : SmoothOrientation 5 X)
    {g : X → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {c : ℝ} (hreg : ∀ x : X, g x = c → ¬ IsCriticalPt 5 g x)
    {p : {x : X // g x = c}}
    {e : OpenPartialHomeomorph {x : X // g x = c} Euc4}
    {E : OpenPartialHomeomorph X (Euc 5)}
    (he :
      let _ := regularLevelChartedSpace hg hreg
      let _ := (regular_level_is_smooth_4manifold hg hreg).1
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ {x : X // g x = c})
    (hE : E ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ X)
    (hp_e : p ∈ e.source) (hp_E : p.1 ∈ E.source) :
    let _ := regularLevelChartedSpace hg hreg
    let _ := (regular_level_is_smooth_4manifold hg hreg).1
    (inducedRegularLevelOrientation_4d_general orientX hg hreg).chartSign e p =
      orientX.chartSign E p.1 *
        orientSign (LinearMap.det (levelFrameCLM g c E e p).toLinearMap) :=
  levelChartSign_eq_of_chart orientX hg hreg he hE hp_e hp_E

/-- **Local Constancy of `inducedRegularLevelOrientation_4d_general`**:
Whenever `orientX.chartSign E` is locally constant on 5D charts, the induced 4D orientation
`chartSign e` is locally constant on EVERY 4D maximal-atlas chart `e`! -/
theorem inducedRegularLevelOrientation_4d_general_locallyConstant
    {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace (Euc 5) X] [IsManifold (𝓘(ℝ, Euc 5)) ∞ X]
    (orientX : SmoothOrientation 5 X)
    (_hlocX : ∀ E ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ X, ∀ x ∈ E.source,
      ∀ᶠ y in 𝓝 x, orientX.chartSign E y = orientX.chartSign E x)
    {g : X → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {c : ℝ} (hreg : ∀ x : X, g x = c → ¬ IsCriticalPt 5 g x)
    {e : OpenPartialHomeomorph {x : X // g x = c} Euc4}
    (he :
      let _ := regularLevelChartedSpace hg hreg
      let _ := (regular_level_is_smooth_4manifold hg hreg).1
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ {x : X // g x = c})
    {p₀ : {x : X // g x = c}} (hp₀ : p₀ ∈ e.source) :
    let _ := regularLevelChartedSpace hg hreg
    let _ := (regular_level_is_smooth_4manifold hg hreg).1
    ∀ᶠ p in 𝓝 p₀,
      (inducedRegularLevelOrientation_4d_general orientX hg hreg).chartSign e p =
        (inducedRegularLevelOrientation_4d_general orientX hg hreg).chartSign e p₀ :=
  levelChartSign_locallyConstant orientX hg hreg he hp₀

section IntermediateLevelOrientations

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- **UNCONDITIONAL Regular-Level Induced 4D Orientation on ALL 5 Intermediate Levels `S.intermediateLevel k`**:
For EVERY `S : WallTrappedSelfIndexedStructure hU D eU δ` and EVERY `k : Fin 5`, ANY ambient
`SmoothOrientation 5 (CappedInterior U)` canonically induces **`SmoothOrientation 4 (S.intermediateLevel k)`**! -/
def inducedRegularLevelOrientation_4d
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (orientInt : SmoothOrientation 5 (CappedInterior U)) (k : Fin 5) :
    let _ := S.intermediateLevelChartedSpace k
    let _ := S.intermediateLevel_isManifold k
    SmoothOrientation 4 (S.intermediateLevel k) :=
  inducedRegularLevelOrientation_4d_general orientInt S.F_self_smooth_int (S.regular_five_levels k)

/-- **UNCONDITIONAL Intermediate-Level 4D Orientation Directly from `SmoothOrientation 4 P`**:
Combines `smoothOrientation_of_product_interval` with `inducedRegularLevelOrientation_4d`! -/
def inducedIntermediateLevelOrientation_of_base
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (orientP : SmoothOrientation 4 P) (k : Fin 5) :
    let _ := S.intermediateLevelChartedSpace k
    let _ := S.intermediateLevel_isManifold k
    SmoothOrientation 4 (S.intermediateLevel k) :=
  inducedRegularLevelOrientation_4d S (smoothOrientation_of_product_interval U orientP) k

end IntermediateLevelOrientations

end InducedOrientations

/-! ## Part 2 — Unconditional Wall-Trapped Descending & Ascending Sphere Transport on ALL 5 Intermediate Levels -/

/-! ### Part 2A — Uniform `C^∞` Stereographic Sphere Charts (`d : ℕ`, including `d = 0`) & Local Morse Spheres -/

section StereographicSphereCharts

/-- Uniform inverse stereographic embedding `Euc d → Euc (d + 1)` into `Metric.sphere 0 r`,
valid across ALL dimensions `d : ℕ` (including `d = 0`, where `0 ↦ -r • e₀`). -/
def stereographicSphereEmb (d : ℕ) (r : ℝ) (u : Euc d) : Euc (d + 1) :=
  WithLp.toLp 2 fun i : Fin (d + 1) =>
    if h : i.1 < d then (2 * r / (1 + ‖u‖ ^ 2)) * u ⟨i.1, h⟩
    else r * (‖u‖ ^ 2 - 1) / (1 + ‖u‖ ^ 2)

/-- Southern stereographic chart covering `{y ∈ S^d(r) | y d ≤ 0}` on `Metric.closedBall 0 1`. -/
abbrev stereoChartPlus (d : ℕ) (r : ℝ) : Euc d → Euc (d + 1) := stereographicSphereEmb d r

/-- Northern stereographic chart covering `{y ∈ S^d(r) | 0 ≤ y d}` on `Metric.closedBall 0 1`. -/
def stereoChartMinus (d : ℕ) (r : ℝ) (u : Euc d) : Euc (d + 1) := -stereographicSphereEmb d r u

private lemma norm_sq_euc_eq_sum_sq {d : ℕ} (u : Euc d) :
    ‖u‖ ^ 2 = ∑ j : Fin d, (u j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma contDiff_norm_sq_euc (d : ℕ) : ContDiff ℝ ∞ (fun u : Euc d => ‖u‖ ^ 2) := by
  have hEq : (fun u : Euc d => ‖u‖ ^ 2) = fun u => ∑ j : Fin d, (u j) ^ 2 :=
    funext norm_sq_euc_eq_sum_sq
  rw [hEq]
  exact ContDiff.sum fun j _ =>
    ((EuclideanSpace.proj (𝕜 := ℝ) j : Euc d →L[ℝ] ℝ).contDiff).pow 2

lemma contDiff_stereographicSphereEmb (d : ℕ) (r : ℝ) :
    ContDiff ℝ ∞ (stereographicSphereEmb d r) := by
  let toEuc : (Fin (d + 1) → ℝ) ≃L[ℝ] Euc (d + 1) :=
    (WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)).symm.toContinuousLinearEquiv
  have hden_cd : ContDiff ℝ ∞ (fun u : Euc d => 1 + ‖u‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq_euc d)
  have hden_ne : ∀ u : Euc d, 1 + ‖u‖ ^ 2 ≠ 0 := fun u => by positivity
  refine toEuc.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  by_cases h : i.1 < d
  · simp only [h, ↓reduceDIte]
    exact (contDiff_const.div hden_cd hden_ne).mul
      (EuclideanSpace.proj (𝕜 := ℝ) ⟨i.1, h⟩ : Euc d →L[ℝ] ℝ).contDiff
  · simp only [h, ↓reduceDIte]
    exact (contDiff_const.mul ((contDiff_norm_sq_euc d).sub contDiff_const)).div hden_cd hden_ne

lemma contDiff_stereoChartMinus (d : ℕ) (r : ℝ) :
    ContDiff ℝ ∞ (stereoChartMinus d r) :=
  (contDiff_stereographicSphereEmb d r).neg

lemma norm_stereographicSphereEmb (d : ℕ) {r : ℝ} (hr : 0 < r) (u : Euc d) :
    ‖stereographicSphereEmb d r u‖ = r := by
  have hden_pos : 0 < 1 + ‖u‖ ^ 2 := by positivity
  have hsq : ‖stereographicSphereEmb d r u‖ ^ 2 = r ^ 2 := by
    rw [norm_sq_euc_eq_sum_sq, Fin.sum_univ_castSucc]
    have hsum : (∑ j : Fin d, (stereographicSphereEmb d r u j.castSucc) ^ 2) =
        (2 * r / (1 + ‖u‖ ^ 2)) ^ 2 * ‖u‖ ^ 2 := by
      nth_rw 2 [norm_sq_euc_eq_sum_sq]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : (j.castSucc : Fin (d + 1)).1 < d := j.2
      change (if h : (j.castSucc : Fin (d + 1)).1 < d then
          (2 * r / (1 + ‖u‖ ^ 2)) * u ⟨(j.castSucc : Fin (d + 1)).1, h⟩
        else r * (‖u‖ ^ 2 - 1) / (1 + ‖u‖ ^ 2)) ^ 2 = _
      simp only [hj, ↓reduceDIte]
      change ((2 * r / (1 + ‖u‖ ^ 2)) * u j) ^ 2 = _
      ring
    have hlast : (stereographicSphereEmb d r u (Fin.last d)) ^ 2 =
        (r * (‖u‖ ^ 2 - 1) / (1 + ‖u‖ ^ 2)) ^ 2 := by
      have hnot : ¬ (Fin.last d : Fin (d + 1)).1 < d := by simp
      change (if h : (Fin.last d : Fin (d + 1)).1 < d then _ else _) ^ 2 = _
      simp only [hnot, ↓reduceDIte]
    rw [hsum, hlast]
    have hden_ne : 1 + ‖u‖ ^ 2 ≠ 0 := hden_pos.ne'
    field_simp
    ring
  nlinarith [norm_nonneg (stereographicSphereEmb d r u), hr]

lemma stereographicSphereEmb_mem_sphere (d : ℕ) {r : ℝ} (hr : 0 < r) (u : Euc d) :
    stereographicSphereEmb d r u ∈ Metric.sphere (0 : Euc (d + 1)) r := by
  rw [Metric.mem_sphere, dist_zero_right]
  exact norm_stereographicSphereEmb d hr u

lemma stereoChartMinus_mem_sphere (d : ℕ) {r : ℝ} (hr : 0 < r) (u : Euc d) :
    stereoChartMinus d r u ∈ Metric.sphere (0 : Euc (d + 1)) r := by
  rw [Metric.mem_sphere, dist_zero_right, stereoChartMinus, norm_neg]
  exact norm_stereographicSphereEmb d hr u

lemma stereographicSphereEmb_injective (d : ℕ) {r : ℝ} (hr : 0 < r) :
    Function.Injective (stereographicSphereEmb d r) := by
  intro u₁ u₂ hEq
  have hden1 : 0 < 1 + ‖u₁‖ ^ 2 := by positivity
  have hden2 : 0 < 1 + ‖u₂‖ ^ 2 := by positivity
  have hlast := congrArg (fun y : Euc (d + 1) => y (Fin.last d)) hEq
  have hnot : ¬ (Fin.last d : Fin (d + 1)).1 < d := by simp
  change (if h : (Fin.last d : Fin (d + 1)).1 < d then _ else r * (‖u₁‖ ^ 2 - 1) / (1 + ‖u₁‖ ^ 2)) =
    (if h : (Fin.last d : Fin (d + 1)).1 < d then _ else r * (‖u₂‖ ^ 2 - 1) / (1 + ‖u₂‖ ^ 2)) at hlast
  simp only [hnot, ↓reduceDIte] at hlast
  have hnorm_eq : ‖u₁‖ ^ 2 = ‖u₂‖ ^ 2 := by
    have hmul : r * (‖u₁‖ ^ 2 - 1) * (1 + ‖u₂‖ ^ 2) = r * (‖u₂‖ ^ 2 - 1) * (1 + ‖u₁‖ ^ 2) := by
      have h1 := (div_eq_div_iff hden1.ne' hden2.ne').mp hlast
      linarith
    have hmul' : r * ((‖u₁‖ ^ 2 - 1) * (1 + ‖u₂‖ ^ 2) - (‖u₂‖ ^ 2 - 1) * (1 + ‖u₁‖ ^ 2)) = 0 := by
      linarith
    have h0 := (mul_eq_zero.mp hmul').resolve_left hr.ne'
    linarith
  ext j
  have hj_lt : (j.castSucc : Fin (d + 1)).1 < d := j.2
  have hcoord := congrArg (fun y : Euc (d + 1) => y j.castSucc) hEq
  change (if h : (j.castSucc : Fin (d + 1)).1 < d then (2 * r / (1 + ‖u₁‖ ^ 2)) * u₁ ⟨j.1, h⟩ else _) =
    (if h : (j.castSucc : Fin (d + 1)).1 < d then (2 * r / (1 + ‖u₂‖ ^ 2)) * u₂ ⟨j.1, h⟩ else _) at hcoord
  simp only [hj_lt, ↓reduceDIte, hnorm_eq] at hcoord
  have hc_ne : 2 * r / (1 + ‖u₂‖ ^ 2) ≠ 0 := div_ne_zero (by linarith) hden2.ne'
  exact mul_left_cancel₀ hc_ne hcoord

lemma stereoChartMinus_injective (d : ℕ) {r : ℝ} (hr : 0 < r) :
    Function.Injective (stereoChartMinus d r) :=
  neg_injective.comp (stereographicSphereEmb_injective d hr)

/-- **Exact 2-Chart Stereographic Coverage of `Metric.sphere (0 : Euc (d + 1)) r`**:
For EVERY dimension `d : ℕ` (including `d = 0`!) and EVERY radius `r > 0`, the closed unit ball
`Metric.closedBall (0 : Euc d) 1` under `stereoChartPlus d r` and `stereoChartMinus d r` covers
100% of `Metric.sphere (0 : Euc (d + 1)) r`! -/
theorem sphere_eq_union_stereoCharts (d : ℕ) {r : ℝ} (hr : 0 < r) :
    Metric.sphere (0 : Euc (d + 1)) r =
      stereoChartPlus d r '' Metric.closedBall (0 : Euc d) 1 ∪
      stereoChartMinus d r '' Metric.closedBall (0 : Euc d) 1 := by
  have hhemi : ∀ w : Euc (d + 1), ‖w‖ = r → w (Fin.last d) ≤ 0 →
      ∃ u ∈ Metric.closedBall (0 : Euc d) 1, stereographicSphereEmb d r u = w := by
    intro w hw hle
    have hden_pos : 0 < r - w (Fin.last d) := by linarith
    let u : Euc d := WithLp.toLp 2 fun j : Fin d => w j.castSucc / (r - w (Fin.last d))
    have hsum_w : (∑ j : Fin d, (w j.castSucc) ^ 2) + (w (Fin.last d)) ^ 2 = r ^ 2 := by
      have h := norm_sq_euc_eq_sum_sq w
      rw [hw, Fin.sum_univ_castSucc] at h
      exact h.symm
    have hnorm_u_sq : ‖u‖ ^ 2 = (r + w (Fin.last d)) / (r - w (Fin.last d)) := by
      rw [norm_sq_euc_eq_sum_sq]
      have h1 : (∑ j : Fin d, (u j) ^ 2) =
          (∑ j : Fin d, (w j.castSucc) ^ 2) / (r - w (Fin.last d)) ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (w j.castSucc / (r - w (Fin.last d))) ^ 2 = _
        rw [div_pow]
      rw [h1]
      have hnum : (∑ j : Fin d, (w j.castSucc) ^ 2) = (r - w (Fin.last d)) * (r + w (Fin.last d)) := by
        nlinarith
      rw [hnum]
      have hne : r - w (Fin.last d) ≠ 0 := hden_pos.ne'
      field_simp
    have hu_mem : u ∈ Metric.closedBall (0 : Euc d) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hle1 : ‖u‖ ^ 2 ≤ 1 := by
        rw [hnorm_u_sq, div_le_one hden_pos]
        linarith
      nlinarith [norm_nonneg u]
    refine ⟨u, hu_mem, ?_⟩
    have h1u : 1 + ‖u‖ ^ 2 = 2 * r / (r - w (Fin.last d)) := by
      rw [hnorm_u_sq]
      have hne : r - w (Fin.last d) ≠ 0 := hden_pos.ne'
      field_simp; ring
    have hu1 : ‖u‖ ^ 2 - 1 = 2 * w (Fin.last d) / (r - w (Fin.last d)) := by
      rw [hnorm_u_sq]
      have hne : r - w (Fin.last d) ≠ 0 := hden_pos.ne'
      field_simp; ring
    ext i
    refine Fin.lastCases ?_ ?_ i
    · have hnot : ¬ (Fin.last d : Fin (d + 1)).1 < d := by simp
      change (if h : (Fin.last d : Fin (d + 1)).1 < d then _ else
        r * (‖u‖ ^ 2 - 1) / (1 + ‖u‖ ^ 2)) = w (Fin.last d)
      simp only [hnot, ↓reduceDIte, h1u, hu1]
      have hne : r - w (Fin.last d) ≠ 0 := hden_pos.ne'
      have hrne : r ≠ 0 := hr.ne'
      field_simp
    · intro j
      have hj : (j.castSucc : Fin (d + 1)).1 < d := j.2
      change (if h : (j.castSucc : Fin (d + 1)).1 < d then
        (2 * r / (1 + ‖u‖ ^ 2)) * u ⟨(j.castSucc : Fin (d + 1)).1, h⟩ else _) = w j.castSucc
      simp only [hj, ↓reduceDIte, h1u]
      change (2 * r / (2 * r / (r - w (Fin.last d)))) * (w j.castSucc / (r - w (Fin.last d))) =
        w j.castSucc
      have hne : r - w (Fin.last d) ≠ 0 := hden_pos.ne'
      have hrne : r ≠ 0 := hr.ne'
      field_simp
  ext y
  constructor
  · intro hy
    rw [Metric.mem_sphere, dist_zero_right] at hy
    by_cases hle : y (Fin.last d) ≤ 0
    · obtain ⟨u, hu, heq⟩ := hhemi y hy hle
      exact Or.inl ⟨u, hu, heq⟩
    · have hneg_le : (-y) (Fin.last d) ≤ 0 := by
        change -(y (Fin.last d)) ≤ 0; linarith
      obtain ⟨u, hu, heq⟩ := hhemi (-y) (by rwa [norm_neg]) hneg_le
      refine Or.inr ⟨u, hu, ?_⟩
      change -stereographicSphereEmb d r u = y
      rw [heq, neg_neg]
  · rintro (⟨u, _, rfl⟩ | ⟨u, _, rfl⟩)
    · exact stereographicSphereEmb_mem_sphere d hr u
    · exact stereoChartMinus_mem_sphere d hr u

/-- Helper: standard isometric coordinate inclusion of the negative eigenspace `Euc idx →L[ℝ] Euc 5`. -/
private def negEucEmb (idx : ℕ) : Euc idx →L[ℝ] Euc 5 :=
  (LinearMap.mk
    (AddHom.mk (fun u : Euc idx => WithLp.toLp 2 fun i : Fin 5 =>
      if h : i.1 < idx then u ⟨i.1, h⟩ else 0)
      (fun u₁ u₂ => by ext i; by_cases h : i.1 < idx <;> simp [h]))
    (fun r u => by ext i; by_cases h : i.1 < idx <;> simp [h])).toContinuousLinearMap

/-- Helper: standard isometric coordinate inclusion of the positive eigenspace `Euc (5 - idx) →L[ℝ] Euc 5`. -/
private def posEucEmb (idx : ℕ) : Euc (5 - idx) →L[ℝ] Euc 5 :=
  (LinearMap.mk
    (AddHom.mk (fun v : Euc (5 - idx) => WithLp.toLp 2 fun i : Fin 5 =>
      if h : idx ≤ i.1 then v ⟨i.1 - idx, by omega⟩ else 0)
      (fun v₁ v₂ => by ext i; by_cases h : idx ≤ i.1 <;> simp [h]))
    (fun r v => by ext i; by_cases h : idx ≤ i.1 <;> simp [h])).toContinuousLinearMap

private lemma negEucEmb_norm {idx : ℕ} (hidx : idx ≤ 5) (u : Euc idx) :
    ‖negEucEmb idx u‖ = ‖u‖ := by
  have hsq : ‖negEucEmb idx u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_euc_eq_sum_sq, norm_sq_euc_eq_sum_sq,
      ← Finset.sum_filter_add_sum_filter_not (p := fun i : Fin 5 => i.1 < idx)]
    have h0 : (∑ i : Fin 5 with ¬ i.1 < idx, (negEucEmb idx u i) ^ 2) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hnot : ¬ i.1 < idx := (Finset.mem_filter.mp hi).2
        change (if h : i.1 < idx then u ⟨i.1, h⟩ else 0) ^ 2 = 0
        simp [hnot]
    rw [h0, add_zero]
    refine Finset.sum_bij (fun i hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin idx))
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ _ i₂ _ h => Fin.ext (congrArg (Fin.val : Fin idx → ℕ) h))
      (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩,
        Fin.ext rfl⟩)
      (fun i hi => by
        have hlt : i.1 < idx := (Finset.mem_filter.mp hi).2
        change (if h : i.1 < idx then u ⟨i.1, h⟩ else 0) ^ 2 = (u ⟨i.1, hlt⟩) ^ 2
        simp [hlt])
  nlinarith [norm_nonneg (negEucEmb idx u), norm_nonneg u]

private lemma posEucEmb_norm {idx : ℕ} (hidx : idx ≤ 5) (v : Euc (5 - idx)) :
    ‖posEucEmb idx v‖ = ‖v‖ := by
  have hsq : ‖posEucEmb idx v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_euc_eq_sum_sq, norm_sq_euc_eq_sum_sq,
      ← Finset.sum_filter_add_sum_filter_not (p := fun i : Fin 5 => idx ≤ i.1)]
    have h0 : (∑ i : Fin 5 with ¬ idx ≤ i.1, (posEucEmb idx v i) ^ 2) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hnot : ¬ idx ≤ i.1 := (Finset.mem_filter.mp hi).2
        change (if h : idx ≤ i.1 then v ⟨i.1 - idx, by omega⟩ else 0) ^ 2 = 0
        simp [hnot]
    rw [h0, add_zero]
    refine Finset.sum_bij (fun i hi => (⟨i.1 - idx, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (5 - idx)))
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h => by
        have h1 : idx ≤ i₁.1 := (Finset.mem_filter.mp hi₁).2
        have h2 : idx ≤ i₂.1 := (Finset.mem_filter.mp hi₂).2
        have hval : i₁.1 - idx = i₂.1 - idx := congrArg (Fin.val : Fin (5 - idx) → ℕ) h
        exact Fin.ext (by omega))
      (fun j _ => ⟨⟨idx + j.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right idx j.1⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun i hi => by
        have hge : idx ≤ i.1 := (Finset.mem_filter.mp hi).2
        change (if h : idx ≤ i.1 then v ⟨i.1 - idx, by omega⟩ else 0) ^ 2 =
          (v ⟨i.1 - idx, by omega⟩) ^ 2
        simp [hge])
  nlinarith [norm_nonneg (posEucEmb idx v), norm_nonneg v]

private lemma negEucEmb_injective {idx : ℕ} (hidx : idx ≤ 5) : Function.Injective (negEucEmb idx) := by
  intro u₁ u₂ hEq
  ext j
  have h := congrArg (fun z : Euc 5 => z ⟨j.1, lt_of_lt_of_le j.2 hidx⟩) hEq
  have hlt : j.1 < idx := j.2
  simpa [negEucEmb, hlt] using h

private lemma posEucEmb_injective {idx : ℕ} (hidx : idx ≤ 5) : Function.Injective (posEucEmb idx) := by
  intro v₁ v₂ hEq
  ext j
  have h := congrArg (fun z : Euc 5 => z ⟨idx + j.1, by omega⟩) hEq
  have hge : idx ≤ idx + j.1 := Nat.le_add_right idx j.1
  have hsub : (⟨idx + j.1 - idx, by omega⟩ : Fin (5 - idx)) = j := Fin.ext (by dsimp; omega)
  simpa [posEucEmb, hge, hsub] using h

private lemma morseQuad_negEucEmb {idx : ℕ} (hidx : idx ≤ 5) (u : Euc idx) :
    morseQuad idx 5 (negEucEmb idx u) = -‖u‖ ^ 2 := by
  rw [morseQuad_eq_pos_sub_neg]
  have hpos0 : posNormSq idx 5 (negEucEmb idx u) = 0 := by
    unfold posNormSq
    refine Finset.sum_eq_zero fun i hi => ?_
    have hnot : ¬ i.1 < idx := not_lt.mpr (Finset.mem_filter.mp hi).2
    change (if h : i.1 < idx then u ⟨i.1, h⟩ else 0) ^ 2 = 0
    simp [hnot]
  have hneg : negNormSq idx 5 (negEucEmb idx u) = ‖u‖ ^ 2 := by
    have hsum := negNormSq_add_posNormSq idx 5 (negEucEmb idx u)
    rw [hpos0, add_zero, negEucEmb_norm hidx] at hsum
    exact hsum
  rw [hpos0, hneg]; ring

private lemma morseQuad_posEucEmb {idx : ℕ} (hidx : idx ≤ 5) (v : Euc (5 - idx)) :
    morseQuad idx 5 (posEucEmb idx v) = ‖v‖ ^ 2 := by
  rw [morseQuad_eq_pos_sub_neg]
  have hneg0 : negNormSq idx 5 (posEucEmb idx v) = 0 := by
    unfold negNormSq
    refine Finset.sum_eq_zero fun i hi => ?_
    have hnot : ¬ idx ≤ i.1 := not_le.mpr (Finset.mem_filter.mp hi).2
    change (if h : idx ≤ i.1 then v ⟨i.1 - idx, by omega⟩ else 0) ^ 2 = 0
    simp [hnot]
  have hpos : posNormSq idx 5 (posEucEmb idx v) = ‖v‖ ^ 2 := by
    have hsum := negNormSq_add_posNormSq idx 5 (posEucEmb idx v)
    rw [hneg0, zero_add, posEucEmb_norm hidx] at hsum
    exact hsum
  rw [hneg0, hpos]; ring

/-- **Unconditional Local Wall-Trapped Morse Descending & Ascending Sphere Charts**:
For ANY `S : WallTrappedSelfIndexedStructure hU D eU δ` and ANY `k : Fin 5`:
1. At EVERY index-`(k + 1)` critical point `p ∈ S.slabCritSet ⟨k.1 + 1, _⟩ n`, constructs `ε > 0`
   (`(k.1 : ℝ) + 1 / 2 < S.F_self p.1 - ε`) and two global `C^∞` maps
   `σ : Fin 2 → Euc k.1 → CappedInterior U` injective on `Set.univ`, covering the entire local
   descending `k`-sphere in `F_self⁻¹(F_self p - ε)` on `closedBall 0 1`, and mapping ALL of
   `Euc k.1` STRICTLY INSIDE `S.openSlab n`!
2. Dually, at EVERY index-`k` critical point `q ∈ S.slabCritSet ⟨k.1, _⟩ m`, constructs `ε > 0`
   (`S.F_self q.1 + ε < (k.1 : ℝ) + 1 / 2`) and two global `C^∞` maps
   `τ : Fin 2 → Euc (4 - k.1) → CappedInterior U` injective on `Set.univ`, covering the entire local
   ascending `(4 - k)`-sphere in `F_self⁻¹(F_self q + ε)` on `closedBall 0 1`, and mapping ALL of
   `Euc (4 - k.1)` STRICTLY INSIDE `S.openSlab m`! -/
theorem exists_wallTrapped_local_morse_spheres
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (k : Fin 5) :
    (∀ (n : ℕ) (p : CappedInterior U), p ∈ S.slabCritSet ⟨k.1 + 1, by omega⟩ n →
      ∀ (ε_max : ℝ), 0 < ε_max →
      ∃ (ε : ℝ) (_ : 0 < ε) (σ : Fin 2 → Euc k.1 → CappedInterior U),
        ε < ε_max ∧
        (k.1 : ℝ) + 1 / 2 < S.F_self p.1 - ε ∧
        (∀ a : Fin 2, ContMDiff (𝓘(ℝ, Euc k.1)) (𝓘(ℝ, Euc 5)) ∞ (σ a)) ∧
        (∀ a : Fin 2, Function.Injective (σ a)) ∧
        (∀ a : Fin 2, ∀ u : Euc k.1, S.F_self (σ a u).1 = S.F_self p.1 - ε) ∧
        (∀ a : Fin 2, ∀ u : Euc k.1, σ a u ∈ S.openSlab n)) ∧
    (∀ (m : ℕ) (q : CappedInterior U), q ∈ S.slabCritSet ⟨k.1, by omega⟩ m →
      ∀ (ε_max : ℝ), 0 < ε_max →
      ∃ (ε : ℝ) (_ : 0 < ε) (τ : Fin 2 → Euc (4 - k.1) → CappedInterior U),
        ε < ε_max ∧
        S.F_self q.1 + ε < (k.1 : ℝ) + 1 / 2 ∧
        (∀ a : Fin 2, ContMDiff (𝓘(ℝ, Euc (4 - k.1))) (𝓘(ℝ, Euc 5)) ∞ (τ a)) ∧
        (∀ a : Fin 2, Function.Injective (τ a)) ∧
        (∀ a : Fin 2, ∀ v : Euc (4 - k.1), S.F_self (τ a v).1 = S.F_self q.1 + ε) ∧
        (∀ a : Fin 2, ∀ v : Euc (4 - k.1), τ a v ∈ S.openSlab m)) := by
  have hisOpen_openSlab : ∀ n : ℕ, IsOpen (S.openSlab n) := fun n => by
    cases n with
    | zero => exact isOpen_lt S.r_sm_smooth_int.continuous continuous_const
    | succ r =>
      exact (isOpen_lt continuous_const S.r_sm_smooth_int.continuous).inter
        (isOpen_lt S.r_sm_smooth_int.continuous continuous_const)
  constructor
  · intro n p hp ε_max hε_max
    have hpcrit : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧ S.critIdx p = ⟨k.1 + 1, by omega⟩ := by
      cases n <;> exact ⟨hp.1, hp.2.1⟩
    obtain ⟨idx, hidx5, φ, hp_src, hφp, hφ_sm, hφs_sm, hquad⟩ :=
      exists_smooth_morse_chart S.F_self_smooth_int S.F_self_isMorse p hpcrit.1
    have hidx_eq : idx = k.1 + 1 := by
      have h1 := S.critIdx_unique p hpcrit.1 idx hidx5 φ hp_src hφp
        (hφ_sm.of_le (by simp)) (hφs_sm.of_le (by simp)) hquad
      rw [hpcrit.2] at h1; exact h1
    subst hidx_eq
    have hp_slab : p ∈ S.openSlab n := S.slabCritSet_subset_openSlab ⟨k.1 + 1, by omega⟩ n hp
    have hopen_tgt : IsOpen (φ.target ∩ φ.symm ⁻¹' S.openSlab n) :=
      φ.continuousOn_symm.isOpen_inter_preimage φ.open_target (hisOpen_openSlab n)
    have h0_mem : (0 : Euc 5) ∈ φ.target ∩ φ.symm ⁻¹' S.openSlab n :=
      ⟨by rw [← hφp]; exact φ.map_source hp_src, by
        rw [Set.mem_preimage, ← hφp, φ.left_inv hp_src]; exact hp_slab⟩
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hopen_tgt 0 h0_mem
    have hFp_lo : (k.1 : ℝ) + 3 / 4 < S.F_self p.1 := by
      have h := (S.self_indexed p hpcrit.1).1
      rw [hpcrit.2] at h; push_cast at h; linarith
    let r : ℝ := min (min (R / 2) (1 / 4)) (Real.sqrt (ε_max / 2))
    have hr_pos : 0 < r := lt_min (lt_min (half_pos hR_pos) (by norm_num)) (Real.sqrt_pos.mpr (half_pos hε_max))
    let ε : ℝ := r ^ 2
    have hε_pos : 0 < ε := sq_pos_of_pos hr_pos
    have hε_max_lt : ε < ε_max := by
      have h1 : r ≤ Real.sqrt (ε_max / 2) := min_le_right _ _
      have h2 : r ^ 2 ≤ (Real.sqrt (ε_max / 2)) ^ 2 := by nlinarith
      rw [Real.sq_sqrt (half_pos hε_max).le] at h2
      dsimp [ε]; linarith
    have hε_lt : (k.1 : ℝ) + 1 / 2 < S.F_self p.1 - ε := by
      have hr14 : r ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
      have hε16 : ε ≤ 1 / 16 := by dsimp [ε]; nlinarith
      linarith
    let hchart_fn : Fin 2 → Euc k.1 → Euc (k.1 + 1) := fun a =>
      if a.1 = 0 then stereoChartPlus k.1 r else stereoChartMinus k.1 r
    let σ : Fin 2 → Euc k.1 → CappedInterior U := fun a u => φ.symm (negEucEmb (k.1 + 1) (hchart_fn a u))
    have hmap_ball : ∀ (a : Fin 2) (u : Euc k.1),
        negEucEmb (k.1 + 1) (hchart_fn a u) ∈ φ.target ∩ φ.symm ⁻¹' S.openSlab n := by
      intro a u
      apply hR_sub
      rw [Metric.mem_ball, dist_zero_right, negEucEmb_norm (by omega)]
      have hnorm : ‖hchart_fn a u‖ = r := by
        dsimp only [hchart_fn]
        split_ifs
        · exact norm_stereographicSphereEmb k.1 hr_pos u
        · rw [stereoChartMinus, norm_neg]; exact norm_stereographicSphereEmb k.1 hr_pos u
      rw [hnorm]
      have hr2 : r ≤ R / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    refine ⟨ε, hε_pos, σ, hε_max_lt, hε_lt, ?_, ?_, ?_, ?_⟩
    · intro a
      have hst_cd : ContDiff ℝ ∞ (hchart_fn a) := by
        dsimp only [hchart_fn]; split_ifs
        · exact contDiff_stereographicSphereEmb k.1 r
        · exact contDiff_stereoChartMinus k.1 r
      have hcomp_cd : ContMDiff (𝓘(ℝ, Euc k.1)) (𝓘(ℝ, Euc 5)) ∞
          (fun u => negEucEmb (k.1 + 1) (hchart_fn a u)) :=
        ((negEucEmb (k.1 + 1)).contDiff.comp hst_cd).contMDiff
      exact hφs_sm.comp_contMDiff hcomp_cd fun u => (hmap_ball a u).1
    · intro a u₁ u₂ hEq
      have h1 := φ.symm.injOn (hmap_ball a u₁).1 (hmap_ball a u₂).1 hEq
      have h2 := negEucEmb_injective (by omega : k.1 + 1 ≤ 5) h1
      dsimp only [hchart_fn] at h2
      split_ifs at h2
      · exact stereographicSphereEmb_injective k.1 hr_pos h2
      · exact stereoChartMinus_injective k.1 hr_pos h2
    · intro a u
      have hq := hquad (negEucEmb (k.1 + 1) (hchart_fn a u)) (hmap_ball a u).1
      rw [morseQuad_negEucEmb (by omega)] at hq
      have hnorm : ‖hchart_fn a u‖ = r := by
        dsimp only [hchart_fn]; split_ifs
        · exact norm_stereographicSphereEmb k.1 hr_pos u
        · rw [stereoChartMinus, norm_neg]; exact norm_stereographicSphereEmb k.1 hr_pos u
      rw [hnorm] at hq
      dsimp only [Function.comp_apply] at hq
      change S.F_self (φ.symm (negEucEmb (k.1 + 1) (hchart_fn a u))).1 = S.F_self p.1 - r ^ 2
      linarith
    · intro a u
      exact (hmap_ball a u).2
  · intro m q hq ε_max hε_max
    have hqcrit : IsCriticalPt 5 (S.F_self ∘ Subtype.val) q ∧ S.critIdx q = ⟨k.1, by omega⟩ := by
      cases m <;> exact ⟨hq.1, hq.2.1⟩
    obtain ⟨idx, hidx5, φ, hq_src, hφq, hφ_sm, hφs_sm, hquad⟩ :=
      exists_smooth_morse_chart S.F_self_smooth_int S.F_self_isMorse q hqcrit.1
    have hidx_eq : idx = k.1 := by
      have h1 := S.critIdx_unique q hqcrit.1 idx hidx5 φ hq_src hφq
        (hφ_sm.of_le (by simp)) (hφs_sm.of_le (by simp)) hquad
      rw [hqcrit.2] at h1; exact h1
    subst hidx_eq
    have hq_slab : q ∈ S.openSlab m := S.slabCritSet_subset_openSlab ⟨k.1, by omega⟩ m hq
    have hopen_tgt : IsOpen (φ.target ∩ φ.symm ⁻¹' S.openSlab m) :=
      φ.continuousOn_symm.isOpen_inter_preimage φ.open_target (hisOpen_openSlab m)
    have h0_mem : (0 : Euc 5) ∈ φ.target ∩ φ.symm ⁻¹' S.openSlab m :=
      ⟨by rw [← hφq]; exact φ.map_source hq_src, by
        rw [Set.mem_preimage, ← hφq, φ.left_inv hq_src]; exact hq_slab⟩
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hopen_tgt 0 h0_mem
    have hFq_hi : S.F_self q.1 < (k.1 : ℝ) + 1 / 4 := by
      have h := (S.self_indexed q hqcrit.1).2
      rw [hqcrit.2] at h; exact h
    let r : ℝ := min (min (R / 2) (1 / 4)) (Real.sqrt (ε_max / 2))
    have hr_pos : 0 < r := lt_min (lt_min (half_pos hR_pos) (by norm_num)) (Real.sqrt_pos.mpr (half_pos hε_max))
    let ε : ℝ := r ^ 2
    have hε_pos : 0 < ε := sq_pos_of_pos hr_pos
    have hε_max_lt : ε < ε_max := by
      have h1 : r ≤ Real.sqrt (ε_max / 2) := min_le_right _ _
      have h2 : r ^ 2 ≤ (Real.sqrt (ε_max / 2)) ^ 2 := by nlinarith
      rw [Real.sq_sqrt (half_pos hε_max).le] at h2
      dsimp [ε]; linarith
    have hε_lt : S.F_self q.1 + ε < (k.1 : ℝ) + 1 / 2 := by
      have hr14 : r ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
      have hε16 : ε ≤ 1 / 16 := by dsimp [ε]; nlinarith
      linarith
    have hdim_eq : (4 - k.1) + 1 = 5 - k.1 := by omega
    let castPos : Euc ((4 - k.1) + 1) ≃L[ℝ] Euc (5 - k.1) := eucCongr hdim_eq
    have hcast_norm : ∀ y : Euc ((4 - k.1) + 1), ‖castPos y‖ = ‖y‖ := fun y => by
      have hsq : ‖castPos y‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [norm_sq_euc_eq_sum_sq, norm_sq_euc_eq_sum_sq]
        refine Finset.sum_bij (fun i _ => i.cast hdim_eq.symm)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨j.cast hdim_eq, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      nlinarith [norm_nonneg (castPos y), norm_nonneg y]
    let hchart_fn : Fin 2 → Euc (4 - k.1) → Euc ((4 - k.1) + 1) := fun a =>
      if a.1 = 0 then stereoChartPlus (4 - k.1) r else stereoChartMinus (4 - k.1) r
    let τ : Fin 2 → Euc (4 - k.1) → CappedInterior U :=
      fun a v => φ.symm (posEucEmb k.1 (castPos (hchart_fn a v)))
    have hmap_ball : ∀ (a : Fin 2) (v : Euc (4 - k.1)),
        posEucEmb k.1 (castPos (hchart_fn a v)) ∈ φ.target ∩ φ.symm ⁻¹' S.openSlab m := by
      intro a v
      apply hR_sub
      rw [Metric.mem_ball, dist_zero_right, posEucEmb_norm (by omega), hcast_norm]
      have hnorm : ‖hchart_fn a v‖ = r := by
        dsimp only [hchart_fn]; split_ifs
        · exact norm_stereographicSphereEmb (4 - k.1) hr_pos v
        · rw [stereoChartMinus, norm_neg]; exact norm_stereographicSphereEmb (4 - k.1) hr_pos v
      rw [hnorm]
      have hr2 : r ≤ R / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    refine ⟨ε, hε_pos, τ, hε_max_lt, hε_lt, ?_, ?_, ?_, ?_⟩
    · intro a
      have hst_cd : ContDiff ℝ ∞ (hchart_fn a) := by
        dsimp only [hchart_fn]; split_ifs
        · exact contDiff_stereographicSphereEmb (4 - k.1) r
        · exact contDiff_stereoChartMinus (4 - k.1) r
      have hcomp_cd : ContMDiff (𝓘(ℝ, Euc (4 - k.1))) (𝓘(ℝ, Euc 5)) ∞
          (fun v => posEucEmb k.1 (castPos (hchart_fn a v))) :=
        ((posEucEmb k.1).contDiff.comp (castPos.contDiff.comp hst_cd)).contMDiff
      exact hφs_sm.comp_contMDiff hcomp_cd fun v => (hmap_ball a v).1
    · intro a v₁ v₂ hEq
      have h1 := φ.symm.injOn (hmap_ball a v₁).1 (hmap_ball a v₂).1 hEq
      have h2 := castPos.injective (posEucEmb_injective (by omega : k.1 ≤ 5) h1)
      dsimp only [hchart_fn] at h2
      split_ifs at h2
      · exact stereographicSphereEmb_injective (4 - k.1) hr_pos h2
      · exact stereoChartMinus_injective (4 - k.1) hr_pos h2
    · intro a v
      have hq := hquad (posEucEmb k.1 (castPos (hchart_fn a v))) (hmap_ball a v).1
      rw [morseQuad_posEucEmb (by omega), hcast_norm] at hq
      have hnorm : ‖hchart_fn a v‖ = r := by
        dsimp only [hchart_fn]; split_ifs
        · exact norm_stereographicSphereEmb (4 - k.1) hr_pos v
        · rw [stereoChartMinus, norm_neg]; exact norm_stereographicSphereEmb (4 - k.1) hr_pos v
      rw [hnorm] at hq
      exact hq
    · intro a v
      exact (hmap_ball a v).2

end StereographicSphereCharts

/-! ### Part 2B — Self-Trapping Directional Windows & Compact Collinear Normalized Flows -/

section SelfTrappingWindowsAndFlows

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- Lower wall index of `S.descendingWindow n`. -/
def descWindowLo (n : ℕ) : Option ℕ :=
  if Even n then (if n = 0 then none else some (n - 1))
  else (if n < 2 then none else some (n - 2))

/-- Upper wall index of `S.descendingWindow n` (always even!). -/
def descWindowHi (n : ℕ) : ℕ :=
  if Even n then n else n + 1

/-- Lower wall index of `S.ascendingWindow m`. -/
def ascWindowLo (m : ℕ) : Option ℕ :=
  if Odd m then some (m - 1)
  else (if m < 2 then none else some (m - 2))

/-- Upper wall index of `S.ascendingWindow m` (always odd!). -/
def ascWindowHi (m : ℕ) : ℕ :=
  if Odd m then m else m + 1

lemma descWindowHi_even (n : ℕ) : Even (descWindowHi n) := by
  unfold descWindowHi
  split_ifs with h
  · exact h
  · rcases Nat.not_even_iff_odd.mp h with ⟨j, rfl⟩
    exact ⟨j + 1, by omega⟩

lemma descWindowLo_odd {n l : ℕ} (h : descWindowLo n = some l) : Odd l := by
  unfold descWindowLo at h
  by_cases he : Even n
  · simp only [he, ↓reduceIte] at h
    by_cases h0 : n = 0
    · simp only [h0, ↓reduceIte] at h; cases h
    · simp only [h0, ↓reduceIte] at h
      injection h with hl; subst hl
      rcases he with ⟨j, hj⟩
      exact ⟨j - 1, by omega⟩
  · simp only [he, ↓reduceIte] at h
    by_cases h2 : n < 2
    · simp only [h2, ↓reduceIte] at h; cases h
    · simp only [h2, ↓reduceIte] at h
      injection h with hl; subst hl
      rcases Nat.not_even_iff_odd.mp he with ⟨j, rfl⟩
      exact ⟨j - 1, by omega⟩

lemma ascWindowHi_odd (m : ℕ) : Odd (ascWindowHi m) := by
  unfold ascWindowHi
  split_ifs with h
  · exact h
  · rcases Nat.not_odd_iff_even.mp h with ⟨j, rfl⟩
    exact ⟨j, by omega⟩

lemma ascWindowLo_even {m l : ℕ} (h : ascWindowLo m = some l) : Even l := by
  unfold ascWindowLo at h
  by_cases ho : Odd m
  · simp only [ho, ↓reduceIte] at h
    injection h with hl; subst hl
    rcases ho with ⟨j, rfl⟩
    exact ⟨j, by omega⟩
  · simp only [ho, ↓reduceIte] at h
    by_cases h2 : m < 2
    · simp only [h2, ↓reduceIte] at h; cases h
    · simp only [h2, ↓reduceIte] at h
      injection h with hl; subst hl
      rcases Nat.not_odd_iff_even.mp ho with ⟨j, rfl⟩
      exact ⟨j - 1, by omega⟩

omit [SecondCountableTopology P] in
lemma openWallWindow_descWindow_eq
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (n : ℕ) :
    openWallWindow S.r_sm S.slabCut (descWindowLo n) (descWindowHi n) =
      {w : CappedInterior U | w.1 ∈ S.descendingWindow n} := by
  ext w
  unfold descWindowLo descWindowHi WallTrappedSelfIndexedStructure.descendingWindow
  by_cases he : Even n
  · simp only [he, ↓reduceIte]
    by_cases h0 : n = 0
    · subst h0; simp [openWallWindow]
    · simp [h0, openWallWindow]
  · simp only [he, ↓reduceIte]
    by_cases h2 : n < 2
    · simp [h2, openWallWindow]
    · simp [h2, openWallWindow]

omit [SecondCountableTopology P] in
lemma openWallWindow_ascWindow_eq
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (m : ℕ) :
    openWallWindow S.r_sm S.slabCut (ascWindowLo m) (ascWindowHi m) =
      {w : CappedInterior U | w.1 ∈ S.ascendingWindow m} := by
  ext w
  unfold ascWindowLo ascWindowHi WallTrappedSelfIndexedStructure.ascendingWindow
  by_cases ho : Odd m
  · simp [ho, openWallWindow]
  · simp only [ho, ↓reduceIte]
    by_cases h2 : m < 2
    · simp [h2, openWallWindow]
    · simp [h2, openWallWindow]

omit [SecondCountableTopology P] in
lemma openSlab_subset_descendingWindow
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (n : ℕ) :
    S.openSlab n ⊆ openWallWindow S.r_sm S.slabCut (descWindowLo n) (descWindowHi n) := by
  rw [openWallWindow_descWindow_eq]
  intro w hw
  unfold WallTrappedSelfIndexedStructure.descendingWindow
  cases n with
  | zero => simp only [Even.zero, ↓reduceIte, mem_ofPred_eq]; exact hw
  | succ k =>
    by_cases he : Even (k + 1)
    · simp only [he, Nat.succ_ne_zero, ↓reduceIte, mem_ofPred_eq, Nat.add_sub_cancel]
      exact hw
    · simp only [he, ↓reduceIte]
      by_cases h2 : k + 1 < 2
      · simp only [h2, ↓reduceIte, mem_ofPred_eq]
        exact lt_trans hw.2 (S.slabCut_strictMono (Nat.lt_succ_self _))
      · simp only [h2, ↓reduceIte, mem_ofPred_eq]
        exact ⟨lt_trans (S.slabCut_strictMono (by omega)) hw.1,
          lt_trans hw.2 (S.slabCut_strictMono (Nat.lt_succ_self _))⟩

omit [SecondCountableTopology P] in
lemma openSlab_subset_ascendingWindow
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (m : ℕ) :
    S.openSlab m ⊆ openWallWindow S.r_sm S.slabCut (ascWindowLo m) (ascWindowHi m) := by
  rw [openWallWindow_ascWindow_eq]
  intro w hw
  unfold WallTrappedSelfIndexedStructure.ascendingWindow
  cases m with
  | zero =>
    have hnot : ¬ Odd (0 : ℕ) := by simp
    simp only [hnot, show (0 : ℕ) < 2 by omega, ↓reduceIte, mem_ofPred_eq]
    exact lt_trans hw (S.slabCut_strictMono (by omega))
  | succ k =>
    by_cases ho : Odd (k + 1)
    · simp only [ho, ↓reduceIte, mem_ofPred_eq, Nat.add_sub_cancel]
      exact hw
    · simp only [ho, ↓reduceIte]
      by_cases h2 : k + 1 < 2
      · exfalso
        rcases Nat.not_odd_iff_even.mp ho with ⟨j, hj⟩
        omega
      · simp only [h2, ↓reduceIte, mem_ofPred_eq]
        exact ⟨lt_trans (S.slabCut_strictMono (by omega)) hw.1,
          lt_trans hw.2 (S.slabCut_strictMono (Nat.lt_succ_self _))⟩

/-- **Compact Collinear Normalized Flow Builder**:
Given ANY smooth vector field `X` on a Hausdorff smooth 5-manifold `M` with `0 < X.lieDeriv g w` on
an open set `U_reg` containing a compact set `K_reg`, constructs a compactly supported `C^∞` vector
field `X_norm` (vanishing outside compact `K_supp ⊆ U_reg`, agreeing with `(X.lieDeriv g)⁻¹ • X` on
an open neighborhood `W ⊇ K_reg`) and its unique global `C^∞` flow `Φ_norm`! -/
theorem exists_compact_normalized_collinear_flow_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {g : M → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    (X : SmoothVectorField 5 M)
    {K_reg U_reg : Set M} (hK_cpt : IsCompact K_reg) (hU_open : IsOpen U_reg) (hKU : K_reg ⊆ U_reg)
    (hX_pos : ∀ w ∈ U_reg, 0 < X.lieDeriv g w) :
    ∃ (X_norm : SmoothVectorField 5 M) (W K_supp : Set M) (Φ_norm : ℝ → M → M),
      IsOpen W ∧ K_reg ⊆ W ∧ W ⊆ K_supp ∧ IsCompact K_supp ∧ K_supp ⊆ U_reg ∧
      (∀ w ∉ K_supp, X_norm.toFun w = 0) ∧
      (∀ w ∈ W, X_norm.toFun w = (X.lieDeriv g w)⁻¹ • X.toFun w) ∧
      (∀ w ∈ W, X_norm.lieDeriv g w = 1) ∧
      (∀ w, Φ_norm 0 w = w) ∧
      (∀ s t w, Φ_norm s (Φ_norm t w) = Φ_norm (s + t) w) ∧
      (∀ t, ∀ w ∉ K_supp, Φ_norm t w = w) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc 5))) (𝓘(ℝ, Euc 5)) ∞ (Function.uncurry Φ_norm) ∧
      (∀ w, X_norm.IsIntegralCurve (fun t => Φ_norm t w) Set.univ) ∧
      (∀ (h : M → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h →
        ∀ t w, HasDerivAt (fun τ => h (Φ_norm τ w)) (X_norm.lieDeriv h (Φ_norm t w)) t) := by
  classical
  obtain ⟨η, W, K_supp, hW_open, hKW, hWK, hKsupp_cpt, hKsupp_U, hη_sm, _, hη_one, hη_zero⟩ :=
    exists_smooth_bump_on_compact_in_open (n := 5) hK_cpt hU_open hKU
  let φ : M → ℝ := fun w => if w ∈ U_reg then η w / X.lieDeriv g w else 0
  have hφ_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ φ := by
    intro w
    by_cases hw : w ∈ K_supp
    · have hwU : w ∈ U_reg := hKsupp_U hw
      have hdiv : ContMDiffAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (fun z => η z / X.lieDeriv g z) w := by
        have hinv : ContMDiffAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (fun z => (X.lieDeriv g z)⁻¹) w :=
          ((contDiffAt_inv (𝕜 := ℝ) (hX_pos w hwU).ne').contMDiffAt).comp w ((X.contMDiff_lieDeriv hg) w)
        exact ((hη_sm w).mul hinv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by
          simp [div_eq_mul_inv])
      refine hdiv.congr_of_eventuallyEq ?_
      filter_upwards [hU_open.mem_nhds hwU] with z hz
      simp [φ, hz]
    · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hKsupp_cpt.isClosed.isOpen_compl.mem_nhds hw] with z hz
      dsimp only [φ]
      split_ifs
      · rw [hη_zero z hz, zero_div]
      · rfl
  let X_norm : SmoothVectorField 5 M := X.smul φ hφ_sm
  have hXn_van : ∀ w ∉ K_supp, X_norm.toFun w = 0 := fun w hw => by
    change φ w • X.toFun w = 0
    have hφ0 : φ w = 0 := by
      dsimp only [φ]; split_ifs
      · rw [hη_zero w hw, zero_div]
      · rfl
    rw [hφ0, zero_smul]
  have hXn_col : ∀ w ∈ W, X_norm.toFun w = (X.lieDeriv g w)⁻¹ • X.toFun w := fun w hw => by
    have hwU : w ∈ U_reg := hKsupp_U (hWK hw)
    change φ w • X.toFun w = (X.lieDeriv g w)⁻¹ • X.toFun w
    simp only [φ, hwU, ↓reduceIte, hη_one w hw, one_div]
  have hXn_g : ∀ w ∈ W, X_norm.lieDeriv g w = 1 := fun w hw => by
    change mfderivReal 5 g w (X_norm.toFun w) = 1
    rw [hXn_col w hw, map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ (hX_pos w (hKsupp_U (hWK hw))).ne'
  obtain ⟨Φ_norm, hΦ0, hΦ_add, hΦ_fix, hΦ_sm, hΦ_curve, hΦ_deriv⟩ :=
    X_norm.exists_global_smooth_flow_compact_support hKsupp_cpt hXn_van
  exact ⟨X_norm, W, K_supp, Φ_norm, hW_open, hKW, hWK, hKsupp_cpt, hKsupp_U,
    hXn_van, hXn_col, hXn_g, hΦ0, hΦ_add, hΦ_fix, hΦ_sm, hΦ_curve, hΦ_deriv⟩

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- **Exact Self-Trapping Backward Window Flow Theorem (NO Window Expansion!)**:
If `openWallWindow r_sm slabCut lo hi` has strictly inward backward wall signs on open `W`
(`X_norm.lieDeriv r_sm > 0` on wall `hi`, and `< 0` on wall `l` if `lo = some l`), `X_norm.lieDeriv g = 1`
on `W`, and `W` covers `(closedWallWindow lo hi ∩ [a_lo, b_hi]) \ Obs`, then for EVERY `z ∈ openWallWindow lo hi`
with `g z ≤ b_hi` and `T_lo ≤ 0` (`a_lo ≤ g z + T_lo`) whose backward trajectory stays outside `Obs`:
**`∀ τ ∈ Icc T_lo 0, Φ_norm τ z ∈ openWallWindow lo hi ∧ g (Φ_norm τ z) = g z + τ ∧ Φ_norm τ z ∈ W`**! -/
theorem selfTrappingWindow_backward_avoiding
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ_wall k)
    {g : CappedInterior U → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {X_norm : SmoothVectorField 5 (CappedInterior U)}
    {Φ_norm : ℝ → CappedInterior U → CappedInterior U}
    (hΦ0 : ∀ x, Φ_norm 0 x = x)
    (hΦ_cont : Continuous (Function.uncurry Φ_norm))
    (hΦ_deriv : ∀ (h : CappedInterior U → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h →
      ∀ t x, HasDerivAt (fun τ => h (Φ_norm τ x)) (X_norm.lieDeriv h (Φ_norm t x)) t)
    {W Obs : Set (CappedInterior U)} (hW_open : IsOpen W)
    (hXn_g : ∀ w ∈ W, X_norm.lieDeriv g w = 1)
    {lo : Option ℕ} {hi : ℕ}
    (hwall_hi : ∀ w ∈ W, |r_sm w.1 - slabCut hi| ≤ δ_wall hi →
      0 < X_norm.lieDeriv (r_sm ∘ Subtype.val) w)
    (hwall_lo : ∀ l : ℕ, lo = some l → ∀ w ∈ W, |r_sm w.1 - slabCut l| ≤ δ_wall l →
      X_norm.lieDeriv (r_sm ∘ Subtype.val) w < 0)
    {a_lo b_hi : ℝ}
    (hK_W : ∀ w ∈ closedWallWindow r_sm slabCut lo hi,
      a_lo ≤ g w → g w ≤ b_hi → w ∉ Obs → w ∈ W)
    {z : CappedInterior U} (hz_win : z ∈ openWallWindow r_sm slabCut lo hi)
    (hgz_hi : g z ≤ b_hi) {T_lo : ℝ} (hT_le0 : T_lo ≤ 0) (hT_lo : a_lo ≤ g z + T_lo)
    (hno_obs : ∀ τ ∈ Set.Icc T_lo 0, Φ_norm τ z ∉ Obs) :
    ∀ τ ∈ Set.Icc T_lo 0,
      Φ_norm τ z ∈ openWallWindow r_sm slabCut lo hi ∧
      g (Φ_norm τ z) = g z + τ ∧ Φ_norm τ z ∈ W := by
  classical
  let T : ℝ := -T_lo
  have hT0 : 0 ≤ T := by dsimp [T]; linarith
  have hO_open : IsOpen (openWallWindow r_sm slabCut lo hi) := by
    cases lo with
    | none => exact isOpen_lt hr_int.continuous continuous_const
    | some l =>
      exact (isOpen_lt continuous_const hr_int.continuous).inter
        (isOpen_lt hr_int.continuous continuous_const)
  have hflow_cont : Continuous (fun t : ℝ => Φ_norm (-t) z) :=
    hΦ_cont.comp (continuous_neg.prodMk continuous_const)
  have hderiv_neg : ∀ (h : CappedInterior U → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h →
      ∀ t : ℝ, HasDerivAt (fun u => h (Φ_norm (-u) z)) (-X_norm.lieDeriv h (Φ_norm (-t) z)) t := by
    intro h hh t
    have hd := (hΦ_deriv h hh (-t) z).comp t (hasDerivAt_neg t)
    simpa [Function.comp_def] using hd
  have hmain : ∀ t ∈ Set.Icc 0 T,
      Φ_norm (-t) z ∈ openWallWindow r_sm slabCut lo hi ∧ g (Φ_norm (-t) z) = g z - t := by
    let Good : Set ℝ := {t ∈ Set.Icc 0 T | ∀ u ∈ Set.Icc 0 t,
      Φ_norm (-u) z ∈ openWallWindow r_sm slabCut lo hi ∧ g (Φ_norm (-u) z) = g z - u}
    have h0_Good : (0 : ℝ) ∈ Good := ⟨⟨le_rfl, hT0⟩, fun u hu => by
      have hu0 : u = 0 := le_antisymm hu.2 hu.1
      subst hu0; rw [neg_zero, hΦ0, sub_zero]; exact ⟨hz_win, rfl⟩⟩
    have hGood_bdd : BddAbove Good := ⟨T, fun t ht => ht.1.2⟩
    let t_star : ℝ := sSup Good
    have ht_star_Icc : t_star ∈ Set.Icc 0 T :=
      ⟨le_csSup hGood_bdd h0_Good, csSup_le ⟨0, h0_Good⟩ fun t ht => ht.1.2⟩
    have hbefore : ∀ u ∈ Set.Ico 0 t_star,
        Φ_norm (-u) z ∈ openWallWindow r_sm slabCut lo hi ∧ g (Φ_norm (-u) z) = g z - u := fun u hu => by
      obtain ⟨t', ht'_G, hut'⟩ := exists_lt_of_lt_csSup ⟨0, h0_Good⟩ hu.2
      exact ht'_G.2 u ⟨hu.1, hut'.le⟩
    have hg_star : g (Φ_norm (-t_star) z) = g z - t_star := by
      rcases eq_or_lt_of_le ht_star_Icc.1 with h0 | hpos
      · rw [← h0, neg_zero, hΦ0, sub_zero]
      · have hlim1 : Tendsto (fun u => g (Φ_norm (-u) z)) (𝓝[<] t_star) (𝓝 (g (Φ_norm (-t_star) z))) :=
          (hg.continuous.comp hflow_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hlim2 : Tendsto (fun u => g z - u) (𝓝[<] t_star) (𝓝 (g z - t_star)) :=
          (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine tendsto_nhds_unique (hlim1.congr' ?_) hlim2
        filter_upwards [Ioo_mem_nhdsLT hpos] with u hu
        exact (hbefore u ⟨hu.1.le, hu.2⟩).2
    have hstar_cl : Φ_norm (-t_star) z ∈ closedWallWindow r_sm slabCut lo hi := by
      rcases eq_or_lt_of_le ht_star_Icc.1 with h0 | hpos
      · rw [← h0, neg_zero, hΦ0]; exact openWallWindow_subset_closed r_sm slabCut lo hi hz_win
      · have hlim : Tendsto (fun u => r_sm (Φ_norm (-u) z).1) (𝓝[<] t_star)
            (𝓝 (r_sm (Φ_norm (-t_star) z).1)) :=
          (hr_int.continuous.comp hflow_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        cases lo with
        | none =>
          refine le_of_tendsto hlim ?_
          filter_upwards [Ioo_mem_nhdsLT hpos] with u hu
          exact le_of_lt (hbefore u ⟨hu.1.le, hu.2⟩).1
        | some l =>
          refine ⟨ge_of_tendsto hlim ?_, le_of_tendsto hlim ?_⟩
          · filter_upwards [Ioo_mem_nhdsLT hpos] with u hu
            exact le_of_lt (hbefore u ⟨hu.1.le, hu.2⟩).1.1
          · filter_upwards [Ioo_mem_nhdsLT hpos] with u hu
            exact le_of_lt (hbefore u ⟨hu.1.le, hu.2⟩).1.2
    have hstar_W : Φ_norm (-t_star) z ∈ W :=
      hK_W _ hstar_cl (by rw [hg_star]; dsimp [T] at ht_star_Icc; linarith [ht_star_Icc.2])
        (by rw [hg_star]; linarith [ht_star_Icc.1])
        (hno_obs (-t_star) ⟨by dsimp [T] at ht_star_Icc; linarith [ht_star_Icc.2], by linarith [ht_star_Icc.1]⟩)
    have hstar_open : Φ_norm (-t_star) z ∈ openWallWindow r_sm slabCut lo hi := by
      rcases eq_or_lt_of_le ht_star_Icc.1 with h0 | hpos
      · rw [← h0, neg_zero, hΦ0]; exact hz_win
      · -- Check strict inequalities at `t_star` via strict negative/positive slope!
        have hlt_hi : r_sm (Φ_norm (-t_star) z).1 < slabCut hi := by
          have hle_hi : r_sm (Φ_norm (-t_star) z).1 ≤ slabCut hi := by
            cases lo with
            | none => exact hstar_cl
            | some _ => exact hstar_cl.2
          refine lt_of_le_of_ne hle_hi fun hEq => ?_
          have hwall_at : |r_sm (Φ_norm (-t_star) z).1 - slabCut hi| ≤ δ_wall hi := by
            rw [hEq, sub_self, abs_zero]; exact (hδ_pos hi).le
          have hd_neg : -X_norm.lieDeriv (r_sm ∘ Subtype.val) (Φ_norm (-t_star) z) < 0 :=
            neg_lt_zero.mpr (hwall_hi _ hstar_W hwall_at)
          have hslope := hasDerivAt_iff_tendsto_slope.mp (hderiv_neg (r_sm ∘ Subtype.val) hr_int t_star)
          have hev := hslope.eventually (Iio_mem_nhds hd_neg)
          rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨ε, hε_pos, hε⟩
          let u : ℝ := max 0 (t_star - ε / 2)
          have hu_lt : u < t_star := max_lt hpos (by linarith)
          have hu_ge0 : 0 ≤ u := le_max_left _ _
          have hu_dist : dist u t_star < ε := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt), neg_sub]
            have : t_star - ε / 2 ≤ u := le_max_right _ _
            linarith
          have hsl : slope (fun s => r_sm (Φ_norm (-s) z).1) t_star u < 0 :=
            hε ⟨Metric.mem_ball.mpr hu_dist, ne_of_lt hu_lt⟩
          rw [slope_def_field] at hsl
          have hu_hi : r_sm (Φ_norm (-u) z).1 < slabCut hi := by
            have h1 := (hbefore u ⟨hu_ge0, hu_lt⟩).1
            cases lo with
            | none => exact h1
            | some _ => exact h1.2
          have hnum : r_sm (Φ_norm (-u) z).1 - r_sm (Φ_norm (-t_star) z).1 < 0 := by linarith
          have hden : u - t_star < 0 := sub_neg.mpr hu_lt
          have hpos_div : 0 < (r_sm (Φ_norm (-u) z).1 - r_sm (Φ_norm (-t_star) z).1) / (u - t_star) :=
            div_pos_of_neg_of_neg hnum hden
          linarith
        cases lo with
        | none => exact hlt_hi
        | some l =>
          refine ⟨lt_of_le_of_ne hstar_cl.1 fun hEq => ?_, hlt_hi⟩
          have hwall_at : |r_sm (Φ_norm (-t_star) z).1 - slabCut l| ≤ δ_wall l := by
            rw [← hEq, sub_self, abs_zero]; exact (hδ_pos l).le
          have hd_pos : 0 < -X_norm.lieDeriv (r_sm ∘ Subtype.val) (Φ_norm (-t_star) z) :=
            neg_pos.mpr (hwall_lo l rfl _ hstar_W hwall_at)
          have hslope := hasDerivAt_iff_tendsto_slope.mp (hderiv_neg (r_sm ∘ Subtype.val) hr_int t_star)
          have hev := hslope.eventually (Ioi_mem_nhds hd_pos)
          rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨ε, hε_pos, hε⟩
          let u : ℝ := max 0 (t_star - ε / 2)
          have hu_lt : u < t_star := max_lt hpos (by linarith)
          have hu_ge0 : 0 ≤ u := le_max_left _ _
          have hu_dist : dist u t_star < ε := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt), neg_sub]
            have : t_star - ε / 2 ≤ u := le_max_right _ _
            linarith
          have hsl : 0 < slope (fun s => r_sm (Φ_norm (-s) z).1) t_star u :=
            hε ⟨Metric.mem_ball.mpr hu_dist, ne_of_lt hu_lt⟩
          rw [slope_def_field] at hsl
          have hu_lo : slabCut l < r_sm (Φ_norm (-u) z).1 := (hbefore u ⟨hu_ge0, hu_lt⟩).1.1
          have hnum : 0 < r_sm (Φ_norm (-u) z).1 - r_sm (Φ_norm (-t_star) z).1 := by linarith
          have hden : u - t_star < 0 := sub_neg.mpr hu_lt
          have hneg_div : (r_sm (Φ_norm (-u) z).1 - r_sm (Φ_norm (-t_star) z).1) / (u - t_star) < 0 :=
            div_neg_of_pos_of_neg hnum hden
          linarith
    have ht_star_Good : t_star ∈ Good := by
      refine ⟨ht_star_Icc, fun u hu => ?_⟩
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · exact ⟨hstar_open, hg_star⟩
      · exact hbefore u ⟨hu.1, hlt⟩
    have ht_star_eq_T : t_star = T := by
      refine le_antisymm ht_star_Icc.2 ?_
      by_contra hlt
      push Not at hlt
      have hopen_both : IsOpen (W ∩ openWallWindow r_sm slabCut lo hi) := hW_open.inter hO_open
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
        (hflow_cont.continuousAt.eventually (hopen_both.mem_nhds ⟨hstar_W, hstar_open⟩))
      let t_next : ℝ := min T (t_star + ε / 2)
      have ht_next_gt : t_star < t_next := lt_min hlt (by linarith)
      have ht_next_Good : t_next ∈ Good := by
        refine ⟨⟨le_trans ht_star_Icc.1 ht_next_gt.le, min_le_left _ _⟩, fun u hu => ?_⟩
        by_cases hu_le : u ≤ t_star
        · exact ht_star_Good.2 u ⟨hu.1, hu_le⟩
        · push Not at hu_le
          have hu_ball : u ∈ Metric.ball t_star ε := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
            have : t_next ≤ t_star + ε / 2 := min_le_right _ _
            linarith [hu.2]
          refine ⟨(hε_sub hu_ball).2, ?_⟩
          let h_aux : ℝ → ℝ := fun s => g (Φ_norm (-s) z) + s
          have hh_d : ∀ s ∈ Metric.ball t_star ε, HasDerivAt h_aux 0 s := fun s hs => by
            have hd := (hderiv_neg g hg s).add (hasDerivAt_id s)
            rw [hXn_g _ (hε_sub hs).1, neg_add_cancel] at hd
            exact hd
          have hconst := Convex.is_const_of_fderivWithin_eq_zero (convex_ball t_star ε)
            (fun s hs => (hh_d s hs).differentiableAt.differentiableWithinAt)
            (fun s hs => by
              rw [fderivWithin_of_isOpen Metric.isOpen_ball hs, (hh_d s hs).hasFDerivAt.fderiv]
              ext; simp)
            hu_ball (Metric.mem_ball_self hε_pos)
          dsimp only [h_aux] at hconst
          linarith [hg_star]
      exact not_lt_of_ge (le_csSup hGood_bdd ht_next_Good) ht_next_gt
    rw [ht_star_eq_T] at ht_star_Good
    exact ht_star_Good.2
  intro τ hτ
  have hres := hmain (-τ) ⟨by linarith [hτ.2], by dsimp [T]; linarith [hτ.1]⟩
  rw [neg_neg] at hres
  have hg_eq : g (Φ_norm τ z) = g z + τ := by linarith [hres.2]
  have hW_mem : Φ_norm τ z ∈ W :=
    hK_W _ (openWallWindow_subset_closed r_sm slabCut lo hi hres.1)
      (by rw [hg_eq]; linarith [hτ.1]) (by rw [hg_eq]; linarith [hτ.2]) (hno_obs τ hτ)
  exact ⟨hres.1, hg_eq, hW_mem⟩

end SelfTrappingWindowsAndFlows

/-! ### Part 2C — Wall-Free Morse Gradient Adaptation & Hyperbolic Critical-Level Crossing -/

section MorseAdaptationAndCrossing

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

omit [SecondCountableTopology P] [LocallyCompactSpace P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
/-- Every point `p` strictly avoiding all wall collars (`∀ j, δ_wall j < |r_sm p.1 - slabCut j|`)
has an open neighborhood `V` completely disjoint from ALL wall collars `∀ j : ℕ`! -/
private lemma exists_wall_free_open_nhds
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1))
    (hδ_le : ∀ k : ℕ, δ_wall k ≤ 1 / 16)
    {p : CappedInterior U} (hno : ∀ j : ℕ, δ_wall j < |r_sm p.1 - slabCut j|) :
    ∃ V : Set (CappedInterior U), IsOpen V ∧ p ∈ V ∧
      ∀ w ∈ V, ∀ j : ℕ, δ_wall j < |r_sm w.1 - slabCut j| := by
  have hslab_unbdd : ∀ n : ℕ, slabCut 0 + (n : ℝ) * (1 / 4) ≤ slabCut n := fun n => by
    induction n with
    | zero => simp
    | succ k ih => push_cast; linarith [hslab_step k]
  have hslab_mono : StrictMono slabCut :=
    strictMono_nat_of_lt_succ fun k => by linarith [hslab_step k]
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (r_sm p.1 + 1 - slabCut 0) + 1)
  have hN_gt : r_sm p.1 + 1 ≤ slabCut N := by linarith [hslab_unbdd N]
  let S : Finset ℕ := Finset.range (N + 1)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let gap : ℕ → ℝ := fun j => (|r_sm p.1 - slabCut j| - δ_wall j) / 2
  have hgap_pos : ∀ j, 0 < gap j := fun j => by dsimp [gap]; linarith [hno j]
  let η : ℝ := min (1 / 4) (S.inf' hS_ne gap)
  have hη_pos : 0 < η := lt_min (by norm_num) ((Finset.lt_inf'_iff hS_ne).mpr fun j _ => hgap_pos j)
  let V : Set (CappedInterior U) := {w | |r_sm w.1 - r_sm p.1| < η}
  have hV_open : IsOpen V :=
    isOpen_lt (continuous_abs.comp (hr_int.continuous.sub continuous_const)) continuous_const
  have hpV : p ∈ V := by simp [V, hη_pos]
  refine ⟨V, hV_open, hpV, fun w hw j => ?_⟩
  have hw_lt : |r_sm w.1 - r_sm p.1| < η := hw
  by_cases hj : j < N + 1
  · have hjS : j ∈ S := Finset.mem_range.mpr hj
    have hη_le : η ≤ gap j := (min_le_right _ _).trans (Finset.inf'_le gap hjS)
    have htri : |r_sm p.1 - slabCut j| ≤ |r_sm p.1 - r_sm w.1| + |r_sm w.1 - slabCut j| := by
      simpa [sub_add_sub_cancel] using abs_add_le (r_sm p.1 - r_sm w.1) (r_sm w.1 - slabCut j)
    rw [abs_sub_comm (r_sm p.1) (r_sm w.1)] at htri
    dsimp [gap] at hη_le
    linarith [hno j]
  · push Not at hj
    have hleN : slabCut N ≤ slabCut j := hslab_mono.monotone (by omega)
    have hη14 : η ≤ 1 / 4 := min_le_left _ _
    have hrw_le : r_sm w.1 < r_sm p.1 + 1 / 4 := by linarith [(abs_lt.mp hw_lt).2]
    have hsub : slabCut j - r_sm w.1 > 3 / 4 := by linarith
    rw [abs_of_neg (by linarith : r_sm w.1 - slabCut j < 0), neg_sub]
    linarith [hδ_le j]

/-- Pairwise disjoint open neighborhoods around finitely many distinct points in a Hausdorff space. -/
private lemma exists_pairwise_disjoint_open_nhds_fin {M : Type*} [TopologicalSpace M] [T2Space M]
    {N : ℕ} {q : Fin N → M} (hq : Function.Injective q) :
    ∃ V : Fin N → Set M, (∀ i, IsOpen (V i)) ∧ (∀ i, q i ∈ V i) ∧
      Pairwise (Disjoint on V) := by
  classical
  have hsep : ∀ (i j : Fin N), ∃ U₁ U₂ : Set M,
      IsOpen U₁ ∧ IsOpen U₂ ∧ q i ∈ U₁ ∧ q j ∈ U₂ ∧ (i ≠ j → Disjoint U₁ U₂) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨Set.univ, Set.univ, isOpen_univ, isOpen_univ, trivial, trivial, fun h => (h hij).elim⟩
    · obtain ⟨U₁, U₂, h1, h2, h3, h4, h5⟩ := t2_separation (fun h => hij (hq h))
      exact ⟨U₁, U₂, h1, h2, h3, h4, fun _ => h5⟩
  choose U₁ U₂ hU₁_open hU₂_open hq₁ hq₂ hdisj using hsep
  let V : Fin N → Set M := fun i =>
    (⋂ j : Fin N, U₁ i j) ∩ (⋂ j : Fin N, U₂ j i)
  refine ⟨V, fun i => (isOpen_iInter_of_finite fun j => hU₁_open i j).inter
      (isOpen_iInter_of_finite fun j => hU₂_open j i),
    fun i => ⟨Set.mem_iInter.mpr fun j => hq₁ i j, Set.mem_iInter.mpr fun j => hq₂ j i⟩, ?_⟩
  intro i₁ i₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  exact Set.disjoint_left.mp (hdisj i₁ i₂ hne) (Set.mem_iInter.mp hx₁.1 i₂) (Set.mem_iInter.mp hx₂.2 i₁)

/-- Helper: smoothness of `morseGradVec lam 5`. -/
private lemma contDiff_morseGradVec_5d (lam : ℕ) : ContDiff ℝ ∞ (morseGradVec lam 5) := by
  let L : Euc 5 →L[ℝ] Euc 5 :=
    (LinearMap.mk
      (AddHom.mk (morseGradVec lam 5) fun u v => by
        ext i; unfold morseGradVec; by_cases h : i.1 < lam <;> simp [h]; ring)
      (fun r u => by
        ext i; unfold morseGradVec; by_cases h : i.1 < lam <;> simp [h])).toContinuousLinearMap
  exact L.contDiff

/-- Helper: `chartVec φ (pushforwardChart φ ... v χ).toFun y = χ (φ.symm y) • v y` for `y ∈ φ.target`. -/
private lemma chartVec_pushforwardChart_eq
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    (φ : OpenPartialHomeomorph M (Euc 5))
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source)
    (hφs_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target)
    (v : Euc 5 → Euc 5) (hv_sm : ContDiff ℝ ∞ v)
    (χ : M → ℝ) (hχ_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ χ)
    (K_supp : Set M) (hK_cl : IsClosed K_supp) (hK_sub : K_supp ⊆ φ.source)
    (hχ_van : ∀ x ∉ K_supp, χ x = 0)
    {y : Euc 5} (hy : y ∈ φ.target) :
    chartVec φ (SmoothVectorField.pushforwardChart φ hφ_sm hφs_sm v hv_sm χ hχ_sm
        K_supp hK_cl hK_sub hχ_van).toFun y =
      χ (φ.symm y) • v y := by
  classical
  have hsrc : φ.symm y ∈ φ.source := φ.map_target hy
  have hright : φ (φ.symm y) = y := φ.right_inv hy
  have hcast : ∀ {w₁ w₂ : M} (h : w₁ = w₂) (u : TangentSpace (𝓘(ℝ, Euc 5)) w₁),
      mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) φ w₂ (h ▸ u) =
        mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) φ w₁ u := by
    intro w₁ w₂ h; subst h; intro u; rfl
  unfold chartVec
  change mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) φ (φ.symm y)
    (if hxe : φ.symm y ∈ φ.source then
        χ (φ.symm y) • (φ.left_inv hxe ▸
          (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) φ.symm (φ (φ.symm y)) (v (φ (φ.symm y))) :
            TangentSpace (𝓘(ℝ, Euc 5)) (φ.symm (φ (φ.symm y)))))
      else 0) = _
  simp only [hsrc, ↓reduceDIte, map_smul]
  congr 1
  rw [hcast (φ.left_inv hsrc), hright]
  have hφ_diff : MDifferentiableAt (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) φ (φ.symm y) :=
    (hφ_sm.contMDiffAt (φ.open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
  have hφs_diff : MDifferentiableAt (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) φ.symm y :=
    (hφs_sm.contMDiffAt (φ.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, Euc 5)) (I' := 𝓘(ℝ, Euc 5)) (I'' := 𝓘(ℝ, Euc 5)) y hφ_diff hφs_diff
  have h1 : (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) (φ ∘ φ.symm) y (v y) : Euc 5) =
      (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) φ (φ.symm y)
        (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) φ.symm y (v y)) : Euc 5) :=
    congrArg (fun L => L (v y)) hcomp
  have hev : (φ ∘ φ.symm) =ᶠ[𝓝 y] id := by
    filter_upwards [φ.open_target.mem_nhds hy] with z hz; exact φ.right_inv hz
  have hmf_eq_fd : mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) (φ ∘ φ.symm) y =
      fderiv ℝ (φ ∘ φ.symm) y := by
    have hm : MDifferentiableAt (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) (φ ∘ φ.symm) y :=
      hφ_diff.comp y hφs_diff
    ext w
    simp [mfderiv, hm, writtenInExtChartAt, extChartAt, fderivWithin_univ]
    rfl
  have hfd_id : fderiv ℝ (φ ∘ φ.symm) y = ContinuousLinearMap.id ℝ (Euc 5) := by
    rw [hev.fderiv_eq, (hasFDerivAt_id y).fderiv]
  change (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) φ (φ.symm y)
    (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) φ.symm y (v y)) : Euc 5) = v y
  rw [← h1]
  exact congrArg (fun L : Euc 5 →L[ℝ] Euc 5 => L (v y)) (hmf_eq_fd.trans hfd_id)

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- **Finite Wall-Free Morse Gradient Adaptation (`exists_adapted_morse_vf_finite`)**:
Adapts ANY wall-trapped gradient vector field `X` for `g` inside pairwise disjoint wall-free Morse
balls `(φ i).symm '' closedBall 0 (R i) ⊆ O` around finitely many critical points `q : Fin N → CappedInterior U`
to equal the exact standard Morse gradient `morseGradVec (lam i) 5` on `(φ i).symm '' closedBall 0 (R i / 2)`,
while globally preserving `HasAlternatingWallSigns r_sm slabCut δ_wall s X_a`, `X_a_nn`, and `X_a_pos`! -/
private theorem exists_adapted_morse_vf_finite
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1))
    (hδ_le : ∀ k : ℕ, δ_wall k ≤ 1 / 16)
    {g : CappedInterior U → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {s : Bool} {X : SmoothVectorField 5 (CappedInterior U)}
    (hX_nn : ∀ w, 0 ≤ X.lieDeriv g w)
    (hX_pos : ∀ w, 0 < X.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w)
    (hX_walls : HasAlternatingWallSigns r_sm slabCut δ_wall s X)
    {O : Set (CappedInterior U)} (hO_open : IsOpen O)
    {N : ℕ} {q : Fin N → CappedInterior U} (hq_inj : Function.Injective q)
    (hq_O : ∀ i, q i ∈ O)
    (hq_no_wall : ∀ i j, δ_wall j < |r_sm (q i).1 - slabCut j|)
    {lam : Fin N → ℕ}
    {φ : Fin N → OpenPartialHomeomorph (CappedInterior U) (Euc 5)}
    (hφ_src : ∀ i, q i ∈ (φ i).source) (hφ_zero : ∀ i, φ i (q i) = 0)
    (hφ_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ (φ i) (φ i).source)
    (hφs_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ (φ i).symm (φ i).target)
    (hquad : ∀ i, ∀ y ∈ (φ i).target, g ((φ i).symm y) = g (q i) + morseQuad (lam i) 5 y) :
    ∃ (X_a : SmoothVectorField 5 (CappedInterior U)) (R : Fin N → ℝ),
      (∀ i, 0 < R i) ∧
      (∀ i, Metric.closedBall (0 : Euc 5) (R i) ⊆ (φ i).target) ∧
      (∀ i, (φ i).symm '' Metric.closedBall (0 : Euc 5) (R i) ⊆ O) ∧
      Pairwise (fun i₁ i₂ => Disjoint ((φ i₁).symm '' Metric.closedBall (0 : Euc 5) (R i₁))
        ((φ i₂).symm '' Metric.closedBall (0 : Euc 5) (R i₂))) ∧
      (∀ w, 0 ≤ X_a.lieDeriv g w) ∧
      (∀ w, 0 < X_a.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w) ∧
      HasAlternatingWallSigns r_sm slabCut δ_wall s X_a ∧
      (∀ i, ∀ y ∈ Metric.closedBall (0 : Euc 5) (R i / 2),
        chartVec (φ i) X_a.toFun y = morseGradVec (lam i) 5 y) := by
  classical
  obtain ⟨V_sep, hVsep_open, hq_Vsep, hVsep_disj⟩ := exists_pairwise_disjoint_open_nhds_fin hq_inj
  have hVwall : ∀ i : Fin N, ∃ Vw : Set (CappedInterior U), IsOpen Vw ∧ q i ∈ Vw ∧
      ∀ w ∈ Vw, ∀ j : ℕ, δ_wall j < |r_sm w.1 - slabCut j| :=
    fun i => exists_wall_free_open_nhds hr_int hslab_step hδ_le (hq_no_wall i)
  choose V_wall hVw_open hq_Vw hVw_no_wall using hVwall
  -- Inside each `V_i := O ∩ V_sep i ∩ V_wall i`, pick `R i > 0` with `closedBall 0 (R i) ⊆ (φ i).target`!
  have hR_ex : ∀ i : Fin N, ∃ R : ℝ, 0 < R ∧
      Metric.closedBall (0 : Euc 5) R ⊆ (φ i).target ∧
      (φ i).symm '' Metric.closedBall (0 : Euc 5) R ⊆ O ∩ V_sep i ∩ V_wall i := by
    intro i
    let Vi : Set (CappedInterior U) := O ∩ V_sep i ∩ V_wall i
    have hVi_open : IsOpen Vi := (hO_open.inter (hVsep_open i)).inter (hVw_open i)
    have hopen_tgt : IsOpen ((φ i).target ∩ (φ i).symm ⁻¹' Vi) :=
      (φ i).continuousOn_symm.isOpen_inter_preimage (φ i).open_target hVi_open
    have h0_mem : (0 : Euc 5) ∈ (φ i).target ∩ (φ i).symm ⁻¹' Vi :=
      ⟨by rw [← hφ_zero i]; exact (φ i).map_source (hφ_src i), by
        rw [Set.mem_preimage, ← hφ_zero i, (φ i).left_inv (hφ_src i)]
        exact ⟨⟨hq_O i, hq_Vsep i⟩, hq_Vw i⟩⟩
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hopen_tgt 0 h0_mem
    refine ⟨r₀ / 2, half_pos hr₀_pos,
      (Metric.closedBall_subset_ball (half_lt_self hr₀_pos)).trans (hr₀_sub.trans Set.inter_subset_left), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (hr₀_sub (Metric.closedBall_subset_ball (half_lt_self hr₀_pos) hy)).2
  choose R hR_pos hcbR hBR_Vi using hR_ex
  -- Build bump functions `χ_i` (1 on `R i / 2`, 0 outside `3 * R i / 4`) and `χ_m i` (1 on `4 * R i / 5`, 0 outside `9 * R i / 10`)!
  let χ_data := fun i : Fin N =>
    chartBump (φ i) (hφ_sm i) (0 : Euc 5) (r₁ := R i / 2) (r₂ := 3 * R i / 4)
      (half_pos (hR_pos i)) (by linarith [hR_pos i])
      ((Metric.closedBall_subset_closedBall (by linarith [hR_pos i])).trans (hcbR i))
  let χm_data := fun i : Fin N =>
    chartBump (φ i) (hφ_sm i) (0 : Euc 5) (r₁ := 4 * R i / 5) (r₂ := 9 * R i / 10)
      (by linarith [hR_pos i]) (by linarith [hR_pos i])
      ((Metric.closedBall_subset_closedBall (by linarith [hR_pos i])).trans (hcbR i))
  let χ : Fin N → CappedInterior U → ℝ := fun i => (χ_data i).1
  let χm : Fin N → CappedInterior U → ℝ := fun i => (χm_data i).1
  let K_i : Fin N → Set (CappedInterior U) := fun i => (φ i).symm '' Metric.closedBall (0 : Euc 5) (3 * R i / 4)
  let Km_i : Fin N → Set (CappedInterior U) := fun i => (φ i).symm '' Metric.closedBall (0 : Euc 5) (9 * R i / 10)
  have hBR_disj : Pairwise (fun i₁ i₂ => Disjoint ((φ i₁).symm '' Metric.closedBall (0 : Euc 5) (R i₁))
      ((φ i₂).symm '' Metric.closedBall (0 : Euc 5) (R i₂))) := fun i₁ i₂ hne =>
    (hVsep_disj hne).mono ((hBR_Vi i₁).trans (Set.inter_subset_left.trans Set.inter_subset_right))
      ((hBR_Vi i₂).trans (Set.inter_subset_left.trans Set.inter_subset_right))
  have hKm_sub_BR : ∀ i, Km_i i ⊆ (φ i).symm '' Metric.closedBall (0 : Euc 5) (R i) := fun i =>
    Set.image_mono (Metric.closedBall_subset_closedBall (by linarith [hR_pos i]))
  have hK_sub_Km : ∀ i, K_i i ⊆ Km_i i := fun i =>
    Set.image_mono (Metric.closedBall_subset_closedBall (by linarith [hR_pos i]))
  have hK_disj : Pairwise (Disjoint on K_i) := fun i₁ i₂ hne =>
    (hBR_disj hne).mono ((hK_sub_Km i₁).trans (hKm_sub_BR i₁)) ((hK_sub_Km i₂).trans (hKm_sub_BR i₂))
  let X_morse : Fin N → SmoothVectorField 5 (CappedInterior U) := fun i =>
    SmoothVectorField.pushforwardChart (φ i) (hφ_sm i) (hφs_sm i)
      (morseGradVec (lam i) 5) (contDiff_morseGradVec_5d (lam i))
      (χm i) (χm_data i).2.1 (Km_i i) (χm_data i).2.2.2.2.2.1.isClosed (χm_data i).2.2.2.2.2.2
      (χm_data i).2.2.2.2.1
  let χ_tot : CappedInterior U → ℝ := fun w => ∑ i : Fin N, χ i w
  have hχtot_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ χ_tot :=
    ContMDiff.sum fun i _ => (χ_data i).2.1
  let X_a : SmoothVectorField 5 (CappedInterior U) :=
    (X.smul (fun w => 1 - χ_tot w) (contMDiff_const.sub hχtot_sm)).add
      (SmoothVectorField.finSum Finset.univ fun i => (X_morse i).smul (χ i) (χ_data i).2.1)
  have hXm_lie : ∀ (i : Fin N) (w : CappedInterior U), w ∈ K_i i →
      (X_morse i).lieDeriv g w = 2 * ‖φ i w‖ ^ 2 := by
    intro i w hw
    have hw_src : w ∈ (φ i).source := (χ_data i).2.2.2.2.2.2 hw
    have hw_χm : χm i w = 1 :=
      (χm_data i).2.2.2.1 w (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith [hR_pos i])) hw)
    rw [SmoothVectorField.lieDeriv_pushforwardChart _ _ _ _ _ _ _ _ _ _ _ hg hw_src, hw_χm, one_mul]
    have hev : (g ∘ (φ i).symm) =ᶠ[𝓝 (φ i w)] fun y => g (q i) + morseQuad (lam i) 5 y := by
      filter_upwards [(φ i).open_target.mem_nhds ((φ i).map_source hw_src)] with y hy
      exact hquad i y hy
    rw [hev.fderiv_eq]
    have hq_diff : DifferentiableAt ℝ (morseQuad (lam i) 5) (φ i w) := by
      have hEq : morseQuad (lam i) 5 = fun y => posNormSq (lam i) 5 y - negNormSq (lam i) 5 y :=
        funext (morseQuad_eq_pos_sub_neg (lam i) 5)
      rw [hEq]
      exact ((hasFDerivAt_posNormSq (lam i) 5 (φ i w)).sub
        (hasFDerivAt_negNormSq (lam i) 5 (φ i w))).differentiableAt
    rw [(hq_diff.hasFDerivAt.const_add (g (q i))).fderiv, fderiv_morseQuad_morseGradVec]
  have hXa_out : ∀ w : CappedInterior U, (∀ i, w ∉ K_i i) → X_a.toFun w = X.toFun w := by
    intro w hw
    have hχ0 : ∀ i, χ i w = 0 := fun i => (χ_data i).2.2.2.2.1 w (hw i)
    have htot0 : χ_tot w = 0 := Finset.sum_eq_zero fun i _ => hχ0 i
    change (1 - χ_tot w) • X.toFun w + ∑ i : Fin N, χ i w • (X_morse i).toFun w = X.toFun w
    rw [htot0, sub_zero, one_smul]
    have hsum0 : (∑ i : Fin N, χ i w • (X_morse i).toFun w) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hχ0 i, zero_smul]
    rw [hsum0, add_zero]
  have hXa_in : ∀ (i : Fin N) (w : CappedInterior U), w ∈ K_i i →
      X_a.toFun w = (1 - χ i w) • X.toFun w + χ i w • (X_morse i).toFun w := by
    intro i w hw
    have hother : ∀ j : Fin N, j ≠ i → χ j w = 0 := fun j hji =>
      (χ_data j).2.2.2.2.1 w fun hwj => Set.disjoint_left.mp (hK_disj hji) hwj hw
    have htot : χ_tot w = χ i w := by
      dsimp only [χ_tot]
      rw [Finset.sum_eq_single i]
      · intro j _ hji; exact hother j hji
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hsum : (∑ j : Fin N, χ j w • (X_morse j).toFun w) = χ i w • (X_morse i).toFun w := by
      rw [Finset.sum_eq_single i]
      · intro j _ hji; rw [hother j hji, zero_smul]
      · intro h; exact (h (Finset.mem_univ i)).elim
    change (1 - χ_tot w) • X.toFun w + ∑ j : Fin N, χ j w • (X_morse j).toFun w = _
    rw [htot, hsum]
  have hXa_lie_in : ∀ (i : Fin N) (w : CappedInterior U), w ∈ K_i i →
      X_a.lieDeriv g w = (1 - χ i w) * X.lieDeriv g w + χ i w * (2 * ‖φ i w‖ ^ 2) := by
    intro i w hw
    change mfderivReal 5 g w (X_a.toFun w) = _
    rw [hXa_in i w hw, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    change (1 - χ i w) * X.lieDeriv g w + χ i w * (X_morse i).lieDeriv g w = _
    rw [hXm_lie i w hw]
  have hcrit_chart : ∀ (i : Fin N) (w : CappedInterior U), w ∈ (φ i).source →
      (IsCriticalPt 5 g w ↔ φ i w = 0) := by
    intro i w hw_src
    have hmax : φ i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ (CappedInterior U) :=
      mem_maximalAtlas_of_contMDiffOn (φ i) (hφ_sm i) (hφs_sm i)
    rw [isCriticalPt_iff_chart hmax hw_src ((hg w).of_le (by norm_num))]
    have hev : g ∘ (φ i).symm =ᶠ[𝓝 (φ i w)] fun z => g (q i) + (posNormSq (lam i) 5 z - negNormSq (lam i) 5 z) := by
      filter_upwards [(φ i).open_target.mem_nhds ((φ i).map_source hw_src)] with z hz
      rw [← morseQuad_eq_pos_sub_neg]; exact hquad i z hz
    rw [hev.fderiv_eq]
    have hd := ((hasFDerivAt_posNormSq (lam i) 5 (φ i w)).sub
      (hasFDerivAt_negNormSq (lam i) 5 (φ i w))).const_add (g (q i))
    change fderiv ℝ (fun x => g (q i) + (posNormSq (lam i) 5 - negNormSq (lam i) 5) x) (φ i w) = 0 ↔
      φ i w = 0
    rw [hd.fderiv]
    constructor
    · intro h0
      have heval := congrArg (fun L : Euc 5 →L[ℝ] ℝ => L (morseGradVec (lam i) 5 (φ i w))) h0
      have hfd_mq : fderiv ℝ (fun z => g (q i) + morseQuad (lam i) 5 z) (φ i w) (morseGradVec (lam i) 5 (φ i w)) =
          2 * ‖φ i w‖ ^ 2 := by
        have hq_d : DifferentiableAt ℝ (morseQuad (lam i) 5) (φ i w) := by
          have hEq : morseQuad (lam i) 5 = fun y => posNormSq (lam i) 5 y - negNormSq (lam i) 5 y :=
            funext (morseQuad_eq_pos_sub_neg (lam i) 5)
          rw [hEq]
          exact ((hasFDerivAt_posNormSq (lam i) 5 (φ i w)).sub
            (hasFDerivAt_negNormSq (lam i) 5 (φ i w))).differentiableAt
        rw [(hq_d.hasFDerivAt.const_add (g (q i))).fderiv, fderiv_morseQuad_morseGradVec]
      have heq_f : (fun x => g (q i) + (posNormSq (lam i) 5 - negNormSq (lam i) 5) x) =
          (fun z => g (q i) + morseQuad (lam i) 5 z) := funext fun z => by
        change g (q i) + (posNormSq (lam i) 5 z - negNormSq (lam i) 5 z) = _
        rw [morseQuad_eq_pos_sub_neg]
      rw [← hd.fderiv, heq_f, hfd_mq] at heval
      simp only [_root_.zero_apply] at heval
      have hnorm0 : ‖φ i w‖ = 0 := by nlinarith [norm_nonneg (φ i w)]
      exact norm_eq_zero.mp hnorm0
    · intro h0
      rw [h0]
      ext v
      simp
  have hwall_not_K : ∀ (j : ℕ) (w : CappedInterior U),
      |r_sm w.1 - slabCut j| ≤ δ_wall j → ∀ i : Fin N, w ∉ K_i i := by
    intro j w hwall i hwi
    have hVw := ((hBR_Vi i) (hKm_sub_BR i (hK_sub_Km i hwi))).2
    linarith [hVw_no_wall i w hVw j]
  refine ⟨X_a, R, hR_pos, hcbR, fun i => (hBR_Vi i).trans (Set.inter_subset_left.trans Set.inter_subset_left),
    hBR_disj, ?_, ?_, ?_, ?_⟩
  · -- `0 ≤ X_a.lieDeriv g w`
    intro w
    by_cases hex : ∃ i : Fin N, w ∈ K_i i
    · rcases hex with ⟨i, hwi⟩
      rw [hXa_lie_in i w hwi]
      have hχ01 := (χ_data i).2.2.1 w
      have h1 : 0 ≤ (1 - χ i w) * X.lieDeriv g w := mul_nonneg (by linarith [hχ01.2]) (hX_nn w)
      have h2 : 0 ≤ χ i w * (2 * ‖φ i w‖ ^ 2) := mul_nonneg hχ01.1 (by positivity)
      linarith
    · push Not at hex
      change 0 ≤ mfderivReal 5 g w (X_a.toFun w)
      rw [hXa_out w hex]; exact hX_nn w
  · -- `0 < X_a.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w`
    intro w
    by_cases hex : ∃ i : Fin N, w ∈ K_i i
    · rcases hex with ⟨i, hwi⟩
      rw [hXa_lie_in i w hwi]
      have hχ01 := (χ_data i).2.2.1 w
      have hw_src : w ∈ (φ i).source := (χ_data i).2.2.2.2.2.2 hwi
      constructor
      · intro hpos hcrit
        have hX0 : X.lieDeriv g w = 0 :=
          le_antisymm (not_lt.mp fun h => ((hX_pos w).mp h) hcrit) (hX_nn w)
        have hφ0 : φ i w = 0 := (hcrit_chart i w hw_src).mp hcrit
        rw [hX0, hφ0, norm_zero] at hpos
        linarith
      · intro hreg
        have hXp : 0 < X.lieDeriv g w := (hX_pos w).mpr hreg
        have hφne : φ i w ≠ 0 := fun h0 => hreg ((hcrit_chart i w hw_src).mpr h0)
        have hnp : 0 < 2 * ‖φ i w‖ ^ 2 := by
          have : 0 < ‖φ i w‖ := norm_pos_iff.mpr hφne
          positivity
        have hm : 0 < min (X.lieDeriv g w) (2 * ‖φ i w‖ ^ 2) := lt_min hXp hnp
        have h1 : (1 - χ i w) * min (X.lieDeriv g w) (2 * ‖φ i w‖ ^ 2) ≤ (1 - χ i w) * X.lieDeriv g w :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith [hχ01.2])
        have h2 : χ i w * min (X.lieDeriv g w) (2 * ‖φ i w‖ ^ 2) ≤ χ i w * (2 * ‖φ i w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hχ01.1
        linarith
    · push Not at hex
      have hlie : X_a.lieDeriv g w = X.lieDeriv g w := by
        change mfderivReal 5 g w (X_a.toFun w) = mfderivReal 5 g w (X.toFun w)
        rw [hXa_out w hex]
      rw [hlie]
      exact hX_pos w
  · -- `HasAlternatingWallSigns r_sm slabCut δ_wall s X_a`
    constructor
    · intro k w hw
      have hlie : X_a.lieDeriv (r_sm ∘ Subtype.val) w = X.lieDeriv (r_sm ∘ Subtype.val) w := by
        change mfderivReal 5 (r_sm ∘ Subtype.val) w (X_a.toFun w) = _
        rw [hXa_out w (hwall_not_K (2 * k) w hw)]; rfl
      rw [hlie]; exact hX_walls.1 k w hw
    · intro k w hw
      have hlie : X_a.lieDeriv (r_sm ∘ Subtype.val) w = X.lieDeriv (r_sm ∘ Subtype.val) w := by
        change mfderivReal 5 (r_sm ∘ Subtype.val) w (X_a.toFun w) = _
        rw [hXa_out w (hwall_not_K (2 * k + 1) w hw)]; rfl
      rw [hlie]; exact hX_walls.2 k w hw
  · -- Exact `chartVec (φ i) X_a.toFun y = morseGradVec (lam i) 5 y` on `closedBall 0 (R i / 2)`!
    intro i y hy
    have hy_tgt : y ∈ (φ i).target :=
      (hcbR i) (Metric.closedBall_subset_closedBall (by linarith [hR_pos i]) hy)
    have hmem_K : (φ i).symm y ∈ K_i i :=
      ⟨y, Metric.closedBall_subset_closedBall (by linarith [hR_pos i]) hy, rfl⟩
    have hχ1 : χ i ((φ i).symm y) = 1 := (χ_data i).2.2.2.1 _ ⟨y, hy, rfl⟩
    have hχm1 : χm i ((φ i).symm y) = 1 :=
      (χm_data i).2.2.2.1 _ ⟨y, Metric.closedBall_subset_closedBall (by linarith [hR_pos i]) hy, rfl⟩
    have hEq : X_a.toFun ((φ i).symm y) = (X_morse i).toFun ((φ i).symm y) := by
      rw [hXa_in i _ hmem_K, hχ1, sub_self, zero_smul, zero_add, one_smul]
    unfold chartVec
    rw [hEq]
    have hcv := chartVec_pushforwardChart_eq (φ i) (hφ_sm i) (hφs_sm i)
      (morseGradVec (lam i) 5) (contDiff_morseGradVec_5d (lam i))
      (χm i) (χm_data i).2.1 (Km_i i) (χm_data i).2.2.2.2.2.1.isClosed (χm_data i).2.2.2.2.2.2
      (χm_data i).2.2.2.2.1 hy_tgt
    unfold chartVec at hcv
    rw [hcv, hχm1, one_smul]

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- **Combined Self-Trapping Window & Hyperbolic-Product Critical-Point Avoidance Crossing**:
For a normalized collinear flow `Φ_norm` of an adapted wall-trapped gradient `X_a` around finitely
many same-level critical points `q : Fin N → CappedInterior U` (`g (q i) = v`), any backward
trajectory starting in `openWallWindow lo hi` at height `v + ε'` whose hyperbolic product
`morseHyperbolicProd (lam i) 5 (φ i z) ≥ c_H` (whenever `z ∈ (φ i).symm '' closedBall 0 (R_ball i)`)
stays STRICTLY INSIDE `openWallWindow lo hi \ ⋃ i, (φ i).symm '' closedBall 0 (r_obs / 2)` all the
way down to `v - ε'`! -/
private theorem selfTrappingWindow_backward_hyperbolic_crossing
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ_wall k)
    {g : CappedInterior U → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {X_a X_norm : SmoothVectorField 5 (CappedInterior U)}
    {Φ_norm : ℝ → CappedInterior U → CappedInterior U}
    (hΦ0 : ∀ x, Φ_norm 0 x = x)
    (hΦ_cont : Continuous (Function.uncurry Φ_norm))
    (hΦ_curve : ∀ x, X_norm.IsIntegralCurve (fun t => Φ_norm t x) Set.univ)
    (hΦ_deriv : ∀ (h : CappedInterior U → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h →
      ∀ t x, HasDerivAt (fun τ => h (Φ_norm τ x)) (X_norm.lieDeriv h (Φ_norm t x)) t)
    {N : ℕ} {q : Fin N → CappedInterior U} {v : ℝ} (hq_lvl : ∀ i, g (q i) = v)
    {lam : Fin N → ℕ} (_hlam5 : ∀ i, lam i ≤ 5)
    {φ : Fin N → OpenPartialHomeomorph (CappedInterior U) (Euc 5)}
    (hφ_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ (φ i) (φ i).source)
    (hφs_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ (φ i).symm (φ i).target)
    (hquad : ∀ i, ∀ y ∈ (φ i).target, g ((φ i).symm y) = g (q i) + morseQuad (lam i) 5 y)
    {R_ball : Fin N → ℝ} (_hR_pos : ∀ i, 0 < R_ball i)
    (hR_tgt : ∀ i, Metric.closedBall (0 : Euc 5) (R_ball i) ⊆ (φ i).target)
    (hXa_morse : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc 5) (R_ball i),
      chartVec (φ i) X_a.toFun y = morseGradVec (lam i) 5 y)
    {ε' c_H r_obs : ℝ} (hε'_pos : 0 < ε') (_hcH_pos : 0 < c_H) (hrobs_pos : 0 < r_obs)
    (hε'_R : ∀ i, ε' < (R_ball i) ^ 2 / 4)
    (hrobs_R : ∀ i, r_obs < R_ball i)
    (hrobs_cH : (r_obs / 2) ^ 4 < c_H)
    (hcH_bd : ∀ i, c_H ≤ (3 * (R_ball i) ^ 2 / 8) ^ 2)
    {W : Set (CappedInterior U)} (hW_open : IsOpen W)
    (hXn_col : ∀ w ∈ W, X_norm.toFun w = (X_a.lieDeriv g w)⁻¹ • X_a.toFun w)
    (hXn_g : ∀ w ∈ W, X_norm.lieDeriv g w = 1)
    {lo : Option ℕ} {hi : ℕ}
    (hwall_hi : ∀ w ∈ W, |r_sm w.1 - slabCut hi| ≤ δ_wall hi →
      0 < X_norm.lieDeriv (r_sm ∘ Subtype.val) w)
    (hwall_lo : ∀ l : ℕ, lo = some l → ∀ w ∈ W, |r_sm w.1 - slabCut l| ≤ δ_wall l →
      X_norm.lieDeriv (r_sm ∘ Subtype.val) w < 0)
    (hK_W : ∀ w ∈ closedWallWindow r_sm slabCut lo hi,
      v - ε' ≤ g w → g w ≤ v + ε' →
      (∀ i : Fin N, w ∉ (φ i).symm '' Metric.ball (0 : Euc 5) (r_obs / 2)) → w ∈ W)
    {z : CappedInterior U} (hz_win : z ∈ openWallWindow r_sm slabCut lo hi)
    (hgz : g z = v + ε')
    (hz_H : ∀ i : Fin N, z ∈ (φ i).symm '' Metric.closedBall (0 : Euc 5) (R_ball i) →
      c_H ≤ morseHyperbolicProd (lam i) 5 (φ i z)) :
    ∀ τ ∈ Set.Icc (-(2 * ε')) 0,
      Φ_norm τ z ∈ openWallWindow r_sm slabCut lo hi ∧
      g (Φ_norm τ z) = g z + τ ∧ Φ_norm τ z ∈ W := by
  classical
  let Obs_cl : Set (CappedInterior U) := ⋃ i : Fin N, (φ i).symm '' Metric.closedBall (0 : Euc 5) (r_obs / 2)
  have hObs_cl_closed : IsClosed Obs_cl :=
    isClosed_iUnion_of_finite fun i =>
      ((isCompact_closedBall (0 : Euc 5) (r_obs / 2)).image_of_continuousOn
        ((φ i).continuousOn_symm.mono
          ((Metric.closedBall_subset_closedBall (by linarith [hrobs_R i, hrobs_pos])).trans (hR_tgt i)))).isClosed
  have hnot_obs_of_not_cl : ∀ w : CappedInterior U, w ∉ Obs_cl →
      ∀ i : Fin N, w ∉ (φ i).symm '' Metric.ball (0 : Euc 5) (r_obs / 2) := fun w hw i hmem =>
    hw (Set.mem_iUnion.mpr ⟨i, Set.image_mono Metric.ball_subset_closedBall hmem⟩)
  -- Hyperbolic upper bound on `closedBall 0 (r_obs / 2)`!
  have hH_le_obs : ∀ (i : Fin N) (y : Euc 5), y ∈ Metric.closedBall (0 : Euc 5) (r_obs / 2) →
      morseHyperbolicProd (lam i) 5 y ≤ (r_obs / 2) ^ 4 := by
    intro i y hy
    have hny : ‖y‖ ≤ r_obs / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hsum := negNormSq_add_posNormSq (lam i) 5 y
    have hnn1 : 0 ≤ negNormSq (lam i) 5 y :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ posNormSq (lam i) 5 y :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hny2 : ‖y‖ ^ 2 ≤ (r_obs / 2) ^ 2 := by nlinarith [norm_nonneg y]
    have h1 : negNormSq (lam i) 5 y ≤ (r_obs / 2) ^ 2 := by linarith
    have h2 : posNormSq (lam i) 5 y ≤ (r_obs / 2) ^ 2 := by linarith
    unfold morseHyperbolicProd
    nlinarith
  -- Hyperbolic lower bound on `sphere 0 (R_ball i)` at heights `∈ [v - ε', v + ε']`!
  have hH_ge_sphere : ∀ (i : Fin N) (y : Euc 5), ‖y‖ = R_ball i →
      v - ε' ≤ g ((φ i).symm y) → g ((φ i).symm y) ≤ v + ε' →
      c_H ≤ morseHyperbolicProd (lam i) 5 y := by
    intro i y hy hlo hhi
    have hy_tgt : y ∈ (φ i).target := hR_tgt i (by rw [Metric.mem_closedBall, dist_zero_right, hy])
    have hq := hquad i y hy_tgt
    rw [hq_lvl i, morseQuad_eq_pos_sub_neg] at hq
    have hsum := negNormSq_add_posNormSq (lam i) 5 y
    rw [hy] at hsum
    have hneg_ge : 3 * (R_ball i) ^ 2 / 8 ≤ negNormSq (lam i) 5 y := by linarith [hε'_R i]
    have hpos_ge : 3 * (R_ball i) ^ 2 / 8 ≤ posNormSq (lam i) 5 y := by linarith [hε'_R i]
    have hpos_rhs : 0 ≤ 3 * (R_ball i) ^ 2 / 8 := by positivity
    have hmul : (3 * (R_ball i) ^ 2 / 8) ^ 2 ≤ negNormSq (lam i) 5 y * posNormSq (lam i) 5 y := by
      nlinarith
    unfold morseHyperbolicProd
    linarith [hcH_bd i]
  -- Initial point `z` avoids `Obs_cl`!
  have hz_not_cl : z ∉ Obs_cl := by
    intro hzcl
    rcases Set.mem_iUnion.mp hzcl with ⟨i, y, hy, hyEq⟩
    have hy_R : y ∈ Metric.closedBall (0 : Euc 5) (R_ball i) :=
      Metric.closedBall_subset_closedBall (by linarith [hrobs_R i, hrobs_pos]) hy
    have hz_R : z ∈ (φ i).symm '' Metric.closedBall (0 : Euc 5) (R_ball i) := ⟨y, hy_R, hyEq⟩
    have h1 := hz_H i hz_R
    have hφz : φ i z = y := by rw [← hyEq, (φ i).right_inv (hR_tgt i hy_R)]
    rw [hφz] at h1
    linarith [hH_le_obs i y hy]
  -- Supremum on `[0, 2 * ε']` tracking BOTH `openWallWindow lo hi` AND `∉ Obs_cl`!
  let T : ℝ := 2 * ε'
  have hT0 : 0 ≤ T := by dsimp [T]; linarith
  have hO_open : IsOpen (openWallWindow r_sm slabCut lo hi) := by
    cases lo with
    | none => exact isOpen_lt hr_int.continuous continuous_const
    | some l =>
      exact (isOpen_lt continuous_const hr_int.continuous).inter
        (isOpen_lt hr_int.continuous continuous_const)
  have hflow_cont : Continuous (fun t : ℝ => Φ_norm (-t) z) :=
    hΦ_cont.comp (continuous_neg.prodMk continuous_const)
  have hderiv_neg : ∀ (h : CappedInterior U → ℝ), ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ h →
      ∀ t : ℝ, HasDerivAt (fun u => h (Φ_norm (-u) z)) (-X_norm.lieDeriv h (Φ_norm (-t) z)) t := by
    intro h hh t
    have hd := (hΦ_deriv h hh (-t) z).comp t (hasDerivAt_neg t)
    simpa [Function.comp_def] using hd
  let Good : Set ℝ := {t ∈ Set.Icc 0 T | ∀ u ∈ Set.Icc 0 t,
    Φ_norm (-u) z ∈ openWallWindow r_sm slabCut lo hi ∧
    g (Φ_norm (-u) z) = g z - u ∧ Φ_norm (-u) z ∉ Obs_cl}
  have h0_Good : (0 : ℝ) ∈ Good := ⟨⟨le_rfl, hT0⟩, fun u hu => by
    have hu0 : u = 0 := le_antisymm hu.2 hu.1
    subst hu0; rw [neg_zero, hΦ0, sub_zero]; exact ⟨hz_win, rfl, hz_not_cl⟩⟩
  have hGood_bdd : BddAbove Good := ⟨T, fun t ht => ht.1.2⟩
  let t_star : ℝ := sSup Good
  have ht_star_Icc : t_star ∈ Set.Icc 0 T :=
    ⟨le_csSup hGood_bdd h0_Good, csSup_le ⟨0, h0_Good⟩ fun t ht => ht.1.2⟩
  have hbefore : ∀ u ∈ Set.Ico 0 t_star,
      Φ_norm (-u) z ∈ openWallWindow r_sm slabCut lo hi ∧
      g (Φ_norm (-u) z) = g z - u ∧ Φ_norm (-u) z ∉ Obs_cl := fun u hu => by
    obtain ⟨t', ht'_G, hut'⟩ := exists_lt_of_lt_csSup ⟨0, h0_Good⟩ hu.2
    exact ht'_G.2 u ⟨hu.1, hut'.le⟩
  have hg_star : g (Φ_norm (-t_star) z) = g z - t_star := by
    rcases eq_or_lt_of_le ht_star_Icc.1 with h0 | hpos
    · rw [← h0, neg_zero, hΦ0, sub_zero]
    · have hlim1 : Tendsto (fun u => g (Φ_norm (-u) z)) (𝓝[<] t_star) (𝓝 (g (Φ_norm (-t_star) z))) :=
        (hg.continuous.comp hflow_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlim2 : Tendsto (fun u => g z - u) (𝓝[<] t_star) (𝓝 (g z - t_star)) :=
        (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique (hlim1.congr' ?_) hlim2
      filter_upwards [Ioo_mem_nhdsLT hpos] with u hu
      exact (hbefore u ⟨hu.1.le, hu.2⟩).2.1
  have hstar_cl : Φ_norm (-t_star) z ∈ closedWallWindow r_sm slabCut lo hi := by
    rcases eq_or_lt_of_le ht_star_Icc.1 with h0 | hpos
    · rw [← h0, neg_zero, hΦ0]; exact openWallWindow_subset_closed r_sm slabCut lo hi hz_win
    · have hlim : Tendsto (fun u => r_sm (Φ_norm (-u) z).1) (𝓝[<] t_star)
          (𝓝 (r_sm (Φ_norm (-t_star) z).1)) :=
        (hr_int.continuous.comp hflow_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      cases lo with
      | none =>
        refine le_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT hpos] with u hu
        exact le_of_lt (hbefore u ⟨hu.1.le, hu.2⟩).1
      | some l =>
        refine ⟨ge_of_tendsto hlim ?_, le_of_tendsto hlim ?_⟩
        · filter_upwards [Ioo_mem_nhdsLT hpos] with u hu
          exact le_of_lt (hbefore u ⟨hu.1.le, hu.2⟩).1.1
        · filter_upwards [Ioo_mem_nhdsLT hpos] with u hu
          exact le_of_lt (hbefore u ⟨hu.1.le, hu.2⟩).1.2
  -- Crucial step: `Φ_norm (-t_star) z ∉ Obs_cl` via `morseHyperbolicProd` conservation!
  have hstar_not_cl : Φ_norm (-t_star) z ∉ Obs_cl := by
    rcases eq_or_lt_of_le ht_star_Icc.1 with h0 | hpos
    · rw [← h0, neg_zero, hΦ0]; exact hz_not_cl
    · intro hcl
      rcases Set.mem_iUnion.mp hcl with ⟨i, y_star, hy_star_obs, hy_star_eq⟩
      let B_i : Set (CappedInterior U) := (φ i).symm '' Metric.closedBall (0 : Euc 5) (R_ball i)
      have hBi_cpt : IsCompact B_i :=
        (isCompact_closedBall (0 : Euc 5) (R_ball i)).image_of_continuousOn
          ((φ i).continuousOn_symm.mono (hR_tgt i))
      have hBi_src : B_i ⊆ (φ i).source := by
        rintro _ ⟨y, hy, rfl⟩; exact (φ i).map_target (hR_tgt i hy)
      have hstar_in_Bi : Φ_norm (-t_star) z ∈ B_i :=
        ⟨y_star, Metric.closedBall_subset_closedBall (by linarith [hrobs_R i, hrobs_pos]) hy_star_obs, hy_star_eq⟩
      -- Earliest time `u₁ ∈ [0, t_star]` such that `∀ s ∈ [u₁, t_star], Φ_norm (-s) z ∈ B_i`!
      let Stay : Set ℝ := {u ∈ Set.Icc 0 t_star | ∀ s ∈ Set.Icc u t_star, Φ_norm (-s) z ∈ B_i}
      have htstar_Stay : t_star ∈ Stay := ⟨⟨ht_star_Icc.1, le_rfl⟩, fun s hs => by
        have hEq : s = t_star := le_antisymm hs.2 hs.1
        rwa [hEq]⟩
      have hStay_bdd : BddBelow Stay := ⟨0, fun u hu => hu.1.1⟩
      let u₁ : ℝ := sInf Stay
      have hu₁_Icc : u₁ ∈ Set.Icc 0 t_star :=
        ⟨le_csInf ⟨t_star, htstar_Stay⟩ fun u hu => hu.1.1, csInf_le hStay_bdd htstar_Stay⟩
      have hu₁_stay : ∀ s ∈ Set.Icc u₁ t_star, Φ_norm (-s) z ∈ B_i := by
        intro s hs
        rcases eq_or_lt_of_le hs.1 with rfl | hlt
        · -- `u₁` itself: limit from the right or `u₁ = t_star`!
          rcases eq_or_lt_of_le hu₁_Icc.2 with hEq | hlt'
          · rwa [hEq]
          · have hlim : Tendsto (fun w => Φ_norm (-w) z) (𝓝[>] u₁) (𝓝 (Φ_norm (-u₁) z)) :=
              hflow_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            refine hBi_cpt.isClosed.mem_of_tendsto hlim ?_
            filter_upwards [Ioo_mem_nhdsGT hlt'] with w hw
            obtain ⟨u', hu'_S, hu'_lt⟩ := exists_lt_of_csInf_lt ⟨t_star, htstar_Stay⟩ hw.1
            exact hu'_S.2 w ⟨hu'_lt.le, hw.2.le⟩
        · obtain ⟨u', hu'_S, hu'_lt⟩ := exists_lt_of_csInf_lt ⟨t_star, htstar_Stay⟩ hlt
          exact hu'_S.2 s ⟨hu'_lt.le, hs.2⟩
      -- Prove `c_H ≤ morseHyperbolicProd (lam i) 5 (φ i (Φ_norm (-u₁) z))`!
      have hu₁_H : c_H ≤ morseHyperbolicProd (lam i) 5 (φ i (Φ_norm (-u₁) z)) := by
        rcases eq_or_lt_of_le hu₁_Icc.1 with h0 | hu₁_pos
        · rw [← h0, neg_zero, hΦ0]
          have hz_in : z ∈ B_i := by
            have h1 := hu₁_stay u₁ ⟨le_rfl, hu₁_Icc.2⟩
            rwa [← h0, neg_zero, hΦ0] at h1
          exact hz_H i hz_in
        · -- Since `u₁ > 0`, `‖φ i (Φ_norm (-u₁) z)‖ = R_ball i`!
          have hu₁_Bi := hu₁_stay u₁ ⟨le_rfl, hu₁_Icc.2⟩
          rcases hu₁_Bi with ⟨y₁, hy₁_cb, hy₁_eq⟩
          have hy₁_norm : ‖y₁‖ = R_ball i := by
            refine le_antisymm (by simpa [Metric.mem_closedBall, dist_zero_right] using hy₁_cb) ?_
            by_contra hlt_R
            push Not at hlt_R
            let U_ball : Set (CappedInterior U) := (φ i).source ∩ (φ i) ⁻¹' Metric.ball (0 : Euc 5) (R_ball i)
            have hUb_open : IsOpen U_ball :=
              (φ i).continuousOn.isOpen_inter_preimage (φ i).open_source Metric.isOpen_ball
            have hu₁_Ub : Φ_norm (-u₁) z ∈ U_ball := by
              rw [← hy₁_eq]
              refine ⟨(φ i).map_target (hR_tgt i hy₁_cb), ?_⟩
              rw [Set.mem_preimage, (φ i).right_inv (hR_tgt i hy₁_cb), Metric.mem_ball, dist_zero_right]
              exact hlt_R
            obtain ⟨δ, hδ_p, hδ_sub⟩ := Metric.mem_nhds_iff.mp
              (hflow_cont.continuousAt.eventually (hUb_open.mem_nhds hu₁_Ub))
            let u₂ : ℝ := max 0 (u₁ - δ / 2)
            have hu₂_lt : u₂ < u₁ := max_lt hu₁_pos (by linarith)
            have hu₂_Stay : u₂ ∈ Stay := by
              refine ⟨⟨le_max_left _ _, hu₂_lt.le.trans hu₁_Icc.2⟩, fun s hs => ?_⟩
              by_cases hs_ge : u₁ ≤ s
              · exact hu₁_stay s ⟨hs_ge, hs.2⟩
              · push Not at hs_ge
                have hs_ball : s ∈ Metric.ball u₁ δ := by
                  rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith), neg_sub]
                  have : u₁ - δ / 2 ≤ u₂ := le_max_right _ _
                  linarith [hs.1]
                have hs_Ub := hδ_sub hs_ball
                exact ⟨φ i (Φ_norm (-s) z), Metric.ball_subset_closedBall hs_Ub.2, (φ i).left_inv hs_Ub.1⟩
            exact not_lt_of_ge (csInf_le hStay_bdd hu₂_Stay) hu₂_lt
          have hφu₁ : φ i (Φ_norm (-u₁) z) = y₁ := by
            rw [← hy₁_eq, (φ i).right_inv (hR_tgt i hy₁_cb)]
          have hgu₁_Icc : v - ε' ≤ g ((φ i).symm y₁) ∧ g ((φ i).symm y₁) ≤ v + ε' := by
            rw [hy₁_eq]
            rcases eq_or_lt_of_le hu₁_Icc.2 with hEq | hlt
            · rw [hEq, hg_star, hgz]; dsimp [T] at ht_star_Icc; constructor <;> linarith [ht_star_Icc.1, ht_star_Icc.2]
            · have hg1 := (hbefore u₁ ⟨hu₁_Icc.1, hlt⟩).2.1
              rw [hg1, hgz]; dsimp [T] at ht_star_Icc
              constructor <;> linarith [hu₁_Icc.1, ht_star_Icc.2]
          rw [hφu₁]
          exact hH_ge_sphere i y₁ hy₁_norm hgu₁_Icc.1 hgu₁_Icc.2
      -- Now prove `H(φ i (Φ_norm (-t_star) z)) = H(φ i (Φ_norm (-u₁) z))` via MVT on `[u₁, t_star]`!
      let H_curve : ℝ → ℝ := fun u => morseHyperbolicProd (lam i) 5 (φ i (Φ_norm (-u) z))
      have hH_cont : ContinuousOn H_curve (Set.Icc u₁ t_star) := by
        have hH_cd : ContDiff ℝ ∞ (morseHyperbolicProd (lam i) 5) := by
          have h1 : ContDiff ℝ ∞ (negNormSq (lam i) 5) :=
            ContDiff.sum fun j _ => ((EuclideanSpace.proj (𝕜 := ℝ) j : Euc 5 →L[ℝ] ℝ).contDiff).pow 2
          have h2 : ContDiff ℝ ∞ (posNormSq (lam i) 5) :=
            ContDiff.sum fun j _ => ((EuclideanSpace.proj (𝕜 := ℝ) j : Euc 5 →L[ℝ] ℝ).contDiff).pow 2
          exact h1.mul h2
        have hφ_flow : ContinuousOn (fun u => φ i (Φ_norm (-u) z)) (Set.Icc u₁ t_star) :=
          (φ i).continuousOn.comp hflow_cont.continuousOn fun u hu => hBi_src (hu₁_stay u hu)
        exact hH_cd.continuous.comp_continuousOn hφ_flow
      have hH_deriv0 : ∀ u ∈ Set.Ioo u₁ t_star, HasDerivAt H_curve 0 u := by
        intro u hu
        have hu_pre := hbefore u ⟨le_trans hu₁_Icc.1 hu.1.le, hu.2⟩
        have hu_W : Φ_norm (-u) z ∈ W :=
          hK_W _ (openWallWindow_subset_closed r_sm slabCut lo hi hu_pre.1)
            (by rw [hu_pre.2.1, hgz]; dsimp [T] at ht_star_Icc; linarith [hu.2, ht_star_Icc.2])
            (by rw [hu_pre.2.1, hgz]; linarith [hu₁_Icc.1, hu.1])
            (hnot_obs_of_not_cl _ hu_pre.2.2)
        have hu_Bi := hu₁_stay u ⟨hu.1.le, hu.2.le⟩
        have hu_src : Φ_norm (-u) z ∈ (φ i).source := hBi_src hu_Bi
        rcases hu_Bi with ⟨yu, hyu_cb, hyu_eq⟩
        have hφu : φ i (Φ_norm (-u) z) = yu := by
          rw [← hyu_eq, (φ i).right_inv (hR_tgt i hyu_cb)]
        have hmax : φ i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ (CappedInterior U) :=
          mem_maximalAtlas_of_contMDiffOn (φ i) (hφ_sm i) (hφs_sm i)
        have hcurve_d := (hΦ_curve z).2 (-u) (Set.mem_univ _) (φ i) hmax hu_src
        have hneg_d : HasDerivAt (fun s => φ i (Φ_norm (-s) z))
            ((-1 : ℝ) • chartVec (φ i) X_norm.toFun (φ i (Φ_norm (-u) z))) u :=
          hcurve_d.scomp u (hasDerivAt_neg u)
        have hcv_eq : chartVec (φ i) X_norm.toFun (φ i (Φ_norm (-u) z)) =
            (X_a.lieDeriv g (Φ_norm (-u) z))⁻¹ • morseGradVec (lam i) 5 (φ i (Φ_norm (-u) z)) := by
          unfold chartVec
          rw [hφu, hyu_eq, hXn_col _ hu_W, map_smul, map_smul]
          have hXa_cv := hXa_morse i yu hyu_cb
          unfold chartVec at hXa_cv
          rw [← hyu_eq, hXa_cv]
        rw [hcv_eq] at hneg_d
        have hH_fd : HasFDerivAt (morseHyperbolicProd (lam i) 5)
            (fderiv ℝ (morseHyperbolicProd (lam i) 5) (φ i (Φ_norm (-u) z))) (φ i (Φ_norm (-u) z)) := by
          have h1 : ContDiff ℝ ∞ (negNormSq (lam i) 5) :=
            ContDiff.sum fun j _ => ((EuclideanSpace.proj (𝕜 := ℝ) j : Euc 5 →L[ℝ] ℝ).contDiff).pow 2
          have h2 : ContDiff ℝ ∞ (posNormSq (lam i) 5) :=
            ContDiff.sum fun j _ => ((EuclideanSpace.proj (𝕜 := ℝ) j : Euc 5 →L[ℝ] ℝ).contDiff).pow 2
          exact ((h1.mul h2).differentiable (by simp) _).hasFDerivAt
        have hcomp := hH_fd.comp_hasDerivAt u hneg_d
        have h0 : (fderiv ℝ (morseHyperbolicProd (lam i) 5) (φ i (Φ_norm (-u) z)))
            ((-1 : ℝ) • (X_a.lieDeriv g (Φ_norm (-u) z))⁻¹ • morseGradVec (lam i) 5 (φ i (Φ_norm (-u) z))) = 0 := by
          rw [map_smul, map_smul, fderiv_morseHyperbolicProd_morseGradVec, smul_zero, smul_zero]
        rw [h0] at hcomp
        exact hcomp
      have hH_eq : H_curve t_star = H_curve u₁ := by
        rcases eq_or_lt_of_le hu₁_Icc.2 with hEq | hlt
        · rw [hEq]
        · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope H_curve (fun _ => 0) hlt hH_cont hH_deriv0
          have hden : t_star - u₁ ≠ 0 := sub_ne_zero.mpr hlt.ne'
          have hnum : H_curve t_star - H_curve u₁ = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right hden
          linarith
      have hH_star_le : H_curve t_star ≤ (r_obs / 2) ^ 4 := by
        dsimp only [H_curve]
        have hφs : φ i (Φ_norm (-t_star) z) = y_star := by
          rw [← hy_star_eq, (φ i).right_inv (hR_tgt i
            (Metric.closedBall_subset_closedBall (by linarith [hrobs_R i, hrobs_pos]) hy_star_obs))]
        rw [hφs]
        exact hH_le_obs i y_star hy_star_obs
      linarith
  have hstar_W : Φ_norm (-t_star) z ∈ W :=
    hK_W _ hstar_cl (by rw [hg_star, hgz]; dsimp [T] at ht_star_Icc; linarith [ht_star_Icc.2])
      (by rw [hg_star, hgz]; linarith [ht_star_Icc.1]) (hnot_obs_of_not_cl _ hstar_not_cl)
  have hstar_open : Φ_norm (-t_star) z ∈ openWallWindow r_sm slabCut lo hi := by
    rcases eq_or_lt_of_le ht_star_Icc.1 with h0 | hpos
    · rw [← h0, neg_zero, hΦ0]; exact hz_win
    · have hlt_hi : r_sm (Φ_norm (-t_star) z).1 < slabCut hi := by
        have hle_hi : r_sm (Φ_norm (-t_star) z).1 ≤ slabCut hi := by
          cases lo with
          | none => exact hstar_cl
          | some _ => exact hstar_cl.2
        refine lt_of_le_of_ne hle_hi fun hEq => ?_
        have hwall_at : |r_sm (Φ_norm (-t_star) z).1 - slabCut hi| ≤ δ_wall hi := by
          rw [hEq, sub_self, abs_zero]; exact (hδ_pos hi).le
        have hd_neg : -X_norm.lieDeriv (r_sm ∘ Subtype.val) (Φ_norm (-t_star) z) < 0 :=
          neg_lt_zero.mpr (hwall_hi _ hstar_W hwall_at)
        have hslope := hasDerivAt_iff_tendsto_slope.mp (hderiv_neg (r_sm ∘ Subtype.val) hr_int t_star)
        have hev := hslope.eventually (Iio_mem_nhds hd_neg)
        rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨ε, hε_pos, hε⟩
        let u : ℝ := max 0 (t_star - ε / 2)
        have hu_lt : u < t_star := max_lt hpos (by linarith)
        have hu_ge0 : 0 ≤ u := le_max_left _ _
        have hu_dist : dist u t_star < ε := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt), neg_sub]
          have : t_star - ε / 2 ≤ u := le_max_right _ _
          linarith
        have hsl : slope (fun s => r_sm (Φ_norm (-s) z).1) t_star u < 0 :=
          hε ⟨Metric.mem_ball.mpr hu_dist, ne_of_lt hu_lt⟩
        rw [slope_def_field] at hsl
        have hu_hi : r_sm (Φ_norm (-u) z).1 < slabCut hi := by
          have h1 := (hbefore u ⟨hu_ge0, hu_lt⟩).1
          cases lo with
          | none => exact h1
          | some _ => exact h1.2
        have hpos_div : 0 < (r_sm (Φ_norm (-u) z).1 - r_sm (Φ_norm (-t_star) z).1) / (u - t_star) :=
          div_pos_of_neg_of_neg (by linarith) (sub_neg.mpr hu_lt)
        linarith
      cases lo with
      | none => exact hlt_hi
      | some l =>
        refine ⟨lt_of_le_of_ne hstar_cl.1 fun hEq => ?_, hlt_hi⟩
        have hwall_at : |r_sm (Φ_norm (-t_star) z).1 - slabCut l| ≤ δ_wall l := by
          rw [← hEq, sub_self, abs_zero]; exact (hδ_pos l).le
        have hd_pos : 0 < -X_norm.lieDeriv (r_sm ∘ Subtype.val) (Φ_norm (-t_star) z) :=
          neg_pos.mpr (hwall_lo l rfl _ hstar_W hwall_at)
        have hslope := hasDerivAt_iff_tendsto_slope.mp (hderiv_neg (r_sm ∘ Subtype.val) hr_int t_star)
        have hev := hslope.eventually (Ioi_mem_nhds hd_pos)
        rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨ε, hε_pos, hε⟩
        let u : ℝ := max 0 (t_star - ε / 2)
        have hu_lt : u < t_star := max_lt hpos (by linarith)
        have hu_ge0 : 0 ≤ u := le_max_left _ _
        have hu_dist : dist u t_star < ε := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt), neg_sub]
          have : t_star - ε / 2 ≤ u := le_max_right _ _
          linarith
        have hsl : 0 < slope (fun s => r_sm (Φ_norm (-s) z).1) t_star u :=
          hε ⟨Metric.mem_ball.mpr hu_dist, ne_of_lt hu_lt⟩
        rw [slope_def_field] at hsl
        have hu_lo : slabCut l < r_sm (Φ_norm (-u) z).1 := (hbefore u ⟨hu_ge0, hu_lt⟩).1.1
        have hneg_div : (r_sm (Φ_norm (-u) z).1 - r_sm (Φ_norm (-t_star) z).1) / (u - t_star) < 0 :=
          div_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hu_lt)
        linarith
  have ht_star_Good : t_star ∈ Good := by
    refine ⟨ht_star_Icc, fun u hu => ?_⟩
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · exact ⟨hstar_open, hg_star, hstar_not_cl⟩
    · exact hbefore u ⟨hu.1, hlt⟩
  have ht_star_eq_T : t_star = T := by
    refine le_antisymm ht_star_Icc.2 ?_
    by_contra hlt
    push Not at hlt
    have hopen_all : IsOpen (W ∩ openWallWindow r_sm slabCut lo hi ∩ Obs_clᶜ) :=
      (hW_open.inter hO_open).inter hObs_cl_closed.isOpen_compl
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
      (hflow_cont.continuousAt.eventually (hopen_all.mem_nhds ⟨⟨hstar_W, hstar_open⟩, hstar_not_cl⟩))
    let t_next : ℝ := min T (t_star + ε / 2)
    have ht_next_gt : t_star < t_next := lt_min hlt (by linarith)
    have ht_next_Good : t_next ∈ Good := by
      refine ⟨⟨le_trans ht_star_Icc.1 ht_next_gt.le, min_le_left _ _⟩, fun u hu => ?_⟩
      by_cases hu_le : u ≤ t_star
      · exact ht_star_Good.2 u ⟨hu.1, hu_le⟩
      · push Not at hu_le
        have hu_ball : u ∈ Metric.ball t_star ε := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
          have : t_next ≤ t_star + ε / 2 := min_le_right _ _
          linarith [hu.2]
        refine ⟨(hε_sub hu_ball).1.2, ?_, (hε_sub hu_ball).2⟩
        let h_aux : ℝ → ℝ := fun s => g (Φ_norm (-s) z) + s
        have hh_d : ∀ s ∈ Metric.ball t_star ε, HasDerivAt h_aux 0 s := fun s hs => by
          have hd := (hderiv_neg g hg s).add (hasDerivAt_id s)
          rw [hXn_g _ (hε_sub hs).1.1, neg_add_cancel] at hd
          exact hd
        have hconst := Convex.is_const_of_fderivWithin_eq_zero (convex_ball t_star ε)
          (fun s hs => (hh_d s hs).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [fderivWithin_of_isOpen Metric.isOpen_ball hs, (hh_d s hs).hasFDerivAt.fderiv]
            ext; simp)
          hu_ball (Metric.mem_ball_self hε_pos)
        dsimp only [h_aux] at hconst
        linarith [hg_star]
    exact not_lt_of_ge (le_csSup hGood_bdd ht_next_Good) ht_next_gt
  rw [ht_star_eq_T] at ht_star_Good
  intro τ hτ
  have hres := ht_star_Good.2 (-τ) ⟨by linarith [hτ.2], by dsimp [T]; linarith [hτ.1]⟩
  rw [neg_neg] at hres
  have hg_eq : g (Φ_norm τ z) = g z + τ := by linarith [hres.2.1]
  have hW_mem : Φ_norm τ z ∈ W :=
    hK_W _ (openWallWindow_subset_closed r_sm slabCut lo hi hres.1)
      (by rw [hg_eq, hgz]; linarith [hτ.1]) (by rw [hg_eq, hgz]; linarith [hτ.2])
      (hnot_obs_of_not_cl _ hres.2.2)
  exact ⟨hres.1, hg_eq, hW_mem⟩

/-- Parity condition certifying that `openWallWindow r_sm slabCut lo hi` is backward self-trapping
under any vector field satisfying `HasAlternatingWallSigns r_sm slabCut δ_wall s X`:
- `s = true` (descending): `Even hi` and every `lo = some l` is `Odd l`,
- `s = false` (ascending): `Odd hi` and every `lo = some l` is `Even l`. -/
def IsSelfTrappingParity (s : Bool) (lo : Option ℕ) (hi : ℕ) : Prop :=
  if s then Even hi ∧ ∀ l, lo = some l → Odd l
  else Odd hi ∧ ∀ l, lo = some l → Even l

lemma isSelfTrappingParity_descWindow (n : ℕ) :
    IsSelfTrappingParity true (descWindowLo n) (descWindowHi n) :=
  ⟨descWindowHi_even n, fun _ h => descWindowLo_odd h⟩

lemma isSelfTrappingParity_ascWindow (m : ℕ) :
    IsSelfTrappingParity false (ascWindowLo m) (ascWindowHi m) :=
  ⟨ascWindowHi_odd m, fun _ h => ascWindowLo_even h⟩

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- Extract strict backward self-trapping wall signs on open `W` for ANY vector field `X_norm`
positively collinear with `X` (`X_norm.toFun w = (X.lieDeriv g w)⁻¹ • X.toFun w`) from
`HasAlternatingWallSigns r_sm slabCut δ_wall s X` and `IsSelfTrappingParity s lo hi`. -/
private lemma selfTrapping_wall_signs_of_collinear
    {U : Set P} {r_sm : CappedCylinder U → ℝ} {slabCut δ_wall : ℕ → ℝ}
    {g : CappedInterior U → ℝ} {s : Bool} {lo : Option ℕ} {hi : ℕ}
    (hpar : IsSelfTrappingParity s lo hi)
    {X X_norm : SmoothVectorField 5 (CappedInterior U)}
    (hX_walls : HasAlternatingWallSigns r_sm slabCut δ_wall s X)
    {W : Set (CappedInterior U)}
    (hXn_col : ∀ w ∈ W, X_norm.toFun w = (X.lieDeriv g w)⁻¹ • X.toFun w)
    (hX_pos_W : ∀ w ∈ W, 0 < X.lieDeriv g w) :
    (∀ w ∈ W, |r_sm w.1 - slabCut hi| ≤ δ_wall hi →
      0 < X_norm.lieDeriv (r_sm ∘ Subtype.val) w) ∧
    (∀ l : ℕ, lo = some l → ∀ w ∈ W, |r_sm w.1 - slabCut l| ≤ δ_wall l →
      X_norm.lieDeriv (r_sm ∘ Subtype.val) w < 0) := by
  have hlie : ∀ w ∈ W, X_norm.lieDeriv (r_sm ∘ Subtype.val) w =
      (X.lieDeriv g w)⁻¹ * X.lieDeriv (r_sm ∘ Subtype.val) w := fun w hw => by
    change mfderivReal 5 (r_sm ∘ Subtype.val) w (X_norm.toFun w) = _
    rw [hXn_col w hw, map_smul, smul_eq_mul]; rfl
  constructor
  · intro w hw hwall
    rw [hlie w hw]
    have hinv : 0 < (X.lieDeriv g w)⁻¹ := inv_pos.mpr (hX_pos_W w hw)
    cases s
    · simp only [IsSelfTrappingParity, Bool.false_eq_true, ↓reduceIte] at hpar
      rcases hpar.1 with ⟨k, hk⟩; rw [hk] at hwall
      have h1 := hX_walls.2 k w hwall
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      exact mul_pos hinv h1
    · simp only [IsSelfTrappingParity, ↓reduceIte] at hpar
      rcases hpar.1 with ⟨k, hk⟩
      have h2k : hi = 2 * k := by omega
      rw [h2k] at hwall
      have h1 := hX_walls.1 k w hwall
      simp only [↓reduceIte] at h1
      exact mul_pos hinv h1
  · intro l hl w hw hwall
    rw [hlie w hw]
    have hinv : 0 < (X.lieDeriv g w)⁻¹ := inv_pos.mpr (hX_pos_W w hw)
    cases s
    · simp only [IsSelfTrappingParity, Bool.false_eq_true, ↓reduceIte] at hpar
      rcases hpar.2 l hl with ⟨k, hk⟩
      have h2k : l = 2 * k := by omega
      rw [h2k] at hwall
      have h1 := hX_walls.1 k w hwall
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      exact mul_neg_of_pos_of_neg hinv h1
    · simp only [IsSelfTrappingParity, ↓reduceIte] at hpar
      rcases hpar.2 l hl with ⟨k, hk⟩; rw [hk] at hwall
      have h1 := hX_walls.2 k w hwall
      simp only [↓reduceIte] at h1
      exact mul_neg_of_pos_of_neg hinv h1

/-- Helper: build a global `C^∞` diffeomorphism `CappedInterior U ≃ₜ CappedInterior U` from a
global `C^∞` flow `Φ` evaluated at time `t`. -/
private def flowTimeHomeo {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    (Φ : ℝ → M → M)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ_add : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦ_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc 5))) (𝓘(ℝ, Euc 5)) ∞ (Function.uncurry Φ))
    (t : ℝ) : M ≃ₜ M where
  toFun := Φ t
  invFun := Φ (-t)
  left_inv x := by rw [hΦ_add, neg_add_cancel, hΦ0]
  right_inv x := by rw [hΦ_add, add_neg_cancel, hΦ0]
  continuous_toFun := (hΦ_sm.comp (contMDiff_const.prodMk contMDiff_id)).continuous
  continuous_invFun := (hΦ_sm.comp (contMDiff_const.prodMk contMDiff_id)).continuous

private lemma flowTimeHomeo_contMDiff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x) (hΦ_add : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦ_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc 5))) (𝓘(ℝ, Euc 5)) ∞ (Function.uncurry Φ))
    (t : ℝ) :
    ContMDiff (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ (flowTimeHomeo Φ hΦ0 hΦ_add hΦ_sm t) ∧
    ContMDiff (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ (flowTimeHomeo Φ hΦ0 hΦ_add hΦ_sm t).symm :=
  ⟨hΦ_sm.comp (contMDiff_const.prodMk contMDiff_id),
   hΦ_sm.comp (contMDiff_const.prodMk contMDiff_id)⟩

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- **Single Regular-Band Self-Trapping Backward Transport**:
If `closedWallWindow lo hi ∩ [a_lo, b_hi]` contains ZERO critical points of `g`, constructs a
global `C^∞` diffeomorphism `Ψ : CappedInterior U ≃ₜ CappedInterior U` moving EVERY point in
`openWallWindow lo hi ∩ {g = b_hi}` cleanly to `openWallWindow lo hi ∩ {g = a_lo}`! -/
private theorem exists_wallTrapped_regular_band_backward_diffeo
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm) (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ_wall k)
    {F : CappedCylinder U → ℝ} {g : CappedInterior U → ℝ} {A_bot B_top : ℝ}
    (hF_cont : Continuous F)
    (hF_bot : ∀ x : P, F (cappedBottom U x) ≤ A_bot ∨ B_top ≤ F (cappedBottom U x))
    (hF_top : ∀ u : U, F (cappedTop U u) ≤ A_bot ∨ B_top ≤ F (cappedTop U u))
    (hFg : ∀ w : CappedInterior U, F w.1 = g w)
    (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {s : Bool} {lo : Option ℕ} {hi : ℕ} (hpar : IsSelfTrappingParity s lo hi)
    {X : SmoothVectorField 5 (CappedInterior U)}
    (hX_pos : ∀ w, 0 < X.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w)
    (hX_walls : HasAlternatingWallSigns r_sm slabCut δ_wall s X)
    {a_lo b_hi : ℝ} (hAbot : A_bot < a_lo) (hab : a_lo ≤ b_hi) (hBtop : b_hi < B_top)
    (hnocrit : ∀ w ∈ closedWallWindow r_sm slabCut lo hi, a_lo ≤ g w → g w ≤ b_hi → ¬ IsCriticalPt 5 g w) :
    ∃ Ψ : CappedInterior U ≃ₜ CappedInterior U,
      ContMDiff (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ Ψ ∧
      ContMDiff (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ Ψ.symm ∧
      ∀ z ∈ openWallWindow r_sm slabCut lo hi, g z = b_hi →
        Ψ z ∈ openWallWindow r_sm slabCut lo hi ∧ g (Ψ z) = a_lo := by
  let K_reg : Set (CappedInterior U) :=
    {w | w ∈ closedWallWindow r_sm slabCut lo hi ∧ a_lo ≤ g w ∧ g w ≤ b_hi}
  have hK_eq : K_reg = {w | w ∈ closedWallWindow r_sm slabCut lo hi ∧ a_lo ≤ F w.1 ∧ F w.1 ≤ b_hi} := by
    ext w; simp [K_reg, hFg]
  have hK_cpt : IsCompact K_reg := by
    rw [hK_eq]
    exact isCompact_closedWallWindow_height_slab hr_cont hr_prop hF_cont hF_bot hF_top lo hi hAbot hBtop
  let U_reg : Set (CappedInterior U) := {w | 0 < X.lieDeriv g w}
  have hU_open : IsOpen U_reg := isOpen_lt continuous_const (X.contMDiff_lieDeriv hg).continuous
  have hKU : K_reg ⊆ U_reg := fun w hw => (hX_pos w).mpr (hnocrit w hw.1 hw.2.1 hw.2.2)
  obtain ⟨X_norm, W, K_supp, Φ, hW_open, hKW, hWK, _, hKsupp_U, _, hXn_col, hXn_g,
    hΦ0, hΦ_add, _, hΦ_sm, _, hΦ_deriv⟩ :=
    exists_compact_normalized_collinear_flow_5d hg X hK_cpt hU_open hKU fun _ hw => hw
  obtain ⟨hwall_hi, hwall_lo⟩ := selfTrapping_wall_signs_of_collinear hpar hX_walls hXn_col
    fun w hw => hKsupp_U (hWK hw)
  let Ψ := flowTimeHomeo Φ hΦ0 hΦ_add hΦ_sm (a_lo - b_hi)
  obtain ⟨hΨ_sm, hΨs_sm⟩ := flowTimeHomeo_contMDiff Φ hΦ0 hΦ_add hΦ_sm (a_lo - b_hi)
  refine ⟨Ψ, hΨ_sm, hΨs_sm, fun z hz hgz => ?_⟩
  have htr := selfTrappingWindow_backward_avoiding hr_int hδ_pos hg hΦ0 hΦ_sm.continuous hΦ_deriv
    hW_open hXn_g hwall_hi hwall_lo (a_lo := a_lo) (b_hi := b_hi) (Obs := ∅)
    (fun w hw1 h1 h2 _ => hKW ⟨hw1, h1, h2⟩)
    hz hgz.le (by linarith) (by linarith) (fun _ _ => Set.notMem_empty _)
    (a_lo - b_hi) ⟨le_rfl, by linarith⟩
  exact ⟨htr.1, by change g (Φ (a_lo - b_hi) z) = a_lo; linarith [htr.2.1]⟩

set_option maxHeartbeats 1200000 in
omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- **Unconditional Single-Critical-Level Self-Trapping Crossing (`exists_wallTrapped_single_level_crossing`)**:
Crosses a single critical level `v ∈ (a_lo, b_hi)` containing finitely many critical points of fixed
index `lam` (with `lam = 5` OR `d + (4 - lam) < 4`) inside the self-trapping window
`openWallWindow r_sm slabCut lo hi`, producing a global `C^∞` diffeomorphism
`Ψ : CappedInterior U ≃ₜ CappedInterior U` and shrunk open neighborhoods `U'_β a ⊇ K_β a` such that
`Ψ ∘ β a` lands on `{g = a_lo}` STRICTLY INSIDE `openWallWindow r_sm slabCut lo hi`! -/
private theorem exists_wallTrapped_single_level_crossing
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm) (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1))
    (hδ_pos : ∀ k : ℕ, 0 < δ_wall k)
    (hδ_le : ∀ k : ℕ, δ_wall k ≤ 1 / 16)
    {F : CappedCylinder U → ℝ} {g : CappedInterior U → ℝ} {A_bot B_top : ℝ}
    (hF_cont : Continuous F)
    (hF_bot : ∀ x : P, F (cappedBottom U x) ≤ A_bot ∨ B_top ≤ F (cappedBottom U x))
    (hF_top : ∀ u : U, F (cappedTop U u) ≤ A_bot ∨ B_top ≤ F (cappedTop U u))
    (hFg : ∀ w : CappedInterior U, F w.1 = g w)
    (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {s : Bool} {lo : Option ℕ} {hi : ℕ} (hpar : IsSelfTrappingParity s lo hi)
    {X : SmoothVectorField 5 (CappedInterior U)}
    (hX_nn : ∀ w, 0 ≤ X.lieDeriv g w)
    (hX_pos : ∀ w, 0 < X.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w)
    (hX_walls : HasAlternatingWallSigns r_sm slabCut δ_wall s X)
    (hcrit_fin_ext : {w : CappedInterior U |
      IsCriticalPt 5 g w ∧ w ∈ closedWallWindow r_sm slabCut (expandLo lo) (hi + 1)}.Finite)
    (hcrit_no_wall : ∀ w : CappedInterior U, IsCriticalPt 5 g w →
      ∀ j : ℕ, δ_wall j < |r_sm w.1 - slabCut j|)
    {a_lo v b_hi : ℝ} (hAbot : A_bot < a_lo) (ha_v : a_lo < v) (hv_b : v < b_hi) (hBtop : b_hi < B_top)
    {d lam A : ℕ} (hlam5 : lam ≤ 5) (hdim_ok : lam = 5 ∨ d + (4 - lam) < 4)
    (hcrit_at_v : ∀ w ∈ closedWallWindow r_sm slabCut lo hi,
      a_lo ≤ g w → g w ≤ b_hi → IsCriticalPt 5 g w →
      g w = v ∧
      ∃ φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5),
        w ∈ φ.source ∧ φ w = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.target, g (φ.symm y) = g w + morseQuad lam 5 y)
    {β : Fin A → Euc d → CappedInterior U} {K_β U_β : Fin A → Set (Euc d)}
    (hK_cpt : ∀ a, IsCompact (K_β a)) (hU_open : ∀ a, IsOpen (U_β a)) (hKU : ∀ a, K_β a ⊆ U_β a)
    (hβ_sm : ∀ a, ContMDiffOn (𝓘(ℝ, Euc d)) (𝓘(ℝ, Euc 5)) ∞ (β a) (U_β a))
    (hβ_lvl : ∀ a, ∀ x ∈ U_β a, g (β a x) = b_hi)
    (hβ_win : ∀ a, ∀ x ∈ K_β a, β a x ∈ openWallWindow r_sm slabCut lo hi) :
    ∃ (Ψ : CappedInterior U ≃ₜ CappedInterior U) (U'_β : Fin A → Set (Euc d)),
      ContMDiff (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ Ψ ∧
      ContMDiff (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ Ψ.symm ∧
      (∀ a, IsOpen (U'_β a)) ∧
      (∀ a, K_β a ⊆ U'_β a) ∧
      (∀ a, U'_β a ⊆ U_β a) ∧
      (∀ a, ∀ x ∈ U'_β a, Ψ (β a x) ∈ openWallWindow r_sm slabCut lo hi ∧ g (Ψ (β a x)) = a_lo) := by
  classical
  have hslab_mono : StrictMono slabCut :=
    strictMono_nat_of_lt_succ fun k => by linarith [hslab_step k]
  have hO_open : IsOpen (openWallWindow r_sm slabCut lo hi) := by
    cases lo with
    | none => exact isOpen_lt hr_int.continuous continuous_const
    | some l =>
      exact (isOpen_lt continuous_const hr_int.continuous).inter
        (isOpen_lt hr_int.continuous continuous_const)
  have hcl_sub_ext : closedWallWindow r_sm slabCut lo hi ⊆
      closedWallWindow r_sm slabCut (expandLo lo) (hi + 1) := by
    intro w hw
    have hhi : slabCut hi ≤ slabCut (hi + 1) := (hslab_mono (Nat.lt_succ_self hi)).le
    cases lo with
    | none => exact le_trans hw hhi
    | some l =>
      cases l with
      | zero => exact le_trans hw.2 hhi
      | succ r => exact ⟨le_trans (hslab_mono (Nat.lt_succ_self r)).le hw.1, le_trans hw.2 hhi⟩
  -- Step 1: Enumerate all critical points in `closedWallWindow lo hi ∩ [a_lo, b_hi]` and adapt `X`!
  let Crit_v : Set (CappedInterior U) :=
    {w | IsCriticalPt 5 g w ∧ w ∈ closedWallWindow r_sm slabCut lo hi ∧ a_lo ≤ g w ∧ g w ≤ b_hi}
  have hCrit_v_fin : Crit_v.Finite :=
    hcrit_fin_ext.subset fun w hw => ⟨hw.1, hcl_sub_ext hw.2.1⟩
  let eqv := hCrit_v_fin.toFinset.equivFin
  let N : ℕ := hCrit_v_fin.toFinset.card
  let q : Fin N → CappedInterior U := fun i => (eqv.symm i).1
  have hq_mem : ∀ i : Fin N, q i ∈ Crit_v := fun i => hCrit_v_fin.mem_toFinset.mp (eqv.symm i).2
  have hq_inj : Function.Injective q := fun i₁ i₂ hEq =>
    eqv.symm.injective (Subtype.ext hEq)
  have hq_O : ∀ i : Fin N, q i ∈ openWallWindow r_sm slabCut lo hi := fun i => by
    have hcl := (hq_mem i).2.1
    have hnw := hcrit_no_wall (q i) (hq_mem i).1
    have hne_hi : r_sm (q i).1 ≠ slabCut hi := fun hEq => by
      have := hnw hi; rw [hEq, sub_self, abs_zero] at this; linarith [hδ_pos hi]
    cases lo with
    | none => exact lt_of_le_of_ne hcl hne_hi
    | some l =>
      have hne_l : r_sm (q i).1 ≠ slabCut l := fun hEq => by
        have := hnw l; rw [hEq, sub_self, abs_zero] at this; linarith [hδ_pos l]
      exact ⟨lt_of_le_of_ne hcl.1 hne_l.symm, lt_of_le_of_ne hcl.2 hne_hi⟩
  have hq_chart_ex : ∀ i : Fin N,
      ∃ φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5),
        q i ∈ φ.source ∧ φ (q i) = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.target, g (φ.symm y) = g (q i) + morseQuad lam 5 y :=
    fun i => (hcrit_at_v (q i) (hq_mem i).2.1 (hq_mem i).2.2.1 (hq_mem i).2.2.2 (hq_mem i).1).2
  have hq_lvl : ∀ i : Fin N, g (q i) = v :=
    fun i => (hcrit_at_v (q i) (hq_mem i).2.1 (hq_mem i).2.2.1 (hq_mem i).2.2.2 (hq_mem i).1).1
  choose φ hφ_src hφ_zero hφ_sm hφs_sm hquad using hq_chart_ex
  obtain ⟨X_a, R, hR_pos, hcbR, hBR_O, _, hXa_nn, hXa_pos, hXa_walls, hXa_morse⟩ :=
    exists_adapted_morse_vf_finite hr_int hslab_step hδ_le hg hX_nn hX_pos hX_walls hO_open
      hq_inj hq_O (fun i => hcrit_no_wall (q i) (hq_mem i).1) hφ_src hφ_zero hφ_sm hφs_sm hquad
  let R_ball : Fin N → ℝ := fun i => R i / 2
  have hRball_pos : ∀ i, 0 < R_ball i := fun i => half_pos (hR_pos i)
  have hRball_tgt : ∀ i, Metric.closedBall (0 : Euc 5) (R_ball i) ⊆ (φ i).target := fun i =>
    (Metric.closedBall_subset_closedBall (by dsimp [R_ball]; linarith [hR_pos i])).trans (hcbR i)
  have hRball_O : ∀ i, (φ i).symm '' Metric.closedBall (0 : Euc 5) (R_ball i) ⊆ openWallWindow r_sm slabCut lo hi :=
    fun i => (Set.image_mono (Metric.closedBall_subset_closedBall (by dsimp [R_ball]; linarith [hR_pos i]))).trans (hBR_O i)
  -- Step 2: Choose `ε' > 0` below `(v - a_lo)/4`, `(b_hi - v)/4`, `(R_ball i)^2/8`, and above-`v` critical gaps in `ext`!
  let Above_v : Finset (CappedInterior U) := hcrit_fin_ext.toFinset.filter (fun w => v < g w)
  have hε_gap_ext : ∃ δ₁ > 0, ∀ w ∈ Above_v, v + 3 * δ₁ ≤ g w := by
    by_cases hne : Above_v.Nonempty
    · obtain ⟨w₀, hw₀, hw₀_min⟩ := Above_v.exists_min_image g hne
      have hv_lt : v < g w₀ := (Finset.mem_filter.mp hw₀).2
      refine ⟨(g w₀ - v) / 4, by linarith, fun w hw => ?_⟩
      linarith [hw₀_min w hw]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun w hw => by rw [hne] at hw; exact (Finset.notMem_empty w hw).elim⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁_gap⟩ := hε_gap_ext
  have hε_R : ∃ δ₂ > 0, ∀ i : Fin N, δ₂ < (R_ball i) ^ 2 / 4 := by
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · exact ⟨1, zero_lt_one, fun i => absurd i.2 (by omega)⟩
    · have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
      let mR : ℝ := (Finset.univ : Finset (Fin N)).inf' hne fun i => (R_ball i) ^ 2 / 8
      have hmR_pos : 0 < mR := (Finset.lt_inf'_iff hne).mpr fun i _ => by
        have := hRball_pos i; positivity
      refine ⟨mR, hmR_pos, fun i => ?_⟩
      have hle : mR ≤ (R_ball i) ^ 2 / 8 := Finset.inf'_le (fun j => (R_ball j) ^ 2 / 8) (Finset.mem_univ i)
      have := sq_pos_of_pos (hRball_pos i)
      linarith
  obtain ⟨δ₂, hδ₂_pos, hδ₂_R⟩ := hε_R
  let ε' : ℝ := min (min ((v - a_lo) / 4) ((b_hi - v) / 4)) (min δ₁ δ₂)
  have hε'_pos : 0 < ε' := lt_min (lt_min (by linarith) (by linarith)) (lt_min hδ₁_pos hδ₂_pos)
  have hε'_a : v - ε' > a_lo := by
    have : ε' ≤ (v - a_lo) / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hε'_b : v + 5 * ε' / 2 < b_hi := by
    have : ε' ≤ (b_hi - v) / 4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hε'_R : ∀ i : Fin N, ε' < (R_ball i) ^ 2 / 4 := fun i =>
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (hδ₂_R i)
  have hnocrit_mid_ext : ∀ w ∈ closedWallWindow r_sm slabCut (expandLo lo) (hi + 1),
      v + ε' / 2 ≤ g w → g w ≤ v + 5 * ε' / 2 → ¬ IsCriticalPt 5 g w := by
    intro w hw hlo hhi hcrit
    have hw_ab : w ∈ Above_v :=
      Finset.mem_filter.mpr ⟨hcrit_fin_ext.mem_toFinset.mpr ⟨hcrit, hw⟩, by linarith⟩
    have hgap := hδ₁_gap w hw_ab
    have hle1 : ε' ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hnocrit_top : ∀ w ∈ closedWallWindow r_sm slabCut lo hi,
      v + 2 * ε' ≤ g w → g w ≤ b_hi → ¬ IsCriticalPt 5 g w := fun w hw hlo hhi hcrit => by
    have hgv := (hcrit_at_v w hw (by linarith) hhi hcrit).1
    linarith
  have hnocrit_bot : ∀ w ∈ closedWallWindow r_sm slabCut lo hi,
      a_lo ≤ g w → g w ≤ v - ε' → ¬ IsCriticalPt 5 g w := fun w hw hlo hhi hcrit => by
    have hgv := (hcrit_at_v w hw hlo (by linarith) hcrit).1
    linarith
  -- Step 3: Top regular band `[v + 2 * ε', b_hi]`!
  obtain ⟨Ψ_top, hΨtop_sm, hΨtops_sm, hΨtop_prop⟩ :=
    exists_wallTrapped_regular_band_backward_diffeo hr_cont hr_prop hr_int hδ_pos hF_cont hF_bot hF_top
      hFg hg hpar hXa_pos hXa_walls (by linarith) (by linarith) hBtop hnocrit_top
  let U₁ : Fin A → Set (Euc d) := fun a => U_β a ∩ β a ⁻¹' openWallWindow r_sm slabCut lo hi
  have hU₁_open : ∀ a, IsOpen (U₁ a) := fun a =>
    (hβ_sm a).continuousOn.isOpen_inter_preimage (hU_open a) hO_open
  have hKU₁ : ∀ a, K_β a ⊆ U₁ a := fun a x hx => ⟨hKU a hx, hβ_win a x hx⟩
  let β₁ : Fin A → Euc d → CappedInterior U := fun a => Ψ_top ∘ β a
  have hβ₁_sm : ∀ a, ContMDiffOn (𝓘(ℝ, Euc d)) (𝓘(ℝ, Euc 5)) ∞ (β₁ a) (U₁ a) := fun a =>
    hΨtop_sm.comp_contMDiffOn ((hβ_sm a).mono Set.inter_subset_left)
  have hβ₁_prop : ∀ a, ∀ x ∈ U₁ a, β₁ a x ∈ openWallWindow r_sm slabCut lo hi ∧ g (β₁ a x) = v + 2 * ε' :=
    fun a x hx => hΨtop_prop (β a x) hx.2 (hβ_lvl a x hx.1)
  -- Step 4: Separation band `[v + ε', v + 2 * ε']` producing `Ψ_mid` separating `β₁` from all ascending spheres!
  let K_mid : Set (CappedInterior U) :=
    {w | w ∈ closedWallWindow r_sm slabCut (expandLo lo) (hi + 1) ∧ v + ε' / 2 ≤ g w ∧ g w ≤ v + 5 * ε' / 2}
  have hKmid_cpt : IsCompact K_mid := by
    have hEq : K_mid = {w | w ∈ closedWallWindow r_sm slabCut (expandLo lo) (hi + 1) ∧
        v + ε' / 2 ≤ F w.1 ∧ F w.1 ≤ v + 5 * ε' / 2} := by ext w; simp [K_mid, hFg]
    rw [hEq]
    exact isCompact_closedWallWindow_height_slab hr_cont hr_prop hF_cont hF_bot hF_top
      (expandLo lo) (hi + 1) (by linarith) (by linarith)
  let U_reg : Set (CappedInterior U) := {w | 0 < X_a.lieDeriv g w}
  have hUreg_open : IsOpen U_reg := isOpen_lt continuous_const (X_a.contMDiff_lieDeriv hg).continuous
  have hKmid_U : K_mid ⊆ U_reg := fun w hw => (hXa_pos w).mpr (hnocrit_mid_ext w hw.1 hw.2.1 hw.2.2)
  obtain ⟨X₀, W₀, K₀, Φ₀, hW₀_open, hKmid_W₀, hW₀K₀, hK₀_cpt, hK₀_U, hX₀_van, hX₀_col, hX₀_g,
    hΦ₀0, hΦ₀_add, _, hΦ₀_sm, hΦ₀_curve, hΦ₀_deriv⟩ :=
    exists_compact_normalized_collinear_flow_5d hg X_a hKmid_cpt hUreg_open hKmid_U fun _ hw => hw
  obtain ⟨hwall0_hi, hwall0_lo⟩ := selfTrapping_wall_signs_of_collinear hpar hXa_walls hX₀_col
    fun w hw => hK₀_U (hW₀K₀ hw)
  have hsep_ex : ∃ Ψ_mid : CappedInterior U ≃ₜ CappedInterior U,
      ContMDiff (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ Ψ_mid ∧
      ContMDiff (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ Ψ_mid.symm ∧
      (∀ z ∈ openWallWindow r_sm slabCut lo hi, g z = v + 2 * ε' →
        Ψ_mid z ∈ openWallWindow r_sm slabCut lo hi ∧ g (Ψ_mid z) = v + ε') ∧
      (∀ a : Fin A, ∀ x ∈ K_β a, ∀ i : Fin N,
        Ψ_mid (β₁ a x) ∈ (φ i).symm '' Metric.closedBall (0 : Euc 5) (R_ball i) →
        0 < morseHyperbolicProd lam 5 (φ i (Ψ_mid (β₁ a x)))) := by
    by_cases hlam5_eq : lam = 5
    · -- Case `lam = 5`: no point in `(φ i).symm '' closedBall 0 (R_ball i)` has `g = v + ε'`!
      subst hlam5_eq
      let Ψ_mid := flowTimeHomeo Φ₀ hΦ₀0 hΦ₀_add hΦ₀_sm (-ε')
      obtain ⟨hΨm_sm, hΨms_sm⟩ := flowTimeHomeo_contMDiff Φ₀ hΦ₀0 hΦ₀_add hΦ₀_sm (-ε')
      have hΨm_tr : ∀ z ∈ openWallWindow r_sm slabCut lo hi, g z = v + 2 * ε' →
          Ψ_mid z ∈ openWallWindow r_sm slabCut lo hi ∧ g (Ψ_mid z) = v + ε' := fun z hz hgz => by
        have htr := selfTrappingWindow_backward_avoiding hr_int hδ_pos hg hΦ₀0 hΦ₀_sm.continuous hΦ₀_deriv
          hW₀_open hX₀_g hwall0_hi hwall0_lo (a_lo := v + ε' / 2) (b_hi := v + 5 * ε' / 2) (Obs := ∅)
          (fun w hw1 h1 h2 _ => hKmid_W₀ ⟨hcl_sub_ext hw1, by linarith, by linarith⟩)
          hz (by linarith) (by linarith) (by linarith)
          (fun _ _ => Set.notMem_empty _) (-ε') ⟨le_rfl, by linarith⟩
        exact ⟨htr.1, by change g (Φ₀ (-ε') z) = v + ε'; linarith [htr.2.1]⟩
      refine ⟨Ψ_mid, hΨm_sm, hΨms_sm, hΨm_tr, fun a x hx i hmem => ?_⟩
      exfalso
      rcases hmem with ⟨y, hy_cb, hy_eq⟩
      have hgv := (hΨm_tr (β₁ a x) (hβ₁_prop a x (hKU₁ a hx)).1 (hβ₁_prop a x (hKU₁ a hx)).2).2
      rw [← hy_eq, hquad i y (hRball_tgt i hy_cb), hq_lvl i, morseQuad_eq_pos_sub_neg] at hgv
      have hpos0 : posNormSq 5 5 y = 0 := Finset.sum_eq_zero fun j hj => by
        have := (Finset.mem_filter.mp hj).2; omega
      have hneg_nn : 0 ≤ negNormSq 5 5 y := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    · -- Case `lam ≤ 4`, `d + (4 - lam) < 4`: call `exists_wall_preserving_separating_flow_5d`!
      have hdim_lt : d + (4 - lam) < 4 := hdim_ok.resolve_left hlam5_eq
      have hlam4 : lam ≤ 4 := by omega
      have hdim_asc : (4 - lam) + 1 = 5 - lam := by omega
      let castPos : Euc ((4 - lam) + 1) ≃L[ℝ] Euc (5 - lam) := eucCongr hdim_asc
      have hcast_norm : ∀ y : Euc ((4 - lam) + 1), ‖castPos y‖ = ‖y‖ := fun y => by
        have hsq : ‖castPos y‖ ^ 2 = ‖y‖ ^ 2 := by
          rw [norm_sq_euc_eq_sum_sq, norm_sq_euc_eq_sum_sq]
          refine Finset.sum_bij (fun i _ => i.cast hdim_asc.symm)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ => ⟨j.cast hdim_asc, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        nlinarith [norm_nonneg (castPos y), norm_nonneg y]
      let eqvAsc := Fintype.equivFin (Fin N × Fin 2)
      let M_asc : ℕ := Fintype.card (Fin N × Fin 2)
      let r_ε : ℝ := Real.sqrt ε'
      have hrε_pos : 0 < r_ε := Real.sqrt_pos.mpr hε'_pos
      have hrε_lt_R : ∀ i : Fin N, r_ε < R_ball i := fun i => by
        have h1 : r_ε ^ 2 = ε' := Real.sq_sqrt hε'_pos.le
        have h2 := hε'_R i
        nlinarith [hRball_pos i]
      let stFn : Fin 2 → Euc (4 - lam) → Euc ((4 - lam) + 1) := fun b =>
        if b.1 = 0 then stereoChartPlus (4 - lam) r_ε else stereoChartMinus (4 - lam) r_ε
      let α_asc : Fin M_asc → Euc (4 - lam) → CappedInterior U := fun idx u =>
        let p := eqvAsc.symm idx
        (φ p.1).symm (posEucEmb lam (castPos (stFn p.2 u)))
      have hα_cb : ∀ (idx : Fin M_asc) (u : Euc (4 - lam)),
          posEucEmb lam (castPos (stFn (eqvAsc.symm idx).2 u)) ∈
            Metric.closedBall (0 : Euc 5) (R_ball (eqvAsc.symm idx).1) := fun idx u => by
        rw [Metric.mem_closedBall, dist_zero_right, posEucEmb_norm hlam5, hcast_norm]
        have hnorm : ‖stFn (eqvAsc.symm idx).2 u‖ = r_ε := by
          dsimp only [stFn]; split_ifs
          · exact norm_stereographicSphereEmb (4 - lam) hrε_pos u
          · rw [stereoChartMinus, norm_neg]; exact norm_stereographicSphereEmb (4 - lam) hrε_pos u
        rw [hnorm]; exact (hrε_lt_R _).le
      have hα_sm : ∀ idx : Fin M_asc, ContMDiffOn (𝓘(ℝ, Euc (4 - lam))) (𝓘(ℝ, Euc 5)) ∞ (α_asc idx) Set.univ := fun idx => by
        have hst : ContDiff ℝ ∞ (stFn (eqvAsc.symm idx).2) := by
          dsimp only [stFn]; split_ifs
          · exact contDiff_stereographicSphereEmb (4 - lam) r_ε
          · exact contDiff_stereoChartMinus (4 - lam) r_ε
        have hcomp : ContMDiff (𝓘(ℝ, Euc (4 - lam))) (𝓘(ℝ, Euc 5)) ∞
            (fun u => posEucEmb lam (castPos (stFn (eqvAsc.symm idx).2 u))) :=
          ((posEucEmb lam).contDiff.comp (castPos.contDiff.comp hst)).contMDiff
        exact ((hφs_sm (eqvAsc.symm idx).1).comp_contMDiff hcomp fun u =>
          hRball_tgt _ (hα_cb idx u)).contMDiffOn
      have hα_lvl : ∀ idx : Fin M_asc, ∀ u ∈ (Set.univ : Set (Euc (4 - lam))), g (α_asc idx u) = v + ε' := fun idx u _ => by
        dsimp only [α_asc]
        rw [hquad _ _ (hRball_tgt _ (hα_cb idx u)), hq_lvl _, morseQuad_posEucEmb hlam5, hcast_norm]
        have hnorm : ‖stFn (eqvAsc.symm idx).2 u‖ = r_ε := by
          dsimp only [stFn]; split_ifs
          · exact norm_stereographicSphereEmb (4 - lam) hrε_pos u
          · rw [stereoChartMinus, norm_neg]; exact norm_stereographicSphereEmb (4 - lam) hrε_pos u
        rw [hnorm, Real.sq_sqrt hε'_pos.le]
      have hα_O : ∀ idx : Fin M_asc, ∀ u ∈ Metric.closedBall (0 : Euc (4 - lam)) 1,
          α_asc idx u ∈ openWallWindow r_sm slabCut lo hi := fun idx u _ =>
        hRball_O _ ⟨_, hα_cb idx u, rfl⟩
      have hβ₁_O1 : ∀ a : Fin A, ∀ x ∈ K_β a,
          Φ₀ (((v + ε') + (v + 2 * ε')) / 2 - (v + 2 * ε')) (β₁ a x) ∈ openWallWindow r_sm slabCut lo hi ∧
          β₁ a x ∈ openWallWindow r_sm slabCut lo hi := fun a x hx => by
        have h1 := hβ₁_prop a x (hKU₁ a hx)
        have htr := selfTrappingWindow_backward_avoiding hr_int hδ_pos hg hΦ₀0 hΦ₀_sm.continuous hΦ₀_deriv
          hW₀_open hX₀_g hwall0_hi hwall0_lo (Obs := ∅)
          (fun w hw1 hlo hhi _ => hKmid_W₀ ⟨hcl_sub_ext hw1, by linarith, by linarith⟩)
          h1.1 (by linarith : g (β₁ a x) ≤ v + 5 * ε' / 2)
          (by linarith : ((v + ε') + (v + 2 * ε')) / 2 - (v + 2 * ε') ≤ 0)
          (by linarith : v + ε' / 2 ≤ g (β₁ a x) + (((v + ε') + (v + 2 * ε')) / 2 - (v + 2 * ε')))
          (fun _ _ => Set.notMem_empty _)
          (((v + ε') + (v + 2 * ε')) / 2 - (v + 2 * ε')) ⟨le_rfl, by linarith⟩
        exact ⟨htr.1, h1.1⟩
      obtain ⟨Y_tot, _, Φ_sep, _, _, _, _, _, _, _, hY_g, hXnew_walls,
        hΦs0, hΦs_add, hΦs_sm, _, hΦs_deriv, hsep_disj⟩ :=
        exists_wall_preserving_separating_flow_5d hr_int hslab_step hδ_pos hδ_le
          (s := s) (lo3 := lo) (hi3 := hi) (show (4 - lam) + d < 4 by omega) hg hXa_walls
          hK₀_cpt hX₀_van hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve hΦ₀_deriv
          (a := v + ε' / 2) (c₁ := v + ε') (c₂ := v + 2 * ε') (b := v + 5 * ε' / 2)
          (by linarith) (by linarith) (by linarith)
          hW₀_open hKmid_W₀ hX₀_col (fun w hw => hK₀_U (hW₀K₀ hw))
          (α := α_asc) (KA := fun _ => Metric.closedBall 0 1) (UA := fun _ => Set.univ)
          (fun _ => isCompact_closedBall _ _) (fun _ => Set.subset_univ _)
          hα_sm hα_lvl hα_O
          (β := β₁) (KB := K_β) (UB := U₁)
          hK_cpt hU₁_open hKU₁ hβ₁_sm (fun a x hx => (hβ₁_prop a x hx).2) hβ₁_O1
      let X_sep := X₀.add Y_tot
      let X_new := X_a.add (Y_tot.smul (X_a.lieDeriv g) (X_a.contMDiff_lieDeriv hg))
      have hXnew_g : ∀ w, X_new.lieDeriv g w = X_a.lieDeriv g w := fun w => by
        dsimp only [X_new]
        rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul, hY_g w, mul_zero, add_zero]
      have hXsep_col : ∀ w ∈ W₀, X_sep.toFun w = (X_new.lieDeriv g w)⁻¹ • X_new.toFun w := fun w hw => by
        rw [hXnew_g w]
        have hpos : X_a.lieDeriv g w ≠ 0 := (hK₀_U (hW₀K₀ hw)).ne'
        change X₀.toFun w + Y_tot.toFun w = (X_a.lieDeriv g w)⁻¹ • (X_a.toFun w + (X_a.lieDeriv g w) • Y_tot.toFun w)
        rw [smul_add, smul_smul, inv_mul_cancel₀ hpos, one_smul, hX₀_col w hw]
      have hXsep_g : ∀ w ∈ W₀, X_sep.lieDeriv g w = 1 := fun w hw => by
        dsimp only [X_sep]; rw [SmoothVectorField.lieDeriv_add, hX₀_g w hw, hY_g w, add_zero]
      obtain ⟨hws_hi, hws_lo⟩ := selfTrapping_wall_signs_of_collinear hpar hXnew_walls hXsep_col
        fun w hw => by rw [hXnew_g w]; exact hK₀_U (hW₀K₀ hw)
      let Ψ_mid := flowTimeHomeo Φ_sep hΦs0 hΦs_add hΦs_sm (-ε')
      obtain ⟨hΨm_sm, hΨms_sm⟩ := flowTimeHomeo_contMDiff Φ_sep hΦs0 hΦs_add hΦs_sm (-ε')
      have hΨm_tr : ∀ z ∈ openWallWindow r_sm slabCut lo hi, g z = v + 2 * ε' →
          Ψ_mid z ∈ openWallWindow r_sm slabCut lo hi ∧ g (Ψ_mid z) = v + ε' := fun z hz hgz => by
        have htr := selfTrappingWindow_backward_avoiding hr_int hδ_pos hg hΦs0 hΦs_sm.continuous hΦs_deriv
          hW₀_open hXsep_g hws_hi hws_lo (a_lo := v + ε' / 2) (b_hi := v + 5 * ε' / 2) (Obs := ∅)
          (fun w hw1 h1 h2 _ => hKmid_W₀ ⟨hcl_sub_ext hw1, by linarith, by linarith⟩)
          hz (by linarith) (by linarith) (by linarith)
          (fun _ _ => Set.notMem_empty _) (-ε') ⟨le_rfl, by linarith⟩
        exact ⟨htr.1, by change g (Φ_sep (-ε') z) = v + ε'; linarith [htr.2.1]⟩
      refine ⟨Ψ_mid, hΨm_sm, hΨms_sm, hΨm_tr, fun a x hx i hmem => ?_⟩
      rcases hmem with ⟨y, hy_cb, hy_eq⟩
      have hφ_eq : φ i (Ψ_mid (β₁ a x)) = y := by rw [← hy_eq, (φ i).right_inv (hRball_tgt i hy_cb)]
      rw [hφ_eq]
      have hgv := (hΨm_tr (β₁ a x) (hβ₁_prop a x (hKU₁ a hx)).1 (hβ₁_prop a x (hKU₁ a hx)).2).2
      rw [← hy_eq, hquad i y (hRball_tgt i hy_cb), hq_lvl i, morseQuad_eq_pos_sub_neg] at hgv
      have hneg_nn : 0 ≤ negNormSq lam 5 y := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hpos_ge : ε' ≤ posNormSq lam 5 y := by linarith
      have hneg_pos : 0 < negNormSq lam 5 y := by
        refine lt_of_le_of_ne hneg_nn fun hneg0 => ?_
        -- If `negNormSq lam 5 y = 0`, then `y` lies on the exact ascending sphere `posEucEmb lam '' sphere 0 r_ε`,
        -- contradicting `hsep_disj`!
        have hy_neg0 : ∀ j : Fin 5, j.1 < lam → y j = 0 := fun j hj => by
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hneg0.symm
            j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
          exact sq_eq_zero_iff.mp h0
        let v_pos : Euc (5 - lam) := WithLp.toLp 2 fun j : Fin (5 - lam) => y ⟨lam + j.1, by omega⟩
        have hy_pos_eq : posEucEmb lam v_pos = y := by
          ext j
          by_cases hj : lam ≤ j.1
          · have hidx : (⟨lam + (j.1 - lam), by omega⟩ : Fin 5) = j := Fin.ext (by dsimp; omega)
            change (if h : lam ≤ j.1 then v_pos ⟨j.1 - lam, by omega⟩ else 0) = y j
            simp only [hj, ↓reduceDIte, v_pos, hidx]
          · have hlt : j.1 < lam := not_le.mp hj
            change (if h : lam ≤ j.1 then v_pos ⟨j.1 - lam, by omega⟩ else 0) = y j
            simp only [hj, ↓reduceDIte]
            exact (hy_neg0 j hlt).symm
        have hv_norm : ‖castPos.symm v_pos‖ = r_ε := by
          have hsq : ‖castPos.symm v_pos‖ ^ 2 = ε' := by
            have h1 := hcast_norm (castPos.symm v_pos)
            rw [castPos.apply_symm_apply] at h1
            have h2 := posEucEmb_norm hlam5 v_pos
            rw [hy_pos_eq] at h2
            have hsum := negNormSq_add_posNormSq lam 5 y
            rw [← hneg0, zero_add] at hsum
            have hp_eq : posNormSq lam 5 y = ε' := by linarith
            rw [← h1, ← h2, ← hsum, hp_eq]
          have : r_ε ^ 2 = ε' := Real.sq_sqrt hε'_pos.le
          nlinarith [norm_nonneg (castPos.symm v_pos), hrε_pos]
        have hmem_sph : castPos.symm v_pos ∈ Metric.sphere (0 : Euc ((4 - lam) + 1)) r_ε := by
          rw [Metric.mem_sphere, dist_zero_right]; exact hv_norm
        rw [sphere_eq_union_stereoCharts (4 - lam) hrε_pos] at hmem_sph
        have hex_u : ∃ (b : Fin 2) (u : Euc (4 - lam)), u ∈ Metric.closedBall 0 1 ∧
            stFn b u = castPos.symm v_pos := by
          rcases hmem_sph with ⟨u, hu, heq⟩ | ⟨u, hu, heq⟩
          · exact ⟨⟨0, by omega⟩, u, hu, by simpa [stFn] using heq⟩
          · exact ⟨⟨1, by omega⟩, u, hu, by simpa [stFn] using heq⟩
        obtain ⟨b, u, hu, hst_eq⟩ := hex_u
        let idx : Fin M_asc := eqvAsc (i, b)
        have hα_eq : α_asc idx u = Ψ_mid (β₁ a x) := by
          dsimp only [α_asc, idx]
          rw [eqvAsc.symm_apply_apply, hst_eq, castPos.apply_symm_apply, hy_pos_eq, hy_eq]
        have hhit : Φ_sep ((v + 2 * ε') - (v + ε')) (α_asc idx u) = β₁ a x := by
          rw [hα_eq]
          have hsub : (v + 2 * ε') - (v + ε') = ε' := by ring
          rw [hsub]
          change Φ_sep ε' (Φ_sep (-ε') (β₁ a x)) = β₁ a x
          rw [hΦs_add, add_neg_cancel, hΦs0]
        exact Set.disjoint_left.mp hsep_disj
          ⟨α_asc idx u, Set.mem_iUnion.mpr ⟨idx, u, hu, rfl⟩, hhit⟩
          (Set.mem_iUnion.mpr ⟨a, x, hx, rfl⟩)
      unfold morseHyperbolicProd
      exact mul_pos hneg_pos (by linarith)
  obtain ⟨Ψ_mid, hΨm_sm, hΨms_sm, hΨm_tr, hΨm_Hpos⟩ := hsep_ex
  -- Step 5: Compute uniform `c_H > 0` and cross `[v - ε', v + ε']` via `selfTrappingWindow_backward_hyperbolic_crossing`!
  let β₂ : Fin A → Euc d → CappedInterior U := fun a => Ψ_mid ∘ β₁ a
  let C_tot : Set (CappedInterior U) := ⋃ a : Fin A, β₂ a '' K_β a
  have hCtot_cpt : IsCompact C_tot := isCompact_iUnion fun a =>
    (hK_cpt a).image_of_continuousOn
      ((hΨm_sm.comp_contMDiffOn (hβ₁_sm a)).continuousOn.mono (hKU₁ a))
  have hcH_i_ex : ∀ i : Fin N, ∃ c_i > 0, c_i ≤ (3 * (R_ball i) ^ 2 / 8) ^ 2 ∧
      ∀ w ∈ C_tot, w ∈ (φ i).symm '' Metric.closedBall (0 : Euc 5) (R_ball i) →
        c_i ≤ morseHyperbolicProd lam 5 (φ i w) := by
    intro i
    let B_i : Set (CappedInterior U) := (φ i).symm '' Metric.closedBall (0 : Euc 5) (R_ball i)
    have hBi_cpt : IsCompact B_i :=
      (isCompact_closedBall (0 : Euc 5) (R_ball i)).image_of_continuousOn
        ((φ i).continuousOn_symm.mono (hRball_tgt i))
    let S_i : Set (CappedInterior U) := C_tot ∩ B_i
    have hSi_cpt : IsCompact S_i := hCtot_cpt.inter_right hBi_cpt.isClosed
    have hbd_pos : 0 < (3 * (R_ball i) ^ 2 / 8) ^ 2 := by
      have := hRball_pos i; positivity
    rcases S_i.eq_empty_or_nonempty with hSe | hSne
    · refine ⟨(3 * (R_ball i) ^ 2 / 8) ^ 2, hbd_pos, le_rfl, fun w hwC hwB => ?_⟩
      have hmem : w ∈ S_i := ⟨hwC, hwB⟩
      rw [hSe] at hmem; exact hmem.elim
    · have hH_cd : ContDiff ℝ ∞ (morseHyperbolicProd lam 5) := by
        have h1 : ContDiff ℝ ∞ (negNormSq lam 5) :=
          ContDiff.sum fun j _ => ((EuclideanSpace.proj (𝕜 := ℝ) j : Euc 5 →L[ℝ] ℝ).contDiff).pow 2
        have h2 : ContDiff ℝ ∞ (posNormSq lam 5) :=
          ContDiff.sum fun j _ => ((EuclideanSpace.proj (𝕜 := ℝ) j : Euc 5 →L[ℝ] ℝ).contDiff).pow 2
        exact h1.mul h2
      have hSi_src : S_i ⊆ (φ i).source := fun w hw => by
        rcases hw.2 with ⟨y, hy, rfl⟩; exact (φ i).map_target (hRball_tgt i hy)
      have hcont : ContinuousOn (fun w => morseHyperbolicProd lam 5 (φ i w)) S_i :=
        hH_cd.continuous.comp_continuousOn ((φ i).continuousOn.mono hSi_src)
      obtain ⟨w₀, hw₀, hmin⟩ := hSi_cpt.exists_isMinOn hSne hcont
      rcases Set.mem_iUnion.mp hw₀.1 with ⟨a₀, x₀, hx₀, hw₀_eq⟩
      have hpos₀ : 0 < morseHyperbolicProd lam 5 (φ i w₀) := by
        rw [← hw₀_eq]
        exact hΨm_Hpos a₀ x₀ hx₀ i (by change β₂ a₀ x₀ ∈ _; rw [hw₀_eq]; exact hw₀.2)
      refine ⟨min ((3 * (R_ball i) ^ 2 / 8) ^ 2) (morseHyperbolicProd lam 5 (φ i w₀)),
        lt_min hbd_pos hpos₀, min_le_left _ _, fun w hwC hwB => ?_⟩
      exact (min_le_right _ _).trans (hmin ⟨hwC, hwB⟩)
  choose c_i hci_pos hci_bd hci_le using hcH_i_ex
  have hcH_ex : ∃ c_H > 0, (∀ i : Fin N, c_H ≤ (3 * (R_ball i) ^ 2 / 8) ^ 2) ∧
      (∀ i : Fin N, ∀ w ∈ C_tot, w ∈ (φ i).symm '' Metric.closedBall (0 : Euc 5) (R_ball i) →
        c_H ≤ morseHyperbolicProd lam 5 (φ i w)) := by
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · exact ⟨1, zero_lt_one, fun i => absurd i.2 (by omega), fun i => absurd i.2 (by omega)⟩
    · have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
      let c_H := (Finset.univ : Finset (Fin N)).inf' hne c_i
      have hcH_p : 0 < c_H := (Finset.lt_inf'_iff hne).mpr fun i _ => hci_pos i
      refine ⟨c_H, hcH_p, fun i => (Finset.inf'_le c_i (Finset.mem_univ i)).trans (hci_bd i),
        fun i w hwC hwB => (Finset.inf'_le c_i (Finset.mem_univ i)).trans (hci_le i w hwC hwB)⟩
  obtain ⟨c_H, hcH_pos, hcH_bd, hcH_Ctot⟩ := hcH_ex
  -- Shrink `c_H` to `c_H / 2` so that the hyperbolic lower bound holds on an OPEN neighborhood `U₂` of `K_β`!
  let c'_H : ℝ := c_H / 2
  have hc'H_pos : 0 < c'_H := half_pos hcH_pos
  have hr_obs_ex : ∃ r_obs > 0, (∀ i : Fin N, r_obs < R_ball i) ∧ (r_obs / 2) ^ 4 < c'_H := by
    have hRmin : ∃ R₀ > 0, ∀ i : Fin N, R₀ < R_ball i := by
      rcases Nat.eq_zero_or_pos N with hN0 | hNpos
      · exact ⟨1, zero_lt_one, fun i => absurd i.2 (by omega)⟩
      · have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
        let mR := (Finset.univ : Finset (Fin N)).inf' hne fun i => R_ball i / 2
        have hmR_p : 0 < mR := (Finset.lt_inf'_iff hne).mpr fun i _ => half_pos (hRball_pos i)
        refine ⟨mR, hmR_p, fun i => lt_of_le_of_lt (Finset.inf'_le (fun j => R_ball j / 2) (Finset.mem_univ i))
          (half_lt_self (hRball_pos i))⟩
    obtain ⟨R₀, hR₀_pos, hR₀_lt⟩ := hRmin
    let r_obs : ℝ := min R₀ (min 1 (c'_H / 2))
    have hrobs_pos : 0 < r_obs := lt_min hR₀_pos (lt_min zero_lt_one (half_pos hc'H_pos))
    refine ⟨r_obs, hrobs_pos, fun i => lt_of_le_of_lt (min_le_left _ _) (hR₀_lt i), ?_⟩
    have hr1 : r_obs / 2 ≤ 1 := by
      have : r_obs ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hr2 : r_obs / 2 ≤ c'_H / 4 := by
      have : r_obs ≤ c'_H / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have hpow : (r_obs / 2) ^ 4 ≤ r_obs / 2 := by
      have hnn : 0 ≤ r_obs / 2 := by linarith
      have hsq : (r_obs / 2) ^ 2 ≤ r_obs / 2 := by nlinarith
      have h4 : (r_obs / 2) ^ 4 = ((r_obs / 2) ^ 2) ^ 2 := by ring
      rw [h4]; nlinarith
    linarith
  obtain ⟨r_obs, hrobs_pos, hrobs_R, hrobs_c'H⟩ := hr_obs_ex
  let Obs_open : Set (CappedInterior U) := ⋃ i : Fin N, (φ i).symm '' Metric.ball (0 : Euc 5) (r_obs / 2)
  have hObs_open : IsOpen Obs_open := isOpen_iUnion fun i =>
    (φ i).isOpen_image_symm_of_subset_target Metric.isOpen_ball
      ((Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith [hrobs_R i, hrobs_pos]))).trans (hRball_tgt i))
  let K_cross : Set (CappedInterior U) :=
    {w | w ∈ closedWallWindow r_sm slabCut lo hi ∧ v - ε' ≤ g w ∧ g w ≤ v + ε'} \ Obs_open
  have hKcross_cpt : IsCompact K_cross := by
    have hbase : IsCompact {w : CappedInterior U |
        w ∈ closedWallWindow r_sm slabCut lo hi ∧ v - ε' ≤ g w ∧ g w ≤ v + ε'} := by
      have hEq : {w : CappedInterior U |
          w ∈ closedWallWindow r_sm slabCut lo hi ∧ v - ε' ≤ g w ∧ g w ≤ v + ε'} =
        {w | w ∈ closedWallWindow r_sm slabCut lo hi ∧ v - ε' ≤ F w.1 ∧ F w.1 ≤ v + ε'} := by
        ext w; simp [hFg]
      rw [hEq]
      exact isCompact_closedWallWindow_height_slab hr_cont hr_prop hF_cont hF_bot hF_top lo hi
        (by linarith) (by linarith)
    exact hbase.diff hObs_open
  have hKcross_U : K_cross ⊆ U_reg := fun w hw => by
    refine (hXa_pos w).mpr fun hcrit => ?_
    have hw_Cv : w ∈ Crit_v := ⟨hcrit, hw.1.1, by linarith [hw.1.2.1], by linarith [hw.1.2.2]⟩
    let i : Fin N := eqv ⟨w, hCrit_v_fin.mem_toFinset.mpr hw_Cv⟩
    have hqi_eq : q i = w := by dsimp [q, i]; rw [eqv.symm_apply_apply]
    apply hw.2
    refine Set.mem_iUnion.mpr ⟨i, 0, Metric.mem_ball_self (half_pos hrobs_pos), ?_⟩
    rw [← hφ_zero i, (φ i).left_inv (hφ_src i), hqi_eq]
  obtain ⟨X_cross, W_cross, K_c, Φ_cross, hWc_open, hKc_Wc, hWcKc, _, hKc_U, _, hXc_col, hXc_g,
    hΦc0, hΦc_add, _, hΦc_sm, hΦc_curve, hΦc_deriv⟩ :=
    exists_compact_normalized_collinear_flow_5d hg X_a hKcross_cpt hUreg_open hKcross_U fun _ hw => hw
  obtain ⟨hwc_hi, hwc_lo⟩ := selfTrapping_wall_signs_of_collinear hpar hXa_walls hXc_col
    fun w hw => hKc_U (hWcKc hw)
  let Ψ_cross := flowTimeHomeo Φ_cross hΦc0 hΦc_add hΦc_sm (-(2 * ε'))
  obtain ⟨hΨc_sm, hΨcs_sm⟩ := flowTimeHomeo_contMDiff Φ_cross hΦc0 hΦc_add hΦc_sm (-(2 * ε'))
  -- Open set `V_good` of points in `CappedInterior U` satisfying `c'_H < H_i` on every `B_i`!
  let V_H : Fin N → Set (CappedInterior U) := fun i =>
    ((φ i).symm '' Metric.closedBall (0 : Euc 5) (R_ball i))ᶜ ∪
      ((φ i).source ∩ {w | c'_H < morseHyperbolicProd lam 5 (φ i w)})
  have hVH_open : ∀ i : Fin N, IsOpen (V_H i) := fun i => by
    have hBi_cl : IsClosed ((φ i).symm '' Metric.closedBall (0 : Euc 5) (R_ball i)) :=
      ((isCompact_closedBall (0 : Euc 5) (R_ball i)).image_of_continuousOn
        ((φ i).continuousOn_symm.mono (hRball_tgt i))).isClosed
    have hH_cd : ContDiff ℝ ∞ (morseHyperbolicProd lam 5) := by
      have h1 : ContDiff ℝ ∞ (negNormSq lam 5) :=
        ContDiff.sum fun j _ => ((EuclideanSpace.proj (𝕜 := ℝ) j : Euc 5 →L[ℝ] ℝ).contDiff).pow 2
      have h2 : ContDiff ℝ ∞ (posNormSq lam 5) :=
        ContDiff.sum fun j _ => ((EuclideanSpace.proj (𝕜 := ℝ) j : Euc 5 →L[ℝ] ℝ).contDiff).pow 2
      exact h1.mul h2
    have hopen2 : IsOpen ((φ i).source ∩ (φ i) ⁻¹' {y | c'_H < morseHyperbolicProd lam 5 y}) :=
      (φ i).continuousOn.isOpen_inter_preimage (φ i).open_source
        (isOpen_lt continuous_const hH_cd.continuous)
    exact hBi_cl.isOpen_compl.union hopen2
  let U₂ : Fin A → Set (Euc d) := fun a =>
    U₁ a ∩ β₂ a ⁻¹' (⋂ i : Fin N, V_H i)
  have hU₂_open : ∀ a, IsOpen (U₂ a) := fun a =>
    (hΨm_sm.comp_contMDiffOn (hβ₁_sm a)).continuousOn.isOpen_inter_preimage (hU₁_open a)
      (isOpen_iInter_of_finite hVH_open)
  have hKU₂ : ∀ a, K_β a ⊆ U₂ a := fun a x hx => by
    refine ⟨hKU₁ a hx, Set.mem_iInter.mpr fun i => ?_⟩
    by_cases hmem : β₂ a x ∈ (φ i).symm '' Metric.closedBall (0 : Euc 5) (R_ball i)
    · right
      rcases hmem with ⟨y, hy_cb, hy_eq⟩
      refine ⟨by rw [← hy_eq]; exact (φ i).map_target (hRball_tgt i hy_cb), ?_⟩
      have hle := hcH_Ctot i (β₂ a x) (Set.mem_iUnion.mpr ⟨a, x, hx, rfl⟩) ⟨y, hy_cb, hy_eq⟩
      dsimp [c'_H]; linarith
    · left; exact hmem
  -- Step 6: Bottom regular band `[a_lo, v - ε']`!
  obtain ⟨Ψ_bot, hΨbot_sm, hΨbots_sm, hΨbot_prop⟩ :=
    exists_wallTrapped_regular_band_backward_diffeo hr_cont hr_prop hr_int hδ_pos hF_cont hF_bot hF_top
      hFg hg hpar hXa_pos hXa_walls hAbot (by linarith) (by linarith) hnocrit_bot
  let Ψ : CappedInterior U ≃ₜ CappedInterior U :=
    ((Ψ_top.trans Ψ_mid).trans Ψ_cross).trans Ψ_bot
  refine ⟨Ψ, U₂, hΨbot_sm.comp (hΨc_sm.comp (hΨm_sm.comp hΨtop_sm)),
    hΨtops_sm.comp (hΨms_sm.comp (hΨcs_sm.comp hΨbots_sm)),
    hU₂_open, hKU₂, fun a => Set.inter_subset_left.trans Set.inter_subset_left, fun a x hx => ?_⟩
  have h1 := hβ₁_prop a x hx.1
  have h2 := hΨm_tr (β₁ a x) h1.1 h1.2
  have hH_ok : ∀ i : Fin N, β₂ a x ∈ (φ i).symm '' Metric.closedBall (0 : Euc 5) (R_ball i) →
      c'_H ≤ morseHyperbolicProd lam 5 (φ i (β₂ a x)) := fun i hmem => by
    rcases Set.mem_iInter.mp hx.2 i with hnot | hpos
    · exact absurd hmem hnot
    · exact hpos.2.le
  have h3 := selfTrappingWindow_backward_hyperbolic_crossing hr_int hδ_pos hg hΦc0 hΦc_sm.continuous
    hΦc_curve hΦc_deriv hq_lvl (fun _ => hlam5) hφ_sm hφs_sm hquad hRball_pos hRball_tgt hXa_morse
    hε'_pos hc'H_pos hrobs_pos hε'_R hrobs_R hrobs_c'H
    (fun i => by dsimp [c'_H]; linarith [hcH_bd i])
    hWc_open hXc_col hXc_g hwc_hi hwc_lo
    (fun w hw1 hlo hhi hno => hKc_Wc ⟨⟨hw1, hlo, hhi⟩, fun hobs => by
      rcases Set.mem_iUnion.mp hobs with ⟨i, hi_obs⟩; exact hno i hi_obs⟩)
    h2.1 h2.2 hH_ok (-(2 * ε')) ⟨le_rfl, by linarith⟩
  have h4 := hΨbot_prop (Ψ_cross (β₂ a x)) h3.1 (by
    change g (Φ_cross (-(2 * ε')) (Ψ_mid (β₁ a x))) = v - ε'
    linarith [h3.2.1, h2.2])
  exact h4

omit [SecondCountableTopology P] [LocallyCompactSpace P] in
/-- **Unconditional Multi-Level Wall-Trapped Downward Transport in Any Self-Trapping Window**:
Strong induction on the finite number of critical values in `closedWallWindow lo hi ∩ [c_target, c_start]`
transporting ANY finite compact `d`-dimensional family `β` from `{g = c_start}` all the way down to
`{g = c_target}` STRICTLY INSIDE `openWallWindow r_sm slabCut lo hi` via a global `C^∞` diffeomorphism
`Ψ : CappedInterior U ≃ₜ CappedInterior U`! -/
private theorem exists_wallTrapped_selfTrappingWindow_downward_transport
    {U : Set P} {r_sm : CappedCylinder U → ℝ}
    (hr_cont : Continuous r_sm) (hr_prop : Tendsto r_sm (cocompact (CappedCylinder U)) atTop)
    (hr_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ))
    {slabCut δ_wall : ℕ → ℝ}
    (hslab_step : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1))
    (hδ_pos : ∀ k : ℕ, 0 < δ_wall k)
    (hδ_le : ∀ k : ℕ, δ_wall k ≤ 1 / 16)
    {F : CappedCylinder U → ℝ} {g : CappedInterior U → ℝ} {A_bot B_top : ℝ}
    (hF_cont : Continuous F)
    (hF_bot : ∀ x : P, F (cappedBottom U x) ≤ A_bot ∨ B_top ≤ F (cappedBottom U x))
    (hF_top : ∀ u : U, F (cappedTop U u) ≤ A_bot ∨ B_top ≤ F (cappedTop U u))
    (hFg : ∀ w : CappedInterior U, F w.1 = g w)
    (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g)
    {s : Bool} {lo : Option ℕ} {hi : ℕ} (hpar : IsSelfTrappingParity s lo hi)
    {X : SmoothVectorField 5 (CappedInterior U)}
    (hX_nn : ∀ w, 0 ≤ X.lieDeriv g w)
    (hX_pos : ∀ w, 0 < X.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w)
    (hX_walls : HasAlternatingWallSigns r_sm slabCut δ_wall s X)
    (hcrit_fin_ext : {w : CappedInterior U |
      IsCriticalPt 5 g w ∧ w ∈ closedWallWindow r_sm slabCut (expandLo lo) (hi + 1)}.Finite)
    (hcrit_no_wall : ∀ w : CappedInterior U, IsCriticalPt 5 g w →
      ∀ j : ℕ, δ_wall j < |r_sm w.1 - slabCut j|)
    {c_target c_start : ℝ} (hAbot : A_bot < c_target) (hlt : c_target < c_start) (hBtop : c_start < B_top)
    (hreg_target : ∀ w ∈ closedWallWindow r_sm slabCut lo hi, g w = c_target → ¬ IsCriticalPt 5 g w)
    (hreg_start : ∀ w ∈ closedWallWindow r_sm slabCut lo hi, g w = c_start → ¬ IsCriticalPt 5 g w)
    {d lam A : ℕ} (hlam5 : lam ≤ 5) (hdim_ok : lam = 5 ∨ d + (4 - lam) < 4)
    (hcrit_idx : ∀ w ∈ closedWallWindow r_sm slabCut lo hi,
      c_target ≤ g w → g w ≤ c_start → IsCriticalPt 5 g w →
      ∃ φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5),
        w ∈ φ.source ∧ φ w = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.target, g (φ.symm y) = g w + morseQuad lam 5 y)
    {β : Fin A → Euc d → CappedInterior U} {K_β U_β : Fin A → Set (Euc d)}
    (hK_cpt : ∀ a, IsCompact (K_β a)) (hU_open : ∀ a, IsOpen (U_β a)) (hKU : ∀ a, K_β a ⊆ U_β a)
    (hβ_sm : ∀ a, ContMDiffOn (𝓘(ℝ, Euc d)) (𝓘(ℝ, Euc 5)) ∞ (β a) (U_β a))
    (hβ_lvl : ∀ a, ∀ x ∈ U_β a, g (β a x) = c_start)
    (hβ_win : ∀ a, ∀ x ∈ K_β a, β a x ∈ openWallWindow r_sm slabCut lo hi) :
    ∃ (Ψ : CappedInterior U ≃ₜ CappedInterior U) (U'_β : Fin A → Set (Euc d)),
      ContMDiff (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ Ψ ∧
      ContMDiff (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ Ψ.symm ∧
      (∀ a, IsOpen (U'_β a)) ∧
      (∀ a, K_β a ⊆ U'_β a) ∧
      (∀ a, U'_β a ⊆ U_β a) ∧
      (∀ a, ∀ x ∈ U'_β a, Ψ (β a x) ∈ openWallWindow r_sm slabCut lo hi ∧ g (Ψ (β a x)) = c_target) := by
  classical
  have hslab_mono : StrictMono slabCut :=
    strictMono_nat_of_lt_succ fun k => by linarith [hslab_step k]
  have hO_open : IsOpen (openWallWindow r_sm slabCut lo hi) := by
    cases lo with
    | none => exact isOpen_lt hr_int.continuous continuous_const
    | some l =>
      exact (isOpen_lt continuous_const hr_int.continuous).inter
        (isOpen_lt hr_int.continuous continuous_const)
  have hcl_sub_ext : closedWallWindow r_sm slabCut lo hi ⊆
      closedWallWindow r_sm slabCut (expandLo lo) (hi + 1) := by
    intro w hw
    have hhi : slabCut hi ≤ slabCut (hi + 1) := (hslab_mono (Nat.lt_succ_self hi)).le
    cases lo with
    | none => exact le_trans hw hhi
    | some l =>
      cases l with
      | zero => exact le_trans hw.2 hhi
      | succ r => exact ⟨le_trans (hslab_mono (Nat.lt_succ_self r)).le hw.1, le_trans hw.2 hhi⟩
  -- Strong induction on the cardinality `m` of critical values in `[c_target, c_cur]`!
  have hind : ∀ (m : ℕ) (c_cur : ℝ) (β_cur : Fin A → Euc d → CappedInterior U)
      (U_cur : Fin A → Set (Euc d)),
      c_target < c_cur → c_cur ≤ c_start →
      (∀ w ∈ closedWallWindow r_sm slabCut lo hi, g w = c_cur → ¬ IsCriticalPt 5 g w) →
      (∀ a, IsOpen (U_cur a)) → (∀ a, K_β a ⊆ U_cur a) →
      (∀ a, ContMDiffOn (𝓘(ℝ, Euc d)) (𝓘(ℝ, Euc 5)) ∞ (β_cur a) (U_cur a)) →
      (∀ a, ∀ x ∈ U_cur a, g (β_cur a x) = c_cur) →
      (∀ a, ∀ x ∈ K_β a, β_cur a x ∈ openWallWindow r_sm slabCut lo hi) →
      ((hcrit_fin_ext.toFinset.filter (fun w =>
        w ∈ closedWallWindow r_sm slabCut lo hi ∧ c_target ≤ g w ∧ g w ≤ c_cur)).image g).card ≤ m →
      ∃ (Ψ : CappedInterior U ≃ₜ CappedInterior U) (U'_cur : Fin A → Set (Euc d)),
        ContMDiff (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ Ψ ∧
        ContMDiff (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ Ψ.symm ∧
        (∀ a, IsOpen (U'_cur a)) ∧ (∀ a, K_β a ⊆ U'_cur a) ∧ (∀ a, U'_cur a ⊆ U_cur a) ∧
        (∀ a, ∀ x ∈ U'_cur a, Ψ (β_cur a x) ∈ openWallWindow r_sm slabCut lo hi ∧ g (Ψ (β_cur a x)) = c_target) := by
    intro m
    induction m with
    | zero =>
      intro c_cur β_cur U_cur hlt_c hle_c _ hUc_open hKUc hβc_sm hβc_lvl hβc_win hcard0
      have hnocrit : ∀ w ∈ closedWallWindow r_sm slabCut lo hi, c_target ≤ g w → g w ≤ c_cur →
          ¬ IsCriticalPt 5 g w := by
        intro w hw h1 h2 hc
        have hmem : g w ∈ (hcrit_fin_ext.toFinset.filter (fun w =>
            w ∈ closedWallWindow r_sm slabCut lo hi ∧ c_target ≤ g w ∧ g w ≤ c_cur)).image g :=
          Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hcrit_fin_ext.mem_toFinset.mpr ⟨hc, hcl_sub_ext hw⟩,
            hw, h1, h2⟩, rfl⟩
        have hempty := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard0)
        rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
      obtain ⟨Ψ, hΨ_sm, hΨs_sm, hΨ_prop⟩ :=
        exists_wallTrapped_regular_band_backward_diffeo hr_cont hr_prop hr_int hδ_pos hF_cont hF_bot
          hF_top hFg hg hpar hX_pos hX_walls hAbot hlt_c.le (lt_of_le_of_lt hle_c hBtop) hnocrit
      let U' : Fin A → Set (Euc d) := fun a => U_cur a ∩ β_cur a ⁻¹' openWallWindow r_sm slabCut lo hi
      refine ⟨Ψ, U', hΨ_sm, hΨs_sm,
        fun a => (hβc_sm a).continuousOn.isOpen_inter_preimage (hUc_open a) hO_open,
        fun a x hx => ⟨hKUc a hx, hβc_win a x hx⟩,
        fun _ => Set.inter_subset_left,
        fun a x hx => hΨ_prop (β_cur a x) hx.2 (hβc_lvl a x hx.1)⟩
    | succ m ih =>
      intro c_cur β_cur U_cur hlt_c hle_c hreg_c hUc_open hKUc hβc_sm hβc_lvl hβc_win hcard
      let Vset : Finset ℝ := (hcrit_fin_ext.toFinset.filter (fun w =>
        w ∈ closedWallWindow r_sm slabCut lo hi ∧ c_target ≤ g w ∧ g w ≤ c_cur)).image g
      by_cases hVne : Vset.Nonempty
      · let v_max : ℝ := Vset.max' hVne
        have hv_mem : v_max ∈ Vset := Finset.max'_mem Vset hVne
        rcases Finset.mem_image.mp hv_mem with ⟨w_max, hw_max_f, hw_max_eq⟩
        have hw_max_p := Finset.mem_filter.mp hw_max_f
        have hw_max_crit : IsCriticalPt 5 g w_max := (hcrit_fin_ext.mem_toFinset.mp hw_max_p.1).1
        have hv_gt_tgt : c_target < v_max := lt_of_le_of_ne (hw_max_eq ▸ hw_max_p.2.2.1) fun hEq =>
          hreg_target w_max hw_max_p.2.1 (hw_max_eq.trans hEq.symm) hw_max_crit
        have hv_lt_cur : v_max < c_cur := lt_of_le_of_ne (hw_max_eq ▸ hw_max_p.2.2.2) fun hEq =>
          hreg_c w_max hw_max_p.2.1 (hw_max_eq.trans hEq) hw_max_crit
        -- Pick `c_mid ∈ (c_target, v_max)` strictly ABOVE all other values in `Vset.erase v_max`!
        let Vrest : Finset ℝ := Vset.erase v_max
        have hcmid_ex : ∃ c_mid : ℝ, c_target < c_mid ∧ c_mid < v_max ∧ ∀ r ∈ Vrest, r < c_mid := by
          by_cases hrne : Vrest.Nonempty
          · let r_max : ℝ := Vrest.max' hrne
            have hr_mem : r_max ∈ Vrest := Finset.max'_mem Vrest hrne
            have hr_lt : r_max < v_max := lt_of_le_of_ne
              (Finset.le_max' Vset r_max (Finset.mem_of_mem_erase hr_mem))
              (Finset.ne_of_mem_erase hr_mem)
            refine ⟨(max c_target r_max + v_max) / 2,
              by linarith [le_max_left c_target r_max, max_lt hv_gt_tgt hr_lt],
              by linarith [max_lt hv_gt_tgt hr_lt], fun r hr => ?_⟩
            have hle_r : r ≤ r_max := Finset.le_max' Vrest r hr
            linarith [le_max_right c_target r_max, max_lt hv_gt_tgt hr_lt]
          · rw [Finset.not_nonempty_iff_eq_empty] at hrne
            exact ⟨(c_target + v_max) / 2, by linarith, by linarith,
              fun r hr => by rw [hrne] at hr; exact (Finset.notMem_empty r hr).elim⟩
        obtain ⟨c_mid, hcmid_gt, hcmid_lt, hcmid_above⟩ := hcmid_ex
        have hcrit_only_vmax : ∀ w ∈ closedWallWindow r_sm slabCut lo hi,
            c_mid ≤ g w → g w ≤ c_cur → IsCriticalPt 5 g w →
            g w = v_max ∧
            ∃ φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5),
              w ∈ φ.source ∧ φ w = 0 ∧
              ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
              ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
              ∀ y ∈ φ.target, g (φ.symm y) = g w + morseQuad lam 5 y := by
          intro w hw hlo hhi hcw
          have hgw_V : g w ∈ Vset := Finset.mem_image.mpr
            ⟨w, Finset.mem_filter.mpr ⟨hcrit_fin_ext.mem_toFinset.mpr ⟨hcw, hcl_sub_ext hw⟩,
              hw, by linarith, hhi⟩, rfl⟩
          have hgw_eq : g w = v_max := by
            by_contra hne
            have hlt_r := hcmid_above (g w) (Finset.mem_erase.mpr ⟨hne, hgw_V⟩)
            linarith
          exact ⟨hgw_eq, hcrit_idx w hw (by linarith) (le_trans hhi hle_c) hcw⟩
        obtain ⟨Ψ₁, U₁, hΨ₁_sm, hΨ₁s_sm, hU₁_open, hKU₁, hU₁_sub, hΨ₁_prop⟩ :=
          exists_wallTrapped_single_level_crossing hr_cont hr_prop hr_int hslab_step hδ_pos hδ_le
            hF_cont hF_bot hF_top hFg hg hpar hX_nn hX_pos hX_walls hcrit_fin_ext hcrit_no_wall
            (by linarith) hcmid_lt hv_lt_cur (lt_of_le_of_lt hle_c hBtop) hlam5 hdim_ok
            hcrit_only_vmax hK_cpt hUc_open hKUc hβc_sm hβc_lvl hβc_win
        have hreg_cmid : ∀ w ∈ closedWallWindow r_sm slabCut lo hi, g w = c_mid → ¬ IsCriticalPt 5 g w := by
          intro w hw hEq hcw
          have h1 := (hcrit_only_vmax w hw hEq.ge (by linarith) hcw).1
          linarith
        have hsub_rest : ((hcrit_fin_ext.toFinset.filter (fun w =>
            w ∈ closedWallWindow r_sm slabCut lo hi ∧ c_target ≤ g w ∧ g w ≤ c_mid)).image g) ⊆ Vrest := by
          intro r hr
          rcases Finset.mem_image.mp hr with ⟨w, hw_f, rfl⟩
          have hw_p := Finset.mem_filter.mp hw_f
          refine Finset.mem_erase.mpr ⟨by linarith [hw_p.2.2.2], Finset.mem_image.mpr
            ⟨w, Finset.mem_filter.mpr ⟨hw_p.1, hw_p.2.1, hw_p.2.2.1, by linarith [hw_p.2.2.2]⟩, rfl⟩⟩
        have hcard_rest : ((hcrit_fin_ext.toFinset.filter (fun w =>
            w ∈ closedWallWindow r_sm slabCut lo hi ∧ c_target ≤ g w ∧ g w ≤ c_mid)).image g).card ≤ m := by
          have h1 : Vrest.card = Vset.card - 1 := Finset.card_erase_of_mem hv_mem
          have h2 := Finset.card_le_card hsub_rest
          have h3 : 1 ≤ Vset.card := Finset.one_le_card.mpr hVne
          have h4 : Vset.card ≤ m + 1 := hcard
          omega
        obtain ⟨Ψ₂, U₂, hΨ₂_sm, hΨ₂s_sm, hU₂_open, hKU₂, hU₂_sub, hΨ₂_prop⟩ :=
          ih c_mid (fun a => Ψ₁ ∘ β_cur a) U₁ hcmid_gt (by linarith) hreg_cmid
            hU₁_open hKU₁ (fun a => hΨ₁_sm.comp_contMDiffOn ((hβc_sm a).mono (hU₁_sub a)))
            (fun a x hx => (hΨ₁_prop a x hx).2) (fun a x hx => (hΨ₁_prop a x (hKU₁ a hx)).1) hcard_rest
        exact ⟨Ψ₁.trans Ψ₂, U₂, hΨ₂_sm.comp hΨ₁_sm, hΨ₁s_sm.comp hΨ₂s_sm,
          hU₂_open, hKU₂, fun a => (hU₂_sub a).trans (hU₁_sub a), hΨ₂_prop⟩
      · -- `Vset` is empty: apply IH with `card ≤ m` directly!
        rw [Finset.not_nonempty_iff_eq_empty] at hVne
        exact ih c_cur β_cur U_cur hlt_c hle_c hreg_c hUc_open hKUc hβc_sm hβc_lvl hβc_win
          (by change Vset.card ≤ m; rw [hVne, Finset.card_empty]; exact Nat.zero_le m)
  exact hind _ c_start β U_β hlt le_rfl hreg_start hU_open hKU hβ_sm hβ_lvl hβ_win le_rfl

end MorseAdaptationAndCrossing

/-! ### Part 2D — Unconditional Wall-Trapped Flowed Spheres on ALL 5 Smooth Intermediate Levels -/

section IntermediateLevelSphereTransport

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- Coordinate-reversal linear equivalence `Euc 5 ≃L[ℝ] Euc 5` (`i ↦ Fin.rev i`) flipping
`morseQuad k 5` into `-morseQuad (5 - k) 5`! -/
private def euc5Rev : Euc 5 ≃L[ℝ] Euc 5 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => WithLp.toLp 2 fun i : Fin 5 => y i.rev
      invFun := fun y => WithLp.toLp 2 fun i : Fin 5 => y i.rev
      map_add' := fun _ _ => by ext i; rfl
      map_smul' := fun _ _ => by ext i; rfl
      left_inv := fun y => by ext i; simp
      right_inv := fun y => by ext i; simp }

private lemma neg_morseQuad_euc5Rev {k : ℕ} (hk : k ≤ 5) (y : Euc 5) :
    -morseQuad k 5 (euc5Rev y) = morseQuad (5 - k) 5 y := by
  rw [morseQuad_eq_pos_sub_neg, morseQuad_eq_pos_sub_neg]
  have h1 : posNormSq k 5 (euc5Rev y) = negNormSq (5 - k) 5 y := by
    unfold posNormSq negNormSq
    refine Finset.sum_bij (fun i _ => i.rev)
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp hi).2; simp [Fin.val_rev]; omega⟩)
      (fun _ _ _ _ h => Fin.rev_injective h)
      (fun j hj => ⟨j.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp hj).2; simp [Fin.val_rev]; omega⟩, Fin.rev_rev j⟩)
      (fun _ _ => rfl)
  have h2 : negNormSq k 5 (euc5Rev y) = posNormSq (5 - k) 5 y := by
    unfold negNormSq posNormSq
    refine Finset.sum_bij (fun i _ => i.rev)
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp hi).2; simp [Fin.val_rev]; omega⟩)
      (fun _ _ _ _ h => Fin.rev_injective h)
      (fun j hj => ⟨j.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp hj).2; simp [Fin.val_rev]; omega⟩, Fin.rev_rev j⟩)
      (fun _ _ => rfl)
  rw [h1, h2]; ring

private lemma neg_vf_lieDeriv_neg_5d
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    (X : SmoothVectorField 5 M) {g : M → ℝ}
    (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g) (x : M) :
    X.neg.lieDeriv (fun y => -g y) x = X.lieDeriv g x := by
  have hneg_lie : X.neg.lieDeriv (fun y => -g y) x = -(X.lieDeriv (fun y => -g y) x) := by
    unfold SmoothVectorField.neg; rw [SmoothVectorField.lieDeriv_smul]; ring
  rw [hneg_lie]
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, Euc 5)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ)) x
    (f := g) (g := fun t : ℝ => -t)
    (mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_id.neg)
    ((hg x).mdifferentiableAt (by simp))
  have hneg_d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (g x) = fderiv ℝ (fun t : ℝ => -t) (g x) := by
    have hm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (g x) :=
      mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_id.neg
    ext; simp [mfderiv, hm, writtenInExtChartAt, extChartAt, fderivWithin_univ]; rfl
  have h1 : (mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ((fun t : ℝ => -t) ∘ g) x (X.toFun x) : ℝ) =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (g x)
        ((mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) g x) (X.toFun x)) : ℝ) :=
    congrArg (fun L => (L (X.toFun x) : ℝ)) hcomp
  have h2 : fderiv ℝ (fun t : ℝ => -t) (g x) (mfderivReal 5 g x (X.toFun x)) =
      -(mfderivReal 5 g x (X.toFun x)) := by
    have hd : HasDerivAt (fun t : ℝ => -t) (-1) (g x) := (hasDerivAt_id (g x)).neg
    rw [hd.hasFDerivAt.fderiv]; simp
  have hmf : mfderivReal 5 (fun y => -g y) x (X.toFun x) =
      -(mfderivReal 5 g x (X.toFun x)) :=
    h1.trans ((congrArg (fun L => (L ((mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) g x) (X.toFun x)) : ℝ)) hneg_d).trans h2)
  change -(mfderivReal 5 (fun y => -g y) x (X.toFun x)) = mfderivReal 5 g x (X.toFun x)
  rw [hmf, neg_neg]

private lemma isCriticalPt_neg_iff
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {g : M → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g) (x : M) :
    IsCriticalPt 5 (fun y => -g y) x ↔ IsCriticalPt 5 g x := by
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, Euc 5)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ)) x
    (f := g) (g := fun t : ℝ => -t)
    (mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_id.neg)
    ((hg x).mdifferentiableAt (by simp))
  have hneg_d : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (g x) = fderiv ℝ (fun t : ℝ => -t) (g x) := by
    have hm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (g x) :=
      mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_id.neg
    ext; simp [mfderiv, hm, writtenInExtChartAt, extChartAt, fderivWithin_univ]; rfl
  have hval : ∀ v : TangentSpace (𝓘(ℝ, Euc 5)) x,
      (mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) (fun y => -g y) x v : ℝ) =
        -(mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) g x v : ℝ) := fun v => by
    have h1 : (mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ((fun t : ℝ => -t) ∘ g) x v : ℝ) =
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (g x)
          ((mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) g x) v) : ℝ) :=
      congrArg (fun L => (L v : ℝ)) hcomp
    have h2 : fderiv ℝ (fun t : ℝ => -t) (g x) (mfderivReal 5 g x v) =
        -(mfderivReal 5 g x v) := by
      have hd : HasDerivAt (fun t : ℝ => -t) (-1) (g x) := (hasDerivAt_id (g x)).neg
      rw [hd.hasFDerivAt.fderiv]; simp
    exact h1.trans ((congrArg (fun L => (L ((mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) g x) v) : ℝ)) hneg_d).trans h2)
  constructor
  · intro h
    ext v
    have hv : (mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) (fun y => -g y) x v : ℝ) = 0 :=
      congrArg (fun L => (L v : ℝ)) h
    rw [hval v] at hv
    exact neg_eq_zero.mp hv
  · intro h
    ext v
    change (mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) (fun y => -g y) x v : ℝ) = (0 : ℝ)
    rw [hval v]
    have hv : (mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) g x v : ℝ) = 0 :=
      congrArg (fun L => (L v : ℝ)) h
    rw [hv, neg_zero]
    rfl

private lemma exists_pos_gap_from_finset (s : Finset ℝ) (a : ℝ) :
    ∃ ε_max : ℝ, 0 < ε_max ∧ ∀ r ∈ s, r ≠ a → ε_max ≤ |r - a| := by
  classical
  let s' : Finset ℝ := (s.erase a).image fun r => |r - a|
  by_cases hne : s'.Nonempty
  · refine ⟨s'.min' hne, ?_, fun r hr hra => ?_⟩
    · rcases Finset.mem_image.mp (Finset.min'_mem s' hne) with ⟨r, hr, hEq⟩
      rw [← hEq]; exact abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hr))
    · exact Finset.min'_le s' |r - a| (Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hra, hr⟩, rfl⟩)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun r hr hra => ?_⟩
    have hmem : |r - a| ∈ s' := Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hra, hr⟩, rfl⟩
    rw [hne] at hmem; exact (Finset.notMem_empty _ hmem).elim

/-- **UNCONDITIONAL Wall-Trapped Descending & Ascending Sphere Transport on ALL 5 Intermediate Levels**:
For EVERY `S : WallTrappedSelfIndexedStructure hU D eU δ` and EVERY `k : Fin 5`:
1. For EVERY `n : ℕ` and EVERY index-`(k + 1)` critical point `p ∈ S.slabCritSet ⟨k.1 + 1, _⟩ n`,
   constructs two `C^∞` maps `σ : Fin 2 → Euc k.1 → S.intermediateLevel k` on open neighborhoods
   `U_σ a ⊇ Metric.closedBall 0 1`, injective on `U_σ a`, and **EXACTLY TRAPPED IN `S.descendingWindow n`**
   (carrying the entire local descending `k`-sphere `S^k_-(p)` via a global `C^∞` diffeomorphism of
   `CappedInterior U`!)!
2. Dually, for EVERY `m : ℕ` and EVERY index-`k` critical point `q ∈ S.slabCritSet ⟨k.1, _⟩ m`,
   constructs two `C^∞` maps `τ : Fin 2 → Euc (4 - k.1) → S.intermediateLevel k` on open neighborhoods
   `U_τ a ⊇ Metric.closedBall 0 1`, injective on `U_τ a`, and **EXACTLY TRAPPED IN `S.ascendingWindow m`**
   (carrying the entire local ascending `(4 - k)`-sphere `S^{4 - k}_+(q)` via a global `C^∞`
   diffeomorphism of `CappedInterior U`!)! -/
theorem exists_wallTrapped_flowed_spheres_on_intermediateLevel
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (k : Fin 5) :
    let _ := S.intermediateLevelChartedSpace k
    (∀ (n : ℕ) (p : CappedInterior U), p ∈ S.slabCritSet ⟨k.1 + 1, by omega⟩ n →
      ∃ (σ : Fin 2 → Euc k.1 → S.intermediateLevel k) (U_σ : Fin 2 → Set (Euc k.1)),
        (∀ a, IsOpen (U_σ a)) ∧
        (∀ a, Metric.closedBall (0 : Euc k.1) 1 ⊆ U_σ a) ∧
        (∀ a, ContMDiffOn (𝓘(ℝ, Euc k.1)) (𝓘(ℝ, Euc 4)) ∞ (σ a) (U_σ a)) ∧
        (∀ a, Set.InjOn (σ a) (U_σ a)) ∧
        (∀ a, ∀ u ∈ U_σ a, (σ a u).1.1 ∈ S.descendingWindow n)) ∧
    (∀ (m : ℕ) (q : CappedInterior U), q ∈ S.slabCritSet ⟨k.1, by omega⟩ m →
      ∃ (τ : Fin 2 → Euc (4 - k.1) → S.intermediateLevel k) (U_τ : Fin 2 → Set (Euc (4 - k.1))),
        (∀ a, IsOpen (U_τ a)) ∧
        (∀ a, Metric.closedBall (0 : Euc (4 - k.1)) 1 ⊆ U_τ a) ∧
        (∀ a, ContMDiffOn (𝓘(ℝ, Euc (4 - k.1))) (𝓘(ℝ, Euc 4)) ∞ (τ a) (U_τ a)) ∧
        (∀ a, Set.InjOn (τ a) (U_τ a)) ∧
        (∀ a, ∀ v ∈ U_τ a, (τ a v).1.1 ∈ S.ascendingWindow m)) := by
  classical
  intro _
  obtain ⟨hloc_dn, hloc_up⟩ := exists_wallTrapped_local_morse_spheres S k
  constructor
  · -- Descending spheres for index `k + 1` in slab `n`!
    intro n p hp
    have hcrit_fin_ext : {w : CappedInterior U | IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧
        w ∈ closedWallWindow S.r_sm S.slabCut (expandLo (descWindowLo n)) (descWindowHi n + 1)}.Finite :=
      (S.crit_in_sublevel_finite (descWindowHi n + 1)).subset fun w ⟨hc, hw⟩ => by
        refine ⟨hc, ?_⟩
        cases hlo : expandLo (descWindowLo n) with
        | none => rw [hlo] at hw; exact hw
        | some _ => rw [hlo] at hw; exact hw.2
    let critVals_dn : Finset ℝ := (S.crit_in_sublevel_finite (descWindowHi n)).toFinset.image
      fun w => S.F_self w.1
    obtain ⟨ε_max, hε_max_pos, hε_max_gap⟩ := exists_pos_gap_from_finset critVals_dn (S.F_self p.1)
    obtain ⟨ε, hε_pos, σ₀, hε_lt_max, hε_lt, hσ₀_sm, hσ₀_inj, hσ₀_lvl, hσ₀_slab⟩ :=
      hloc_dn n p hp ε_max hε_max_pos
    have hFp_hi : S.F_self p.1 - ε < (k.1 : ℝ) + 5 / 4 := by
      have hpcrit : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧ S.critIdx p = ⟨k.1 + 1, by omega⟩ := by
        cases n <;> exact ⟨hp.1, hp.2.1⟩
      have hhi := (S.self_indexed p hpcrit.1).2
      rw [hpcrit.2] at hhi; push_cast at hhi; linarith
    have hreg_start_dn : ∀ w ∈ closedWallWindow S.r_sm S.slabCut (descWindowLo n) (descWindowHi n),
        S.F_self w.1 = S.F_self p.1 - ε → ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w := by
      intro w hw hEq hcw
      have hr_le : S.r_sm w.1 ≤ S.slabCut (descWindowHi n) := by
        cases hlo : descWindowLo n with
        | none => rw [hlo] at hw; exact hw
        | some _ => rw [hlo] at hw; exact hw.2
      have hmem_v : S.F_self w.1 ∈ critVals_dn := Finset.mem_image.mpr
        ⟨w, (S.crit_in_sublevel_finite (descWindowHi n)).mem_toFinset.mpr ⟨hcw, hr_le⟩, rfl⟩
      have hgap := hε_max_gap (S.F_self w.1) hmem_v (by linarith)
      rw [hEq, show S.F_self p.1 - ε - S.F_self p.1 = -ε by ring, abs_neg, abs_of_pos hε_pos] at hgap
      linarith
    have hcrit_idx_dn : ∀ w ∈ closedWallWindow S.r_sm S.slabCut (descWindowLo n) (descWindowHi n),
        (k.1 : ℝ) + 1 / 2 ≤ S.F_self w.1 → S.F_self w.1 ≤ S.F_self p.1 - ε →
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
        ∃ φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5),
          w ∈ φ.source ∧ φ w = 0 ∧
          ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
          ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
          ∀ y ∈ φ.target, S.F_self (φ.symm y).1 = S.F_self w.1 + morseQuad (k.1 + 1) 5 y := by
      intro w _ hlo hhi hcw
      obtain ⟨idx, hidx5, φ, hw_src, hφw, hφ_sm, hφs_sm, hquad⟩ :=
        exists_smooth_morse_chart S.F_self_smooth_int S.F_self_isMorse w hcw
      have hidx_eq : idx = (S.critIdx w).1 :=
        S.critIdx_unique w hcw idx hidx5 φ hw_src hφw (hφ_sm.of_le (by simp))
          (hφs_sm.of_le (by simp)) hquad
      have hIoo := S.self_indexed w hcw
      have hcw_eq : (S.critIdx w).1 = k.1 + 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ((S.critIdx w).1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast Nat.le_of_lt_succ hlt
          linarith [hIoo.2]
        · have : (k.1 : ℝ) + 2 ≤ ((S.critIdx w).1 : ℝ) := by exact_mod_cast hgt
          linarith [hIoo.1]
      rw [hidx_eq, hcw_eq] at hquad
      exact ⟨φ, hw_src, hφw, hφ_sm, hφs_sm, hquad⟩
    obtain ⟨Ψ, U_σ, hΨ_sm, _, hUσ_open, hKUσ, _, hΨ_prop⟩ :=
      exists_wallTrapped_selfTrappingWindow_downward_transport S.r_sm_continuous S.r_sm_proper
        S.r_sm_smooth_int S.slabCut_step (fun j => (S.δ_wall_bounds j).1) (fun j => (S.δ_wall_bounds j).2)
        S.F_self_continuous (fun x => Or.inl (S.F_self_bot x).le) (fun u => Or.inr (S.F_self_top u).ge)
        (fun _ => rfl) S.F_self_smooth_int (isSelfTrappingParity_descWindow n)
        S.X_self_nn S.X_self_pos S.X_self_walls hcrit_fin_ext S.crit_no_wall
        (c_target := (k.1 : ℝ) + 1 / 2) (c_start := S.F_self p.1 - ε)
        (by have : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _; linarith) hε_lt
        (by have : (k.1 : ℝ) ≤ 4 := (by exact_mod_cast Nat.le_of_lt_succ k.2); linarith)
        (fun w _ hEq => S.regular_five_levels k w hEq)
        hreg_start_dn
        (by omega : k.1 + 1 ≤ 5) (by by_cases hk4 : k.1 = 4 <;> [left; right] <;> omega)
        hcrit_idx_dn (fun _ => isCompact_closedBall _ _) (fun _ => isOpen_univ) (fun _ => Set.subset_univ _)
        (fun a => (hσ₀_sm a).contMDiffOn) (fun a u _ => hσ₀_lvl a u)
        (fun a u _ => openSlab_subset_descendingWindow S n (hσ₀_slab a u))
    let σ : Fin 2 → Euc k.1 → S.intermediateLevel k := fun a u =>
      if hu : u ∈ U_σ a then ⟨Ψ (σ₀ a u), (hΨ_prop a u hu).2⟩
      else ⟨Ψ (σ₀ a 0), (hΨ_prop a 0 (hKUσ a (Metric.mem_closedBall_self zero_le_one))).2⟩
    refine ⟨σ, U_σ, hUσ_open, hKUσ, ?_, ?_, ?_⟩
    · intro a
      refine contMDiffOn_regularLevel_subtype_mk S.F_self_smooth_int (S.regular_five_levels k) (hUσ_open a) ?_
      refine (hΨ_sm.comp (hσ₀_sm a)).contMDiffOn.congr fun u hu => ?_
      dsimp only [σ]; rw [dite_eq_left hu]; rfl
    · intro a u₁ hu₁ u₂ hu₂ hEq
      have hval := congrArg (fun z : S.intermediateLevel k => z.1) hEq
      dsimp only [σ] at hval
      rw [dite_eq_left hu₁, dite_eq_left hu₂] at hval
      exact hσ₀_inj a (Ψ.injective hval)
    · intro a u hu
      have hwin := (hΨ_prop a u hu).1
      rw [openWallWindow_descWindow_eq] at hwin
      dsimp only [σ]; rw [dite_eq_left hu]
      exact hwin
  · -- Ascending spheres for index `k` in slab `m` (exact dual via `-S.F_self`, `S.X_self.neg`, `s = false`)!
    intro m q hq
    let F_neg : CappedCylinder U → ℝ := fun z => -S.F_self z
    let g_neg : CappedInterior U → ℝ := fun w => -S.F_self w.1
    have hg_neg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g_neg :=
      contDiff_neg.contMDiff.comp S.F_self_smooth_int
    have hcrit_neg_iff : ∀ w, IsCriticalPt 5 g_neg w ↔ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w :=
      fun w => isCriticalPt_neg_iff S.F_self_smooth_int w
    have hcrit_fin_ext : {w : CappedInterior U | IsCriticalPt 5 g_neg w ∧
        w ∈ closedWallWindow S.r_sm S.slabCut (expandLo (ascWindowLo m)) (ascWindowHi m + 1)}.Finite :=
      (S.crit_in_sublevel_finite (ascWindowHi m + 1)).subset fun w ⟨hc, hw⟩ => by
        refine ⟨(hcrit_neg_iff w).mp hc, ?_⟩
        cases hlo : expandLo (ascWindowLo m) with
        | none => rw [hlo] at hw; exact hw
        | some _ => rw [hlo] at hw; exact hw.2
    let critVals_up : Finset ℝ := (S.crit_in_sublevel_finite (ascWindowHi m)).toFinset.image
      fun w => S.F_self w.1
    obtain ⟨ε_max, hε_max_pos, hε_max_gap⟩ := exists_pos_gap_from_finset critVals_up (S.F_self q.1)
    obtain ⟨ε, hε_pos, τ₀, hε_lt_max, hε_lt, hτ₀_sm, hτ₀_inj, hτ₀_lvl, hτ₀_slab⟩ :=
      hloc_up m q hq ε_max hε_max_pos
    have hFq_lo : (k.1 : ℝ) - 1 / 4 < S.F_self q.1 + ε := by
      have hqcrit : IsCriticalPt 5 (S.F_self ∘ Subtype.val) q ∧ S.critIdx q = ⟨k.1, by omega⟩ := by
        cases m <;> exact ⟨hq.1, hq.2.1⟩
      have hlo := (S.self_indexed q hqcrit.1).1
      rw [hqcrit.2] at hlo; linarith
    have hreg_start_up : ∀ w ∈ closedWallWindow S.r_sm S.slabCut (ascWindowLo m) (ascWindowHi m),
        g_neg w = -(S.F_self q.1 + ε) → ¬ IsCriticalPt 5 g_neg w := by
      intro w hw hEq hcw
      have hcw' := (hcrit_neg_iff w).mp hcw
      have hr_le : S.r_sm w.1 ≤ S.slabCut (ascWindowHi m) := by
        cases hlo : ascWindowLo m with
        | none => rw [hlo] at hw; exact hw
        | some _ => rw [hlo] at hw; exact hw.2
      have hmem_v : S.F_self w.1 ∈ critVals_up := Finset.mem_image.mpr
        ⟨w, (S.crit_in_sublevel_finite (ascWindowHi m)).mem_toFinset.mpr ⟨hcw', hr_le⟩, rfl⟩
      have hFw : S.F_self w.1 = S.F_self q.1 + ε := by dsimp [g_neg] at hEq; linarith
      have hgap := hε_max_gap (S.F_self w.1) hmem_v (by linarith)
      rw [hFw, show S.F_self q.1 + ε - S.F_self q.1 = ε by ring, abs_of_pos hε_pos] at hgap
      linarith
    have hcrit_idx_up : ∀ w ∈ closedWallWindow S.r_sm S.slabCut (ascWindowLo m) (ascWindowHi m),
        -((k.1 : ℝ) + 1 / 2) ≤ g_neg w → g_neg w ≤ -(S.F_self q.1 + ε) →
        IsCriticalPt 5 g_neg w →
        ∃ φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5),
          w ∈ φ.source ∧ φ w = 0 ∧
          ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
          ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
          ∀ y ∈ φ.target, g_neg (φ.symm y) = g_neg w + morseQuad (5 - k.1) 5 y := by
      intro w _ hlo hhi hcw
      have hcw' := (hcrit_neg_iff w).mp hcw
      obtain ⟨idx, hidx5, φ, hw_src, hφw, hφ_sm, hφs_sm, hquad⟩ :=
        exists_smooth_morse_chart S.F_self_smooth_int S.F_self_isMorse w hcw'
      have hidx_eq : idx = (S.critIdx w).1 :=
        S.critIdx_unique w hcw' idx hidx5 φ hw_src hφw (hφ_sm.of_le (by simp))
          (hφs_sm.of_le (by simp)) hquad
      have hIoo := S.self_indexed w hcw'
      have hcw_eq : (S.critIdx w).1 = k.1 := by
        dsimp [g_neg] at hlo hhi
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ((S.critIdx w).1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hlt
          linarith [hIoo.2]
        · have : (k.1 : ℝ) + 1 ≤ ((S.critIdx w).1 : ℝ) := by exact_mod_cast hgt
          linarith [hIoo.1]
      rw [hidx_eq, hcw_eq] at hquad
      let φ' : OpenPartialHomeomorph (CappedInterior U) (Euc 5) :=
        φ.transHomeomorph euc5Rev.toHomeomorph
      refine ⟨φ', hw_src, by change euc5Rev (φ w) = 0; rw [hφw, map_zero],
        euc5Rev.contDiff.contMDiff.comp_contMDiffOn hφ_sm,
        hφs_sm.comp (euc5Rev.symm.contDiff.contMDiff.contMDiffOn) (fun y hy => hy),
        fun y hy => ?_⟩
      have hq' := hquad (euc5Rev.symm y) hy
      have hrev_eq : euc5Rev.symm y = euc5Rev y := rfl
      have hquad_rev := neg_morseQuad_euc5Rev (by omega : k.1 ≤ 5) y
      change -S.F_self (φ.symm (euc5Rev.symm y)).1 = -S.F_self w.1 + morseQuad (5 - k.1) 5 y
      rw [hrev_eq] at hq' ⊢
      dsimp only [Function.comp_apply] at hq'
      linarith
    have hXneg_nn : ∀ w, 0 ≤ S.X_self.neg.lieDeriv g_neg w := fun w => by
      change 0 ≤ S.X_self.neg.lieDeriv (fun y => -(S.F_self ∘ Subtype.val) y) w
      rw [neg_vf_lieDeriv_neg_5d S.X_self S.F_self_smooth_int w]; exact S.X_self_nn w
    have hXneg_pos : ∀ w, 0 < S.X_self.neg.lieDeriv g_neg w ↔ ¬ IsCriticalPt 5 g_neg w := fun w => by
      change 0 < S.X_self.neg.lieDeriv (fun y => -(S.F_self ∘ Subtype.val) y) w ↔ ¬ IsCriticalPt 5 g_neg w
      rw [neg_vf_lieDeriv_neg_5d S.X_self S.F_self_smooth_int w, hcrit_neg_iff w]; exact S.X_self_pos w
    have hXneg_walls : HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall false S.X_self.neg :=
      S.X_self_walls.neg
    obtain ⟨Ψ, U_τ, hΨ_sm, _, hUτ_open, hKUτ, _, hΨ_prop⟩ :=
      exists_wallTrapped_selfTrappingWindow_downward_transport S.r_sm_continuous S.r_sm_proper
        S.r_sm_smooth_int S.slabCut_step (fun j => (S.δ_wall_bounds j).1) (fun j => (S.δ_wall_bounds j).2)
        S.F_self_continuous.neg
        (A_bot := -(11 / 2 : ℝ)) (B_top := (1 / 2 : ℝ))
        (fun x => Or.inr (by dsimp [F_neg]; rw [S.F_self_bot x]; norm_num))
        (fun u => Or.inl (by dsimp [F_neg]; rw [S.F_self_top u]))
        (fun _ => rfl) hg_neg (isSelfTrappingParity_ascWindow m)
        hXneg_nn hXneg_pos hXneg_walls hcrit_fin_ext
        (fun w hcw => S.crit_no_wall w ((hcrit_neg_iff w).mp hcw))
        (c_target := -((k.1 : ℝ) + 1 / 2)) (c_start := -(S.F_self q.1 + ε))
        (by have : (k.1 : ℝ) ≤ 4 := (by exact_mod_cast Nat.le_of_lt_succ k.2); linarith)
        (by linarith)
        (by have : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _; linarith)
        (fun w _ hEq hcw => S.regular_five_levels k w (by dsimp [g_neg] at hEq; linarith) ((hcrit_neg_iff w).mp hcw))
        hreg_start_up
        (by omega : 5 - k.1 ≤ 5) (by by_cases hk0 : k.1 = 0 <;> [left; right] <;> omega)
        hcrit_idx_up (fun _ => isCompact_closedBall _ _) (fun _ => isOpen_univ) (fun _ => Set.subset_univ _)
        (fun a => (hτ₀_sm a).contMDiffOn) (fun a v _ => by dsimp [g_neg]; rw [hτ₀_lvl a v])
        (fun a v _ => openSlab_subset_ascendingWindow S m (hτ₀_slab a v))
    let τ : Fin 2 → Euc (4 - k.1) → S.intermediateLevel k := fun a v =>
      if hv : v ∈ U_τ a then ⟨Ψ (τ₀ a v), by have h := (hΨ_prop a v hv).2; dsimp [g_neg] at h; linarith⟩
      else ⟨Ψ (τ₀ a 0), by
        have h := (hΨ_prop a 0 (hKUτ a (Metric.mem_closedBall_self zero_le_one))).2
        dsimp [g_neg] at h; linarith⟩
    refine ⟨τ, U_τ, hUτ_open, hKUτ, ?_, ?_, ?_⟩
    · intro a
      refine contMDiffOn_regularLevel_subtype_mk S.F_self_smooth_int (S.regular_five_levels k) (hUτ_open a) ?_
      refine (hΨ_sm.comp (hτ₀_sm a)).contMDiffOn.congr fun v hv => ?_
      dsimp only [τ]; rw [dite_eq_left hv]; rfl
    · intro a v₁ hv₁ v₂ hv₂ hEq
      have hval := congrArg (fun z : S.intermediateLevel k => z.1) hEq
      dsimp only [τ] at hval
      rw [dite_eq_left hv₁, dite_eq_left hv₂] at hval
      exact hτ₀_inj a (Ψ.injective hval)
    · intro a v hv
      have hwin := (hΨ_prop a v hv).1
      rw [openWallWindow_ascWindow_eq] at hwin
      dsimp only [τ]; rw [dite_eq_left hv]
      exact hwin

/-- **UNCONDITIONAL `slabCount`-Indexed Wall-Trapped Descending & Ascending Spheres on ALL 5 Intermediate Levels**:
Directly enumerates `S.slabCritSet j n` by `Fin (S.slabCount j n)` for EVERY `k : Fin 5` and EVERY
`n, m : ℕ`, producing smooth maps `descMap₀ k n i` (on `Metric.closedBall 0 1 ⊆ descU₀ k n i`)
and `ascMap₀ k m j` (on `Metric.closedBall 0 1 ⊆ ascU₀ k m j`), injective on their open domains and
**EXACTLY TRAPPED IN `S.descendingWindow n` AND `S.ascendingWindow m`**, ready for direct input
to global spread-2 Kupka–Smale transversality! -/
theorem exists_wallTrapped_slabCount_spheres_on_intermediateLevel
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (k : Fin 5) :
    let _ := S.intermediateLevelChartedSpace k
    ∃ (descMap₀ : ∀ n : ℕ, Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n) → Euc k.1 → S.intermediateLevel k)
      (descK₀ descU₀ : ∀ n : ℕ, Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n) → Set (Euc k.1))
      (ascMap₀ : ∀ m : ℕ, Fin (S.slabCount ⟨k.1, by omega⟩ m) → Euc (4 - k.1) → S.intermediateLevel k)
      (ascK₀ ascU₀ : ∀ m : ℕ, Fin (S.slabCount ⟨k.1, by omega⟩ m) → Set (Euc (4 - k.1))),
      (∀ n i, IsCompact (descK₀ n i)) ∧
      (∀ n i, IsOpen (descU₀ n i)) ∧
      (∀ n i, descK₀ n i ⊆ descU₀ n i) ∧
      (∀ n i, ContMDiffOn (𝓘(ℝ, Euc k.1)) (𝓘(ℝ, Euc 4)) ∞ (descMap₀ n i) (descU₀ n i)) ∧
      (∀ n i, Set.InjOn (descMap₀ n i) (descU₀ n i)) ∧
      (∀ n i, ∀ u ∈ descU₀ n i, (descMap₀ n i u).1.1 ∈ S.descendingWindow n) ∧
      (∀ m j, IsCompact (ascK₀ m j)) ∧
      (∀ m j, IsOpen (ascU₀ m j)) ∧
      (∀ m j, ascK₀ m j ⊆ ascU₀ m j) ∧
      (∀ m j, ContMDiffOn (𝓘(ℝ, Euc (4 - k.1))) (𝓘(ℝ, Euc 4)) ∞ (ascMap₀ m j) (ascU₀ m j)) ∧
      (∀ m j, Set.InjOn (ascMap₀ m j) (ascU₀ m j)) ∧
      (∀ m j, ∀ v ∈ ascU₀ m j, (ascMap₀ m j v).1.1 ∈ S.ascendingWindow m) := by
  classical
  intro _
  obtain ⟨hdn, hup⟩ := exists_wallTrapped_flowed_spheres_on_intermediateLevel S k
  let eDn : ∀ n, Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n) →
      {p : CappedInterior U // p ∈ S.slabCritSet ⟨k.1 + 1, by omega⟩ n} := fun n i =>
    let p := ((S.slabCritSet_finite ⟨k.1 + 1, by omega⟩ n).toFinset.equivFin.symm i)
    ⟨p.1, (S.slabCritSet_finite ⟨k.1 + 1, by omega⟩ n).mem_toFinset.mp p.2⟩
  let eUp : ∀ m, Fin (S.slabCount ⟨k.1, by omega⟩ m) →
      {q : CappedInterior U // q ∈ S.slabCritSet ⟨k.1, by omega⟩ m} := fun m j =>
    let q := ((S.slabCritSet_finite ⟨k.1, by omega⟩ m).toFinset.equivFin.symm j)
    ⟨q.1, (S.slabCritSet_finite ⟨k.1, by omega⟩ m).mem_toFinset.mp q.2⟩
  have hdn_ch : ∀ n i, ∃ (σ : Euc k.1 → S.intermediateLevel k) (U_σ : Set (Euc k.1)),
      IsOpen U_σ ∧ Metric.closedBall (0 : Euc k.1) 1 ⊆ U_σ ∧
      ContMDiffOn (𝓘(ℝ, Euc k.1)) (𝓘(ℝ, Euc 4)) ∞ σ U_σ ∧
      Set.InjOn σ U_σ ∧ ∀ u ∈ U_σ, (σ u).1.1 ∈ S.descendingWindow n := fun n i => by
    obtain ⟨σ, U_σ, h1, h2, h3, h4, h5⟩ := hdn n (eDn n i).1 (eDn n i).2
    exact ⟨σ 0, U_σ 0, h1 0, h2 0, h3 0, h4 0, h5 0⟩
  have hup_ch : ∀ m j, ∃ (τ : Euc (4 - k.1) → S.intermediateLevel k) (U_τ : Set (Euc (4 - k.1))),
      IsOpen U_τ ∧ Metric.closedBall (0 : Euc (4 - k.1)) 1 ⊆ U_τ ∧
      ContMDiffOn (𝓘(ℝ, Euc (4 - k.1))) (𝓘(ℝ, Euc 4)) ∞ τ U_τ ∧
      Set.InjOn τ U_τ ∧ ∀ v ∈ U_τ, (τ v).1.1 ∈ S.ascendingWindow m := fun m j => by
    obtain ⟨τ, U_τ, h1, h2, h3, h4, h5⟩ := hup m (eUp m j).1 (eUp m j).2
    exact ⟨τ 0, U_τ 0, h1 0, h2 0, h3 0, h4 0, h5 0⟩
  refine ⟨fun n i => (hdn_ch n i).choose,
    fun _ _ => Metric.closedBall 0 1,
    fun n i => (hdn_ch n i).choose_spec.choose,
    fun m j => (hup_ch m j).choose,
    fun _ _ => Metric.closedBall 0 1,
    fun m j => (hup_ch m j).choose_spec.choose,
    fun _ _ => isCompact_closedBall _ _,
    fun n i => (hdn_ch n i).choose_spec.choose_spec.1,
    fun n i => (hdn_ch n i).choose_spec.choose_spec.2.1,
    fun n i => (hdn_ch n i).choose_spec.choose_spec.2.2.1,
    fun n i => (hdn_ch n i).choose_spec.choose_spec.2.2.2.1,
    fun n i => (hdn_ch n i).choose_spec.choose_spec.2.2.2.2,
    fun _ _ => isCompact_closedBall _ _,
    fun m j => (hup_ch m j).choose_spec.choose_spec.1,
    fun m j => (hup_ch m j).choose_spec.choose_spec.2.1,
    fun m j => (hup_ch m j).choose_spec.choose_spec.2.2.1,
    fun m j => (hup_ch m j).choose_spec.choose_spec.2.2.2.1,
    fun m j => (hup_ch m j).choose_spec.choose_spec.2.2.2.2⟩

end IntermediateLevelSphereTransport

/-! ## Part 3 — UNCONDITIONAL Global Infinite-Slab Exact Spread-2 Kupka–Smale Perturbation -/

section GlobalSpreadTwoKupkaSmale5D

/-- Symmetry of manifold transversality (`IsManifoldTransverseAt m α β x y ↔ IsManifoldTransverseAt m β α y x`). -/
theorem isManifoldTransverseAt_symm {m₁ m₂ m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc m) M]
    {α : Euc m₁ → M} {β : Euc m₂ → M} {x : Euc m₁} {y : Euc m₂}
    (htr : IsManifoldTransverseAt m α β x y) :
    IsManifoldTransverseAt m β α y x := fun hEq => by
  have h := htr hEq.symm
  simpa [hEq, sup_comm] using h

/-- **Diffeomorphism Invariance of Manifold Transversality**:
For ANY global `C^∞` diffeomorphism `H : M ≃ₜ M` on a smooth `m`-manifold `M`, composing both maps
with `H` preserves `IsManifoldTransverseAt m`! -/
theorem isManifoldTransverseAt_comp_diffeo {m₁ m₂ m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓘(ℝ, Euc m)) ∞ M]
    {H : M ≃ₜ M}
    (hH_sm : ContMDiff (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ H)
    (hHs_sm : ContMDiff (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ H.symm)
    {α : Euc m₁ → M} {β : Euc m₂ → M} {x : Euc m₁} {y : Euc m₂}
    (hα : ContMDiffAt (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc m)) ∞ α x)
    (hβ : ContMDiffAt (𝓘(ℝ, Euc m₂)) (𝓘(ℝ, Euc m)) ∞ β y)
    (htr : IsManifoldTransverseAt m α β x y) :
    IsManifoldTransverseAt m (H ∘ α) (H ∘ β) x y := by
  intro hEqH
  have hEq : α x = β y := H.injective hEqH
  have hspan0 := htr hEq
  let e₁ := chartAt (Euc m) (α x)
  let e₂ := chartAt (Euc m) (H (α x))
  have he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc m)) (n := ∞) (α x)
  have he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc m)) (n := ∞) (H (α x))
  have hx₁ : α x ∈ e₁.source := mem_chart_source (Euc m) (α x)
  have hx₂ : H (α x) ∈ e₂.source := mem_chart_source (Euc m) (H (α x))
  have hfwd_cd : ContDiffAt ℝ ∞ (e₂ ∘ H ∘ e₁.symm) (e₁ (α x)) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ e₁.symm (e₁ (α x)) :=
      (contMDiffOn_symm_of_mem_maximalAtlas he₁).contMDiffAt (e₁.open_target.mem_nhds (e₁.map_source hx₁))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ H (e₁.symm (e₁ (α x))) := hH_sm.contMDiffAt
    have h3 : ContMDiffAt (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ e₂ (H (e₁.symm (e₁ (α x)))) :=
      (contMDiffOn_of_mem_maximalAtlas he₂).contMDiffAt
        (e₂.open_source.mem_nhds (by rwa [e₁.left_inv hx₁]))
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp (e₁ (α x)) (h2.comp (e₁ (α x)) h1))
  have hinv_cd : ContDiffAt ℝ ∞ (e₁ ∘ H.symm ∘ e₂.symm) (e₂ (H (α x))) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ e₂.symm (e₂ (H (α x))) :=
      (contMDiffOn_symm_of_mem_maximalAtlas he₂).contMDiffAt (e₂.open_target.mem_nhds (e₂.map_source hx₂))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ H.symm (e₂.symm (e₂ (H (α x)))) := hHs_sm.contMDiffAt
    have h3 : ContMDiffAt (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ e₁ (H.symm (e₂.symm (e₂ (H (α x))))) :=
      (contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt
        (e₁.open_source.mem_nhds (by rw [e₂.left_inv hx₂, H.symm_apply_apply]; exact hx₁))
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp (e₂ (H (α x))) (h2.comp (e₂ (H (α x))) h1))
  let L : Euc m →L[ℝ] Euc m := fderiv ℝ (e₂ ∘ H ∘ e₁.symm) (e₁ (α x))
  let Linv : Euc m →L[ℝ] Euc m := fderiv ℝ (e₁ ∘ H.symm ∘ e₂.symm) (e₂ (H (α x)))
  have hLLinv : L.comp Linv = ContinuousLinearMap.id ℝ (Euc m) := by
    have hev : (e₂ ∘ H ∘ e₁.symm) ∘ (e₁ ∘ H.symm ∘ e₂.symm) =ᶠ[𝓝 (e₂ (H (α x)))] id := by
      have hopen : IsOpen (e₂.target ∩ e₂.symm ⁻¹' (H.symm ⁻¹' e₁.source)) :=
        e₂.continuousOn_symm.isOpen_inter_preimage e₂.open_target
          (e₁.open_source.preimage H.symm.continuous)
      have hmem : e₂ (H (α x)) ∈ e₂.target ∩ e₂.symm ⁻¹' (H.symm ⁻¹' e₁.source) :=
        ⟨e₂.map_source hx₂, by
          simp only [Set.mem_preimage, e₂.left_inv hx₂, H.symm_apply_apply]; exact hx₁⟩
      filter_upwards [hopen.mem_nhds hmem] with u hu
      simp only [Function.comp_apply, id_eq]
      rw [e₁.left_inv hu.2, H.apply_symm_apply, e₂.right_inv hu.1]
    have h1 : HasFDerivAt (e₂ ∘ H ∘ e₁.symm) L ((e₁ ∘ H.symm ∘ e₂.symm) (e₂ (H (α x)))) := by
      simpa [Function.comp_apply, e₂.left_inv hx₂, H.symm_apply_apply] using
        (hfwd_cd.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (e₁ ∘ H.symm ∘ e₂.symm) Linv (e₂ (H (α x))) :=
      (hinv_cd.differentiableAt (by simp)).hasFDerivAt
    exact ((h1.comp (e₂ (H (α x))) h2).congr_of_eventuallyEq hev.symm).unique
      (hasFDerivAt_id (e₂ (H (α x))))
  have hL_surj : Function.Surjective L := fun w => ⟨Linv w, by
    simpa using DFunLike.congr_fun hLLinv w⟩
  have hα_d : DifferentiableAt ℝ (e₁ ∘ α) x :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt (e₁.open_source.mem_nhds hx₁)).comp x hα)).differentiableAt
      (by simp)
  have hβ_d : DifferentiableAt ℝ (e₁ ∘ β) y :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt
        (e₁.open_source.mem_nhds (hEq ▸ hx₁))).comp y hβ)).differentiableAt (by simp)
  have hfd_α : fderiv ℝ (e₂ ∘ (H ∘ α)) x = L.comp (fderiv ℝ (e₁ ∘ α) x) := by
    have hev : (e₂ ∘ (H ∘ α)) =ᶠ[𝓝 x] (e₂ ∘ H ∘ e₁.symm) ∘ (e₁ ∘ α) := by
      filter_upwards [hα.continuousAt.preimage_mem_nhds (e₁.open_source.mem_nhds hx₁)] with z hz
      simp only [Function.comp_apply, e₁.left_inv hz]
    exact (((hfwd_cd.differentiableAt (by simp)).hasFDerivAt.comp x hα_d.hasFDerivAt).congr_of_eventuallyEq hev).fderiv
  have hfd_β : fderiv ℝ (e₂ ∘ (H ∘ β)) y = L.comp (fderiv ℝ (e₁ ∘ β) y) := by
    have hev : (e₂ ∘ (H ∘ β)) =ᶠ[𝓝 y] (e₂ ∘ H ∘ e₁.symm) ∘ (e₁ ∘ β) := by
      filter_upwards [hβ.continuousAt.preimage_mem_nhds (e₁.open_source.mem_nhds (hEq ▸ hx₁))] with z hz
      simp only [Function.comp_apply, e₁.left_inv hz]
    have htr_β : HasFDerivAt (e₂ ∘ H ∘ e₁.symm) L (e₁ (β y)) := by
      rw [← hEq]; exact (hfwd_cd.differentiableAt (by simp)).hasFDerivAt
    exact ((htr_β.comp y hβ_d.hasFDerivAt).congr_of_eventuallyEq hev).fderiv
  change LinearMap.range (fderiv ℝ (e₂ ∘ (H ∘ α)) x).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (e₂ ∘ (H ∘ β)) y).toLinearMap = ⊤
  rw [hfd_α, hfd_β]
  change LinearMap.range (L.toLinearMap.comp (fderiv ℝ (e₁ ∘ α) x).toLinearMap) ⊔
    LinearMap.range (L.toLinearMap.comp (fderiv ℝ (e₁ ∘ β) y).toLinearMap) = ⊤
  rw [LinearMap.range_comp, LinearMap.range_comp, ← Submodule.map_sup, hspan0,
    Submodule.map_top, LinearMap.range_eq_top.mpr hL_surj]

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- **UNCONDITIONAL Global Infinite-Slab Exact Spread-2 Kupka–Smale Perturbation**:
On ANY of the 5 smooth intermediate regular levels `M_k := S.intermediateLevel k` (`k : Fin 5`),
given ANY infinite `ℕ`-indexed families of smooth wall-trapped descending `k`-spheres `descMap₀ n i`
(trapped in `S.descendingWindow n`) and ascending `(4 - k)`-spheres `ascMap₀ m j` (trapped in
`S.ascendingWindow m`), constructs **UNCONDITIONALLY** for EVERY slab `n : ℕ`:
- a compact subset `K_supp n ⊆ S.descendingWindowOnLevel k n`,
- a global `C^∞` diffeomorphism `H_dn n : M_k ≃ₜ M_k` smoothly isotopic to `id` via `Φ_dn n`
  supported inside `K_supp n` (fixing `(K_supp n)ᶜ` pointwise, with ZERO infinite diffeomorphism
  composition and ZERO spread inflation!),
such that the perturbed descending spheres `descMap n i := H_dn n ∘ descMap₀ n i` satisfy:
1. `ContMDiffOn ∞ (descMap n i) (descU n i)` for ALL `n, i`,
2. **EXACT SHARP TRAPPING PRESERVED**: `(descMap n i x).1.1 ∈ S.descendingWindow n` for ALL `n, i`
   and `x ∈ descK n i`,
3. **GLOBAL INFINITE-SLAB TRANSVERSALITY**: `IsManifoldTransverseAt 4 (descMap n i) (ascMap₀ m j) x y`
   for ALL `n, m : ℕ`, `i, j`, `x ∈ descK n i`, `y ∈ ascK m j`,
4. **GLOBAL FINITENESS**: finite transverse intersection set for ALL `n, m : ℕ`, `i, j`,
5. **EXACT SPREAD-2 DISJOINTNESS & VANISHING**: for EVERY `n, m : ℕ` with `2 < |m - n|` and EVERY
   `orient : SmoothOrientation 4 (S.intermediateLevel k)`, `Disjoint` and `signedInterCount4D = 0`! -/
theorem exists_global_spreadTwo_kupkaSmale_on_intermediateLevel
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (k : Fin 5)
    {A B : ℕ → ℕ}
    {descMap₀ : ∀ n : ℕ, Fin (A n) → Euc k.1 → S.intermediateLevel k}
    {descK descU : ∀ n : ℕ, Fin (A n) → Set (Euc k.1)}
    (hdescK_cpt : ∀ n i, IsCompact (descK n i))
    (hdescU_open : ∀ n i, IsOpen (descU n i))
    (hdescK_sub : ∀ n i, descK n i ⊆ descU n i)
    (hdesc_sm :
      let _ := S.intermediateLevelChartedSpace k
      ∀ n i, ContMDiffOn (𝓘(ℝ, Euc k.1)) (𝓘(ℝ, Euc 4)) ∞ (descMap₀ n i) (descU n i))
    (hdesc_trap : ∀ n i, ∀ x ∈ descK n i, (descMap₀ n i x).1.1 ∈ S.descendingWindow n)
    {ascMap₀ : ∀ m : ℕ, Fin (B m) → Euc (4 - k.1) → S.intermediateLevel k}
    {ascK ascU : ∀ m : ℕ, Fin (B m) → Set (Euc (4 - k.1))}
    (hascK_cpt : ∀ m j, IsCompact (ascK m j))
    (hascU_open : ∀ m j, IsOpen (ascU m j))
    (hascK_sub : ∀ m j, ascK m j ⊆ ascU m j)
    (hasc_sm :
      let _ := S.intermediateLevelChartedSpace k
      ∀ m j, ContMDiffOn (𝓘(ℝ, Euc (4 - k.1))) (𝓘(ℝ, Euc 4)) ∞ (ascMap₀ m j) (ascU m j))
    (hasc_trap : ∀ m j, ∀ y ∈ ascK m j, (ascMap₀ m j y).1.1 ∈ S.ascendingWindow m) :
    let _ := S.intermediateLevelChartedSpace k
    let _ := S.intermediateLevel_isManifold k
    ∃ (K_supp : ℕ → Set (S.intermediateLevel k))
      (H_dn : ℕ → S.intermediateLevel k ≃ₜ S.intermediateLevel k)
      (Φ_dn : ℕ → ℝ → S.intermediateLevel k → S.intermediateLevel k),
      (∀ n, IsCompact (K_supp n)) ∧
      (∀ n, K_supp n ⊆ S.descendingWindowOnLevel k n) ∧
      (∀ n, ContMDiff (𝓘(ℝ, Euc 4)) (𝓘(ℝ, Euc 4)) ∞ (H_dn n)) ∧
      (∀ n, ContMDiff (𝓘(ℝ, Euc 4)) (𝓘(ℝ, Euc 4)) ∞ (H_dn n).symm) ∧
      (∀ n, ∀ z ∉ K_supp n, H_dn n z = z) ∧
      (∀ n z, Φ_dn n 0 z = z) ∧
      (∀ n z, Φ_dn n 1 z = H_dn n z) ∧
      (∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc 4))) (𝓘(ℝ, Euc 4)) ∞ (Function.uncurry (Φ_dn n))) ∧
      (∀ n t, ∀ z ∉ K_supp n, Φ_dn n t z = z) ∧
      (∀ n i, ContMDiffOn (𝓘(ℝ, Euc k.1)) (𝓘(ℝ, Euc 4)) ∞ (H_dn n ∘ descMap₀ n i) (descU n i)) ∧
      (∀ n i, ∀ x ∈ descK n i, ((H_dn n ∘ descMap₀ n i) x).1.1 ∈ S.descendingWindow n) ∧
      (∀ (n : ℕ) (i : Fin (A n)) (m : ℕ) (j : Fin (B m)),
        ∀ x ∈ descK n i, ∀ y ∈ ascK m j,
          IsManifoldTransverseAt 4 (H_dn n ∘ descMap₀ n i) (ascMap₀ m j) x y) ∧
      (∀ (n : ℕ) (i : Fin (A n)) (m : ℕ) (j : Fin (B m)),
        {p : Euc k.1 × Euc (4 - k.1) |
          p.1 ∈ descK n i ∧ p.2 ∈ ascK m j ∧ H_dn n (descMap₀ n i p.1) = ascMap₀ m j p.2}.Finite) ∧
      (∀ (n : ℕ) (i : Fin (A n)) (m : ℕ) (j : Fin (B m)),
        (2 : ℤ) < |(m : ℤ) - (n : ℤ)| →
        ∀ (orient : SmoothOrientation 4 (S.intermediateLevel k)),
          Disjoint ((H_dn n ∘ descMap₀ n i) '' descK n i) (ascMap₀ m j '' ascK m j) ∧
          signedInterCount4D orient (show k.1 + (4 - k.1) = 4 by omega)
            (H_dn n ∘ descMap₀ n i) (ascMap₀ m j) (descK n i) (ascK m j) = 0) := by
  classical
  let _ := S.intermediateLevelChartedSpace k
  let _ := S.intermediateLevel_isManifold k
  -- Step 1: For EACH slab `n : ℕ` independently, perturb `descMap₀ n` inside `S.descendingWindowOnLevel k n`
  -- against the FINITE collection of nearby ascending spheres `m ∈ Finset.Icc (n - 2) (n + 2)`!
  have hper_slab : ∀ n : ℕ,
      ∃ (K_s : Set (S.intermediateLevel k))
        (H_d : S.intermediateLevel k ≃ₜ S.intermediateLevel k)
        (Φ_d : ℝ → S.intermediateLevel k → S.intermediateLevel k),
        IsCompact K_s ∧ K_s ⊆ S.descendingWindowOnLevel k n ∧
        ContMDiff (𝓘(ℝ, Euc 4)) (𝓘(ℝ, Euc 4)) ∞ H_d ∧
        ContMDiff (𝓘(ℝ, Euc 4)) (𝓘(ℝ, Euc 4)) ∞ H_d.symm ∧
        (∀ z ∉ K_s, H_d z = z) ∧
        (∀ z, Φ_d 0 z = z) ∧ (∀ z, Φ_d 1 z = H_d z) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc 4))) (𝓘(ℝ, Euc 4)) ∞ (Function.uncurry Φ_d) ∧
        (∀ t, ∀ z ∉ K_s, Φ_d t z = z) ∧
        (∀ i, ∀ x ∈ descK n i, ((H_d ∘ descMap₀ n i) x).1.1 ∈ S.descendingWindow n) ∧
        (∀ (i : Fin (A n)) (m : ℕ) (j : Fin (B m)),
          ∀ x ∈ descK n i, ∀ y ∈ ascK m j,
            IsManifoldTransverseAt 4 (H_d ∘ descMap₀ n i) (ascMap₀ m j) x y) := by
    intro n
    let In : Finset ℕ := Finset.Icc (n - 2) (n + 2)
    let IdxAsc : Type := Σ m : In, Fin (B m.1)
    let eqvAsc : IdxAsc ≃ Fin (Fintype.card IdxAsc) := Fintype.equivFin IdxAsc
    let α_near : Fin (Fintype.card IdxAsc) → Euc (4 - k.1) → S.intermediateLevel k :=
      fun idx => ascMap₀ (eqvAsc.symm idx).1.1 (eqvAsc.symm idx).2
    let KA_near : Fin (Fintype.card IdxAsc) → Set (Euc (4 - k.1)) :=
      fun idx => ascK (eqvAsc.symm idx).1.1 (eqvAsc.symm idx).2
    let UA_near : Fin (Fintype.card IdxAsc) → Set (Euc (4 - k.1)) :=
      fun idx => ascU (eqvAsc.symm idx).1.1 (eqvAsc.symm idx).2
    have hKB_Ω : ∀ i : Fin (A n), descMap₀ n i '' descK n i ⊆ S.descendingWindowOnLevel k n := by
      intro i; rintro _ ⟨x, hx, rfl⟩; exact hdesc_trap n i x hx
    obtain ⟨K_s, H, Φ, hKs_cpt, hKs_Ω, hH_sm, hHs_sm, hH_fix, hΦ0, hΦ1, hΦ_sm, hΦ_fix, htr⟩ :=
      exists_transverse_diffeo_on_manifold (show (4 - k.1) + k.1 = 4 by omega)
        (α := α_near) (KA := KA_near) (UA := UA_near)
        (fun idx => hascK_cpt _ _) (fun idx => hascU_open _ _) (fun idx => hascK_sub _ _)
        (fun idx => hasc_sm _ _)
        (β := descMap₀ n) (KB := descK n) (UB := descU n)
        (hdescK_cpt n) (hdescU_open n) (hdescK_sub n) (hdesc_sm n)
        (S.isOpen_descendingWindowOnLevel k n) hKB_Ω
    let H_d : S.intermediateLevel k ≃ₜ S.intermediateLevel k := H.symm
    let Φ_d : ℝ → S.intermediateLevel k → S.intermediateLevel k := fun t z => H.symm (Φ (1 - t) z)
    have hHd_fix : ∀ z ∉ K_s, H_d z = z := fun z hz => by
      have h1 : H z = z := hH_fix z hz
      have h2 := congrArg H.symm h1
      simpa [H_d] using h2.symm
    have hHd_inv_Ω : ∀ z ∈ S.descendingWindowOnLevel k n, H_d z ∈ S.descendingWindowOnLevel k n := by
      intro z hz
      by_contra hnot
      have hnotK : H_d z ∉ K_s := fun h => hnot (hKs_Ω h)
      have hfix : H (H_d z) = H_d z := hH_fix (H_d z) hnotK
      have hEq : z = H_d z := (H.apply_symm_apply z).symm.trans hfix
      exact hnot (hEq ▸ hz)
    have hHd_trap : ∀ i, ∀ x ∈ descK n i, ((H_d ∘ descMap₀ n i) x).1.1 ∈ S.descendingWindow n :=
      fun i x hx => hHd_inv_Ω (descMap₀ n i x) (hdesc_trap n i x hx)
    refine ⟨K_s, H_d, Φ_d, hKs_cpt, hKs_Ω, hHs_sm, hH_sm, hHd_fix,
      fun z => by dsimp only [Φ_d]; rw [sub_zero, hΦ1, H.symm_apply_apply],
      fun z => by dsimp only [Φ_d]; rw [sub_self, hΦ0],
      hHs_sm.comp (hΦ_sm.comp (((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)),
      fun t z hz => by dsimp only [Φ_d]; rw [hΦ_fix (1 - t) z hz]; exact hHd_fix z hz,
      hHd_trap, ?_⟩
    intro i m j x hx y hy
    by_cases hsp : (2 : ℤ) < |(m : ℤ) - (n : ℤ)|
    · -- Beyond spread 2: disjoint windows, hence vacuously transverse!
      intro hEq
      have hdisj := S.disjoint_descendingWindowOnLevel_ascendingWindowOnLevel k hsp
      exact False.elim (Set.disjoint_left.mp hdisj (hHd_trap i x hx) (hEq ▸ hasc_trap m j y hy))
    · -- Within spread 2 (`m ∈ Finset.Icc (n - 2) (n + 2)`): invert `H` on `htr` and apply symmetry!
      have hle2 : |(m : ℤ) - (n : ℤ)| ≤ 2 := not_lt.mp hsp
      rw [abs_le] at hle2
      have hm_In : m ∈ In := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      let idx : Fin (Fintype.card IdxAsc) := eqvAsc ⟨⟨m, hm_In⟩, j⟩
      have hidx_eq : eqvAsc.symm idx = ⟨⟨m, hm_In⟩, j⟩ := eqvAsc.symm_apply_apply _
      have htr_raw := htr idx i y (by dsimp [KA_near]; rw [hidx_eq]; exact hy) x hx
      have hα_eq : α_near idx = ascMap₀ m j := by
        dsimp [α_near]; rw [hidx_eq]
      rw [hα_eq] at htr_raw
      have hα_at : ContMDiffAt (𝓘(ℝ, Euc (4 - k.1))) (𝓘(ℝ, Euc 4)) ∞ (H ∘ ascMap₀ m j) y :=
        hH_sm.contMDiffAt.comp y ((hasc_sm m j).contMDiffAt ((hascU_open m j).mem_nhds (hascK_sub m j hy)))
      have hβ_at : ContMDiffAt (𝓘(ℝ, Euc k.1)) (𝓘(ℝ, Euc 4)) ∞ (descMap₀ n i) x :=
        (hdesc_sm n i).contMDiffAt ((hdescU_open n i).mem_nhds (hdescK_sub n i hx))
      have htr_inv := isManifoldTransverseAt_comp_diffeo hHs_sm hH_sm hα_at hβ_at htr_raw
      have hcomp_id : H.symm ∘ (H ∘ ascMap₀ m j) = ascMap₀ m j := funext fun z => H.symm_apply_apply _
      rw [hcomp_id] at htr_inv
      exact isManifoldTransverseAt_symm htr_inv
  choose K_supp H_dn Φ_dn hK_cpt hK_Ω hH_sm hHs_sm hH_fix hΦ0 hΦ1 hΦ_sm hΦ_fix htrap htr using hper_slab
  refine ⟨K_supp, H_dn, Φ_dn, hK_cpt, hK_Ω, hH_sm, hHs_sm, hH_fix, hΦ0, hΦ1, hΦ_sm, hΦ_fix,
    fun n i => (hH_sm n).comp_contMDiffOn (hdesc_sm n i), htrap, htr, ?_, ?_⟩
  · intro n i m j
    exact finite_manifold_transverse_intersections (show k.1 + (4 - k.1) = 4 by omega)
      (hdescK_cpt n i) (hdescU_open n i) (hdescK_sub n i) ((hH_sm n).comp_contMDiffOn (hdesc_sm n i))
      (hascK_cpt m j) (hascU_open m j) (hascK_sub m j) (hasc_sm m j) (htr n i m j)
  · intro n i m j hsp orient
    exact morse_incidence_vanishes_beyond_spread_two S k (show k.1 + (4 - k.1) = 4 by omega)
      orient (htrap n i) (hasc_trap m j) hsp

/-- **MASTER UNCONDITIONAL 5-LEVEL TRANSVERSE WALL-TRAPPED MORSE SPHERE THEOREM**:
Chains **Part 1** (`inducedIntermediateLevelOrientation_of_base`), **Part 2**
(`exists_wallTrapped_slabCount_spheres_on_intermediateLevel`), and **Part 3**
(`exists_global_spreadTwo_kupkaSmale_on_intermediateLevel`) directly from ONLY `(S, orientP)`,
delivering on ALL FIVE intermediate smooth 4-manifolds `M_{1/2}..M_{9/2}` simultaneously:
1. Canonical induced 4D smooth orientations `orient k : SmoothOrientation 4 (S.intermediateLevel k)`,
2. Exact `slabCount`-indexed smooth injective wall-trapped descending/ascending sphere charts
   `descMap k n i` (trapped in `S.descendingWindow n`) and `ascMap k m j` (trapped in
   `S.ascendingWindow m`) on `Metric.closedBall 0 1 ⊆ U`,
3. Global infinite-slab transversality & finite intersections for EVERY `(k, n, i, m, j)`, AND
4. Exact spread-2 disjointness & vanishing of `signedInterCount4D (orient k)` for `2 < |m - n|`! -/
theorem exists_unconditional_global_transverse_morse_spheres_all_levels
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (orientP : SmoothOrientation 4 P) :
    ∃ (descMap : ∀ (k : Fin 5) (n : ℕ), Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n) → Euc k.1 → S.intermediateLevel k)
      (descK descU : ∀ (k : Fin 5) (n : ℕ), Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n) → Set (Euc k.1))
      (ascMap : ∀ (k : Fin 5) (m : ℕ), Fin (S.slabCount ⟨k.1, by omega⟩ m) → Euc (4 - k.1) → S.intermediateLevel k)
      (ascK ascU : ∀ (k : Fin 5) (m : ℕ), Fin (S.slabCount ⟨k.1, by omega⟩ m) → Set (Euc (4 - k.1))),
      (∀ k n i, IsCompact (descK k n i)) ∧
      (∀ k n i, IsOpen (descU k n i)) ∧
      (∀ k n i, descK k n i ⊆ descU k n i) ∧
      (∀ k n i, let _ := S.intermediateLevelChartedSpace k
        ContMDiffOn (𝓘(ℝ, Euc k.1)) (𝓘(ℝ, Euc 4)) ∞ (descMap k n i) (descU k n i)) ∧
      (∀ k n i, Set.InjOn (descMap k n i) (descU k n i)) ∧
      (∀ k n i, ∀ x ∈ descK k n i, (descMap k n i x).1.1 ∈ S.descendingWindow n) ∧
      (∀ k m j, IsCompact (ascK k m j)) ∧
      (∀ k m j, IsOpen (ascU k m j)) ∧
      (∀ k m j, ascK k m j ⊆ ascU k m j) ∧
      (∀ k m j, let _ := S.intermediateLevelChartedSpace k
        ContMDiffOn (𝓘(ℝ, Euc (4 - k.1))) (𝓘(ℝ, Euc 4)) ∞ (ascMap k m j) (ascU k m j)) ∧
      (∀ k m j, Set.InjOn (ascMap k m j) (ascU k m j)) ∧
      (∀ k m j, ∀ y ∈ ascK k m j, (ascMap k m j y).1.1 ∈ S.ascendingWindow m) ∧
      (∀ k n i m j, let _ := S.intermediateLevelChartedSpace k
        ∀ x ∈ descK k n i, ∀ y ∈ ascK k m j,
          IsManifoldTransverseAt 4 (descMap k n i) (ascMap k m j) x y) ∧
      (∀ k n i m j,
        {p : Euc k.1 × Euc (4 - k.1) |
          p.1 ∈ descK k n i ∧ p.2 ∈ ascK k m j ∧ descMap k n i p.1 = ascMap k m j p.2}.Finite) ∧
      (∀ (k : Fin 5) (n : ℕ) (i : Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n))
        (m : ℕ) (j : Fin (S.slabCount ⟨k.1, by omega⟩ m)), (2 : ℤ) < |(m : ℤ) - (n : ℤ)| →
        let _ := S.intermediateLevelChartedSpace k
        let _ := S.intermediateLevel_isManifold k
        Disjoint (descMap k n i '' descK k n i) (ascMap k m j '' ascK k m j) ∧
        signedInterCount4D (inducedIntermediateLevelOrientation_of_base S orientP k) (by omega)
          (descMap k n i) (ascMap k m j) (descK k n i) (ascK k m j) = 0) := by
  classical
  have hlevel : ∀ k : Fin 5,
      ∃ (dM : ∀ n, Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n) → Euc k.1 → S.intermediateLevel k)
        (dK dU : ∀ n, Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n) → Set (Euc k.1))
        (aM : ∀ m, Fin (S.slabCount ⟨k.1, by omega⟩ m) → Euc (4 - k.1) → S.intermediateLevel k)
        (aK aU : ∀ m, Fin (S.slabCount ⟨k.1, by omega⟩ m) → Set (Euc (4 - k.1))),
        (∀ n i, IsCompact (dK n i)) ∧ (∀ n i, IsOpen (dU n i)) ∧ (∀ n i, dK n i ⊆ dU n i) ∧
        (∀ n i, let _ := S.intermediateLevelChartedSpace k
          ContMDiffOn (𝓘(ℝ, Euc k.1)) (𝓘(ℝ, Euc 4)) ∞ (dM n i) (dU n i)) ∧
        (∀ n i, Set.InjOn (dM n i) (dU n i)) ∧
        (∀ n i, ∀ x ∈ dK n i, (dM n i x).1.1 ∈ S.descendingWindow n) ∧
        (∀ m j, IsCompact (aK m j)) ∧ (∀ m j, IsOpen (aU m j)) ∧ (∀ m j, aK m j ⊆ aU m j) ∧
        (∀ m j, let _ := S.intermediateLevelChartedSpace k
          ContMDiffOn (𝓘(ℝ, Euc (4 - k.1))) (𝓘(ℝ, Euc 4)) ∞ (aM m j) (aU m j)) ∧
        (∀ m j, Set.InjOn (aM m j) (aU m j)) ∧
        (∀ m j, ∀ y ∈ aK m j, (aM m j y).1.1 ∈ S.ascendingWindow m) ∧
        (∀ n i m j, let _ := S.intermediateLevelChartedSpace k
          ∀ x ∈ dK n i, ∀ y ∈ aK m j, IsManifoldTransverseAt 4 (dM n i) (aM m j) x y) ∧
        (∀ n i m j, {p : Euc k.1 × Euc (4 - k.1) | p.1 ∈ dK n i ∧ p.2 ∈ aK m j ∧ dM n i p.1 = aM m j p.2}.Finite) ∧
        (∀ (n : ℕ) (i : Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n))
          (m : ℕ) (j : Fin (S.slabCount ⟨k.1, by omega⟩ m)), (2 : ℤ) < |(m : ℤ) - (n : ℤ)| →
          let _ := S.intermediateLevelChartedSpace k
          let _ := S.intermediateLevel_isManifold k
          Disjoint (dM n i '' dK n i) (aM m j '' aK m j) ∧
          signedInterCount4D (inducedIntermediateLevelOrientation_of_base S orientP k) (by omega)
            (dM n i) (aM m j) (dK n i) (aK m j) = 0) := by
    intro k
    obtain ⟨dM₀, dK, dU, aM, aK, aU, hdK_cpt, hdU_open, hdK_sub, hd_sm, hd_inj, hd_trap,
      haK_cpt, haU_open, haK_sub, ha_sm, ha_inj, ha_trap⟩ :=
      exists_wallTrapped_slabCount_spheres_on_intermediateLevel S k
    obtain ⟨_, H_dn, _, _, _, _, _, _, _, _, _, _, hdP_sm, hdP_trap, htr, hfin, hsp2⟩ :=
      exists_global_spreadTwo_kupkaSmale_on_intermediateLevel S k hdK_cpt hdU_open hdK_sub hd_sm
        (fun n i x hx => hd_trap n i x (hdK_sub n i hx))
        haK_cpt haU_open haK_sub ha_sm (fun m j y hy => ha_trap m j y (haK_sub m j hy))
    refine ⟨fun n i => H_dn n ∘ dM₀ n i, dK, dU, aM, aK, aU,
      hdK_cpt, hdU_open, hdK_sub, hdP_sm,
      fun n i x₁ hx₁ x₂ hx₂ hEq => hd_inj n i hx₁ hx₂ ((H_dn n).injective hEq),
      hdP_trap, haK_cpt, haU_open, haK_sub, ha_sm, ha_inj,
      fun m j y hy => ha_trap m j y (haK_sub m j hy), htr, hfin,
      fun n i m j hsp => hsp2 n i m j hsp (inducedIntermediateLevelOrientation_of_base S orientP k)⟩
  choose descMap descK descU ascMap ascK ascU h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 using hlevel
  exact ⟨descMap, descK, descU, ascMap, ascK, ascU,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

end GlobalSpreadTwoKupkaSmale5D

/-! ## Part 4 — Orientation-Preserving Diffeo Invariance, Assembly Bridges, Folded Spheres & Non-Vacuity -/

section AssemblyBridgesAndNonVacuity

/-! ### Part 4A — Orientation-Preserving Diffeomorphism Invariance of `signedInterCount4D` -/

/-- A global `C^∞` diffeomorphism `H : M ≃ₜ M` is orientation-preserving with respect to
`orient : SmoothOrientation m M` if for every `p : M`, `orient.chartSign` transforms by the
Jacobian determinant sign of `chartAt (H p) ∘ H ∘ (chartAt p)⁻¹`! -/
def IsOrientPreservingDiffeo {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓘(ℝ, Euc m)) ∞ M]
    (orient : SmoothOrientation m M) (H : M ≃ₜ M) : Prop :=
  ContMDiff (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ H ∧
  ContMDiff (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ H.symm ∧
  ∀ p : M,
    let e₁ := chartAt (Euc m) p
    let e₂ := chartAt (Euc m) (H p)
    orient.chartSign e₂ (H p) =
      (if 0 < LinearMap.det (fderiv ℝ (e₂ ∘ H ∘ e₁.symm) (e₁ p)).toLinearMap then (1 : ℤ) else -1) *
        orient.chartSign e₁ p

private lemma orientSign_mul_transverseSign_det {a d : ℝ} (ha : a ≠ 0) :
    (if 0 < a * d then (1 : ℤ) else if a * d < 0 then -1 else 0) =
      orientSign a * (if 0 < d then (1 : ℤ) else if d < 0 then -1 else 0) := by
  unfold orientSign
  rcases lt_or_gt_of_ne ha with ha_lt | ha_gt
  · have hnot : ¬ 0 < a := not_lt.mpr ha_lt.le
    simp only [hnot, ↓reduceIte, neg_one_mul]
    rcases lt_trichotomy d 0 with hd_lt | rfl | hd_gt
    · have hpos : 0 < a * d := mul_pos_of_neg_of_neg ha_lt hd_lt
      have hnd : ¬ 0 < d := not_lt.mpr hd_lt.le
      simp [hpos, hnd, hd_lt]
    · simp
    · have hneg : a * d < 0 := mul_neg_of_neg_of_pos ha_lt hd_gt
      have hnpos : ¬ 0 < a * d := not_lt.mpr hneg.le
      simp [hnpos, hneg, hd_gt]
  · simp only [ha_gt, ↓reduceIte, one_mul]
    rcases lt_trichotomy d 0 with hd_lt | rfl | hd_gt
    · have hneg : a * d < 0 := mul_neg_of_pos_of_neg ha_gt hd_lt
      have hnpos : ¬ 0 < a * d := not_lt.mpr hneg.le
      have hnd : ¬ 0 < d := not_lt.mpr hd_lt.le
      simp [hnpos, hneg, hnd, hd_lt]
    · simp
    · have hpos : 0 < a * d := mul_pos ha_gt hd_gt
      simp [hpos, hd_gt]

/-- Pointwise invariance of `manifoldTransverseSign` under any orientation-preserving `C^∞` diffeomorphism. -/
theorem manifoldTransverseSign_comp_orientPres_diffeo {m₁ m₂ m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓘(ℝ, Euc m)) ∞ M]
    (orient : SmoothOrientation m M) (hdim : m₁ + m₂ = m)
    {H : M ≃ₜ M} (hH : IsOrientPreservingDiffeo orient H)
    {α : Euc m₁ → M} {β : Euc m₂ → M} {x : Euc m₁} {y : Euc m₂}
    (hα : ContMDiffAt (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc m)) ∞ α x)
    (hβ : ContMDiffAt (𝓘(ℝ, Euc m₂)) (𝓘(ℝ, Euc m)) ∞ β y)
    (hxy : α x = β y) :
    manifoldTransverseSign orient hdim (H ∘ α) (H ∘ β) x y =
      manifoldTransverseSign orient hdim α β x y := by
  let e₁ := chartAt (Euc m) (α x)
  let e₂ := chartAt (Euc m) (H (α x))
  have he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc m)) (n := ∞) (α x)
  have he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc m)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc m)) (n := ∞) (H (α x))
  have hx₁ : α x ∈ e₁.source := mem_chart_source (Euc m) (α x)
  have hx₂ : H (α x) ∈ e₂.source := mem_chart_source (Euc m) (H (α x))
  have hfwd_cd : ContDiffAt ℝ ∞ (e₂ ∘ H ∘ e₁.symm) (e₁ (α x)) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ e₁.symm (e₁ (α x)) :=
      (contMDiffOn_symm_of_mem_maximalAtlas he₁).contMDiffAt (e₁.open_target.mem_nhds (e₁.map_source hx₁))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ H (e₁.symm (e₁ (α x))) := hH.1.contMDiffAt
    have h3 : ContMDiffAt (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ e₂ (H (e₁.symm (e₁ (α x)))) :=
      (contMDiffOn_of_mem_maximalAtlas he₂).contMDiffAt
        (e₂.open_source.mem_nhds (by rwa [e₁.left_inv hx₁]))
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp (e₁ (α x)) (h2.comp (e₁ (α x)) h1))
  have hinv_cd : ContDiffAt ℝ ∞ (e₁ ∘ H.symm ∘ e₂.symm) (e₂ (H (α x))) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ e₂.symm (e₂ (H (α x))) :=
      (contMDiffOn_symm_of_mem_maximalAtlas he₂).contMDiffAt (e₂.open_target.mem_nhds (e₂.map_source hx₂))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ H.symm (e₂.symm (e₂ (H (α x)))) := hH.2.1.contMDiffAt
    have h3 : ContMDiffAt (𝓘(ℝ, Euc m)) (𝓘(ℝ, Euc m)) ∞ e₁ (H.symm (e₂.symm (e₂ (H (α x))))) :=
      (contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt
        (e₁.open_source.mem_nhds (by rw [e₂.left_inv hx₂, H.symm_apply_apply]; exact hx₁))
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp (e₂ (H (α x))) (h2.comp (e₂ (H (α x))) h1))
  let L : Euc m →L[ℝ] Euc m := fderiv ℝ (e₂ ∘ H ∘ e₁.symm) (e₁ (α x))
  let Linv : Euc m →L[ℝ] Euc m := fderiv ℝ (e₁ ∘ H.symm ∘ e₂.symm) (e₂ (H (α x)))
  have hL_det_ne : LinearMap.det L.toLinearMap ≠ 0 := by
    have hev : (e₂ ∘ H ∘ e₁.symm) ∘ (e₁ ∘ H.symm ∘ e₂.symm) =ᶠ[𝓝 (e₂ (H (α x)))] id := by
      have hopen : IsOpen (e₂.target ∩ e₂.symm ⁻¹' (H.symm ⁻¹' e₁.source)) :=
        e₂.continuousOn_symm.isOpen_inter_preimage e₂.open_target
          (e₁.open_source.preimage H.symm.continuous)
      have hmem : e₂ (H (α x)) ∈ e₂.target ∩ e₂.symm ⁻¹' (H.symm ⁻¹' e₁.source) :=
        ⟨e₂.map_source hx₂, by
          simp only [Set.mem_preimage, e₂.left_inv hx₂, H.symm_apply_apply]; exact hx₁⟩
      filter_upwards [hopen.mem_nhds hmem] with u hu
      simp only [Function.comp_apply, id_eq]
      rw [e₁.left_inv hu.2, H.apply_symm_apply, e₂.right_inv hu.1]
    have h1 : HasFDerivAt (e₂ ∘ H ∘ e₁.symm) L ((e₁ ∘ H.symm ∘ e₂.symm) (e₂ (H (α x)))) := by
      simpa [Function.comp_apply, e₂.left_inv hx₂, H.symm_apply_apply] using
        (hfwd_cd.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (e₁ ∘ H.symm ∘ e₂.symm) Linv (e₂ (H (α x))) :=
      (hinv_cd.differentiableAt (by simp)).hasFDerivAt
    have hid : L.comp Linv = ContinuousLinearMap.id ℝ (Euc m) :=
      ((h1.comp (e₂ (H (α x))) h2).congr_of_eventuallyEq hev.symm).unique
        (hasFDerivAt_id (e₂ (H (α x))))
    intro h0
    have hdet := congrArg (fun A : Euc m →L[ℝ] Euc m => LinearMap.det A.toLinearMap) hid
    change LinearMap.det (L.toLinearMap.comp Linv.toLinearMap) =
      LinearMap.det (LinearMap.id : Euc m →ₗ[ℝ] Euc m) at hdet
    rw [LinearMap.det_comp, h0, zero_mul, LinearMap.det_id] at hdet
    exact zero_ne_one hdet
  have hα_d : DifferentiableAt ℝ (e₁ ∘ α) x :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt (e₁.open_source.mem_nhds hx₁)).comp x hα)).differentiableAt
      (by simp)
  have hβ_d : DifferentiableAt ℝ (e₁ ∘ β) y :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt
        (e₁.open_source.mem_nhds (hxy ▸ hx₁))).comp y hβ)).differentiableAt (by simp)
  have hfd_α : fderiv ℝ (e₂ ∘ (H ∘ α)) x = L.comp (fderiv ℝ (e₁ ∘ α) x) := by
    have hev : (e₂ ∘ (H ∘ α)) =ᶠ[𝓝 x] (e₂ ∘ H ∘ e₁.symm) ∘ (e₁ ∘ α) := by
      filter_upwards [hα.continuousAt.preimage_mem_nhds (e₁.open_source.mem_nhds hx₁)] with z hz
      simp only [Function.comp_apply, e₁.left_inv hz]
    exact (((hfwd_cd.differentiableAt (by simp)).hasFDerivAt.comp x hα_d.hasFDerivAt).congr_of_eventuallyEq hev).fderiv
  have hfd_β : fderiv ℝ (e₂ ∘ (H ∘ β)) y = L.comp (fderiv ℝ (e₁ ∘ β) y) := by
    have hev : (e₂ ∘ (H ∘ β)) =ᶠ[𝓝 y] (e₂ ∘ H ∘ e₁.symm) ∘ (e₁ ∘ β) := by
      filter_upwards [hβ.continuousAt.preimage_mem_nhds (e₁.open_source.mem_nhds (hxy ▸ hx₁))] with z hz
      simp only [Function.comp_apply, e₁.left_inv hz]
    have htr_β : HasFDerivAt (e₂ ∘ H ∘ e₁.symm) L (e₁ (β y)) := by
      rw [← hxy]; exact (hfwd_cd.differentiableAt (by simp)).hasFDerivAt
    exact ((htr_β.comp y hβ_d.hasFDerivAt).congr_of_eventuallyEq hev).fderiv
  have htd_eq : transverseDiffMap hdim (e₂ ∘ (H ∘ α)) (e₂ ∘ (H ∘ β)) x y =
      L.comp (transverseDiffMap hdim (e₁ ∘ α) (e₁ ∘ β) x y) := by
    ext z; simp [transverseDiffMap, hfd_α, hfd_β]
  have hts_eq : transverseSign hdim (e₂ ∘ (H ∘ α)) (e₂ ∘ (H ∘ β)) x y =
      orientSign (LinearMap.det L.toLinearMap) * transverseSign hdim (e₁ ∘ α) (e₁ ∘ β) x y := by
    unfold transverseSign
    rw [htd_eq]
    change (if 0 < LinearMap.det (L.toLinearMap.comp (transverseDiffMap hdim (e₁ ∘ α) (e₁ ∘ β) x y).toLinearMap)
        then (1 : ℤ) else if LinearMap.det (L.toLinearMap.comp (transverseDiffMap hdim (e₁ ∘ α) (e₁ ∘ β) x y).toLinearMap) < 0
        then -1 else 0) = _
    rw [LinearMap.det_comp]
    exact orientSign_mul_transverseSign_det hL_det_ne
  have hcs_eq : orient.chartSign e₂ (H (α x)) =
      orientSign (LinearMap.det L.toLinearMap) * orient.chartSign e₁ (α x) := hH.2.2 (α x)
  unfold manifoldTransverseSign
  change orient.chartSign e₂ (H (α x)) * transverseSign hdim (e₂ ∘ (H ∘ α)) (e₂ ∘ (H ∘ β)) x y =
    orient.chartSign e₁ (α x) * transverseSign hdim (e₁ ∘ α) (e₁ ∘ β) x y
  rw [hcs_eq, hts_eq]
  have hmul : (orientSign (LinearMap.det L.toLinearMap) * orient.chartSign e₁ (α x)) *
      (orientSign (LinearMap.det L.toLinearMap) * transverseSign hdim (e₁ ∘ α) (e₁ ∘ β) x y) =
      (orientSign (LinearMap.det L.toLinearMap) * orientSign (LinearMap.det L.toLinearMap)) *
      (orient.chartSign e₁ (α x) * transverseSign hdim (e₁ ∘ α) (e₁ ∘ β) x y) := by ring
  rw [hmul, orientSign_mul_self, one_mul]

/-- **Diffeomorphism Invariance of `signedInterCount4D`**:
For ANY orientation-preserving `C^∞` diffeomorphism `H : M ≃ₜ M` of a smooth oriented 4-manifold `M`,
`signedInterCount4D orient hdim (H ∘ α) (H ∘ β) KA KB = signedInterCount4D orient hdim α β KA KB`! -/
theorem signedInterCount4D_comp_orientPres_diffeo {m₁ m₂ : ℕ} (hdim : m₁ + m₂ = 4)
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 4) M] [IsManifold (𝓘(ℝ, Euc 4)) ∞ M]
    (orient : SmoothOrientation 4 M)
    {H : M ≃ₜ M} (hH : IsOrientPreservingDiffeo orient H)
    {α : Euc m₁ → M} {KA UA : Set (Euc m₁)}
    (hKA_cpt : IsCompact KA) (hUA_open : IsOpen UA) (hKA_sub : KA ⊆ UA)
    (hα_sm : ContMDiffOn (𝓘(ℝ, Euc m₁)) (𝓘(ℝ, Euc 4)) ∞ α UA)
    {β : Euc m₂ → M} {KB UB : Set (Euc m₂)}
    (hKB_cpt : IsCompact KB) (hUB_open : IsOpen UB) (hKB_sub : KB ⊆ UB)
    (hβ_sm : ContMDiffOn (𝓘(ℝ, Euc m₂)) (𝓘(ℝ, Euc 4)) ∞ β UB)
    (htr : ∀ x ∈ KA, ∀ y ∈ KB, IsManifoldTransverseAt 4 α β x y) :
    signedInterCount4D orient hdim (H ∘ α) (H ∘ β) KA KB =
      signedInterCount4D orient hdim α β KA KB := by
  have htrH : ∀ x ∈ KA, ∀ y ∈ KB, IsManifoldTransverseAt 4 (H ∘ α) (H ∘ β) x y := fun x hx y hy =>
    isManifoldTransverseAt_comp_diffeo hH.1 hH.2.1
      (hα_sm.contMDiffAt (hUA_open.mem_nhds (hKA_sub hx)))
      (hβ_sm.contMDiffAt (hUB_open.mem_nhds (hKB_sub hy))) (htr x hx y hy)
  let _ : Fintype (InterPair α β KA KB) :=
    fintypeInterPair hdim hKA_cpt hUA_open hKA_sub hα_sm hKB_cpt hUB_open hKB_sub hβ_sm htr
  let _ : Fintype (InterPair (H ∘ α) (H ∘ β) KA KB) :=
    fintypeInterPair hdim hKA_cpt hUA_open hKA_sub (hH.1.comp_contMDiffOn hα_sm)
      hKB_cpt hUB_open hKB_sub (hH.1.comp_contMDiffOn hβ_sm) htrH
  unfold signedInterCount4D signedInterCount
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  let eqv : InterPair (H ∘ α) (H ∘ β) KA KB ≃ InterPair α β KA KB :=
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, H.injective p.2.2.2⟩
      invFun := fun p => ⟨p.1, p.2.1, p.2.2.1, congrArg H p.2.2.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  refine Fintype.sum_equiv eqv _ _ fun p => ?_
  exact manifoldTransverseSign_comp_orientPres_diffeo orient hdim hH
    (hα_sm.contMDiffAt (hUA_open.mem_nhds (hKA_sub p.2.1)))
    (hβ_sm.contMDiffAt (hUB_open.mem_nhds (hKB_sub p.2.2.1))) (H.injective p.2.2.2)

/-! ### Part 4B — Canonical Assembly Bridges to `WallTrappedMorseTraceData` -/

section TraceAssemblyBridges

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- Canonical per-slab global spread-2 Kupka–Smale perturbed descending sphere family extracted from
`exists_global_spreadTwo_kupkaSmale_on_intermediateLevel`. -/
def globalSpreadTwoDescMap
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (k : Fin 5)
    {A B : ℕ → ℕ}
    {descMap₀ : ∀ n : ℕ, Fin (A n) → Euc k.1 → S.intermediateLevel k}
    {descK descU : ∀ n : ℕ, Fin (A n) → Set (Euc k.1)}
    (hdescK_cpt : ∀ n i, IsCompact (descK n i))
    (hdescU_open : ∀ n i, IsOpen (descU n i))
    (hdescK_sub : ∀ n i, descK n i ⊆ descU n i)
    (hdesc_sm :
      let _ := S.intermediateLevelChartedSpace k
      ∀ n i, ContMDiffOn (𝓘(ℝ, Euc k.1)) (𝓘(ℝ, Euc 4)) ∞ (descMap₀ n i) (descU n i))
    (hdesc_trap : ∀ n i, ∀ x ∈ descK n i, (descMap₀ n i x).1.1 ∈ S.descendingWindow n)
    {ascMap₀ : ∀ m : ℕ, Fin (B m) → Euc (4 - k.1) → S.intermediateLevel k}
    {ascK ascU : ∀ m : ℕ, Fin (B m) → Set (Euc (4 - k.1))}
    (hascK_cpt : ∀ m j, IsCompact (ascK m j))
    (hascU_open : ∀ m j, IsOpen (ascU m j))
    (hascK_sub : ∀ m j, ascK m j ⊆ ascU m j)
    (hasc_sm :
      let _ := S.intermediateLevelChartedSpace k
      ∀ m j, ContMDiffOn (𝓘(ℝ, Euc (4 - k.1))) (𝓘(ℝ, Euc 4)) ∞ (ascMap₀ m j) (ascU m j))
    (hasc_trap : ∀ m j, ∀ y ∈ ascK m j, (ascMap₀ m j y).1.1 ∈ S.ascendingWindow m)
    (n : ℕ) (i : Fin (A n)) : Euc k.1 → S.intermediateLevel k :=
  (exists_global_spreadTwo_kupkaSmale_on_intermediateLevel S k hdescK_cpt hdescU_open hdescK_sub
    hdesc_sm hdesc_trap hascK_cpt hascU_open hascK_sub hasc_sm hasc_trap).choose_spec.choose n ∘ descMap₀ n i

/-- **Assembly Bridge (`wallTrappedMorseTraceData_of_unperturbed_and_d2`)**:
Constructs a complete `WallTrappedMorseTraceData S` from:
1. ANY ambient 5D orientation `orientX : SmoothOrientation 5 (CappedInterior U)` (inducing all 5
   4D orientations via Part 1's `inducedRegularLevelOrientation_4d`!),
2. ANY unperturbed wall-trapped smooth descending/ascending sphere traces `(descMap₀, ascMap₀)` on
   all 5 levels (automatically perturbed to global spread-2 transversality via Part 3's
   `globalSpreadTwoDescMap`!), and
3. The four `d² = 0` chain-complex identities on the resulting perturbed traces! -/
def wallTrappedMorseTraceData_of_unperturbed_and_d2
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (orientX : SmoothOrientation 5 (CappedInterior U))
    (descMap₀ : ∀ (k : Fin 5) (n : ℕ), Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n) → Euc k.1 → S.intermediateLevel k)
    (descK descU : ∀ (k : Fin 5) (n : ℕ), Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n) → Set (Euc k.1))
    (hdescK_cpt : ∀ k n i, IsCompact (descK k n i))
    (hdescU_open : ∀ k n i, IsOpen (descU k n i))
    (hdescK_sub : ∀ k n i, descK k n i ⊆ descU k n i)
    (hdesc_sm : ∀ k n i, let _ := S.intermediateLevelChartedSpace k
      ContMDiffOn (𝓘(ℝ, Euc k.1)) (𝓘(ℝ, Euc 4)) ∞ (descMap₀ k n i) (descU k n i))
    (hdesc_trap : ∀ k n i, ∀ x ∈ descK k n i, (descMap₀ k n i x).1.1 ∈ S.descendingWindow n)
    (ascMap₀ : ∀ (k : Fin 5) (m : ℕ), Fin (S.slabCount ⟨k.1, by omega⟩ m) → Euc (4 - k.1) → S.intermediateLevel k)
    (ascK ascU : ∀ (k : Fin 5) (m : ℕ), Fin (S.slabCount ⟨k.1, by omega⟩ m) → Set (Euc (4 - k.1)))
    (hascK_cpt : ∀ k m j, IsCompact (ascK k m j))
    (hascU_open : ∀ k m j, IsOpen (ascU k m j))
    (hascK_sub : ∀ k m j, ascK k m j ⊆ ascU k m j)
    (hasc_sm : ∀ k m j, let _ := S.intermediateLevelChartedSpace k
      ContMDiffOn (𝓘(ℝ, Euc (4 - k.1))) (𝓘(ℝ, Euc 4)) ∞ (ascMap₀ k m j) (ascU k m j))
    (hasc_trap : ∀ k m j, ∀ y ∈ ascK k m j, (ascMap₀ k m j y).1.1 ∈ S.ascendingWindow m)
    (hcomp₁₂ : ∀ n i r l,
      let dMap := fun (k : Fin 5) => globalSpreadTwoDescMap S k
        (hdescK_cpt k) (hdescU_open k) (hdescK_sub k) (hdesc_sm k) (hdesc_trap k)
        (hascK_cpt k) (hascU_open k) (hascK_sub k) (hasc_sm k) (hasc_trap k)
      (∑ m ∈ Finset.Icc (n - 2) (n + 2), ∑ j : Fin (S.slabCount 1 m),
        (let _ := S.intermediateLevelChartedSpace 1
         let _ := S.intermediateLevel_isManifold 1
         signedInterCount4D (inducedRegularLevelOrientation_4d S orientX 1) (by omega)
           (dMap 1 n i) (ascMap₀ 1 m j) (descK 1 n i) (ascK 1 m j)) *
        (let _ := S.intermediateLevelChartedSpace 0
         let _ := S.intermediateLevel_isManifold 0
         signedInterCount4D (inducedRegularLevelOrientation_4d S orientX 0) (by omega)
           (dMap 0 m j) (ascMap₀ 0 r l) (descK 0 m j) (ascK 0 r l))) = 0)
    (hcomp₂₃ : ∀ n i r l,
      let dMap := fun (k : Fin 5) => globalSpreadTwoDescMap S k
        (hdescK_cpt k) (hdescU_open k) (hdescK_sub k) (hdesc_sm k) (hdesc_trap k)
        (hascK_cpt k) (hascU_open k) (hascK_sub k) (hasc_sm k) (hasc_trap k)
      (∑ m ∈ Finset.Icc (n - 2) (n + 2), ∑ j : Fin (S.slabCount 2 m),
        (let _ := S.intermediateLevelChartedSpace 2
         let _ := S.intermediateLevel_isManifold 2
         signedInterCount4D (inducedRegularLevelOrientation_4d S orientX 2) (by omega)
           (dMap 2 n i) (ascMap₀ 2 m j) (descK 2 n i) (ascK 2 m j)) *
        (let _ := S.intermediateLevelChartedSpace 1
         let _ := S.intermediateLevel_isManifold 1
         signedInterCount4D (inducedRegularLevelOrientation_4d S orientX 1) (by omega)
           (dMap 1 m j) (ascMap₀ 1 r l) (descK 1 m j) (ascK 1 r l))) = 0)
    (hcomp₃₄ : ∀ n i r l,
      let dMap := fun (k : Fin 5) => globalSpreadTwoDescMap S k
        (hdescK_cpt k) (hdescU_open k) (hdescK_sub k) (hdesc_sm k) (hdesc_trap k)
        (hascK_cpt k) (hascU_open k) (hascK_sub k) (hasc_sm k) (hasc_trap k)
      (∑ m ∈ Finset.Icc (n - 2) (n + 2), ∑ j : Fin (S.slabCount 3 m),
        (let _ := S.intermediateLevelChartedSpace 3
         let _ := S.intermediateLevel_isManifold 3
         signedInterCount4D (inducedRegularLevelOrientation_4d S orientX 3) (by omega)
           (dMap 3 n i) (ascMap₀ 3 m j) (descK 3 n i) (ascK 3 m j)) *
        (let _ := S.intermediateLevelChartedSpace 2
         let _ := S.intermediateLevel_isManifold 2
         signedInterCount4D (inducedRegularLevelOrientation_4d S orientX 2) (by omega)
           (dMap 2 m j) (ascMap₀ 2 r l) (descK 2 m j) (ascK 2 r l))) = 0)
    (hcomp₄₅ : ∀ n i r l,
      let dMap := fun (k : Fin 5) => globalSpreadTwoDescMap S k
        (hdescK_cpt k) (hdescU_open k) (hdescK_sub k) (hdesc_sm k) (hdesc_trap k)
        (hascK_cpt k) (hascU_open k) (hascK_sub k) (hasc_sm k) (hasc_trap k)
      (∑ m ∈ Finset.Icc (n - 2) (n + 2), ∑ j : Fin (S.slabCount 4 m),
        (let _ := S.intermediateLevelChartedSpace 4
         let _ := S.intermediateLevel_isManifold 4
         signedInterCount4D (inducedRegularLevelOrientation_4d S orientX 4) (by omega)
           (dMap 4 n i) (ascMap₀ 4 m j) (descK 4 n i) (ascK 4 m j)) *
        (let _ := S.intermediateLevelChartedSpace 3
         let _ := S.intermediateLevel_isManifold 3
         signedInterCount4D (inducedRegularLevelOrientation_4d S orientX 3) (by omega)
           (dMap 3 m j) (ascMap₀ 3 r l) (descK 3 m j) (ascK 3 r l))) = 0) :
    WallTrappedMorseTraceData S where
  orient := fun k => inducedRegularLevelOrientation_4d S orientX k
  descMap := fun k => globalSpreadTwoDescMap S k
    (hdescK_cpt k) (hdescU_open k) (hdescK_sub k) (hdesc_sm k) (hdesc_trap k)
    (hascK_cpt k) (hascU_open k) (hascK_sub k) (hasc_sm k) (hasc_trap k)
  descK := descK
  descU := descU
  descK_cpt := hdescK_cpt
  descU_open := hdescU_open
  descK_sub := hdescK_sub
  desc_smooth := fun k n i =>
    (exists_global_spreadTwo_kupkaSmale_on_intermediateLevel S k
      (hdescK_cpt k) (hdescU_open k) (hdescK_sub k) (hdesc_sm k) (hdesc_trap k)
      (hascK_cpt k) (hascU_open k) (hascK_sub k) (hasc_sm k) (hasc_trap k)).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.1 n i
  desc_trapped := fun k n i =>
    (exists_global_spreadTwo_kupkaSmale_on_intermediateLevel S k
      (hdescK_cpt k) (hdescU_open k) (hdescK_sub k) (hdesc_sm k) (hdesc_trap k)
      (hascK_cpt k) (hascU_open k) (hascK_sub k) (hasc_sm k) (hasc_trap k)).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.1 n i
  ascMap := ascMap₀
  ascK := ascK
  ascU := ascU
  ascK_cpt := hascK_cpt
  ascU_open := hascU_open
  ascK_sub := hascK_sub
  asc_smooth := hasc_sm
  asc_trapped := hasc_trap
  transverse := fun k n i m j =>
    (exists_global_spreadTwo_kupkaSmale_on_intermediateLevel S k
      (hdescK_cpt k) (hdescU_open k) (hdescK_sub k) (hdesc_sm k) (hdesc_trap k)
      (hascK_cpt k) (hascU_open k) (hascK_sub k) (hasc_sm k) (hasc_trap k)).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.2.1 n i m j
  hcomp₁₂ := hcomp₁₂
  hcomp₂₃ := hcomp₂₃
  hcomp₃₄ := hcomp₃₄
  hcomp₄₅ := hcomp₄₅

/-- Canonical unconditionally constructed descending/ascending sphere traces & orientations on all 5
intermediate levels of `S` from ONLY `(S, orientP)`, combining Parts 1, 2, and 3! -/
structure UnconditionalWallTrappedTraceSkeleton
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) where
  orient : ∀ k : Fin 5,
    let _ := S.intermediateLevelChartedSpace k
    let _ := S.intermediateLevel_isManifold k
    SmoothOrientation 4 (S.intermediateLevel k)
  descMap : ∀ (k : Fin 5) (n : ℕ), Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n) → Euc k.1 → S.intermediateLevel k
  descK : ∀ (k : Fin 5) (n : ℕ), Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n) → Set (Euc k.1)
  descU : ∀ (k : Fin 5) (n : ℕ), Fin (S.slabCount ⟨k.1 + 1, by omega⟩ n) → Set (Euc k.1)
  descK_cpt : ∀ k n i, IsCompact (descK k n i)
  descU_open : ∀ k n i, IsOpen (descU k n i)
  descK_sub : ∀ k n i, descK k n i ⊆ descU k n i
  desc_smooth : ∀ k n i, let _ := S.intermediateLevelChartedSpace k
    ContMDiffOn (𝓘(ℝ, Euc k.1)) (𝓘(ℝ, Euc 4)) ∞ (descMap k n i) (descU k n i)
  desc_trapped : ∀ k n i, ∀ x ∈ descK k n i, (descMap k n i x).1.1 ∈ S.descendingWindow n
  ascMap : ∀ (k : Fin 5) (m : ℕ), Fin (S.slabCount ⟨k.1, by omega⟩ m) → Euc (4 - k.1) → S.intermediateLevel k
  ascK : ∀ (k : Fin 5) (m : ℕ), Fin (S.slabCount ⟨k.1, by omega⟩ m) → Set (Euc (4 - k.1))
  ascU : ∀ (k : Fin 5) (m : ℕ), Fin (S.slabCount ⟨k.1, by omega⟩ m) → Set (Euc (4 - k.1))
  ascK_cpt : ∀ k m j, IsCompact (ascK k m j)
  ascU_open : ∀ k m j, IsOpen (ascU k m j)
  ascK_sub : ∀ k m j, ascK k m j ⊆ ascU k m j
  asc_smooth : ∀ k m j, let _ := S.intermediateLevelChartedSpace k
    ContMDiffOn (𝓘(ℝ, Euc (4 - k.1))) (𝓘(ℝ, Euc 4)) ∞ (ascMap k m j) (ascU k m j)
  asc_trapped : ∀ k m j, ∀ y ∈ ascK k m j, (ascMap k m j y).1.1 ∈ S.ascendingWindow m
  transverse : ∀ k n i m j, let _ := S.intermediateLevelChartedSpace k
    ∀ x ∈ descK k n i, ∀ y ∈ ascK k m j,
      IsManifoldTransverseAt 4 (descMap k n i) (ascMap k m j) x y

/-- **UNCONDITIONAL Existence of `UnconditionalWallTrappedTraceSkeleton S` from ONLY `orientP`**!
Discharges 15 of the 19 fields of `WallTrappedMorseTraceData S` (orientations on all 5 levels,
smooth compact wall-trapped descending/ascending sphere maps on all 5 levels, and global
infinite-slab exact spread-2 transversality) with ZERO geometric hypotheses beyond `orientP`! -/
theorem exists_unconditionalWallTrappedTraceSkeleton
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (orientP : SmoothOrientation 4 P) :
    Nonempty (UnconditionalWallTrappedTraceSkeleton S) := by
  obtain ⟨descMap, descK, descU, ascMap, ascK, ascU,
    h1, h2, h3, h4, _, h6, h7, h8, h9, h10, _, h12, h13, _, _⟩ :=
    exists_unconditional_global_transverse_morse_spheres_all_levels S orientP
  exact ⟨{
    orient := fun k => inducedIntermediateLevelOrientation_of_base S orientP k
    descMap := descMap
    descK := descK
    descU := descU
    descK_cpt := h1
    descU_open := h2
    descK_sub := h3
    desc_smooth := h4
    desc_trapped := h6
    ascMap := ascMap
    ascK := ascK
    ascU := ascU
    ascK_cpt := h7
    ascU_open := h8
    ascK_sub := h9
    asc_smooth := h10
    asc_trapped := h12
    transverse := h13 }⟩

/-- Canonical chosen `UnconditionalWallTrappedTraceSkeleton S` from ONLY `(S, orientP)`. -/
def canonicalUnconditionalTraceSkeleton
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (orientP : SmoothOrientation 4 P) :
    UnconditionalWallTrappedTraceSkeleton S :=
  (exists_unconditionalWallTrappedTraceSkeleton S orientP).some

/-- Promotes `canonicalUnconditionalTraceSkeleton S orientP` plus the 4 `d² = 0` identities directly
to a complete `WallTrappedMorseTraceData S`! -/
def wallTrappedMorseTraceData_of_baseOrient_and_d2
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (orientP : SmoothOrientation 4 P)
    (hcomp₁₂ : ∀ n i r l,
      let sk := canonicalUnconditionalTraceSkeleton S orientP
      (∑ m ∈ Finset.Icc (n - 2) (n + 2), ∑ j : Fin (S.slabCount 1 m),
        (let _ := S.intermediateLevelChartedSpace 1
         let _ := S.intermediateLevel_isManifold 1
         signedInterCount4D (sk.orient 1) (by omega)
           (sk.descMap 1 n i) (sk.ascMap 1 m j) (sk.descK 1 n i) (sk.ascK 1 m j)) *
        (let _ := S.intermediateLevelChartedSpace 0
         let _ := S.intermediateLevel_isManifold 0
         signedInterCount4D (sk.orient 0) (by omega)
           (sk.descMap 0 m j) (sk.ascMap 0 r l) (sk.descK 0 m j) (sk.ascK 0 r l))) = 0)
    (hcomp₂₃ : ∀ n i r l,
      let sk := canonicalUnconditionalTraceSkeleton S orientP
      (∑ m ∈ Finset.Icc (n - 2) (n + 2), ∑ j : Fin (S.slabCount 2 m),
        (let _ := S.intermediateLevelChartedSpace 2
         let _ := S.intermediateLevel_isManifold 2
         signedInterCount4D (sk.orient 2) (by omega)
           (sk.descMap 2 n i) (sk.ascMap 2 m j) (sk.descK 2 n i) (sk.ascK 2 m j)) *
        (let _ := S.intermediateLevelChartedSpace 1
         let _ := S.intermediateLevel_isManifold 1
         signedInterCount4D (sk.orient 1) (by omega)
           (sk.descMap 1 m j) (sk.ascMap 1 r l) (sk.descK 1 m j) (sk.ascK 1 r l))) = 0)
    (hcomp₃₄ : ∀ n i r l,
      let sk := canonicalUnconditionalTraceSkeleton S orientP
      (∑ m ∈ Finset.Icc (n - 2) (n + 2), ∑ j : Fin (S.slabCount 3 m),
        (let _ := S.intermediateLevelChartedSpace 3
         let _ := S.intermediateLevel_isManifold 3
         signedInterCount4D (sk.orient 3) (by omega)
           (sk.descMap 3 n i) (sk.ascMap 3 m j) (sk.descK 3 n i) (sk.ascK 3 m j)) *
        (let _ := S.intermediateLevelChartedSpace 2
         let _ := S.intermediateLevel_isManifold 2
         signedInterCount4D (sk.orient 2) (by omega)
           (sk.descMap 2 m j) (sk.ascMap 2 r l) (sk.descK 2 m j) (sk.ascK 2 r l))) = 0)
    (hcomp₄₅ : ∀ n i r l,
      let sk := canonicalUnconditionalTraceSkeleton S orientP
      (∑ m ∈ Finset.Icc (n - 2) (n + 2), ∑ j : Fin (S.slabCount 4 m),
        (let _ := S.intermediateLevelChartedSpace 4
         let _ := S.intermediateLevel_isManifold 4
         signedInterCount4D (sk.orient 4) (by omega)
           (sk.descMap 4 n i) (sk.ascMap 4 m j) (sk.descK 4 n i) (sk.ascK 4 m j)) *
        (let _ := S.intermediateLevelChartedSpace 3
         let _ := S.intermediateLevel_isManifold 3
         signedInterCount4D (sk.orient 3) (by omega)
           (sk.descMap 3 m j) (sk.ascMap 3 r l) (sk.descK 3 m j) (sk.ascK 3 r l))) = 0) :
    WallTrappedMorseTraceData S :=
  let sk := canonicalUnconditionalTraceSkeleton S orientP
  { orient := sk.orient
    descMap := sk.descMap
    descK := sk.descK
    descU := sk.descU
    descK_cpt := sk.descK_cpt
    descU_open := sk.descU_open
    descK_sub := sk.descK_sub
    desc_smooth := sk.desc_smooth
    desc_trapped := sk.desc_trapped
    ascMap := sk.ascMap
    ascK := sk.ascK
    ascU := sk.ascU
    ascK_cpt := sk.ascK_cpt
    ascU_open := sk.ascU_open
    ascK_sub := sk.ascK_sub
    asc_smooth := sk.asc_smooth
    asc_trapped := sk.asc_trapped
    transverse := sk.transverse
    hcomp₁₂ := hcomp₁₂
    hcomp₂₃ := hcomp₂₃
    hcomp₃₄ := hcomp₃₄
    hcomp₄₅ := hcomp₄₅ }

end TraceAssemblyBridges

/-! ### Part 4C — Exact Folded Middle-Level Indexing Equivalences & Disjoint Sphere Assembly -/

section FoldedMiddleLevelSpheres

/-- Exact sigma-type equivalence `(Σ j : Fin m, Fin (f j.1)) ≃ Fin (∑ j ∈ Finset.range m, f j)`. -/
def rangeSigmaEquiv (f : ℕ → ℕ) :
    ∀ m : ℕ, (Σ j : Fin m, Fin (f j.1)) ≃ Fin (∑ j ∈ Finset.range m, f j)
  | 0 =>
    { toFun := fun p => Fin.elim0 p.1
      invFun := fun i => Fin.elim0 (by simpa using i)
      left_inv := fun p => Fin.elim0 p.1
      right_inv := fun i => Fin.elim0 (by simpa using i) }
  | m + 1 =>
    let split : (Σ j : Fin (m + 1), Fin (f j.1)) ≃ (Σ j : Fin m, Fin (f j.1)) ⊕ Fin (f m) :=
      { toFun := fun ⟨j, r⟩ =>
          Fin.lastCases (motive := fun j => Fin (f j.1) → (Σ j : Fin m, Fin (f j.1)) ⊕ Fin (f m))
            (fun r' => Sum.inr r') (fun j' r' => Sum.inl ⟨j', r'⟩) j r
        invFun := fun s => s.elim (fun ⟨j', r'⟩ => ⟨j'.castSucc, r'⟩) (fun r' => ⟨Fin.last m, r'⟩)
        left_inv := fun ⟨j, r⟩ => by
          revert r
          refine Fin.lastCases
            (motive := fun j => ∀ r : Fin (f j.1),
              Sum.elim (fun x : (j : Fin m) × Fin (f j.1) => (⟨x.1.castSucc, x.2⟩ : (j : Fin (m + 1)) × Fin (f j.1)))
                (fun r' => ⟨Fin.last m, r'⟩)
                (Fin.lastCases (motive := fun j => Fin (f j.1) → (Σ j : Fin m, Fin (f j.1)) ⊕ Fin (f m))
                  (fun r' => Sum.inr r') (fun j' r' => Sum.inl ⟨j', r'⟩) j r) = ⟨j, r⟩)
            ?_ ?_ j
          · intro r'; simp
          · intro j' r'; simp
        right_inv := fun s => by
          rcases s with ⟨j', r'⟩ | r' <;> simp }
    (split.trans ((rangeSigmaEquiv f m).sumCongr (Equiv.refl _))).trans
      (finSumFinEquiv.trans (finCongr (Finset.sum_range_succ f m).symm))

private lemma sigma_fin_ext {g : ℕ → ℕ} {n₁ n₂ : ℕ} {i₁ : Fin (g n₁)} {i₂ : Fin (g n₂)}
    (hn : n₁ = n₂) (hv : i₁.1 = i₂.1) :
    (⟨n₁, i₁⟩ : Σ n, Fin (g n)) = ⟨n₂, i₂⟩ := by
  subst hn
  exact Sigma.ext rfl (heq_of_eq (Fin.ext hv))

private lemma rangeSigmaEquiv_val_eq_of_eq {D : ℕ} {a : ℕ → ℕ}
    {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {q₁ q₂ : Fin D} (hq : q₁.1 = q₂.1)
    {r₁ : Fin (a (m₁ * D + q₁.1))} {r₂ : Fin (a (m₂ * D + q₂.1))} (hr : r₁.1 = r₂.1) :
    (rangeSigmaEquiv (fun j => a (m₁ * D + j)) D ⟨q₁, r₁⟩).1 =
      (rangeSigmaEquiv (fun j => a (m₂ * D + j)) D ⟨q₂, r₂⟩).1 := by
  subst hm
  have hqq : q₁ = q₂ := Fin.ext hq
  subst hqq
  have hrr : r₁ = r₂ := Fin.ext hr
  subst hrr
  rfl

/-- Exact rebinning sigma equivalence `(Σ n : ℕ, Fin (rebinRank D a n)) ≃ (Σ k : ℕ, Fin (a k))` for `D > 0`. -/
def rebinSigmaEquiv (D : ℕ) (hD : 0 < D) (a : ℕ → ℕ) :
    (Σ n : ℕ, Fin (rebinRank D a n)) ≃ (Σ k : ℕ, Fin (a k)) where
  toFun := fun ⟨n, i⟩ =>
    let p := (rangeSigmaEquiv (fun j => a (n * D + j)) D).symm i
    ⟨n * D + p.1.1, p.2⟩
  invFun := fun ⟨k, r⟩ =>
    let hEq : k / D * D + k % D = k := by
      have := Nat.div_add_mod k D
      linarith [Nat.mul_comm D (k / D)]
    ⟨k / D, rangeSigmaEquiv (fun j => a ((k / D) * D + j)) D
      ⟨⟨k % D, Nat.mod_lt k hD⟩, finCongr (congrArg a hEq.symm) r⟩⟩
  left_inv := fun ⟨n, i⟩ => by
    dsimp only
    set p := (rangeSigmaEquiv (fun j => a (n * D + j)) D).symm i with hp_def
    have hdiv : (n * D + p.1.1) / D = n := by
      have h1 := Nat.mul_add_div hD n p.1.1
      rw [Nat.mul_comm D n, Nat.div_eq_of_lt p.1.2, add_zero] at h1
      exact h1
    have hmod : (n * D + p.1.1) % D = p.1.1 := by
      have h1 := Nat.mul_add_mod D n p.1.1
      rw [Nat.mul_comm D n, Nat.mod_eq_of_lt p.1.2] at h1
      exact h1
    refine sigma_fin_ext (g := rebinRank D a) hdiv ?_
    refine (rangeSigmaEquiv_val_eq_of_eq (D := D) (a := a) hdiv hmod rfl).trans ?_
    rw [hp_def, Equiv.apply_symm_apply]
  right_inv := fun ⟨k, r⟩ => by
    dsimp only
    rw [Equiv.symm_apply_apply]
    have hEq : k / D * D + k % D = k := by
      have := Nat.div_add_mod k D
      linarith [Nat.mul_comm D (k / D)]
    exact sigma_fin_ext (g := a) hEq rfl

/-- Exact slab-tracking property of `rebinSigmaEquiv`: coarse slab `n` corresponds ONLY to fine
slabs `k ∈ [n * D, (n + 1) * D)`. -/
lemma rebinSigmaEquiv_fst_bounds (D : ℕ) (hD : 0 < D) (a : ℕ → ℕ)
    (n : ℕ) (i : Fin (rebinRank D a n)) :
    n * D ≤ (rebinSigmaEquiv D hD a ⟨n, i⟩).1 ∧
    (rebinSigmaEquiv D hD a ⟨n, i⟩).1 < (n + 1) * D := by
  dsimp only [rebinSigmaEquiv, Equiv.coe_fn_mk]
  set p := (rangeSigmaEquiv (fun j => a (n * D + j)) D).symm i
  exact ⟨Nat.le_add_right _ _, by nlinarith [p.1.2]⟩

/-- Exact triple-sum sigma equivalence `(Σ k : ℕ, Fin (tripleSumRank a b c k)) ≃ ...`. -/
def tripleSumSigmaEquiv (a b c : ℕ → ℕ) :
    (Σ k : ℕ, Fin (tripleSumRank a b c k)) ≃
      (Σ k : ℕ, Fin (a k)) ⊕ (Σ k : ℕ, Fin (b k)) ⊕ (Σ k : ℕ, Fin (c k)) where
  toFun := fun ⟨k, i⟩ =>
    match finSumFinEquiv.symm i with
    | Sum.inl i12 =>
      match finSumFinEquiv.symm i12 with
      | Sum.inl i1 => Sum.inl ⟨k, i1⟩
      | Sum.inr i2 => Sum.inr (Sum.inl ⟨k, i2⟩)
    | Sum.inr i3 => Sum.inr (Sum.inr ⟨k, i3⟩)
  invFun := fun s =>
    match s with
    | Sum.inl ⟨k, i1⟩ => ⟨k, finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl i1)))⟩
    | Sum.inr (Sum.inl ⟨k, i2⟩) => ⟨k, finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr i2)))⟩
    | Sum.inr (Sum.inr ⟨k, i3⟩) => ⟨k, finSumFinEquiv (Sum.inr i3)⟩
  left_inv := fun ⟨k, i⟩ => by
    dsimp only
    rcases h1 : finSumFinEquiv.symm i with i12 | i3
    · dsimp only
      rcases h2 : finSumFinEquiv.symm i12 with i1 | i2
      · dsimp only
        rw [← h2, Equiv.apply_symm_apply, ← h1, Equiv.apply_symm_apply]
      · dsimp only
        rw [← h2, Equiv.apply_symm_apply, ← h1, Equiv.apply_symm_apply]
    · dsimp only
      rw [← h1, Equiv.apply_symm_apply]
  right_inv := fun s => by
    rcases s with ⟨k, i1⟩ | ⟨k, i2⟩ | ⟨k, i3⟩ <;> simp

/-- **Exact Folded 2-Handle / Belt-Sphere Indexing Equivalence (`foldedRank2SigmaEquiv`)**:
Bijects `(Σ n : ℕ, Fin (foldedRank2 c₀ c₂ c₄ d n))` onto the disjoint union of ALL degree-2,
degree-4, and degree-0 critical-point indices across all slabs `k : ℕ`! -/
def foldedRank2SigmaEquiv (c₀ c₂ c₄ : ℕ → ℕ) (d : ℕ) :
    (Σ n : ℕ, Fin (foldedRank2 c₀ c₂ c₄ d n)) ≃
      (Σ k : ℕ, Fin (c₂ k)) ⊕ (Σ k : ℕ, Fin (c₄ k)) ⊕ (Σ k : ℕ, Fin (c₀ k)) :=
  (rebinSigmaEquiv (foldedWidth d) (foldedWidth_pos d) (tripleSumRank c₂ c₄ c₀)).trans
    (tripleSumSigmaEquiv c₂ c₄ c₀)

/-- **Exact Folded 3-Handle / Attaching-Sphere Indexing Equivalence (`foldedRank3SigmaEquiv`)**:
Bijects `(Σ m : ℕ, Fin (foldedRank3 c₁ c₃ c₅ d m))` onto the disjoint union of ALL degree-3,
degree-1, and degree-5 critical-point indices across all slabs `k : ℕ`! -/
def foldedRank3SigmaEquiv (c₁ c₃ c₅ : ℕ → ℕ) (d : ℕ) :
    (Σ m : ℕ, Fin (foldedRank3 c₁ c₃ c₅ d m)) ≃
      (Σ k : ℕ, Fin (c₃ k)) ⊕ (Σ k : ℕ, Fin (c₁ k)) ⊕ (Σ k : ℕ, Fin (c₅ k)) :=
  (rebinSigmaEquiv (foldedWidth d) (foldedWidth_pos d) (tripleSumRank c₃ c₁ c₅)).trans
    (tripleSumSigmaEquiv c₃ c₁ c₅)

private lemma locallyFinite_sum_elim {ι₁ ι₂ X : Type*} [TopologicalSpace X]
    {f : ι₁ → Set X} {g : ι₂ → Set X}
    (hf : LocallyFinite f) (hg : LocallyFinite g) :
    LocallyFinite (Sum.elim f g) := by
  intro x
  obtain ⟨U₁, hU₁, hfin₁⟩ := hf x
  obtain ⟨U₂, hU₂, hfin₂⟩ := hg x
  refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, ?_⟩
  have hsub : {i : ι₁ ⊕ ι₂ | (Sum.elim f g i ∩ (U₁ ∩ U₂)).Nonempty} ⊆
      (Sum.inl '' {i₁ | (f i₁ ∩ U₁).Nonempty}) ∪ (Sum.inr '' {i₂ | (g i₂ ∩ U₂).Nonempty}) := by
    rintro (i₁ | i₂) ⟨y, hy, hy₁, hy₂⟩
    · exact Or.inl ⟨i₁, ⟨y, hy, hy₁⟩, rfl⟩
    · exact Or.inr ⟨i₂, ⟨y, hy, hy₂⟩, rfl⟩
  exact ((hfin₁.image Sum.inl).union (hfin₂.image Sum.inr)).subset hsub

private lemma pairwise_disjoint_sum_elim {ι₁ ι₂ X : Type*}
    {f : ι₁ → Set X} {g : ι₂ → Set X}
    (hf : Pairwise (Disjoint on f)) (hg : Pairwise (Disjoint on g))
    (hfg : ∀ i₁ i₂, Disjoint (f i₁) (g i₂)) :
    Pairwise (Disjoint on Sum.elim f g) := by
  rintro (a | a) (b | b) hne
  · exact hf fun h => hne (congrArg Sum.inl h)
  · exact hfg a b
  · exact (hfg b a).symm
  · exact hg fun h => hne (congrArg Sum.inr h)

private lemma locallyFinite_comp_equiv {ι₁ ι₂ X : Type*} [TopologicalSpace X]
    (e : ι₁ ≃ ι₂) {f : ι₂ → Set X} (hf : LocallyFinite f) :
    LocallyFinite (f ∘ e) := by
  intro x
  obtain ⟨U, hU, hfin⟩ := hf x
  refine ⟨U, hU, ?_⟩
  have hsub : {i : ι₁ | (f (e i) ∩ U).Nonempty} ⊆ e.symm '' {j : ι₂ | (f j ∩ U).Nonempty} :=
    fun i hi => ⟨e i, hi, e.symm_apply_apply i⟩
  exact (hfin.image e.symm).subset hsub

/-- **UNCONDITIONAL Folded Middle-Level Disjoint & Locally Finite Sphere Assembly**:
On ANY topological space `M` (in particular the smooth middle level `{w : CappedInterior U // S.F_self w.1 = 5 / 2}`),
given pairwise-disjoint, mutually-disjoint, locally finite families of embedded 2-spheres for the
three even handle degrees `(2, 4, 0)` and the three odd handle degrees `(3, 1, 5)`, pulls them back
along `foldedRank2SigmaEquiv` and `foldedRank3SigmaEquiv` to construct exact `beltSphere` and
`attachingSphere` families satisfying `Pairwise (Disjoint on ...)` and `LocallyFinite`! -/
theorem exists_folded_disjoint_middleLevel_spheres_of_embedded
    {M : Type*} [TopologicalSpace M]
    {c₀ c₁ c₂ c₃ c₄ c₅ : ℕ → ℕ} (d : ℕ)
    (S₂ : (Σ k : ℕ, Fin (c₂ k)) → Set M)
    (S₄ : (Σ k : ℕ, Fin (c₄ k)) → Set M)
    (S₀ : (Σ k : ℕ, Fin (c₀ k)) → Set M)
    (hS₂_disj : Pairwise (Disjoint on S₂)) (hS₂_lf : LocallyFinite S₂)
    (hS₄_disj : Pairwise (Disjoint on S₄)) (hS₄_lf : LocallyFinite S₄)
    (hS₀_disj : Pairwise (Disjoint on S₀)) (hS₀_lf : LocallyFinite S₀)
    (h₂₄ : ∀ x y, Disjoint (S₂ x) (S₄ y))
    (h₂₀ : ∀ x y, Disjoint (S₂ x) (S₀ y))
    (h₄₀ : ∀ x y, Disjoint (S₄ x) (S₀ y))
    (S₃ : (Σ k : ℕ, Fin (c₃ k)) → Set M)
    (S₁ : (Σ k : ℕ, Fin (c₁ k)) → Set M)
    (S₅ : (Σ k : ℕ, Fin (c₅ k)) → Set M)
    (hS₃_disj : Pairwise (Disjoint on S₃)) (hS₃_lf : LocallyFinite S₃)
    (hS₁_disj : Pairwise (Disjoint on S₁)) (hS₁_lf : LocallyFinite S₁)
    (hS₅_disj : Pairwise (Disjoint on S₅)) (hS₅_lf : LocallyFinite S₅)
    (h₃₁ : ∀ x y, Disjoint (S₃ x) (S₁ y))
    (h₃₅ : ∀ x y, Disjoint (S₃ x) (S₅ y))
    (h₁₅ : ∀ x y, Disjoint (S₁ x) (S₅ y)) :
    ∃ (beltSphere : (Σ n : ℕ, Fin (foldedRank2 c₀ c₂ c₄ d n)) → Set M)
      (attachingSphere : (Σ m : ℕ, Fin (foldedRank3 c₁ c₃ c₅ d m)) → Set M),
      Pairwise (Disjoint on beltSphere) ∧
      LocallyFinite beltSphere ∧
      Pairwise (Disjoint on attachingSphere) ∧
      LocallyFinite attachingSphere ∧
      (∀ x, beltSphere x = Sum.elim S₂ (Sum.elim S₄ S₀) (foldedRank2SigmaEquiv c₀ c₂ c₄ d x)) ∧
      (∀ y, attachingSphere y = Sum.elim S₃ (Sum.elim S₁ S₅) (foldedRank3SigmaEquiv c₁ c₃ c₅ d y)) := by
  let eB := foldedRank2SigmaEquiv c₀ c₂ c₄ d
  let eA := foldedRank3SigmaEquiv c₁ c₃ c₅ d
  let fB := Sum.elim S₂ (Sum.elim S₄ S₀)
  let fA := Sum.elim S₃ (Sum.elim S₁ S₅)
  have hfB_disj : Pairwise (Disjoint on fB) :=
    pairwise_disjoint_sum_elim hS₂_disj (pairwise_disjoint_sum_elim hS₄_disj hS₀_disj h₄₀)
      fun x s => by rcases s with y | y; exact h₂₄ x y; exact h₂₀ x y
  have hfB_lf : LocallyFinite fB := locallyFinite_sum_elim hS₂_lf (locallyFinite_sum_elim hS₄_lf hS₀_lf)
  have hfA_disj : Pairwise (Disjoint on fA) :=
    pairwise_disjoint_sum_elim hS₃_disj (pairwise_disjoint_sum_elim hS₁_disj hS₅_disj h₁₅)
      fun x s => by rcases s with y | y; exact h₃₁ x y; exact h₃₅ x y
  have hfA_lf : LocallyFinite fA := locallyFinite_sum_elim hS₃_lf (locallyFinite_sum_elim hS₁_lf hS₅_lf)
  refine ⟨fB ∘ eB, fA ∘ eA,
    fun x₁ x₂ hne => hfB_disj fun h => hne (eB.injective h),
    locallyFinite_comp_equiv eB hfB_lf,
    fun y₁ y₂ hne => hfA_disj fun h => hne (eA.injective h),
    locallyFinite_comp_equiv eA hfA_lf,
    fun _ => rfl, fun _ => rfl⟩

/-- Direct assembly of `WallTrappedMorseSmaleData S` from `traces`, `retraction`, and six-degree
disjoint locally finite middle-level sphere families `(S₂, S₄, S₀)` & `(S₃, S₁, S₅)`! -/
def mkWallTrappedMorseSmaleData_of_sixDegreeSpheres
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (traces : WallTrappedMorseTraceData S)
    (retraction : Controlled5DAcyclicRetraction traces.morseComplex)
    (S₂ : (Σ k : ℕ, Fin (S.slabCount 2 k)) → Set {w : CappedInterior U // S.F_self w.1 = 5 / 2})
    (S₄ : (Σ k : ℕ, Fin (S.slabCount 4 k)) → Set {w : CappedInterior U // S.F_self w.1 = 5 / 2})
    (S₀ : (Σ k : ℕ, Fin (S.slabCount 0 k)) → Set {w : CappedInterior U // S.F_self w.1 = 5 / 2})
    (hS₂_disj : Pairwise (Disjoint on S₂)) (hS₂_lf : LocallyFinite S₂)
    (hS₄_disj : Pairwise (Disjoint on S₄)) (hS₄_lf : LocallyFinite S₄)
    (hS₀_disj : Pairwise (Disjoint on S₀)) (hS₀_lf : LocallyFinite S₀)
    (h₂₄ : ∀ x y, Disjoint (S₂ x) (S₄ y))
    (h₂₀ : ∀ x y, Disjoint (S₂ x) (S₀ y))
    (h₄₀ : ∀ x y, Disjoint (S₄ x) (S₀ y))
    (S₃ : (Σ k : ℕ, Fin (S.slabCount 3 k)) → Set {w : CappedInterior U // S.F_self w.1 = 5 / 2})
    (S₁ : (Σ k : ℕ, Fin (S.slabCount 1 k)) → Set {w : CappedInterior U // S.F_self w.1 = 5 / 2})
    (S₅ : (Σ k : ℕ, Fin (S.slabCount 5 k)) → Set {w : CappedInterior U // S.F_self w.1 = 5 / 2})
    (hS₃_disj : Pairwise (Disjoint on S₃)) (hS₃_lf : LocallyFinite S₃)
    (hS₁_disj : Pairwise (Disjoint on S₁)) (hS₁_lf : LocallyFinite S₁)
    (hS₅_disj : Pairwise (Disjoint on S₅)) (hS₅_lf : LocallyFinite S₅)
    (h₃₁ : ∀ x y, Disjoint (S₃ x) (S₁ y))
    (h₃₅ : ∀ x y, Disjoint (S₃ x) (S₅ y))
    (h₁₅ : ∀ x y, Disjoint (S₁ x) (S₅ y)) :
    WallTrappedMorseSmaleData S :=
  let h := exists_folded_disjoint_middleLevel_spheres_of_embedded (8 + 5 * retraction.acycSpread)
    S₂ S₄ S₀ hS₂_disj hS₂_lf hS₄_disj hS₄_lf hS₀_disj hS₀_lf h₂₄ h₂₀ h₄₀
    S₃ S₁ S₅ hS₃_disj hS₃_lf hS₁_disj hS₁_lf hS₅_disj hS₅_lf h₃₁ h₃₅ h₁₅
  { traces := traces
    retraction := retraction
    beltSphere := h.choose
    attachingSphere := h.choose_spec.choose
    belt_disjoint := h.choose_spec.choose_spec.1
    belt_locallyFinite := h.choose_spec.choose_spec.2.1
    attaching_disjoint := h.choose_spec.choose_spec.2.2.1
    attaching_locallyFinite := h.choose_spec.choose_spec.2.2.2.1 }

end FoldedMiddleLevelSpheres

/-! ### Part 4D — Comprehensive Non-Vacuity Witness Across All 4 Parts -/

section NonVacuityUnconditional5D

/-- **Comprehensive Non-Vacuity Witness for Pillar 2A (`WallTrappedMorseSmaleUnconditional5D`)**:
Simultaneously certifies genuine non-vacuous execution of ALL 4 parts:
1. **Part 1 (Regular-Level Induced 4D Orientation)**: On `M = {x : Euc 5 // x 4 = 5 / 2}` equipped
   with `inducedRegularLevelOrientation_4d_general (SmoothOrientation.euclidean 5)`, the two
   transverse coordinate 2-planes `α(u, v) = (u, v, 0, 0, 5/2)` and `β(u, v) = (0, 0, u, v, 5/2)`
   on `closedBall 0 1` have **`signedInterCount4D = 1`**!
2. **Part 2 (Stereographic 2-Sphere Charts)**: Exact 2-chart stereographic coverage of the unit
   2-sphere `Metric.sphere (0 : Euc 3) 1` with `stereographicSphereEmb 2 1 0 ∈ Metric.sphere 0 1`!
3. **Part 3 (Global Infinite `ℕ`-Indexed Exact Spread-2 Kupka–Smale Perturbation)**: On `Euc 4`,
   coincident NON-TRANSVERSE 2-disks `α₀ n (u, v) = (n + u / 4, v / 4, 0, 0)` and
   `β₀ m (u, v) = (m + u / 4, v / 4, 0, 0)` trapped in `(n - 1/2, n + 1/2)` and `(m - 3/2, m + 3/2)`
   for EVERY `n, m : ℕ` are perturbed slab-by-slab inside `descW n` into globally transverse pairs
   for ALL `n, m : ℕ` with finite intersections and exact spread-2 vanishing `signedInterCount4D = 0`
   for `2 < |m - n|`!
4. **Part 4 (Folded Middle-Level Spheres)**: For `c₀ = c₁ = c₂ = c₃ = c₄ = c₅ = fun _ => 1` and
   `d = 1`, `foldedRank2 ... n = 15 > 0`, `foldedRank3 ... m = 15 > 0`, and
   `exists_folded_disjoint_middleLevel_spheres_of_embedded` builds genuinely nonempty, pairwise-disjoint,
   locally finite families of subsets of `ℝ`! -/
theorem nonvacuity_wallTrapped_morseSmale_unconditional_5d :
    -- (1) Part 1: Regular-level induced orientation on `{x : Euc 5 // x 4 = 5 / 2}` gives `signedInterCount4D = 1`!
    (let g : Euc 5 → ℝ := fun x => x 4
     have hg : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g := (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).contDiff.contMDiff
     have hreg : ∀ x : Euc 5, g x = 5 / 2 → ¬ IsCriticalPt 5 g x := fun x _ hcrit => by
       have hd : fderiv ℝ g x = EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5) :=
         (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).hasFDerivAt.fderiv
       have h1 : (mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) g x (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) : ℝ) = 0 :=
         congrArg (fun L => (L (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) : ℝ)) hcrit
       have h2 : mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) g x = fderiv ℝ g x := by
         have hm : MDifferentiableAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) g x := (hg x).mdifferentiableAt (by simp)
         ext; simp [mfderiv, hm, writtenInExtChartAt, extChartAt, fderivWithin_univ]; rfl
       rw [h2, hd] at h1
       have h1' : (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5) (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) : ℝ) = 0 := h1
       have h3 : (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5) (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) : ℝ) = 1 := by
         simp [EuclideanSpace.proj, EuclideanSpace.single]
       exact zero_ne_one (h1'.symm.trans h3)
     let _ := regularLevelChartedSpace hg hreg
     let _ := (regular_level_is_smooth_4manifold hg hreg).1
     let orient4 := inducedRegularLevelOrientation_4d_general (SmoothOrientation.euclidean 5) hg hreg
     let α : Euc 2 → {x : Euc 5 // g x = 5 / 2} :=
       fun u => ⟨WithLp.toLp 2 ![u 0, u 1, 0, 0, (5 / 2 : ℝ)], rfl⟩
     let β : Euc 2 → {x : Euc 5 // g x = 5 / 2} :=
       fun v => ⟨WithLp.toLp 2 ![0, 0, v 0, v 1, (5 / 2 : ℝ)], rfl⟩
     signedInterCount4D orient4 (rfl : 2 + 2 = 4) α β (Metric.closedBall 0 1) (Metric.closedBall 0 1) = 1) ∧
    -- (2) Part 2: Exact 2-chart stereographic coverage of unit 2-sphere `S² ⊂ Euc 3`
    (Metric.sphere (0 : Euc 3) 1 =
      stereoChartPlus 2 1 '' Metric.closedBall (0 : Euc 2) 1 ∪
      stereoChartMinus 2 1 '' Metric.closedBall (0 : Euc 2) 1 ∧
      stereographicSphereEmb 2 1 0 ∈ Metric.sphere (0 : Euc 3) 1) ∧
    -- (3) Part 3: Infinite `ℕ`-indexed spread-2 Kupka–Smale on coincident non-transverse 2-disks in `Euc 4`
    (let α₀ : ℕ → Euc 2 → Euc 4 := fun n u => WithLp.toLp 2 ![(n : ℝ) + u 0 / 4, u 1 / 4, 0, 0]
     let descW : ℕ → Set (Euc 4) := fun n => {z | (n : ℝ) - 1 / 2 < z 0 ∧ z 0 < (n : ℝ) + 1 / 2}
     let K : Set (Euc 2) := Metric.closedBall 0 1
     ∃ H_dn : ℕ → Euc 4 ≃ₜ Euc 4,
       (∀ n, ContMDiff (𝓘(ℝ, Euc 4)) (𝓘(ℝ, Euc 4)) ∞ (H_dn n)) ∧
       (∀ n, ∀ z ∉ descW n, H_dn n z = z) ∧
       (∀ n, ∀ u ∈ K, H_dn n (α₀ n u) ∈ descW n) ∧
       (∀ n m, ∀ u ∈ K, ∀ v ∈ K, IsManifoldTransverseAt 4 (H_dn n ∘ α₀ n) (α₀ m) u v) ∧
       (∀ n m, {p : Euc 2 × Euc 2 | p.1 ∈ K ∧ p.2 ∈ K ∧ H_dn n (α₀ n p.1) = α₀ m p.2}.Finite) ∧
       (∀ (n m : ℕ), (2 : ℤ) < |(m : ℤ) - (n : ℤ)| →
         signedInterCount4D (SmoothOrientation.euclidean 4) (rfl : 2 + 2 = 4)
           (H_dn n ∘ α₀ n) (α₀ m) K K = 0)) ∧
    -- (4) Part 4: Nonzero folded ranks (`15 > 0`) & disjoint locally finite middle-level subsets
    (let c : ℕ → ℕ := fun _ => 1
     (∀ n, foldedRank2 c c c 1 n = 15) ∧
     (∀ m, foldedRank3 c c c 1 m = 15) ∧
     ∃ (beltSphere : (Σ n : ℕ, Fin (foldedRank2 c c c 1 n)) → Set ℝ)
       (attachingSphere : (Σ m : ℕ, Fin (foldedRank3 c c c 1 m)) → Set ℝ),
       Pairwise (Disjoint on beltSphere) ∧ LocallyFinite beltSphere ∧
       Pairwise (Disjoint on attachingSphere) ∧ LocallyFinite attachingSphere ∧
       (∀ x, (beltSphere x).Nonempty) ∧ (∀ y, (attachingSphere y).Nonempty)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Regular-level induced orientation witness on `{x : Euc 5 // x 4 = 5 / 2}`!
    intro g hg hreg _ _ orient4 α β
    let K : Set (Euc 2) := Metric.closedBall (0 : Euc 2) 1
    let p₀ : {x : Euc 5 // g x = 5 / 2} := ⟨WithLp.toLp 2 ![0, 0, 0, 0, (5 / 2 : ℝ)], rfl⟩
    have hα0 : α 0 = p₀ := by apply Subtype.ext; ext i; fin_cases i <;> rfl
    have hβ0 : β 0 = p₀ := by apply Subtype.ext; ext i; fin_cases i <;> rfl
    let _ : Unique (InterPair α β K K) :=
      { default := ⟨(0, 0), Metric.mem_closedBall_self zero_le_one,
          Metric.mem_closedBall_self zero_le_one, hα0.trans hβ0.symm⟩
        uniq := fun ⟨⟨u, v⟩, _, _, hEq⟩ => by
          have hv := congrArg Subtype.val hEq
          apply Subtype.ext; apply Prod.ext
          · ext i; fin_cases i
            · simpa [α, β] using congrArg (fun z : Euc 5 => z 0) hv
            · simpa [α, β] using congrArg (fun z : Euc 5 => z 1) hv
          · ext j; fin_cases j
            · simpa [α, β] using (congrArg (fun z : Euc 5 => z 2) hv).symm
            · simpa [α, β] using (congrArg (fun z : Euc 5 => z 3) hv).symm }
    let e := chartAt Euc4 p₀
    -- Show `e x = dropCoord5 4 x.1` via `regularLevel_chartAt_eq_dropCoord5` + `e.injOn`!
    obtain ⟨j₀, he_eq⟩ := regularLevel_chartAt_eq_dropCoord5 hg hreg p₀
    have hfd_g : ∀ x : Euc 5, fderiv ℝ g x = EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5) := fun x =>
      (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).hasFDerivAt.fderiv
    have hj₀4 : j₀ = 4 := by
      by_contra hne
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp e.open_source p₀ (mem_chart_source Euc4 p₀)
      let q : {x : Euc 5 // g x = 5 / 2} :=
        ⟨p₀.1 + (δ / 2) • EuclideanSpace.single j₀ (1 : ℝ), by
          have h4 : (EuclideanSpace.single j₀ (1 : ℝ) : Euc 5) 4 = 0 := by
            simp [EuclideanSpace.single, Ne.symm hne]
          change p₀.1 4 + (δ / 2) * (EuclideanSpace.single j₀ (1 : ℝ) : Euc 5) 4 = 5 / 2
          rw [h4, mul_zero, add_zero]; exact p₀.2⟩
      have hns : ‖(EuclideanSpace.single j₀ (1 : ℝ) : Euc 5)‖ = 1 := by
        have hsq : ‖(EuclideanSpace.single j₀ (1 : ℝ) : Euc 5)‖ ^ 2 = 1 := by
          rw [norm_sq_euc_eq_sum_sq, Finset.sum_eq_single j₀]
          · simp [EuclideanSpace.single]
          · intro b _ hb; simp [EuclideanSpace.single, hb]
          · intro h; exact (h (Finset.mem_univ j₀)).elim
        nlinarith [norm_nonneg (EuclideanSpace.single j₀ (1 : ℝ) : Euc 5)]
      have hq_src : q ∈ e.source := hδ_sub (by
        rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
        have hsub : q.1 - p₀.1 = (δ / 2) • EuclideanSpace.single j₀ (1 : ℝ) := by
          change p₀.1 + (δ / 2) • EuclideanSpace.single j₀ (1 : ℝ) - p₀.1 = _
          abel
        rw [hsub, norm_smul, Real.norm_of_nonneg (half_pos hδ_pos).le, hns, mul_one]
        linarith)
      have he_qp : e q = e p₀ := by
        rw [he_eq q, he_eq p₀]
        ext i
        have hne_i : j₀.succAbove i ≠ j₀ := Fin.succAbove_ne j₀ i
        have h0 : (EuclideanSpace.single j₀ (1 : ℝ) : Euc 5) (j₀.succAbove i) = 0 := by
          simp [EuclideanSpace.single, hne_i]
        change p₀.1 (j₀.succAbove i) + (δ / 2) * (EuclideanSpace.single j₀ (1 : ℝ) : Euc 5) (j₀.succAbove i) =
          p₀.1 (j₀.succAbove i)
        rw [h0, mul_zero, add_zero]
      have hqp : q = p₀ := e.injOn hq_src (mem_chart_source Euc4 p₀) he_qp
      have hcoord := congrArg (fun x : {x : Euc 5 // g x = 5 / 2} => x.1 j₀) hqp
      change p₀.1 j₀ + (δ / 2) * (EuclideanSpace.single j₀ (1 : ℝ) : Euc 5) j₀ = p₀.1 j₀ at hcoord
      have h1 : (EuclideanSpace.single j₀ (1 : ℝ) : Euc 5) j₀ = 1 := by
        simp [EuclideanSpace.single]
      rw [h1, mul_one] at hcoord
      linarith
    subst hj₀4
    have he_val : ∀ x : {x : Euc 5 // g x = 5 / 2}, e x = dropCoord5 4 x.1 := fun x => he_eq x
    -- Compute `e ∘ α` and `e ∘ β`:
    have heα : e ∘ α = (inlEuc (rfl : 2 + 2 = 4) : Euc 2 →L[ℝ] Euc 4) := by
      funext u; ext i
      change (e (α u)) i = _
      rw [he_val]
      fin_cases i <;> rfl
    have heβ : e ∘ β = (inrEuc (rfl : 2 + 2 = 4) : Euc 2 →L[ℝ] Euc 4) := by
      funext v; ext i
      change (e (β v)) i = _
      rw [he_val]
      fin_cases i <;> rfl
    have htd_id : transverseDiffMap (rfl : 2 + 2 = 4) (e ∘ α) (e ∘ β) 0 0 =
        ContinuousLinearMap.id ℝ (Euc 4) := by
      rw [heα, heβ]
      refine ContinuousLinearMap.ext fun z => ?_
      simp only [transverseDiffMap, ContinuousLinearMap.fderiv, _root_.add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      change prodEucEquiv (rfl : 2 + 2 = 4) (projLeft (rfl : 2 + 2 = 4) z, 0) +
          prodEucEquiv (rfl : 2 + 2 = 4) (0, projRight (rfl : 2 + 2 = 4) z) = z
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, prodEucEquiv_projLeft_projRight]
    -- Compute `levelFrameCLM g (5/2) (chartAt (Euc 5) p₀.1) e p₀ = id`:
    have hnormal : levelNormalVec g (chartAt (Euc 5) p₀.1) p₀.1 = EuclideanSpace.single (4 : Fin 5) (1 : ℝ) := by
      ext j
      change fderiv ℝ g p₀.1 (EuclideanSpace.single j (1 : ℝ)) = EuclideanSpace.single (4 : Fin 5) (1 : ℝ) j
      rw [hfd_g p₀.1]
      simp [EuclideanSpace.proj, EuclideanSpace.single, eq_comm]
    let lift4 : Euc4 →L[ℝ] Euc 5 :=
      LinearMap.toContinuousLinearMap
        { toFun := fun u => WithLp.toLp 2 ![u 0, u 1, u 2, u 3, (0 : ℝ)]
          map_add' := fun u₁ u₂ => by ext i; fin_cases i <;> simp
          map_smul' := fun c u => by ext i; fin_cases i <;> simp }
    have hsymm_ev : (chartAt (Euc 5) p₀.1 ∘ Subtype.val ∘ e.symm) =ᶠ[𝓝 (e p₀)]
        fun u : Euc4 => lift4 u + p₀.1 := by
      filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source Euc4 p₀))] with u hu
      have hdrop : dropCoord5 4 (e.symm u).1 = u := by
        rw [← he_val (e.symm u), e.right_inv hu]
      have h4 : (e.symm u).1 4 = 5 / 2 := (e.symm u).2
      change (e.symm u).1 = lift4 u + p₀.1
      ext i; fin_cases i
      · have h0 : (e.symm u).1 0 = u 0 := congrArg (fun z : Euc4 => z 0) hdrop
        simpa [lift4, p₀] using h0
      · have h1 : (e.symm u).1 1 = u 1 := congrArg (fun z : Euc4 => z 1) hdrop
        simpa [lift4, p₀] using h1
      · have h2 : (e.symm u).1 2 = u 2 := congrArg (fun z : Euc4 => z 2) hdrop
        simpa [lift4, p₀] using h2
      · have h3 : (e.symm u).1 3 = u 3 := congrArg (fun z : Euc4 => z 3) hdrop
        simpa [lift4, p₀] using h3
      · simpa [lift4, p₀] using h4
    have hfd_symm : fderiv ℝ (chartAt (Euc 5) p₀.1 ∘ Subtype.val ∘ e.symm) (e p₀) = lift4 := by
      have h1 : HasFDerivAt (fun u : Euc4 => lift4 u + p₀.1) lift4 (e p₀) := by
        have h := lift4.hasFDerivAt.add (hasFDerivAt_const p₀.1 (e p₀))
        rwa [add_zero] at h
      exact (h1.congr_of_eventuallyEq hsymm_ev).fderiv
    have hframe_id : levelFrameCLM g (5 / 2) (chartAt (Euc 5) p₀.1) e p₀ =
        ContinuousLinearMap.id ℝ (Euc 5) := by
      ext z i
      change (fderiv ℝ (chartAt (Euc 5) p₀.1 ∘ Subtype.val ∘ e.symm) (e p₀)
          ((euc4ProdRealIsoEuc5.symm z).1) +
          (euc4ProdRealIsoEuc5.symm z).2 • levelNormalVec g (chartAt (Euc 5) p₀.1) p₀.1) i = z i
      rw [hfd_symm, hnormal]
      fin_cases i <;> simp [lift4, euc4ProdRealIsoEuc5, EuclideanSpace.single]
    have hcs_euc : (SmoothOrientation.euclidean 5).chartSign (chartAt (Euc 5) p₀.1) p₀.1 = 1 := by
      have hfd : fderiv ℝ (chartAt (Euc 5) p₀.1) p₀.1 = ContinuousLinearMap.id ℝ (Euc 5) :=
        (hasFDerivAt_id p₀.1).fderiv
      change (if 0 < LinearMap.det (fderiv ℝ (chartAt (Euc 5) p₀.1) p₀.1).toLinearMap then (1 : ℤ) else -1) = 1
      rw [hfd, show (ContinuousLinearMap.id ℝ (Euc 5)).toLinearMap = LinearMap.id from rfl, LinearMap.det_id]
      norm_num
    have hcs4 : orient4.chartSign e p₀ = 1 := by
      change (SmoothOrientation.euclidean 5).chartSign (chartAt (Euc 5) p₀.1) p₀.1 *
          orientSign (LinearMap.det (levelFrameCLM g (5 / 2) (chartAt (Euc 5) p₀.1) e p₀).toLinearMap) = 1
      rw [hcs_euc, hframe_id,
        show (ContinuousLinearMap.id ℝ (Euc 5)).toLinearMap = LinearMap.id from rfl, LinearMap.det_id]
      unfold orientSign; norm_num
    unfold signedInterCount4D signedInterCount
    rw [finsum_eq_sum_of_fintype, Fintype.sum_unique]
    have hdef : (default : InterPair α β K K).1 = (0, 0) := rfl
    rw [hdef]
    unfold manifoldTransverseSign
    dsimp only
    rw [hα0]
    change orient4.chartSign e p₀ * transverseSign (rfl : 2 + 2 = 4) (e ∘ α) (e ∘ β) 0 0 = 1
    rw [hcs4, one_mul]
    unfold transverseSign
    rw [htd_id, show (ContinuousLinearMap.id ℝ (Euc 4)).toLinearMap = LinearMap.id from rfl, LinearMap.det_id]
    norm_num
  · -- (2) Stereographic 2-sphere coverage witness!
    exact ⟨sphere_eq_union_stereoCharts 2 zero_lt_one,
      stereographicSphereEmb_mem_sphere 2 zero_lt_one 0⟩
  · -- (3) Infinite `ℕ`-indexed exact spread-2 Kupka–Smale witness on coincident 2-disks in `Euc 4`!
    classical
    intro α₀ descW K
    have hα₀_sm : ∀ n, ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc 4)) ∞ (α₀ n) Set.univ := fun n => by
      have hcd : ContDiff ℝ ∞ (α₀ n) := by
        have hpi : ContDiff ℝ ∞ (fun u : Euc 2 => fun i : Fin 4 =>
            (![fun z : Euc 2 => (n : ℝ) + z 0 / 4, fun z : Euc 2 => z 1 / 4,
              fun _ => (0 : ℝ), fun _ => (0 : ℝ)] i) u) :=
          contDiff_pi.mpr fun i => by
            fin_cases i
            · exact contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.div_const 4)
            · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.div_const 4
            · exact contDiff_const
            · exact contDiff_const
        have hEq : α₀ n = fun u => WithLp.toLp 2 (fun i : Fin 4 =>
            (![fun z : Euc 2 => (n : ℝ) + z 0 / 4, fun z : Euc 2 => z 1 / 4,
              fun _ => (0 : ℝ), fun _ => (0 : ℝ)] i) u) := by
          funext u; ext i; fin_cases i <;> rfl
        rw [hEq]
        exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi
      exact hcd.contMDiff.contMDiffOn
    have hdescW_open : ∀ n, IsOpen (descW n) := fun n =>
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous continuous_const)
    have hα₀_in : ∀ n, ∀ u ∈ K, α₀ n u ∈ descW n := fun n u hu => by
      have hu1 : ‖u‖ ≤ 1 := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hu
      have hu0 : |u 0| ≤ 1 := (PiLp.norm_apply_le u 0).trans hu1
      have hlo : -1 ≤ u 0 := neg_le_of_abs_le hu0
      have hhi : u 0 ≤ 1 := le_of_abs_le hu0
      change (n : ℝ) - 1 / 2 < (n : ℝ) + u 0 / 4 ∧ (n : ℝ) + u 0 / 4 < (n : ℝ) + 1 / 2
      constructor <;> linarith
    have hdisjW : ∀ {n m : ℕ}, (2 : ℤ) < |(m : ℤ) - (n : ℤ)| → Disjoint (descW n) (descW m) := by
      intro n m hsp
      rw [Set.disjoint_left]
      intro z hzn hzm
      have hge3 : (3 : ℤ) ≤ |(m : ℤ) - (n : ℤ)| := by omega
      rcases le_or_gt (n : ℤ) (m : ℤ) with hle | hgt
      · have h3 : (n : ℝ) + 3 ≤ (m : ℝ) := by
          have : (3 : ℤ) ≤ (m : ℤ) - (n : ℤ) := by rwa [abs_of_nonneg (by omega)] at hge3
          exact_mod_cast (by omega : n + 3 ≤ m)
        linarith [hzn.2, hzm.1]
      · have h3 : (m : ℝ) + 3 ≤ (n : ℝ) := by
          have : (3 : ℤ) ≤ (n : ℤ) - (m : ℤ) := by
            rw [abs_of_neg (by omega)] at hge3; omega
          exact_mod_cast (by omega : m + 3 ≤ n)
        linarith [hzn.1, hzm.2]
    have hper : ∀ n : ℕ, ∃ H : Euc 4 ≃ₜ Euc 4,
        ContMDiff (𝓘(ℝ, Euc 4)) (𝓘(ℝ, Euc 4)) ∞ H ∧
        (∀ z ∉ descW n, H z = z) ∧
        (∀ u ∈ K, H (α₀ n u) ∈ descW n) ∧
        (∀ m, ∀ u ∈ K, ∀ v ∈ K, IsManifoldTransverseAt 4 (H ∘ α₀ n) (α₀ m) u v) := by
      intro n
      let In : Finset ℕ := Finset.Icc (n - 2) (n + 2)
      let eqv := Fintype.equivFin In
      obtain ⟨K_s, H, _, _, hKs_Ω, hH_sm, hHs_sm, hH_fix, _, _, _, _, htr⟩ :=
        exists_transverse_diffeo_on_manifold (rfl : 2 + 2 = 4)
          (α := fun idx : Fin (Fintype.card In) => α₀ (eqv.symm idx).1)
          (KA := fun _ => K) (UA := fun _ => Set.univ)
          (fun _ => isCompact_closedBall _ _) (fun _ => isOpen_univ) (fun _ => Set.subset_univ _)
          (fun idx => hα₀_sm _)
          (β := fun _ : Fin 1 => α₀ n) (KB := fun _ => K) (UB := fun _ => Set.univ)
          (fun _ => isCompact_closedBall _ _) (fun _ => isOpen_univ) (fun _ => Set.subset_univ _)
          (fun _ => hα₀_sm n)
          (hdescW_open n) (fun _ => by rintro _ ⟨u, hu, rfl⟩; exact hα₀_in n u hu)
      have hHs_fix : ∀ z ∉ descW n, H.symm z = z := fun z hz => by
        have h1 := congrArg H.symm (hH_fix z fun h => hz (hKs_Ω h))
        simpa using h1.symm
      have hHs_inv : ∀ z ∈ descW n, H.symm z ∈ descW n := fun z hz => by
        by_contra hnot
        have h1 : H (H.symm z) = H.symm z := hH_fix (H.symm z) fun h => hnot (hKs_Ω h)
        rw [H.apply_symm_apply] at h1
        exact hnot (h1 ▸ hz)
      refine ⟨H.symm, hHs_sm, hHs_fix, fun u hu => hHs_inv _ (hα₀_in n u hu), fun m u hu v hv => ?_⟩
      by_cases hsp : (2 : ℤ) < |(m : ℤ) - (n : ℤ)|
      · intro hEq
        exact False.elim (Set.disjoint_left.mp (hdisjW hsp) (hHs_inv _ (hα₀_in n u hu))
          (by change (H.symm ∘ α₀ n) u ∈ descW m; rw [hEq]; exact hα₀_in m v hv))
      · have hle2 : |(m : ℤ) - (n : ℤ)| ≤ 2 := not_lt.mp hsp
        rw [abs_le] at hle2
        have hm_In : m ∈ In := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        let idx := eqv ⟨m, hm_In⟩
        have hidx_eq : (eqv.symm idx).1 = m := congrArg Subtype.val (eqv.symm_apply_apply ⟨m, hm_In⟩)
        have htr0 := htr idx 0 v hv u hu
        rw [hidx_eq] at htr0
        have htr1 := isManifoldTransverseAt_comp_diffeo hHs_sm hH_sm
          (hH_sm.contMDiffAt.comp v ((hα₀_sm m).contMDiffAt (isOpen_univ.mem_nhds trivial)))
          ((hα₀_sm n).contMDiffAt (isOpen_univ.mem_nhds trivial)) htr0
        have hid : H.symm ∘ (H ∘ α₀ m) = α₀ m := funext fun z => H.symm_apply_apply (α₀ m z)
        rw [hid] at htr1
        exact isManifoldTransverseAt_symm htr1
    choose H_dn hH_sm hH_fix hH_in hH_tr using hper
    refine ⟨H_dn, hH_sm, hH_fix, hH_in, hH_tr, ?_, ?_⟩
    · intro n m
      exact finite_manifold_transverse_intersections (rfl : 2 + 2 = 4)
        (isCompact_closedBall 0 1) isOpen_univ (Set.subset_univ _) ((hH_sm n).comp_contMDiffOn (hα₀_sm n))
        (isCompact_closedBall 0 1) isOpen_univ (Set.subset_univ _) (hα₀_sm m) (hH_tr n m)
    · intro n m hsp
      apply signedInterCount4D_eq_zero_of_disjoint (rfl : 2 + 2 = 4) (SmoothOrientation.euclidean 4)
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hEq⟩
      exact Set.disjoint_left.mp (hdisjW hsp) (hH_in n u hu)
        (by change (H_dn n ∘ α₀ n) u ∈ descW m; rw [← hEq]; exact hα₀_in m v hv)
  · -- (4) Folded middle-level spheres witness (`foldedRank2 = foldedRank3 = 15 > 0`)!
    intro c
    have hr2 : ∀ n, foldedRank2 c c c 1 n = 15 := fun n => by
      simp [foldedRank2, rebinRank, foldedWidth, tripleSumRank, c]
    have hr3 : ∀ m, foldedRank3 c c c 1 m = 15 := fun m => by
      simp [foldedRank3, rebinRank, foldedWidth, tripleSumRank, c]
    -- Place each degree's spheres at distinct integer intervals `[3*k + offset]` in `ℝ`!
    let S_off : ℕ → (Σ k : ℕ, Fin (c k)) → Set ℝ := fun off p => {((3 * p.1 + off : ℕ) : ℝ)}
    have hdisj_self : ∀ off, Pairwise (Disjoint on S_off off) := fun off p₁ p₂ hne => by
      change Disjoint (S_off off p₁) (S_off off p₂)
      rw [Set.disjoint_singleton]
      intro hEq
      have hk : p₁.1 = p₂.1 := by
        have hnat : 3 * p₁.1 + off = 3 * p₂.1 + off := by exact_mod_cast hEq
        omega
      apply hne
      refine Sigma.ext hk ?_
      have h1 : p₁.2 = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
      have h2 : p₂.2 = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
      rw [h1, h2]
    have hdisj_cross : ∀ {o₁ o₂ : ℕ}, o₁ < 3 → o₂ < 3 → o₁ ≠ o₂ →
        ∀ p q, Disjoint (S_off o₁ p) (S_off o₂ q) := fun {o₁ o₂} ho₁ ho₂ hne p q => by
      rw [Set.disjoint_singleton]
      intro hEq
      have hnat : 3 * p.1 + o₁ = 3 * q.1 + o₂ := by exact_mod_cast hEq
      omega
    have hlf : ∀ off, LocallyFinite (S_off off) := fun off x => by
      refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, ?_⟩
      let N : ℕ := Nat.ceil (|x| + 1) + 1
      have hsub : {p : Σ k : ℕ, Fin (c k) | (S_off off p ∩ Metric.ball x 1).Nonempty} ⊆
          (fun k => (⟨k, ⟨0, Nat.zero_lt_one⟩⟩ : Σ k : ℕ, Fin (c k))) '' (Finset.range N : Set ℕ) := by
        rintro ⟨k, i⟩ ⟨y, hy1, hy2⟩
        rw [Set.mem_singleton_iff] at hy1; subst hy1
        rw [Metric.mem_ball, Real.dist_eq] at hy2
        have hle : ((3 * k + off : ℕ) : ℝ) < |x| + 1 := by
          have := (abs_sub_lt_iff.mp hy2).1
          linarith [le_abs_self x]
        have hkN : k < N := by
          have h1 : (k : ℝ) < |x| + 1 := by
            have : (k : ℝ) ≤ ((3 * k + off : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 3 * k + off)
            linarith
          have h2 : (k : ℝ) < (N : ℝ) := lt_of_lt_of_le h1 (by
            have := Nat.le_ceil (|x| + 1); dsimp [N]; push_cast; linarith)
          exact_mod_cast h2
        refine ⟨k, Finset.mem_range.mpr hkN, ?_⟩
        exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
      exact ((Finset.range N).finite_toSet.image _).subset hsub
    obtain ⟨belt, att, hb_disj, hb_lf, ha_disj, ha_lf, hb_eq, ha_eq⟩ :=
      exists_folded_disjoint_middleLevel_spheres_of_embedded (c₀ := c) (c₁ := c) (c₂ := c)
        (c₃ := c) (c₄ := c) (c₅ := c) 1
        (S_off 0) (S_off 1) (S_off 2)
        (hdisj_self 0) (hlf 0) (hdisj_self 1) (hlf 1) (hdisj_self 2) (hlf 2)
        (hdisj_cross (by omega) (by omega) (by omega))
        (hdisj_cross (by omega) (by omega) (by omega))
        (hdisj_cross (by omega) (by omega) (by omega))
        (S_off 0) (S_off 1) (S_off 2)
        (hdisj_self 0) (hlf 0) (hdisj_self 1) (hlf 1) (hdisj_self 2) (hlf 2)
        (hdisj_cross (by omega) (by omega) (by omega))
        (hdisj_cross (by omega) (by omega) (by omega))
        (hdisj_cross (by omega) (by omega) (by omega))
    refine ⟨hr2, hr3, belt, att, hb_disj, hb_lf, ha_disj, ha_lf, fun x => ?_, fun y => ?_⟩
    · rw [hb_eq x]
      rcases foldedRank2SigmaEquiv c c c 1 x with p | p | p <;> exact Set.singleton_nonempty _
    · rw [ha_eq y]
      rcases foldedRank3SigmaEquiv c c c 1 y with p | p | p <;> exact Set.singleton_nonempty _

end NonVacuityUnconditional5D

end AssemblyBridgesAndNonVacuity

end Poincare4DModern.Outer
