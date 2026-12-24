import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_A8_TubularBlending4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# OAI A8 Self-Plumbed Immersion Normalization and Gluing in 4D

This module builds the 4-manifold self-plumbing normalization and gluing machinery used in
Task W2-A8 (deliverable 2: kinky-disc OAI `TowerStage .partiallyCapped` chart lemma):

1. **Standard orientation on `Euc4` & orientation/sign invariants**:
   - `stdSmoothOrientation4D : SmoothOrientation4D Euc4`
   - `det_transverseDiffMap_swap`, `manifoldTransverseSign4D_symm`, `manifoldTransverseSign4D_eq_pm_one`
   - `frameOrientSignAt4D`, `frameOrientSignAt4D_const`, `frameOrientSign4D` (chart-independent
     frame orientation sign of a regular framed disc immersion on `ClosedD2`)
2. **Double-point finiteness, unordered enumeration, and intrinsic self-intersection twist**:
   - `orderedDPSet4D`, `finite_orderedDPSet4D`
   - `exists_unordered_doublePoints_4D`
   - `selfInterSignSum4D`, `selfInterTwist4D`, `discSelfInterSignSum`, `discSelfInterTwist`
3. **Self-plumbed normal form (`SelfPlumbedMap4D`)**:
   - `exists_normalized_selfPlumbed_map_4D`: normalizes any regular smooth framed map `F : Euc4 → M`
     with finitely many transverse self-intersections in `OpenD2` into standard orthogonal plumbing
     coordinates `(u, euc2SignCLE_A8 (σ i) w)` / `(euc2SignCLE_A8 (σ i) w, v)` inside disjoint
     product charts around each double point, fixing `w = 0` and leaving a boundary collar untouched.
4. **Tubular gluing (`exists_glued_selfPlumbed_embedding_4D`)**:
   - Given two `SelfPlumbedMap4D`s with identical double-point coordinates `(k, a, b)` and plumbing
     signs `σ` — one in `(Euc4, stdSmoothOrientation4D)` and one in `(M, orient)` — produces a
     smooth open embedding `Φ : W ↪ M` from an open neighborhood `W = F₁_tilde '' D` of the model
     disc onto an open neighborhood of the manifold disc inside a prescribed open set `Ω`, agreeing
     with `F₂ ∘ F₁⁻¹` along the entire boundary collar.
-/

namespace Poincare4DModern.Core

open Set Filter Topology Metric
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

noncomputable section

/-! ## Section 1 — Standard Orientation on `Euc4`, Sign Symmetry, and Frame Orientation -/

@[simp] lemma euc4SwapCLE_A8_apply_apply (x : Euc4) :
    euc4SwapCLE_A8 (euc4SwapCLE_A8 x) = x :=
  euc4SwapCLE_A8.left_inv x

/-- Helper: continuity of `L ↦ LinearMap.det L.toLinearMap` on `Euc4 →L[ℝ] Euc4`. -/
lemma continuous_det_euc4_clm_A8 :
    Continuous (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) := by
  let b4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have heq : (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) =
      fun L => Matrix.det (LinearMap.toMatrix b4 b4 L.toLinearMap) :=
    funext fun L => (LinearMap.det_toMatrix b4 L.toLinearMap).symm
  rw [heq]
  refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
  have hcont_ij : Continuous (fun L : Euc4 →L[ℝ] Euc4 => (L (euc4BasisFun j)) i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp
      (ContinuousLinearMap.apply ℝ Euc4 (euc4BasisFun j)).continuous
  simpa only [LinearMap.toMatrix_apply, b4, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    ContinuousLinearMap.coe_coe, euc4BasisFun] using hcont_ij

/-- Helper: sign-of-product identity for nonzero reals. -/
lemma sign_mul_nonzero_int_A8 {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (if 0 < a * b then (1 : ℤ) else -1) =
      (if 0 < a then (1 : ℤ) else -1) * (if 0 < b then (1 : ℤ) else -1) := by
  rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
  · have hpos : 0 < a * b := mul_pos_of_neg_of_neg ha' hb'
    simp [hpos, not_lt.mpr ha'.le, not_lt.mpr hb'.le]
  · have hneg : a * b < 0 := mul_neg_of_neg_of_pos ha' hb'
    simp [not_lt.mpr hneg.le, not_lt.mpr ha'.le, hb']
  · have hneg : a * b < 0 := mul_neg_of_pos_of_neg ha' hb'
    simp [not_lt.mpr hneg.le, ha', not_lt.mpr hb'.le]
  · have hpos : 0 < a * b := mul_pos ha' hb'
    simp [hpos, ha', hb']

/-- Any chart `e` in the `C^∞` maximal atlas of `Euc4` has invertible derivative on `e.source`. -/
lemma det_fderiv_chart_euc4_ne_zero_A8
    {e : OpenPartialHomeomorph Euc4 Euc4}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ Euc4)
    {p : Euc4} (hp : p ∈ e.source) :
    LinearMap.det (fderiv ℝ e p).toLinearMap ≠ 0 := by
  have he_cd : ContDiffAt ℝ ∞ e p :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hp))
  have hsymm_cd : ContDiffAt ℝ ∞ e.symm (e p) :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
        (e.open_target.mem_nhds (e.map_source hp)))
  have hev : (e.symm ∘ e) =ᶠ[𝓝 p] id :=
    Filter.eventually_of_mem (e.open_source.mem_nhds hp) fun q hq => e.left_inv hq
  have hcomp := (hsymm_cd.differentiableAt (by simp)).hasFDerivAt.comp p
    (he_cd.differentiableAt (by simp)).hasFDerivAt
  have hid : (fderiv ℝ e.symm (e p)).comp (fderiv ℝ e p) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← hcomp.fderiv, hev.fderiv_eq, fderiv_id]
  have hdet := congrArg (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) hid
  rw [show (ContinuousLinearMap.id ℝ Euc4).toLinearMap = LinearMap.id from rfl, LinearMap.det_id] at hdet
  change LinearMap.det ((fderiv ℝ e.symm (e p)).toLinearMap.comp (fderiv ℝ e p).toLinearMap) = 1 at hdet
  rw [LinearMap.det_comp] at hdet
  exact right_ne_zero_of_mul_eq_one hdet

/-- Standard positive smooth orientation on `Euc4`: `chartSign e p = sign(det(Df_e(p)))`. -/
def stdSmoothOrientation4D : SmoothOrientation4D Euc4 where
  chartSign e p := if 0 < LinearMap.det (fderiv ℝ e p).toLinearMap then 1 else -1
  chartSign_eq_pm_one e _ p _ := by
    split_ifs <;> simp
  chartSign_compat e₁ he₁ e₂ he₂ p hp₁ hp₂ := by
    have he₁_cd : ContDiffAt ℝ ∞ e₁ p :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt (e₁.open_source.mem_nhds hp₁))
    have he₁s_cd : ContDiffAt ℝ ∞ e₁.symm (e₁ p) :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_symm_of_mem_maximalAtlas he₁).contMDiffAt
          (e₁.open_target.mem_nhds (e₁.map_source hp₁)))
    have he₂_cd : ContDiffAt ℝ ∞ e₂ p :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_of_mem_maximalAtlas he₂).contMDiffAt (e₂.open_source.mem_nhds hp₂))
    have htr_cd : ContDiffAt ℝ ∞ (e₂ ∘ e₁.symm) (e₁ p) := by
      have hp' : e₁.symm (e₁ p) = p := e₁.left_inv hp₁
      exact (hp' ▸ he₂_cd).comp (e₁ p) he₁s_cd
    have hev : ((e₂ ∘ e₁.symm) ∘ e₁) =ᶠ[𝓝 p] e₂ :=
      Filter.eventually_of_mem (e₁.open_source.mem_nhds hp₁) fun q hq => by
        simp [e₁.left_inv hq]
    have hcomp := (htr_cd.differentiableAt (by simp)).hasFDerivAt.comp p
      (he₁_cd.differentiableAt (by simp)).hasFDerivAt
    have hfd : fderiv ℝ e₂ p = (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).comp (fderiv ℝ e₁ p) := by
      rw [← hev.fderiv_eq, hcomp.fderiv]
    have hdet_eq : LinearMap.det (fderiv ℝ e₂ p).toLinearMap =
        LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap *
          LinearMap.det (fderiv ℝ e₁ p).toLinearMap := by
      rw [hfd]; exact LinearMap.det_comp _ _
    have hdet₁ : LinearMap.det (fderiv ℝ e₁ p).toLinearMap ≠ 0 :=
      det_fderiv_chart_euc4_ne_zero_A8 he₁ hp₁
    have hdet₂ : LinearMap.det (fderiv ℝ e₂ p).toLinearMap ≠ 0 :=
      det_fderiv_chart_euc4_ne_zero_A8 he₂ hp₂
    have hdet_tr : LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap ≠ 0 :=
      left_ne_zero_of_mul (hdet_eq ▸ hdet₂)
    rw [hdet_eq, sign_mul_nonzero_int_A8 hdet_tr hdet₁]
  chartSign_locallyConstant e he p hp := by
    have he_on : ContDiffOn ℝ ∞ e e.source :=
      contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_maximalAtlas he)
    have hdet_cont : ContinuousAt (fun q : Euc4 => LinearMap.det (fderiv ℝ e q).toLinearMap) p :=
      (continuous_det_euc4_clm_A8.comp_continuousOn
        (he_on.continuousOn_fderiv_of_isOpen e.open_source (by simp))).continuousAt
        (e.open_source.mem_nhds hp)
    have hdet_ne : LinearMap.det (fderiv ℝ e p).toLinearMap ≠ 0 :=
      det_fderiv_chart_euc4_ne_zero_A8 he hp
    rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
    · filter_upwards [hdet_cont.eventually (isOpen_Iio.mem_nhds hneg)] with q hq
      simp [not_lt.mpr hq.le, not_lt.mpr hneg.le]
    · filter_upwards [hdet_cont.eventually (isOpen_Ioi.mem_nhds hpos)] with q hq
      simp [hq, hpos]

@[simp] lemma stdSmoothOrientation4D_chartAt (p : Euc4) :
    stdSmoothOrientation4D.chartSign (chartAt Euc4 p) p = 1 := by
  dsimp only [stdSmoothOrientation4D]
  have hid : (chartAt Euc4 p : Euc4 → Euc4) = id := rfl
  rw [hid, fderiv_id]
  simp

lemma manifoldTransverseSign4D_stdSmoothOrientation4D (α β : Euc2 → Euc4) (a b : Euc2) :
    manifoldTransverseSign4D stdSmoothOrientation4D α β a b =
      transverseSign (show 2 + 2 = 4 by norm_num) α β a b := by
  dsimp only [manifoldTransverseSign4D]
  rw [stdSmoothOrientation4D_chartAt, one_mul]
  rfl

/-- In dimension `2 + 2 = 4`, swapping the two sheets multiplies `transverseDiffMap` on the right
by `euc4SwapCLE_A8` (which has determinant `+1`), preserving the determinant identically. -/
lemma det_transverseDiffMap_swap (α β : Euc2 → Euc4) (a b : Euc2) :
    LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) β α b a).toLinearMap =
      LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) α β a b).toLinearMap := by
  have hcomp : transverseDiffMap (show 2 + 2 = 4 by norm_num) β α b a =
      (transverseDiffMap (show 2 + 2 = 4 by norm_num) α β a b).comp
        euc4SwapCLE_A8.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext; intro z
    have hL : projLeft (show 2 + 2 = 4 by norm_num) (euc4SwapCLE_A8 z) =
        projRight (show 2 + 2 = 4 by norm_num) z := by
      apply PiLp.ext; intro i; fin_cases i <;> rfl
    have hR : projRight (show 2 + 2 = 4 by norm_num) (euc4SwapCLE_A8 z) =
        projLeft (show 2 + 2 = 4 by norm_num) z := by
      apply PiLp.ext; intro i; fin_cases i <;> rfl
    simp only [transverseDiffMap, ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearEquiv.coe_coe, hL, hR, add_comm]
  rw [hcomp]
  change LinearMap.det ((transverseDiffMap (show 2 + 2 = 4 by norm_num) α β a b).toLinearMap.comp
    euc4SwapCLE_A8.toContinuousLinearMap.toLinearMap) = _
  rw [LinearMap.det_comp, det_euc4SwapCLE_A8, mul_one]

/-- Symmetry of `manifoldTransverseSign4D` in dimension `2 + 2 = 4`. -/
lemma manifoldTransverseSign4D_symm
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (α β : Euc2 → M) (a b : Euc2) (heq : α a = β b) :
    manifoldTransverseSign4D orient β α b a = manifoldTransverseSign4D orient α β a b := by
  dsimp only [manifoldTransverseSign4D, transverseSign]
  rw [← heq]
  have hdet := det_transverseDiffMap_swap (chartAt Euc4 (α a) ∘ α) (chartAt Euc4 (α a) ∘ β) a b
  congr 1
  change (if 0 < LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
      (chartAt Euc4 (α a) ∘ β) (chartAt Euc4 (α a) ∘ α) b a).toLinearMap then (1 : ℤ)
    else if LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
      (chartAt Euc4 (α a) ∘ β) (chartAt Euc4 (α a) ∘ α) b a).toLinearMap < 0 then -1 else 0) =
    if 0 < LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
      (chartAt Euc4 (α a) ∘ α) (chartAt Euc4 (α a) ∘ β) a b).toLinearMap then 1
    else if LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
      (chartAt Euc4 (α a) ∘ α) (chartAt Euc4 (α a) ∘ β) a b).toLinearMap < 0 then -1 else 0
  rw [hdet]

/-- At any transverse intersection, `manifoldTransverseSign4D` is `±1`. -/
lemma manifoldTransverseSign4D_eq_pm_one
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α β : Euc2 → M} {a b : Euc2}
    (heq : α a = β b) (htransv : IsManifoldTransverseAt 4 α β a b) :
    manifoldTransverseSign4D orient α β a b = 1 ∨ manifoldTransverseSign4D orient α β a b = -1 := by
  let e := chartAt Euc4 (α a)
  have htr : LinearMap.range (fderiv ℝ (e ∘ α) a).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (e ∘ β) b).toLinearMap = ⊤ := by
    have h := htransv heq
    simpa [IsTransverseAt, e] using h
  let D_val : ℝ := LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ α) (e ∘ β) a b).toLinearMap
  have hdet_ne : D_val ≠ 0 := by
    dsimp only [D_val, transverseDiffMap]
    rw [det_ne_zero_iff_range_eq_top, range_add_comp_proj]
    exact htr
  have hcs := orient.chartSign_eq_pm_one e (IsManifold.chart_mem_maximalAtlas (α a)) (α a) (mem_chart_source Euc4 (α a))
  dsimp only [manifoldTransverseSign4D, transverseSign]
  change (orient.chartSign e (α a) * (if 0 < D_val then (1 : ℤ) else if D_val < 0 then -1 else 0) = 1) ∨
    (orient.chartSign e (α a) * (if 0 < D_val then (1 : ℤ) else if D_val < 0 then -1 else 0) = -1)
  rcases hcs with hcs | hcs <;> rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
  · right; simp [hcs, not_lt.mpr hneg.le, hneg]
  · left; simp [hcs, hpos]
  · left; simp [hcs, not_lt.mpr hneg.le, hneg]
  · right; simp [hcs, hpos]

/-- Pointwise frame orientation sign `±1` of a smooth framed map `F : Euc4 → M` at `(u, 0)`. -/
def frameOrientSignAt4D
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (F : Euc4 → M) (u : Euc2) : ℤ :=
  let p := F (euc2ProdToEuc4 (u, 0))
  let e := chartAt Euc4 p
  orient.chartSign e p *
    (if 0 < LinearMap.det (fderiv ℝ (e ∘ F) (euc2ProdToEuc4 (u, 0))).toLinearMap then 1 else -1)

/-- `frameOrientSignAt4D` is independent of the maximal-atlas chart `e` at `F(u, 0)`. -/
lemma frameOrientSignAt4D_eq_any_chart
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {F : Euc4 → M} {u : Euc2}
    (hF : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F)
    (hbij : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F (euc2ProdToEuc4 (u, 0))) ∘ F) (euc2ProdToEuc4 (u, 0))))
    {e : OpenPartialHomeomorph M Euc4}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (hp : F (euc2ProdToEuc4 (u, 0)) ∈ e.source) :
    frameOrientSignAt4D orient F u =
      orient.chartSign e (F (euc2ProdToEuc4 (u, 0))) *
        (if 0 < LinearMap.det (fderiv ℝ (e ∘ F) (euc2ProdToEuc4 (u, 0))).toLinearMap then 1 else -1) := by
  let z := euc2ProdToEuc4 (u, 0)
  let p := F z
  let e₀ := chartAt Euc4 p
  have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp₀ : p ∈ e₀.source := mem_chart_source Euc4 p
  have hF₀_cd : ContDiffAt ℝ ∞ (e₀ ∘ F) z :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he₀).contMDiffAt (e₀.open_source.mem_nhds hp₀)).comp z
        hF.contMDiffAt)
  have htr_cd : ContDiffAt ℝ ∞ (e ∘ e₀.symm) (e₀ p) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₀.symm (e₀ p) :=
      (contMDiffOn_symm_of_mem_maximalAtlas he₀).contMDiffAt (e₀.open_target.mem_nhds (e₀.map_source hp₀))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (e₀.symm (e₀ p)) := by
      rw [e₀.left_inv hp₀]
      exact (contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hp)
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp (e₀ p) h1)
  have htr_inv_cd : ContDiffAt ℝ ∞ (e₀ ∘ e.symm) (e p) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm (e p) :=
      (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds (e.map_source hp))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₀ (e.symm (e p)) := by
      rw [e.left_inv hp]
      exact (contMDiffOn_of_mem_maximalAtlas he₀).contMDiffAt (e₀.open_source.mem_nhds hp₀)
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp (e p) h1)
  have hdet_tr_ne : LinearMap.det (fderiv ℝ (e ∘ e₀.symm) (e₀ p)).toLinearMap ≠ 0 := by
    have hev_id : ((e₀ ∘ e.symm) ∘ (e ∘ e₀.symm)) =ᶠ[𝓝 (e₀ p)] id := by
      have hmem : e₀ p ∈ e₀.target ∩ e₀.symm ⁻¹' (e₀.source ∩ e.source) :=
        ⟨e₀.map_source hp₀, by
          change e₀.symm (e₀ p) ∈ e₀.source ∧ e₀.symm (e₀ p) ∈ e.source
          rw [e₀.left_inv hp₀]; exact ⟨hp₀, hp⟩⟩
      refine Filter.eventually_of_mem
        ((e₀.continuousOn_symm.isOpen_inter_preimage e₀.open_target (e₀.open_source.inter e.open_source)).mem_nhds hmem)
        fun y hy => ?_
      change e₀ (e.symm (e (e₀.symm y))) = y
      rw [e.left_inv hy.2.2, e₀.right_inv hy.1]
    have hcomp_id := ((show e (e₀.symm (e₀ p)) = e p by rw [e₀.left_inv hp₀]) ▸
      (htr_inv_cd.differentiableAt (by simp)).hasFDerivAt).comp (e₀ p)
      (htr_cd.differentiableAt (by simp)).hasFDerivAt
    have hid : (fderiv ℝ (e₀ ∘ e.symm) (e p)).comp (fderiv ℝ (e ∘ e₀.symm) (e₀ p)) =
        ContinuousLinearMap.id ℝ Euc4 := by
      have heq1 := hcomp_id.fderiv
      rw [hev_id.fderiv_eq, fderiv_id] at heq1
      simpa [e₀.left_inv hp₀] using heq1.symm
    have hdet := congrArg (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) hid
    rw [show (ContinuousLinearMap.id ℝ Euc4).toLinearMap = LinearMap.id from rfl, LinearMap.det_id] at hdet
    change LinearMap.det ((fderiv ℝ (e₀ ∘ e.symm) (e p)).toLinearMap.comp
      (fderiv ℝ (e ∘ e₀.symm) (e₀ p)).toLinearMap) = 1 at hdet
    rw [LinearMap.det_comp] at hdet
    exact right_ne_zero_of_mul_eq_one hdet
  have hev_F : ((e ∘ e₀.symm) ∘ (e₀ ∘ F)) =ᶠ[𝓝 z] (e ∘ F) :=
    Filter.eventually_of_mem (hF.continuous.continuousAt.preimage_mem_nhds (e₀.open_source.mem_nhds hp₀))
      fun q hq => by change e (e₀.symm (e₀ (F q))) = e (F q); rw [e₀.left_inv hq]
  have hcomp_F := (htr_cd.differentiableAt (by simp)).hasFDerivAt.comp z
    (hF₀_cd.differentiableAt (by simp)).hasFDerivAt
  have hfd_F : fderiv ℝ (e ∘ F) z = (fderiv ℝ (e ∘ e₀.symm) (e₀ p)).comp (fderiv ℝ (e₀ ∘ F) z) := by
    rw [← hev_F.fderiv_eq, hcomp_F.fderiv]
  have hdet_F₀ : LinearMap.det (fderiv ℝ (e₀ ∘ F) z).toLinearMap ≠ 0 :=
    (bijective_iff_det_ne_zero_A8 _).mp hbij
  have hdet_eq : LinearMap.det (fderiv ℝ (e ∘ F) z).toLinearMap =
      LinearMap.det (fderiv ℝ (e ∘ e₀.symm) (e₀ p)).toLinearMap *
        LinearMap.det (fderiv ℝ (e₀ ∘ F) z).toLinearMap := by
    rw [hfd_F]; exact LinearMap.det_comp _ _
  have hcompat := orient.chartSign_compat e₀ he₀ e he p hp₀ hp
  dsimp only [frameOrientSignAt4D]
  rw [hcompat, hdet_eq, sign_mul_nonzero_int_A8 hdet_tr_ne hdet_F₀]
  have hsq : (if 0 < LinearMap.det (fderiv ℝ (e ∘ e₀.symm) (e₀ p)).toLinearMap then (1 : ℤ) else -1) *
      (if 0 < LinearMap.det (fderiv ℝ (e ∘ e₀.symm) (e₀ p)).toLinearMap then (1 : ℤ) else -1) = 1 := by
    split_ifs <;> norm_num
  calc orient.chartSign e₀ p * (if 0 < LinearMap.det (fderiv ℝ (e₀ ∘ F) z).toLinearMap then (1 : ℤ) else -1)
      = ((if 0 < LinearMap.det (fderiv ℝ (e ∘ e₀.symm) (e₀ p)).toLinearMap then (1 : ℤ) else -1) *
         (if 0 < LinearMap.det (fderiv ℝ (e ∘ e₀.symm) (e₀ p)).toLinearMap then (1 : ℤ) else -1)) *
        (orient.chartSign e₀ p * (if 0 < LinearMap.det (fderiv ℝ (e₀ ∘ F) z).toLinearMap then (1 : ℤ) else -1)) := by
        rw [hsq, one_mul]
    _ = ((if 0 < LinearMap.det (fderiv ℝ (e ∘ e₀.symm) (e₀ p)).toLinearMap then (1 : ℤ) else -1) *
         orient.chartSign e₀ p) *
        ((if 0 < LinearMap.det (fderiv ℝ (e ∘ e₀.symm) (e₀ p)).toLinearMap then (1 : ℤ) else -1) *
         (if 0 < LinearMap.det (fderiv ℝ (e₀ ∘ F) z).toLinearMap then (1 : ℤ) else -1)) := by ring

/-- `frameOrientSignAt4D` is constant on the connected closed disc `ClosedD2`. -/
lemma frameOrientSignAt4D_const
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {F : Euc4 → M}
    (hF : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F)
    (hbij : ∀ u ∈ ClosedD2, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F (euc2ProdToEuc4 (u, 0))) ∘ F) (euc2ProdToEuc4 (u, 0))))
    {u : Euc2} (hu : u ∈ ClosedD2) :
    frameOrientSignAt4D orient F u = frameOrientSignAt4D orient F 0 := by
  let g : Euc2 → ℤ := frameOrientSignAt4D orient F
  have hloc : ∀ x ∈ ClosedD2, ∃ U : Set Euc2, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U ∩ ClosedD2, g y = g x := by
    intro x hx
    let p := F (euc2ProdToEuc4 (x, 0))
    let e := chartAt Euc4 p
    have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas p
    have hp : p ∈ e.source := mem_chart_source Euc4 p
    have hcore_cont : Continuous (fun y : Euc2 => F (euc2ProdToEuc4 (y, 0))) :=
      hF.continuous.comp (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))
    -- Open neighborhood of `x` where `F(y, 0) ∈ e.source` and `orient.chartSign e (F(y, 0))` is constant:
    have hcs_nhds := orient.chartSign_locallyConstant e he p hp
    have hpre_nhds : {y : Euc2 | F (euc2ProdToEuc4 (y, 0)) ∈ e.source ∧
        orient.chartSign e (F (euc2ProdToEuc4 (y, 0))) = orient.chartSign e p} ∈ 𝓝 x :=
      hcore_cont.continuousAt.preimage_mem_nhds
        (Filter.inter_mem (e.open_source.mem_nhds hp) hcs_nhds)
    -- Open neighborhood of `(x, 0)` where `e ∘ F` is `ContDiffOn ℝ ∞`:
    let W_src : Set Euc4 := F ⁻¹' e.source
    have hW_open : IsOpen W_src := e.open_source.preimage hF.continuous
    have heF_on : ContDiffOn ℝ ∞ (e ∘ F) W_src :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas he).comp hF.contMDiffOn (fun _ hz => hz))
    have hdet_cont : ContinuousAt
        (fun y : Euc2 => LinearMap.det (fderiv ℝ (e ∘ F) (euc2ProdToEuc4 (y, 0))).toLinearMap) x := by
      have h1 : ContinuousAt (fun z : Euc4 => LinearMap.det (fderiv ℝ (e ∘ F) z).toLinearMap)
          (euc2ProdToEuc4 (x, 0)) :=
        (continuous_det_euc4_clm_A8.comp_continuousOn
          (heF_on.continuousOn_fderiv_of_isOpen hW_open (by simp))).continuousAt
          (hW_open.mem_nhds hp)
      have harg_c : ContinuousAt (fun y : Euc2 => euc2ProdToEuc4 (y, 0)) x :=
        (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const)).continuousAt
      exact ContinuousAt.comp (f := fun y : Euc2 => euc2ProdToEuc4 (y, 0)) h1 harg_c
    have hdet_x_ne : LinearMap.det (fderiv ℝ (e ∘ F) (euc2ProdToEuc4 (x, 0))).toLinearMap ≠ 0 :=
      (bijective_iff_det_ne_zero_A8 _).mp (hbij x hx)
    have hdet_sign_nhds :
        {y : Euc2 | (if 0 < LinearMap.det (fderiv ℝ (e ∘ F) (euc2ProdToEuc4 (y, 0))).toLinearMap then (1 : ℤ) else -1) =
          (if 0 < LinearMap.det (fderiv ℝ (e ∘ F) (euc2ProdToEuc4 (x, 0))).toLinearMap then (1 : ℤ) else -1)} ∈ 𝓝 x := by
      rcases lt_or_gt_of_ne hdet_x_ne with hneg | hpos
      · filter_upwards [hdet_cont.eventually (isOpen_Iio.mem_nhds hneg)] with y hy
        simp [not_lt.mpr hy.le, not_lt.mpr hneg.le]
      · filter_upwards [hdet_cont.eventually (isOpen_Ioi.mem_nhds hpos)] with y hy
        simp [hy, hpos]
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem hpre_nhds hdet_sign_nhds)
    refine ⟨U, hU_open, hxU, fun y ⟨hyU, hyD⟩ => ?_⟩
    have hy1 := (hU_sub hyU).1
    have hy2 := (hU_sub hyU).2
    have hgy := frameOrientSignAt4D_eq_any_chart orient hF (hbij y hyD) he hy1.1
    change g y = g x
    dsimp only [g]
    rw [hgy, hy1.2, hy2]
    rfl
  let S_eq : Set Euc2 := {y : Euc2 | ∃ x ∈ ClosedD2, g x = g 0 ∧ ∃ U : Set Euc2, IsOpen U ∧ x ∈ U ∧
      (∀ z ∈ U ∩ ClosedD2, g z = g x) ∧ y ∈ U}
  let S_ne : Set Euc2 := {y : Euc2 | ∃ x ∈ ClosedD2, g x ≠ g 0 ∧ ∃ U : Set Euc2, IsOpen U ∧ x ∈ U ∧
      (∀ z ∈ U ∩ ClosedD2, g z = g x) ∧ y ∈ U}
  have hS_eq_open : IsOpen S_eq := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hxD, hgx, U, hU_open, hxU, hU_eq, hyU⟩
    exact Filter.mem_of_superset (hU_open.mem_nhds hyU) fun z hz => ⟨x, hxD, hgx, U, hU_open, hxU, hU_eq, hz⟩
  have hS_ne_open : IsOpen S_ne := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hxD, hgx, U, hU_open, hxU, hU_eq, hyU⟩
    exact Filter.mem_of_superset (hU_open.mem_nhds hyU) fun z hz => ⟨x, hxD, hgx, U, hU_open, hxU, hU_eq, hz⟩
  have hcov : ClosedD2 ⊆ S_eq ∪ S_ne := by
    intro y hy
    obtain ⟨U, hU_open, hyU, hU_eq⟩ := hloc y hy
    by_cases hgy : g y = g 0
    · exact Or.inl ⟨y, hy, hgy, U, hU_open, hyU, hU_eq, hyU⟩
    · exact Or.inr ⟨y, hy, hgy, U, hU_open, hyU, hU_eq, hyU⟩
  have h0_eq : (0 : Euc2) ∈ ClosedD2 ∩ S_eq := by
    have h0D : (0 : Euc2) ∈ ClosedD2 := mem_closedBall_self zero_le_one
    obtain ⟨U, hU_open, h0U, hU_eq⟩ := hloc 0 h0D
    exact ⟨h0D, 0, h0D, rfl, U, hU_open, h0U, hU_eq, h0U⟩
  have hdisj : (ClosedD2 ∩ (S_eq ∩ S_ne)).Nonempty → False := by
    rintro ⟨z, hzD, ⟨x₁, _, hx₁, U₁, _, _, hU₁, hzU₁⟩, ⟨x₂, _, hx₂, U₂, _, _, hU₂, hzU₂⟩⟩
    have h1 : g z = g x₁ := hU₁ z ⟨hzU₁, hzD⟩
    have h2 : g z = g x₂ := hU₂ z ⟨hzU₂, hzD⟩
    exact hx₂ (h2.symm.trans (h1.trans hx₁))
  by_contra hne
  have hu_ne : u ∈ ClosedD2 ∩ S_ne := by
    obtain ⟨U, hU_open, huU, hU_eq⟩ := hloc u hu
    exact ⟨hu, u, hu, hne, U, hU_open, huU, hU_eq, huU⟩
  have hconn : IsPreconnected ClosedD2 := (convex_closedBall (0 : Euc2) 1).isPreconnected
  exact hdisj (hconn S_eq S_ne hS_eq_open hS_ne_open hcov ⟨0, h0_eq⟩ ⟨u, hu_ne⟩)

/-- Canonical frame orientation sign (`±1`) of a framed disc immersion `F : Euc4 → M`. -/
def frameOrientSign4D
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (F : Euc4 → M) : ℤ :=
  frameOrientSignAt4D orient F 0

lemma frameOrientSign4D_eq_pm_one
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (F : Euc4 → M) :
    frameOrientSign4D orient F = 1 ∨ frameOrientSign4D orient F = -1 := by
  dsimp only [frameOrientSign4D, frameOrientSignAt4D]
  let p := F (euc2ProdToEuc4 (0, 0))
  have hcs := orient.chartSign_eq_pm_one (chartAt Euc4 p) (IsManifold.chart_mem_maximalAtlas p) p (mem_chart_source Euc4 p)
  rcases hcs with hcs | hcs <;> split_ifs <;> simp [p, hcs]

lemma frameOrientSign4D_stdSmoothOrientation4D (F : Euc4 → Euc4) :
    frameOrientSign4D stdSmoothOrientation4D F =
      if 0 < LinearMap.det (fderiv ℝ F 0).toLinearMap then 1 else -1 := by
  dsimp only [frameOrientSign4D, frameOrientSignAt4D]
  have h0 : euc2ProdToEuc4 ((0 : Euc2), (0 : Euc2)) = (0 : Euc4) := by
    apply PiLp.ext; intro i; fin_cases i <;> rfl
  rw [h0, stdSmoothOrientation4D_chartAt, one_mul]
  rfl

/-! ## Section 2 — Finite Double Points, Unordered Enumeration, and Self-Intersection Invariants -/

/-- Ordered self-intersection set of `core : Euc2 → M` on `ClosedD2`. -/
def orderedDPSet4D {M : Type*} (core : Euc2 → M) : Set (Euc2 × Euc2) :=
  {p : Euc2 × Euc2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧ p.1 ≠ p.2 ∧ core p.1 = core p.2}

/-- Local injectivity of a smooth `Euc4 → M` map with bijective chart derivative at `z₀`. -/
lemma locally_injective_of_bijective_fderiv_4D
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {F : Euc4 → M} {z₀ : Euc4}
    (hF : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F z₀)
    (hbij : Function.Bijective (fderiv ℝ (chartAt Euc4 (F z₀) ∘ F) z₀)) :
    ∃ r > 0, InjOn F (ball z₀ r) := by
  let e := chartAt Euc4 (F z₀)
  have heF_cd : ContDiffAt ℝ ∞ (e ∘ F) z₀ :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := F z₀)).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source Euc4 (F z₀)))).comp z₀ hF)
  let L_eq : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ F) z₀).toLinearMap hbij).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt (e ∘ F) (L_eq : Euc4 →L[ℝ] Euc4) z₀ :=
    (heF_cd.hasStrictFDerivAt_fderiv (by simp)).congr_fderiv (by ext v; rfl)
  let φ := hstrict.toOpenPartialHomeomorph (e ∘ F)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (φ.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source)
  refine ⟨r, hr, fun x hx y hy hxy => ?_⟩
  have heq : φ x = φ y := congrArg e hxy
  exact φ.injOn (hball hx) (hball hy) heq

/-- Finiteness of `orderedDPSet4D` for any regular smooth framed disc immersion with transverse
self-intersections. -/
theorem finite_orderedDPSet4D
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {F : Euc4 → M}
    (hF : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F)
    (hF_reg : ∀ u ∈ ClosedD2, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F (euc2ProdToEuc4 (u, 0))) ∘ F) (euc2ProdToEuc4 (u, 0))))
    (h_dp_transv : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      F (euc2ProdToEuc4 (u, 0)) = F (euc2ProdToEuc4 (v, 0)) →
      IsManifoldTransverseAt 4 (fun x => F (euc2ProdToEuc4 (x, 0)))
        (fun x => F (euc2ProdToEuc4 (x, 0))) u v) :
    (orderedDPSet4D (fun x => F (euc2ProdToEuc4 (x, 0)))).Finite := by
  let core : Euc2 → M := fun x => F (euc2ProdToEuc4 (x, 0))
  have hcore_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ core :=
    hF.comp (euc2ProdToEuc4CLE_A8.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  let S := orderedDPSet4D core
  -- Step 1: `S` is closed in `Euc2 × Euc2`, hence compact (subset of compact `ClosedD2 ×ˢ ClosedD2`).
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨u, v⟩ huv
    by_cases huD : u ∉ ClosedD2
    · exact Filter.mem_of_superset
        ((isClosed_closedBall.isOpen_compl.prod isOpen_univ).mem_nhds ⟨huD, trivial⟩)
        fun p hp hmem => hp.1 hmem.1
    push Not at huD
    by_cases hvD : v ∉ ClosedD2
    · exact Filter.mem_of_superset
        ((isOpen_univ.prod isClosed_closedBall.isOpen_compl).mem_nhds ⟨trivial, hvD⟩)
        fun p hp hmem => hp.2 hmem.2.1
    push Not at hvD
    by_cases hne : core u ≠ core v
    · obtain ⟨V₁, V₂, hV₁, hV₂, huV₁, hvV₂, hdisj⟩ := t2_separation hne
      have hU : (core ⁻¹' V₁) ×ˢ (core ⁻¹' V₂) ∈ 𝓝 (u, v) :=
        ((hV₁.preimage hcore_cd.continuous).prod (hV₂.preimage hcore_cd.continuous)).mem_nhds ⟨huV₁, hvV₂⟩
      exact Filter.mem_of_superset hU fun p hp hmem =>
        Set.disjoint_left.mp hdisj hp.1 (hmem.2.2.2 ▸ hp.2)
    push Not at hne
    -- Now `u ∈ ClosedD2`, `v ∈ ClosedD2`, `core u = core v`, and `(u, v) ∉ S` forces `u = v`!
    have huv_eq : u = v := by
      by_contra hneq; exact huv ⟨huD, hvD, hneq, hne⟩
    subst huv_eq
    obtain ⟨r, hr, hinj⟩ := locally_injective_of_bijective_fderiv_4D hF.contMDiffAt (hF_reg u huD)
    have hball_inj : InjOn core (ball u r) := fun x hx y hy hxy => by
      have hdist_x : dist (euc2ProdToEuc4 (x, 0)) (euc2ProdToEuc4 (u, 0)) < r := by
        have hsq : ‖euc2ProdToEuc4 (x, 0) - euc2ProdToEuc4 (u, 0)‖ = ‖x - u‖ := by
          have : euc2ProdToEuc4 (x, 0) - euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (x - u, 0) := by
            apply PiLp.ext; intro i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
          rw [this]
          have h2 : ‖euc2ProdToEuc4 (x - u, (0 : Euc2))‖ ^ 2 = ‖x - u‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            simp [Fin.sum_univ_four, Fin.sum_univ_two, euc2ProdToEuc4, mkEuc4]
          nlinarith [norm_nonneg (euc2ProdToEuc4 (x - u, (0 : Euc2))), norm_nonneg (x - u)]
        simpa [dist_eq_norm, hsq] using hx
      have hdist_y : dist (euc2ProdToEuc4 (y, 0)) (euc2ProdToEuc4 (u, 0)) < r := by
        have hsq : ‖euc2ProdToEuc4 (y, 0) - euc2ProdToEuc4 (u, 0)‖ = ‖y - u‖ := by
          have : euc2ProdToEuc4 (y, 0) - euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (y - u, 0) := by
            apply PiLp.ext; intro i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
          rw [this]
          have h2 : ‖euc2ProdToEuc4 (y - u, (0 : Euc2))‖ ^ 2 = ‖y - u‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            simp [Fin.sum_univ_four, Fin.sum_univ_two, euc2ProdToEuc4, mkEuc4]
          nlinarith [norm_nonneg (euc2ProdToEuc4 (y - u, (0 : Euc2))), norm_nonneg (y - u)]
        simpa [dist_eq_norm, hsq] using hy
      have heq4 := hinj hdist_x hdist_y hxy
      have := congrArg (fun z => (euc4ToEuc2Prod z).1) heq4
      simpa using this
    exact Filter.mem_of_superset
      ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hr, mem_ball_self hr⟩)
      fun p hp hmem => hmem.2.2.1 (hball_inj hp.1 hp.2 hmem.2.2.2)
  have hS_compact : IsCompact S :=
    ((isCompact_closedBall (0 : Euc2) 1).prod (isCompact_closedBall (0 : Euc2) 1)).of_isClosed_subset
      hS_closed (fun p hp => ⟨hp.1, hp.2.1⟩)
  -- Step 2: Every `p ∈ S` is isolated via `exists_doublePoint_productChart_4D`!
  have hisol : ∀ p : Euc2 × Euc2, p ∈ S → ∃ U : Set (Euc2 × Euc2), IsOpen U ∧ p ∈ U ∧ S ∩ U ⊆ {p} := by
    rintro ⟨a, b⟩ ⟨haD, hbD, hab_ne, heq⟩
    obtain ⟨C⟩ := exists_doublePoint_productChart_4D orient hcore_cd hcore_cd heq
      (h_dp_transv a haD b hbD hab_ne heq)
    refine ⟨ball a C.r_dom ×ˢ ball b C.r_dom, isOpen_ball.prod isOpen_ball,
      ⟨mem_ball_self C.hr_dom, mem_ball_self C.hr_dom⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨⟨_, _, _, hxy_eq⟩, hx, hy⟩
    have hxa : x - a ∈ ball (0 : Euc2) C.r_dom := by simpa [mem_ball, dist_eq_norm] using hx
    have hyb : y - b ∈ ball (0 : Euc2) C.r_dom := by simpa [mem_ball, dist_eq_norm] using hy
    have hχeq : C.χ (euc2ProdToEuc4 (x - a, 0)) = C.χ (euc2ProdToEuc4 (0, y - b)) := by
      rw [C.sheet1 (x - a) hxa, C.sheet2 (y - b) hyb, add_sub_cancel, add_sub_cancel]
      exact hxy_eq
    have h1 : euc2ProdToEuc4 (x - a, 0) ∈ euc2ProdToEuc4 '' (ball (0 : Euc2) C.r_dom ×ˢ ball (0 : Euc2) C.r_dom) :=
      ⟨(x - a, 0), ⟨hxa, mem_ball_self C.hr_dom⟩, rfl⟩
    have h2 : euc2ProdToEuc4 (0, y - b) ∈ euc2ProdToEuc4 '' (ball (0 : Euc2) C.r_dom ×ˢ ball (0 : Euc2) C.r_dom) :=
      ⟨(0, y - b), ⟨mem_ball_self C.hr_dom, hyb⟩, rfl⟩
    have hinv := congrArg C.χ_inv hχeq
    rw [C.left_inv _ h1, C.left_inv _ h2] at hinv
    have hp_eq := congrArg euc4ToEuc2Prod hinv
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hp_eq
    have hx_eq : x = a := sub_eq_zero.mp hp_eq.1
    have hy_eq : y = b := sub_eq_zero.mp hp_eq.2.symm
    exact Prod.ext hx_eq hy_eq
  -- Step 3: Compact + isolated ⇒ finite!
  choose U hU_open hU_mem hU_sub using fun p : S => hisol p.1 p.2
  have hcov : S ⊆ ⋃ p : S, U p := fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hU_mem ⟨p, hp⟩⟩
  obtain ⟨F_fin, hF_cov⟩ := hS_compact.elim_finite_subcover U hU_open hcov
  have hS_sub : S ⊆ (F_fin.image Subtype.val : Set (Euc2 × Euc2)) := by
    intro q hq
    have hq' := hF_cov hq
    rw [mem_iUnion₂] at hq'
    obtain ⟨p, hpF, hqU⟩ := hq'
    have hqp : q = p.1 := hU_sub p ⟨hq, hqU⟩
    rw [hqp]
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, hpF, rfl⟩)
  exact (F_fin.image Subtype.val).finite_toSet.subset hS_sub

/-- Strong-induction combinatorial pairing: any finite irreflexive symmetric functional relation
(no triple points) on `α` decomposes into `k` unordered disjoint pairs `(a i, b i)` with `2k = S.card`. -/
lemma exists_unordered_pairs_finset_A8 {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (S : Finset (α × α)), S.card = n →
      (∀ p ∈ S, p.1 ≠ p.2) →
      (∀ p ∈ S, (p.2, p.1) ∈ S) →
      (∀ x y z, (x, y) ∈ S → (x, z) ∈ S → y = z) →
      ∃ (k : ℕ) (a b : Fin k → α),
        2 * k = S.card ∧
        Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧
        (∀ x y, (x, y) ∈ S ↔ ∃ i : Fin k, (x = a i ∧ y = b i) ∨ (x = b i ∧ y = a i)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hcard hirr hsym hnt
    by_cases hemp : S = ∅
    · subst hemp
      exact ⟨0, Fin.elim0, Fin.elim0, by simp, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, by simp⟩
    obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hne₀ : x₀ ≠ y₀ := hirr (x₀, y₀) hxy₀
    have hyx₀ : (y₀, x₀) ∈ S := hsym (x₀, y₀) hxy₀
    have hpair_ne : (y₀, x₀) ≠ (x₀, y₀) := fun h => hne₀ (congrArg Prod.fst h).symm
    let S₁ := S.erase (x₀, y₀)
    have hyx₁ : (y₀, x₀) ∈ S₁ := Finset.mem_erase.mpr ⟨hpair_ne, hyx₀⟩
    let S' := S₁.erase (y₀, x₀)
    have hcard' : S'.card + 2 = S.card := by
      have h1 : S₁.card + 1 = S.card := Finset.card_erase_add_one hxy₀
      have h2 : S'.card + 1 = S₁.card := Finset.card_erase_add_one hyx₁
      omega
    have hsub' : S' ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hsym' : ∀ p ∈ S', (p.2, p.1) ∈ S' := by
      intro p hp
      have hpS : p ∈ S := hsub' hp
      have hp1 : p ≠ (y₀, x₀) := (Finset.mem_erase.mp hp).1
      have hp2 : p ≠ (x₀, y₀) := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      refine Finset.mem_erase.mpr ⟨fun h => hp2 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)),
        Finset.mem_erase.mpr ⟨fun h => hp1 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)),
          hsym p hpS⟩⟩
    obtain ⟨k', a', b', h2k', ha'_inj, hb'_inj, hab'_ne, hiff'⟩ :=
      ih S'.card (by omega) S' rfl (fun p hp => hirr p (hsub' hp)) hsym'
        (fun x y z h1 h2 => hnt x y z (hsub' h1) (hsub' h2))
    have hnot_x₀_a : ∀ i : Fin k', a' i ≠ x₀ := by
      intro i hi
      have hmem : (a' i, b' i) ∈ S' := (hiff' _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
      have hb_eq : b' i = y₀ := hnt x₀ (b' i) y₀ (hi ▸ hsub' hmem) hxy₀
      have hcontra : (x₀, y₀) ∈ S' := hi ▸ hb_eq ▸ hmem
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp hcontra).2).1 rfl
    have hnot_y₀_a : ∀ i : Fin k', a' i ≠ y₀ := by
      intro i hi
      have hmem : (a' i, b' i) ∈ S' := (hiff' _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
      have hb_eq : b' i = x₀ := hnt y₀ (b' i) x₀ (hi ▸ hsub' hmem) hyx₀
      have hcontra : (y₀, x₀) ∈ S' := hi ▸ hb_eq ▸ hmem
      exact (Finset.mem_erase.mp hcontra).1 rfl
    have hnot_x₀_b : ∀ i : Fin k', b' i ≠ x₀ := by
      intro i hi
      have hmem : (b' i, a' i) ∈ S' := (hiff' _ _).mpr ⟨i, Or.inr ⟨rfl, rfl⟩⟩
      have ha_eq : a' i = y₀ := hnt x₀ (a' i) y₀ (hi ▸ hsub' hmem) hxy₀
      exact hnot_y₀_a i ha_eq
    have hnot_y₀_b : ∀ i : Fin k', b' i ≠ y₀ := by
      intro i hi
      have hmem : (b' i, a' i) ∈ S' := (hiff' _ _).mpr ⟨i, Or.inr ⟨rfl, rfl⟩⟩
      have ha_eq : a' i = x₀ := hnt y₀ (a' i) x₀ (hi ▸ hsub' hmem) hyx₀
      exact hnot_x₀_a i ha_eq
    refine ⟨k' + 1, Fin.cons x₀ a', Fin.cons y₀ b', by omega, ?_, ?_, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
      · rfl
      · exfalso; exact hnot_x₀_a j' hij.symm
      · exfalso; exact hnot_x₀_a i' hij
      · exact congrArg Fin.succ (ha'_inj hij)
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
      · rfl
      · exfalso; exact hnot_y₀_b j' hij.symm
      · exfalso; exact hnot_y₀_b i' hij
      · exact congrArg Fin.succ (hb'_inj hij)
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · exact hne₀
      · exact (hnot_x₀_b j').symm
      · exact hnot_y₀_a i'
      · exact hab'_ne i' j'
    · intro x y
      constructor
      · intro hxy
        by_cases h1 : (x, y) = (x₀, y₀)
        · exact ⟨0, Or.inl ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩⟩
        · by_cases h2 : (x, y) = (y₀, x₀)
          · exact ⟨0, Or.inr ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩⟩
          · have hmem' : (x, y) ∈ S' := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hxy⟩⟩
            obtain ⟨i, hi⟩ := (hiff' x y).mp hmem'
            exact ⟨i.succ, hi⟩
      · rintro ⟨i, hi⟩
        refine Fin.cases ?_ (fun i' => ?_) i hi
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hxy₀
          · exact hyx₀
        · intro hi'
          exact hsub' ((hiff' x y).mpr ⟨i', hi'⟩)

/-- Unordered double-point enumeration for a regular smooth framed disc immersion with transverse
self-intersections in `OpenD2` and no triple points. -/
theorem exists_unordered_doublePoints_4D
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {F : Euc4 → M}
    (hF : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F)
    (hF_reg : ∀ u ∈ ClosedD2, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F (euc2ProdToEuc4 (u, 0))) ∘ F) (euc2ProdToEuc4 (u, 0))))
    (h_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      F (euc2ProdToEuc4 (u, 0)) = F (euc2ProdToEuc4 (v, 0)) → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_dp_transv : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      F (euc2ProdToEuc4 (u, 0)) = F (euc2ProdToEuc4 (v, 0)) →
      IsManifoldTransverseAt 4 (fun x => F (euc2ProdToEuc4 (x, 0)))
        (fun x => F (euc2ProdToEuc4 (x, 0))) u v)
    (h_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      F (euc2ProdToEuc4 (u, 0)) = F (euc2ProdToEuc4 (v, 0)) →
      F (euc2ProdToEuc4 (u, 0)) = F (euc2ProdToEuc4 (w, 0)) →
      u = v ∨ u = w ∨ v = w) :
    ∃ (k : ℕ) (a b : Fin k → Euc2),
      2 * k = (orderedDPSet4D (fun x => F (euc2ProdToEuc4 (x, 0)))).ncard ∧
      (∀ i, ‖a i‖ < 1 ∧ ‖b i‖ < 1) ∧
      Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧
      (∀ i, F (euc2ProdToEuc4 (a i, 0)) = F (euc2ProdToEuc4 (b i, 0))) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        (F (euc2ProdToEuc4 (u, 0)) = F (euc2ProdToEuc4 (v, 0)) ↔
          ∃ i : Fin k, (u = a i ∧ v = b i) ∨ (u = b i ∧ v = a i))) := by
  classical
  let core : Euc2 → M := fun x => F (euc2ProdToEuc4 (x, 0))
  have hfin : (orderedDPSet4D core).Finite := finite_orderedDPSet4D orient hF hF_reg h_dp_transv
  let S : Finset (Euc2 × Euc2) := hfin.toFinset
  have hmemS : ∀ p : Euc2 × Euc2, p ∈ S ↔ p ∈ orderedDPSet4D core := fun p => hfin.mem_toFinset
  obtain ⟨k, a, b, h2k, ha_inj, hb_inj, hab_ne, hiff⟩ :=
    exists_unordered_pairs_finset_A8 S.card S rfl
      (fun p hp => ((hmemS p).mp hp).2.2.1)
      (fun p hp => (hmemS (p.2, p.1)).mpr
        ⟨((hmemS p).mp hp).2.1, ((hmemS p).mp hp).1, ((hmemS p).mp hp).2.2.1.symm,
          ((hmemS p).mp hp).2.2.2.symm⟩)
      (fun x y z hxy hxz => by
        have h1 := (hmemS (x, y)).mp hxy
        have h2 := (hmemS (x, z)).mp hxz
        rcases h_no_triple x h1.1 y h1.2.1 z h2.2.1 h1.2.2.2 h2.2.2.2 with h | h | h
        · exact absurd h h1.2.2.1
        · exact absurd h h2.2.2.1
        · exact h)
  have hab_mem : ∀ i : Fin k, (a i, b i) ∈ orderedDPSet4D core := fun i =>
    (hmemS (a i, b i)).mp ((hiff (a i) (b i)).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩)
  refine ⟨k, a, b, ?_, fun i => h_dp_open (a i) (hab_mem i).1 (b i) (hab_mem i).2.1
      (hab_mem i).2.2.1 (hab_mem i).2.2.2, ha_inj, hb_inj, hab_ne, fun i => (hab_mem i).2.2.2, ?_⟩
  · rw [Set.ncard_eq_toFinset_card (orderedDPSet4D core) hfin]
    exact h2k
  · intro u hu v hv huv
    rw [← hiff u v, hmemS (u, v)]
    exact ⟨fun heq => ⟨hu, hv, huv, heq⟩, fun h => h.2.2.2⟩

open Classical in
/-- Algebraic self-intersection sign sum `k_+ - k_-` of a framed immersion `F : Euc4 → M`. -/
def selfInterSignSum4D
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (F : Euc4 → M) : ℤ :=
  let core : Euc2 → M := fun x => F (euc2ProdToEuc4 (x, 0))
  if h : (orderedDPSet4D core).Finite then
    (∑ p ∈ h.toFinset, manifoldTransverseSign4D orient core core p.1 p.2) / 2
  else 0

/-- Intrinsic frame-signed self-intersection twist `frameOrientSign4D * selfInterSignSum4D`
(invariant under reversing `orient → -orient`, equal to `0` whenever `selfInterSignSum4D = 0`). -/
def selfInterTwist4D
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (F : Euc4 → M) : ℤ :=
  frameOrientSign4D orient F * selfInterSignSum4D orient F

/-- Algebraic self-intersection sign sum `k_+ - k_-` of a `CInfFramedDisc`. -/
def discSelfInterSignSum
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (f : CInfFramedDisc b) : ℤ :=
  selfInterSignSum4D orient f.extMap

/-- Intrinsic relative-framing twist invariant `s_f * (k_+ - k_-)` of a `CInfFramedDisc`. -/
def discSelfInterTwist
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (f : CInfFramedDisc b) : ℤ :=
  selfInterTwist4D orient f.extMap

lemma discSelfInterTwist_eq_zero_of_signSum_zero
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (f : CInfFramedDisc b) (h : discSelfInterSignSum orient f = 0) :
    discSelfInterTwist orient f = 0 := by
  dsimp only [discSelfInterTwist, selfInterTwist4D, discSelfInterSignSum] at h ⊢
  rw [h, mul_zero]

/-- On any unordered double-point enumeration `(k, a, b)`, `selfInterSignSum4D` equals the sum of
the `k` unordered double-point signs. -/
lemma selfInterSignSum4D_eq_sum
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {F : Euc4 → M}
    {k : ℕ} {a b : Fin k → Euc2}
    (ha_in : ∀ i, a i ∈ ClosedD2) (hb_in : ∀ i, b i ∈ ClosedD2)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_ne : ∀ i j, a i ≠ b j)
    (hab_eq : ∀ i, F (euc2ProdToEuc4 (a i, 0)) = F (euc2ProdToEuc4 (b i, 0)))
    (hdp_iff : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      (F (euc2ProdToEuc4 (u, 0)) = F (euc2ProdToEuc4 (v, 0)) ↔
        ∃ i : Fin k, (u = a i ∧ v = b i) ∨ (u = b i ∧ v = a i))) :
    selfInterSignSum4D orient F =
      ∑ i : Fin k, manifoldTransverseSign4D orient
        (fun x => F (euc2ProdToEuc4 (x, 0))) (fun x => F (euc2ProdToEuc4 (x, 0))) (a i) (b i) := by
  classical
  let core : Euc2 → M := fun x => F (euc2ProdToEuc4 (x, 0))
  let S₁ : Finset (Euc2 × Euc2) := Finset.univ.image (fun i : Fin k => (a i, b i))
  let S₂ : Finset (Euc2 × Euc2) := Finset.univ.image (fun i : Fin k => (b i, a i))
  have hS_eq : orderedDPSet4D core = (S₁ ∪ S₂ : Set (Euc2 × Euc2)) := by
    ext ⟨u, v⟩
    simp only [Set.mem_union, Finset.mem_coe, S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.mk.injEq, orderedDPSet4D, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hu, hv, huv, heq⟩
      obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hdp_iff u hu v hv huv).mp heq
      · exact Or.inl ⟨i, rfl, rfl⟩
      · exact Or.inr ⟨i, rfl, rfl⟩
    · rintro (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
      · exact ⟨ha_in i, hb_in i, hab_ne i i, hab_eq i⟩
      · exact ⟨hb_in i, ha_in i, (hab_ne i i).symm, (hab_eq i).symm⟩
  have hfin : (orderedDPSet4D core).Finite := by
    rw [hS_eq]; exact (S₁.finite_toSet).union (S₂.finite_toSet)
  have htoFin : hfin.toFinset = S₁ ∪ S₂ := by
    ext p
    rw [hfin.mem_toFinset, hS_eq]
    simp
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨j, _, heq⟩
    exact hab_ne i j (congrArg Prod.fst heq).symm
  dsimp only [selfInterSignSum4D]
  rw [dite_eq_left_of_eq_true (eq_true hfin)]
  change (∑ p ∈ hfin.toFinset, manifoldTransverseSign4D orient core core p.1 p.2) / 2 = _
  rw [htoFin, Finset.sum_union hdisj]
  have hsum1 : ∑ p ∈ S₁, manifoldTransverseSign4D orient core core p.1 p.2 =
      ∑ i : Fin k, manifoldTransverseSign4D orient core core (a i) (b i) := by
    dsimp only [S₁]
    rw [Finset.sum_image (fun i _ j _ h => ha_inj (congrArg Prod.fst h))]
  have hsum2 : ∑ p ∈ S₂, manifoldTransverseSign4D orient core core p.1 p.2 =
      ∑ i : Fin k, manifoldTransverseSign4D orient core core (a i) (b i) := by
    dsimp only [S₂]
    rw [Finset.sum_image (fun i _ j _ h => hb_inj (congrArg Prod.fst h))]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact manifoldTransverseSign4D_symm orient core core (a i) (b i) (hab_eq i)
  rw [hsum1, hsum2, ← two_mul]
  exact Int.mul_ediv_cancel_left _ (by norm_num)

/-- Relating the canonical boolean plumbing sign `σ i = decide (s_f * ε_i = 1)` to `selfInterTwist4D`. -/
lemma selfInterTwist4D_eq_sum_bool
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {F : Euc4 → M}
    {k : ℕ} {a b : Fin k → Euc2}
    (ha_in : ∀ i, a i ∈ ClosedD2) (hb_in : ∀ i, b i ∈ ClosedD2)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_ne : ∀ i j, a i ≠ b j)
    (hab_eq : ∀ i, F (euc2ProdToEuc4 (a i, 0)) = F (euc2ProdToEuc4 (b i, 0)))
    (hdp_transv : ∀ i, IsManifoldTransverseAt 4
      (fun x => F (euc2ProdToEuc4 (x, 0))) (fun x => F (euc2ProdToEuc4 (x, 0))) (a i) (b i))
    (hdp_iff : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      (F (euc2ProdToEuc4 (u, 0)) = F (euc2ProdToEuc4 (v, 0)) ↔
        ∃ i : Fin k, (u = a i ∧ v = b i) ∨ (u = b i ∧ v = a i))) :
    let core : Euc2 → M := fun x => F (euc2ProdToEuc4 (x, 0))
    let σ : Fin k → Bool := fun i =>
      decide (frameOrientSign4D orient F * manifoldTransverseSign4D orient core core (a i) (b i) = 1)
    (∀ i, (if σ i then (1 : ℤ) else -1) =
      frameOrientSign4D orient F * manifoldTransverseSign4D orient core core (a i) (b i)) ∧
    (∑ i : Fin k, if σ i then (1 : ℤ) else -1) = selfInterTwist4D orient F := by
  intro core σ
  have hpoint : ∀ i, (if σ i then (1 : ℤ) else -1) =
      frameOrientSign4D orient F * manifoldTransverseSign4D orient core core (a i) (b i) := by
    intro i
    have hsf := frameOrientSign4D_eq_pm_one orient F
    have hε := manifoldTransverseSign4D_eq_pm_one orient (hab_eq i) (hdp_transv i)
    dsimp only [σ, core]
    rcases hsf with hsf | hsf <;> rcases hε with hε | hε <;> simp [hsf, hε]
  refine ⟨hpoint, ?_⟩
  calc ∑ i : Fin k, (if σ i then (1 : ℤ) else -1)
      = ∑ i : Fin k, (frameOrientSign4D orient F * manifoldTransverseSign4D orient core core (a i) (b i)) :=
        Finset.sum_congr rfl fun i _ => hpoint i
    _ = frameOrientSign4D orient F * ∑ i : Fin k, manifoldTransverseSign4D orient core core (a i) (b i) :=
        (Finset.mul_sum _ _ _).symm
    _ = selfInterTwist4D orient F := by
        rw [← selfInterSignSum4D_eq_sum orient ha_in hb_in ha_inj hb_inj hab_ne hab_eq hdp_iff]
        rfl

/-! ## Section 3 — Normalized Self-Plumbed Map `SelfPlumbedMap4D` -/

/-- A regular smooth framed immersion `F : Euc4 → M` normalized near its `k` transverse double
points `(a i, b i)` into standard orthogonal self-plumbing charts with normal signs `σ : Fin k → Bool`,
fixing `w = 0` identically and leaving a boundary collar `{1 - η ≤ ‖u‖}` untouched. -/
structure SelfPlumbedMap4D
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (F : Euc4 → M)
    (k : ℕ) (a b : Fin k → Euc2) (σ : Fin k → Bool) where
  δ₀ : ℝ
  hδ₀ : 0 < δ₀
  ε_tilde : ℝ
  hε_tilde : 0 < ε_tilde
  r_std : ℝ
  hr_std : 0 < r_std
  η : ℝ
  hη0 : 0 < η
  hη1 : η < 1
  F_tilde : Euc4 → M
  χ : ∀ i : Fin k, DoublePointProductChart4D orient
    (fun x => F (euc2ProdToEuc4 (x, 0))) (fun x => F (euc2ProdToEuc4 (x, 0))) (a i) (b i)
  hr_std_lt_χ : ∀ i, r_std < (χ i).r_dom
  hr_std_in : ∀ i, ‖a i‖ + 2 * r_std < 1 - η ∧ ‖b i‖ + 2 * r_std < 1 - η
  ha_sep : Pairwise fun i j => 4 * r_std < ‖a i - a j‖
  hb_sep : Pairwise fun i j => 4 * r_std < ‖b i - b j‖
  hab_sep : ∀ i j, 4 * r_std < ‖a i - b j‖
  contMDiffOn_tilde : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_tilde
    (euc2ProdToEuc4 '' (ball (0 : Euc2) (1 + δ₀) ×ˢ ball (0 : Euc2) ε_tilde))
  core_eq : ∀ u ∈ ball (0 : Euc2) (1 + δ₀),
    F_tilde (euc2ProdToEuc4 (u, 0)) = F (euc2ProdToEuc4 (u, 0))
  outer_eq : ∀ u ∈ ball (0 : Euc2) (1 + δ₀), 1 - η ≤ ‖u‖ → ∀ w ∈ ball (0 : Euc2) ε_tilde,
    F_tilde (euc2ProdToEuc4 (u, w)) = F (euc2ProdToEuc4 (u, w))
  bij_fderiv : ∀ u ∈ ClosedD2, Function.Bijective
    (fderiv ℝ (chartAt Euc4 (F_tilde (euc2ProdToEuc4 (u, 0))) ∘ F_tilde) (euc2ProdToEuc4 (u, 0)))
  plumb1 : ∀ i u w, ‖u‖ ≤ r_std → ‖w‖ < ε_tilde → ‖w‖ < (χ i).r_dom →
    F_tilde (euc2ProdToEuc4 (a i + u, w)) = (χ i).χ (euc2ProdToEuc4 (u, euc2SignCLE_A8 (σ i) w))
  plumb2 : ∀ i v w, ‖v‖ ≤ r_std → ‖w‖ < ε_tilde → ‖w‖ < (χ i).r_dom →
    F_tilde (euc2ProdToEuc4 (b i + v, w)) = (χ i).χ (euc2ProdToEuc4 (euc2SignCLE_A8 (σ i) w, v))

/-- Helper: extract a positive separation radius `r_sep` for finitely many pairwise distinct
points `a, b : Fin k → Euc2` in `ball 0 (1 - 2 * η)`. -/
lemma exists_doublePoint_sep_radius_A8 {k : ℕ} (a b : Fin k → Euc2)
    (h_in : ∀ i, ‖a i‖ < 1 ∧ ‖b i‖ < 1)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_ne : ∀ i j, a i ≠ b j) :
    ∃ (η r_sep : ℝ), 0 < η ∧ η < 1 / 4 ∧ 0 < r_sep ∧
      (∀ i, ‖a i‖ + 4 * r_sep < 1 - η ∧ ‖b i‖ + 4 * r_sep < 1 - η) ∧
      (Pairwise fun i j => 8 * r_sep < ‖a i - a j‖) ∧
      (Pairwise fun i j => 8 * r_sep < ‖b i - b j‖) ∧
      (∀ i j, 8 * r_sep < ‖a i - b j‖) := by
  classical
  -- Margin from boundary:
  let margin_bdy : ℝ := if hk : k = 0 then 1 / 4 else
    min (1 / 4) ((Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩)
      fun i : Fin k => min (1 - ‖a i‖) (1 - ‖b i‖)))
  have hmb_pos : 0 < margin_bdy := by
    dsimp only [margin_bdy]
    split_ifs with hk
    · norm_num
    · refine lt_min (by norm_num) ?_
      rw [Finset.lt_inf'_iff]
      intro i _
      exact lt_min (sub_pos.mpr (h_in i).1) (sub_pos.mpr (h_in i).2)
  let η : ℝ := margin_bdy / 4
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 / 4 := by
    dsimp only [η, margin_bdy]
    split_ifs with hk
    · norm_num
    · have hle := min_le_left (1 / 4 : ℝ)
        (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩)
          fun i : Fin k => min (1 - ‖a i‖) (1 - ‖b i‖))
      linarith
  have h_bdy : ∀ i, ‖a i‖ + 2 * η < 1 - η ∧ ‖b i‖ + 2 * η < 1 - η := by
    intro i
    have hk : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    have hle : margin_bdy ≤ min (1 - ‖a i‖) (1 - ‖b i‖) := by
      dsimp only [margin_bdy]; rw [dite_eq_right_of_eq_false (eq_false hk)]
      exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
    have h1 : margin_bdy ≤ 1 - ‖a i‖ := hle.trans (min_le_left _ _)
    have h2 : margin_bdy ≤ 1 - ‖b i‖ := hle.trans (min_le_right _ _)
    constructor <;> (dsimp only [η]; linarith)
  -- Pairwise distances among the `2k` points (embedded as `Fin k ⊕ Fin k`):
  let pts : Fin k ⊕ Fin k → Euc2 := Sum.elim a b
  have hpts_inj : Function.Injective pts := by
    rintro (i | i) (j | j) hij
    · exact congrArg Sum.inl (ha_inj hij)
    · exact absurd hij (hab_ne i j)
    · exact absurd hij.symm (hab_ne j i)
    · exact congrArg Sum.inr (hb_inj hij)
  let pairs : Finset ((Fin k ⊕ Fin k) × (Fin k ⊕ Fin k)) :=
    Finset.univ.filter fun pq => pq.1 ≠ pq.2
  let d_pair : ℝ := if hp : pairs.Nonempty then
    pairs.inf' hp (fun pq => ‖pts pq.1 - pts pq.2‖) else 1
  have hdp_pos : 0 < d_pair := by
    dsimp only [d_pair]
    split_ifs with hp
    · rw [Finset.lt_inf'_iff]
      intro pq hpq
      have hne : pq.1 ≠ pq.2 := (Finset.mem_filter.mp hpq).2
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hne (hpts_inj h)))
    · norm_num
  let r_sep : ℝ := min (η / 4) (d_pair / 16)
  have hr_pos : 0 < r_sep := lt_min (by positivity) (by positivity)
  have hdist : ∀ p q : Fin k ⊕ Fin k, p ≠ q → 8 * r_sep < ‖pts p - pts q‖ := by
    intro p q hpq
    have hmem : (p, q) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩
    have hne : pairs.Nonempty := ⟨(p, q), hmem⟩
    have hle : d_pair ≤ ‖pts p - pts q‖ := by
      dsimp only [d_pair]; rw [dite_eq_left_of_eq_true (eq_true hne)]
      exact Finset.inf'_le _ hmem
    have hrle : r_sep ≤ d_pair / 16 := min_le_right _ _
    linarith
  refine ⟨η, r_sep, hη0, hη1, hr_pos, ?_, ?_, ?_, ?_⟩
  · intro i
    have hrle : r_sep ≤ η / 4 := min_le_left _ _
    exact ⟨by linarith [(h_bdy i).1], by linarith [(h_bdy i).2]⟩
  · intro i j hij
    exact hdist (Sum.inl i) (Sum.inl j) (fun h => hij (Sum.inl.inj h))
  · intro i j hij
    exact hdist (Sum.inr i) (Sum.inr j) (fun h => hij (Sum.inr.inj h))
  · intro i j
    exact hdist (Sum.inl i) (Sum.inr j) Sum.inl_ne_inr

/-- Normalize any regular smooth framed disc immersion `F : Euc4 → M` around its `k` transverse
double points `(a i, b i)` into a `SelfPlumbedMap4D` with exact plumbing signs `σ i`. -/
theorem exists_normalized_selfPlumbed_map_4D
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {F : Euc4 → M}
    (hF : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F)
    (hF_reg : ∀ u ∈ ClosedD2, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F (euc2ProdToEuc4 (u, 0))) ∘ F) (euc2ProdToEuc4 (u, 0))))
    {k : ℕ} {a b : Fin k → Euc2} {σ : Fin k → Bool}
    (h_in : ∀ i, ‖a i‖ < 1 ∧ ‖b i‖ < 1)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_ne : ∀ i j, a i ≠ b j)
    (hab_eq : ∀ i, F (euc2ProdToEuc4 (a i, 0)) = F (euc2ProdToEuc4 (b i, 0)))
    (h_dp_transv : ∀ i, IsManifoldTransverseAt 4
      (fun x => F (euc2ProdToEuc4 (x, 0))) (fun x => F (euc2ProdToEuc4 (x, 0))) (a i) (b i))
    (hσ : ∀ i, (if σ i then (1 : ℤ) else -1) =
      frameOrientSign4D orient F * manifoldTransverseSign4D orient
        (fun x => F (euc2ProdToEuc4 (x, 0))) (fun x => F (euc2ProdToEuc4 (x, 0))) (a i) (b i)) :
    Nonempty (SelfPlumbedMap4D orient F k a b σ) := by
  classical
  let core : Euc2 → M := fun x => F (euc2ProdToEuc4 (x, 0))
  have hcore_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ core :=
    hF.comp (euc2ProdToEuc4CLE_A8.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have ha_D : ∀ i, a i ∈ ClosedD2 := fun i => by rw [mem_closedBall_zero_iff]; exact (h_in i).1.le
  have hb_D : ∀ i, b i ∈ ClosedD2 := fun i => by rw [mem_closedBall_zero_iff]; exact (h_in i).2.le
  -- Step 1: Separation radii and product charts at all `k` double points.
  obtain ⟨η, r_sep, hη0, hη1, hr_sep_pos, hsep_in, hsep_a, hsep_b, hsep_ab⟩ :=
    exists_doublePoint_sep_radius_A8 a b h_in ha_inj hb_inj hab_ne
  let χ : ∀ i : Fin k, DoublePointProductChart4D orient core core (a i) (b i) := fun i =>
    Classical.choice (exists_doublePoint_productChart_4D orient hcore_cd hcore_cd (hab_eq i) (h_dp_transv i))
  -- Step 2: For each `i`, apply `exists_tubular_blend_standard_euc4` on sheet 1 (at `a i`) and sheet 2 (at `b i`).
  have hsheet1 : ∀ i : Fin k, ∃ (r₀ r₁ ε₁ : ℝ) (H_new : Euc4 → Euc4),
      0 < r₁ ∧ r₁ < r₀ ∧ r₀ ≤ r_sep ∧ r₀ < (χ i).r_dom ∧ 0 < ε₁ ∧
      (∀ u ∈ ball (0 : Euc2) r₀, ∀ w ∈ ball (0 : Euc2) ε₁, F (euc2ProdToEuc4 (a i + u, w)) ∈ (χ i).V) ∧
      ContDiffOn ℝ ∞ H_new (euc2ProdToEuc4 '' (ball (0 : Euc2) r₀ ×ˢ ball (0 : Euc2) ε₁)) ∧
      (∀ u ∈ ball (0 : Euc2) r₀, H_new (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0)) ∧
      (∀ u w, ‖u‖ ≤ r₁ / 8 → H_new (euc2ProdToEuc4 (u, w)) = euc2ProdToEuc4 (u, euc2SignCLE_A8 (σ i) w)) ∧
      (∀ u w, 7 * r₁ / 8 ≤ ‖u‖ → u ∈ ball (0 : Euc2) r₀ → w ∈ ball (0 : Euc2) ε₁ →
        H_new (euc2ProdToEuc4 (u, w)) = (χ i).χ_inv (F (euc2ProdToEuc4 (a i + u, w)))) ∧
      (∀ u ∈ ball (0 : Euc2) r₀, Function.Bijective (fderiv ℝ H_new (euc2ProdToEuc4 (u, 0)))) ∧
      (∀ u ∈ ball (0 : Euc2) r₀, ∀ w ∈ ball (0 : Euc2) ε₁,
        H_new (euc2ProdToEuc4 (u, w)) ∈
          euc2ProdToEuc4 '' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom)) := by
    intro i
    let F_sh : Euc4 → M := fun z => F (euc2ProdToEuc4 (a i + (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
    have hF_sh_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_sh := by
      have harg : ContDiff ℝ ∞ (fun z : Euc4 =>
          euc2ProdToEuc4 (a i + (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) :=
        euc2ProdToEuc4CLE_A8.contDiff.comp
          ((contDiff_const.add (contDiff_fst.comp euc2ProdToEuc4CLE_A8.symm.contDiff)).prodMk
            (contDiff_snd.comp euc2ProdToEuc4CLE_A8.symm.contDiff))
      exact hF.comp harg.contMDiff
    have hF_sh_0 : F_sh 0 = core (a i) := by
      have h0 : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by
        apply Prod.ext <;> (apply PiLp.ext; intro j; fin_cases j <;> rfl)
      simp [F_sh, core, h0]
    have hnhds : F_sh ⁻¹' (χ i).V ∈ 𝓝 (0 : Euc4) :=
      hF_sh_cd.continuous.continuousAt.preimage_mem_nhds ((χ i).isOpen_V.mem_nhds (hF_sh_0 ▸ (χ i).mem_V))
    obtain ⟨ρ, hρ, hball_V⟩ := Metric.mem_nhds_iff.mp hnhds
    let r₀ : ℝ := min (min r_sep ((χ i).r_dom / 2)) (ρ / 2)
    let ε₀ : ℝ := ρ / 2
    have hr₀ : 0 < r₀ := lt_min (lt_min hr_sep_pos (half_pos (χ i).hr_dom)) (half_pos hρ)
    have hε₀ : 0 < ε₀ := half_pos hρ
    have hr₀_sep : r₀ ≤ r_sep := (min_le_left _ _).trans (min_le_left _ _)
    have hr₀_dom : r₀ < (χ i).r_dom := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _))
      (half_lt_self (χ i).hr_dom)
    have hmemV : ∀ u ∈ ball (0 : Euc2) r₀, ∀ w ∈ ball (0 : Euc2) ε₀,
        F_sh (euc2ProdToEuc4 (u, w)) ∈ (χ i).V := by
      intro u hu w hw
      apply hball_V
      rw [mem_ball_zero_iff]
      have hnorm : ‖euc2ProdToEuc4 (u, w)‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_four, Fin.sum_univ_two, euc2ProdToEuc4, mkEuc4]; ring
      have hu' : ‖u‖ < ρ / 2 := lt_of_lt_of_le (mem_ball_zero_iff.mp hu) (min_le_right _ _)
      have hw' : ‖w‖ < ρ / 2 := mem_ball_zero_iff.mp hw
      nlinarith [norm_nonneg (euc2ProdToEuc4 (u, w)), norm_nonneg u, norm_nonneg w]
    let H : Euc4 → Euc4 := (χ i).χ_inv ∘ F_sh
    have hU_open : IsOpen (euc2ProdToEuc4 '' (ball (0 : Euc2) r₀ ×ˢ ball (0 : Euc2) ε₀)) := by
      have heq : euc2ProdToEuc4 '' (ball (0 : Euc2) r₀ ×ˢ ball (0 : Euc2) ε₀) =
          euc2ProdToEuc4CLE_A8.symm ⁻¹' (ball (0 : Euc2) r₀ ×ˢ ball (0 : Euc2) ε₀) := by
        ext x; constructor
        · rintro ⟨p, hp, rfl⟩; simpa using hp
        · intro hx; exact ⟨euc4ToEuc2Prod x, hx, euc2ProdToEuc4_euc4ToEuc2Prod x⟩
      rw [heq]; exact (isOpen_ball.prod isOpen_ball).preimage euc2ProdToEuc4CLE_A8.symm.continuous
    have hH_cd : ContDiffOn ℝ ∞ H (euc2ProdToEuc4 '' (ball (0 : Euc2) r₀ ×ˢ ball (0 : Euc2) ε₀)) :=
      contMDiffOn_iff_contDiffOn.mp ((χ i).contMDiffOn_inv.comp hF_sh_cd.contMDiffOn
        (by rintro x ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩; exact hmemV u hu w hw))
    have hH_core : ∀ u ∈ ball (0 : Euc2) r₀, H (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
      intro u hu
      have hu_dom : u ∈ ball (0 : Euc2) (χ i).r_dom := ball_subset_ball hr₀_dom.le hu
      dsimp only [H, Function.comp_apply, F_sh]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hsh := ((χ i).sheet1 u hu_dom).symm
      change (χ i).χ_inv (core (a i + u)) = _
      rw [hsh]
      exact (χ i).left_inv _ ⟨(u, 0), ⟨hu_dom, mem_ball_self (χ i).hr_dom⟩, rfl⟩
    have hH_box : ∀ u ∈ ball (0 : Euc2) r₀, ∀ w ∈ ball (0 : Euc2) ε₀,
        (euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, w)))).1 ∈ ball (0 : Euc2) (χ i).r_dom ∧
        (euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, w)))).2 ∈ ball (0 : Euc2) (χ i).r_dom := by
      intro u hu w hw
      obtain ⟨p, hp, hpeq⟩ := (χ i).mapsTo_inv (hmemV u hu w hw)
      dsimp only [H, Function.comp_apply]
      rw [← hpeq, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact hp
    -- Derivative relation between `H` and `e ∘ F` via `(e ∘ χ) ∘ H =ᶠ e ∘ F_sh`:
    have hH_bij : ∀ u ∈ ball (0 : Euc2) r₀, Function.Bijective (fderiv ℝ H (euc2ProdToEuc4 (u, 0))) := by
      intro u hu
      have hau_D : a i + u ∈ ClosedD2 := by
        rw [mem_closedBall_zero_iff]
        have hu1 : ‖u‖ < r_sep := lt_of_lt_of_le (mem_ball_zero_iff.mp hu) hr₀_sep
        calc ‖a i + u‖ ≤ ‖a i‖ + ‖u‖ := norm_add_le _ _
          _ ≤ 1 := by linarith [(hsep_in i).1]
      let p := F (euc2ProdToEuc4 (a i + u, 0))
      let e := chartAt Euc4 p
      have heχ_cd : ContDiffAt ℝ ∞ (e ∘ (χ i).χ) (euc2ProdToEuc4 (u, 0)) := by
        have hbox_open : IsOpen (euc2ProdToEuc4 '' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom)) := by
          have heq : euc2ProdToEuc4 '' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom) =
              euc2ProdToEuc4CLE_A8.symm ⁻¹' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom) := by
            ext x; constructor
            · rintro ⟨q, hq, rfl⟩; simpa using hq
            · intro hx; exact ⟨euc4ToEuc2Prod x, hx, euc2ProdToEuc4_euc4ToEuc2Prod x⟩
          rw [heq]; exact (isOpen_ball.prod isOpen_ball).preimage euc2ProdToEuc4CLE_A8.symm.continuous
        have hmem_box : euc2ProdToEuc4 (u, 0) ∈
            euc2ProdToEuc4 '' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom) :=
          ⟨(u, 0), ⟨ball_subset_ball hr₀_dom.le hu, mem_ball_self (χ i).hr_dom⟩, rfl⟩
        have hχp : (χ i).χ (euc2ProdToEuc4 (u, 0)) = p :=
          (χ i).sheet1 u (ball_subset_ball hr₀_dom.le hu)
        exact contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p)).contMDiffAt
            (e.open_source.mem_nhds (hχp ▸ mem_chart_source Euc4 p))).comp _
            ((χ i).contMDiffOn_χ.contMDiffAt (hbox_open.mem_nhds hmem_box)))
      have hev : ((e ∘ (χ i).χ) ∘ H) =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))] (e ∘ F_sh) := by
        refine Filter.eventually_of_mem
          (hU_open.mem_nhds ⟨(u, 0), ⟨hu, mem_ball_self hε₀⟩, rfl⟩) fun z hz => ?_
        rcases hz with ⟨⟨u', w'⟩, ⟨hu', hw'⟩, rfl⟩
        change e ((χ i).χ ((χ i).χ_inv (F_sh (euc2ProdToEuc4 (u', w'))))) = e (F_sh (euc2ProdToEuc4 (u', w')))
        rw [(χ i).right_inv _ (hmemV u' hu' w' hw')]
      have hH_diff : DifferentiableAt ℝ H (euc2ProdToEuc4 (u, 0)) :=
        (hH_cd.contDiffAt (hU_open.mem_nhds ⟨(u, 0), ⟨hu, mem_ball_self hε₀⟩, rfl⟩)).differentiableAt (by simp)
      have hcomp := (hH_core u hu ▸ (heχ_cd.differentiableAt (by simp)).hasFDerivAt).comp
        (euc2ProdToEuc4 (u, 0)) hH_diff.hasFDerivAt
      have hfd_eq : fderiv ℝ (e ∘ F_sh) (euc2ProdToEuc4 (u, 0)) =
          (fderiv ℝ (e ∘ (χ i).χ) (euc2ProdToEuc4 (u, 0))).comp (fderiv ℝ H (euc2ProdToEuc4 (u, 0))) := by
        rw [← hev.fderiv_eq, hcomp.fderiv, hH_core u hu]
      -- `F_sh z = F (z + (a i, 0))`, so `fderiv (e ∘ F_sh) (u, 0) = fderiv (e ∘ F) (a i + u, 0)`!
      have hF_sh_eq : F_sh = fun z => F (z + euc2ProdToEuc4 (a i, 0)) := funext fun z => by
        dsimp only [F_sh]; congr 1
        apply PiLp.ext; intro j; fin_cases j <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4, mkEuc2, add_comm]
      have hfd_sh : fderiv ℝ (e ∘ F_sh) (euc2ProdToEuc4 (u, 0)) =
          fderiv ℝ (e ∘ F) (euc2ProdToEuc4 (a i + u, 0)) := by
        have hcomp_tr : e ∘ F_sh = fun z => (e ∘ F) (z + euc2ProdToEuc4 (a i, 0)) := by
          rw [hF_sh_eq]; rfl
        rw [hcomp_tr, fderiv_comp_add_right]
        congr 1; apply PiLp.ext; intro j; fin_cases j <;> simp [euc2ProdToEuc4, mkEuc4, add_comm]
      have hbij_F := hF_reg (a i + u) hau_D
      rw [← hfd_sh, hfd_eq] at hbij_F
      have hdet_ne : LinearMap.det ((fderiv ℝ (e ∘ (χ i).χ) (euc2ProdToEuc4 (u, 0))).comp
          (fderiv ℝ H (euc2ProdToEuc4 (u, 0)))).toLinearMap ≠ 0 :=
        (bijective_iff_det_ne_zero_A8 _).mp hbij_F
      change LinearMap.det ((fderiv ℝ (e ∘ (χ i).χ) (euc2ProdToEuc4 (u, 0))).toLinearMap.comp
        (fderiv ℝ H (euc2ProdToEuc4 (u, 0))).toLinearMap) ≠ 0 at hdet_ne
      rw [LinearMap.det_comp] at hdet_ne
      exact (bijective_iff_det_ne_zero_A8 _).mpr (right_ne_zero_of_mul hdet_ne)
    -- Sign of `det (fderiv ℝ H 0)` matches `σ i`:
    have hH_sign : 0 < (if σ i then (1 : ℝ) else -1) * LinearMap.det (fderiv ℝ H 0).toLinearMap := by
      let p := core (a i)
      let e := chartAt Euc4 p
      have h0_eq : euc2ProdToEuc4 ((0 : Euc2), (0 : Euc2)) = (0 : Euc4) := by
        apply PiLp.ext; intro j; fin_cases j <;> rfl
      have h0_box : (0 : Euc4) ∈ euc2ProdToEuc4 '' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom) :=
        ⟨(0, 0), ⟨mem_ball_self (χ i).hr_dom, mem_ball_self (χ i).hr_dom⟩, h0_eq⟩
      have hbox_open : IsOpen (euc2ProdToEuc4 '' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom)) := by
        have heq : euc2ProdToEuc4 '' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom) =
            euc2ProdToEuc4CLE_A8.symm ⁻¹' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom) := by
          ext x; constructor
          · rintro ⟨q, hq, rfl⟩; simpa using hq
          · intro hx; exact ⟨euc4ToEuc2Prod x, hx, euc2ProdToEuc4_euc4ToEuc2Prod x⟩
        rw [heq]; exact (isOpen_ball.prod isOpen_ball).preimage euc2ProdToEuc4CLE_A8.symm.continuous
      have hχ0 : (χ i).χ 0 = p := by
        rw [← h0_eq, (χ i).sheet1 0 (mem_ball_self (χ i).hr_dom), add_zero]
      have heχ_cd : ContDiffAt ℝ ∞ (e ∘ (χ i).χ) 0 :=
        contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p)).contMDiffAt
            (e.open_source.mem_nhds (hχ0 ▸ mem_chart_source Euc4 p))).comp 0
            ((χ i).contMDiffOn_χ.contMDiffAt (hbox_open.mem_nhds h0_box)))
      have hH0 : H 0 = 0 := by rw [← h0_eq]; exact hH_core 0 (mem_ball_self hr₀)
      have hev : ((e ∘ (χ i).χ) ∘ H) =ᶠ[𝓝 (0 : Euc4)] (e ∘ F_sh) := by
        refine Filter.eventually_of_mem
          (hU_open.mem_nhds ⟨(0, 0), ⟨mem_ball_self hr₀, mem_ball_self hε₀⟩, h0_eq⟩) fun z hz => ?_
        rcases hz with ⟨⟨u', w'⟩, ⟨hu', hw'⟩, rfl⟩
        change e ((χ i).χ ((χ i).χ_inv (F_sh (euc2ProdToEuc4 (u', w'))))) = e (F_sh (euc2ProdToEuc4 (u', w')))
        rw [(χ i).right_inv _ (hmemV u' hu' w' hw')]
      have hH_diff : DifferentiableAt ℝ H 0 :=
        (hH_cd.contDiffAt (hU_open.mem_nhds ⟨(0, 0), ⟨mem_ball_self hr₀, mem_ball_self hε₀⟩, h0_eq⟩)).differentiableAt (by simp)
      have hcomp := (hH0 ▸ (heχ_cd.differentiableAt (by simp)).hasFDerivAt).comp 0 hH_diff.hasFDerivAt
      have hF_sh_eq : F_sh = fun z => F (z + euc2ProdToEuc4 (a i, 0)) := funext fun z => by
        dsimp only [F_sh]; congr 1
        apply PiLp.ext; intro j; fin_cases j <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4, mkEuc2, add_comm]
      have hfd_F : fderiv ℝ (e ∘ F) (euc2ProdToEuc4 (a i, 0)) =
          (fderiv ℝ (e ∘ (χ i).χ) 0).comp (fderiv ℝ H 0) := by
        have h1 : fderiv ℝ (e ∘ F_sh) 0 = fderiv ℝ (e ∘ F) (euc2ProdToEuc4 (a i, 0)) := by
          have hcomp_tr : e ∘ F_sh = fun z => (e ∘ F) (z + euc2ProdToEuc4 (a i, 0)) := by
            rw [hF_sh_eq]; rfl
          rw [hcomp_tr, fderiv_comp_add_right, zero_add]
        rw [← h1, ← hev.fderiv_eq, hcomp.fderiv, hH0]
      have hdet_eq : LinearMap.det (fderiv ℝ (e ∘ F) (euc2ProdToEuc4 (a i, 0))).toLinearMap =
          LinearMap.det (fderiv ℝ (e ∘ (χ i).χ) 0).toLinearMap * LinearMap.det (fderiv ℝ H 0).toLinearMap := by
        rw [hfd_F]; exact LinearMap.det_comp _ _
      have hdet_F_ne : LinearMap.det (fderiv ℝ (e ∘ F) (euc2ProdToEuc4 (a i, 0))).toLinearMap ≠ 0 :=
        (bijective_iff_det_ne_zero_A8 _).mp (hF_reg (a i) (ha_D i))
      have hdet_χ_ne : LinearMap.det (fderiv ℝ (e ∘ (χ i).χ) 0).toLinearMap ≠ 0 :=
        left_ne_zero_of_mul (hdet_eq ▸ hdet_F_ne)
      have hdet_H_ne : LinearMap.det (fderiv ℝ H 0).toLinearMap ≠ 0 :=
        right_ne_zero_of_mul (hdet_eq ▸ hdet_F_ne)
      have hcs := orient.chartSign_eq_pm_one e (IsManifold.chart_mem_maximalAtlas p) p (mem_chart_source Euc4 p)
      have hframe : orient.chartSign e p *
          (if 0 < LinearMap.det (fderiv ℝ (e ∘ F) (euc2ProdToEuc4 (a i, 0))).toLinearMap then (1 : ℤ) else -1) =
          frameOrientSign4D orient F :=
        frameOrientSignAt4D_const orient hF hF_reg (ha_D i)
      have hχ_sign : orient.chartSign e p *
          (if 0 < LinearMap.det (fderiv ℝ (e ∘ (χ i).χ) 0).toLinearMap then (1 : ℤ) else -1) =
          manifoldTransverseSign4D orient core core (a i) (b i) :=
        (χ i).orientSign_eq
      have hsign_H_int : (if 0 < LinearMap.det (fderiv ℝ H 0).toLinearMap then (1 : ℤ) else -1) =
          if σ i then 1 else -1 := by
        rw [hσ i, ← hframe, ← hχ_sign, hdet_eq, sign_mul_nonzero_int_A8 hdet_χ_ne hdet_H_ne]
        have hcs2 : orient.chartSign e p * orient.chartSign e p = 1 := by rcases hcs with h | h <;> simp [h]
        have hχ2 : (if 0 < LinearMap.det (fderiv ℝ (e ∘ (χ i).χ) 0).toLinearMap then (1 : ℤ) else -1) *
            (if 0 < LinearMap.det (fderiv ℝ (e ∘ (χ i).χ) 0).toLinearMap then (1 : ℤ) else -1) = 1 := by
          split_ifs <;> norm_num
        calc (if 0 < LinearMap.det (fderiv ℝ H 0).toLinearMap then (1 : ℤ) else -1)
            = (orient.chartSign e p * orient.chartSign e p) *
              ((if 0 < LinearMap.det (fderiv ℝ (e ∘ (χ i).χ) 0).toLinearMap then (1 : ℤ) else -1) *
               (if 0 < LinearMap.det (fderiv ℝ (e ∘ (χ i).χ) 0).toLinearMap then (1 : ℤ) else -1)) *
              (if 0 < LinearMap.det (fderiv ℝ H 0).toLinearMap then (1 : ℤ) else -1) := by
                rw [hcs2, hχ2, one_mul, one_mul]
          _ = _ := by ring
      rcases lt_or_gt_of_ne hdet_H_ne with hneg | hpos
      · have hσf : σ i = false := by
          cases h : σ i
          · rfl
          · simp [not_lt.mpr hneg.le, h] at hsign_H_int
        simp [hσf]; linarith
      · have hσt : σ i = true := by
          cases h : σ i
          · simp [hpos, h] at hsign_H_int
          · rfl
        simp [hσt]; exact hpos
    obtain ⟨r₁, ε₁, H_new, hr₁_pos, hr₁_lt, hε₁_pos, hε₁_le, hHn_cd, hHn_core, hHn_in, hHn_out, hHn_bij, hHn_box⟩ :=
      exists_tubular_blend_standard_euc4 hr₀ hε₀ hr₀_dom.le hH_cd hH_core hH_bij hH_box hH_sign
    refine ⟨r₀, r₁, ε₁, H_new, hr₁_pos, hr₁_lt, hr₀_sep, hr₀_dom, hε₁_pos,
      fun u hu w hw => by
        have := hmemV u hu w (ball_subset_ball hε₁_le hw)
        simpa [F_sh] using this,
      hHn_cd, hHn_core, hHn_in,
      fun u w hge hu hw => by
        rw [hHn_out u w hge]
        simp [H, F_sh],
      hHn_bij,
      fun u hu w hw => ⟨euc4ToEuc2Prod (H_new (euc2ProdToEuc4 (u, w))), hHn_box u hu w hw,
        euc2ProdToEuc4_euc4ToEuc2Prod _⟩⟩
  -- Step 3: Symmetrically, apply `exists_tubular_blend_standard_euc4` on sheet 2 (at `b i`, via `euc4SwapCLE_A8`)!
  have hsheet2 : ∀ i : Fin k, ∃ (r₀ r₁ ε₁ : ℝ) (H_new : Euc4 → Euc4),
      0 < r₁ ∧ r₁ < r₀ ∧ r₀ ≤ r_sep ∧ r₀ < (χ i).r_dom ∧ 0 < ε₁ ∧
      (∀ v ∈ ball (0 : Euc2) r₀, ∀ w ∈ ball (0 : Euc2) ε₁, F (euc2ProdToEuc4 (b i + v, w)) ∈ (χ i).V) ∧
      ContDiffOn ℝ ∞ H_new (euc2ProdToEuc4 '' (ball (0 : Euc2) r₀ ×ˢ ball (0 : Euc2) ε₁)) ∧
      (∀ v ∈ ball (0 : Euc2) r₀, H_new (euc2ProdToEuc4 (v, 0)) = euc2ProdToEuc4 (v, 0)) ∧
      (∀ v w, ‖v‖ ≤ r₁ / 8 → H_new (euc2ProdToEuc4 (v, w)) = euc2ProdToEuc4 (v, euc2SignCLE_A8 (σ i) w)) ∧
      (∀ v w, 7 * r₁ / 8 ≤ ‖v‖ → v ∈ ball (0 : Euc2) r₀ → w ∈ ball (0 : Euc2) ε₁ →
        H_new (euc2ProdToEuc4 (v, w)) = euc4SwapCLE_A8 ((χ i).χ_inv (F (euc2ProdToEuc4 (b i + v, w))))) ∧
      (∀ v ∈ ball (0 : Euc2) r₀, Function.Bijective (fderiv ℝ H_new (euc2ProdToEuc4 (v, 0)))) ∧
      (∀ v ∈ ball (0 : Euc2) r₀, ∀ w ∈ ball (0 : Euc2) ε₁,
        euc4SwapCLE_A8 (H_new (euc2ProdToEuc4 (v, w))) ∈
          euc2ProdToEuc4 '' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom)) := by
    intro i
    let F_sh : Euc4 → M := fun z => F (euc2ProdToEuc4 (b i + (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
    have hF_sh_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_sh := by
      have harg : ContDiff ℝ ∞ (fun z : Euc4 =>
          euc2ProdToEuc4 (b i + (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) :=
        euc2ProdToEuc4CLE_A8.contDiff.comp
          ((contDiff_const.add (contDiff_fst.comp euc2ProdToEuc4CLE_A8.symm.contDiff)).prodMk
            (contDiff_snd.comp euc2ProdToEuc4CLE_A8.symm.contDiff))
      exact hF.comp harg.contMDiff
    have hF_sh_0 : F_sh 0 = core (a i) := by
      have h0 : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by
        apply Prod.ext <;> (apply PiLp.ext; intro j; fin_cases j <;> rfl)
      simp [F_sh, core, h0, hab_eq i]
    have hnhds : F_sh ⁻¹' (χ i).V ∈ 𝓝 (0 : Euc4) :=
      hF_sh_cd.continuous.continuousAt.preimage_mem_nhds ((χ i).isOpen_V.mem_nhds (hF_sh_0 ▸ (χ i).mem_V))
    obtain ⟨ρ, hρ, hball_V⟩ := Metric.mem_nhds_iff.mp hnhds
    let r₀ : ℝ := min (min r_sep ((χ i).r_dom / 2)) (ρ / 2)
    let ε₀ : ℝ := ρ / 2
    have hr₀ : 0 < r₀ := lt_min (lt_min hr_sep_pos (half_pos (χ i).hr_dom)) (half_pos hρ)
    have hε₀ : 0 < ε₀ := half_pos hρ
    have hr₀_sep : r₀ ≤ r_sep := (min_le_left _ _).trans (min_le_left _ _)
    have hr₀_dom : r₀ < (χ i).r_dom := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _))
      (half_lt_self (χ i).hr_dom)
    have hmemV : ∀ v ∈ ball (0 : Euc2) r₀, ∀ w ∈ ball (0 : Euc2) ε₀,
        F_sh (euc2ProdToEuc4 (v, w)) ∈ (χ i).V := by
      intro v hv w hw
      apply hball_V
      rw [mem_ball_zero_iff]
      have hnorm : ‖euc2ProdToEuc4 (v, w)‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_four, Fin.sum_univ_two, euc2ProdToEuc4, mkEuc4]; ring
      have hv' : ‖v‖ < ρ / 2 := lt_of_lt_of_le (mem_ball_zero_iff.mp hv) (min_le_right _ _)
      have hw' : ‖w‖ < ρ / 2 := mem_ball_zero_iff.mp hw
      nlinarith [norm_nonneg (euc2ProdToEuc4 (v, w)), norm_nonneg v, norm_nonneg w]
    let H : Euc4 → Euc4 := fun z => euc4SwapCLE_A8 ((χ i).χ_inv (F_sh z))
    have hU_open : IsOpen (euc2ProdToEuc4 '' (ball (0 : Euc2) r₀ ×ˢ ball (0 : Euc2) ε₀)) := by
      have heq : euc2ProdToEuc4 '' (ball (0 : Euc2) r₀ ×ˢ ball (0 : Euc2) ε₀) =
          euc2ProdToEuc4CLE_A8.symm ⁻¹' (ball (0 : Euc2) r₀ ×ˢ ball (0 : Euc2) ε₀) := by
        ext x; constructor
        · rintro ⟨p, hp, rfl⟩; simpa using hp
        · intro hx; exact ⟨euc4ToEuc2Prod x, hx, euc2ProdToEuc4_euc4ToEuc2Prod x⟩
      rw [heq]; exact (isOpen_ball.prod isOpen_ball).preimage euc2ProdToEuc4CLE_A8.symm.continuous
    have hH_cd : ContDiffOn ℝ ∞ H (euc2ProdToEuc4 '' (ball (0 : Euc2) r₀ ×ˢ ball (0 : Euc2) ε₀)) :=
      euc4SwapCLE_A8.contDiff.comp_contDiffOn
        (contMDiffOn_iff_contDiffOn.mp ((χ i).contMDiffOn_inv.comp hF_sh_cd.contMDiffOn
          (by rintro x ⟨⟨v, w⟩, ⟨hv, hw⟩, rfl⟩; exact hmemV v hv w hw)))
    have hH_core : ∀ v ∈ ball (0 : Euc2) r₀, H (euc2ProdToEuc4 (v, 0)) = euc2ProdToEuc4 (v, 0) := by
      intro v hv
      have hv_dom : v ∈ ball (0 : Euc2) (χ i).r_dom := ball_subset_ball hr₀_dom.le hv
      dsimp only [H, F_sh]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hsh := ((χ i).sheet2 v hv_dom).symm
      change euc4SwapCLE_A8 ((χ i).χ_inv (core (b i + v))) = _
      rw [hsh, (χ i).left_inv _ ⟨(0, v), ⟨mem_ball_self (χ i).hr_dom, hv_dom⟩, rfl⟩]
      exact euc4SwapCLE_A8_prod 0 v
    have hH_box : ∀ v ∈ ball (0 : Euc2) r₀, ∀ w ∈ ball (0 : Euc2) ε₀,
        (euc4ToEuc2Prod (H (euc2ProdToEuc4 (v, w)))).1 ∈ ball (0 : Euc2) (χ i).r_dom ∧
        (euc4ToEuc2Prod (H (euc2ProdToEuc4 (v, w)))).2 ∈ ball (0 : Euc2) (χ i).r_dom := by
      intro v hv w hw
      obtain ⟨⟨p1, p2⟩, ⟨hp1, hp2⟩, hpeq⟩ := (χ i).mapsTo_inv (hmemV v hv w hw)
      dsimp only [H]
      rw [← hpeq, euc4SwapCLE_A8_prod, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ⟨hp2, hp1⟩
    have hH_bij : ∀ v ∈ ball (0 : Euc2) r₀, Function.Bijective (fderiv ℝ H (euc2ProdToEuc4 (v, 0))) := by
      intro v hv
      have hbv_D : b i + v ∈ ClosedD2 := by
        rw [mem_closedBall_zero_iff]
        have hv1 : ‖v‖ < r_sep := lt_of_lt_of_le (mem_ball_zero_iff.mp hv) hr₀_sep
        calc ‖b i + v‖ ≤ ‖b i‖ + ‖v‖ := norm_add_le _ _
          _ ≤ 1 := by linarith [(hsep_in i).2]
      let p := F (euc2ProdToEuc4 (b i + v, 0))
      let e := chartAt Euc4 p
      let χ_sw : Euc4 → M := fun z => (χ i).χ (euc4SwapCLE_A8 z)
      have hbox_open : IsOpen (euc2ProdToEuc4 '' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom)) := by
        have heq : euc2ProdToEuc4 '' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom) =
            euc2ProdToEuc4CLE_A8.symm ⁻¹' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom) := by
          ext x; constructor
          · rintro ⟨q, hq, rfl⟩; simpa using hq
          · intro hx; exact ⟨euc4ToEuc2Prod x, hx, euc2ProdToEuc4_euc4ToEuc2Prod x⟩
        rw [heq]; exact (isOpen_ball.prod isOpen_ball).preimage euc2ProdToEuc4CLE_A8.symm.continuous
      have hmem_box : euc4SwapCLE_A8 (euc2ProdToEuc4 (v, 0)) ∈
          euc2ProdToEuc4 '' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom) := by
        rw [euc4SwapCLE_A8_prod]
        exact ⟨(0, v), ⟨mem_ball_self (χ i).hr_dom, ball_subset_ball hr₀_dom.le hv⟩, rfl⟩
      have hχp : χ_sw (euc2ProdToEuc4 (v, 0)) = p := by
        dsimp only [χ_sw]; rw [euc4SwapCLE_A8_prod]
        exact (χ i).sheet2 v (ball_subset_ball hr₀_dom.le hv)
      have heχ_cd : ContDiffAt ℝ ∞ (e ∘ χ_sw) (euc2ProdToEuc4 (v, 0)) :=
        contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p)).contMDiffAt
            (e.open_source.mem_nhds (hχp ▸ mem_chart_source Euc4 p))).comp _
            (((χ i).contMDiffOn_χ.contMDiffAt (hbox_open.mem_nhds hmem_box)).comp _
              euc4SwapCLE_A8.contDiff.contMDiff.contMDiffAt))
      have hev : ((e ∘ χ_sw) ∘ H) =ᶠ[𝓝 (euc2ProdToEuc4 (v, 0))] (e ∘ F_sh) := by
        refine Filter.eventually_of_mem
          (hU_open.mem_nhds ⟨(v, 0), ⟨hv, mem_ball_self hε₀⟩, rfl⟩) fun z hz => ?_
        rcases hz with ⟨⟨v', w'⟩, ⟨hv', hw'⟩, rfl⟩
        change e ((χ i).χ (euc4SwapCLE_A8 (euc4SwapCLE_A8 ((χ i).χ_inv (F_sh (euc2ProdToEuc4 (v', w'))))))) = _
        rw [euc4SwapCLE_A8_apply_apply, (χ i).right_inv _ (hmemV v' hv' w' hw')]; rfl
      have hH_diff : DifferentiableAt ℝ H (euc2ProdToEuc4 (v, 0)) :=
        (hH_cd.contDiffAt (hU_open.mem_nhds ⟨(v, 0), ⟨hv, mem_ball_self hε₀⟩, rfl⟩)).differentiableAt (by simp)
      have hcomp := (hH_core v hv ▸ (heχ_cd.differentiableAt (by simp)).hasFDerivAt).comp
        (euc2ProdToEuc4 (v, 0)) hH_diff.hasFDerivAt
      have hfd_eq : fderiv ℝ (e ∘ F_sh) (euc2ProdToEuc4 (v, 0)) =
          (fderiv ℝ (e ∘ χ_sw) (euc2ProdToEuc4 (v, 0))).comp (fderiv ℝ H (euc2ProdToEuc4 (v, 0))) := by
        rw [← hev.fderiv_eq, hcomp.fderiv, hH_core v hv]
      have hF_sh_eq : F_sh = fun z => F (z + euc2ProdToEuc4 (b i, 0)) := funext fun z => by
        dsimp only [F_sh]; congr 1
        apply PiLp.ext; intro j; fin_cases j <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4, mkEuc2, add_comm]
      have hfd_sh : fderiv ℝ (e ∘ F_sh) (euc2ProdToEuc4 (v, 0)) =
          fderiv ℝ (e ∘ F) (euc2ProdToEuc4 (b i + v, 0)) := by
        have hcomp_tr : e ∘ F_sh = fun z => (e ∘ F) (z + euc2ProdToEuc4 (b i, 0)) := by
          rw [hF_sh_eq]; rfl
        rw [hcomp_tr, fderiv_comp_add_right]
        congr 1; apply PiLp.ext; intro j; fin_cases j <;> simp [euc2ProdToEuc4, mkEuc4, add_comm]
      have hbij_F := hF_reg (b i + v) hbv_D
      rw [← hfd_sh, hfd_eq] at hbij_F
      have hdet_ne : LinearMap.det ((fderiv ℝ (e ∘ χ_sw) (euc2ProdToEuc4 (v, 0))).comp
          (fderiv ℝ H (euc2ProdToEuc4 (v, 0)))).toLinearMap ≠ 0 :=
        (bijective_iff_det_ne_zero_A8 _).mp hbij_F
      change LinearMap.det ((fderiv ℝ (e ∘ χ_sw) (euc2ProdToEuc4 (v, 0))).toLinearMap.comp
        (fderiv ℝ H (euc2ProdToEuc4 (v, 0))).toLinearMap) ≠ 0 at hdet_ne
      rw [LinearMap.det_comp] at hdet_ne
      exact (bijective_iff_det_ne_zero_A8 _).mpr (right_ne_zero_of_mul hdet_ne)
    -- Sign of `det (fderiv ℝ H 0)` matches the SAME `σ i` (since `det euc4SwapCLE_A8 = 1`!):
    have hH_sign : 0 < (if σ i then (1 : ℝ) else -1) * LinearMap.det (fderiv ℝ H 0).toLinearMap := by
      let p := core (a i)
      let e := chartAt Euc4 p
      have h0_eq : euc2ProdToEuc4 ((0 : Euc2), (0 : Euc2)) = (0 : Euc4) := by
        apply PiLp.ext; intro j; fin_cases j <;> rfl
      have h0_box : (0 : Euc4) ∈ euc2ProdToEuc4 '' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom) :=
        ⟨(0, 0), ⟨mem_ball_self (χ i).hr_dom, mem_ball_self (χ i).hr_dom⟩, h0_eq⟩
      have hbox_open : IsOpen (euc2ProdToEuc4 '' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom)) := by
        have heq : euc2ProdToEuc4 '' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom) =
            euc2ProdToEuc4CLE_A8.symm ⁻¹' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom) := by
          ext x; constructor
          · rintro ⟨q, hq, rfl⟩; simpa using hq
          · intro hx; exact ⟨euc4ToEuc2Prod x, hx, euc2ProdToEuc4_euc4ToEuc2Prod x⟩
        rw [heq]; exact (isOpen_ball.prod isOpen_ball).preimage euc2ProdToEuc4CLE_A8.symm.continuous
      have hχ0 : (χ i).χ 0 = p := by
        rw [← h0_eq, (χ i).sheet1 0 (mem_ball_self (χ i).hr_dom), add_zero]
      have heχ_cd : ContDiffAt ℝ ∞ (e ∘ (χ i).χ) 0 :=
        contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p)).contMDiffAt
            (e.open_source.mem_nhds (hχ0 ▸ mem_chart_source Euc4 p))).comp 0
            ((χ i).contMDiffOn_χ.contMDiffAt (hbox_open.mem_nhds h0_box)))
      have hH0 : H 0 = 0 := by rw [← h0_eq]; exact hH_core 0 (mem_ball_self hr₀)
      have hev : ((e ∘ (χ i).χ) ∘ (fun z => euc4SwapCLE_A8 (H z))) =ᶠ[𝓝 (0 : Euc4)] (e ∘ F_sh) := by
        refine Filter.eventually_of_mem
          (hU_open.mem_nhds ⟨(0, 0), ⟨mem_ball_self hr₀, mem_ball_self hε₀⟩, h0_eq⟩) fun z hz => ?_
        rcases hz with ⟨⟨v', w'⟩, ⟨hv', hw'⟩, rfl⟩
        change e ((χ i).χ (euc4SwapCLE_A8 (euc4SwapCLE_A8 ((χ i).χ_inv (F_sh (euc2ProdToEuc4 (v', w'))))))) = _
        rw [euc4SwapCLE_A8_apply_apply, (χ i).right_inv _ (hmemV v' hv' w' hw')]; rfl
      have hH_diff : DifferentiableAt ℝ H 0 :=
        (hH_cd.contDiffAt (hU_open.mem_nhds ⟨(0, 0), ⟨mem_ball_self hr₀, mem_ball_self hε₀⟩, h0_eq⟩)).differentiableAt (by simp)
      have hswH_fd : HasFDerivAt (fun z => euc4SwapCLE_A8 (H z))
          (euc4SwapCLE_A8.toContinuousLinearMap.comp (fderiv ℝ H 0)) 0 :=
        euc4SwapCLE_A8.hasFDerivAt.comp 0 hH_diff.hasFDerivAt
      have hswH0 : euc4SwapCLE_A8 (H 0) = 0 := by rw [hH0, map_zero]
      have hcomp := (hswH0 ▸ (heχ_cd.differentiableAt (by simp)).hasFDerivAt).comp 0 hswH_fd
      have hF_sh_eq : F_sh = fun z => F (z + euc2ProdToEuc4 (b i, 0)) := funext fun z => by
        dsimp only [F_sh]; congr 1
        apply PiLp.ext; intro j; fin_cases j <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4, mkEuc2, add_comm]
      have hfd_F : fderiv ℝ (e ∘ F) (euc2ProdToEuc4 (b i, 0)) =
          (fderiv ℝ (e ∘ (χ i).χ) 0).comp (euc4SwapCLE_A8.toContinuousLinearMap.comp (fderiv ℝ H 0)) := by
        have h1 : fderiv ℝ (e ∘ F_sh) 0 = fderiv ℝ (e ∘ F) (euc2ProdToEuc4 (b i, 0)) := by
          have hcomp_tr : e ∘ F_sh = fun z => (e ∘ F) (z + euc2ProdToEuc4 (b i, 0)) := by
            rw [hF_sh_eq]; rfl
          rw [hcomp_tr, fderiv_comp_add_right, zero_add]
        rw [← h1, ← hev.fderiv_eq, hcomp.fderiv, hswH0]
      have hdet_eq : LinearMap.det (fderiv ℝ (e ∘ F) (euc2ProdToEuc4 (b i, 0))).toLinearMap =
          LinearMap.det (fderiv ℝ (e ∘ (χ i).χ) 0).toLinearMap * LinearMap.det (fderiv ℝ H 0).toLinearMap := by
        rw [hfd_F]
        change LinearMap.det ((fderiv ℝ (e ∘ (χ i).χ) 0).toLinearMap.comp
          (euc4SwapCLE_A8.toContinuousLinearMap.toLinearMap.comp (fderiv ℝ H 0).toLinearMap)) = _
        rw [LinearMap.det_comp, LinearMap.det_comp, det_euc4SwapCLE_A8, one_mul]
      have hbp : F (euc2ProdToEuc4 (b i, 0)) = p := (hab_eq i).symm
      have hdet_F_ne : LinearMap.det (fderiv ℝ (e ∘ F) (euc2ProdToEuc4 (b i, 0))).toLinearMap ≠ 0 := by
        have h := hF_reg (b i) (hb_D i)
        rw [hbp] at h
        exact (bijective_iff_det_ne_zero_A8 _).mp h
      have hdet_χ_ne : LinearMap.det (fderiv ℝ (e ∘ (χ i).χ) 0).toLinearMap ≠ 0 :=
        left_ne_zero_of_mul (hdet_eq ▸ hdet_F_ne)
      have hdet_H_ne : LinearMap.det (fderiv ℝ H 0).toLinearMap ≠ 0 :=
        right_ne_zero_of_mul (hdet_eq ▸ hdet_F_ne)
      have hcs := orient.chartSign_eq_pm_one e (IsManifold.chart_mem_maximalAtlas p) p (mem_chart_source Euc4 p)
      have hframe : orient.chartSign e p *
          (if 0 < LinearMap.det (fderiv ℝ (e ∘ F) (euc2ProdToEuc4 (b i, 0))).toLinearMap then (1 : ℤ) else -1) =
          frameOrientSign4D orient F := by
        have hconst := frameOrientSignAt4D_const orient hF hF_reg (hb_D i)
        dsimp only [frameOrientSignAt4D] at hconst
        rw [hbp] at hconst
        exact hconst
      have hχ_sign : orient.chartSign e p *
          (if 0 < LinearMap.det (fderiv ℝ (e ∘ (χ i).χ) 0).toLinearMap then (1 : ℤ) else -1) =
          manifoldTransverseSign4D orient core core (a i) (b i) :=
        (χ i).orientSign_eq
      have hsign_H_int : (if 0 < LinearMap.det (fderiv ℝ H 0).toLinearMap then (1 : ℤ) else -1) =
          if σ i then 1 else -1 := by
        rw [hσ i, ← hframe, ← hχ_sign, hdet_eq, sign_mul_nonzero_int_A8 hdet_χ_ne hdet_H_ne]
        have hcs2 : orient.chartSign e p * orient.chartSign e p = 1 := by rcases hcs with h | h <;> simp [h]
        have hχ2 : (if 0 < LinearMap.det (fderiv ℝ (e ∘ (χ i).χ) 0).toLinearMap then (1 : ℤ) else -1) *
            (if 0 < LinearMap.det (fderiv ℝ (e ∘ (χ i).χ) 0).toLinearMap then (1 : ℤ) else -1) = 1 := by
          split_ifs <;> norm_num
        calc (if 0 < LinearMap.det (fderiv ℝ H 0).toLinearMap then (1 : ℤ) else -1)
            = (orient.chartSign e p * orient.chartSign e p) *
              ((if 0 < LinearMap.det (fderiv ℝ (e ∘ (χ i).χ) 0).toLinearMap then (1 : ℤ) else -1) *
               (if 0 < LinearMap.det (fderiv ℝ (e ∘ (χ i).χ) 0).toLinearMap then (1 : ℤ) else -1)) *
              (if 0 < LinearMap.det (fderiv ℝ H 0).toLinearMap then (1 : ℤ) else -1) := by
                rw [hcs2, hχ2, one_mul, one_mul]
          _ = _ := by ring
      rcases lt_or_gt_of_ne hdet_H_ne with hneg | hpos
      · have hσf : σ i = false := by
          cases h : σ i
          · rfl
          · simp [not_lt.mpr hneg.le, h] at hsign_H_int
        simp [hσf]; linarith
      · have hσt : σ i = true := by
          cases h : σ i
          · simp [hpos, h] at hsign_H_int
          · rfl
        simp [hσt]; exact hpos
    obtain ⟨r₁, ε₁, H_new, hr₁_pos, hr₁_lt, hε₁_pos, hε₁_le, hHn_cd, hHn_core, hHn_in, hHn_out, hHn_bij, hHn_box⟩ :=
      exists_tubular_blend_standard_euc4 hr₀ hε₀ hr₀_dom.le hH_cd hH_core hH_bij hH_box hH_sign
    refine ⟨r₀, r₁, ε₁, H_new, hr₁_pos, hr₁_lt, hr₀_sep, hr₀_dom, hε₁_pos,
      fun v hv w hw => by
        have := hmemV v hv w (ball_subset_ball hε₁_le hw)
        simpa [F_sh] using this,
      hHn_cd, hHn_core, hHn_in,
      fun v w hge hv hw => by
        rw [hHn_out v w hge]
        simp [H, F_sh],
      hHn_bij,
      fun v hv w hw => ?_⟩
    have hpair := hHn_box v hv w hw
    have hsw : euc4SwapCLE_A8 (H_new (euc2ProdToEuc4 (v, w))) =
        euc2ProdToEuc4 ((euc4ToEuc2Prod (H_new (euc2ProdToEuc4 (v, w)))).2,
          (euc4ToEuc2Prod (H_new (euc2ProdToEuc4 (v, w)))).1) := by
      have heta := euc2ProdToEuc4_euc4ToEuc2Prod (H_new (euc2ProdToEuc4 (v, w)))
      conv_lhs => rw [← heta, euc4SwapCLE_A8_prod]
    rw [hsw]
    exact ⟨(_, _), ⟨hpair.2, hpair.1⟩, rfl⟩
  -- Step 4: Extract uniform `r_std`, `ε_tilde` and patch all `2k` disjoint balls simultaneously!
  choose r0_1 r1_1 ε1_1 H1 hr1_1_pos hr1_1_lt hr0_1_sep hr0_1_dom hε1_1_pos hV1 hH1_cd hH1_core
    hH1_in hH1_out hH1_bij hH1_box using hsheet1
  choose r0_2 r1_2 ε1_2 H2 hr1_2_pos hr1_2_lt hr0_2_sep hr0_2_dom hε1_2_pos hV2 hH2_cd hH2_core
    hH2_in hH2_out hH2_bij hH2_box using hsheet2
  let r_std : ℝ := if hk : k = 0 then r_sep else
    min r_sep (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩)
      fun i : Fin k => min (r1_1 i / 8) (r1_2 i / 8))
  have hr_std_pos : 0 < r_std := by
    dsimp only [r_std]
    split_ifs with hk
    · exact hr_sep_pos
    · refine lt_min hr_sep_pos ?_
      rw [Finset.lt_inf'_iff]; intro i _
      exact lt_min (by linarith [hr1_1_pos i]) (by linarith [hr1_2_pos i])
  have hr_std_le_sep : r_std ≤ r_sep := by
    dsimp only [r_std]; split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hr_std_le1 : ∀ i, r_std ≤ r1_1 i / 8 := fun i => by
    have hk : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    dsimp only [r_std]; rw [dite_eq_right_of_eq_false (eq_false hk)]
    exact ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))).trans (min_le_left _ _)
  have hr_std_le2 : ∀ i, r_std ≤ r1_2 i / 8 := fun i => by
    have hk : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    dsimp only [r_std]; rw [dite_eq_right_of_eq_false (eq_false hk)]
    exact ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))).trans (min_le_right _ _)
  let ε_tilde : ℝ := if hk : k = 0 then 1 else
    min 1 (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩)
      fun i : Fin k => min (ε1_1 i) (ε1_2 i))
  have hε_tilde_pos : 0 < ε_tilde := by
    dsimp only [ε_tilde]; split_ifs with hk
    · norm_num
    · refine lt_min one_pos ?_
      rw [Finset.lt_inf'_iff]; intro i _
      exact lt_min (hε1_1_pos i) (hε1_2_pos i)
  have hε_le1 : ∀ i, ε_tilde ≤ ε1_1 i := fun i => by
    have hk : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    dsimp only [ε_tilde]; rw [dite_eq_right_of_eq_false (eq_false hk)]
    exact ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))).trans (min_le_left _ _)
  have hε_le2 : ∀ i, ε_tilde ≤ ε1_2 i := fun i => by
    have hk : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    dsimp only [ε_tilde]; rw [dite_eq_right_of_eq_false (eq_false hk)]
    exact ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))).trans (min_le_right _ _)
  -- Pairwise disjointness of the `2k` patching balls `ball (a i) (r0_1 i)` and `ball (b i) (r0_2 i)`:
  have hdisj_aa : ∀ i j, i ≠ j → Disjoint (ball (a i) (r0_1 i)) (ball (a j) (r0_1 j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro u hui huj
    have h1 : ‖u - a i‖ < r_sep := lt_of_lt_of_le (by simpa [mem_ball, dist_eq_norm] using hui) (hr0_1_sep i)
    have h2 : ‖u - a j‖ < r_sep := lt_of_lt_of_le (by simpa [mem_ball, dist_eq_norm] using huj) (hr0_1_sep j)
    have htri : ‖a i - a j‖ ≤ ‖u - a i‖ + ‖u - a j‖ := by
      have : a i - a j = (u - a j) - (u - a i) := by abel
      rw [this]; exact (norm_sub_le _ _).trans (by linarith)
    linarith [hsep_a hij]
  have hdisj_bb : ∀ i j, i ≠ j → Disjoint (ball (b i) (r0_2 i)) (ball (b j) (r0_2 j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro u hui huj
    have h1 : ‖u - b i‖ < r_sep := lt_of_lt_of_le (by simpa [mem_ball, dist_eq_norm] using hui) (hr0_2_sep i)
    have h2 : ‖u - b j‖ < r_sep := lt_of_lt_of_le (by simpa [mem_ball, dist_eq_norm] using huj) (hr0_2_sep j)
    have htri : ‖b i - b j‖ ≤ ‖u - b i‖ + ‖u - b j‖ := by
      have : b i - b j = (u - b j) - (u - b i) := by abel
      rw [this]; exact (norm_sub_le _ _).trans (by linarith)
    linarith [hsep_b hij]
  have hdisj_ab : ∀ i j, Disjoint (ball (a i) (r0_1 i)) (ball (b j) (r0_2 j)) := by
    intro i j
    rw [Set.disjoint_left]
    intro u hui huj
    have h1 : ‖u - a i‖ < r_sep := lt_of_lt_of_le (by simpa [mem_ball, dist_eq_norm] using hui) (hr0_1_sep i)
    have h2 : ‖u - b j‖ < r_sep := lt_of_lt_of_le (by simpa [mem_ball, dist_eq_norm] using huj) (hr0_2_sep j)
    have htri : ‖a i - b j‖ ≤ ‖u - a i‖ + ‖u - b j‖ := by
      have : a i - b j = (u - b j) - (u - a i) := by abel
      rw [this]; exact (norm_sub_le _ _).trans (by linarith)
    linarith [hsep_ab i j]
  -- Define patched map `F_tilde`:
  let F_tilde : Euc4 → M := fun z =>
    let p := euc4ToEuc2Prod z
    if h1 : ∃ i : Fin k, p.1 ∈ ball (a i) (r0_1 i) then
      (χ h1.choose).χ (H1 h1.choose (euc2ProdToEuc4 (p.1 - a h1.choose, p.2)))
    else if h2 : ∃ i : Fin k, p.1 ∈ ball (b i) (r0_2 i) then
      (χ h2.choose).χ (euc4SwapCLE_A8 (H2 h2.choose (euc2ProdToEuc4 (p.1 - b h2.choose, p.2))))
    else F z
  -- Exact piece equalities on the 3 open regions:
  have hFt_eq1 : ∀ i u w, u ∈ ball (a i) (r0_1 i) →
      F_tilde (euc2ProdToEuc4 (u, w)) = (χ i).χ (H1 i (euc2ProdToEuc4 (u - a i, w))) := by
    intro i u w hu
    dsimp only [F_tilde]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hex : ∃ j : Fin k, u ∈ ball (a j) (r0_1 j) := ⟨i, hu⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    have heq : hex.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj_aa hex.choose i hne) hex.choose_spec hu
    rw [heq]
  have hFt_eq2 : ∀ i u w, u ∈ ball (b i) (r0_2 i) →
      F_tilde (euc2ProdToEuc4 (u, w)) =
        (χ i).χ (euc4SwapCLE_A8 (H2 i (euc2ProdToEuc4 (u - b i, w)))) := by
    intro i u w hu
    dsimp only [F_tilde]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hnot1 : ¬∃ j : Fin k, u ∈ ball (a j) (r0_1 j) := by
      rintro ⟨j, hj⟩; exact Set.disjoint_left.mp (hdisj_ab j i) hj hu
    have hex : ∃ j : Fin k, u ∈ ball (b j) (r0_2 j) := ⟨i, hu⟩
    rw [dite_eq_right_of_eq_false (eq_false hnot1), dite_eq_left_of_eq_true (eq_true hex)]
    have heq : hex.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj_bb hex.choose i hne) hex.choose_spec hu
    rw [heq]
  have hFt_eq_out : ∀ u w, w ∈ ball (0 : Euc2) ε_tilde →
      (∀ i, 7 * r1_1 i / 8 ≤ ‖u - a i‖ ∧ 7 * r1_2 i / 8 ≤ ‖u - b i‖) →
      F_tilde (euc2ProdToEuc4 (u, w)) = F (euc2ProdToEuc4 (u, w)) := by
    intro u w hw hfar
    dsimp only [F_tilde]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    split_ifs with h1 h2
    · let i := h1.choose
      have hui : u - a i ∈ ball (0 : Euc2) (r0_1 i) := by
        rw [mem_ball_zero_iff]; simpa [i, mem_ball, dist_eq_norm] using h1.choose_spec
      have hwi : w ∈ ball (0 : Euc2) (ε1_1 i) := ball_subset_ball (hε_le1 i) hw
      rw [hH1_out i (u - a i) w (hfar i).1 hui hwi, add_sub_cancel,
        (χ i).right_inv _ (by simpa [add_sub_cancel] using hV1 i (u - a i) hui w hwi)]
    · let i := h2.choose
      have hui : u - b i ∈ ball (0 : Euc2) (r0_2 i) := by
        rw [mem_ball_zero_iff]; simpa [i, mem_ball, dist_eq_norm] using h2.choose_spec
      have hwi : w ∈ ball (0 : Euc2) (ε1_2 i) := ball_subset_ball (hε_le2 i) hw
      rw [hH2_out i (u - b i) w (hfar i).2 hui hwi, euc4SwapCLE_A8_apply_apply, add_sub_cancel,
        (χ i).right_inv _ (by simpa [add_sub_cancel] using hV2 i (u - b i) hui w hwi)]
    · rfl
  -- Smoothness of `F_tilde` on `ball 0 (1 + 1/2) ×ˢ ball 0 ε_tilde` via the 3 open pieces:
  let D_big : Set Euc4 := euc2ProdToEuc4 '' (ball (0 : Euc2) (1 + 1 / 2) ×ˢ ball (0 : Euc2) ε_tilde)
  have hFt_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_tilde D_big := by
    rintro z ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    by_cases h1 : ∃ i : Fin k, u ∈ ball (a i) (r0_1 i)
    · obtain ⟨i, hui⟩ := h1
      let U_i : Set Euc4 := euc2ProdToEuc4CLE_A8.symm ⁻¹' (ball (a i) (r0_1 i) ×ˢ ball (0 : Euc2) ε_tilde)
      have hUi_open : IsOpen U_i := (isOpen_ball.prod isOpen_ball).preimage euc2ProdToEuc4CLE_A8.symm.continuous
      have hz_Ui : euc2ProdToEuc4 (u, w) ∈ U_i := by simpa [U_i] using And.intro hui hw
      let G : Euc4 → M := fun x => (χ i).χ (H1 i (euc2ProdToEuc4 ((euc4ToEuc2Prod x).1 - a i, (euc4ToEuc2Prod x).2)))
      have hev : F_tilde =ᶠ[𝓝 (euc2ProdToEuc4 (u, w))] G :=
        Filter.eventually_of_mem (hUi_open.mem_nhds hz_Ui) fun x hx => by
          have hxe : x = euc2ProdToEuc4 ((euc4ToEuc2Prod x).1, (euc4ToEuc2Prod x).2) :=
            (euc2ProdToEuc4_euc4ToEuc2Prod x).symm
          conv_lhs => rw [hxe]
          exact hFt_eq1 i _ _ hx.1
      have hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G U_i := by
        let sh : Euc4 → Euc4 := fun x => euc2ProdToEuc4 ((euc4ToEuc2Prod x).1 - a i, (euc4ToEuc2Prod x).2)
        have hsh_cd : ContDiff ℝ ∞ sh :=
          euc2ProdToEuc4CLE_A8.contDiff.comp
            (((contDiff_fst.comp euc2ProdToEuc4CLE_A8.symm.contDiff).sub contDiff_const).prodMk
              (contDiff_snd.comp euc2ProdToEuc4CLE_A8.symm.contDiff))
        have hH1_sh : ContDiffOn ℝ ∞ (fun x => H1 i (sh x)) U_i :=
          (hH1_cd i).comp hsh_cd.contDiffOn fun x hx =>
            ⟨((euc4ToEuc2Prod x).1 - a i, (euc4ToEuc2Prod x).2),
              ⟨by simpa [mem_ball, dist_eq_norm] using hx.1, ball_subset_ball (hε_le1 i) hx.2⟩, rfl⟩
        exact (χ i).contMDiffOn_χ.comp hH1_sh.contMDiffOn fun x hx =>
          hH1_box i _ (by simpa [mem_ball, dist_eq_norm] using hx.1) _ (ball_subset_ball (hε_le1 i) hx.2)
      exact ((hG_cd.contMDiffAt (hUi_open.mem_nhds hz_Ui)).congr_of_eventuallyEq hev).contMDiffWithinAt
    · by_cases h2 : ∃ i : Fin k, u ∈ ball (b i) (r0_2 i)
      · obtain ⟨i, hui⟩ := h2
        let U_i : Set Euc4 := euc2ProdToEuc4CLE_A8.symm ⁻¹' (ball (b i) (r0_2 i) ×ˢ ball (0 : Euc2) ε_tilde)
        have hUi_open : IsOpen U_i := (isOpen_ball.prod isOpen_ball).preimage euc2ProdToEuc4CLE_A8.symm.continuous
        have hz_Ui : euc2ProdToEuc4 (u, w) ∈ U_i := by simpa [U_i] using And.intro hui hw
        let G : Euc4 → M := fun x =>
          (χ i).χ (euc4SwapCLE_A8 (H2 i (euc2ProdToEuc4 ((euc4ToEuc2Prod x).1 - b i, (euc4ToEuc2Prod x).2))))
        have hev : F_tilde =ᶠ[𝓝 (euc2ProdToEuc4 (u, w))] G :=
          Filter.eventually_of_mem (hUi_open.mem_nhds hz_Ui) fun x hx => by
            have hxe : x = euc2ProdToEuc4 ((euc4ToEuc2Prod x).1, (euc4ToEuc2Prod x).2) :=
              (euc2ProdToEuc4_euc4ToEuc2Prod x).symm
            conv_lhs => rw [hxe]
            exact hFt_eq2 i _ _ hx.1
        have hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G U_i := by
          let sh : Euc4 → Euc4 := fun x => euc2ProdToEuc4 ((euc4ToEuc2Prod x).1 - b i, (euc4ToEuc2Prod x).2)
          have hsh_cd : ContDiff ℝ ∞ sh :=
            euc2ProdToEuc4CLE_A8.contDiff.comp
              (((contDiff_fst.comp euc2ProdToEuc4CLE_A8.symm.contDiff).sub contDiff_const).prodMk
                (contDiff_snd.comp euc2ProdToEuc4CLE_A8.symm.contDiff))
          have hH2_sh : ContDiffOn ℝ ∞ (fun x => euc4SwapCLE_A8 (H2 i (sh x))) U_i :=
            euc4SwapCLE_A8.contDiff.comp_contDiffOn
              ((hH2_cd i).comp hsh_cd.contDiffOn fun x hx =>
                ⟨((euc4ToEuc2Prod x).1 - b i, (euc4ToEuc2Prod x).2),
                  ⟨by simpa [mem_ball, dist_eq_norm] using hx.1, ball_subset_ball (hε_le2 i) hx.2⟩, rfl⟩)
          exact (χ i).contMDiffOn_χ.comp hH2_sh.contMDiffOn fun x hx =>
            hH2_box i _ (by simpa [mem_ball, dist_eq_norm] using hx.1) _ (ball_subset_ball (hε_le2 i) hx.2)
        exact ((hG_cd.contMDiffAt (hUi_open.mem_nhds hz_Ui)).congr_of_eventuallyEq hev).contMDiffWithinAt
      · -- `u` is outside every `ball (a i) (r0_1 i)` and `ball (b i) (r0_2 i)`, hence strictly past `7/8 * r1`!
        let U_out : Set Euc4 := euc2ProdToEuc4CLE_A8.symm ⁻¹'
          ({v : Euc2 | ∀ i : Fin k, 7 * r1_1 i / 8 < ‖v - a i‖ ∧ 7 * r1_2 i / 8 < ‖v - b i‖} ×ˢ
            ball (0 : Euc2) ε_tilde)
        have hU_out_open : IsOpen U_out := by
          have h1o : IsOpen {v : Euc2 | ∀ i : Fin k, 7 * r1_1 i / 8 < ‖v - a i‖ ∧ 7 * r1_2 i / 8 < ‖v - b i‖} := by
            have heq : {v : Euc2 | ∀ i : Fin k, 7 * r1_1 i / 8 < ‖v - a i‖ ∧ 7 * r1_2 i / 8 < ‖v - b i‖} =
                ⋂ i : Fin k, ({v | 7 * r1_1 i / 8 < ‖v - a i‖} ∩ {v | 7 * r1_2 i / 8 < ‖v - b i‖}) := by
              ext v; simp
            rw [heq]
            refine isOpen_iInter_of_finite fun i =>
              (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
                (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
          exact (h1o.prod isOpen_ball).preimage euc2ProdToEuc4CLE_A8.symm.continuous
        have hz_out : euc2ProdToEuc4 (u, w) ∈ U_out := by
          simp only [U_out, mem_preimage, mem_prod, euc2ProdToEuc4CLE_A8_symm_apply,
            euc4ToEuc2Prod_euc2ProdToEuc4, mem_ofPred_eq]
          refine ⟨fun i => ⟨?_, ?_⟩, hw⟩
          · have hge : r0_1 i ≤ ‖u - a i‖ := by
              by_contra hlt; push Not at hlt; exact h1 ⟨i, by simpa [mem_ball, dist_eq_norm] using hlt⟩
            linarith [hr1_1_lt i, hr1_1_pos i]
          · have hge : r0_2 i ≤ ‖u - b i‖ := by
              by_contra hlt; push Not at hlt; exact h2 ⟨i, by simpa [mem_ball, dist_eq_norm] using hlt⟩
            linarith [hr1_2_lt i, hr1_2_pos i]
        have hev : F_tilde =ᶠ[𝓝 (euc2ProdToEuc4 (u, w))] F :=
          Filter.eventually_of_mem (hU_out_open.mem_nhds hz_out) fun x hx => by
            have hxe : x = euc2ProdToEuc4 ((euc4ToEuc2Prod x).1, (euc4ToEuc2Prod x).2) :=
              (euc2ProdToEuc4_euc4ToEuc2Prod x).symm
            conv_lhs => rw [hxe]
            conv_rhs => rw [hxe]
            exact hFt_eq_out _ _ hx.2 fun i => ⟨(hx.1 i).1.le, (hx.1 i).2.le⟩
        exact (hF.contMDiffAt.congr_of_eventuallyEq hev).contMDiffWithinAt
  -- Assemble the `SelfPlumbedMap4D` witness:
  refine ⟨{
    δ₀ := 1 / 2
    hδ₀ := by norm_num
    ε_tilde := ε_tilde
    hε_tilde := hε_tilde_pos
    r_std := r_std
    hr_std := hr_std_pos
    η := η
    hη0 := hη0
    hη1 := by linarith
    F_tilde := F_tilde
    χ := χ
    hr_std_lt_χ := fun i => lt_of_le_of_lt (hr_std_le1 i) (by linarith [hr1_1_lt i, hr0_1_dom i, hr1_1_pos i])
    hr_std_in := fun i => ⟨by linarith [(hsep_in i).1], by linarith [(hsep_in i).2]⟩
    ha_sep := fun i j hij => by linarith [hsep_a hij]
    hb_sep := fun i j hij => by linarith [hsep_b hij]
    hab_sep := fun i j => by linarith [hsep_ab i j]
    contMDiffOn_tilde := hFt_cd
    core_eq := fun u _ => by
      dsimp only [F_tilde]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      split_ifs with h1 h2
      · let i := h1.choose
        have hui : u - a i ∈ ball (0 : Euc2) (r0_1 i) := by
          rw [mem_ball_zero_iff]; simpa [i, mem_ball, dist_eq_norm] using h1.choose_spec
        rw [hH1_core i _ hui, (χ i).sheet1 _ (ball_subset_ball (hr0_1_dom i).le hui), add_sub_cancel]
      · let i := h2.choose
        have hui : u - b i ∈ ball (0 : Euc2) (r0_2 i) := by
          rw [mem_ball_zero_iff]; simpa [i, mem_ball, dist_eq_norm] using h2.choose_spec
        rw [hH2_core i _ hui, euc4SwapCLE_A8_prod,
          (χ i).sheet2 _ (ball_subset_ball (hr0_2_dom i).le hui), add_sub_cancel]
      · rfl
    outer_eq := fun u _ hu_out w hw => by
      refine hFt_eq_out u w hw fun i => ⟨?_, ?_⟩
      · have h1 : ‖u - a i‖ ≥ ‖u‖ - ‖a i‖ := by linarith [norm_sub_norm_le u (a i)]
        have h2 : 7 * r1_1 i / 8 < r_sep := by linarith [hr1_1_lt i, hr0_1_sep i, hr1_1_pos i]
        linarith [(hsep_in i).1]
      · have h1 : ‖u - b i‖ ≥ ‖u‖ - ‖b i‖ := by linarith [norm_sub_norm_le u (b i)]
        have h2 : 7 * r1_2 i / 8 < r_sep := by linarith [hr1_2_lt i, hr0_2_sep i, hr1_2_pos i]
        linarith [(hsep_in i).2]
    bij_fderiv := fun u huD => by
      -- On each of the 3 open regions, `F_tilde` matches either `χ ∘ H1`, `χ ∘ swap ∘ H2`, or `F`:
      have hcore_u : F_tilde (euc2ProdToEuc4 (u, 0)) = F (euc2ProdToEuc4 (u, 0)) := by
        dsimp only [F_tilde]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        split_ifs with h1 h2
        · let i := h1.choose
          have hui : u - a i ∈ ball (0 : Euc2) (r0_1 i) := by
            rw [mem_ball_zero_iff]; simpa [i, mem_ball, dist_eq_norm] using h1.choose_spec
          rw [hH1_core i _ hui, (χ i).sheet1 _ (ball_subset_ball (hr0_1_dom i).le hui), add_sub_cancel]
        · let i := h2.choose
          have hui : u - b i ∈ ball (0 : Euc2) (r0_2 i) := by
            rw [mem_ball_zero_iff]; simpa [i, mem_ball, dist_eq_norm] using h2.choose_spec
          rw [hH2_core i _ hui, euc4SwapCLE_A8_prod,
            (χ i).sheet2 _ (ball_subset_ball (hr0_2_dom i).le hui), add_sub_cancel]
        · rfl
      rw [hcore_u]
      let p := F (euc2ProdToEuc4 (u, 0))
      let e := chartAt Euc4 p
      by_cases h1 : ∃ i : Fin k, u ∈ ball (a i) (r0_1 i)
      · obtain ⟨i, hui⟩ := h1
        have hsub : u - a i ∈ ball (0 : Euc2) (r0_1 i) := by simpa [mem_ball, dist_eq_norm] using hui
        let U_i : Set Euc4 := euc2ProdToEuc4CLE_A8.symm ⁻¹' (ball (a i) (r0_1 i) ×ˢ ball (0 : Euc2) ε_tilde)
        have hUi_open : IsOpen U_i := (isOpen_ball.prod isOpen_ball).preimage euc2ProdToEuc4CLE_A8.symm.continuous
        have hz_Ui : euc2ProdToEuc4 (u, 0) ∈ U_i := by
          simpa only [U_i, mem_preimage, mem_prod, euc2ProdToEuc4CLE_A8_symm_apply,
            euc4ToEuc2Prod_euc2ProdToEuc4] using And.intro hui (mem_ball_self hε_tilde_pos)
        let sh : Euc4 → Euc4 := fun x => x - euc2ProdToEuc4 (a i, 0)
        have hsh_eq : ∀ x, sh x = euc2ProdToEuc4 ((euc4ToEuc2Prod x).1 - a i, (euc4ToEuc2Prod x).2) := fun x => by
          apply PiLp.ext; intro j; fin_cases j <;> simp [sh, euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4, mkEuc2]
        have hev : (e ∘ F_tilde) =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))] (fun x => (e ∘ (χ i).χ) (H1 i (sh x))) :=
          Filter.eventually_of_mem (hUi_open.mem_nhds hz_Ui) fun x hx => by
            have hxe : x = euc2ProdToEuc4 ((euc4ToEuc2Prod x).1, (euc4ToEuc2Prod x).2) :=
              (euc2ProdToEuc4_euc4ToEuc2Prod x).symm
            change e (F_tilde x) = e ((χ i).χ (H1 i (sh x)))
            rw [hsh_eq x]
            exact congrArg e (by conv_lhs => rw [hxe]; exact hFt_eq1 i _ _ hx.1)
        rw [hev.fderiv_eq]
        -- `fderiv (e ∘ χ_i)` at `(u - a i, 0)` is bijective (inverse of `χ_i⁻¹ ∘ e⁻¹`)!
        have hbox_open : IsOpen (euc2ProdToEuc4 '' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom)) := by
          have heq : euc2ProdToEuc4 '' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom) =
              euc2ProdToEuc4CLE_A8.symm ⁻¹' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom) := by
            ext x; constructor
            · rintro ⟨q, hq, rfl⟩; simpa using hq
            · intro hx; exact ⟨euc4ToEuc2Prod x, hx, euc2ProdToEuc4_euc4ToEuc2Prod x⟩
          rw [heq]; exact (isOpen_ball.prod isOpen_ball).preimage euc2ProdToEuc4CLE_A8.symm.continuous
        have hmem_box : euc2ProdToEuc4 (u - a i, 0) ∈
            euc2ProdToEuc4 '' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom) :=
          ⟨(u - a i, 0), ⟨ball_subset_ball (hr0_1_dom i).le hsub, mem_ball_self (χ i).hr_dom⟩, rfl⟩
        have hχp : (χ i).χ (euc2ProdToEuc4 (u - a i, 0)) = p := by
          rw [(χ i).sheet1 _ (ball_subset_ball (hr0_1_dom i).le hsub), add_sub_cancel]
        have hp_V : p ∈ (χ i).V := hχp ▸ (χ i).mapsTo_χ hmem_box
        have heχ_cd : ContDiffAt ℝ ∞ (e ∘ (χ i).χ) (euc2ProdToEuc4 (u - a i, 0)) :=
          contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p)).contMDiffAt
              (e.open_source.mem_nhds (hχp ▸ mem_chart_source Euc4 p))).comp _
              ((χ i).contMDiffOn_χ.contMDiffAt (hbox_open.mem_nhds hmem_box)))
        have hχ_inv_cd : ContDiffAt ℝ ∞ ((χ i).χ_inv ∘ e.symm) (e p) := by
          have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (χ i).χ_inv (e.symm (e p)) := by
            rw [e.left_inv (mem_chart_source Euc4 p)]
            exact (χ i).contMDiffOn_inv.contMDiffAt ((χ i).isOpen_V.mem_nhds hp_V)
          have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm (e p) :=
            (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := p)).contMDiffAt
              (e.open_target.mem_nhds (e.map_source (mem_chart_source Euc4 p)))
          exact contMDiffAt_iff_contDiffAt.mp (h1.comp (e p) h2)
        have hχ_bij : Function.Bijective (fderiv ℝ (e ∘ (χ i).χ) (euc2ProdToEuc4 (u - a i, 0))) := by
          have hev_id : (((χ i).χ_inv ∘ e.symm) ∘ (e ∘ (χ i).χ)) =ᶠ[𝓝 (euc2ProdToEuc4 (u - a i, 0))] id := by
            have hopen_sub : IsOpen ((euc2ProdToEuc4 '' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom)) ∩
                (χ i).χ ⁻¹' e.source) :=
              (χ i).contMDiffOn_χ.continuousOn.isOpen_inter_preimage hbox_open e.open_source
            have hmem_sub : euc2ProdToEuc4 (u - a i, 0) ∈
                (euc2ProdToEuc4 '' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom)) ∩
                  (χ i).χ ⁻¹' e.source :=
              ⟨hmem_box, by change (χ i).χ (euc2ProdToEuc4 (u - a i, 0)) ∈ e.source; rw [hχp]; exact mem_chart_source Euc4 p⟩
            refine Filter.eventually_of_mem (hopen_sub.mem_nhds hmem_sub) fun y hy => ?_
            change (χ i).χ_inv (e.symm (e ((χ i).χ y))) = y
            rw [e.left_inv hy.2, (χ i).left_inv y hy.1]
          have hfd_inv : HasFDerivAt ((χ i).χ_inv ∘ e.symm)
              (fderiv ℝ ((χ i).χ_inv ∘ e.symm) (e ((χ i).χ (euc2ProdToEuc4 (u - a i, 0)))))
              (e ((χ i).χ (euc2ProdToEuc4 (u - a i, 0)))) := by
            rw [hχp]; exact (hχ_inv_cd.differentiableAt (by simp)).hasFDerivAt
          have hcomp := hfd_inv.comp (euc2ProdToEuc4 (u - a i, 0))
            (heχ_cd.differentiableAt (by simp)).hasFDerivAt
          have hid : (fderiv ℝ ((χ i).χ_inv ∘ e.symm) (e p)).comp
              (fderiv ℝ (e ∘ (χ i).χ) (euc2ProdToEuc4 (u - a i, 0))) = ContinuousLinearMap.id ℝ Euc4 := by
            have h1 := hcomp.fderiv
            rw [hev_id.fderiv_eq, fderiv_id] at h1
            simpa [hχp] using h1.symm
          have hdet := congrArg (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) hid
          rw [show (ContinuousLinearMap.id ℝ Euc4).toLinearMap = LinearMap.id from rfl, LinearMap.det_id] at hdet
          change LinearMap.det ((fderiv ℝ ((χ i).χ_inv ∘ e.symm) (e p)).toLinearMap.comp
            (fderiv ℝ (e ∘ (χ i).χ) (euc2ProdToEuc4 (u - a i, 0))).toLinearMap) = 1 at hdet
          rw [LinearMap.det_comp] at hdet
          exact (bijective_iff_det_ne_zero_A8 _).mpr (right_ne_zero_of_mul_eq_one hdet)
        have hH1_diff : DifferentiableAt ℝ (H1 i) (euc2ProdToEuc4 (u - a i, 0)) := by
          have hdom_o : IsOpen (euc2ProdToEuc4 '' (ball (0 : Euc2) (r0_1 i) ×ˢ ball (0 : Euc2) (ε1_1 i))) := by
            have heq : euc2ProdToEuc4 '' (ball (0 : Euc2) (r0_1 i) ×ˢ ball (0 : Euc2) (ε1_1 i)) =
                euc2ProdToEuc4CLE_A8.symm ⁻¹' (ball (0 : Euc2) (r0_1 i) ×ˢ ball (0 : Euc2) (ε1_1 i)) := by
              ext x; constructor
              · rintro ⟨q, hq, rfl⟩; simpa using hq
              · intro hx; exact ⟨euc4ToEuc2Prod x, hx, euc2ProdToEuc4_euc4ToEuc2Prod x⟩
            rw [heq]; exact (isOpen_ball.prod isOpen_ball).preimage euc2ProdToEuc4CLE_A8.symm.continuous
          exact ((hH1_cd i).contDiffAt (hdom_o.mem_nhds
            ⟨(u - a i, 0), ⟨hsub, mem_ball_self (hε1_1_pos i)⟩, rfl⟩)).differentiableAt (by simp)
        have hsh_pt : sh (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u - a i, 0) := by
          rw [hsh_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
        have hsh_fd : HasFDerivAt sh (ContinuousLinearMap.id ℝ Euc4) (euc2ProdToEuc4 (u, 0)) :=
          (hasFDerivAt_id _).sub_const _
        have hH1_sh_fd : HasFDerivAt (fun x => H1 i (sh x))
            ((fderiv ℝ (H1 i) (euc2ProdToEuc4 (u - a i, 0))).comp (ContinuousLinearMap.id ℝ Euc4))
            (euc2ProdToEuc4 (u, 0)) :=
          (show HasFDerivAt (H1 i) (fderiv ℝ (H1 i) (euc2ProdToEuc4 (u - a i, 0))) (sh (euc2ProdToEuc4 (u, 0))) by
            rw [hsh_pt]; exact hH1_diff.hasFDerivAt).comp (euc2ProdToEuc4 (u, 0)) hsh_fd
        have heχ_at_val : HasFDerivAt (e ∘ (χ i).χ)
            (fderiv ℝ (e ∘ (χ i).χ) (euc2ProdToEuc4 (u - a i, 0)))
            (H1 i (sh (euc2ProdToEuc4 (u, 0)))) := by
          rw [hsh_pt, hH1_core i _ hsub]
          exact (heχ_cd.differentiableAt (by simp)).hasFDerivAt
        have hcomp_all := heχ_at_val.comp (euc2ProdToEuc4 (u, 0)) hH1_sh_fd
        have hfd_eq : fderiv ℝ (fun x => (e ∘ (χ i).χ) (H1 i (sh x))) (euc2ProdToEuc4 (u, 0)) =
            (fderiv ℝ (e ∘ (χ i).χ) (euc2ProdToEuc4 (u - a i, 0))).comp
              (fderiv ℝ (H1 i) (euc2ProdToEuc4 (u - a i, 0))) := by
          change fderiv ℝ ((e ∘ (χ i).χ) ∘ fun x => H1 i (sh x)) (euc2ProdToEuc4 (u, 0)) = _
          rw [hcomp_all.fderiv, ContinuousLinearMap.comp_id]
        rw [hfd_eq]
        exact hχ_bij.comp (hH1_bij i _ hsub)
      · by_cases h2 : ∃ i : Fin k, u ∈ ball (b i) (r0_2 i)
        · obtain ⟨i, hui⟩ := h2
          have hsub : u - b i ∈ ball (0 : Euc2) (r0_2 i) := by simpa [mem_ball, dist_eq_norm] using hui
          let U_i : Set Euc4 := euc2ProdToEuc4CLE_A8.symm ⁻¹' (ball (b i) (r0_2 i) ×ˢ ball (0 : Euc2) ε_tilde)
          have hUi_open : IsOpen U_i := (isOpen_ball.prod isOpen_ball).preimage euc2ProdToEuc4CLE_A8.symm.continuous
          have hz_Ui : euc2ProdToEuc4 (u, 0) ∈ U_i := by
            simpa only [U_i, mem_preimage, mem_prod, euc2ProdToEuc4CLE_A8_symm_apply,
              euc4ToEuc2Prod_euc2ProdToEuc4] using And.intro hui (mem_ball_self hε_tilde_pos)
          let sh : Euc4 → Euc4 := fun x => x - euc2ProdToEuc4 (b i, 0)
          have hsh_eq : ∀ x, sh x = euc2ProdToEuc4 ((euc4ToEuc2Prod x).1 - b i, (euc4ToEuc2Prod x).2) := fun x => by
            apply PiLp.ext; intro j; fin_cases j <;> simp [sh, euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4, mkEuc2]
          have hev : (e ∘ F_tilde) =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))]
              (fun x => (e ∘ (χ i).χ) (euc4SwapCLE_A8 (H2 i (sh x)))) :=
            Filter.eventually_of_mem (hUi_open.mem_nhds hz_Ui) fun x hx => by
              have hxe : x = euc2ProdToEuc4 ((euc4ToEuc2Prod x).1, (euc4ToEuc2Prod x).2) :=
                (euc2ProdToEuc4_euc4ToEuc2Prod x).symm
              change e (F_tilde x) = e ((χ i).χ (euc4SwapCLE_A8 (H2 i (sh x))))
              rw [hsh_eq x]
              exact congrArg e (by conv_lhs => rw [hxe]; exact hFt_eq2 i _ _ hx.1)
          rw [hev.fderiv_eq]
          have hbox_open : IsOpen (euc2ProdToEuc4 '' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom)) := by
            have heq : euc2ProdToEuc4 '' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom) =
                euc2ProdToEuc4CLE_A8.symm ⁻¹' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom) := by
              ext x; constructor
              · rintro ⟨q, hq, rfl⟩; simpa using hq
              · intro hx; exact ⟨euc4ToEuc2Prod x, hx, euc2ProdToEuc4_euc4ToEuc2Prod x⟩
            rw [heq]; exact (isOpen_ball.prod isOpen_ball).preimage euc2ProdToEuc4CLE_A8.symm.continuous
          have hmem_box : euc2ProdToEuc4 (0, u - b i) ∈
              euc2ProdToEuc4 '' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom) :=
            ⟨(0, u - b i), ⟨mem_ball_self (χ i).hr_dom, ball_subset_ball (hr0_2_dom i).le hsub⟩, rfl⟩
          have hχp : (χ i).χ (euc2ProdToEuc4 (0, u - b i)) = p := by
            rw [(χ i).sheet2 _ (ball_subset_ball (hr0_2_dom i).le hsub), add_sub_cancel]
          have hp_V : p ∈ (χ i).V := hχp ▸ (χ i).mapsTo_χ hmem_box
          have heχ_cd : ContDiffAt ℝ ∞ (e ∘ (χ i).χ) (euc2ProdToEuc4 (0, u - b i)) :=
            contMDiffAt_iff_contDiffAt.mp
              (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p)).contMDiffAt
                (e.open_source.mem_nhds (hχp ▸ mem_chart_source Euc4 p))).comp _
                ((χ i).contMDiffOn_χ.contMDiffAt (hbox_open.mem_nhds hmem_box)))
          have hχ_inv_cd : ContDiffAt ℝ ∞ ((χ i).χ_inv ∘ e.symm) (e p) := by
            have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (χ i).χ_inv (e.symm (e p)) := by
              rw [e.left_inv (mem_chart_source Euc4 p)]
              exact (χ i).contMDiffOn_inv.contMDiffAt ((χ i).isOpen_V.mem_nhds hp_V)
            have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm (e p) :=
              (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := p)).contMDiffAt
                (e.open_target.mem_nhds (e.map_source (mem_chart_source Euc4 p)))
            exact contMDiffAt_iff_contDiffAt.mp (h1.comp (e p) h2)
          have hχ_bij : Function.Bijective (fderiv ℝ (e ∘ (χ i).χ) (euc2ProdToEuc4 (0, u - b i))) := by
            have hev_id : (((χ i).χ_inv ∘ e.symm) ∘ (e ∘ (χ i).χ)) =ᶠ[𝓝 (euc2ProdToEuc4 (0, u - b i))] id := by
              have hopen_sub : IsOpen ((euc2ProdToEuc4 '' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom)) ∩
                  (χ i).χ ⁻¹' e.source) :=
                (χ i).contMDiffOn_χ.continuousOn.isOpen_inter_preimage hbox_open e.open_source
              have hmem_sub : euc2ProdToEuc4 (0, u - b i) ∈
                  (euc2ProdToEuc4 '' (ball (0 : Euc2) (χ i).r_dom ×ˢ ball (0 : Euc2) (χ i).r_dom)) ∩
                    (χ i).χ ⁻¹' e.source :=
                ⟨hmem_box, by change (χ i).χ (euc2ProdToEuc4 (0, u - b i)) ∈ e.source; rw [hχp]; exact mem_chart_source Euc4 p⟩
              refine Filter.eventually_of_mem (hopen_sub.mem_nhds hmem_sub) fun y hy => ?_
              change (χ i).χ_inv (e.symm (e ((χ i).χ y))) = y
              rw [e.left_inv hy.2, (χ i).left_inv y hy.1]
            have hfd_inv : HasFDerivAt ((χ i).χ_inv ∘ e.symm)
                (fderiv ℝ ((χ i).χ_inv ∘ e.symm) (e ((χ i).χ (euc2ProdToEuc4 (0, u - b i)))))
                (e ((χ i).χ (euc2ProdToEuc4 (0, u - b i)))) := by
              rw [hχp]; exact (hχ_inv_cd.differentiableAt (by simp)).hasFDerivAt
            have hcomp := hfd_inv.comp (euc2ProdToEuc4 (0, u - b i))
              (heχ_cd.differentiableAt (by simp)).hasFDerivAt
            have hid : (fderiv ℝ ((χ i).χ_inv ∘ e.symm) (e p)).comp
                (fderiv ℝ (e ∘ (χ i).χ) (euc2ProdToEuc4 (0, u - b i))) = ContinuousLinearMap.id ℝ Euc4 := by
              have h1 := hcomp.fderiv
              rw [hev_id.fderiv_eq, fderiv_id] at h1
              simpa [hχp] using h1.symm
            have hdet := congrArg (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) hid
            rw [show (ContinuousLinearMap.id ℝ Euc4).toLinearMap = LinearMap.id from rfl, LinearMap.det_id] at hdet
            change LinearMap.det ((fderiv ℝ ((χ i).χ_inv ∘ e.symm) (e p)).toLinearMap.comp
              (fderiv ℝ (e ∘ (χ i).χ) (euc2ProdToEuc4 (0, u - b i))).toLinearMap) = 1 at hdet
            rw [LinearMap.det_comp] at hdet
            exact (bijective_iff_det_ne_zero_A8 _).mpr (right_ne_zero_of_mul_eq_one hdet)
          have hH2_diff : DifferentiableAt ℝ (H2 i) (euc2ProdToEuc4 (u - b i, 0)) := by
            have hdom_o : IsOpen (euc2ProdToEuc4 '' (ball (0 : Euc2) (r0_2 i) ×ˢ ball (0 : Euc2) (ε1_2 i))) := by
              have heq : euc2ProdToEuc4 '' (ball (0 : Euc2) (r0_2 i) ×ˢ ball (0 : Euc2) (ε1_2 i)) =
                  euc2ProdToEuc4CLE_A8.symm ⁻¹' (ball (0 : Euc2) (r0_2 i) ×ˢ ball (0 : Euc2) (ε1_2 i)) := by
                ext x; constructor
                · rintro ⟨q, hq, rfl⟩; simpa using hq
                · intro hx; exact ⟨euc4ToEuc2Prod x, hx, euc2ProdToEuc4_euc4ToEuc2Prod x⟩
              rw [heq]; exact (isOpen_ball.prod isOpen_ball).preimage euc2ProdToEuc4CLE_A8.symm.continuous
            exact ((hH2_cd i).contDiffAt (hdom_o.mem_nhds
              ⟨(u - b i, 0), ⟨hsub, mem_ball_self (hε1_2_pos i)⟩, rfl⟩)).differentiableAt (by simp)
          have hsh_pt : sh (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u - b i, 0) := by
            rw [hsh_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
          have hsh_fd : HasFDerivAt sh (ContinuousLinearMap.id ℝ Euc4) (euc2ProdToEuc4 (u, 0)) :=
            (hasFDerivAt_id _).sub_const _
          have hH2_sh_fd : HasFDerivAt (fun x => H2 i (sh x))
              ((fderiv ℝ (H2 i) (euc2ProdToEuc4 (u - b i, 0))).comp (ContinuousLinearMap.id ℝ Euc4))
              (euc2ProdToEuc4 (u, 0)) :=
            (show HasFDerivAt (H2 i) (fderiv ℝ (H2 i) (euc2ProdToEuc4 (u - b i, 0))) (sh (euc2ProdToEuc4 (u, 0))) by
              rw [hsh_pt]; exact hH2_diff.hasFDerivAt).comp (euc2ProdToEuc4 (u, 0)) hsh_fd
          have hsw_H2_fd := euc4SwapCLE_A8.hasFDerivAt.comp (euc2ProdToEuc4 (u, 0)) hH2_sh_fd
          have hval : euc4SwapCLE_A8 (H2 i (sh (euc2ProdToEuc4 (u, 0)))) = euc2ProdToEuc4 (0, u - b i) := by
            rw [hsh_pt, hH2_core i _ hsub, euc4SwapCLE_A8_prod]
          have heχ_at_val : HasFDerivAt (e ∘ (χ i).χ)
              (fderiv ℝ (e ∘ (χ i).χ) (euc2ProdToEuc4 (0, u - b i)))
              (euc4SwapCLE_A8 (H2 i (sh (euc2ProdToEuc4 (u, 0))))) := by
            rw [hval]; exact (heχ_cd.differentiableAt (by simp)).hasFDerivAt
          have hcomp_all := heχ_at_val.comp (euc2ProdToEuc4 (u, 0)) hsw_H2_fd
          have hfd_eq : fderiv ℝ (fun x => (e ∘ (χ i).χ) (euc4SwapCLE_A8 (H2 i (sh x)))) (euc2ProdToEuc4 (u, 0)) =
              (fderiv ℝ (e ∘ (χ i).χ) (euc2ProdToEuc4 (0, u - b i))).comp
                (euc4SwapCLE_A8.toContinuousLinearMap.comp (fderiv ℝ (H2 i) (euc2ProdToEuc4 (u - b i, 0)))) := by
            change fderiv ℝ ((e ∘ (χ i).χ) ∘ ⇑euc4SwapCLE_A8 ∘ fun x => H2 i (sh x)) (euc2ProdToEuc4 (u, 0)) = _
            rw [hcomp_all.fderiv, ContinuousLinearMap.comp_id]
          rw [hfd_eq]
          exact hχ_bij.comp (euc4SwapCLE_A8.bijective.comp (hH2_bij i _ hsub))
        · -- Outside all `2k` balls: `F_tilde =ᶠ F`!
          let U_out : Set Euc4 := euc2ProdToEuc4CLE_A8.symm ⁻¹'
            ({v : Euc2 | ∀ i : Fin k, 7 * r1_1 i / 8 < ‖v - a i‖ ∧ 7 * r1_2 i / 8 < ‖v - b i‖} ×ˢ
              ball (0 : Euc2) ε_tilde)
          have hU_out_open : IsOpen U_out := by
            have h1o : IsOpen {v : Euc2 | ∀ i : Fin k, 7 * r1_1 i / 8 < ‖v - a i‖ ∧ 7 * r1_2 i / 8 < ‖v - b i‖} := by
              have heq : {v : Euc2 | ∀ i : Fin k, 7 * r1_1 i / 8 < ‖v - a i‖ ∧ 7 * r1_2 i / 8 < ‖v - b i‖} =
                  ⋂ i : Fin k, ({v | 7 * r1_1 i / 8 < ‖v - a i‖} ∩ {v | 7 * r1_2 i / 8 < ‖v - b i‖}) := by
                ext v; simp
              rw [heq]
              refine isOpen_iInter_of_finite fun i =>
                (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
                  (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
            exact (h1o.prod isOpen_ball).preimage euc2ProdToEuc4CLE_A8.symm.continuous
          have hz_out : euc2ProdToEuc4 (u, 0) ∈ U_out := by
            simp only [U_out, mem_preimage, mem_prod, euc2ProdToEuc4CLE_A8_symm_apply,
              euc4ToEuc2Prod_euc2ProdToEuc4, mem_ofPred_eq]
            refine ⟨fun i => ⟨?_, ?_⟩, mem_ball_self hε_tilde_pos⟩
            · have hge : r0_1 i ≤ ‖u - a i‖ := by
                by_contra hlt; push Not at hlt; exact h1 ⟨i, by simpa [mem_ball, dist_eq_norm] using hlt⟩
              linarith [hr1_1_lt i, hr1_1_pos i]
            · have hge : r0_2 i ≤ ‖u - b i‖ := by
                by_contra hlt; push Not at hlt; exact h2 ⟨i, by simpa [mem_ball, dist_eq_norm] using hlt⟩
              linarith [hr1_2_lt i, hr1_2_pos i]
          have hev : (e ∘ F_tilde) =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))] (e ∘ F) :=
            Filter.eventually_of_mem (hU_out_open.mem_nhds hz_out) fun x hx => by
              have hxe : x = euc2ProdToEuc4 ((euc4ToEuc2Prod x).1, (euc4ToEuc2Prod x).2) :=
                (euc2ProdToEuc4_euc4ToEuc2Prod x).symm
              change e (F_tilde x) = e (F x)
              exact congrArg e (by
                conv_lhs => rw [hxe]
                conv_rhs => rw [hxe]
                exact hFt_eq_out _ _ hx.2 fun i => ⟨(hx.1 i).1.le, (hx.1 i).2.le⟩)
          rw [hev.fderiv_eq]
          exact hF_reg u huD
    plumb1 := fun i u w hu hw _ => by
      have hu1 : ‖u‖ ≤ r1_1 i / 8 := hu.trans (hr_std_le1 i)
      have hu_ball : a i + u ∈ ball (a i) (r0_1 i) := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        linarith [hr1_1_lt i, hr1_1_pos i]
      rw [hFt_eq1 i (a i + u) w hu_ball, add_sub_cancel_left, hH1_in i u w hu1]
    plumb2 := fun i v w hv hw _ => by
      have hv1 : ‖v‖ ≤ r1_2 i / 8 := hv.trans (hr_std_le2 i)
      have hv_ball : b i + v ∈ ball (b i) (r0_2 i) := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        linarith [hr1_2_lt i, hr1_2_pos i]
      rw [hFt_eq2 i (b i + v) w hv_ball, add_sub_cancel_left, hH2_in i v w hv1, euc4SwapCLE_A8_prod]
  }⟩

/-! ## Section 4 — Clean Plumbing Tube & Gluing Two `SelfPlumbedMap4D`s -/

/-- By sequential compactness, any `SelfPlumbedMap4D` restricts to a thin open tube
`D = ball 0 (1 + δ) ×ˢ ball 0 ε` on which `F_tilde` is everywhere a local diffeomorphism and has
NO self-identifications outside the diagonal and the `k` standard double-point plumbing boxes. -/
theorem exists_clean_plumbing_tube_4D
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {orient : SmoothOrientation4D M} {F : Euc4 → M}
    {k : ℕ} {a b : Fin k → Euc2} {σ : Fin k → Bool}
    (S : SelfPlumbedMap4D orient F k a b σ)
    (hdp : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      F (euc2ProdToEuc4 (u, 0)) = F (euc2ProdToEuc4 (v, 0)) →
      ∃ i : Fin k, (u = a i ∧ v = b i) ∨ (u = b i ∧ v = a i))
    {r_cut : ℝ} (hr_cut : 0 < r_cut) (_hr_cut_le : r_cut ≤ S.r_std) :
    ∃ (δ ε : ℝ), 0 < δ ∧ δ < S.δ₀ ∧ 0 < ε ∧ ε < S.ε_tilde ∧ ε < r_cut ∧
      (∀ i, ε < (S.χ i).r_dom) ∧
      (∀ p ∈ euc2ProdToEuc4 '' (ball (0 : Euc2) (1 + δ) ×ˢ ball (0 : Euc2) ε),
        Function.Bijective (fderiv ℝ (chartAt Euc4 (S.F_tilde p) ∘ S.F_tilde) p)) ∧
      (∀ p ∈ euc2ProdToEuc4 '' (ball (0 : Euc2) (1 + δ) ×ˢ ball (0 : Euc2) ε),
        ∀ q ∈ euc2ProdToEuc4 '' (ball (0 : Euc2) (1 + δ) ×ˢ ball (0 : Euc2) ε),
        S.F_tilde p = S.F_tilde q →
        p = q ∨ ∃ i : Fin k,
          (‖(euc4ToEuc2Prod p).1 - a i‖ < r_cut ∧ ‖(euc4ToEuc2Prod q).1 - b i‖ < r_cut) ∨
          (‖(euc4ToEuc2Prod p).1 - b i‖ < r_cut ∧ ‖(euc4ToEuc2Prod q).1 - a i‖ < r_cut)) := by
  classical
  let D_big : Set Euc4 := euc2ProdToEuc4 '' (ball (0 : Euc2) (1 + S.δ₀) ×ˢ ball (0 : Euc2) S.ε_tilde)
  have hD_big_open : IsOpen D_big := by
    have heq : D_big = euc2ProdToEuc4CLE_A8.symm ⁻¹' (ball (0 : Euc2) (1 + S.δ₀) ×ˢ ball (0 : Euc2) S.ε_tilde) := by
      ext x; constructor
      · rintro ⟨p, hp, rfl⟩; simpa using hp
      · intro hx; exact ⟨euc4ToEuc2Prod x, hx, euc2ProdToEuc4_euc4ToEuc2Prod x⟩
    rw [heq]; exact (isOpen_ball.prod isOpen_ball).preimage euc2ProdToEuc4CLE_A8.symm.continuous
  -- Helper: bijectivity of chart derivative at `z` is open in `D_big`!
  have hbij_open : ∀ u ∈ ClosedD2, ∃ ρ > 0,
      ball (euc2ProdToEuc4 (u, 0)) ρ ⊆ D_big ∧
      ∀ z ∈ ball (euc2ProdToEuc4 (u, 0)) ρ,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (S.F_tilde z) ∘ S.F_tilde) z) := by
    intro u hu
    let z₀ := euc2ProdToEuc4 (u, 0)
    have hz₀_big : z₀ ∈ D_big :=
      ⟨(u, 0), ⟨by rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.mp hu, S.hδ₀],
        mem_ball_self S.hε_tilde⟩, rfl⟩
    let p₀ := S.F_tilde z₀
    let e₀ := chartAt Euc4 p₀
    have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas p₀
    let U₀ : Set Euc4 := D_big ∩ S.F_tilde ⁻¹' e₀.source
    have hU₀_open : IsOpen U₀ :=
      S.contMDiffOn_tilde.continuousOn.isOpen_inter_preimage hD_big_open e₀.open_source
    have hz₀_U₀ : z₀ ∈ U₀ := ⟨hz₀_big, mem_chart_source Euc4 p₀⟩
    have he₀F_on : ContDiffOn ℝ ∞ (e₀ ∘ S.F_tilde) U₀ :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas he₀).comp (S.contMDiffOn_tilde.mono inter_subset_left)
          (fun _ hz => hz.2))
    have hdet_cont : ContinuousAt (fun z => LinearMap.det (fderiv ℝ (e₀ ∘ S.F_tilde) z).toLinearMap) z₀ :=
      (continuous_det_euc4_clm_A8.comp_continuousOn
        (he₀F_on.continuousOn_fderiv_of_isOpen hU₀_open (by simp))).continuousAt (hU₀_open.mem_nhds hz₀_U₀)
    have hdet_ne : LinearMap.det (fderiv ℝ (e₀ ∘ S.F_tilde) z₀).toLinearMap ≠ 0 :=
      (bijective_iff_det_ne_zero_A8 _).mp (S.bij_fderiv u hu)
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (hU₀_open.mem_nhds hz₀_U₀) (hdet_cont.eventually (isOpen_ne.mem_nhds hdet_ne)))
    refine ⟨ρ, hρ, fun z hz => (hball hz).1.1, fun z hz => ?_⟩
    have hzU₀ : z ∈ U₀ := (hball hz).1
    have hdet_z : LinearMap.det (fderiv ℝ (e₀ ∘ S.F_tilde) z).toLinearMap ≠ 0 := (hball hz).2
    -- Transfer bijectivity from fixed chart `e₀` to `chartAt Euc4 (S.F_tilde z)`:
    let ez := chartAt Euc4 (S.F_tilde z)
    have hez : ez ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas _
    have htr_cd : ContDiffAt ℝ ∞ (ez ∘ e₀.symm) (e₀ (S.F_tilde z)) := by
      have h1 := (contMDiffOn_symm_of_mem_maximalAtlas he₀).contMDiffAt
        (e₀.open_target.mem_nhds (e₀.map_source hzU₀.2))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ez (e₀.symm (e₀ (S.F_tilde z))) := by
        rw [e₀.left_inv hzU₀.2]
        exact (contMDiffOn_of_mem_maximalAtlas hez).contMDiffAt (ez.open_source.mem_nhds (mem_chart_source Euc4 _))
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)
    have htr_inv_cd : ContDiffAt ℝ ∞ (e₀ ∘ ez.symm) (ez (S.F_tilde z)) := by
      have h1 := (contMDiffOn_symm_of_mem_maximalAtlas hez).contMDiffAt
        (ez.open_target.mem_nhds (ez.map_source (mem_chart_source Euc4 _)))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₀ (ez.symm (ez (S.F_tilde z))) := by
        rw [ez.left_inv (mem_chart_source Euc4 _)]
        exact (contMDiffOn_of_mem_maximalAtlas he₀).contMDiffAt (e₀.open_source.mem_nhds hzU₀.2)
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)
    have hdet_tr_ne : LinearMap.det (fderiv ℝ (ez ∘ e₀.symm) (e₀ (S.F_tilde z))).toLinearMap ≠ 0 := by
      have hev_id : ((e₀ ∘ ez.symm) ∘ (ez ∘ e₀.symm)) =ᶠ[𝓝 (e₀ (S.F_tilde z))] id := by
        have ho := e₀.continuousOn_symm.isOpen_inter_preimage e₀.open_target (e₀.open_source.inter ez.open_source)
        have hm : e₀ (S.F_tilde z) ∈ e₀.target ∩ e₀.symm ⁻¹' (e₀.source ∩ ez.source) :=
          ⟨e₀.map_source hzU₀.2, by
            change e₀.symm (e₀ (S.F_tilde z)) ∈ e₀.source ∧ e₀.symm (e₀ (S.F_tilde z)) ∈ ez.source
            rw [e₀.left_inv hzU₀.2]
            exact ⟨hzU₀.2, mem_chart_source Euc4 _⟩⟩
        refine Filter.eventually_of_mem (ho.mem_nhds hm) fun y hy => ?_
        change e₀ (ez.symm (ez (e₀.symm y))) = y
        rw [ez.left_inv hy.2.2, e₀.right_inv hy.1]
      have hcomp := ((show ez (e₀.symm (e₀ (S.F_tilde z))) = ez (S.F_tilde z) by rw [e₀.left_inv hzU₀.2]) ▸
        (htr_inv_cd.differentiableAt (by simp)).hasFDerivAt).comp (e₀ (S.F_tilde z))
        (htr_cd.differentiableAt (by simp)).hasFDerivAt
      have hid : (fderiv ℝ (e₀ ∘ ez.symm) (ez (S.F_tilde z))).comp
          (fderiv ℝ (ez ∘ e₀.symm) (e₀ (S.F_tilde z))) = ContinuousLinearMap.id ℝ Euc4 := by
        have h1 := hcomp.fderiv
        rw [hev_id.fderiv_eq, fderiv_id] at h1
        simpa [e₀.left_inv hzU₀.2] using h1.symm
      have hdet := congrArg (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) hid
      rw [show (ContinuousLinearMap.id ℝ Euc4).toLinearMap = LinearMap.id from rfl, LinearMap.det_id] at hdet
      change LinearMap.det ((fderiv ℝ (e₀ ∘ ez.symm) (ez (S.F_tilde z))).toLinearMap.comp
        (fderiv ℝ (ez ∘ e₀.symm) (e₀ (S.F_tilde z))).toLinearMap) = 1 at hdet
      rw [LinearMap.det_comp] at hdet
      exact right_ne_zero_of_mul_eq_one hdet
    have hev_z : ((ez ∘ e₀.symm) ∘ (e₀ ∘ S.F_tilde)) =ᶠ[𝓝 z] (ez ∘ S.F_tilde) :=
      Filter.eventually_of_mem (hU₀_open.mem_nhds hzU₀) fun q hq => by
        change ez (e₀.symm (e₀ (S.F_tilde q))) = ez (S.F_tilde q); rw [e₀.left_inv hq.2]
    have hcomp_z := (htr_cd.differentiableAt (by simp)).hasFDerivAt.comp z
      ((he₀F_on.contDiffAt (hU₀_open.mem_nhds hzU₀)).differentiableAt (by simp)).hasFDerivAt
    have hfd_z : fderiv ℝ (ez ∘ S.F_tilde) z =
        (fderiv ℝ (ez ∘ e₀.symm) (e₀ (S.F_tilde z))).comp (fderiv ℝ (e₀ ∘ S.F_tilde) z) := by
      rw [← hev_z.fderiv_eq, hcomp_z.fderiv]
    rw [bijective_iff_det_ne_zero_A8, hfd_z]
    change LinearMap.det ((fderiv ℝ (ez ∘ e₀.symm) (e₀ (S.F_tilde z))).toLinearMap.comp
      (fderiv ℝ (e₀ ∘ S.F_tilde) z).toLinearMap) ≠ 0
    rw [LinearMap.det_comp]
    exact mul_ne_zero hdet_tr_ne hdet_z
  -- Uniform top bounds `δ_top, ε_top` for sequential compactness:
  let ε_χ : ℝ := if hk : k = 0 then 1 else
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩) (fun i => (S.χ i).r_dom)
  have hε_χ_pos : 0 < ε_χ := by
    dsimp only [ε_χ]; split_ifs with hk
    · norm_num
    · rw [Finset.lt_inf'_iff]; intro i _; exact (S.χ i).hr_dom
  have hε_χ_le : ∀ i, ε_χ ≤ (S.χ i).r_dom := fun i => by
    have hk : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    dsimp only [ε_χ]; rw [dite_eq_right_of_eq_false (eq_false hk)]; exact Finset.inf'_le _ (Finset.mem_univ i)
  let δ_top : ℝ := S.δ₀ / 2
  let ε_top : ℝ := min (S.ε_tilde / 2) (min (r_cut / 2) (ε_χ / 2))
  have hδ_top : 0 < δ_top := half_pos S.hδ₀
  have hε_top : 0 < ε_top := lt_min (half_pos S.hε_tilde) (lt_min (half_pos hr_cut) (half_pos hε_χ_pos))
  -- Step 1: Compactness of `ClosedD2 × {0}` gives `n_bij` where `fderiv` is bijective on `B n_bij`:
  let B : ℕ → Set Euc4 := fun n =>
    euc2ProdToEuc4 '' (closedBall (0 : Euc2) (1 + δ_top / (n + 1 : ℝ)) ×ˢ
      closedBall (0 : Euc2) (ε_top / (n + 1 : ℝ)))
  have hB_sub_big : ∀ n, B n ⊆ D_big := by
    rintro n x ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    refine ⟨(u, w), ⟨?_, ?_⟩, rfl⟩
    · rw [mem_ball_zero_iff]
      have h1 : ‖u‖ ≤ 1 + δ_top / (n + 1 : ℝ) := mem_closedBall_zero_iff.mp hu
      have h2 : δ_top / (n + 1 : ℝ) ≤ δ_top := div_le_self hδ_top.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      dsimp only [δ_top] at h2
      linarith [S.hδ₀]
    · rw [mem_ball_zero_iff]
      have h1 : ‖w‖ ≤ ε_top / (n + 1 : ℝ) := mem_closedBall_zero_iff.mp hw
      have h2 : ε_top / (n + 1 : ℝ) ≤ ε_top := div_le_self hε_top.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have h3 : ε_top ≤ S.ε_tilde / 2 := min_le_left _ _
      linarith [S.hε_tilde]
  have hB0_compact : IsCompact (B 0) :=
    ((isCompact_closedBall (0 : Euc2) _).prod (isCompact_closedBall (0 : Euc2) _)).image
      continuous_euc2ProdToEuc4
  have hB_sub_B0 : ∀ n, B n ⊆ B 0 := by
    rintro n x ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    refine ⟨(u, w), ⟨?_, ?_⟩, rfl⟩
    · rw [mem_closedBall_zero_iff]
      have h1 : ‖u‖ ≤ 1 + δ_top / (n + 1 : ℝ) := mem_closedBall_zero_iff.mp hu
      have h2 : δ_top / (n + 1 : ℝ) ≤ δ_top / (0 + 1 : ℝ) := by
        simpa using div_le_self hδ_top.le (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1)
      linarith
    · rw [mem_closedBall_zero_iff]
      have h1 : ‖w‖ ≤ ε_top / (n + 1 : ℝ) := mem_closedBall_zero_iff.mp hw
      have h2 : ε_top / (n + 1 : ℝ) ≤ ε_top / (0 + 1 : ℝ) := by
        simpa using div_le_self hε_top.le (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1)
      linarith
  have h_bij_exists : ∃ n₁ : ℕ, ∀ p ∈ B n₁,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (S.F_tilde p) ∘ S.F_tilde) p) := by
    by_contra hno; push Not at hno
    choose p hpB hp_not using hno
    obtain ⟨p_lim, _, φ, hφ_mono, hφ_lim⟩ := hB0_compact.tendsto_subseq (fun n => hB_sub_B0 n (hpB n))
    have hnorm1 : ‖(euc4ToEuc2Prod p_lim).1‖ ≤ 1 := by
      have hcont := ((continuous_fst.comp continuous_euc4ToEuc2Prod).norm.tendsto p_lim).comp hφ_lim
      have hlim_rhs : Tendsto (fun n : ℕ => 1 + δ_top / ((φ n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds))
      rw [add_zero] at hlim_rhs
      exact le_of_tendsto_of_tendsto hcont hlim_rhs (Filter.Eventually.of_forall fun n => by
        dsimp only [Function.comp_apply]
        rcases hpB (φ n) with ⟨⟨u, w⟩, ⟨hu, _⟩, heq⟩
        rw [← heq, euc4ToEuc2Prod_euc2ProdToEuc4]
        exact mem_closedBall_zero_iff.mp hu)
    have hnorm2 : ‖(euc4ToEuc2Prod p_lim).2‖ ≤ 0 := by
      have hcont := ((continuous_snd.comp continuous_euc4ToEuc2Prod).norm.tendsto p_lim).comp hφ_lim
      have hlim_rhs : Tendsto (fun n : ℕ => ε_top / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      exact le_of_tendsto_of_tendsto hcont hlim_rhs (Filter.Eventually.of_forall fun n => by
        dsimp only [Function.comp_apply]
        rcases hpB (φ n) with ⟨⟨u, w⟩, ⟨_, hw⟩, heq⟩
        rw [← heq, euc4ToEuc2Prod_euc2ProdToEuc4]
        exact mem_closedBall_zero_iff.mp hw)
    have hp2_zero : (euc4ToEuc2Prod p_lim).2 = 0 := norm_le_zero_iff.mp hnorm2
    have hp_eq : p_lim = euc2ProdToEuc4 ((euc4ToEuc2Prod p_lim).1, 0) := by
      rw [← hp2_zero, euc2ProdToEuc4_euc4ToEuc2Prod]
    obtain ⟨ρ, hρ, _, hρ_bij⟩ := hbij_open (euc4ToEuc2Prod p_lim).1 (mem_closedBall_zero_iff.mpr hnorm1)
    rw [← hp_eq] at hρ_bij
    obtain ⟨n, hn⟩ := (hφ_lim.eventually (isOpen_ball.mem_nhds (mem_ball_self hρ))).exists
    exact hp_not (φ n) (hρ_bij _ hn)
  -- Step 2: Sequential compactness gives `n₂` with NO stray self-identifications on `B n₂`!
  have h_clean_exists : ∃ n₂ : ℕ, ∀ p ∈ B n₂, ∀ q ∈ B n₂, S.F_tilde p = S.F_tilde q →
      p = q ∨ ∃ i : Fin k,
        (‖(euc4ToEuc2Prod p).1 - a i‖ < r_cut ∧ ‖(euc4ToEuc2Prod q).1 - b i‖ < r_cut) ∨
        (‖(euc4ToEuc2Prod p).1 - b i‖ < r_cut ∧ ‖(euc4ToEuc2Prod q).1 - a i‖ < r_cut) := by
    by_contra hno; push Not at hno
    choose p hpB q hqB hFeq hne hnot_plumb using hno
    obtain ⟨⟨p_lim, q_lim⟩, _, φ, hφ_mono, hφ_lim⟩ :=
      (hB0_compact.prod hB0_compact).tendsto_subseq (x := fun n => (p n, q n))
        (fun n => ⟨hB_sub_B0 n (hpB n), hB_sub_B0 n (hqB n)⟩)
    have hφ_p : Tendsto (fun n => p (φ n)) atTop (𝓝 p_lim) := (continuous_fst.tendsto _).comp hφ_lim
    have hφ_q : Tendsto (fun n => q (φ n)) atTop (𝓝 q_lim) := (continuous_snd.tendsto _).comp hφ_lim
    have hlim_bounds : ∀ (seq : ℕ → Euc4) (lim : Euc4),
        (∀ n, seq n ∈ B n) → Tendsto (fun n => seq (φ n)) atTop (𝓝 lim) →
        (euc4ToEuc2Prod lim).1 ∈ ClosedD2 ∧ (euc4ToEuc2Prod lim).2 = 0 ∧
        lim = euc2ProdToEuc4 ((euc4ToEuc2Prod lim).1, 0) := by
      intro seq lim hseq hlim
      have h1 : ‖(euc4ToEuc2Prod lim).1‖ ≤ 1 := by
        have hc := ((continuous_fst.comp continuous_euc4ToEuc2Prod).norm.tendsto lim).comp hlim
        have hr : Tendsto (fun n : ℕ => 1 + δ_top / ((φ n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds))
        rw [add_zero] at hr
        exact le_of_tendsto_of_tendsto hc hr (Filter.Eventually.of_forall fun n => by
          dsimp only [Function.comp_apply]
          rcases hseq (φ n) with ⟨⟨u, w⟩, ⟨hu, _⟩, heq⟩
          rw [← heq, euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp hu)
      have h2 : ‖(euc4ToEuc2Prod lim).2‖ ≤ 0 := by
        have hc := ((continuous_snd.comp continuous_euc4ToEuc2Prod).norm.tendsto lim).comp hlim
        have hr : Tendsto (fun n : ℕ => ε_top / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
        exact le_of_tendsto_of_tendsto hc hr (Filter.Eventually.of_forall fun n => by
          dsimp only [Function.comp_apply]
          rcases hseq (φ n) with ⟨⟨u, w⟩, ⟨_, hw⟩, heq⟩
          rw [← heq, euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp hw)
      have h2z : (euc4ToEuc2Prod lim).2 = 0 := norm_le_zero_iff.mp h2
      exact ⟨mem_closedBall_zero_iff.mpr h1, h2z, by rw [← h2z, euc2ProdToEuc4_euc4ToEuc2Prod]⟩
    obtain ⟨hp1_D, hp2_z, hp_eq⟩ := hlim_bounds p p_lim hpB hφ_p
    obtain ⟨hq1_D, hq2_z, hq_eq⟩ := hlim_bounds q q_lim hqB hφ_q
    have hp_big : p_lim ∈ D_big := by
      rw [hp_eq]
      exact ⟨(_, 0), ⟨by rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.mp hp1_D, S.hδ₀],
        mem_ball_self S.hε_tilde⟩, rfl⟩
    have hq_big : q_lim ∈ D_big := by
      rw [hq_eq]
      exact ⟨(_, 0), ⟨by rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.mp hq1_D, S.hδ₀],
        mem_ball_self S.hε_tilde⟩, rfl⟩
    have hFp_lim : Tendsto (fun n => S.F_tilde (p (φ n))) atTop (𝓝 (S.F_tilde p_lim)) :=
      (S.contMDiffOn_tilde.continuousOn.continuousAt (hD_big_open.mem_nhds hp_big)).tendsto.comp hφ_p
    have hFq_lim : Tendsto (fun n => S.F_tilde (q (φ n))) atTop (𝓝 (S.F_tilde q_lim)) :=
      (S.contMDiffOn_tilde.continuousOn.continuousAt (hD_big_open.mem_nhds hq_big)).tendsto.comp hφ_q
    have hFeq_lim : S.F_tilde p_lim = S.F_tilde q_lim :=
      tendsto_nhds_unique hFp_lim (by simpa only [hFeq] using hFq_lim)
    by_cases hsame : (euc4ToEuc2Prod p_lim).1 = (euc4ToEuc2Prod q_lim).1
    · -- Limit points coincide on `ClosedD2 × {0}` ⇒ local injectivity gives `p (φ n) = q (φ n)`!
      have hpq_eq : p_lim = q_lim := by rw [hp_eq, hq_eq, hsame]
      have hbij_p : Function.Bijective (fderiv ℝ (chartAt Euc4 (S.F_tilde p_lim) ∘ S.F_tilde) p_lim) := by
        rw [hp_eq]; exact S.bij_fderiv _ hp1_D
      obtain ⟨r_inj, hr_inj, hinj⟩ := locally_injective_of_bijective_fderiv_4D
        (S.contMDiffOn_tilde.contMDiffAt (hD_big_open.mem_nhds hp_big)) hbij_p
      have hev_p := hφ_p.eventually (isOpen_ball.mem_nhds (mem_ball_self hr_inj))
      have hev_q := (hpq_eq ▸ hφ_q).eventually (isOpen_ball.mem_nhds (mem_ball_self hr_inj))
      obtain ⟨n, hnp, hnq⟩ := (hev_p.and hev_q).exists
      exact hne (φ n) (hinj hnp hnq (hFeq (φ n)))
    · -- Limit points are distinct on `ClosedD2`, with equal core values ⇒ one of the `k` double points!
      have hFcore_eq : F (euc2ProdToEuc4 ((euc4ToEuc2Prod p_lim).1, 0)) =
          F (euc2ProdToEuc4 ((euc4ToEuc2Prod q_lim).1, 0)) := by
        have h1 := S.core_eq (euc4ToEuc2Prod p_lim).1 (by
          rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.mp hp1_D, S.hδ₀])
        have h2 := S.core_eq (euc4ToEuc2Prod q_lim).1 (by
          rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.mp hq1_D, S.hδ₀])
        rw [← h1, ← h2, ← hp_eq, ← hq_eq, hFeq_lim]
      obtain ⟨i, ⟨hpa, hqb⟩ | ⟨hpb, hqa⟩⟩ := hdp _ hp1_D _ hq1_D hsame hFcore_eq
      · have hev_p : ∀ᶠ n in atTop, ‖(euc4ToEuc2Prod (p (φ n))).1 - a i‖ < r_cut := by
          have hc := ((continuous_fst.comp continuous_euc4ToEuc2Prod).tendsto p_lim).comp hφ_p
          filter_upwards [hc.eventually (isOpen_ball.mem_nhds (by
            change (euc4ToEuc2Prod p_lim).1 ∈ ball (a i) r_cut
            rw [hpa]; exact mem_ball_self hr_cut))] with n hn
          simpa [mem_ball, dist_eq_norm] using hn
        have hev_q : ∀ᶠ n in atTop, ‖(euc4ToEuc2Prod (q (φ n))).1 - b i‖ < r_cut := by
          have hc := ((continuous_fst.comp continuous_euc4ToEuc2Prod).tendsto q_lim).comp hφ_q
          filter_upwards [hc.eventually (isOpen_ball.mem_nhds (by
            change (euc4ToEuc2Prod q_lim).1 ∈ ball (b i) r_cut
            rw [hqb]; exact mem_ball_self hr_cut))] with n hn
          simpa [mem_ball, dist_eq_norm] using hn
        obtain ⟨n, hnp, hnq⟩ := (hev_p.and hev_q).exists
        exact not_le_of_gt hnq ((hnot_plumb (φ n) i).1 hnp)
      · have hev_p : ∀ᶠ n in atTop, ‖(euc4ToEuc2Prod (p (φ n))).1 - b i‖ < r_cut := by
          have hc := ((continuous_fst.comp continuous_euc4ToEuc2Prod).tendsto p_lim).comp hφ_p
          filter_upwards [hc.eventually (isOpen_ball.mem_nhds (by
            change (euc4ToEuc2Prod p_lim).1 ∈ ball (b i) r_cut
            rw [hpb]; exact mem_ball_self hr_cut))] with n hn
          simpa [mem_ball, dist_eq_norm] using hn
        have hev_q : ∀ᶠ n in atTop, ‖(euc4ToEuc2Prod (q (φ n))).1 - a i‖ < r_cut := by
          have hc := ((continuous_fst.comp continuous_euc4ToEuc2Prod).tendsto q_lim).comp hφ_q
          filter_upwards [hc.eventually (isOpen_ball.mem_nhds (by
            change (euc4ToEuc2Prod q_lim).1 ∈ ball (a i) r_cut
            rw [hqa]; exact mem_ball_self hr_cut))] with n hn
          simpa [mem_ball, dist_eq_norm] using hn
        obtain ⟨n, hnp, hnq⟩ := (hev_p.and hev_q).exists
        exact not_le_of_gt hnq ((hnot_plumb (φ n) i).2 hnp)
  obtain ⟨n₁, hn₁⟩ := h_bij_exists
  obtain ⟨n₂, hn₂⟩ := h_clean_exists
  let N : ℕ := max n₁ n₂
  let δ : ℝ := δ_top / (N + 1 : ℝ)
  let ε : ℝ := ε_top / (N + 1 : ℝ)
  have hD_sub : ∀ m ≤ N, euc2ProdToEuc4 '' (ball (0 : Euc2) (1 + δ) ×ˢ ball (0 : Euc2) ε) ⊆ B m := by
    rintro m hm x ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hm1 : (m : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm 1
    have hpos_m : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    refine ⟨(u, w), ⟨?_, ?_⟩, rfl⟩
    · rw [mem_closedBall_zero_iff]
      have h1 : ‖u‖ < 1 + δ := mem_ball_zero_iff.mp hu
      have h2 : δ ≤ δ_top / ((m : ℝ) + 1) := div_le_div_of_nonneg_left hδ_top.le hpos_m hm1
      linarith
    · rw [mem_closedBall_zero_iff]
      have h1 : ‖w‖ < ε := mem_ball_zero_iff.mp hw
      have h2 : ε ≤ ε_top / ((m : ℝ) + 1) := div_le_div_of_nonneg_left hε_top.le hpos_m hm1
      linarith
  have hδ_le_top : δ ≤ δ_top := div_le_self hδ_top.le (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hε_le_top : ε ≤ ε_top := div_le_self hε_top.le (by linarith [Nat.cast_nonneg (α := ℝ) N])
  refine ⟨δ, ε, by positivity, lt_of_le_of_lt hδ_le_top (half_lt_self S.hδ₀), by positivity,
    lt_of_le_of_lt (hε_le_top.trans (min_le_left _ _)) (half_lt_self S.hε_tilde),
    lt_of_le_of_lt (hε_le_top.trans ((min_le_right _ _).trans (min_le_left _ _))) (half_lt_self hr_cut),
    fun i => lt_of_le_of_lt (hε_le_top.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (lt_of_lt_of_le (half_lt_self hε_χ_pos) (hε_χ_le i)),
    fun p hp => hn₁ p (hD_sub n₁ (le_max_left _ _) hp),
    fun p hp q hq heq => hn₂ p (hD_sub n₂ (le_max_right _ _) hp) q (hD_sub n₂ (le_max_right _ _) hq) heq⟩

/-- **Self-Plumbed Gluing Theorem (`exists_glued_selfPlumbed_embedding_4D`)**:
Given a normalized self-plumbed model `S₁` in `Euc4` and a normalized self-plumbed immersion `S₂`
in `(M, orient)` with identical double-point data `(k, a, b, σ)`, and an open neighborhood `Ω ⊆ M`
of the core of `F₂`, glues a smooth open embedding `Φ : W ↪ M` from an open neighborhood
`W = S₁.F_tilde '' D` of `F₁ '' (ClosedD2 × {0})` into `Ω` satisfying:
- `∀ p ∈ D, Φ (S₁.F_tilde p) = S₂.F_tilde p` (and in particular `Φ (F₁ (u, w)) = F₂ (u, w)` on
  the entire open boundary collar `{1 - min S₁.η S₂.η < ‖u‖ < 1 + δ} × {‖w‖ < ε}`),
- `IsOpen W`, `ContMDiffOn ∞ Φ W`, `InjOn Φ W`, `∀ y ∈ W, Bijective (fderiv (chartAt ∘ Φ) y)`,
- `∀ U ⊆ W, IsOpen U → IsOpen (Φ '' U)` (smooth open embedding!),
- `∀ U ⊆ D, IsOpen U → IsOpen (S₁.F_tilde '' U)` (useful for interior stage neighborhoods!),
- `Φ '' W ⊆ Ω` and `∀ u ∈ ClosedD2, F₂ (u, 0) ∈ Φ '' W`. -/
theorem exists_glued_selfPlumbed_embedding_4D
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {orient : SmoothOrientation4D M} {F₁ : Euc4 → Euc4} {F₂ : Euc4 → M}
    {k : ℕ} {a b : Fin k → Euc2} {σ : Fin k → Bool}
    (S₁ : SelfPlumbedMap4D stdSmoothOrientation4D F₁ k a b σ)
    (S₂ : SelfPlumbedMap4D orient F₂ k a b σ)
    (hdp₁ : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      F₁ (euc2ProdToEuc4 (u, 0)) = F₁ (euc2ProdToEuc4 (v, 0)) →
      ∃ i : Fin k, (u = a i ∧ v = b i) ∨ (u = b i ∧ v = a i))
    (hdp₂ : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      F₂ (euc2ProdToEuc4 (u, 0)) = F₂ (euc2ProdToEuc4 (v, 0)) →
      ∃ i : Fin k, (u = a i ∧ v = b i) ∨ (u = b i ∧ v = a i))
    {Ω : Set M} (hΩ_open : IsOpen Ω)
    (hΩ_core : ∀ u ∈ ClosedD2, F₂ (euc2ProdToEuc4 (u, 0)) ∈ Ω) :
    ∃ (δ ε : ℝ) (W : Set Euc4) (Φ : Euc4 → M),
      0 < δ ∧ δ < min S₁.δ₀ S₂.δ₀ ∧ 0 < ε ∧ ε < min S₁.ε_tilde S₂.ε_tilde ∧
      let D := euc2ProdToEuc4 '' (ball (0 : Euc2) (1 + δ) ×ˢ ball (0 : Euc2) ε)
      W = S₁.F_tilde '' D ∧
      IsOpen W ∧
      (∀ p ∈ D, Φ (S₁.F_tilde p) = S₂.F_tilde p) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ W ∧
      InjOn Φ W ∧
      (∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y)) ∧
      (∀ U ⊆ W, IsOpen U → IsOpen (Φ '' U)) ∧
      (∀ U ⊆ D, IsOpen U → IsOpen (S₁.F_tilde '' U)) ∧
      Φ '' W ⊆ Ω ∧
      (∀ u ∈ ClosedD2, F₂ (euc2ProdToEuc4 (u, 0)) ∈ Φ '' W) := by
  classical
  let r_cut : ℝ := min S₁.r_std S₂.r_std
  have hr_cut : 0 < r_cut := lt_min S₁.hr_std S₂.hr_std
  obtain ⟨δ₁, ε₁, hδ₁, hδ₁_lt, hε₁, hε₁_lt, hε₁_cut, hε₁_χ, hbij₁, hclean₁⟩ :=
    exists_clean_plumbing_tube_4D S₁ hdp₁ hr_cut (min_le_left _ _)
  obtain ⟨δ₂, ε₂, hδ₂, hδ₂_lt, hε₂, hε₂_lt, hε₂_cut, hε₂_χ, hbij₂, hclean₂⟩ :=
    exists_clean_plumbing_tube_4D S₂ hdp₂ hr_cut (min_le_right _ _)
  -- Shrink once more so `S₂.F_tilde '' D ⊆ Ω` (by compactness of `ClosedD2 × {0}`):
  let D₂_big : Set Euc4 := euc2ProdToEuc4 '' (ball (0 : Euc2) (1 + S₂.δ₀) ×ˢ ball (0 : Euc2) S₂.ε_tilde)
  have hD₂_big_open : IsOpen D₂_big := by
    have heq : D₂_big = euc2ProdToEuc4CLE_A8.symm ⁻¹' (ball (0 : Euc2) (1 + S₂.δ₀) ×ˢ ball (0 : Euc2) S₂.ε_tilde) := by
      ext x; constructor
      · rintro ⟨p, hp, rfl⟩; simpa using hp
      · intro hx; exact ⟨euc4ToEuc2Prod x, hx, euc2ProdToEuc4_euc4ToEuc2Prod x⟩
    rw [heq]; exact (isOpen_ball.prod isOpen_ball).preimage euc2ProdToEuc4CLE_A8.symm.continuous
  have hΩ_pre_open : IsOpen (D₂_big ∩ S₂.F_tilde ⁻¹' Ω) :=
    S₂.contMDiffOn_tilde.continuousOn.isOpen_inter_preimage hD₂_big_open hΩ_open
  have h_in_Ω : ∃ (δ₃ ε₃ : ℝ), 0 < δ₃ ∧ 0 < ε₃ ∧
      euc2ProdToEuc4 '' (ball (0 : Euc2) (1 + δ₃) ×ˢ ball (0 : Euc2) ε₃) ⊆ D₂_big ∩ S₂.F_tilde ⁻¹' Ω := by
    let K0 : Set Euc4 := euc2ProdToEuc4 '' (ClosedD2 ×ˢ {(0 : Euc2)})
    have hK0_comp : IsCompact K0 :=
      ((isCompact_closedBall (0 : Euc2) 1).prod isCompact_singleton).image continuous_euc2ProdToEuc4
    have hK0_sub : K0 ⊆ D₂_big ∩ S₂.F_tilde ⁻¹' Ω := by
      rintro _ ⟨⟨u, _⟩, ⟨hu, rfl⟩, rfl⟩
      have hu_lt : ‖u‖ < 1 + S₂.δ₀ := by linarith [mem_closedBall_zero_iff.mp hu, S₂.hδ₀]
      refine ⟨⟨(u, 0), ⟨mem_ball_zero_iff.mpr hu_lt, mem_ball_self S₂.hε_tilde⟩, rfl⟩, ?_⟩
      change S₂.F_tilde (euc2ProdToEuc4 (u, 0)) ∈ Ω
      rw [S₂.core_eq u (mem_ball_zero_iff.mpr hu_lt)]
      exact hΩ_core u hu
    obtain ⟨ρ, hρ, hthick⟩ := hK0_comp.exists_thickening_subset_open hΩ_pre_open hK0_sub
    refine ⟨ρ / 2, ρ / 2, half_pos hρ, half_pos hρ, ?_⟩
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    apply hthick
    rw [Metric.mem_thickening_iff]
    let u0 : Euc2 := if ‖u‖ ≤ 1 then u else (1 / ‖u‖) • u
    have hu0_D : u0 ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]
      dsimp only [u0]; split_ifs with hle
      · exact hle
      · push Not at hle
        rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ (by linarith)]
    have hdu : ‖u - u0‖ < ρ / 2 := by
      dsimp only [u0]; split_ifs with hle
      · rw [sub_self, norm_zero]; exact half_pos hρ
      · push Not at hle
        have hpos : 0 < ‖u‖ := by linarith
        have hdiff : u - (1 / ‖u‖) • u = (1 - 1 / ‖u‖) • u := by rw [sub_smul, one_smul]
        rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (by rw [div_le_one hpos]; exact hle.le))]
        have hcalc : (1 - 1 / ‖u‖) * ‖u‖ = ‖u‖ - 1 := by field_simp [hpos.ne']
        rw [hcalc]
        linarith [mem_ball_zero_iff.mp hu]
    refine ⟨euc2ProdToEuc4 (u0, 0), ⟨(u0, 0), ⟨hu0_D, rfl⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsub_eq : euc2ProdToEuc4 (u, w) - euc2ProdToEuc4 (u0, 0) = euc2ProdToEuc4 (u - u0, w) := by
      apply PiLp.ext; intro j; fin_cases j <;> simp [euc2ProdToEuc4, mkEuc4]
    rw [hsub_eq]
    have hsq : ‖euc2ProdToEuc4 (u - u0, w)‖ ^ 2 = ‖u - u0‖ ^ 2 + ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_four, Fin.sum_univ_two, euc2ProdToEuc4, mkEuc4]; ring
    have hw' : ‖w‖ < ρ / 2 := mem_ball_zero_iff.mp hw
    nlinarith [norm_nonneg (euc2ProdToEuc4 (u - u0, w)), norm_nonneg (u - u0), norm_nonneg w]
  obtain ⟨δ₃, ε₃, hδ₃, hε₃, hΩ_tube⟩ := h_in_Ω
  let δ : ℝ := min (min δ₁ δ₂) δ₃
  let ε : ℝ := min (min ε₁ ε₂) ε₃
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hδ₃
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) hε₃
  let D : Set Euc4 := euc2ProdToEuc4 '' (ball (0 : Euc2) (1 + δ) ×ˢ ball (0 : Euc2) ε)
  have hD_open : IsOpen D := by
    have heq : D = euc2ProdToEuc4CLE_A8.symm ⁻¹' (ball (0 : Euc2) (1 + δ) ×ˢ ball (0 : Euc2) ε) := by
      ext x; constructor
      · rintro ⟨p, hp, rfl⟩; simpa using hp
      · intro hx; exact ⟨euc4ToEuc2Prod x, hx, euc2ProdToEuc4_euc4ToEuc2Prod x⟩
    rw [heq]; exact (isOpen_ball.prod isOpen_ball).preimage euc2ProdToEuc4CLE_A8.symm.continuous
  have hδ_le1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le3 : δ ≤ δ₃ := min_le_right _ _
  have hε_le1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε_le2 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hε_le3 : ε ≤ ε₃ := min_le_right _ _
  have hD_sub1 : D ⊆ euc2ProdToEuc4 '' (ball (0 : Euc2) (1 + δ₁) ×ˢ ball (0 : Euc2) ε₁) := by
    rintro x ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    exact ⟨(u, w), ⟨ball_subset_ball (by linarith) hu, ball_subset_ball hε_le1 hw⟩, rfl⟩
  have hD_sub2 : D ⊆ euc2ProdToEuc4 '' (ball (0 : Euc2) (1 + δ₂) ×ˢ ball (0 : Euc2) ε₂) := by
    rintro x ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    exact ⟨(u, w), ⟨ball_subset_ball (by linarith) hu, ball_subset_ball hε_le2 hw⟩, rfl⟩
  have hD_sub1_big : D ⊆ euc2ProdToEuc4 '' (ball (0 : Euc2) (1 + S₁.δ₀) ×ˢ ball (0 : Euc2) S₁.ε_tilde) := by
    rintro x ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    exact ⟨(u, w), ⟨ball_subset_ball (by linarith) hu, ball_subset_ball (hε_le1.trans hε₁_lt.le) hw⟩, rfl⟩
  have hD_sub2_big : D ⊆ euc2ProdToEuc4 '' (ball (0 : Euc2) (1 + S₂.δ₀) ×ˢ ball (0 : Euc2) S₂.ε_tilde) := by
    rintro x ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    exact ⟨(u, w), ⟨ball_subset_ball (by linarith) hu, ball_subset_ball (hε_le2.trans hε₂_lt.le) hw⟩, rfl⟩
  have hD_Ω : ∀ p ∈ D, S₂.F_tilde p ∈ Ω := by
    intro p hp
    rcases hp with ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    exact (hΩ_tube ⟨(u, w), ⟨ball_subset_ball (by linarith) hu, ball_subset_ball hε_le3 hw⟩, rfl⟩).2
  -- Key Lemma: EXACT fiber equivalence `S₁.F_tilde p = S₁.F_tilde q ↔ S₂.F_tilde p = S₂.F_tilde q` on `D`!
  have hε_lt_1 : ε < S₁.ε_tilde := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) hε₁_lt
  have hε_lt_2 : ε < S₂.ε_tilde := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) hε₂_lt
  have hε_lt_χ1 : ∀ i, ε < (S₁.χ i).r_dom := fun i =>
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (hε₁_χ i)
  have hε_lt_χ2 : ∀ i, ε < (S₂.χ i).r_dom := fun i =>
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (hε₂_χ i)
  have hfiber_iff : ∀ p ∈ D, ∀ q ∈ D, S₁.F_tilde p = S₁.F_tilde q ↔ S₂.F_tilde p = S₂.F_tilde q := by
    rintro p ⟨⟨u₁, w₁⟩, ⟨hu₁, hw₁⟩, rfl⟩ q ⟨⟨u₂, w₂⟩, ⟨hu₂, hw₂⟩, rfl⟩
    have hw₁' : ‖w₁‖ < ε := mem_ball_zero_iff.mp hw₁
    have hw₂' : ‖w₂‖ < ε := mem_ball_zero_iff.mp hw₂
    have hpD : euc2ProdToEuc4 (u₁, w₁) ∈ D := ⟨(u₁, w₁), ⟨hu₁, hw₁⟩, rfl⟩
    have hqD : euc2ProdToEuc4 (u₂, w₂) ∈ D := ⟨(u₂, w₂), ⟨hu₂, hw₂⟩, rfl⟩
    constructor
    · intro h1
      rcases hclean₁ _ (hD_sub1 hpD) _ (hD_sub1 hqD) h1 with hpq | ⟨i, ⟨hpa, hqb⟩ | ⟨hpb, hqa⟩⟩
      · rw [hpq]
      · simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at hpa hqb
        have hu1_r1 : ‖u₁ - a i‖ ≤ S₁.r_std := hpa.le.trans (min_le_left _ _)
        have hu2_r1 : ‖u₂ - b i‖ ≤ S₁.r_std := hqb.le.trans (min_le_left _ _)
        have hu1_r2 : ‖u₁ - a i‖ ≤ S₂.r_std := hpa.le.trans (min_le_right _ _)
        have hu2_r2 : ‖u₂ - b i‖ ≤ S₂.r_std := hqb.le.trans (min_le_right _ _)
        have hF1p := S₁.plumb1 i (u₁ - a i) w₁ hu1_r1 (hw₁'.trans hε_lt_1) (hw₁'.trans (hε_lt_χ1 i))
        have hF1q := S₁.plumb2 i (u₂ - b i) w₂ hu2_r1 (hw₂'.trans hε_lt_1) (hw₂'.trans (hε_lt_χ1 i))
        rw [add_sub_cancel] at hF1p hF1q
        rw [hF1p, hF1q] at h1
        have hinv := congrArg (S₁.χ i).χ_inv h1
        have hmem1 : euc2ProdToEuc4 (u₁ - a i, euc2SignCLE_A8 (σ i) w₁) ∈
            euc2ProdToEuc4 '' (ball (0 : Euc2) (S₁.χ i).r_dom ×ˢ ball (0 : Euc2) (S₁.χ i).r_dom) :=
          ⟨(_, _), ⟨mem_ball_zero_iff.mpr (hu1_r1.trans_lt (S₁.hr_std_lt_χ i)),
            mem_ball_zero_iff.mpr (by rw [euc2SignCLE_A8_norm]; exact hw₁'.trans (hε_lt_χ1 i))⟩, rfl⟩
        have hmem2 : euc2ProdToEuc4 (euc2SignCLE_A8 (σ i) w₂, u₂ - b i) ∈
            euc2ProdToEuc4 '' (ball (0 : Euc2) (S₁.χ i).r_dom ×ˢ ball (0 : Euc2) (S₁.χ i).r_dom) :=
          ⟨(_, _), ⟨mem_ball_zero_iff.mpr (by rw [euc2SignCLE_A8_norm]; exact hw₂'.trans (hε_lt_χ1 i)),
            mem_ball_zero_iff.mpr (hu2_r1.trans_lt (S₁.hr_std_lt_χ i))⟩, rfl⟩
        rw [(S₁.χ i).left_inv _ hmem1, (S₁.χ i).left_inv _ hmem2] at hinv
        have hF2p := S₂.plumb1 i (u₁ - a i) w₁ hu1_r2 (hw₁'.trans hε_lt_2) (hw₁'.trans (hε_lt_χ2 i))
        have hF2q := S₂.plumb2 i (u₂ - b i) w₂ hu2_r2 (hw₂'.trans hε_lt_2) (hw₂'.trans (hε_lt_χ2 i))
        rw [add_sub_cancel] at hF2p hF2q
        rw [hF2p, hF2q, hinv]
      · simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at hpb hqa
        have hu1_r1 : ‖u₁ - b i‖ ≤ S₁.r_std := hpb.le.trans (min_le_left _ _)
        have hu2_r1 : ‖u₂ - a i‖ ≤ S₁.r_std := hqa.le.trans (min_le_left _ _)
        have hu1_r2 : ‖u₁ - b i‖ ≤ S₂.r_std := hpb.le.trans (min_le_right _ _)
        have hu2_r2 : ‖u₂ - a i‖ ≤ S₂.r_std := hqa.le.trans (min_le_right _ _)
        have hF1p := S₁.plumb2 i (u₁ - b i) w₁ hu1_r1 (hw₁'.trans hε_lt_1) (hw₁'.trans (hε_lt_χ1 i))
        have hF1q := S₁.plumb1 i (u₂ - a i) w₂ hu2_r1 (hw₂'.trans hε_lt_1) (hw₂'.trans (hε_lt_χ1 i))
        rw [add_sub_cancel] at hF1p hF1q
        rw [hF1p, hF1q] at h1
        have hinv := congrArg (S₁.χ i).χ_inv h1
        have hmem1 : euc2ProdToEuc4 (euc2SignCLE_A8 (σ i) w₁, u₁ - b i) ∈
            euc2ProdToEuc4 '' (ball (0 : Euc2) (S₁.χ i).r_dom ×ˢ ball (0 : Euc2) (S₁.χ i).r_dom) :=
          ⟨(_, _), ⟨mem_ball_zero_iff.mpr (by rw [euc2SignCLE_A8_norm]; exact hw₁'.trans (hε_lt_χ1 i)),
            mem_ball_zero_iff.mpr (hu1_r1.trans_lt (S₁.hr_std_lt_χ i))⟩, rfl⟩
        have hmem2 : euc2ProdToEuc4 (u₂ - a i, euc2SignCLE_A8 (σ i) w₂) ∈
            euc2ProdToEuc4 '' (ball (0 : Euc2) (S₁.χ i).r_dom ×ˢ ball (0 : Euc2) (S₁.χ i).r_dom) :=
          ⟨(_, _), ⟨mem_ball_zero_iff.mpr (hu2_r1.trans_lt (S₁.hr_std_lt_χ i)),
            mem_ball_zero_iff.mpr (by rw [euc2SignCLE_A8_norm]; exact hw₂'.trans (hε_lt_χ1 i))⟩, rfl⟩
        rw [(S₁.χ i).left_inv _ hmem1, (S₁.χ i).left_inv _ hmem2] at hinv
        have hF2p := S₂.plumb2 i (u₁ - b i) w₁ hu1_r2 (hw₁'.trans hε_lt_2) (hw₁'.trans (hε_lt_χ2 i))
        have hF2q := S₂.plumb1 i (u₂ - a i) w₂ hu2_r2 (hw₂'.trans hε_lt_2) (hw₂'.trans (hε_lt_χ2 i))
        rw [add_sub_cancel] at hF2p hF2q
        rw [hF2p, hF2q, hinv]
    · intro h2
      rcases hclean₂ _ (hD_sub2 hpD) _ (hD_sub2 hqD) h2 with hpq | ⟨i, ⟨hpa, hqb⟩ | ⟨hpb, hqa⟩⟩
      · rw [hpq]
      · simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at hpa hqb
        have hu1_r1 : ‖u₁ - a i‖ ≤ S₁.r_std := hpa.le.trans (min_le_left _ _)
        have hu2_r1 : ‖u₂ - b i‖ ≤ S₁.r_std := hqb.le.trans (min_le_left _ _)
        have hu1_r2 : ‖u₁ - a i‖ ≤ S₂.r_std := hpa.le.trans (min_le_right _ _)
        have hu2_r2 : ‖u₂ - b i‖ ≤ S₂.r_std := hqb.le.trans (min_le_right _ _)
        have hF2p := S₂.plumb1 i (u₁ - a i) w₁ hu1_r2 (hw₁'.trans hε_lt_2) (hw₁'.trans (hε_lt_χ2 i))
        have hF2q := S₂.plumb2 i (u₂ - b i) w₂ hu2_r2 (hw₂'.trans hε_lt_2) (hw₂'.trans (hε_lt_χ2 i))
        rw [add_sub_cancel] at hF2p hF2q
        rw [hF2p, hF2q] at h2
        have hinv := congrArg (S₂.χ i).χ_inv h2
        have hmem1 : euc2ProdToEuc4 (u₁ - a i, euc2SignCLE_A8 (σ i) w₁) ∈
            euc2ProdToEuc4 '' (ball (0 : Euc2) (S₂.χ i).r_dom ×ˢ ball (0 : Euc2) (S₂.χ i).r_dom) :=
          ⟨(_, _), ⟨mem_ball_zero_iff.mpr (hu1_r2.trans_lt (S₂.hr_std_lt_χ i)),
            mem_ball_zero_iff.mpr (by rw [euc2SignCLE_A8_norm]; exact hw₁'.trans (hε_lt_χ2 i))⟩, rfl⟩
        have hmem2 : euc2ProdToEuc4 (euc2SignCLE_A8 (σ i) w₂, u₂ - b i) ∈
            euc2ProdToEuc4 '' (ball (0 : Euc2) (S₂.χ i).r_dom ×ˢ ball (0 : Euc2) (S₂.χ i).r_dom) :=
          ⟨(_, _), ⟨mem_ball_zero_iff.mpr (by rw [euc2SignCLE_A8_norm]; exact hw₂'.trans (hε_lt_χ2 i)),
            mem_ball_zero_iff.mpr (hu2_r2.trans_lt (S₂.hr_std_lt_χ i))⟩, rfl⟩
        rw [(S₂.χ i).left_inv _ hmem1, (S₂.χ i).left_inv _ hmem2] at hinv
        have hF1p := S₁.plumb1 i (u₁ - a i) w₁ hu1_r1 (hw₁'.trans hε_lt_1) (hw₁'.trans (hε_lt_χ1 i))
        have hF1q := S₁.plumb2 i (u₂ - b i) w₂ hu2_r1 (hw₂'.trans hε_lt_1) (hw₂'.trans (hε_lt_χ1 i))
        rw [add_sub_cancel] at hF1p hF1q
        rw [hF1p, hF1q, hinv]
      · simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at hpb hqa
        have hu1_r1 : ‖u₁ - b i‖ ≤ S₁.r_std := hpb.le.trans (min_le_left _ _)
        have hu2_r1 : ‖u₂ - a i‖ ≤ S₁.r_std := hqa.le.trans (min_le_left _ _)
        have hu1_r2 : ‖u₁ - b i‖ ≤ S₂.r_std := hpb.le.trans (min_le_right _ _)
        have hu2_r2 : ‖u₂ - a i‖ ≤ S₂.r_std := hqa.le.trans (min_le_right _ _)
        have hF2p := S₂.plumb2 i (u₁ - b i) w₁ hu1_r2 (hw₁'.trans hε_lt_2) (hw₁'.trans (hε_lt_χ2 i))
        have hF2q := S₂.plumb1 i (u₂ - a i) w₂ hu2_r2 (hw₂'.trans hε_lt_2) (hw₂'.trans (hε_lt_χ2 i))
        rw [add_sub_cancel] at hF2p hF2q
        rw [hF2p, hF2q] at h2
        have hinv := congrArg (S₂.χ i).χ_inv h2
        have hmem1 : euc2ProdToEuc4 (euc2SignCLE_A8 (σ i) w₁, u₁ - b i) ∈
            euc2ProdToEuc4 '' (ball (0 : Euc2) (S₂.χ i).r_dom ×ˢ ball (0 : Euc2) (S₂.χ i).r_dom) :=
          ⟨(_, _), ⟨mem_ball_zero_iff.mpr (by rw [euc2SignCLE_A8_norm]; exact hw₁'.trans (hε_lt_χ2 i)),
            mem_ball_zero_iff.mpr (hu1_r2.trans_lt (S₂.hr_std_lt_χ i))⟩, rfl⟩
        have hmem2 : euc2ProdToEuc4 (u₂ - a i, euc2SignCLE_A8 (σ i) w₂) ∈
            euc2ProdToEuc4 '' (ball (0 : Euc2) (S₂.χ i).r_dom ×ˢ ball (0 : Euc2) (S₂.χ i).r_dom) :=
          ⟨(_, _), ⟨mem_ball_zero_iff.mpr (hu2_r2.trans_lt (S₂.hr_std_lt_χ i)),
            mem_ball_zero_iff.mpr (by rw [euc2SignCLE_A8_norm]; exact hw₂'.trans (hε_lt_χ2 i))⟩, rfl⟩
        rw [(S₂.χ i).left_inv _ hmem1, (S₂.χ i).left_inv _ hmem2] at hinv
        have hF1p := S₁.plumb2 i (u₁ - b i) w₁ hu1_r1 (hw₁'.trans hε_lt_1) (hw₁'.trans (hε_lt_χ1 i))
        have hF1q := S₁.plumb1 i (u₂ - a i) w₂ hu2_r1 (hw₂'.trans hε_lt_1) (hw₂'.trans (hε_lt_χ1 i))
        rw [add_sub_cancel] at hF1p hF1q
        rw [hF1p, hF1q, hinv]
  -- Define `W` and `Φ`:
  let W : Set Euc4 := S₁.F_tilde '' D
  let Φ : Euc4 → M := fun y =>
    if h : ∃ p ∈ D, S₁.F_tilde p = y then S₂.F_tilde h.choose else S₂.F_tilde 0
  have hΦ_factor : ∀ p ∈ D, Φ (S₁.F_tilde p) = S₂.F_tilde p := by
    intro p hp
    dsimp only [Φ]
    have hex : ∃ q ∈ D, S₁.F_tilde q = S₁.F_tilde p := ⟨p, hp, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact (hfiber_iff hex.choose hex.choose_spec.1 p hp).mp hex.choose_spec.2
  -- Local diffeomorphism helper for `S₁.F_tilde` on `D`:
  have hS1_cd_D : ContDiffOn ℝ ∞ S₁.F_tilde D :=
    contMDiffOn_iff_contDiffOn.mp (S₁.contMDiffOn_tilde.mono hD_sub1_big)
  have hS1_local_inv : ∀ p ∈ D, ∃ ψ : OpenPartialHomeomorph Euc4 Euc4,
      p ∈ ψ.source ∧ ψ.source ⊆ D ∧ (∀ x ∈ ψ.source, ψ x = S₁.F_tilde x) ∧
      ContDiffAt ℝ ∞ ψ.symm (S₁.F_tilde p) ∧ Function.Bijective (fderiv ℝ ψ.symm (S₁.F_tilde p)) := by
    intro p hp
    have hcd_p : ContDiffAt ℝ ∞ S₁.F_tilde p := hS1_cd_D.contDiffAt (hD_open.mem_nhds hp)
    have hbij_p : Function.Bijective (fderiv ℝ S₁.F_tilde p) := by
      have h := hbij₁ p (hD_sub1 hp)
      simpa using h
    let L_eq : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ S₁.F_tilde p).toLinearMap hbij_p).toContinuousLinearEquiv
    have hstrict : HasStrictFDerivAt S₁.F_tilde (L_eq : Euc4 →L[ℝ] Euc4) p :=
      (hcd_p.hasStrictFDerivAt_fderiv (by simp)).congr_fderiv (by ext v; rfl)
    let φ := hstrict.toOpenPartialHomeomorph S₁.F_tilde
    let ψ := φ.restrOpen D hD_open
    have hp_ψ : p ∈ ψ.source := ⟨hstrict.mem_toOpenPartialHomeomorph_source, hp⟩
    have hψ_eq : ∀ x ∈ ψ.source, ψ x = S₁.F_tilde x := fun _ _ => rfl
    have hsymm_eq : ψ.symm =ᶠ[𝓝 (S₁.F_tilde p)] φ.symm :=
      Filter.eventually_of_mem (ψ.open_target.mem_nhds (ψ.map_source hp_ψ)) fun _ _ => rfl
    have hφ_symm_cd : ContDiffAt ℝ ∞ φ.symm (S₁.F_tilde p) := by
      have hp_tgt : S₁.F_tilde p ∈ φ.target := φ.map_source hstrict.mem_toOpenPartialHomeomorph_source
      have hφp : φ.symm (S₁.F_tilde p) = p := φ.left_inv hstrict.mem_toOpenPartialHomeomorph_source
      have hfd_φ : HasFDerivAt (φ : Euc4 → Euc4) (L_eq : Euc4 →L[ℝ] Euc4) (φ.symm (S₁.F_tilde p)) := by
        rw [hφp]; exact hstrict.hasFDerivAt
      have hcd_φ : ContDiffAt ℝ ∞ (φ : Euc4 → Euc4) (φ.symm (S₁.F_tilde p)) := by
        rw [hφp]; exact hcd_p
      exact φ.contDiffAt_symm hp_tgt hfd_φ hcd_φ
    have hψ_symm_cd : ContDiffAt ℝ ∞ ψ.symm (S₁.F_tilde p) :=
      hφ_symm_cd.congr_of_eventuallyEq hsymm_eq
    have hψ_symm_bij : Function.Bijective (fderiv ℝ ψ.symm (S₁.F_tilde p)) := by
      have hfd_φ : HasFDerivAt φ.symm (L_eq.symm : Euc4 →L[ℝ] Euc4) (S₁.F_tilde p) :=
        (hstrict.to_localInverse).hasFDerivAt
      rw [hsymm_eq.fderiv_eq, hfd_φ.fderiv]
      exact L_eq.symm.bijective
    exact ⟨ψ, hp_ψ, fun _ hx => hx.2, hψ_eq, hψ_symm_cd, hψ_symm_bij⟩
  have hS1_open_map : ∀ U ⊆ D, IsOpen U → IsOpen (S₁.F_tilde '' U) := by
    intro U hUD hU_open
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨p, hpU, rfl⟩
    obtain ⟨ψ, hp_ψ, hψ_sub, hψ_eq, _, _⟩ := hS1_local_inv p (hUD hpU)
    let V_p := ψ.symm ⁻¹' (ψ.source ∩ U) ∩ ψ.target
    have hVp_open : IsOpen V_p :=
      (ψ.continuousOn_symm.isOpen_inter_preimage ψ.open_target (ψ.open_source.inter hU_open)) |> fun h =>
        by simpa [V_p, inter_comm] using h
    have hy_Vp : S₁.F_tilde p ∈ V_p := by
      refine ⟨?_, by rw [← hψ_eq p hp_ψ]; exact ψ.map_source hp_ψ⟩
      change ψ.symm (S₁.F_tilde p) ∈ ψ.source ∩ U
      rw [← hψ_eq p hp_ψ, ψ.left_inv hp_ψ]
      exact ⟨hp_ψ, hpU⟩
    refine Filter.mem_of_superset (hVp_open.mem_nhds hy_Vp) fun z hz => ?_
    refine ⟨ψ.symm z, hz.1.2, ?_⟩
    rw [← hψ_eq _ hz.1.1, ψ.right_inv hz.2]
  have hW_open : IsOpen W := hS1_open_map D Subset.rfl hD_open
  have hΦ_inj : InjOn Φ W := by
    rintro y₁ ⟨p₁, hp₁, rfl⟩ y₂ ⟨p₂, hp₂, rfl⟩ heq
    rw [hΦ_factor p₁ hp₁, hΦ_factor p₂ hp₂] at heq
    exact (hfiber_iff p₁ hp₁ p₂ hp₂).mpr heq
  -- Smoothness and bijective chart derivative of `Φ` at every `y ∈ W`:
  have hΦ_loc : ∀ y ∈ W, ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ y ∧
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y) := by
    rintro y ⟨p, hpD, rfl⟩
    obtain ⟨ψ, hp_ψ, hψ_sub, hψ_eq, hψ_symm_cd, hψ_symm_bij⟩ := hS1_local_inv p hpD
    have hy_tgt : S₁.F_tilde p ∈ ψ.target := by rw [← hψ_eq p hp_ψ]; exact ψ.map_source hp_ψ
    have hev : Φ =ᶠ[𝓝 (S₁.F_tilde p)] (S₂.F_tilde ∘ ψ.symm) :=
      Filter.eventually_of_mem (ψ.open_target.mem_nhds hy_tgt) fun z hz => by
        have hqD : ψ.symm z ∈ D := hψ_sub (ψ.map_target hz)
        have hFq : S₁.F_tilde (ψ.symm z) = z := by rw [← hψ_eq _ (ψ.map_target hz), ψ.right_inv hz]
        conv_lhs => rw [← hFq]
        exact hΦ_factor (ψ.symm z) hqD
    have hψ_symm_y : ψ.symm (S₁.F_tilde p) = p := by rw [← hψ_eq p hp_ψ, ψ.left_inv hp_ψ]
    have hS2_p_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ S₂.F_tilde p :=
      (S₂.contMDiffOn_tilde.mono hD_sub2_big).contMDiffAt (hD_open.mem_nhds hpD)
    have hΦ_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ (S₁.F_tilde p) :=
      ((hψ_symm_y ▸ hS2_p_cd).comp _ hψ_symm_cd.contMDiffAt).congr_of_eventuallyEq hev
    refine ⟨hΦ_cd, ?_⟩
    rw [hΦ_factor p hpD]
    let e := chartAt Euc4 (S₂.F_tilde p)
    have hev_e : (e ∘ Φ) =ᶠ[𝓝 (S₁.F_tilde p)] ((e ∘ S₂.F_tilde) ∘ ψ.symm) :=
      hev.mono fun z hz => congrArg e hz
    have heS2_cd : ContDiffAt ℝ ∞ (e ∘ S₂.F_tilde) p :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := S₂.F_tilde p)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp p hS2_p_cd)
    have hcomp := (hψ_symm_y ▸ (heS2_cd.differentiableAt (by simp)).hasFDerivAt).comp _
      (hψ_symm_cd.differentiableAt (by simp)).hasFDerivAt
    rw [hev_e.fderiv_eq, hcomp.fderiv, hψ_symm_y]
    exact (hbij₂ p (hD_sub2 hpD)).comp hψ_symm_bij
  -- Open-map property of `Φ` on open subsets of `W` (local inverse in chart):
  have hΦ_open_map : ∀ U ⊆ W, IsOpen U → IsOpen (Φ '' U) := by
    intro U hUW hU_open
    rw [isOpen_iff_mem_nhds]
    rintro m ⟨y, hyU, rfl⟩
    obtain ⟨hΦ_cd, hΦ_bij⟩ := hΦ_loc y (hUW hyU)
    let e := chartAt Euc4 (Φ y)
    have heΦ_cd : ContDiffAt ℝ ∞ (e ∘ Φ) y :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ y)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp y hΦ_cd)
    let L_eq : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ Φ) y).toLinearMap hΦ_bij).toContinuousLinearEquiv
    have hstrict : HasStrictFDerivAt (e ∘ Φ) (L_eq : Euc4 →L[ℝ] Euc4) y :=
      (heΦ_cd.hasStrictFDerivAt_fderiv (by simp)).congr_fderiv (by ext v; rfl)
    let φ := hstrict.toOpenPartialHomeomorph (e ∘ Φ)
    let U₁ := U ∩ Φ ⁻¹' e.source
    have hU₁_open : IsOpen U₁ :=
      (hΦ_cd.continuousAt |> fun _ => by
        have hcont_on : ContinuousOn Φ W := fun z hz => (hΦ_loc z hz).1.continuousAt.continuousWithinAt
        exact (hcont_on.mono hUW).isOpen_inter_preimage hU_open e.open_source)
    have hy_U₁ : y ∈ U₁ := ⟨hyU, mem_chart_source Euc4 _⟩
    let ψ := φ.restrOpen U₁ hU₁_open
    have hy_ψ : y ∈ ψ.source := ⟨hstrict.mem_toOpenPartialHomeomorph_source, hy_U₁⟩
    let V_m : Set M := e.source ∩ e ⁻¹' ψ.target
    have hVm_open : IsOpen V_m :=
      e.continuousOn.isOpen_inter_preimage e.open_source ψ.open_target
    have hm_Vm : Φ y ∈ V_m := ⟨mem_chart_source Euc4 _, ψ.map_source hy_ψ⟩
    refine Filter.mem_of_superset (hVm_open.mem_nhds hm_Vm) fun q hq => ?_
    let z := ψ.symm (e q)
    have hz_src : z ∈ ψ.source := ψ.map_target hq.2
    refine ⟨z, hz_src.2.1, ?_⟩
    have heq : e (Φ z) = e q := by
      change ψ z = e q
      exact ψ.right_inv hq.2
    exact e.injOn hz_src.2.2 hq.1 heq
  refine ⟨δ, ε, W, Φ, hδ, lt_min (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) hδ₁_lt)
      (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) hδ₂_lt),
    hε, lt_min hε_lt_1 hε_lt_2, rfl, hW_open, hΦ_factor,
    fun y hy => (hΦ_loc y hy).1.contMDiffWithinAt, hΦ_inj, fun y hy => (hΦ_loc y hy).2,
    hΦ_open_map, hS1_open_map, ?_, ?_⟩
  · rintro m ⟨y, ⟨p, hpD, rfl⟩, rfl⟩
    rw [hΦ_factor p hpD]
    exact hD_Ω p hpD
  · intro u huD
    have hu_ball : u ∈ ball (0 : Euc2) (1 + δ) := by
      rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.mp huD]
    have hpD : euc2ProdToEuc4 (u, 0) ∈ D := ⟨(u, 0), ⟨hu_ball, mem_ball_self hε⟩, rfl⟩
    refine ⟨S₁.F_tilde (euc2ProdToEuc4 (u, 0)), ⟨_, hpD, rfl⟩, ?_⟩
    rw [hΦ_factor _ hpD, S₂.core_eq u (by
      rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.mp huD, S₂.hδ₀])]

end

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.stdSmoothOrientation4D
#print axioms Poincare4DModern.Core.finite_orderedDPSet4D
#print axioms Poincare4DModern.Core.exists_unordered_doublePoints_4D
#print axioms Poincare4DModern.Core.exists_normalized_selfPlumbed_map_4D
#print axioms Poincare4DModern.Core.exists_glued_selfPlumbed_embedding_4D
