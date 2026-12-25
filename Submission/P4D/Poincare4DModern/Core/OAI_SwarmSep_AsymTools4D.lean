import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SymContract4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18ParallelDiscSigns4D
import Submission.P4D.Poincare4DModern.Core.OAI_A8_SelfPlumbedGlue4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Asymmetric Contraction Orientation, Radial Zoom & Exact-Collar Gluing (`OAI_SwarmSep_AsymTools4D`)

Provides the self-contained geometric tools for balanced asymmetric contraction
(`OAI_SwarmSep_AsymBalance4D`):
1. **2D Orientation-Sign Transport**: `manifoldTransverseSign4D_comp_diffeo_right`,
   `manifoldTransverseSign4D_congr_nhds`, connected-domain Jacobian determinant sign lemmas,
   and exact Jacobian determinant signs for `mobiusNeg2D` (`> 0`), `mobiusPos2D` (`< 0`),
   `neg` (`> 0`), `conjEps2D` (`ε`), and `affDisc2DInv` (`> 0`).
2. **Smooth Collar Injectivity & Radial Zoom (`radZoom2D`, `SmoothCap4D.radZoom`)**:
   Every `SmoothCap4D b` is collar-injective near `S¹`; pulling back by the orientation-preserving
   global `C^∞` diffeomorphism `radZoom2D a u = √(a / (1 + (a - 1) ‖u‖²)) • u` fixes `S¹` identically
   and moves the collar-injectivity radius to `1/2`, enabling direct use of
   `glueSmooth4DAlongSeamWithInner_injOn`. Also adds triple-free stability for parallel offsets.
3. **Exact-Collar Multi-Puncture Gluing (`glueCapsIntoPuncturedBase4D_exact`)**:
   Glues `m` collar-injective (`r₁ = 1/2`) caps into an injective punctured base via
   `glueSmooth4DAlongSeamWithInner_injOn`, guaranteeing global non-core injectivity and exact
   core agreement on `{‖u - c k‖ < (1/2) * r k}`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Part 1 — 2D Orientation-Sign Transport & Jacobian Determinant Signs -/

section OrientationSignTransport

/-- Local congruence of `manifoldTransverseSign4D` when the two surfaces agree on neighborhoods
of `x` and `y`. -/
lemma manifoldTransverseSign4D_congr_nhds
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α₁ α₂ β₁ β₂ : Euc2 → M} {x y : Euc2}
    (hα : α₁ =ᶠ[𝓝 x] α₂) (hβ : β₁ =ᶠ[𝓝 y] β₂) :
    manifoldTransverseSign4D orient α₁ β₁ x y = manifoldTransverseSign4D orient α₂ β₂ x y := by
  have hx : α₁ x = α₂ x := hα.self_of_nhds
  unfold manifoldTransverseSign4D transverseSign
  rw [hx]
  set e := chartAt Euc4 (α₂ x)
  have h1 : fderiv ℝ (e ∘ α₁) x = fderiv ℝ (e ∘ α₂) x := (hα.fun_comp e).fderiv_eq
  have h2 : fderiv ℝ (e ∘ β₁) y = fderiv ℝ (e ∘ β₂) y := (hβ.fun_comp e).fderiv_eq
  have htd : transverseDiffMap (by norm_num : 2 + 2 = 4) (e ∘ α₁) (e ∘ β₁) x y =
      transverseDiffMap (by norm_num : 2 + 2 = 4) (e ∘ α₂) (e ∘ β₂) x y := by
    ext v
    simp only [transverseDiffMap, add_apply, ContinuousLinearMap.comp_apply, h1, h2]
  dsimp only
  rw [htd]

/-- Composing the second (right) surface in `manifoldTransverseSign4D` with a `C^∞` local
diffeomorphism `h : Euc2 → Euc2` at `y` multiplies `manifoldTransverseSign4D` by
`sign(det(Dh(y)))`. -/
lemma manifoldTransverseSign4D_comp_diffeo_right
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α β : Euc2 → M} {h : Euc2 → Euc2}
    {x y : Euc2}
    (hβ_diff : DifferentiableAt ℝ (chartAt Euc4 (α x) ∘ β) (h y))
    (hh_diff : DifferentiableAt ℝ h y)
    (hdet_ne : LinearMap.det (fderiv ℝ h y).toLinearMap ≠ 0) :
    manifoldTransverseSign4D orient α (β ∘ h) x y =
      (if 0 < LinearMap.det (fderiv ℝ h y).toLinearMap then (1 : ℤ) else -1) *
        manifoldTransverseSign4D orient α β x (h y) := by
  unfold manifoldTransverseSign4D transverseSign
  set e := chartAt Euc4 (α x)
  have hcomp_fd : fderiv ℝ (e ∘ (β ∘ h)) y = (fderiv ℝ (e ∘ β) (h y)).comp (fderiv ℝ h y) := by
    have heq : e ∘ (β ∘ h) = (e ∘ β) ∘ h := rfl
    rw [heq]; exact fderiv_comp y hβ_diff hh_diff
  let h22 : 2 + 2 = 4 := by norm_num
  let B : Euc4 →L[ℝ] Euc4 :=
    (inlEuc h22).comp (projLeft h22) + (inrEuc h22).comp ((fderiv ℝ h y).comp (projRight h22))
  have htd_eq : transverseDiffMap h22 (e ∘ α) (e ∘ (β ∘ h)) x y =
      (transverseDiffMap h22 (e ∘ α) (e ∘ β) x (h y)).comp B := by
    ext v
    simp only [transverseDiffMap, B, hcomp_fd, add_apply,
      ContinuousLinearMap.comp_apply, map_add, projLeft_inlEuc, projLeft_inrEuc,
      projRight_inlEuc, projRight_inrEuc, map_zero, add_zero, zero_add]
  have hB_det : LinearMap.det B.toLinearMap = LinearMap.det (fderiv ℝ h y).toLinearMap := by
    let eP : (Euc2 × Euc2) ≃ₗ[ℝ] Euc4 := (prodEucEquiv h22).toLinearEquiv
    let L2 : Euc2 →ₗ[ℝ] Euc2 := (fderiv ℝ h y).toLinearMap
    let b2 : Module.Basis (Fin 2) ℝ Euc2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let bP := b2.prod b2
    let b4' := bP.map eP
    rw [← LinearMap.det_toMatrix b4', ← LinearMap.det_toMatrix b2]
    have hBe : ∀ p : Euc2 × Euc2, B (eP p) = eP (p.1, L2 p.2) := fun p => by
      have hsymm : ((prodEucEquiv h22).symm : Euc4 →L[ℝ] Euc2 × Euc2) ((prodEucEquiv h22) p) = p :=
        (prodEucEquiv h22).symm_apply_apply p
      simp only [B, eP, L2, add_apply, ContinuousLinearMap.comp_apply,
        projLeft, projRight, inlEuc, inrEuc, ContinuousLinearEquiv.coe_toLinearEquiv,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, hsymm]
      change (prodEucEquiv h22) (p.1, 0) + (prodEucEquiv h22) (0, L2 p.2) = (prodEucEquiv h22) (p.1, L2 p.2)
      rw [← map_add]; simp
    have hM : LinearMap.toMatrix b4' b4' B.toLinearMap =
        Matrix.fromBlocks 1 0 0 (LinearMap.toMatrix b2 b2 L2) := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      change b4'.repr (B (eP (bP j))) i = _
      rw [hBe (bP j)]
      have hrepr : ∀ w : Euc2 × Euc2, b4'.repr (eP w) i = bP.repr w i := fun w => by simp [b4']
      rw [hrepr]
      rcases i with i | i <;> rcases j with j | j
      · simp only [bP, Matrix.fromBlocks_apply₁₁, Matrix.one_apply, Module.Basis.prod_apply,
          Module.Basis.prod_repr_inl]
        by_cases hij : i = j <;> simp [hij]
      · simp [bP]
      · simp [bP]
      · simp [bP, LinearMap.toMatrix_apply]
    rw [hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  have hdet_eq : LinearMap.det (transverseDiffMap h22 (e ∘ α) (e ∘ (β ∘ h)) x y).toLinearMap =
      LinearMap.det (transverseDiffMap h22 (e ∘ α) (e ∘ β) x (h y)).toLinearMap *
      LinearMap.det (fderiv ℝ h y).toLinearMap := by
    have htd_lm : (transverseDiffMap h22 (e ∘ α) (e ∘ (β ∘ h)) x y).toLinearMap =
        (transverseDiffMap h22 (e ∘ α) (e ∘ β) x (h y)).toLinearMap.comp B.toLinearMap := by
      rw [htd_eq]; rfl
    rw [htd_lm, LinearMap.det_comp, hB_det]
  set d_base := LinearMap.det (transverseDiffMap h22 (e ∘ α) (e ∘ β) x (h y)).toLinearMap
  set d_h := LinearMap.det (fderiv ℝ h y).toLinearMap
  change orient.chartSign e (α x) *
      (if 0 < LinearMap.det (transverseDiffMap h22 (e ∘ α) (e ∘ (β ∘ h)) x y).toLinearMap then (1 : ℤ)
       else if LinearMap.det (transverseDiffMap h22 (e ∘ α) (e ∘ (β ∘ h)) x y).toLinearMap < 0 then -1 else 0) =
    (if 0 < d_h then (1 : ℤ) else -1) *
      (orient.chartSign e (α x) * (if 0 < d_base then (1 : ℤ) else if d_base < 0 then -1 else 0))
  rw [hdet_eq]
  rcases lt_trichotomy d_h 0 with hd_neg | hd_zero | hd_pos
  · rcases lt_trichotomy d_base 0 with hb_neg | hb_zero | hb_pos
    · rw [ite_eq_left (mul_pos_of_neg_of_neg hb_neg hd_neg), ite_eq_right (not_lt.mpr hd_neg.le),
        ite_eq_right (not_lt.mpr hb_neg.le), ite_eq_left hb_neg]; ring
    · rw [hb_zero, zero_mul, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]; ring
    · rw [ite_eq_right (not_lt.mpr (mul_neg_of_pos_of_neg hb_pos hd_neg).le),
        ite_eq_left (mul_neg_of_pos_of_neg hb_pos hd_neg), ite_eq_right (not_lt.mpr hd_neg.le),
        ite_eq_left hb_pos]; ring
  · exact absurd hd_zero hdet_ne
  · rcases lt_trichotomy d_base 0 with hb_neg | hb_zero | hb_pos
    · rw [ite_eq_right (not_lt.mpr (mul_neg_of_neg_of_pos hb_neg hd_pos).le),
        ite_eq_left (mul_neg_of_neg_of_pos hb_neg hd_pos), ite_eq_left hd_pos,
        ite_eq_right (not_lt.mpr hb_neg.le), ite_eq_left hb_neg]; ring
    · rw [hb_zero, zero_mul, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]; ring
    · rw [ite_eq_left (mul_pos hb_pos hd_pos), ite_eq_left hd_pos, ite_eq_left hb_pos]; ring

/-- Standard basis vectors of `Euc2`. -/
def stdE0_2D : Euc2 := WithLp.toLp 2 ![1, 0]
def stdE1_2D : Euc2 := WithLp.toLp 2 ![0, 1]

lemma basisFun_euc2_eq_stdE0 : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0 = stdE0_2D := by
  ext i; fin_cases i <;> simp [stdE0_2D, EuclideanSpace.basisFun_apply]

lemma basisFun_euc2_eq_stdE1 : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 = stdE1_2D := by
  ext i; fin_cases i <;> simp [stdE1_2D, EuclideanSpace.basisFun_apply]

/-- Determinant of a 2D continuous linear map in the standard `stdE0_2D, stdE1_2D` basis. -/
lemma det_euc2_clm_eq (L : Euc2 →L[ℝ] Euc2) :
    LinearMap.det L.toLinearMap =
      L stdE0_2D 0 * L stdE1_2D 1 - L stdE1_2D 0 * L stdE0_2D 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hrepr : ∀ (v : Euc2) (i : Fin 2), b.repr v i = v i := fun v i => by
    simp [b, EuclideanSpace.basisFun_repr]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hrepr]
  change L ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0) 0 *
      L ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1) 1 -
    L ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1) 0 *
      L ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0) 1 = _
  rw [basisFun_euc2_eq_stdE0, basisFun_euc2_eq_stdE1]

/-- Continuity of `u ↦ LinearMap.det (fderiv ℝ f u).toLinearMap` on an open `C^∞` domain in `Euc2`. -/
lemma continuousOn_det_fderiv_euc2 {f : Euc2 → Euc2} {U : Set Euc2}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContinuousOn (fun u => LinearMap.det (fderiv ℝ f u).toLinearMap) U := by
  have hfd : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU (by simp)
  have heq : (fun u => LinearMap.det (fderiv ℝ f u).toLinearMap) =
      fun u => (fderiv ℝ f u) stdE0_2D 0 * (fderiv ℝ f u) stdE1_2D 1 -
        (fderiv ℝ f u) stdE1_2D 0 * (fderiv ℝ f u) stdE0_2D 1 :=
    funext fun u => det_euc2_clm_eq (fderiv ℝ f u)
  rw [heq]
  have hcomp : ∀ (i : Fin 2) (e : Euc2),
      ContinuousOn (fun u => (fderiv ℝ f u) e i) U := fun i e =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (ContinuousLinearMap.apply ℝ Euc2 e).continuous).comp_continuousOn hfd
  exact ((hcomp 0 stdE0_2D).mul (hcomp 1 stdE1_2D)).sub ((hcomp 0 stdE1_2D).mul (hcomp 1 stdE0_2D))

/-- Nonvanishing of `LinearMap.det` for a bijective `Euc2 →L[ℝ] Euc2`. -/
lemma asym_det_ne_zero_of_bijective_euc2 {L : Euc2 →L[ℝ] Euc2} (hbij : Function.Bijective L) :
    LinearMap.det L.toLinearMap ≠ 0 := by
  let eqv := LinearEquiv.ofBijective L.toLinearMap hbij
  have hunit : IsUnit L.toLinearMap :=
    ⟨⟨eqv.toLinearMap, eqv.symm.toLinearMap,
      LinearMap.ext fun x => eqv.apply_symm_apply x,
      LinearMap.ext fun x => eqv.symm_apply_apply x⟩, rfl⟩
  exact ((LinearMap.isUnit_iff_isUnit_det _).mp hunit).ne_zero

/-- On any open preconnected domain `U ⊆ Euc2`, a `C^∞` local diffeomorphism with `det(Df(u₀)) > 0`
has `det(Df(u)) > 0` everywhere on `U`. -/
lemma det_fderiv_pos_on_preconnected {f : Euc2 → Euc2} {U : Set Euc2} {u₀ : Euc2}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hf : ContDiffOn ℝ ∞ f U)
    (hbij : ∀ u ∈ U, Function.Bijective (fderiv ℝ f u))
    (hu₀ : u₀ ∈ U) (hpos : 0 < LinearMap.det (fderiv ℝ f u₀).toLinearMap) :
    ∀ u ∈ U, 0 < LinearMap.det (fderiv ℝ f u).toLinearMap := by
  intro u hu
  by_contra hle
  push Not at hle
  have hcont := continuousOn_det_fderiv_euc2 hU hf
  have h0_mem : (0 : ℝ) ∈ Set.Icc (LinearMap.det (fderiv ℝ f u).toLinearMap)
      (LinearMap.det (fderiv ℝ f u₀).toLinearMap) := ⟨hle, hpos.le⟩
  obtain ⟨w, hwU, hw0⟩ := hconn.intermediate_value hu hu₀ hcont h0_mem
  exact asym_det_ne_zero_of_bijective_euc2 (hbij w hwU) hw0

/-- On any open preconnected domain `U ⊆ Euc2`, a `C^∞` local diffeomorphism with `det(Df(u₀)) < 0`
has `det(Df(u)) < 0` everywhere on `U`. -/
lemma det_fderiv_neg_on_preconnected {f : Euc2 → Euc2} {U : Set Euc2} {u₀ : Euc2}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hf : ContDiffOn ℝ ∞ f U)
    (hbij : ∀ u ∈ U, Function.Bijective (fderiv ℝ f u))
    (hu₀ : u₀ ∈ U) (hneg : LinearMap.det (fderiv ℝ f u₀).toLinearMap < 0) :
    ∀ u ∈ U, LinearMap.det (fderiv ℝ f u).toLinearMap < 0 := by
  intro u hu
  by_contra hge
  push Not at hge
  have hcont := continuousOn_det_fderiv_euc2 hU hf
  have h0_mem : (0 : ℝ) ∈ Set.Icc (LinearMap.det (fderiv ℝ f u₀).toLinearMap)
      (LinearMap.det (fderiv ℝ f u).toLinearMap) := ⟨hneg.le, hge⟩
  obtain ⟨w, hwU, hw0⟩ := hconn.intermediate_value hu₀ hu hcont h0_mem
  exact asym_det_ne_zero_of_bijective_euc2 (hbij w hwU) hw0

/-- `mobiusNeg2D` is orientation-preserving (`det(D mobiusNeg2D u) > 0`) on `{‖u‖ ≤ 1}`. -/
lemma det_fderiv_mobiusNeg2D_pos {u : Euc2} (hu : ‖u‖ ≤ 1) :
    0 < LinearMap.det (fderiv ℝ mobiusNeg2D u).toLinearMap := by
  let U : Set Euc2 := Metric.ball (0 : Euc2) (51 / 50)
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_conn : IsPreconnected U := (convex_ball (0 : Euc2) (51 / 50)).isPreconnected
  have hf_cd : ContDiffOn ℝ ∞ mobiusNeg2D U :=
    DiscAuto2D.mobiusNeg.contDiffOn_toFun.mono fun x hx => by
      have : ‖x‖ < 51 / 50 := by simpa [U, Metric.mem_ball, dist_zero_right] using hx
      change ‖x‖ < 5 / 4; linarith
  have hf_bij : ∀ x ∈ U, Function.Bijective (fderiv ℝ mobiusNeg2D x) := fun x hx => by
    have hx' : ‖x‖ < 51 / 50 := by simpa [U, Metric.mem_ball, dist_zero_right] using hx
    have h1 : DifferentiableAt ℝ mobiusNeg2D x :=
      (hf_cd.contDiffAt (hU_open.mem_nhds hx)).differentiableAt (by simp)
    have hmx_lt : ‖mobiusNeg2D x‖ < 3 / 2 := by
      have hsq := mobiusNeg2D_norm_sq (by linarith : ‖x‖ < 3 / 2)
      have hx0 : |x 0| < 51 / 50 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0) hx'
      have hd : 0 < (x 0 + 2) ^ 2 + x 1 ^ 2 := by nlinarith [(abs_lt.mp hx0).1, sq_nonneg (x 1)]
      have hbd : ‖mobiusNeg2D x‖ ^ 2 < 9 / 4 := by
        rw [hsq, div_lt_iff₀ hd]
        have hx2 : x 0 ^ 2 + x 1 ^ 2 < (51 / 50 : ℝ) ^ 2 := by
          rw [← euc2_norm_sq_expand]; nlinarith [norm_nonneg x]
        nlinarith [(abs_lt.mp hx0).1, (abs_lt.mp hx0).2]
      nlinarith [norm_nonneg (mobiusNeg2D x)]
    have h2 : DifferentiableAt ℝ mobiusNeg2D (mobiusNeg2D x) :=
      (contDiffOn_mobiusNeg2D.contDiffAt
        ((isOpen_lt continuous_norm continuous_const).mem_nhds hmx_lt)).differentiableAt (by simp)
    have hev : (mobiusNeg2D ∘ mobiusNeg2D) =ᶠ[𝓝 x] id :=
      Filter.eventually_of_mem (hU_open.mem_nhds hx) fun y hy => by
        have hy' : ‖y‖ < 51 / 50 := by simpa [U, Metric.mem_ball, dist_zero_right] using hy
        exact mobiusNeg2D_invol (by linarith)
    have hcomp : (fderiv ℝ mobiusNeg2D (mobiusNeg2D x)).comp (fderiv ℝ mobiusNeg2D x) =
        ContinuousLinearMap.id ℝ Euc2 := by rw [← fderiv_comp x h2 h1, hev.fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ mobiusNeg2D x) := fun a b hab => by
      have ha := congrArg (fun L : Euc2 →L[ℝ] Euc2 => L a) hcomp
      have hb := congrArg (fun L : Euc2 →L[ℝ] Euc2 => L b) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hab, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hdiff0 : DifferentiableAt ℝ mobiusNeg2D 0 :=
    (hf_cd.contDiffAt (hU_open.mem_nhds (Metric.mem_ball_self (by norm_num)))).differentiableAt (by simp)
  have hcol0 : fderiv ℝ mobiusNeg2D 0 stdE0_2D = (-(3 / 4 : ℝ)) • stdE0_2D := by
    have hγ : HasDerivAt (fun t : ℝ => t • stdE0_2D) stdE0_2D (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const stdE0_2D
    have hfd0 : HasFDerivAt mobiusNeg2D (fderiv ℝ mobiusNeg2D 0) ((0 : ℝ) • stdE0_2D) := by
      rw [zero_smul]; exact hdiff0.hasFDerivAt
    have hcomp := hfd0.comp_hasDerivAt (0 : ℝ) hγ
    have hEq : (fun t : ℝ => mobiusNeg2D (t • stdE0_2D)) =
        fun t => (-(2 * t + 1) / (t + 2)) • stdE0_2D := by
      funext t; ext i; fin_cases i <;> simp [mobiusNeg2D, stdE0_2D]
      by_cases h2 : t + 2 = 0
      · simp [h2]
      · field_simp [h2]; ring
    have hsc : HasDerivAt (fun t : ℝ => -(2 * t + 1) / (t + 2)) (-(3 / 4 : ℝ)) (0 : ℝ) := by
      have hnum : HasDerivAt (fun t : ℝ => -(2 * t + 1)) (-2) (0 : ℝ) := by
        have h := (((hasDerivAt_id (0 : ℝ)).const_mul (-2)).sub_const 1)
        exact (by funext t; ring : (fun t : ℝ => (-2) * t - 1) = fun t => -(2 * t + 1)) ▸ (by simpa using h)
      have hden : HasDerivAt (fun t : ℝ => t + 2) 1 (0 : ℝ) := (hasDerivAt_id (0 : ℝ)).add_const 2
      exact (hnum.div hden (by norm_num)).congr_deriv (by norm_num)
    exact hcomp.unique (by
      change HasDerivAt (fun t : ℝ => mobiusNeg2D (t • stdE0_2D)) _ (0 : ℝ)
      rw [hEq]; exact hsc.smul_const stdE0_2D)
  have hcol1 : fderiv ℝ mobiusNeg2D 0 stdE1_2D = (-(3 / 4 : ℝ)) • stdE1_2D := by
    have hγ : HasDerivAt (fun t : ℝ => t • stdE1_2D) stdE1_2D (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const stdE1_2D
    have hfd0 : HasFDerivAt mobiusNeg2D (fderiv ℝ mobiusNeg2D 0) ((0 : ℝ) • stdE1_2D) := by
      rw [zero_smul]; exact hdiff0.hasFDerivAt
    have hcomp := hfd0.comp_hasDerivAt (0 : ℝ) hγ
    have hEq : (fun t : ℝ => mobiusNeg2D (t • stdE1_2D)) =
        fun t => (-((2 + 2 * t ^ 2) / (4 + t ^ 2))) • stdE0_2D +
          (-(3 * t) / (4 + t ^ 2)) • stdE1_2D := by
      funext t; ext i; fin_cases i <;> simp [mobiusNeg2D, stdE0_2D, stdE1_2D] <;> ring
    have h0 : HasDerivAt (fun t : ℝ => -((2 + 2 * t ^ 2) / (4 + t ^ 2))) 0 (0 : ℝ) := by
      have hn : HasDerivAt (fun t : ℝ => 2 + 2 * t ^ 2) 0 (0 : ℝ) := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 2).const_add 2
      have hd : HasDerivAt (fun t : ℝ => 4 + t ^ 2) 0 (0 : ℝ) := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_add 4
      exact (hn.div hd (by norm_num)).neg.congr_deriv (by norm_num)
    have h1 : HasDerivAt (fun t : ℝ => -(3 * t) / (4 + t ^ 2)) (-(3 / 4 : ℝ)) (0 : ℝ) := by
      have hn : HasDerivAt (fun t : ℝ => -(3 * t)) (-3) (0 : ℝ) := by
        have h := (hasDerivAt_id (0 : ℝ)).const_mul (-3)
        exact (by funext t; ring : (fun t : ℝ => (-3) * t) = fun t => -(3 * t)) ▸ (by simpa using h)
      have hd : HasDerivAt (fun t : ℝ => 4 + t ^ 2) 0 (0 : ℝ) := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_add 4
      exact (hn.div hd (by norm_num)).congr_deriv (by norm_num)
    exact hcomp.unique (by
      change HasDerivAt (fun t : ℝ => mobiusNeg2D (t • stdE1_2D)) _ (0 : ℝ)
      rw [hEq]; exact ((h0.smul_const stdE0_2D).fun_add (h1.smul_const stdE1_2D)).congr_deriv (by simp))
  have hdet0 : 0 < LinearMap.det (fderiv ℝ mobiusNeg2D 0).toLinearMap := by
    rw [det_euc2_clm_eq, hcol0, hcol1]
    simp [stdE0_2D, stdE1_2D]
  exact det_fderiv_pos_on_preconnected hU_open hU_conn hf_cd hf_bij
    (Metric.mem_ball_self (by norm_num)) hdet0 u (by rw [Metric.mem_ball, dist_zero_right]; linarith)

/-- `mobiusPos2D` is orientation-reversing (`det(D mobiusPos2D u) < 0`) on `{‖u‖ ≤ 1}`. -/
lemma det_fderiv_mobiusPos2D_neg {u : Euc2} (hu : ‖u‖ ≤ 1) :
    LinearMap.det (fderiv ℝ mobiusPos2D u).toLinearMap < 0 := by
  let U : Set Euc2 := Metric.ball (0 : Euc2) (51 / 50)
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_conn : IsPreconnected U := (convex_ball (0 : Euc2) (51 / 50)).isPreconnected
  have hf_cd : ContDiffOn ℝ ∞ mobiusPos2D U :=
    DiscAuto2D.mobiusPos.contDiffOn_toFun.mono fun x hx => by
      have : ‖x‖ < 51 / 50 := by simpa [U, Metric.mem_ball, dist_zero_right] using hx
      change ‖x‖ < 5 / 4; linarith
  have hf_bij : ∀ x ∈ U, Function.Bijective (fderiv ℝ mobiusPos2D x) := fun x hx => by
    have hx' : ‖x‖ < 51 / 50 := by simpa [U, Metric.mem_ball, dist_zero_right] using hx
    have h1 : DifferentiableAt ℝ mobiusPos2D x :=
      (hf_cd.contDiffAt (hU_open.mem_nhds hx)).differentiableAt (by simp)
    have hmx_lt : ‖mobiusPos2D x‖ < 5 / 4 := by
      have hsq := mobiusPos2D_norm_sq (by linarith : ‖x‖ < 5 / 4)
      have hx0 : |x 0| < 51 / 50 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0) hx'
      have hd : 0 < (3 - 2 * x 0) ^ 2 + 4 * x 1 ^ 2 := by nlinarith [(abs_lt.mp hx0).2, sq_nonneg (x 1)]
      have hbd : ‖mobiusPos2D x‖ ^ 2 < 25 / 16 := by
        rw [hsq, div_lt_iff₀ hd]
        have hx2 : x 0 ^ 2 + x 1 ^ 2 < (51 / 50 : ℝ) ^ 2 := by
          rw [← euc2_norm_sq_expand]; nlinarith [norm_nonneg x]
        nlinarith [(abs_lt.mp hx0).1, (abs_lt.mp hx0).2]
      nlinarith [norm_nonneg (mobiusPos2D x)]
    have h2 : DifferentiableAt ℝ mobiusPos2DInv (mobiusPos2D x) :=
      (DiscAuto2D.mobiusPos.contDiffOn_invFun.contDiffAt
        ((isOpen_lt continuous_norm continuous_const).mem_nhds hmx_lt)).differentiableAt (by simp)
    have hev : (mobiusPos2DInv ∘ mobiusPos2D) =ᶠ[𝓝 x] id :=
      Filter.eventually_of_mem (hU_open.mem_nhds hx) fun y hy => by
        have hy' : ‖y‖ < 51 / 50 := by simpa [U, Metric.mem_ball, dist_zero_right] using hy
        exact mobiusPos2D_leftInv (by linarith)
    have hcomp : (fderiv ℝ mobiusPos2DInv (mobiusPos2D x)).comp (fderiv ℝ mobiusPos2D x) =
        ContinuousLinearMap.id ℝ Euc2 := by rw [← fderiv_comp x h2 h1, hev.fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ mobiusPos2D x) := fun a b hab => by
      have ha := congrArg (fun L : Euc2 →L[ℝ] Euc2 => L a) hcomp
      have hb := congrArg (fun L : Euc2 →L[ℝ] Euc2 => L b) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hab, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hdiff0 : DifferentiableAt ℝ mobiusPos2D 0 :=
    (hf_cd.contDiffAt (hU_open.mem_nhds (Metric.mem_ball_self (by norm_num)))).differentiableAt (by simp)
  have hcol0 : fderiv ℝ mobiusPos2D 0 stdE0_2D = (5 / 9 : ℝ) • stdE0_2D := by
    have hγ : HasDerivAt (fun t : ℝ => t • stdE0_2D) stdE0_2D (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const stdE0_2D
    have hfd0 : HasFDerivAt mobiusPos2D (fderiv ℝ mobiusPos2D 0) ((0 : ℝ) • stdE0_2D) := by
      rw [zero_smul]; exact hdiff0.hasFDerivAt
    have hcomp := hfd0.comp_hasDerivAt (0 : ℝ) hγ
    have hEq : (fun t : ℝ => mobiusPos2D (t • stdE0_2D)) =
        fun t => ((3 * t - 2) / (3 - 2 * t)) • stdE0_2D := by
      funext t; ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, mobiusPos2D, stdE0_2D, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, add_zero]
        by_cases h3 : 3 - 2 * t = 0
        · simp [h3]
        · field_simp [h3]
      · simp [mobiusPos2D, stdE0_2D]
    have hsc : HasDerivAt (fun t : ℝ => (3 * t - 2) / (3 - 2 * t)) (5 / 9 : ℝ) (0 : ℝ) := by
      have hn : HasDerivAt (fun t : ℝ => 3 * t - 2) 3 (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 3).sub_const 2
      have hd : HasDerivAt (fun t : ℝ => 3 - 2 * t) (-2) (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_sub 3
      exact (hn.div hd (by norm_num)).congr_deriv (by norm_num)
    exact hcomp.unique (by
      change HasDerivAt (fun t : ℝ => mobiusPos2D (t • stdE0_2D)) _ (0 : ℝ)
      rw [hEq]; exact hsc.smul_const stdE0_2D)
  have hcol1 : fderiv ℝ mobiusPos2D 0 stdE1_2D = (-(5 / 9 : ℝ)) • stdE1_2D := by
    have hγ : HasDerivAt (fun t : ℝ => t • stdE1_2D) stdE1_2D (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const stdE1_2D
    have hfd0 : HasFDerivAt mobiusPos2D (fderiv ℝ mobiusPos2D 0) ((0 : ℝ) • stdE1_2D) := by
      rw [zero_smul]; exact hdiff0.hasFDerivAt
    have hcomp := hfd0.comp_hasDerivAt (0 : ℝ) hγ
    have hEq : (fun t : ℝ => mobiusPos2D (t • stdE1_2D)) =
        fun t => ((-6 - 6 * t ^ 2) / (9 + 4 * t ^ 2)) • stdE0_2D +
          (-(5 * t) / (9 + 4 * t ^ 2)) • stdE1_2D := by
      funext t; ext i; fin_cases i <;> simp [mobiusPos2D, stdE0_2D, stdE1_2D] <;> ring
    have h0 : HasDerivAt (fun t : ℝ => (-6 - 6 * t ^ 2) / (9 + 4 * t ^ 2)) 0 (0 : ℝ) := by
      have hn : HasDerivAt (fun t : ℝ => -6 - 6 * t ^ 2) 0 (0 : ℝ) := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 6).const_sub (-6)
      have hd : HasDerivAt (fun t : ℝ => 9 + 4 * t ^ 2) 0 (0 : ℝ) := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 4).const_add 9
      exact (hn.div hd (by norm_num)).congr_deriv (by norm_num)
    have h1 : HasDerivAt (fun t : ℝ => -(5 * t) / (9 + 4 * t ^ 2)) (-(5 / 9 : ℝ)) (0 : ℝ) := by
      have hn : HasDerivAt (fun t : ℝ => -(5 * t)) (-5) (0 : ℝ) := by
        have h := (hasDerivAt_id (0 : ℝ)).const_mul (-5)
        exact (by funext t; ring : (fun t : ℝ => (-5) * t) = fun t => -(5 * t)) ▸ (by simpa using h)
      have hd : HasDerivAt (fun t : ℝ => 9 + 4 * t ^ 2) 0 (0 : ℝ) := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 4).const_add 9
      exact (hn.div hd (by norm_num)).congr_deriv (by norm_num)
    exact hcomp.unique (by
      change HasDerivAt (fun t : ℝ => mobiusPos2D (t • stdE1_2D)) _ (0 : ℝ)
      rw [hEq]; exact ((h0.smul_const stdE0_2D).fun_add (h1.smul_const stdE1_2D)).congr_deriv (by simp))
  have hdet0 : LinearMap.det (fderiv ℝ mobiusPos2D 0).toLinearMap < 0 := by
    rw [det_euc2_clm_eq, hcol0, hcol1]
    simp [stdE0_2D, stdE1_2D]
  exact det_fderiv_neg_on_preconnected hU_open hU_conn hf_cd hf_bij
    (Metric.mem_ball_self (by norm_num)) hdet0 u (by rw [Metric.mem_ball, dist_zero_right]; linarith)

lemma det_fderiv_neg2D_pos (u : Euc2) :
    0 < LinearMap.det (fderiv ℝ (fun x : Euc2 => -x) u).toLinearMap := by
  have hfd : fderiv ℝ (fun x : Euc2 => -x) u = -ContinuousLinearMap.id ℝ Euc2 :=
    (hasFDerivAt_id u).neg.fderiv
  rw [hfd, det_euc2_clm_eq]
  simp [stdE0_2D, stdE1_2D]

lemma det_fderiv_conjEps2D_eq (ε : ℝ) (u : Euc2) :
    LinearMap.det (fderiv ℝ (conjEps2D ε) u).toLinearMap = ε := by
  let L : Euc2 →L[ℝ] Euc2 :=
    { toFun := conjEps2D ε
      map_add' := fun x y => by ext i; fin_cases i <;> simp [conjEps2D]; ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [conjEps2D]; ring
      cont := by
        have h : Continuous (fun x : Euc2 => fun i : Fin 2 => ![x 0, ε * x 1] i) :=
          continuous_pi fun i => by
            fin_cases i
            · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
            · exact continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp h }
  have hfd : fderiv ℝ (conjEps2D ε) u = L := L.hasFDerivAt.fderiv
  rw [hfd, det_euc2_clm_eq]
  change conjEps2D ε stdE0_2D 0 * conjEps2D ε stdE1_2D 1 -
    conjEps2D ε stdE1_2D 0 * conjEps2D ε stdE0_2D 1 = ε
  simp [conjEps2D, stdE0_2D, stdE1_2D]

lemma det_fderiv_smul_pos {c : ℝ} (hc : c ≠ 0) (u : Euc2) :
    0 < LinearMap.det (fderiv ℝ (fun x : Euc2 => c • x) u).toLinearMap := by
  have hfd : fderiv ℝ (fun x : Euc2 => c • x) u = c • ContinuousLinearMap.id ℝ Euc2 :=
    ((hasFDerivAt_id u).const_smul c).fderiv
  rw [hfd, det_euc2_clm_eq]
  simp [stdE0_2D, stdE1_2D]
  exact hc

lemma det_fderiv_affInv2D_pos (c : Euc2) {r : ℝ} (hr : 0 < r) (u : Euc2) :
    0 < LinearMap.det (fderiv ℝ (fun x : Euc2 => r⁻¹ • (x - c)) u).toLinearMap := by
  have hfd : fderiv ℝ (fun x : Euc2 => r⁻¹ • (x - c)) u = r⁻¹ • ContinuousLinearMap.id ℝ Euc2 :=
    (((hasFDerivAt_id u).sub_const c).const_smul r⁻¹).fderiv
  rw [hfd, det_euc2_clm_eq]
  simp [stdE0_2D, stdE1_2D]
  exact hr.ne'

end OrientationSignTransport

/-! ## Part 2 — Smooth Collar Injectivity, Radial Zoom & Triple-Free Parallel Offsets -/

section CollarInjectivityAndRadZoom

/-- Every `SmoothCap4D b` is globally injective on a collar `{r₁ ≤ ‖u‖ ≤ 1} × D²` against ALL of
`StandardHandle`. -/
lemma SmoothCap4D.exists_collar_inj
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) :
    ∃ r₁ : ℝ, 1 / 2 < r₁ ∧ r₁ < 1 ∧
      ∀ p q : StandardHandle, r₁ ≤ ‖(p.1 : Euc2)‖ → C.disc.framing p = C.disc.framing q → p = q := by
  classical
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ p q : StandardHandle,
      (1 - 1 / ((n : ℝ) + 3)) ≤ ‖(p.1 : Euc2)‖ ∧ C.disc.framing p = C.disc.framing q ∧ p ≠ q := fun n => by
    have hgt : (1 / 2 : ℝ) < 1 - 1 / ((n : ℝ) + 3) := by
      have : 1 / ((n : ℝ) + 3) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    have hlt : 1 - 1 / ((n : ℝ) + 3) < 1 := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
      linarith
    exact hno (1 - 1 / ((n : ℝ) + 3)) hgt hlt
  choose p q hp_ge hpq_eq hpq_ne using hseq
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨⟨p₀, q₀⟩, -, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.tendsto_subseq (x := fun n => (p n, q n)) (fun _ => mem_univ _)
  have hp_lim : Tendsto (p ∘ φ) atTop (𝓝 p₀) := (continuous_fst.tendsto _).comp hφ_lim
  have hq_lim : Tendsto (q ∘ φ) atTop (𝓝 q₀) := (continuous_snd.tendsto _).comp hφ_lim
  have hp₀_norm : ‖(p₀.1 : Euc2)‖ = 1 := by
    have hle : ‖(p₀.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p₀.1.2
    have hge : 1 ≤ ‖(p₀.1 : Euc2)‖ := by
      have h1 : Tendsto (fun n : ℕ => 1 - 1 / (((φ n : ℕ) : ℝ) + 3)) atTop (𝓝 (1 - 0)) := by
        have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 3)) atTop (𝓝 0) :=
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)).congr fun k => by
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]; ring_nf
        exact tendsto_const_nhds.sub (h0.comp hφ_mono.tendsto_atTop)
      rw [sub_zero] at h1
      have h2 : Tendsto (fun n : ℕ => ‖((p (φ n)).1 : Euc2)‖) atTop (𝓝 ‖(p₀.1 : Euc2)‖) :=
        ((continuous_norm.comp (continuous_subtype_val.comp continuous_fst)).tendsto _).comp hp_lim
      exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun n => hp_ge (φ n))
    exact le_antisymm hle hge
  have hpq₀_eq : C.disc.framing p₀ = C.disc.framing q₀ := by
    have h1 : Tendsto (fun n => C.disc.framing (p (φ n))) atTop (𝓝 (C.disc.framing p₀)) :=
      (C.disc.framing.continuous.tendsto _).comp hp_lim
    have h2 : Tendsto (fun n => C.disc.framing (q (φ n))) atTop (𝓝 (C.disc.framing q₀)) :=
      (C.disc.framing.continuous.tendsto _).comp hq_lim
    have h1' : Tendsto (fun n => C.disc.framing (q (φ n))) atTop (𝓝 (C.disc.framing p₀)) :=
      h1.congr fun n => hpq_eq (φ n)
    exact tendsto_nhds_unique h1' h2
  have hq₀_norm : ‖(q₀.1 : Euc2)‖ = 1 := by
    by_contra hne
    have hlt : ‖(q₀.1 : Euc2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp q₀.1.2) hne
    have hp₀_bdy : C.disc.framing p₀ ∈ Set.range b.map :=
      ⟨⟨p₀, mem_sphere_zero_iff_norm.mpr hp₀_norm⟩, (C.disc.agrees_boundary _).symm⟩
    exact Set.disjoint_left.mp C.open_disj_bdy ⟨q₀, mem_ball_zero_iff.mpr hlt, hpq₀_eq.symm⟩ hp₀_bdy
  have hpq₀ : p₀ = q₀ := by
    let pA : attachingRegion := ⟨p₀, mem_sphere_zero_iff_norm.mpr hp₀_norm⟩
    let qA : attachingRegion := ⟨q₀, mem_sphere_zero_iff_norm.mpr hq₀_norm⟩
    have hbEq : b.map pA = b.map qA := by
      rw [← C.disc.agrees_boundary pA, ← C.disc.agrees_boundary qA]; exact hpq₀_eq
    exact congrArg Subtype.val (b.isEmbedding.injective hbEq)
  obtain ⟨U, hU, hinj⟩ := C.disc.locally_injective p₀
  have hpU : ∀ᶠ n in atTop, p (φ n) ∈ U := hp_lim.eventually hU
  have hqU : ∀ᶠ n in atTop, q (φ n) ∈ U := (hpq₀ ▸ hq_lim).eventually hU
  obtain ⟨n, hpn, hqn⟩ := (hpU.and hqU).exists
  exact hpq_ne (φ n) (hinj hpn hqn (hpq_eq (φ n)))

/-- Global `C^∞` orientation-preserving radial zoom on `Euc2` fixing `S¹` identically:
`radZoom2D a u = √(a / (1 + (a - 1) ‖u‖²)) • u` for `1 ≤ a`. -/
def radZoom2D (a : ℝ) (u : Euc2) : Euc2 :=
  Real.sqrt (a / (1 + (a - 1) * ‖u‖ ^ 2)) • u

/-- Smooth inverse of `radZoom2D a` on `{w | (a - 1) ‖w‖² < a}` (strictly containing `ClosedD2`). -/
def radZoomInv2D (a : ℝ) (w : Euc2) : Euc2 :=
  Real.sqrt (1 / (a - (a - 1) * ‖w‖ ^ 2)) • w

lemma radZoom2D_denom_pos {a : ℝ} (ha : 1 ≤ a) (u : Euc2) :
    0 < 1 + (a - 1) * ‖u‖ ^ 2 := by
  have : 0 ≤ (a - 1) * ‖u‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  linarith

lemma radZoom2D_norm_sq {a : ℝ} (ha : 1 ≤ a) (u : Euc2) :
    ‖radZoom2D a u‖ ^ 2 = (a * ‖u‖ ^ 2) / (1 + (a - 1) * ‖u‖ ^ 2) := by
  have hd := radZoom2D_denom_pos ha u
  have hpos : 0 < a / (1 + (a - 1) * ‖u‖ ^ 2) := div_pos (by linarith) hd
  unfold radZoom2D
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt hpos.le, div_mul_eq_mul_div]

lemma radZoom2D_one_sub_norm_sq {a : ℝ} (ha : 1 ≤ a) (u : Euc2) :
    1 - ‖radZoom2D a u‖ ^ 2 = (1 - ‖u‖ ^ 2) / (1 + (a - 1) * ‖u‖ ^ 2) := by
  have hd := radZoom2D_denom_pos ha u
  rw [radZoom2D_norm_sq ha u]; field_simp [hd.ne']; ring

lemma radZoom2D_norm_le_one_iff {a : ℝ} (ha : 1 ≤ a) (u : Euc2) :
    ‖radZoom2D a u‖ ≤ 1 ↔ ‖u‖ ≤ 1 := by
  have hd := radZoom2D_denom_pos ha u
  have h := radZoom2D_one_sub_norm_sq ha u
  constructor <;> intro hle
  · have hnn : 0 ≤ (1 - ‖u‖ ^ 2) / (1 + (a - 1) * ‖u‖ ^ 2) := by
      rw [← h]; nlinarith [norm_nonneg (radZoom2D a u)]
    have hnum : 0 ≤ 1 - ‖u‖ ^ 2 := (div_nonneg_iff.mp hnn).resolve_right (fun hc => by linarith [hc.2]) |>.1
    nlinarith [norm_nonneg u]
  · have hnn : 0 ≤ 1 - ‖radZoom2D a u‖ ^ 2 := by
      rw [h]; exact div_nonneg (by nlinarith [norm_nonneg u]) hd.le
    nlinarith [norm_nonneg (radZoom2D a u)]

lemma radZoom2D_norm_lt_one_iff {a : ℝ} (ha : 1 ≤ a) (u : Euc2) :
    ‖radZoom2D a u‖ < 1 ↔ ‖u‖ < 1 := by
  have hd := radZoom2D_denom_pos ha u
  have h := radZoom2D_one_sub_norm_sq ha u
  constructor <;> intro hlt
  · have hpos : 0 < (1 - ‖u‖ ^ 2) / (1 + (a - 1) * ‖u‖ ^ 2) := by
      rw [← h]; nlinarith [norm_nonneg (radZoom2D a u)]
    have hnum : 0 < 1 - ‖u‖ ^ 2 := (div_pos_iff.mp hpos).resolve_right (fun hc => by linarith [hc.2]) |>.1
    nlinarith [norm_nonneg u]
  · have hpos : 0 < 1 - ‖radZoom2D a u‖ ^ 2 := by
      rw [h]; exact div_pos (by nlinarith [norm_nonneg u]) hd
    nlinarith [norm_nonneg (radZoom2D a u)]

lemma radZoom2D_eq_self_of_norm_eq_one {a : ℝ} (ha : 1 ≤ a) {u : Euc2} (hu : ‖u‖ = 1) :
    radZoom2D a u = u := by
  unfold radZoom2D
  rw [hu, one_pow, mul_one, show 1 + (a - 1) = a by ring, div_self (by linarith), Real.sqrt_one, one_smul]

lemma radZoom2D_leftInv {a : ℝ} (ha : 1 ≤ a) (u : Euc2) :
    radZoomInv2D a (radZoom2D a u) = u := by
  have hd := radZoom2D_denom_pos ha u
  have hden : a - (a - 1) * ‖radZoom2D a u‖ ^ 2 = a / (1 + (a - 1) * ‖u‖ ^ 2) := by
    rw [radZoom2D_norm_sq ha u]; field_simp [hd.ne']; ring
  unfold radZoomInv2D
  rw [hden]
  unfold radZoom2D
  rw [smul_smul, ← Real.sqrt_mul (by positivity)]
  have hprod : 1 / (a / (1 + (a - 1) * ‖u‖ ^ 2)) * (a / (1 + (a - 1) * ‖u‖ ^ 2)) = 1 := by
    field_simp [(by linarith : a ≠ 0), hd.ne']
  rw [hprod, Real.sqrt_one, one_smul]

lemma radZoom2D_rightInv {a : ℝ} (ha : 1 ≤ a) {w : Euc2} (hw : (a - 1) * ‖w‖ ^ 2 < a) :
    radZoom2D a (radZoomInv2D a w) = w := by
  have hd : 0 < a - (a - 1) * ‖w‖ ^ 2 := by linarith
  have hnw : ‖radZoomInv2D a w‖ ^ 2 = ‖w‖ ^ 2 / (a - (a - 1) * ‖w‖ ^ 2) := by
    unfold radZoomInv2D
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity), one_div, inv_mul_eq_div]
  have hden : 1 + (a - 1) * ‖radZoomInv2D a w‖ ^ 2 = a / (a - (a - 1) * ‖w‖ ^ 2) := by
    rw [hnw]; field_simp [hd.ne']; ring
  unfold radZoom2D
  rw [hden]
  unfold radZoomInv2D
  rw [smul_smul, ← Real.sqrt_mul (by positivity)]
  have hprod : a / (a / (a - (a - 1) * ‖w‖ ^ 2)) * (1 / (a - (a - 1) * ‖w‖ ^ 2)) = 1 := by
    field_simp [(by linarith : a ≠ 0), hd.ne']
  rw [hprod, Real.sqrt_one, one_smul]

lemma contDiff_radZoom2D {a : ℝ} (ha : 1 ≤ a) : ContDiff ℝ ∞ (radZoom2D a) := by
  unfold radZoom2D
  have hsq : ContDiff ℝ ∞ (fun u : Euc2 => ‖u‖ ^ 2) := by
    have hEq : (fun u : Euc2 => ‖u‖ ^ 2) = fun u => u 0 ^ 2 + u 1 ^ 2 := funext euc2_norm_sq_expand
    rw [hEq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  have hfrac : ContDiff ℝ ∞ (fun u : Euc2 => a / (1 + (a - 1) * ‖u‖ ^ 2)) :=
    contDiff_const.div (contDiff_const.add (contDiff_const.mul hsq)) fun u => (radZoom2D_denom_pos ha u).ne'
  exact (hfrac.sqrt fun u => (div_pos (by linarith) (radZoom2D_denom_pos ha u)).ne').smul contDiff_id

lemma contDiffOn_radZoomInv2D {a : ℝ} (_ha : 1 ≤ a) :
    ContDiffOn ℝ ∞ (radZoomInv2D a) {w : Euc2 | (a - 1) * ‖w‖ ^ 2 < a} := by
  unfold radZoomInv2D
  let U : Set Euc2 := {w : Euc2 | (a - 1) * ‖w‖ ^ 2 < a}
  have hsq : ContDiffOn ℝ ∞ (fun w : Euc2 => ‖w‖ ^ 2) U := by
    have hEq : (fun w : Euc2 => ‖w‖ ^ 2) = fun w => w 0 ^ 2 + w 1 ^ 2 := funext euc2_norm_sq_expand
    rw [hEq]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)).contDiffOn
  have hfrac : ContDiffOn ℝ ∞ (fun w : Euc2 => 1 / (a - (a - 1) * ‖w‖ ^ 2)) U :=
    contDiffOn_const.div (contDiffOn_const.sub (contDiffOn_const.mul hsq)) fun w hw => by
      have : (a - 1) * ‖w‖ ^ 2 < a := hw; linarith
  exact (hfrac.sqrt fun w hw => by
    have : (a - 1) * ‖w‖ ^ 2 < a := hw; exact (div_pos zero_lt_one (by linarith)).ne').smul contDiffOn_id

lemma radZoom2D_bijective_fderiv {a : ℝ} (ha : 1 ≤ a) (u : Euc2) :
    Function.Bijective (fderiv ℝ (radZoom2D a) u) := by
  have hU_open : IsOpen {w : Euc2 | (a - 1) * ‖w‖ ^ 2 < a} :=
    isOpen_lt (continuous_const.mul (continuous_norm.pow 2)) continuous_const
  have hmem : (a - 1) * ‖radZoom2D a u‖ ^ 2 < a := by
    have hd := radZoom2D_denom_pos ha u
    have hden : a - (a - 1) * ‖radZoom2D a u‖ ^ 2 = a / (1 + (a - 1) * ‖u‖ ^ 2) := by
      rw [radZoom2D_norm_sq ha u]; field_simp [hd.ne']; ring
    have hpos : 0 < a / (1 + (a - 1) * ‖u‖ ^ 2) := div_pos (by linarith) hd
    linarith
  have h1 : DifferentiableAt ℝ (radZoom2D a) u := (contDiff_radZoom2D ha).differentiable (by simp) u
  have h2 : DifferentiableAt ℝ (radZoomInv2D a) (radZoom2D a u) :=
    ((contDiffOn_radZoomInv2D ha).contDiffAt (hU_open.mem_nhds hmem)).differentiableAt (by simp)
  have hcomp : (fderiv ℝ (radZoomInv2D a) (radZoom2D a u)).comp (fderiv ℝ (radZoom2D a) u) =
      ContinuousLinearMap.id ℝ Euc2 := by
    rw [← fderiv_comp u h2 h1, show radZoomInv2D a ∘ radZoom2D a = id from funext (radZoom2D_leftInv ha), fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (radZoom2D a) u) := fun x y hxy => by
    have hx := congrArg (fun L : Euc2 →L[ℝ] Euc2 => L x) hcomp
    have hy := congrArg (fun L : Euc2 →L[ℝ] Euc2 => L y) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
    rw [← hx, hxy, hy]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma det_fderiv_radZoom2D_pos {a : ℝ} (ha : 1 ≤ a) (u : Euc2) :
    0 < LinearMap.det (fderiv ℝ (radZoom2D a) u).toLinearMap := by
  have hfd0 : fderiv ℝ (radZoom2D a) 0 = Real.sqrt a • ContinuousLinearMap.id ℝ Euc2 := by
    have hsc_diff : DifferentiableAt ℝ (fun x : Euc2 => Real.sqrt (a / (1 + (a - 1) * ‖x‖ ^ 2))) 0 := by
      have hsq : ContDiff ℝ ∞ (fun x : Euc2 => ‖x‖ ^ 2) := by
        have hEq : (fun x : Euc2 => ‖x‖ ^ 2) = fun x => x 0 ^ 2 + x 1 ^ 2 := funext euc2_norm_sq_expand
        rw [hEq]
        exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
      have hfrac : ContDiff ℝ ∞ (fun x : Euc2 => a / (1 + (a - 1) * ‖x‖ ^ 2)) :=
        contDiff_const.div (contDiff_const.add (contDiff_const.mul hsq)) fun x => (radZoom2D_denom_pos ha x).ne'
      exact (hfrac.sqrt fun x => (div_pos (by linarith) (radZoom2D_denom_pos ha x)).ne').differentiable (by simp) 0
    have hsm := hsc_diff.hasFDerivAt.smul (hasFDerivAt_id (0 : Euc2))
    exact (hsm.congr_fderiv (by ext v; simp)).fderiv
  have hdet0 : 0 < LinearMap.det (fderiv ℝ (radZoom2D a) 0).toLinearMap := by
    rw [hfd0, det_euc2_clm_eq]
    simp only [smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply,
      smul_eq_mul, stdE0_2D, stdE1_2D, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, sub_zero]
    have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt (by linarith)
    linarith
  exact det_fderiv_pos_on_preconnected isOpen_univ isPreconnected_univ
    (contDiff_radZoom2D ha).contDiffOn (fun x _ => radZoom2D_bijective_fderiv ha x)
    (mem_univ 0) hdet0 u (mem_univ u)

lemma radZoom2D_norm_gt_of_ge_half {r₁ : ℝ} (hr₁0 : 0 ≤ r₁) (hr₁ : r₁ < 1)
    {a : ℝ} (ha1 : 1 ≤ a) (ha : 4 / (1 - r₁ ^ 2) ≤ a) {u : Euc2} (hu : 1 / 2 ≤ ‖u‖) :
    r₁ < ‖radZoom2D a u‖ := by
  have h1r : 0 < 1 - r₁ ^ 2 := by nlinarith
  have ha_mul : 4 ≤ a * (1 - r₁ ^ 2) := (div_le_iff₀ h1r).mp ha
  have hd := radZoom2D_denom_pos ha1 u
  have hsq_gt : r₁ ^ 2 < ‖radZoom2D a u‖ ^ 2 := by
    rw [radZoom2D_norm_sq ha1 u, lt_div_iff₀ hd]
    have hu2 : 1 / 4 ≤ ‖u‖ ^ 2 := by nlinarith
    have hcoeff : 4 ≤ a * (1 - r₁ ^ 2) + r₁ ^ 2 := by nlinarith
    nlinarith
  nlinarith [norm_nonneg (radZoom2D a u)]

/-- Global `C^∞` 4D lift `(u, v) ↦ (radZoom2D a u, v)`. -/
def radZoom4D (a : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (radZoom2D a (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)

lemma contDiff_radZoom4D {a : ℝ} (ha : 1 ≤ a) : ContDiff ℝ ∞ (radZoom4D a) :=
  euc2ProdToEuc4CLM.contDiff.comp (((contDiff_radZoom2D ha).comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)

lemma radZoom4D_bijective_fderiv {a : ℝ} (ha : 1 ≤ a) (z : Euc4) :
    Function.Bijective (fderiv ℝ (radZoom4D a) z) := by
  let gInv : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (radZoomInv2D a (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)
  have hU_open : IsOpen {w : Euc4 | (a - 1) * ‖(euc4ToEuc2Prod w).1‖ ^ 2 < a} :=
    isOpen_lt (continuous_const.mul ((continuous_norm.comp euc4FstCLM.continuous).pow 2)) continuous_const
  have hmem : (a - 1) * ‖(euc4ToEuc2Prod (radZoom4D a z)).1‖ ^ 2 < a := by
    simp only [radZoom4D, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hd := radZoom2D_denom_pos ha (euc4ToEuc2Prod z).1
    have hden : a - (a - 1) * ‖radZoom2D a (euc4ToEuc2Prod z).1‖ ^ 2 =
        a / (1 + (a - 1) * ‖(euc4ToEuc2Prod z).1‖ ^ 2) := by
      rw [radZoom2D_norm_sq ha]; field_simp [hd.ne']; ring
    have hpos : 0 < a / (1 + (a - 1) * ‖(euc4ToEuc2Prod z).1‖ ^ 2) := div_pos (by linarith) hd
    linarith
  have h1 : DifferentiableAt ℝ (radZoom4D a) z := (contDiff_radZoom4D ha).differentiable (by simp) z
  have h2 : DifferentiableAt ℝ gInv (radZoom4D a z) := by
    have hcd : ContDiffOn ℝ ∞ gInv {w : Euc4 | (a - 1) * ‖(euc4ToEuc2Prod w).1‖ ^ 2 < a} :=
      euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
        (((contDiffOn_radZoomInv2D ha).comp euc4FstCLM.contDiff.contDiffOn fun _ hw => hw).prodMk
          euc4SndCLM.contDiff.contDiffOn)
    exact (hcd.contDiffAt (hU_open.mem_nhds hmem)).differentiableAt (by simp)
  have hcomp : (fderiv ℝ gInv (radZoom4D a z)).comp (fderiv ℝ (radZoom4D a) z) =
      ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z h2 h1]
    have hid : gInv ∘ radZoom4D a = id := funext fun x => by
      simp [gInv, radZoom4D, euc4ToEuc2Prod_euc2ProdToEuc4, radZoom2D_leftInv ha, euc2ProdToEuc4_euc4ToEuc2Prod]
    rw [hid, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (radZoom4D a) z) := fun x y hxy => by
    have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hcomp
    have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
    rw [← hx, hxy, hy]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Radial-zoom reparametrization of `C : SmoothCap4D b`, fixing the boundary `b`, range, open
interior, and all double-point signs identically! -/
def SmoothCap4D.radZoom
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {a : ℝ} (ha : 1 ≤ a) : SmoothCap4D b := by
  let fH : StandardHandle → StandardHandle := fun p =>
    (⟨radZoom2D a p.1.1, mem_closedBall_zero_iff.mpr ((radZoom2D_norm_le_one_iff ha p.1.1).mpr
      (mem_closedBall_zero_iff.mp p.1.2))⟩, p.2)
  have hfH_eq : ∀ p : StandardHandle, radZoom4D a (handleToEuc4 p) = handleToEuc4 (fH p) := fun p => by
    simp [radZoom4D, fH, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hfH_cont : Continuous fH :=
    (((contDiff_radZoom2D ha).continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      continuous_snd
  have hfH_inj : Function.Injective fH := fun p₁ p₂ h => by
    have h1 : radZoom2D a p₁.1.1 = radZoom2D a p₂.1.1 := by simpa [fH] using congrArg (fun q : StandardHandle => (q.1 : Euc2)) h
    have h2 : p₁.2 = p₂.2 := by simpa [fH] using congrArg Prod.snd h
    have hu : p₁.1.1 = p₂.1.1 := by
      have := congrArg (radZoomInv2D a) h1
      rwa [radZoom2D_leftInv ha, radZoom2D_leftInv ha] at this
    exact Prod.ext (Subtype.ext hu) h2
  exact
    { disc :=
        { framing := C.disc.framing.comp ⟨fH, hfH_cont⟩
          agrees_boundary := fun p => by
            change C.disc.framing (fH p.1) = b.map p
            have hEq : fH p.1 = p.1 := Prod.ext
              (Subtype.ext (radZoom2D_eq_self_of_norm_eq_one ha (mem_sphere_zero_iff_norm.mp p.2))) rfl
            rw [hEq]; exact C.disc.agrees_boundary p
          disjoint_K := C.disc.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨fH p, rfl⟩)
          locally_injective := fun p => by
            obtain ⟨U, hU, hinj⟩ := C.disc.locally_injective (fH p)
            exact ⟨fH ⁻¹' U, hfH_cont.continuousAt.preimage_mem_nhds hU,
              fun x hx y hy hxy => hfH_inj (hinj hx hy hxy)⟩
          extMap := C.disc.extMap ∘ radZoom4D a
          contMDiff_extMap := C.disc.contMDiff_extMap.comp (contDiff_radZoom4D ha).contMDiff
          extMap_eq := fun p => by
            change C.disc.extMap (radZoom4D a (handleToEuc4 p)) = C.disc.framing (fH p)
            rw [hfH_eq p, C.disc.extMap_eq] }
      bij_fderiv := fun p => by
        let e := chartAt Euc4 (C.disc.extMap (radZoom4D a (handleToEuc4 p)))
        have h1 : DifferentiableAt ℝ (e ∘ C.disc.extMap) (radZoom4D a (handleToEuc4 p)) := by
          have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (C.disc.extMap (radZoom4D a (handleToEuc4 p))) :=
            (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (e.open_source.mem_nhds (mem_chart_source Euc4 _))
          exact (contMDiffAt_iff_contDiffAt.mp (hch.comp _ C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
        have h2 : DifferentiableAt ℝ (radZoom4D a) (handleToEuc4 p) :=
          (contDiff_radZoom4D ha).differentiable (by simp) _
        change Function.Bijective (fderiv ℝ ((e ∘ C.disc.extMap) ∘ radZoom4D a) (handleToEuc4 p))
        rw [fderiv_comp (handleToEuc4 p) h1 h2]
        have hb := C.bij_fderiv (fH p)
        rw [← hfH_eq p] at hb
        exact hb.comp (radZoom4D_bijective_fderiv ha (handleToEuc4 p))
      open_disj_bdy := by
        refine C.open_disj_bdy.mono_left ?_
        rintro _ ⟨p, hp, rfl⟩
        exact ⟨fH p, mem_ball_zero_iff.mpr ((radZoom2D_norm_lt_one_iff ha p.1.1).mpr (mem_ball_zero_iff.mp hp)), rfl⟩ }

lemma SmoothCap4D.radZoom_range_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) {a : ℝ} (ha : 1 ≤ a) :
    Set.range (C.radZoom ha).disc.framing = Set.range C.disc.framing := by
  ext y; constructor
  · rintro ⟨p, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨q, rfl⟩
    have hq1 : ‖(q.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2
    have hq_dom : (a - 1) * ‖(q.1 : Euc2)‖ ^ 2 < a := by
      have hsq : ‖(q.1 : Euc2)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (q.1 : Euc2)]
      nlinarith
    let u := radZoomInv2D a q.1.1
    have hfu : radZoom2D a u = q.1.1 := radZoom2D_rightInv ha hq_dom
    have hu1 : ‖u‖ ≤ 1 := (radZoom2D_norm_le_one_iff ha u).mp (hfu.symm ▸ hq1)
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1⟩, q.2)
    refine ⟨p, ?_⟩
    change C.disc.framing (⟨radZoom2D a u, _⟩, q.2) = C.disc.framing q
    congr 1; apply Prod.ext; · exact Subtype.ext hfu
    · rfl

lemma SmoothCap4D.radZoom_open_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) {a : ℝ} (ha : 1 ≤ a) :
    (C.radZoom ha).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
  ext y; constructor
  · rintro ⟨p, hp, rfl⟩
    let q : StandardHandle := (⟨radZoom2D a p.1.1, mem_closedBall_zero_iff.mpr
      ((radZoom2D_norm_le_one_iff ha p.1.1).mpr (mem_closedBall_zero_iff.mp p.1.2))⟩, p.2)
    exact ⟨q, mem_ball_zero_iff.mpr ((radZoom2D_norm_lt_one_iff ha p.1.1).mpr (mem_ball_zero_iff.mp hp)), rfl⟩
  · rintro ⟨q, hq, rfl⟩
    have hq1 : ‖(q.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hq
    have hq_dom : (a - 1) * ‖(q.1 : Euc2)‖ ^ 2 < a := by
      have hsq : ‖(q.1 : Euc2)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (q.1 : Euc2)]
      nlinarith
    let u := radZoomInv2D a q.1.1
    have hfu : radZoom2D a u = q.1.1 := radZoom2D_rightInv ha hq_dom
    have hu1 : ‖u‖ < 1 := (radZoom2D_norm_lt_one_iff ha u).mp (hfu.symm ▸ hq1)
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, q.2)
    refine ⟨p, mem_ball_zero_iff.mpr hu1, ?_⟩
    change C.disc.framing (⟨radZoom2D a u, _⟩, q.2) = C.disc.framing q
    congr 1; apply Prod.ext; · exact Subtype.ext hfu
    · rfl

/-- `SmoothCap4D.radZoom` preserves core intersection signs, finiteness, and triple-freeness. -/
lemma SmoothCap4D.radZoom_core_props
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {a : ℝ} (ha : 1 ≤ a) :
    (∀ u : Euc2, discCoreMap4D (C.radZoom ha).disc u = discCoreMap4D C.disc (radZoom2D a u)) ∧
    (∀ u v : ClosedD2, (C.radZoom ha).disc.core u = (C.radZoom ha).disc.core v →
      manifoldTransverseSign4D orient (discCoreMap4D (C.radZoom ha).disc) (discCoreMap4D (C.radZoom ha).disc) u.1 v.1 =
        manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) (radZoom2D a u.1) (radZoom2D a v.1)) := by
  have hcore : ∀ u : Euc2, discCoreMap4D (C.radZoom ha).disc u = discCoreMap4D C.disc (radZoom2D a u) := fun u => by
    simp [discCoreMap4D, SmoothCap4D.radZoom, radZoom4D, euc4ToEuc2Prod_euc2ProdToEuc4]
  refine ⟨hcore, fun u v hEq => ?_⟩
  have hfun : discCoreMap4D (C.radZoom ha).disc = discCoreMap4D C.disc ∘ radZoom2D a := funext hcore
  rw [hfun]
  have hdiff_r : ∀ w : Euc2, DifferentiableAt ℝ (radZoom2D a) w := fun w =>
    (contDiff_radZoom2D ha).differentiable (by simp) w
  have hdet_pos : ∀ w : Euc2, 0 < LinearMap.det (fderiv ℝ (radZoom2D a) w).toLinearMap :=
    fun w => det_fderiv_radZoom2D_pos ha w
  have hC_diff : ∀ (m : M) (w : Euc2), discCoreMap4D C.disc w ∈ (chartAt Euc4 m).source →
      DifferentiableAt ℝ (chartAt Euc4 m ∘ discCoreMap4D C.disc) w := fun m w hm => by
    let e := chartAt Euc4 m
    have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (discCoreMap4D C.disc w) :=
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds hm)
    have hcm : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C.disc) w :=
      C.disc.contMDiff_extMap.contMDiffAt.comp w
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp (hch.comp w hcm)).differentiableAt (by simp)
  have hEq_core : discCoreMap4D C.disc (radZoom2D a u.1) = discCoreMap4D C.disc (radZoom2D a v.1) := by
    rw [← hcore u.1, ← hcore v.1]
    change (C.radZoom ha).disc.extMap (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) =
      (C.radZoom ha).disc.extMap (handleToEuc4 (v, ⟨0, mem_closedBall_self zero_le_one⟩))
    rw [(C.radZoom ha).disc.extMap_eq, (C.radZoom ha).disc.extMap_eq]
    exact hEq
  rw [manifoldTransverseSign4D_comp_diffeo_left orient
    (hC_diff _ (radZoom2D a u.1) (mem_chart_source Euc4 _))
    (hdiff_r u.1) (hdet_pos u.1).ne',
    ite_eq_left (hdet_pos u.1), one_mul]
  rw [manifoldTransverseSign4D_comp_diffeo_right orient
    (hC_diff _ (radZoom2D a v.1) (hEq_core ▸ mem_chart_source Euc4 _))
    (hdiff_r v.1) (hdet_pos v.1).ne',
    ite_eq_left (hdet_pos v.1), one_mul]

/-- Every `SmoothCap4D b` admits a radial-zoom reparametrization `C' = C.radZoom ha` that is
globally collar-injective on `{1/2 ≤ ‖u‖ ≤ 1} × D²` against ALL of `StandardHandle`, preserving
range, open interior, transverse self-intersections, finiteness, and triple-freeness! -/
lemma SmoothCap4D.exists_collar_inj_half
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (htransv : ∀ x y : ClosedD2, x ≠ y → C.disc.core x = C.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) x.1 y.1 ≠ 0)
    (hfin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}.Finite)
    (hnt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z → C.disc.core x = C.disc.core y →
      C.disc.core x ≠ C.disc.core z) :
    ∃ (a : ℝ) (ha : 1 ≤ a),
      let C' := C.radZoom ha
      (∀ p q : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc2)‖ → C'.disc.framing p = C'.disc.framing q → p = q) ∧
      (∀ x y : ClosedD2, x ≠ y → C'.disc.core x = C'.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.core p.1 = C'.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z → C'.disc.core x = C'.disc.core y →
        C'.disc.core x ≠ C'.disc.core z) := by
  obtain ⟨r₁, hr₁_lo, hr₁_hi, hcol⟩ := C.exists_collar_inj
  let a : ℝ := max 1 (4 / (1 - r₁ ^ 2))
  have ha : 1 ≤ a := le_max_left _ _
  have ha_ge : 4 / (1 - r₁ ^ 2) ≤ a := le_max_right _ _
  let C' := C.radZoom ha
  let rz : ClosedD2 → ClosedD2 := fun u =>
    ⟨radZoom2D a u.1, mem_closedBall_zero_iff.mpr ((radZoom2D_norm_le_one_iff ha u.1).mpr
      (mem_closedBall_zero_iff.mp u.2))⟩
  have hrz_inj : Function.Injective rz := fun u v h => Subtype.ext <| by
    have h1 : radZoom2D a u.1 = radZoom2D a v.1 := congrArg Subtype.val h
    have h2 := congrArg (radZoomInv2D a) h1
    rwa [radZoom2D_leftInv ha, radZoom2D_leftInv ha] at h2
  have hcore_rz : ∀ u : ClosedD2, C'.disc.core u = C.disc.core (rz u) := fun _ => rfl
  refine ⟨a, ha, ?_, ?_, ?_, ?_⟩
  · intro p q hp hEq
    have hgt : r₁ < ‖radZoom2D a p.1.1‖ := radZoom2D_norm_gt_of_ge_half (by linarith) hr₁_hi ha ha_ge hp
    have hpair := hcol (rz p.1, p.2) (rz q.1, q.2) hgt.le hEq
    exact Prod.ext (hrz_inj (Prod.mk.inj hpair).1) (Prod.mk.inj hpair).2
  · intro x y hxy hEq
    rw [(C.radZoom_core_props orient ha).2 x y hEq]
    exact htransv (rz x) (rz y) (fun h => hxy (hrz_inj h)) (by rwa [← hcore_rz, ← hcore_rz])
  · refine hfin.preimage (f := fun p : ClosedD2 × ClosedD2 => (rz p.1, rz p.2)) ?_ |>.subset ?_
    · intro p _ q _ h
      exact Prod.ext (hrz_inj (Prod.mk.inj h).1) (hrz_inj (Prod.mk.inj h).2)
    · rintro ⟨x, y⟩ ⟨hxy, hEq⟩
      exact ⟨fun h => hxy (hrz_inj h), by rwa [← hcore_rz, ← hcore_rz]⟩
  · intro x y z hxy hxz hyz hEq
    rw [hcore_rz x, hcore_rz y] at hEq
    rw [hcore_rz x, hcore_rz z]
    exact hnt (rz x) (rz y) (rz z) (fun h => hxy (hrz_inj h)) (fun h => hxz (hrz_inj h))
      (fun h => hyz (hrz_inj h)) hEq

/-- Triple-free parallel-offset stability: if `D : CInfFramedDisc b` is transverse, finite, and
triple-free (with all double points in `OpenD2`), then for sufficiently small normal offsets
`v, w : Euc2`, NO three distinct pairs `(u₁, w₁), (u₂, w₂), (u₃, w₃) ∈ ClosedD2 × {v, w}` can map
to the same point of `M`, AND every pair `(u₁, u₂)` satisfies `disc_parallelOffset_signs`! -/
theorem disc_parallelOffset_signs_tripleFree
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (hint : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1)
    (htransv : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) x.1 y.1 ≠ 0)
    (hS_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2}.Finite)
    (hnt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z → D.core x = D.core y → D.core x ≠ D.core z) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      (∀ v w : Euc2, ‖v‖ < ε → ‖w‖ < ε →
        ∃ e : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2} ≃
          {p : ClosedD2 × ClosedD2 | (p.1 ≠ p.2 ∨ v ≠ w) ∧
            discOffsetCore4D D v p.1.1 = discOffsetCore4D D w p.2.1},
          ∀ p, manifoldTransverseSign4D orient (discOffsetCore4D D v) (discOffsetCore4D D w)
              (e p).1.1.1 (e p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1.1 p.1.2.1) ∧
      (∀ (u₁ u₂ u₃ : ClosedD2) (w₁ w₂ w₃ : Euc2),
        ‖w₁‖ < ε → ‖w₂‖ < ε → ‖w₃‖ < ε →
        (u₁ ≠ u₂ ∨ w₁ ≠ w₂) → (u₁ ≠ u₃ ∨ w₁ ≠ w₃) → (u₂ ≠ u₃ ∨ w₂ ≠ w₃) →
        discOffsetCore4D D w₁ u₁.1 = discOffsetCore4D D w₂ u₂.1 →
        discOffsetCore4D D w₁ u₁.1 ≠ discOffsetCore4D D w₃ u₃.1) := by
  classical
  obtain ⟨ε₀, hε₀_pos, hε₀_le, hpar⟩ := disc_parallelOffset_signs orient D hint htransv hS_fin
  obtain ⟨δ_inj, ε_inj, hδ_inj_pos, hε_inj_pos, _, hinj⟩ := disc_framing_uniform_local_inj_v3 D
  let S : Set (ClosedD2 × ClosedD2) := {p | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2}
  let P_dp : Set ClosedD2 := Prod.fst '' S
  have hP_fin : P_dp.Finite := hS_fin.image Prod.fst
  let _ : Fintype P_dp := hP_fin.fintype
  -- Positive radius `r_pt < δ_inj / 2` such that all distinct points of `P_dp` are `> 2 * r_pt` apart:
  let dists : Finset ℝ := (Finset.univ.offDiag : Finset (P_dp × P_dp)).image fun ab => dist ab.1.1 ab.2.1 / 3
  let r_pt : ℝ := (insert (δ_inj / 3) dists).min' (Finset.insert_nonempty _ _)
  have hrpt_pos : 0 < r_pt := by
    dsimp only [r_pt]; rw [Finset.lt_min'_iff]; intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · linarith
    · rcases Finset.mem_image.mp hv' with ⟨⟨a, b⟩, hab, rfl⟩
      have hne : a.1 ≠ b.1 := fun h => (Finset.mem_offDiag.mp hab).2.2 (Subtype.ext h)
      exact div_pos (dist_pos.mpr hne) (by norm_num)
  have hrpt_lt_inj : 2 * r_pt < δ_inj := by
    have hle : r_pt ≤ δ_inj / 3 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    linarith
  have hrpt_sep : ∀ x y : P_dp, x ≠ y → Disjoint (Metric.ball x.1 r_pt) (Metric.ball y.1 r_pt) := by
    intro x y hxy
    have hle : r_pt ≤ dist x.1 y.1 / 3 := Finset.min'_le _ _
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨(x, y), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hxy⟩, rfl⟩))
    rw [Set.disjoint_left]; intro z hzx hzy
    have htri := dist_triangle x.1 z y.1
    rw [dist_comm x.1 z] at htri
    have hpos : 0 < dist x.1 y.1 := dist_pos.mpr fun h => hxy (Subtype.ext h)
    linarith [Metric.mem_ball.mp hzx, Metric.mem_ball.mp hzy]
  -- Compact complement outside `⋃_{(x,y) ∈ S} (ball x r_pt × ball y r_pt)` and away from the diagonal:
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let K_far : Set (ClosedD2 × ClosedD2) :=
    {z : ClosedD2 × ClosedD2 | δ_inj ≤ ‖(z.1 : Euc2) - (z.2 : Euc2)‖} \
      (⋃ p : S, Metric.ball p.1.1 r_pt ×ˢ Metric.ball p.1.2 r_pt)
  have hKfar_cpt : IsCompact K_far :=
    (isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).norm)).isCompact.diff
      (isOpen_iUnion fun _ => Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hKfar_ne : ∀ z ∈ K_far, D.extMap (euc2ProdToEuc4 (z.1.1, 0)) ≠ D.extMap (euc2ProdToEuc4 (z.2.1, 0)) := by
    intro z hz hEq
    have hne : z.1 ≠ z.2 := fun h => by
      have hge : δ_inj ≤ ‖(z.1 : Euc2) - (z.2 : Euc2)‖ := hz.1
      rw [h, sub_self, norm_zero] at hge; linarith
    have hcore : D.core z.1 = D.core z.2 := by
      change D.framing (z.1, ⟨0, mem_closedBall_self zero_le_one⟩) =
        D.framing (z.2, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [← D.extMap_eq (z.1, ⟨0, mem_closedBall_self zero_le_one⟩),
        ← D.extMap_eq (z.2, ⟨0, mem_closedBall_self zero_le_one⟩)]
      exact hEq
    exact hz.2 (mem_iUnion.mpr ⟨⟨z, hne, hcore⟩, Metric.mem_ball_self hrpt_pos, Metric.mem_ball_self hrpt_pos⟩)
  -- Compact-separation `ε_far > 0` for `K_far`:
  have hF_cont : Continuous (fun zv : ClosedD2 × Euc2 => D.extMap (euc2ProdToEuc4 (zv.1.1, zv.2))) :=
    D.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  obtain ⟨ε_far, hε_far_pos, hε_far_spec⟩ :
      ∃ ε_far : ℝ, 0 < ε_far ∧ ∀ z ∈ K_far, ∀ v₁ v₂ : Euc2, ‖v₁‖ < ε_far → ‖v₂‖ < ε_far →
        D.extMap (euc2ProdToEuc4 (z.1.1, v₁)) ≠ D.extMap (euc2ProdToEuc4 (z.2.1, v₂)) := by
    by_cases hneK : K_far.Nonempty
    · let d₀ : ClosedD2 × ClosedD2 → ℝ := fun z =>
        dist (D.extMap (euc2ProdToEuc4 (z.1.1, 0))) (D.extMap (euc2ProdToEuc4 (z.2.1, 0)))
      have hd₀_cont : Continuous d₀ :=
        (hF_cont.comp (continuous_fst.prodMk continuous_const)).dist
          (hF_cont.comp (continuous_snd.prodMk continuous_const))
      obtain ⟨z₀, hz₀, hz₀_min⟩ := hKfar_cpt.exists_isMinOn hneK hd₀_cont.continuousOn
      let m := d₀ z₀
      have hm_pos : 0 < m := dist_pos.mpr (hKfar_ne z₀ hz₀)
      have htube : ∀ u : ClosedD2, ∃ U : Set ClosedD2, IsOpen U ∧ u ∈ U ∧ ∃ r > 0,
          ∀ u' ∈ U, ∀ v : Euc2, ‖v‖ < r →
            dist (D.extMap (euc2ProdToEuc4 (u'.1, v))) (D.extMap (euc2ProdToEuc4 (u'.1, 0))) < m / 3 := fun u => by
        have hc : ContinuousAt (fun q : ClosedD2 × Euc2 =>
            dist (D.extMap (euc2ProdToEuc4 (q.1.1, q.2))) (D.extMap (euc2ProdToEuc4 (q.1.1, 0)))) (u, 0) :=
          (hF_cont.dist (hF_cont.comp (continuous_fst.prodMk continuous_const))).continuousAt
        have hmem : {q : ClosedD2 × Euc2 | dist (D.extMap (euc2ProdToEuc4 (q.1.1, q.2)))
            (D.extMap (euc2ProdToEuc4 (q.1.1, 0))) < m / 3} ∈ 𝓝 (u, (0 : Euc2)) :=
          hc.preimage_mem_nhds (Iio_mem_nhds (by rw [dist_self]; linarith))
        rw [nhds_prod_eq] at hmem
        obtain ⟨U, hU, V, hV, hsub⟩ := Filter.mem_prod_iff.mp hmem
        obtain ⟨W, hW_sub, hW_open, huW⟩ := _root_.mem_nhds_iff.mp hU
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hV
        exact ⟨W, hW_open, huW, r, hr_pos, fun u' hu' v hv =>
          hsub (Set.mk_mem_prod (hW_sub hu') (hr_sub (mem_ball_zero_iff.mpr hv)))⟩
      choose U hU_open huU r hr_pos hr_spec using htube
      obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover U hU_open
        (fun u _ => mem_iUnion.mpr ⟨u, huU u⟩)
      have ht_ne : t.Nonempty := by
        rcases mem_iUnion₂.mp (ht_cov (mem_univ z₀.1)) with ⟨u, hut, _⟩; exact ⟨u, hut⟩
      let ε_far := t.inf' ht_ne r
      have hεf : 0 < ε_far := (Finset.lt_inf'_iff ht_ne).mpr fun u _ => hr_pos u
      refine ⟨ε_far, hεf, fun z hz v₁ v₂ hv₁ hv₂ hEq => ?_⟩
      rcases mem_iUnion₂.mp (ht_cov (mem_univ z.1)) with ⟨u₁, hu₁t, hz1U⟩
      rcases mem_iUnion₂.mp (ht_cov (mem_univ z.2)) with ⟨u₂, hu₂t, hz2U⟩
      have hd1 := hr_spec u₁ z.1 hz1U v₁ (lt_of_lt_of_le hv₁ (Finset.inf'_le _ hu₁t))
      have hd2 := hr_spec u₂ z.2 hz2U v₂ (lt_of_lt_of_le hv₂ (Finset.inf'_le _ hu₂t))
      have hmin : m ≤ d₀ z := hz₀_min hz
      have htri : dist (D.extMap (euc2ProdToEuc4 (z.1.1, 0))) (D.extMap (euc2ProdToEuc4 (z.2.1, 0))) ≤
          dist (D.extMap (euc2ProdToEuc4 (z.1.1, v₁))) (D.extMap (euc2ProdToEuc4 (z.1.1, 0))) +
          dist (D.extMap (euc2ProdToEuc4 (z.2.1, v₂))) (D.extMap (euc2ProdToEuc4 (z.2.1, 0))) := by
        calc dist (D.extMap (euc2ProdToEuc4 (z.1.1, 0))) (D.extMap (euc2ProdToEuc4 (z.2.1, 0)))
            ≤ dist (D.extMap (euc2ProdToEuc4 (z.1.1, 0))) (D.extMap (euc2ProdToEuc4 (z.1.1, v₁))) +
              dist (D.extMap (euc2ProdToEuc4 (z.1.1, v₁))) (D.extMap (euc2ProdToEuc4 (z.2.1, 0))) :=
              dist_triangle _ _ _
          _ = dist (D.extMap (euc2ProdToEuc4 (z.1.1, v₁))) (D.extMap (euc2ProdToEuc4 (z.1.1, 0))) +
              dist (D.extMap (euc2ProdToEuc4 (z.2.1, v₂))) (D.extMap (euc2ProdToEuc4 (z.2.1, 0))) := by
              rw [dist_comm (D.extMap (euc2ProdToEuc4 (z.1.1, 0))) _, hEq]
      linarith
    · exact ⟨1, zero_lt_one, fun z hz => False.elim (hneK ⟨z, hz⟩)⟩
  let ε : ℝ := min ε₀ (min ε_inj ε_far)
  have hε_pos : 0 < ε := lt_min hε₀_pos (lt_min hε_inj_pos hε_far_pos)
  refine ⟨ε, hε_pos, (min_le_left _ _).trans hε₀_le,
    fun v w hv hw => hpar v w (lt_of_lt_of_le hv (min_le_left _ _)) (lt_of_lt_of_le hw (min_le_left _ _)), ?_⟩
  intro u₁ u₂ u₃ w₁ w₂ w₃ hw₁ hw₂ hw₃ h12 h13 h23 hEq12 hEq13
  have hw₁_inj : ‖w₁‖ < ε_inj := lt_of_lt_of_le hw₁ ((min_le_right _ _).trans (min_le_left _ _))
  have hw₂_inj : ‖w₂‖ < ε_inj := lt_of_lt_of_le hw₂ ((min_le_right _ _).trans (min_le_left _ _))
  have hw₃_inj : ‖w₃‖ < ε_inj := lt_of_lt_of_le hw₃ ((min_le_right _ _).trans (min_le_left _ _))
  have hw₁_far : ‖w₁‖ < ε_far := lt_of_lt_of_le hw₁ ((min_le_right _ _).trans (min_le_right _ _))
  have hw₂_far : ‖w₂‖ < ε_far := lt_of_lt_of_le hw₂ ((min_le_right _ _).trans (min_le_right _ _))
  have hw₃_far : ‖w₃‖ < ε_far := lt_of_lt_of_le hw₃ ((min_le_right _ _).trans (min_le_right _ _))
  have hnear : ∀ (a b : ClosedD2) (va vb : Euc2), ‖va‖ < ε_inj → ‖vb‖ < ε_inj →
      ‖va‖ < ε_far → ‖vb‖ < ε_far → (a ≠ b ∨ va ≠ vb) →
      discOffsetCore4D D va a.1 = discOffsetCore4D D vb b.1 →
      ∃ p : S, a ∈ Metric.ball p.1.1 r_pt ∧ b ∈ Metric.ball p.1.2 r_pt := by
    intro a b va vb hva_i hvb_i hva_f hvb_f hab hEq
    have hge : δ_inj ≤ ‖(a : Euc2) - (b : Euc2)‖ := by
      by_contra hlt; exact hinj a b va vb (not_le.mp hlt) hva_i hvb_i hab hEq
    by_contra hnot
    push Not at hnot
    have hmem : (a, b) ∈ K_far := ⟨hge, fun hu => by
      rcases mem_iUnion.mp hu with ⟨p, hp1, hp2⟩
      exact hnot p hp1 hp2⟩
    exact hε_far_spec (a, b) hmem va vb hva_f hvb_f hEq
  obtain ⟨p12, hu1_12, hu2_12⟩ := hnear u₁ u₂ w₁ w₂ hw₁_inj hw₂_inj hw₁_far hw₂_far h12 hEq12
  obtain ⟨p13, hu1_13, hu3_13⟩ := hnear u₁ u₃ w₁ w₃ hw₁_inj hw₃_inj hw₁_far hw₃_far h13 hEq13
  have hx_eq : p12.1.1 = p13.1.1 := by
    by_contra hne
    have hdisj := hrpt_sep ⟨p12.1.1, p12.1, p12.2, rfl⟩ ⟨p13.1.1, p13.1, p13.2, rfl⟩
      (fun h => hne (congrArg Subtype.val h))
    exact Set.disjoint_left.mp hdisj hu1_12 hu1_13
  have hy_eq : p12.1.2 = p13.1.2 := by
    by_contra hne
    have hc2 : D.core p12.1.1 = D.core p12.1.2 := p12.2.2
    have hc3 : D.core p12.1.1 = D.core p13.1.2 := hx_eq ▸ p13.2.2
    exact hnt p12.1.1 p12.1.2 p13.1.2 p12.2.1 (hx_eq ▸ p13.2.1) hne hc2 hc3
  rw [← hy_eq] at hu3_13
  have hdist23 : ‖(u₂ : Euc2) - (u₃ : Euc2)‖ < δ_inj := by
    have htri := dist_triangle u₂ p12.1.2 u₃
    rw [dist_comm p12.1.2 u₃] at htri
    have hlt2 : dist u₂ u₃ < 2 * r_pt := by linarith [Metric.mem_ball.mp hu2_12, Metric.mem_ball.mp hu3_13]
    rw [Subtype.dist_eq, dist_eq_norm] at hlt2
    linarith
  exact hinj u₂ u₃ w₂ w₃ hdist23 hw₂_inj hw₃_inj h23 (hEq12.symm.trans hEq13)

end CollarInjectivityAndRadZoom

/-! ## Part 3 — Exact-Collar Multi-Puncture Gluing (`glueCapsIntoPuncturedBase4D_exact`) -/

section ExactMultiPunctureGluing

set_option maxHeartbeats 1200000 in
/-- **Exact-Collar Multi-Puncture Smooth Cap Gluing (`glueCapsIntoPuncturedBase4D_exact`)**:
Upgrades `glueCapsIntoPuncturedBase4D` using `glueSmooth4DAlongSeamWithInner_injOn` for collar-injective
caps `D k` (`r₁ = 1/2`), with per-puncture pairwise-disjoint open seam neighborhoods `V_k k`:
- Exact base agreement outside `‖u - c k‖ ≥ (1 + ε_col) * r k`,
- **Exact core identity** `C.disc.extMap = (D k).disc.extMap ∘ affDisc4DInv (c k) (r k)` on an
  open neighborhood of `{‖u - c k‖ < (1/2) * r k, ‖v‖ ≤ 1}`,
- **Global non-core injectivity**: any `p₁, p₂ : StandardHandle` with `C.disc.framing p₁ = C.disc.framing p₂`
  and `∀ k, (1/2) * r k ≤ ‖p₁.1 - c k‖` satisfies `p₁ = p₂`! -/
theorem glueCapsIntoPuncturedBase4D_exact
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {m : ℕ}
    (c : Fin m → Euc2) (r : Fin m → ℝ)
    (hr0 : ∀ k, 0 < r k)
    (hc_in : ∀ k, ‖c k‖ + r k < 1)
    (hc_disj : Pairwise fun k₁ k₂ => r k₁ + r k₂ < ‖c k₁ - c k₂‖)
    (F_base : Euc4 → M) (U_base : Set Euc4)
    (hUbase_open : IsOpen U_base)
    (hFbase_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_base U_base)
    (hFbase_bij : ∀ z ∈ U_base, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_base z) ∘ F_base) z))
    (hFbase_dom : handleToEuc4 '' {p : StandardHandle | ∀ k : Fin m, r k ≤ ‖(p.1 : Euc2) - c k‖} ⊆ U_base)
    (hFbase_inj : Set.InjOn F_base (handleToEuc4 '' {p : StandardHandle | ∀ k : Fin m, r k ≤ ‖(p.1 : Euc2) - c k‖}))
    (hFbase_K : Disjoint (F_base '' (handleToEuc4 '' {p : StandardHandle | ∀ k : Fin m, r k ≤ ‖(p.1 : Euc2) - c k‖})) K)
    (hFbase_b : ∀ p : attachingRegion, F_base (handleToEuc4 p.1) = b.map p)
    (b_k : Fin m → FramedDiskBoundary M K)
    (hb_k_eq : ∀ (k : Fin m) (p : attachingRegion),
      (b_k k).map p = F_base (affDisc4D (c k) (r k) (handleToEuc4 p.1)))
    (D : ∀ k : Fin m, SmoothCap4D (b_k k))
    (hD_open_disj_base : ∀ k : Fin m,
      Disjoint ((D k).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (F_base '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin m, r l ≤ ‖(p.1 : Euc2) - c l‖})))
    (hD_collar_inj : ∀ (k : Fin m) (p q : StandardHandle),
      1 / 2 ≤ ‖(p.1 : Euc2)‖ → (D k).disc.framing p = (D k).disc.framing q → p = q)
    (hD_collar_disj : ∀ k l : Fin m, k ≠ l →
      Disjoint ((D k).disc.framing '' {p : StandardHandle | 1 / 2 ≤ ‖(p.1 : Euc2)‖})
        (Set.range (D l).disc.framing))
    (V_k : Fin m → Set M)
    (hVk_open : ∀ k, IsOpen (V_k k))
    (hVk_seam : ∀ k, Set.range (b_k k).map ⊆ V_k k)
    (hVk_K : ∀ k, Disjoint (V_k k) K)
    (hVk_pw : Pairwise fun k l => Disjoint (V_k k) (V_k l))
    (hVk_disj_other : ∀ k l, k ≠ l → Disjoint (V_k k) (Set.range (D l).disc.framing)) :
    ∃ (C : SmoothCap4D b) (ε_col : ℝ), 0 < ε_col ∧
      (∀ k, ‖c k‖ + (1 + ε_col) * r k < 1) ∧
      (∀ p : StandardHandle, (∀ k, (1 + ε_col) * r k ≤ ‖(p.1 : Euc2) - c k‖) →
        C.disc.framing p = F_base (handleToEuc4 p)) ∧
      Set.range C.disc.framing ⊆
        (F_base '' (handleToEuc4 '' {p : StandardHandle | ∀ k : Fin m, r k ≤ ‖(p.1 : Euc2) - c k‖})) ∪
        (⋃ k : Fin m, Set.range (D k).disc.framing) ∪ (⋃ k : Fin m, V_k k) ∧
      (∀ (k : Fin m) (z : Euc4), ‖(euc4ToEuc2Prod z).1 - c k‖ < (1 / 2) * r k → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        C.disc.extMap =ᶠ[𝓝 z] fun w => (D k).disc.extMap (affDisc4DInv (c k) (r k) w)) ∧
      (∀ p₁ p₂ : StandardHandle, (∀ k : Fin m, (1 / 2) * r k ≤ ‖(p₁.1 : Euc2) - c k‖) →
        C.disc.framing p₁ = C.disc.framing p₂ → p₁ = p₂) := by
  classical
  let P_base : Set StandardHandle := {p : StandardHandle | ∀ k : Fin m, r k ≤ ‖(p.1 : Euc2) - c k‖}
  -- Step 1: Uniform collar margin `ε_col ∈ (0, 1/2]`.
  let sEps1 : Finset ℝ := insert (1 / 2 : ℝ) (Finset.univ.image fun k : Fin m => (1 - (‖c k‖ + r k)) / (2 * r k))
  let sEps2 : Finset ℝ := (Finset.univ.offDiag).image fun pq : Fin m × Fin m =>
    (‖c pq.1 - c pq.2‖ - (r pq.1 + r pq.2)) / (2 * (r pq.1 + r pq.2))
  let sEps : Finset ℝ := sEps1 ∪ sEps2
  have hsEps_ne : sEps.Nonempty := (Finset.insert_nonempty _ _).mono Finset.subset_union_left
  let ε_col : ℝ := sEps.min' hsEps_ne
  have hεcol_pos : 0 < ε_col := by
    dsimp only [ε_col]; rw [Finset.lt_min'_iff]; intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · rcases Finset.mem_insert.mp hv1 with rfl | hv1'
      · norm_num
      · rcases Finset.mem_image.mp hv1' with ⟨k, -, rfl⟩
        exact div_pos (by linarith only [hc_in k]) (by linarith only [hr0 k])
    · rcases Finset.mem_image.mp hv2 with ⟨⟨k₁, k₂⟩, hne, rfl⟩
      exact div_pos (by linarith only [hc_disj (Finset.mem_offDiag.mp hne).2.2]) (by linarith only [hr0 k₁, hr0 k₂])
  have hεcol_le : ε_col ≤ 1 / 2 :=
    Finset.min'_le sEps _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  have hcol_in : ∀ k : Fin m, ‖c k‖ + (1 + ε_col) * r k < 1 := fun k => by
    have hle : ε_col ≤ (1 - (‖c k‖ + r k)) / (2 * r k) :=
      Finset.min'_le sEps _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)))
    have hmul : ε_col * (2 * r k) ≤ 1 - (‖c k‖ + r k) := (le_div_iff₀ (by linarith only [hr0 k])).mp hle
    nlinarith only [hc_in k, hr0 k, hmul, hεcol_pos]
  have hcol_disj : Pairwise fun k₁ k₂ : Fin m =>
      (1 + ε_col) * r k₁ + (1 + ε_col) * r k₂ < ‖c k₁ - c k₂‖ := fun k₁ k₂ hne => by
    have hle : ε_col ≤ (‖c k₁ - c k₂‖ - (r k₁ + r k₂)) / (2 * (r k₁ + r k₂)) :=
      Finset.min'_le sEps _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(k₁, k₂), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩, rfl⟩))
    have hmul : ε_col * (2 * (r k₁ + r k₂)) ≤ ‖c k₁ - c k₂‖ - (r k₁ + r k₂) :=
      (le_div_iff₀ (by linarith only [hr0 k₁, hr0 k₂])).mp hle
    nlinarith only [hc_disj hne, hr0 k₁, hr0 k₂, hmul, hεcol_pos]
  have hcollar_mem_Pbase : ∀ (k : Fin m) (w : Euc4),
      1 ≤ ‖(euc4ToEuc2Prod w).1‖ → ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + ε_col →
      ‖(euc4ToEuc2Prod w).2‖ ≤ 1 → affDisc4D (c k) (r k) w ∈ handleToEuc4 '' P_base := fun k w hw1 hw2 hwv => by
    have hu_norm : ‖c k + r k • (euc4ToEuc2Prod w).1‖ < 1 := by
      calc ‖c k + r k • (euc4ToEuc2Prod w).1‖ ≤ ‖c k‖ + ‖r k • (euc4ToEuc2Prod w).1‖ := norm_add_le _ _
        _ = ‖c k‖ + r k * ‖(euc4ToEuc2Prod w).1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k)]
        _ ≤ ‖c k‖ + (1 + ε_col) * r k := by nlinarith only [hw2, hr0 k]
        _ < 1 := hcol_in k
    let p : StandardHandle := (⟨c k + r k • (euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr hu_norm.le⟩,
      ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hwv⟩)
    refine ⟨p, fun l => ?_, rfl⟩
    by_cases hlk : l = k
    · subst hlk
      change r l ≤ ‖(c l + r l • (euc4ToEuc2Prod w).1) - c l‖
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 l)]
      nlinarith only [hw1, hr0 l]
    · have hsep := hcol_disj hlk
      have hdk : ‖(c k + r k • (euc4ToEuc2Prod w).1) - c k‖ ≤ (1 + ε_col) * r k := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k)]
        nlinarith only [hw2, hr0 k]
      have htri : ‖c l - c k‖ ≤ ‖(c k + r k • (euc4ToEuc2Prod w).1) - c l‖ +
          ‖(c k + r k • (euc4ToEuc2Prod w).1) - c k‖ := by
        rw [show c l - c k = ((c k + r k • (euc4ToEuc2Prod w).1) - c k) -
            ((c k + r k • (euc4ToEuc2Prod w).1) - c l) by abel]
        exact (norm_sub_le _ _).trans (by rw [add_comm])
      change r l ≤ ‖(c k + r k • (euc4ToEuc2Prod w).1) - c l‖
      nlinarith only [hsep, hdk, htri, hr0 l, hεcol_pos]
  -- Step 2: Shrink each `V_k k` to exclude `(D k) '' {‖u‖ ≤ 5/8}` and `F_base '' P_far k`!
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let K_in_D : Fin m → Set M := fun k => (D k).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 5 / 8}
  let P_far : Fin m → Set StandardHandle := fun k => {p ∈ P_base | (1 + 3 / 4 * ε_col) * r k ≤ ‖(p.1 : Euc2) - c k‖}
  let K_far_base : Fin m → Set M := fun k => F_base '' (handleToEuc4 '' P_far k)
  let V_k' : Fin m → Set M := fun k => V_k k ∩ (K_in_D k)ᶜ ∩ (K_far_base k)ᶜ
  have hVk'_open : ∀ k, IsOpen (V_k' k) := fun k => by
    have h1 : IsClosed (K_in_D k) :=
      ((isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const).isCompact.image
        (D k).disc.framing.continuous).isClosed
    have hPbase_cl : IsClosed P_base := by
      have hEq : P_base = ⋂ l : Fin m, {p : StandardHandle | r l ≤ ‖(p.1 : Euc2) - c l‖} := by
        ext p; simp [P_base]
      rw [hEq]
      exact isClosed_iInter fun l => isClosed_le continuous_const
        (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
    have hPfar_cl : IsClosed (P_far k) :=
      hPbase_cl.inter (isClosed_le continuous_const
        (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm))
    have h2 : IsClosed (K_far_base k) :=
      ((hPfar_cl.isCompact.image isEmbedding_handleToEuc4.continuous).image_of_continuousOn
        (hFbase_cd.continuousOn.mono ((Set.image_mono (by exact fun _ hp => (by exact hp.1))).trans hFbase_dom))).isClosed
    exact ((hVk_open k).inter h1.isOpen_compl).inter h2.isOpen_compl
  have hVk'_seam : ∀ k, Set.range (b_k k).map ⊆ V_k' k := fun k => by
    rintro _ ⟨p, rfl⟩
    refine ⟨⟨hVk_seam k ⟨p, rfl⟩, ?_⟩, ?_⟩
    · rintro ⟨q, hq_le, hq_eq⟩
      exact Set.disjoint_left.mp (D k).open_disj_bdy
        ⟨q, mem_ball_zero_iff.mpr (by linarith [show ‖(q.1 : Euc2)‖ ≤ 5 / 8 from hq_le]), hq_eq⟩ ⟨p, rfl⟩
    · rintro ⟨_, ⟨q, hq_far, rfl⟩, hq_eq⟩
      rw [hb_k_eq k p] at hq_eq
      have hp_mem : affDisc4D (c k) (r k) (handleToEuc4 p.1) ∈ handleToEuc4 '' P_base :=
        hcollar_mem_Pbase k (handleToEuc4 p.1)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using (mem_sphere_zero_iff_norm.mp p.2).ge)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using
            (mem_sphere_zero_iff_norm.mp p.2).le.trans (by linarith))
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2.2)
      have hz_eq := hFbase_inj ⟨q, hq_far.1, rfl⟩ hp_mem hq_eq
      have hd_eq : ‖(q.1 : Euc2) - c k‖ = r k := by
        have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hz_eq
        simp only [handleToEuc4, affDisc4D, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
        rw [h1, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k),
          mem_sphere_zero_iff_norm.mp p.2, mul_one]
      have hge := hq_far.2
      nlinarith only [hd_eq, hge, hr0 k, hεcol_pos]
  -- Step 3: Seam-glue each `D k` onto `F_base ∘ affDisc4D (c k) (r k)` via `glueSmooth4DAlongSeamWithInner_injOn`!
  let K_in_std : Set Euc4 := {w : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
    ‖(euc4ToEuc2Prod w).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1}
  have hKin_cpt : IsCompact K_in_std := by
    have hcl : IsClosed K_in_std :=
      (isClosed_le continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        ((isClosed_le (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
          (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
    have hbd : Bornology.IsBounded K_in_std :=
      (Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 3)).subset fun z hz => by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand, euc2_norm_sq_expand]
          simp [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs]; ring
        nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2, hz.2.1, hz.2.2]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hglue_k : ∀ k : Fin m, ∃ (δ : ℝ) (W : Set Euc4) (F_g : Euc4 → M),
      0 < δ ∧ δ ≤ 1 / 8 ∧ IsOpen W ∧
      {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + ε_col ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} ⊆ W ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_g W ∧
      (∀ w ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_g w) ∘ F_g) w)) ∧
      (∀ w ∈ W, ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ → F_g w = (D k).disc.extMap w) ∧
      (∀ w ∈ W, 1 + ε_col / 2 ≤ ‖(euc4ToEuc2Prod w).1‖ → F_g w = F_base (affDisc4D (c k) (r k) w)) ∧
      (∀ w : Euc4, 1 - δ ≤ ‖(euc4ToEuc2Prod w).1‖ → ‖(euc4ToEuc2Prod w).1‖ ≤ 1 →
        ‖(euc4ToEuc2Prod w).2‖ ≤ 1 → F_g w ∈ V_k' k) ∧
      (∀ w : Euc4, 1 ≤ ‖(euc4ToEuc2Prod w).1‖ → ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + ε_col →
        ‖(euc4ToEuc2Prod w).2‖ ≤ 1 →
        F_g w ∈ (F_base ∘ affDisc4D (c k) (r k)) ''
          {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε_col ∧
            ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ∧
      Set.InjOn F_g {w : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
        ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + ε_col ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} := fun k => by
    obtain ⟨Uin, hUin_open, hUin_sub, hUin_bij⟩ := (D k).exists_open_bij_fderiv
    let F_out : Euc4 → M := F_base ∘ affDisc4D (c k) (r k)
    let Uout : Set Euc4 := (affDisc4D (c k) (r k)) ⁻¹' U_base
    have hUout_open : IsOpen Uout := hUbase_open.preimage (contDiff_affDisc4D (c k) (r k)).continuous
    have hOut_sub : {w : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + ε_col ∧
        ‖(euc4ToEuc2Prod w).2‖ ≤ 1} ⊆ Uout := fun w hw => hFbase_dom (hcollar_mem_Pbase k w hw.1 hw.2.1 hw.2.2)
    have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out Uout :=
      hFbase_cd.comp (contDiff_affDisc4D (c k) (r k)).contMDiff.contMDiffOn (fun _ hw => hw)
    have hFout_bij : ∀ w ∈ Uout, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out w) ∘ F_out) w) := fun w hw => by
      let e := chartAt Euc4 (F_out w)
      have hfb_at : ContDiffAt ℝ ∞ (e ∘ F_base) (affDisc4D (c k) (r k) w) :=
        contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (affDisc4D (c k) (r k) w)
            (hFbase_cd.contMDiffAt (hUbase_open.mem_nhds hw)))
      change Function.Bijective (fderiv ℝ ((e ∘ F_base) ∘ affDisc4D (c k) (r k)) w)
      rw [fderiv_comp w (hfb_at.differentiableAt (by simp))
        ((contDiff_affDisc4D (c k) (r k)).differentiable (by simp) w)]
      exact (hFbase_bij (affDisc4D (c k) (r k) w) hw).comp (affDisc4D_bijective_fderiv (c k) (hr0 k).ne' w)
    have hFout_inj : Set.InjOn F_out {w : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
        ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + ε_col ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} := fun w₁ hw₁ w₂ hw₂ hEq => by
      have h1 := hFbase_inj (hcollar_mem_Pbase k w₁ hw₁.1 hw₁.2.1 hw₁.2.2)
        (hcollar_mem_Pbase k w₂ hw₂.1 hw₂.2.1 hw₂.2.2) hEq
      have h2 := congrArg (affDisc4DInv (c k) (r k)) h1
      rwa [affDisc4D_leftInv (c k) (hr0 k).ne', affDisc4D_leftInv (c k) (hr0 k).ne'] at h2
    have hFin_inj : Set.InjOn (D k).disc.extMap K_in_std := fun w₁ hw₁ w₂ hw₂ hEq => by
      let p₁ : StandardHandle := (⟨(euc4ToEuc2Prod w₁).1, mem_closedBall_zero_iff.mpr hw₁.2.1⟩,
        ⟨(euc4ToEuc2Prod w₁).2, mem_closedBall_zero_iff.mpr hw₁.2.2⟩)
      let p₂ : StandardHandle := (⟨(euc4ToEuc2Prod w₂).1, mem_closedBall_zero_iff.mpr hw₂.2.1⟩,
        ⟨(euc4ToEuc2Prod w₂).2, mem_closedBall_zero_iff.mpr hw₂.2.2⟩)
      have hp₁ : handleToEuc4 p₁ = w₁ := euc2ProdToEuc4_euc4ToEuc2Prod w₁
      have hp₂ : handleToEuc4 p₂ = w₂ := euc2ProdToEuc4_euc4ToEuc2Prod w₂
      rw [← hp₁, ← hp₂, (D k).disc.extMap_eq, (D k).disc.extMap_eq] at hEq
      rw [← hp₁, ← hp₂, hD_collar_inj k p₁ p₂ hw₁.1 hEq]
    have hAgree : ∀ w : Euc4, ‖(euc4ToEuc2Prod w).1‖ = 1 → ‖(euc4ToEuc2Prod w).2‖ ≤ 1 →
        (D k).disc.extMap w = F_out w := fun w hw1 hw2 => by
      let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr hw1.le⟩,
        ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hw2⟩), mem_sphere_zero_iff_norm.mpr hw1⟩
      have hp : handleToEuc4 p.1 = w := euc2ProdToEuc4_euc4ToEuc2Prod w
      rw [← hp, (D k).disc.extMap_eq, (D k).disc.agrees_boundary, hb_k_eq k p]; rfl
    have hDisj : Disjoint
        ((D k).disc.extMap '' (K_in_std ∩ {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1}))
        (F_out '' {w : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + ε_col ∧
          ‖(euc4ToEuc2Prod w).2‖ ≤ 1}) := by
      refine (hD_open_disj_base k).mono ?_ ?_
      · rintro _ ⟨w, ⟨hwK, hw1⟩, rfl⟩
        let p : StandardHandle := (⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr hw1.le⟩,
          ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hwK.2.2⟩)
        refine ⟨p, mem_ball_zero_iff.mpr hw1, ?_⟩
        rw [← (D k).disc.extMap_eq]; exact congrArg _ (euc2ProdToEuc4_euc4ToEuc2Prod w)
      · rintro _ ⟨w, ⟨h1, h2, h3⟩, rfl⟩
        exact ⟨affDisc4D (c k) (r k) w, hcollar_mem_Pbase k w h1 h2 h3, rfl⟩
    have hSeamV : F_out '' {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ = 1 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} ⊆ V_k' k := by
      refine Subset.trans ?_ (hVk'_seam k)
      rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
      let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr hw1.le⟩,
        ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hw2⟩), mem_sphere_zero_iff_norm.mpr hw1⟩
      have hp : handleToEuc4 p.1 = w := euc2ProdToEuc4_euc4ToEuc2Prod w
      exact ⟨p, by rw [hb_k_eq k p, hp]; rfl⟩
    obtain ⟨δ, W, F_g, hδ0, hδ8, hW_open, hUin_W, hW_sub, hFg_cd, hFg_bij, hFg_in, hFg_out,
        hFg_V, hFg_img, hFg_inj⟩ :=
      glueSmooth4DAlongSeamWithInner_injOn (r_in := 1 / 2) (ε₀ := ε_col) (ρ := 1)
        le_rfl hεcol_pos hεcol_le zero_lt_one le_rfl
        hUout_open hUin_open (hVk'_open k) hKin_cpt (fun w hw => hUin_sub ⟨hw.2.1, hw.2.2⟩)
        (fun _ hw => hw.2.1) (fun _ hw => hw.2.2) Subset.rfl hOut_sub
        hFout_cd hFout_bij hFout_inj
        (D k).disc.contMDiff_extMap.contMDiffOn hUin_bij hFin_inj hAgree hDisj hSeamV
    have hW_full : {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + ε_col ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} ⊆ W := fun w hw => by
      by_cases h1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ
      · exact hUin_W w (hUin_sub ⟨by linarith, hw.2⟩) h1
      · by_cases h2 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
        · exact hW_sub (Or.inl ⟨by linarith, h2, hw.2⟩)
        · exact hW_sub (Or.inr ⟨by linarith, hw.1, hw.2⟩)
    have hFg_inj' : Set.InjOn F_g {w : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
        ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + ε_col ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} := by
      refine hFg_inj.mono fun w hw => ?_
      by_cases h1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
      · exact Or.inl ⟨hw.1, h1, hw.2.2⟩
      · exact Or.inr ⟨le_of_not_ge h1, hw.2.1, hw.2.2⟩
    exact ⟨δ, W, F_g, hδ0, hδ8, hW_open, hW_full, hFg_cd, hFg_bij, hFg_in, hFg_out, hFg_V, hFg_img, hFg_inj'⟩
  choose δ_k W_k F_g hδk0 hδk8 hWk_open hWk_sub hFg_cd hFg_bij hFg_in hFg_out hFg_V hFg_img hFg_inj using hglue_k
  -- Step 4: Patch `F_base` and all `F_g k ∘ affDisc4DInv (c k) (r k)` on an open cover of `StandardHandle`.
  let F_patch : Euc4 → M := fun z =>
    if h : ∃ k : Fin m, ‖(euc4ToEuc2Prod z).1 - c k‖ < (1 + 3 / 4 * ε_col) * r k then
      F_g h.choose (affDisc4DInv (c h.choose) (r h.choose) z)
    else F_base z
  let W_b : Set Euc4 := U_base ∩ ⋂ k : Fin m, {z : Euc4 | (1 + 3 / 4 * ε_col) * r k < ‖(euc4ToEuc2Prod z).1 - c k‖}
  let W_h : Fin m → Set Euc4 := fun k =>
    (affDisc4DInv (c k) (r k)) ⁻¹' (W_k k ∩ {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1 + ε_col})
  let W_p : Set Euc4 := W_b ∪ ⋃ k : Fin m, W_h k
  have hWb_open : IsOpen W_b :=
    hUbase_open.inter (isOpen_iInter_of_finite fun k =>
      isOpen_lt continuous_const ((euc4FstCLM.continuous.sub continuous_const).norm))
  have hWh_open : ∀ k : Fin m, IsOpen (W_h k) := fun k =>
    ((hWk_open k).inter (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const)).preimage
      (contDiff_affDisc4DInv (c k) (r k)).continuous
  have hWp_open : IsOpen W_p := hWb_open.union (isOpen_iUnion hWh_open)
  have haffInv_norm : ∀ (k : Fin m) (z : Euc4),
      ‖(euc4ToEuc2Prod (affDisc4DInv (c k) (r k) z)).1‖ = ‖(euc4ToEuc2Prod z).1 - c k‖ / r k := fun k z => by
    simp only [affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos (hr0 k), inv_mul_eq_div]
  have hFpatch_b : Set.EqOn F_patch F_base W_b := fun z hz => by
    dsimp only [F_patch]
    split_ifs with hex
    · exfalso
      have h1 := hex.choose_spec
      have h2 : (1 + 3 / 4 * ε_col) * r hex.choose < ‖(euc4ToEuc2Prod z).1 - c hex.choose‖ :=
        mem_iInter.mp hz.2 hex.choose
      linarith only [h1, h2]
    · rfl
  have hWh_uniq : ∀ (k l : Fin m) (z : Euc4), z ∈ W_h k →
      ‖(euc4ToEuc2Prod z).1 - c l‖ < (1 + ε_col) * r l → l = k := fun k l z hzk hzl => by
    by_contra hne
    have hzk_lt : ‖(euc4ToEuc2Prod z).1 - c k‖ < (1 + ε_col) * r k := by
      have h1 : ‖(euc4ToEuc2Prod (affDisc4DInv (c k) (r k) z)).1‖ < 1 + ε_col := hzk.2
      rwa [haffInv_norm, div_lt_iff₀ (hr0 k)] at h1
    have hsep := hcol_disj hne
    have htri : ‖c l - c k‖ ≤ ‖(euc4ToEuc2Prod z).1 - c l‖ + ‖(euc4ToEuc2Prod z).1 - c k‖ := by
      rw [show c l - c k = ((euc4ToEuc2Prod z).1 - c k) - ((euc4ToEuc2Prod z).1 - c l) by abel]
      exact (norm_sub_le _ _).trans (by rw [add_comm])
    linarith only [hsep, htri, hzk_lt, hzl]
  have hFpatch_h : ∀ k : Fin m, Set.EqOn F_patch (fun z => F_g k (affDisc4DInv (c k) (r k) z)) (W_h k) := by
    intro k z hzk
    dsimp only [F_patch]
    split_ifs with hex
    · have hl : hex.choose = k := hWh_uniq k hex.choose z hzk (by
        have := hex.choose_spec; nlinarith only [this, hr0 hex.choose, hεcol_pos])
      subst hl; rfl
    · push Not at hex
      have hge : (1 + 3 / 4 * ε_col) * r k ≤ ‖(euc4ToEuc2Prod z).1 - c k‖ := hex k
      have hw_gt : 1 + ε_col / 2 ≤ ‖(euc4ToEuc2Prod (affDisc4DInv (c k) (r k) z)).1‖ := by
        rw [haffInv_norm, le_div_iff₀ (hr0 k)]; nlinarith only [hge, hr0 k, hεcol_pos]
      rw [hFg_out k _ hzk.1 hw_gt, affDisc4D_rightInv (c k) (hr0 k).ne']
  have hWp_sub : handleToEuc4 '' (Set.univ : Set StandardHandle) ⊆ W_p := by
    rintro _ ⟨p, -, rfl⟩
    by_cases hex : ∃ k : Fin m, ‖(p.1 : Euc2) - c k‖ < (1 + ε_col) * r k
    · rcases hex with ⟨k, hk⟩
      right; refine mem_iUnion.mpr ⟨k, ?_, ?_⟩
      · apply hWk_sub k
        change ‖(euc4ToEuc2Prod (affDisc4DInv (c k) (r k) (handleToEuc4 p))).1‖ ≤ 1 + ε_col ∧
          ‖(euc4ToEuc2Prod (affDisc4DInv (c k) (r k) (handleToEuc4 p))).2‖ ≤ 1
        rw [haffInv_norm, div_le_iff₀ (hr0 k)]
        simp only [handleToEuc4, affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4]
        exact ⟨hk.le, mem_closedBall_zero_iff.mp p.2.2⟩
      · change ‖(euc4ToEuc2Prod (affDisc4DInv (c k) (r k) (handleToEuc4 p))).1‖ < 1 + ε_col
        rw [haffInv_norm, div_lt_iff₀ (hr0 k)]
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hk
    · push Not at hex
      left
      refine ⟨hFbase_dom ⟨p, fun k => by nlinarith only [hex k, hr0 k, hεcol_pos], rfl⟩,
        mem_iInter.mpr fun k => ?_⟩
      change (1 + 3 / 4 * ε_col) * r k < ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - c k‖
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      nlinarith only [hex k, hr0 k, hεcol_pos]
  have hFpatch_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_patch W_p := by
    intro z hz
    rcases hz with hzb | hzh
    · exact ((hFbase_cd.contMDiffAt (hWb_open.mem_nhds hzb |> Filter.mem_of_superset <| inter_subset_left)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hWb_open.mem_nhds hzb) hFpatch_b)).contMDiffWithinAt
    · rcases mem_iUnion.mp hzh with ⟨k, hzk⟩
      have hgk_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (fun w => F_g k (affDisc4DInv (c k) (r k) w)) (W_h k) :=
        (hFg_cd k).comp (contDiff_affDisc4DInv (c k) (r k)).contMDiff.contMDiffOn (fun _ hw => hw.1)
      exact ((hgk_cd.contMDiffAt ((hWh_open k).mem_nhds hzk)).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((hWh_open k).mem_nhds hzk) (hFpatch_h k))).contMDiffWithinAt
  have hFpatch_bij : ∀ z ∈ W_p, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_patch z) ∘ F_patch) z) := by
    intro z hz
    rcases hz with hzb | hzh
    · have hev : (chartAt Euc4 (F_patch z) ∘ F_patch) =ᶠ[𝓝 z] (chartAt Euc4 (F_base z) ∘ F_base) := by
        rw [hFpatch_b hzb]
        exact Filter.eventually_of_mem (hWb_open.mem_nhds hzb) fun y hy => congrArg _ (hFpatch_b hy)
      rw [hev.fderiv_eq]; exact hFbase_bij z hzb.1
    · rcases mem_iUnion.mp hzh with ⟨k, hzk⟩
      have hev : (chartAt Euc4 (F_patch z) ∘ F_patch) =ᶠ[𝓝 z]
          (chartAt Euc4 (F_g k (affDisc4DInv (c k) (r k) z)) ∘ (F_g k ∘ affDisc4DInv (c k) (r k))) := by
        rw [hFpatch_h k hzk]
        exact Filter.eventually_of_mem ((hWh_open k).mem_nhds hzk) fun y hy => congrArg _ (hFpatch_h k hy)
      rw [hev.fderiv_eq]
      let e := chartAt Euc4 (F_g k (affDisc4DInv (c k) (r k) z))
      have hfg_at : ContDiffAt ℝ ∞ (e ∘ F_g k) (affDisc4DInv (c k) (r k) z) :=
        contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (affDisc4DInv (c k) (r k) z)
            ((hFg_cd k).contMDiffAt ((hWk_open k).mem_nhds hzk.1)))
      change Function.Bijective (fderiv ℝ ((e ∘ F_g k) ∘ affDisc4DInv (c k) (r k)) z)
      rw [fderiv_comp z (hfg_at.differentiableAt (by simp))
        ((contDiff_affDisc4DInv (c k) (r k)).differentiable (by simp) z)]
      exact (hFg_bij k (affDisc4DInv (c k) (r k) z) hzk.1).comp (affDisc4DInv_bijective_fderiv (c k) (hr0 k).ne' z)
  have hFpatch_far : ∀ p : StandardHandle, (∀ k : Fin m, (1 + ε_col) * r k ≤ ‖(p.1 : Euc2) - c k‖) →
      F_patch (handleToEuc4 p) = F_base (handleToEuc4 p) := fun p hp => by
    dsimp only [F_patch]; rw [dite_eq_right]
    rintro ⟨k, hk⟩
    have h1 : (1 + ε_col) * r k ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - c k‖ := by
      simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp k
    nlinarith only [hk, h1, hr0 k, hεcol_pos]
  have hFpatch_bdy : ∀ p : attachingRegion, F_patch (handleToEuc4 p.1) = b.map p := fun p => by
    rw [hFpatch_far p.1, hFbase_b p]
    intro k
    have hnorm1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have htri := norm_sub_norm_le (p.1.1 : Euc2) (c k)
    linarith only [hnorm1, htri, hcol_in k]
  have hFpatch_img : ∀ p : StandardHandle, F_patch (handleToEuc4 p) ∈
      (F_base '' (handleToEuc4 '' P_base)) ∪ (⋃ k : Fin m, Set.range (D k).disc.framing) ∪
      (⋃ k : Fin m, V_k k) := fun p => by
    dsimp only [F_patch]
    split_ifs with hex
    · let k := hex.choose
      have hk_lt : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - c k‖ < (1 + 3 / 4 * ε_col) * r k := hex.choose_spec
      let w : Euc4 := affDisc4DInv (c k) (r k) (handleToEuc4 p)
      have hw1_le : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + ε_col := by
        dsimp only [w]; rw [haffInv_norm, div_le_iff₀ (hr0 k)]; nlinarith only [hk_lt, hr0 k, hεcol_pos]
      have hw2_le : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by
        simpa [w, affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2
      have hw_W : w ∈ W_k k := hWk_sub k ⟨hw1_le, hw2_le⟩
      by_cases h1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ_k k
      · rw [hFg_in k w hw_W h1]
        left; right; refine mem_iUnion.mpr ⟨k, ?_⟩
        let q : StandardHandle := (⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr (by linarith only [h1, hδk0 k])⟩,
          ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hw2_le⟩)
        refine ⟨q, ?_⟩
        rw [← (D k).disc.extMap_eq]; exact congrArg _ (euc2ProdToEuc4_euc4ToEuc2Prod w)
      · by_cases h2 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
        · exact Or.inr (mem_iUnion.mpr ⟨k, (hFg_V k w (le_of_not_ge h1) h2 hw2_le).1.1⟩)
        · left; left
          rcases hFg_img k w (le_of_not_ge h2) hw1_le hw2_le with ⟨w', ⟨hw'1, hw'2, hw'3⟩, hEq⟩
          rw [← hEq]; exact ⟨affDisc4D (c k) (r k) w', hcollar_mem_Pbase k w' hw'1 hw'2 hw'3, rfl⟩
    · push Not at hex
      left; left
      refine ⟨handleToEuc4 p, ⟨p, fun k => ?_, rfl⟩, rfl⟩
      have hge := hex k; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hge
      nlinarith only [hge, hr0 k, hεcol_pos]
  -- Step 5: Global non-core injectivity of `F_patch` on `StandardHandle`!
  have hFpatch_noncore_inj : ∀ p₁ p₂ : StandardHandle,
      (∀ k : Fin m, (1 / 2) * r k ≤ ‖(p₁.1 : Euc2) - c k‖) →
      F_patch (handleToEuc4 p₁) = F_patch (handleToEuc4 p₂) → p₁ = p₂ := by
    intro p₁ p₂ hp₁_nc hEq
    -- Helper: `affDisc4D (c l) (r l) w' ∈ handleToEuc4 '' P_far k` whenever `l ≠ k` and `1 ≤ ‖w'.1‖ ≤ 1 + ε_col`.
    have hcollar_in_Pfar : ∀ (k l : Fin m), l ≠ k → ∀ (w' : Euc4),
        1 ≤ ‖(euc4ToEuc2Prod w').1‖ → ‖(euc4ToEuc2Prod w').1‖ ≤ 1 + ε_col → ‖(euc4ToEuc2Prod w').2‖ ≤ 1 →
        affDisc4D (c l) (r l) w' ∈ handleToEuc4 '' P_far k := fun k l hlk w' h1 h2 h3 => by
      rcases hcollar_mem_Pbase l w' h1 h2 h3 with ⟨q, hqP, hqEq⟩
      refine ⟨q, ⟨hqP, ?_⟩, hqEq⟩
      have hqu : (q.1 : Euc2) = c l + r l • (euc4ToEuc2Prod w').1 := by
        have := congrArg (fun z => (euc4ToEuc2Prod z).1) hqEq
        simpa [handleToEuc4, affDisc4D, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      have hdl : ‖(q.1 : Euc2) - c l‖ ≤ (1 + ε_col) * r l := by
        rw [hqu, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 l)]
        nlinarith only [h2, hr0 l]
      have htri : ‖c k - c l‖ ≤ ‖(q.1 : Euc2) - c k‖ + ‖(q.1 : Euc2) - c l‖ := by
        rw [show c k - c l = ((q.1 : Euc2) - c l) - ((q.1 : Euc2) - c k) by abel]
        exact (norm_sub_le _ _).trans (by rw [add_comm])
      have hsep := hcol_disj hlk.symm
      nlinarith only [hsep, hdl, htri, hr0 k, hεcol_pos]
    -- Helper: handle a point `p_far` with `∀ l, (1 + 3/4 * ε_col) * r l ≤ ‖p_far.1 - c l‖` vs `p_in` in hole `k`.
    have hFar_vs_Hole : ∀ (pf pi : StandardHandle) (k : Fin m),
        (∀ l : Fin m, (1 + 3 / 4 * ε_col) * r l ≤ ‖(pf.1 : Euc2) - c l‖) →
        ‖(pi.1 : Euc2) - c k‖ < (1 + 3 / 4 * ε_col) * r k →
        F_base (handleToEuc4 pf) ≠ F_g k (affDisc4DInv (c k) (r k) (handleToEuc4 pi)) := by
      intro pf pi k hpf hpi hFeq
      have hpf_Pfar : handleToEuc4 pf ∈ handleToEuc4 '' P_far k :=
        ⟨pf, ⟨fun l => by nlinarith only [hpf l, hr0 l, hεcol_pos], hpf k⟩, rfl⟩
      have hpf_P : handleToEuc4 pf ∈ handleToEuc4 '' P_base :=
        ⟨pf, fun l => by nlinarith only [hpf l, hr0 l, hεcol_pos], rfl⟩
      let wi : Euc4 := affDisc4DInv (c k) (r k) (handleToEuc4 pi)
      have hwi1 : ‖(euc4ToEuc2Prod wi).1‖ < 1 + 3 / 4 * ε_col := by
        dsimp only [wi]; rw [haffInv_norm, div_lt_iff₀ (hr0 k)]
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hpi
      have hwi2 : ‖(euc4ToEuc2Prod wi).2‖ ≤ 1 := by
        simpa [wi, affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp pi.2.2
      have hwi_W : wi ∈ W_k k := hWk_sub k ⟨by linarith only [hwi1, hεcol_pos], hwi2⟩
      by_cases h1 : ‖(euc4ToEuc2Prod wi).1‖ ≤ 1 - δ_k k
      · rw [hFg_in k wi hwi_W h1] at hFeq
        let q : StandardHandle := (⟨(euc4ToEuc2Prod wi).1, mem_closedBall_zero_iff.mpr (by linarith only [h1, hδk0 k])⟩,
          ⟨(euc4ToEuc2Prod wi).2, mem_closedBall_zero_iff.mpr hwi2⟩)
        have hq_val : (D k).disc.framing q = F_base (handleToEuc4 pf) := by
          rw [← (D k).disc.extMap_eq]; exact (congrArg _ (euc2ProdToEuc4_euc4ToEuc2Prod wi)).trans hFeq.symm
        exact Set.disjoint_left.mp (hD_open_disj_base k)
          ⟨q, mem_ball_zero_iff.mpr (by change ‖(euc4ToEuc2Prod wi).1‖ < 1; linarith only [h1, hδk0 k]), hq_val⟩
          ⟨handleToEuc4 pf, hpf_P, rfl⟩
      · by_cases h2 : ‖(euc4ToEuc2Prod wi).1‖ ≤ 1
        · exact (hFg_V k wi (le_of_not_ge h1) h2 hwi2).2 ⟨handleToEuc4 pf, hpf_Pfar, hFeq⟩
        · by_cases hpf_close : ‖(pf.1 : Euc2) - c k‖ ≤ (1 + ε_col) * r k
          · let wf : Euc4 := affDisc4DInv (c k) (r k) (handleToEuc4 pf)
            have hwf1_lo : 1 + 3 / 4 * ε_col ≤ ‖(euc4ToEuc2Prod wf).1‖ := by
              dsimp only [wf]; rw [haffInv_norm, le_div_iff₀ (hr0 k)]
              simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hpf k
            have hwf1_hi : ‖(euc4ToEuc2Prod wf).1‖ ≤ 1 + ε_col := by
              dsimp only [wf]; rw [haffInv_norm, div_le_iff₀ (hr0 k)]
              simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hpf_close
            have hwf2 : ‖(euc4ToEuc2Prod wf).2‖ ≤ 1 := by
              simpa [wf, affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp pf.2.2
            have hFgf : F_g k wf = F_base (handleToEuc4 pf) := by
              rw [hFg_out k wf (hWk_sub k ⟨hwf1_hi, hwf2⟩) (by linarith only [hwf1_lo, hεcol_pos]),
                affDisc4D_rightInv (c k) (hr0 k).ne']
            have hw_eq := hFg_inj k ⟨by linarith only [hwf1_lo, hεcol_pos], hwf1_hi, hwf2⟩
              ⟨by linarith only [le_of_not_ge h2], by linarith only [hwi1, hεcol_pos], hwi2⟩
              (hFgf.trans hFeq)
            rw [hw_eq] at hwf1_lo; linarith only [hwf1_lo, hwi1]
          · rcases hFg_img k wi (le_of_not_ge h2) (by linarith only [hwi1, hεcol_pos]) hwi2 with
              ⟨w', ⟨hw'1, hw'2, hw'3⟩, hw'Eq⟩
            have hz_eq := hFbase_inj hpf_P (hcollar_mem_Pbase k w' hw'1 hw'2 hw'3) (hFeq.trans hw'Eq.symm)
            have hdist : ‖(pf.1 : Euc2) - c k‖ ≤ (1 + ε_col) * r k := by
              have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hz_eq
              simp only [handleToEuc4, affDisc4D, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
              rw [h1, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k)]
              nlinarith only [hw'2, hr0 k]
            exact hpf_close hdist
    -- Now split on whether `p₁` and `p₂` lie in a hole or in `Far`:
    dsimp only [F_patch] at hEq
    split_ifs at hEq with hex1 hex2 hex2
    · -- Both in holes `k₁ := hex1.choose` and `k₂ := hex2.choose`:
      let k₁ := hex1.choose; let k₂ := hex2.choose
      have hk1_lt : ‖(euc4ToEuc2Prod (handleToEuc4 p₁)).1 - c k₁‖ < (1 + 3 / 4 * ε_col) * r k₁ := hex1.choose_spec
      have hk2_lt : ‖(euc4ToEuc2Prod (handleToEuc4 p₂)).1 - c k₂‖ < (1 + 3 / 4 * ε_col) * r k₂ := hex2.choose_spec
      let w₁ : Euc4 := affDisc4DInv (c k₁) (r k₁) (handleToEuc4 p₁)
      let w₂ : Euc4 := affDisc4DInv (c k₂) (r k₂) (handleToEuc4 p₂)
      have hw1_lo : 1 / 2 ≤ ‖(euc4ToEuc2Prod w₁).1‖ := by
        dsimp only [w₁]; rw [haffInv_norm, le_div_iff₀ (hr0 k₁)]
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp₁_nc k₁
      have hw1_hi : ‖(euc4ToEuc2Prod w₁).1‖ ≤ 1 + ε_col := by
        dsimp only [w₁]; rw [haffInv_norm, div_le_iff₀ (hr0 k₁)]; nlinarith only [hk1_lt, hr0 k₁, hεcol_pos]
      have hw2_hi : ‖(euc4ToEuc2Prod w₂).1‖ ≤ 1 + ε_col := by
        dsimp only [w₂]; rw [haffInv_norm, div_le_iff₀ (hr0 k₂)]; nlinarith only [hk2_lt, hr0 k₂, hεcol_pos]
      have hw1_v : ‖(euc4ToEuc2Prod w₁).2‖ ≤ 1 := by
        simpa [w₁, affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p₁.2.2
      have hw2_v : ‖(euc4ToEuc2Prod w₂).2‖ ≤ 1 := by
        simpa [w₂, affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p₂.2.2
      have hw1_W : w₁ ∈ W_k k₁ := hWk_sub k₁ ⟨hw1_hi, hw1_v⟩
      have hw2_W : w₂ ∈ W_k k₂ := hWk_sub k₂ ⟨hw2_hi, hw2_v⟩
      by_cases hkk : k₁ = k₂
      · -- Same hole `k₁ = k₂`:
        change F_g k₁ w₁ = F_g k₂ w₂ at hEq
        let w₂' : Euc4 := affDisc4DInv (c k₁) (r k₁) (handleToEuc4 p₂)
        have hw2'_eq : w₂' = w₂ := by simp only [w₂', w₂, hkk]
        have hEq' : F_g k₁ w₁ = F_g k₁ w₂' := hEq.trans (by simp only [w₂', w₂, hkk])
        have hw2'_hi : ‖(euc4ToEuc2Prod w₂').1‖ ≤ 1 + ε_col := hw2'_eq ▸ hw2_hi
        have hw2'_v : ‖(euc4ToEuc2Prod w₂').2‖ ≤ 1 := hw2'_eq ▸ hw2_v
        have hw2'_W : w₂' ∈ W_k k₁ := by rw [hw2'_eq, hkk]; exact hw2_W
        by_cases hw2_lo : 1 / 2 ≤ ‖(euc4ToEuc2Prod w₂').1‖
        · have hwEq := hFg_inj k₁ ⟨hw1_lo, hw1_hi, hw1_v⟩ ⟨hw2_lo, hw2'_hi, hw2'_v⟩ hEq'
          have hzEq := congrArg (affDisc4D (c k₁) (r k₁)) hwEq
          rw [affDisc4D_rightInv (c k₁) (hr0 k₁).ne', affDisc4D_rightInv (c k₁) (hr0 k₁).ne'] at hzEq
          exact isEmbedding_handleToEuc4.injective hzEq
        · push Not at hw2_lo
          have hw2_le : ‖(euc4ToEuc2Prod w₂').1‖ ≤ 1 - δ_k k₁ := by linarith only [hw2_lo, hδk8 k₁]
          rw [hFg_in k₁ w₂' hw2'_W hw2_le] at hEq'
          let q₂ : StandardHandle := (⟨(euc4ToEuc2Prod w₂').1, mem_closedBall_zero_iff.mpr (by linarith)⟩,
            ⟨(euc4ToEuc2Prod w₂').2, mem_closedBall_zero_iff.mpr hw2'_v⟩)
          have hq2_eq : (D k₁).disc.extMap w₂' = (D k₁).disc.framing q₂ := by
            rw [← (D k₁).disc.extMap_eq]; exact congrArg _ (euc2ProdToEuc4_euc4ToEuc2Prod w₂').symm
          rw [hq2_eq] at hEq'
          exfalso
          by_cases h1 : ‖(euc4ToEuc2Prod w₁).1‖ ≤ 1 - δ_k k₁
          · rw [hFg_in k₁ w₁ hw1_W h1] at hEq'
            let q₁ : StandardHandle := (⟨(euc4ToEuc2Prod w₁).1, mem_closedBall_zero_iff.mpr (by linarith only [h1, hδk0 k₁])⟩,
              ⟨(euc4ToEuc2Prod w₁).2, mem_closedBall_zero_iff.mpr hw1_v⟩)
            have hq1_eq : (D k₁).disc.framing q₁ = (D k₁).disc.framing q₂ := by
              rw [← (D k₁).disc.extMap_eq]; exact (congrArg _ (euc2ProdToEuc4_euc4ToEuc2Prod w₁)).trans hEq'
            have hq := hD_collar_inj k₁ q₁ q₂ hw1_lo hq1_eq
            have h1' := congrArg (fun q : StandardHandle => ‖(q.1 : Euc2)‖) hq
            change ‖(euc4ToEuc2Prod w₁).1‖ = ‖(euc4ToEuc2Prod w₂').1‖ at h1'
            linarith only [hw1_lo, hw2_lo, h1']
          · by_cases h2 : ‖(euc4ToEuc2Prod w₁).1‖ ≤ 1
            · exact (hFg_V k₁ w₁ (le_of_not_ge h1) h2 hw1_v).1.2 ⟨q₂, by change ‖(euc4ToEuc2Prod w₂').1‖ ≤ 5 / 8; linarith, hEq'.symm⟩
            · rcases hFg_img k₁ w₁ (le_of_not_ge h2) hw1_hi hw1_v with ⟨w', ⟨hw'1, hw'2, hw'3⟩, hw'Eq⟩
              exact Set.disjoint_left.mp (hD_open_disj_base k₁)
                ⟨q₂, mem_ball_zero_iff.mpr (by change ‖(euc4ToEuc2Prod w₂').1‖ < 1; linarith), hEq'.symm.trans hw'Eq.symm⟩
                ⟨affDisc4D (c k₁) (r k₁) w', hcollar_mem_Pbase k₁ w' hw'1 hw'2 hw'3, rfl⟩
      · -- Distinct holes `k₁ ≠ k₂`:
        change F_g k₁ w₁ = F_g k₂ w₂ at hEq
        exfalso
        by_cases h1 : ‖(euc4ToEuc2Prod w₁).1‖ ≤ 1 - δ_k k₁
        · rw [hFg_in k₁ w₁ hw1_W h1] at hEq
          let q₁ : StandardHandle := (⟨(euc4ToEuc2Prod w₁).1, mem_closedBall_zero_iff.mpr (by linarith only [h1, hδk0 k₁])⟩,
            ⟨(euc4ToEuc2Prod w₁).2, mem_closedBall_zero_iff.mpr hw1_v⟩)
          have hq1_val : (D k₁).disc.extMap w₁ = (D k₁).disc.framing q₁ := by
            rw [← (D k₁).disc.extMap_eq]; exact congrArg _ (euc2ProdToEuc4_euc4ToEuc2Prod w₁).symm
          rw [hq1_val] at hEq
          by_cases h2a : ‖(euc4ToEuc2Prod w₂).1‖ ≤ 1 - δ_k k₂
          · rw [hFg_in k₂ w₂ hw2_W h2a] at hEq
            let q₂ : StandardHandle := (⟨(euc4ToEuc2Prod w₂).1, mem_closedBall_zero_iff.mpr (by linarith only [h2a, hδk0 k₂])⟩,
              ⟨(euc4ToEuc2Prod w₂).2, mem_closedBall_zero_iff.mpr hw2_v⟩)
            have hq2_val : (D k₂).disc.extMap w₂ = (D k₂).disc.framing q₂ := by
              rw [← (D k₂).disc.extMap_eq]; exact congrArg _ (euc2ProdToEuc4_euc4ToEuc2Prod w₂).symm
            exact Set.disjoint_left.mp (hD_collar_disj k₁ k₂ hkk)
              ⟨q₁, hw1_lo, rfl⟩ ⟨q₂, (hq2_val.symm.trans hEq.symm)⟩
          · by_cases h2b : ‖(euc4ToEuc2Prod w₂).1‖ ≤ 1
            · exact Set.disjoint_left.mp (hVk_disj_other k₂ k₁ (Ne.symm hkk))
                (hFg_V k₂ w₂ (le_of_not_ge h2a) h2b hw2_v).1.1 ⟨q₁, hEq⟩
            · rcases hFg_img k₂ w₂ (le_of_not_ge h2b) hw2_hi hw2_v with ⟨w', ⟨hw'1, hw'2, hw'3⟩, hw'Eq⟩
              exact Set.disjoint_left.mp (hD_open_disj_base k₁)
                ⟨q₁, mem_ball_zero_iff.mpr (by change ‖(euc4ToEuc2Prod w₁).1‖ < 1; linarith only [h1, hδk0 k₁]),
                  hEq.trans hw'Eq.symm⟩
                ⟨affDisc4D (c k₂) (r k₂) w', hcollar_mem_Pbase k₂ w' hw'1 hw'2 hw'3, rfl⟩
        · by_cases h1b : ‖(euc4ToEuc2Prod w₁).1‖ ≤ 1
          · have hV1 := hFg_V k₁ w₁ (le_of_not_ge h1) h1b hw1_v
            by_cases h2a : ‖(euc4ToEuc2Prod w₂).1‖ ≤ 1 - δ_k k₂
            · rw [hFg_in k₂ w₂ hw2_W h2a] at hEq
              let q₂ : StandardHandle := (⟨(euc4ToEuc2Prod w₂).1, mem_closedBall_zero_iff.mpr (by linarith only [h2a, hδk0 k₂])⟩,
                ⟨(euc4ToEuc2Prod w₂).2, mem_closedBall_zero_iff.mpr hw2_v⟩)
              have hq2_val : (D k₂).disc.framing q₂ = F_g k₁ w₁ := by
                rw [← (D k₂).disc.extMap_eq]; exact (congrArg _ (euc2ProdToEuc4_euc4ToEuc2Prod w₂)).trans hEq.symm
              exact Set.disjoint_left.mp (hVk_disj_other k₁ k₂ hkk) hV1.1.1 ⟨q₂, hq2_val⟩
            · by_cases h2b : ‖(euc4ToEuc2Prod w₂).1‖ ≤ 1
              · exact Set.disjoint_left.mp (hVk_pw hkk) hV1.1.1 (hEq ▸ (hFg_V k₂ w₂ (le_of_not_ge h2a) h2b hw2_v).1.1)
              · rcases hFg_img k₂ w₂ (le_of_not_ge h2b) hw2_hi hw2_v with ⟨w', ⟨hw'1, hw'2, hw'3⟩, hw'Eq⟩
                exact hV1.2 ⟨affDisc4D (c k₂) (r k₂) w', hcollar_in_Pfar k₁ k₂ (Ne.symm hkk) w' hw'1 hw'2 hw'3,
                  hw'Eq.trans hEq.symm⟩
          · rcases hFg_img k₁ w₁ (le_of_not_ge h1b) hw1_hi hw1_v with ⟨w₁', ⟨hw1'1, hw1'2, hw1'3⟩, hw1'Eq⟩
            by_cases h2a : ‖(euc4ToEuc2Prod w₂).1‖ ≤ 1 - δ_k k₂
            · rw [hFg_in k₂ w₂ hw2_W h2a] at hEq
              let q₂ : StandardHandle := (⟨(euc4ToEuc2Prod w₂).1, mem_closedBall_zero_iff.mpr (by linarith only [h2a, hδk0 k₂])⟩,
                ⟨(euc4ToEuc2Prod w₂).2, mem_closedBall_zero_iff.mpr hw2_v⟩)
              have hq2_val : (D k₂).disc.framing q₂ = F_base (affDisc4D (c k₁) (r k₁) w₁') := by
                rw [← (D k₂).disc.extMap_eq]; exact (congrArg _ (euc2ProdToEuc4_euc4ToEuc2Prod w₂)).trans (hEq.symm.trans hw1'Eq.symm)
              exact Set.disjoint_left.mp (hD_open_disj_base k₂)
                ⟨q₂, mem_ball_zero_iff.mpr (by change ‖(euc4ToEuc2Prod w₂).1‖ < 1; linarith only [h2a, hδk0 k₂]), hq2_val⟩
                ⟨affDisc4D (c k₁) (r k₁) w₁', hcollar_mem_Pbase k₁ w₁' hw1'1 hw1'2 hw1'3, rfl⟩
            · by_cases h2b : ‖(euc4ToEuc2Prod w₂).1‖ ≤ 1
              · exact (hFg_V k₂ w₂ (le_of_not_ge h2a) h2b hw2_v).2
                  ⟨affDisc4D (c k₁) (r k₁) w₁', hcollar_in_Pfar k₂ k₁ hkk w₁' hw1'1 hw1'2 hw1'3, hw1'Eq.trans hEq⟩
              · rcases hFg_img k₂ w₂ (le_of_not_ge h2b) hw2_hi hw2_v with ⟨w₂', ⟨hw2'1, hw2'2, hw2'3⟩, hw2'Eq⟩
                have hzEq := hFbase_inj (hcollar_mem_Pbase k₁ w₁' hw1'1 hw1'2 hw1'3)
                  (hcollar_mem_Pbase k₂ w₂' hw2'1 hw2'2 hw2'3) (hw1'Eq.trans (hEq.trans hw2'Eq.symm))
                have huEq := congrArg (fun z => (euc4ToEuc2Prod z).1) hzEq
                simp only [affDisc4D, euc4ToEuc2Prod_euc2ProdToEuc4] at huEq
                have hsep := hcol_disj hkk
                have hd1 : ‖r k₁ • (euc4ToEuc2Prod w₁').1‖ ≤ (1 + ε_col) * r k₁ := by
                  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k₁)]; nlinarith only [hw1'2, hr0 k₁]
                have hd2 : ‖r k₂ • (euc4ToEuc2Prod w₂').1‖ ≤ (1 + ε_col) * r k₂ := by
                  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k₂)]; nlinarith only [hw2'2, hr0 k₂]
                have hdiff : c k₁ - c k₂ = r k₂ • (euc4ToEuc2Prod w₂').1 - r k₁ • (euc4ToEuc2Prod w₁').1 := by
                  rw [sub_eq_sub_iff_add_eq_add]
                  calc c k₁ + r k₁ • (euc4ToEuc2Prod w₁').1 = c k₂ + r k₂ • (euc4ToEuc2Prod w₂').1 := huEq
                    _ = r k₂ • (euc4ToEuc2Prod w₂').1 + c k₂ := add_comm _ _
                have htri := (hdiff ▸ norm_sub_le (r k₂ • (euc4ToEuc2Prod w₂').1) (r k₁ • (euc4ToEuc2Prod w₁').1))
                linarith only [hsep, hd1, hd2, htri]
    · -- `p₁` in hole `hex1.choose`, `p₂` in `Far`:
      push Not at hex2
      exact absurd hEq.symm (hFar_vs_Hole p₂ p₁ hex1.choose
        (fun l => by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hex2 l)
        (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hex1.choose_spec))
    · -- `p₁` in `Far`, `p₂` in hole `hex2.choose`:
      push Not at hex1
      exact absurd hEq (hFar_vs_Hole p₁ p₂ hex2.choose
        (fun l => by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hex1 l)
        (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hex2.choose_spec))
    · -- Both in `Far`:
      push Not at hex1 hex2
      have hp1_P : handleToEuc4 p₁ ∈ handleToEuc4 '' P_base :=
        ⟨p₁, fun l => by
          have h := hex1 l; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h
          nlinarith only [h, hr0 l, hεcol_pos], rfl⟩
      have hp2_P : handleToEuc4 p₂ ∈ handleToEuc4 '' P_base :=
        ⟨p₂, fun l => by
          have h := hex2 l; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h
          nlinarith only [h, hr0 l, hεcol_pos], rfl⟩
      exact isEmbedding_handleToEuc4.injective (hFbase_inj hp1_P hp2_P hEq)
  -- Step 6: Extend `F_patch` smoothly to global `E_glob : Euc4 → M` and assemble `C : SmoothCap4D b`!
  obtain ⟨E_glob, hE_cd, hE_ev, hE_eq⟩ := extend_contMDiffOn_standardHandle_to_euc4 hWp_open hWp_sub hFpatch_cd
  have hE_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) (handleToEuc4 p)) := fun p => by
    have hev : (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (F_patch (handleToEuc4 p)) ∘ F_patch) := by
      rw [hE_eq p]
      exact (hE_ev (handleToEuc4 p) ⟨p, mem_univ p, rfl⟩).mono fun y hy => congrArg _ hy
    rw [hev.fderiv_eq]
    exact hFpatch_bij (handleToEuc4 p) (hWp_sub ⟨p, mem_univ p, rfl⟩)
  have hE_loc_inj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p, Set.InjOn (fun q : StandardHandle => E_glob (handleToEuc4 q)) U := by
    intro p
    let z₀ := handleToEuc4 p
    let e := chartAt Euc4 (E_glob z₀)
    have hcd : ContDiffAt ℝ ∞ (e ∘ E_glob) z₀ :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀ hE_cd.contMDiffAt)
    let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ E_glob) z₀)
      (LinearMap.ker_eq_bot.mpr (hE_bij p).1) (LinearMap.range_eq_top.mpr (hE_bij p).2)
    have hstrict : HasStrictFDerivAt (e ∘ E_glob) (L : Euc4 →L[ℝ] Euc4) z₀ := hcd.hasStrictFDerivAt_fderiv (by simp)
    let ph := hstrict.toOpenPartialHomeomorph (e ∘ E_glob)
    refine ⟨handleToEuc4 ⁻¹' ph.source, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds
      (ph.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source), fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    exact isEmbedding_handleToEuc4.injective (ph.injOn hq₁ hq₂ (congrArg e hEq))
  let discOut : CInfFramedDisc b :=
    { framing := ⟨fun p => E_glob (handleToEuc4 p), hE_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      locally_injective := hE_loc_inj
      extMap := E_glob
      contMDiff_extMap := hE_cd
      extMap_eq := fun _ => rfl
      agrees_boundary := fun p => (hE_eq p.1).trans (hFpatch_bdy p)
      disjoint_K := by
        rw [Set.disjoint_left]
        rintro _ ⟨p, rfl⟩ hyK
        change E_glob (handleToEuc4 p) ∈ K at hyK
        rw [hE_eq p] at hyK
        rcases hFpatch_img p with (hB | hD) | hV
        · exact Set.disjoint_left.mp hFbase_K hB hyK
        · rcases mem_iUnion.mp hD with ⟨k, hk⟩
          exact Set.disjoint_left.mp (D k).disc.disjoint_K hk hyK
        · rcases mem_iUnion.mp hV with ⟨k, hk⟩
          exact Set.disjoint_left.mp (hVk_K k) hk hyK }
  have hopen_disj : Disjoint (discOut.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range b.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp_open, rfl⟩ ⟨q_b, hqb⟩
    change b.map q_b = E_glob (handleToEuc4 p) at hqb
    rw [hE_eq p, ← hFpatch_bdy q_b] at hqb
    have hqb_nc : ∀ k : Fin m, (1 / 2) * r k ≤ ‖(q_b.1.1 : Euc2) - c k‖ := fun k => by
      have h1 : ‖(q_b.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q_b.2
      have htri := norm_sub_norm_le (q_b.1.1 : Euc2) (c k)
      linarith only [h1, htri, hc_in k, hr0 k]
    have hpq := hFpatch_noncore_inj q_b.1 p hqb_nc hqb
    have hlt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp_open
    have h1 : ‖(q_b.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q_b.2
    rw [hpq] at h1; linarith
  refine ⟨⟨discOut, hE_bij, hopen_disj⟩, ε_col, hεcol_pos, hcol_in,
    fun p hp => (hE_eq p).trans (hFpatch_far p hp), ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩; change E_glob (handleToEuc4 p) ∈ _; rw [hE_eq p]; exact hFpatch_img p
  · intro k z hzu hzv
    have hz_u_lt1 : ‖(euc4ToEuc2Prod z).1‖ < 1 := by
      calc ‖(euc4ToEuc2Prod z).1‖ = ‖c k + ((euc4ToEuc2Prod z).1 - c k)‖ := by rw [add_sub_cancel]
        _ ≤ ‖c k‖ + ‖(euc4ToEuc2Prod z).1 - c k‖ := norm_add_le _ _
        _ < ‖c k‖ + (1 / 2) * r k := by linarith
        _ < 1 := by linarith [hc_in k, hr0 k]
    let p_z : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz_u_lt1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hzv⟩)
    have hpz : handleToEuc4 p_z = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    have hE_z : E_glob =ᶠ[𝓝 z] F_patch := hE_ev z ⟨p_z, mem_univ p_z, hpz⟩
    let O_k : Set Euc4 := W_h k ∩ {w : Euc4 | ‖(euc4ToEuc2Prod w).1 - c k‖ < (1 / 2) * r k}
    have hOk_open : IsOpen O_k :=
      (hWh_open k).inter (isOpen_lt ((euc4FstCLM.continuous.sub continuous_const).norm) continuous_const)
    have hz_Ok : z ∈ O_k := by
      refine ⟨⟨hWk_sub k ⟨?_, ?_⟩, ?_⟩, hzu⟩
      · rw [haffInv_norm, div_le_iff₀ (hr0 k)]; nlinarith only [hzu, hr0 k, hεcol_pos]
      · simpa [affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4] using hzv
      · change ‖(euc4ToEuc2Prod (affDisc4DInv (c k) (r k) z)).1‖ < 1 + ε_col
        rw [haffInv_norm, div_lt_iff₀ (hr0 k)]; nlinarith only [hzu, hr0 k, hεcol_pos]
    filter_upwards [hE_z, hOk_open.mem_nhds hz_Ok] with y hyE hyO
    change E_glob y = (D k).disc.extMap (affDisc4DInv (c k) (r k) y)
    rw [hyE, hFpatch_h k hyO.1]
    have hyw_le : ‖(euc4ToEuc2Prod (affDisc4DInv (c k) (r k) y)).1‖ ≤ 1 - δ_k k := by
      rw [haffInv_norm, div_le_iff₀ (hr0 k)]
      have h1 : ‖(euc4ToEuc2Prod y).1 - c k‖ < (1 / 2) * r k := hyO.2
      nlinarith only [h1, hδk8 k, hr0 k]
    exact hFg_in k _ hyO.1.1 hyw_le
  · intro p₁ p₂ hp₁_nc hEq
    change E_glob (handleToEuc4 p₁) = E_glob (handleToEuc4 p₂) at hEq
    rw [hE_eq p₁, hE_eq p₂] at hEq
    exact hFpatch_noncore_inj p₁ p₂ hp₁_nc hEq

end ExactMultiPunctureGluing

end Poincare4DModern.Core

