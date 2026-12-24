import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01A1_TaylorAndSpeed4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` Exterior Annulus — Module 01B0: Exit-Turn Helpers
(`BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01B0_ExitTurnHelpers4D`)

Modular `< 300`-line helper lemmas for `ChildBAnn_01B_ExitTurnModel4D`:
1. `childBAnn_smoothEucDiffeo_det_pos_of_pos`: constant Jacobian determinant sign on `Euc 2`.
2. `childBAnn_horizShrink3D_regular`: smooth horizontal width-shrinking strip regularity/injectivity.
3. `childBAnn_exitStage3_regular`: smooth vertical Taylor+GL2 straightening stage regularity,
   injectivity, and `a_exit`-proximity bound.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ExitTurnHelpers

/-- Explicit 2×2 determinant formula for any `M : Euc 2 →L[ℝ] Euc 2`. -/
lemma childBAnn_clm2_det_eq (M : Euc 2 →L[ℝ] Euc 2) :
    LinearMap.det M.toLinearMap =
      M (WithLp.toLp 2 ![(1 : ℝ), 0]) 0 * M (WithLp.toLp 2 ![(0 : ℝ), 1]) 1 -
      M (WithLp.toLp 2 ![(0 : ℝ), 1]) 0 * M (WithLp.toLp 2 ![(1 : ℝ), 0]) 1 := by
  let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hb0 : b2 0 = WithLp.toLp 2 ![(1 : ℝ), 0] := by
    ext i; fin_cases i <;> simp [b2, EuclideanSpace.basisFun_apply]
  have hb1 : b2 1 = WithLp.toLp 2 ![(0 : ℝ), 1] := by
    ext i; fin_cases i <;> simp [b2, EuclideanSpace.basisFun_apply]
  rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, b2]
  change M (b2 0) 0 * M (b2 1) 1 - M (b2 1) 0 * M (b2 0) 1 = _
  rw [hb0, hb1]

/-- On the connected plane `Euc 2`, a global smooth diffeomorphism `Ψ : SmoothEucDiffeo 2` has
constant Jacobian determinant sign: if `0 < det (DΨ(p₀) ∘ L)` at one point `p₀` for a bijective
linear map `L`, then `0 < det (DΨ(p) ∘ L)` at every `p : Euc 2`. -/
lemma childBAnn_smoothEucDiffeo_det_pos_of_pos
    (Ψ : SmoothEucDiffeo 2) (L : Euc 2 →L[ℝ] Euc 2) (hL : Function.Bijective L)
    (p₀ p : Euc 2)
    (hpos : 0 < LinearMap.det ((fderiv ℝ Ψ.toEquiv p₀).comp L).toLinearMap) :
    0 < LinearMap.det ((fderiv ℝ Ψ.toEquiv p).comp L).toLinearMap := by
  let γ : ℝ → Euc 2 := fun t => (1 - t) • p₀ + t • p
  let f : ℝ → ℝ := fun t => LinearMap.det ((fderiv ℝ Ψ.toEquiv (γ t)).comp L).toLinearMap
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
  have hf_cont : Continuous f := by
    have hfd : Continuous (fun q : Euc 2 => fderiv ℝ Ψ.toEquiv q) :=
      Ψ.contDiff_toFun.continuous_fderiv (by simp)
    have hev : ∀ (v : Euc 2) (i : Fin 2), Continuous (fun t : ℝ => (fderiv ℝ Ψ.toEquiv (γ t)) (L v) i) :=
      fun v i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        ((ContinuousLinearMap.apply ℝ (Euc 2) (L v)).continuous.comp (hfd.comp hγ_cont))
    have hfeq : f = fun t =>
        (fderiv ℝ Ψ.toEquiv (γ t)) (L (WithLp.toLp 2 ![(1 : ℝ), 0])) 0 *
          (fderiv ℝ Ψ.toEquiv (γ t)) (L (WithLp.toLp 2 ![(0 : ℝ), 1])) 1 -
        (fderiv ℝ Ψ.toEquiv (γ t)) (L (WithLp.toLp 2 ![(0 : ℝ), 1])) 0 *
          (fderiv ℝ Ψ.toEquiv (γ t)) (L (WithLp.toLp 2 ![(1 : ℝ), 0])) 1 := by
      funext t; exact childBAnn_clm2_det_eq ((fderiv ℝ Ψ.toEquiv (γ t)).comp L)
    rw [hfeq]
    exact ((hev _ 0).mul (hev _ 1)).sub ((hev _ 0).mul (hev _ 1))
  have hf_ne : ∀ t : ℝ, f t ≠ 0 := fun t => by
    have hbij : Function.Bijective (((fderiv ℝ Ψ.toEquiv (γ t)).comp L).toLinearMap) :=
      (Ψ.bijective_fderiv (γ t)).comp hL
    let heq := LinearEquiv.ofBijective _ hbij
    have hmul : LinearMap.det heq.toLinearMap * LinearMap.det heq.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      have hid : heq.toLinearMap.comp heq.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x => heq.apply_symm_apply x
      rw [hid, LinearMap.det_id]
    intro h0
    have h0' : LinearMap.det heq.toLinearMap = 0 := h0
    rw [h0', zero_mul] at hmul; norm_num at hmul
  by_contra hle
  rw [not_lt] at hle
  have h0 : f 0 = LinearMap.det ((fderiv ℝ Ψ.toEquiv p₀).comp L).toLinearMap := by
    dsimp only [f, γ]; simp
  have h1 : f 1 = LinearMap.det ((fderiv ℝ Ψ.toEquiv p).comp L).toLinearMap := by
    dsimp only [f, γ]; simp
  have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := ⟨h1 ▸ hle, h0 ▸ hpos.le⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' (a := (0 : ℝ)) (b := 1) zero_le_one hf_cont.continuousOn hmem
  exact hf_ne t ht

/-- Regularity & global injectivity of the horizontal width-shrinking strip
`G₁(p) = (Ψ(x₀ - c_in * (p 0 - 1), y + ρ(p 0) * p 2), R_base - ρ(p 0) * p 1)`. -/
lemma childBAnn_horizShrink3D_regular
    (Ψ : SmoothEucDiffeo 2) (x₀ y R_base c_in : ℝ) (ρ : ℝ → ℝ)
    (hc : 0 < c_in) (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ s, 0 < ρ s) :
    let G₁ : Euc 3 → Euc 3 := fun p =>
      let pt := Ψ.toEquiv (WithLp.toLp 2 ![x₀ - c_in * (p 0 - 1), y + ρ (p 0) * p 2])
      WithLp.toLp 2 ![pt 0, pt 1, R_base - ρ (p 0) * p 1]
    ContDiff ℝ ∞ G₁ ∧ (∀ p : Euc 3, Function.Bijective (fderiv ℝ G₁ p)) ∧ Function.Injective G₁ := by
  intro G₁
  let K₁ : Euc 3 → Euc 3 := fun p =>
    WithLp.toLp 2 ![x₀ - c_in * (p 0 - 1), y + ρ (p 0) * p 2, R_base - ρ (p 0) * p 1]
  let E : Euc 3 → Euc 3 := fun q =>
    let pt := Ψ.toEquiv (WithLp.toLp 2 ![q 0, q 1])
    WithLp.toLp 2 ![pt 0, pt 1, q 2]
  let E_inv : Euc 3 → Euc 3 := fun q =>
    let uv := Ψ.toEquiv.symm (WithLp.toLp 2 ![q 0, q 1])
    WithLp.toLp 2 ![uv 0, uv 1, q 2]
  have hcomp : G₁ = E ∘ K₁ := by funext p; ext i; fin_cases i <;> rfl
  have hp0 : ContDiff ℝ ∞ (fun q : Euc 3 => q 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have hp1 : ContDiff ℝ ∞ (fun q : Euc 3 => q 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have hp2 : ContDiff ℝ ∞ (fun q : Euc 3 => q 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hK₁_cd : ContDiff ℝ ∞ K₁ :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact contDiff_const.sub (contDiff_const.mul (hp0.sub contDiff_const))
      · exact contDiff_const.add ((hρ_cd.comp hp0).mul hp2)
      · exact contDiff_const.sub ((hρ_cd.comp hp0).mul hp1))
  have hE_cd : ContDiff ℝ ∞ E := by
    have hpt : ContDiff ℝ ∞ (fun q : Euc 3 => Ψ.toEquiv (WithLp.toLp 2 ![q 0, q 1])) :=
      Ψ.contDiff_toFun.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
        (contDiff_pi.mpr fun i => by fin_cases i; exact hp0; exact hp1))
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hpt
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hpt
      · exact hp2)
  have hEinv_cd : ContDiff ℝ ∞ E_inv := by
    have huv : ContDiff ℝ ∞ (fun q : Euc 3 => Ψ.toEquiv.symm (WithLp.toLp 2 ![q 0, q 1])) :=
      Ψ.contDiff_invFun.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
        (contDiff_pi.mpr fun i => by fin_cases i; exact hp0; exact hp1))
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp huv
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp huv
      · exact hp2)
  have hEleft : E_inv ∘ E = id := by
    funext q
    have hsym : Ψ.toEquiv.symm (WithLp.toLp 2 ![(E q) 0, (E q) 1]) = WithLp.toLp 2 ![q 0, q 1] := by
      rw [show (WithLp.toLp 2 ![(E q) 0, (E q) 1] : Euc 2) = Ψ.toEquiv (WithLp.toLp 2 ![q 0, q 1]) by
        ext j; fin_cases j <;> rfl, Ψ.toEquiv.symm_apply_apply]
    ext i; fin_cases i
    · change (Ψ.toEquiv.symm _) 0 = q 0; rw [hsym]; rfl
    · change (Ψ.toEquiv.symm _) 1 = q 1; rw [hsym]; rfl
    · rfl
  refine ⟨hcomp ▸ hE_cd.comp hK₁_cd, fun p => ?_, fun a b hEq => ?_⟩
  · suffices hinj : Function.Injective (fderiv ℝ G₁ p) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    rw [hcomp, fderiv_comp p (hE_cd.differentiable (by simp) _) (hK₁_cd.differentiable (by simp) p)]
    have hEinj : Function.Injective (fderiv ℝ E (K₁ p)) := by
      have h1 := fderiv_comp (K₁ p) (hEinv_cd.differentiable (by simp) _) (hE_cd.differentiable (by simp) _)
      rw [hEleft, fderiv_id] at h1
      intro u v huv
      have hu := congrArg (fun L : Euc 3 →L[ℝ] Euc 3 => L u) h1
      have hv := congrArg (fun L : Euc 3 →L[ℝ] Euc 3 => L v) h1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
      rw [hu, hv, huv]
    refine hEinj.comp ?_
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hγ := hv ▸ childBAnn_hasDerivAt_comp_line (hK₁_cd.differentiable (by simp) p)
    have hv0 : v 0 = 0 := by
      have h1 : HasDerivAt (fun t : ℝ => x₀ - c_in * (p 0 + t * v 0 - 1)) (-(c_in * v 0)) 0 := by
        have ha : HasDerivAt (fun t : ℝ => p 0 + t * v 0 - 1) (v 0) 0 :=
          ((((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (p 0)).sub_const 1).congr_deriv (one_mul _)
        exact (ha.const_mul c_in).const_sub x₀
      have h2 : HasDerivAt (fun t : ℝ => x₀ - c_in * (p 0 + t * v 0 - 1)) 0 0 :=
        (childBAnn_hasDerivAt_proj hγ 0).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => by simp [K₁])
      exact (mul_eq_zero.mp (neg_eq_zero.mp (h1.unique h2))).resolve_left hc.ne'
    have hv2 : v 2 = 0 := by
      have h1 : HasDerivAt (fun t : ℝ => y + ρ (p 0) * (p 2 + t * v 2)) (ρ (p 0) * v 2) 0 :=
        (((((hasDerivAt_id (0 : ℝ)).mul_const (v 2)).const_add (p 2)).congr_deriv (one_mul _)).const_mul
          (ρ (p 0))).const_add y
      have h2 : HasDerivAt (fun t : ℝ => y + ρ (p 0) * (p 2 + t * v 2)) 0 0 :=
        (childBAnn_hasDerivAt_proj hγ 1).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => by simp [K₁, hv0])
      exact (mul_eq_zero.mp (h1.unique h2)).resolve_left (hρ_pos (p 0)).ne'
    have hv1 : v 1 = 0 := by
      have h1 : HasDerivAt (fun t : ℝ => R_base - ρ (p 0) * (p 1 + t * v 1)) (-(ρ (p 0) * v 1)) 0 :=
        (((((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (p 1)).congr_deriv (one_mul _)).const_mul
          (ρ (p 0))).const_sub R_base
      have h2 : HasDerivAt (fun t : ℝ => R_base - ρ (p 0) * (p 1 + t * v 1)) 0 0 :=
        (childBAnn_hasDerivAt_proj hγ 2).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => by simp [K₁, hv0])
      exact (mul_eq_zero.mp (neg_eq_zero.mp (h1.unique h2))).resolve_left (hρ_pos (p 0)).ne'
    ext i; fin_cases i; exact hv0; exact hv1; exact hv2
  · have hKeq : K₁ a = K₁ b := by
      have h := congrArg E_inv (by simpa [hcomp] using hEq)
      simpa only [← Function.comp_apply (f := E_inv) (g := E), hEleft, id_eq] using h
    have h0 : a 0 = b 0 := by
      have := congrArg (fun v : Euc 3 => v 0) hKeq
      simp only [K₁, Matrix.cons_val_zero] at this
      nlinarith only [hc, this]
    have h2 : a 2 = b 2 := by
      have := congrArg (fun v : Euc 3 => v 1) hKeq
      simp only [K₁, Matrix.cons_val_one, h0] at this
      exact mul_left_cancel₀ (hρ_pos (b 0)).ne' (add_left_cancel this)
    have h1 : a 1 = b 1 := by
      have := congrArg (fun v : Euc 3 => v 2) hKeq
      simp only [K₁, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h0] at this
      have hpos := hρ_pos (b 0)
      nlinarith only [hpos, this]
    ext i; fin_cases i; exact h0; exact h1; exact h2

/-- Stage-3 vertical Taylor + `GL⁺(2)` straightening helper: packs smoothness, `fderiv`-bijectivity,
global injectivity on `ClosedD2`, and proximity to `Ψ p_turn` into a reusable lemma. -/
lemma childBAnn_exitStage3_regular
    (Ψ_adj : SmoothEucDiffeo 2) (p_turn : Euc 2) (flipW : Bool)
    (A : ℝ → (Euc 2 →L[ℝ] Euc 2)) {δ_tay δ_out R_mid : ℝ}
    (hA_cd : ContDiff ℝ ∞ A)
    (hA_1 : ∀ t, 1 ≤ t → A t = (fderiv ℝ Ψ_adj.toEquiv p_turn).comp (tgReflY2D flipW))
    (hA_bij : ∀ t, Function.Bijective (A t))
    (hδout0 : 0 < δ_out) (hδ_tay : δ_out ≤ δ_tay)
    (hTay : ∀ {δ χ : ℝ}, 0 < δ → δ ≤ δ_tay → 0 ≤ χ → χ ≤ 1 →
      let f : Euc 2 → Euc 2 := fun w =>
        (1 - χ) • (Ψ_adj.toEquiv p_turn + δ • fderiv ℝ Ψ_adj.toEquiv p_turn w) +
          χ • Ψ_adj.toEquiv (p_turn + δ • w)
      ContDiff ℝ ∞ f ∧ (∀ w : Euc 2, ‖w‖ < 3 / 2 → Function.Bijective (fderiv ℝ f w)) ∧
        Set.InjOn f ClosedD2)
    (σ : ℝ → ℝ) (hσ_cd : ContDiff ℝ ∞ σ) (hσ_dpos : ∀ s, 0 < deriv σ s) (hσ_mono : StrictMono σ) :
    let χ₁ : ℝ → ℝ := fun s => Real.smoothTransition (64 * (s - (11 / 8 + 1 / 128)))
    let χ₂ : ℝ → ℝ := fun s => Real.smoothTransition (64 * (s - (11 / 8 + 4 / 128)))
    let H₃ : ℝ → Euc 2 → Euc 2 := fun s w =>
      (1 - χ₁ s) • Ψ_adj.toEquiv (p_turn + δ_out • w) +
        χ₁ s • (Ψ_adj.toEquiv p_turn + δ_out • A (1 - χ₂ s) (tgReflY2D flipW w))
    let G₃ : Euc 3 → Euc 3 := fun p =>
      let w : Euc 2 := WithLp.toLp 2 ![p 1, p 2]
      WithLp.toLp 2 ![(H₃ (p 0) w) 0, (H₃ (p 0) w) 1, R_mid - σ (p 0)]
    ContDiff ℝ ∞ G₃ ∧
    (∀ p : Euc 3, (p 1) ^ 2 + (p 2) ^ 2 < 2 → Function.Bijective (fderiv ℝ G₃ p)) ∧
    Set.InjOn G₃ {p : Euc 3 | (p 1) ^ 2 + (p 2) ^ 2 ≤ 1} := by
  intro χ₁ χ₂ H₃ G₃
  have hχ₁_cd : ContDiff ℝ ∞ χ₁ := Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hχ₂_cd : ContDiff ℝ ∞ χ₂ := Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hR_bij : Function.Bijective (tgReflY2D flipW) :=
    Function.bijective_iff_has_inverse.mpr ⟨tgReflY2D flipW, tgReflY2D_invol flipW, tgReflY2D_invol flipW⟩
  have hG₃_cd : ContDiff ℝ ∞ G₃ := by
    have hp0 : ContDiff ℝ ∞ (fun p : Euc 3 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    have hw : ContDiff ℝ ∞ (fun p : Euc 3 => (WithLp.toLp 2 ![p 1, p 2] : Euc 2)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
        fin_cases i; exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
        exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)
    have hA_app : ContDiff ℝ ∞ (fun p : Euc 3 =>
        A (1 - χ₂ (p 0)) (tgReflY2D flipW (WithLp.toLp 2 ![p 1, p 2]))) :=
      (hA_cd.comp (contDiff_const.sub (hχ₂_cd.comp hp0))).clm_apply ((tgReflY2D flipW).contDiff.comp hw)
    have hH₃_cd : ContDiff ℝ ∞ (fun p : Euc 3 => H₃ (p 0) (WithLp.toLp 2 ![p 1, p 2])) :=
      ((contDiff_const.sub (hχ₁_cd.comp hp0)).smul
        (Ψ_adj.contDiff_toFun.comp (contDiff_const.add (hw.const_smul δ_out)))).add
        ((hχ₁_cd.comp hp0).smul (contDiff_const.add (hA_app.const_smul δ_out)))
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hH₃_cd
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hH₃_cd
      · exact contDiff_const.sub (hσ_cd.comp hp0))
  have hSlice : ∀ s : ℝ, (∀ w : Euc 2, ‖w‖ < 3 / 2 → Function.Bijective (fderiv ℝ (H₃ s) w)) ∧
      Set.InjOn (H₃ s) ClosedD2 := fun s => by
    by_cases h2 : s ≤ 11 / 8 + 4 / 128
    · have hχ₂0 : χ₂ s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      have hA_eq : ∀ w : Euc 2, A (1 - χ₂ s) (tgReflY2D flipW w) = fderiv ℝ Ψ_adj.toEquiv p_turn w := fun w => by
        rw [hχ₂0, sub_zero, hA_1 1 le_rfl]
        change (fderiv ℝ Ψ_adj.toEquiv p_turn) (tgReflY2D flipW (tgReflY2D flipW w)) = _
        rw [tgReflY2D_invol]
      have hHeq : H₃ s = fun w =>
          (1 - (1 - χ₁ s)) • (Ψ_adj.toEquiv p_turn + δ_out • fderiv ℝ Ψ_adj.toEquiv p_turn w) +
            (1 - χ₁ s) • Ψ_adj.toEquiv (p_turn + δ_out • w) := by
        funext w; simp only [H₃, hA_eq, sub_sub_cancel]; abel
      have h10 : 0 ≤ 1 - χ₁ s := by dsimp only [χ₁]; linarith [Real.smoothTransition.le_one (64 * (s - (11 / 8 + 1 / 128)))]
      have h11 : 1 - χ₁ s ≤ 1 := by dsimp only [χ₁]; linarith [Real.smoothTransition.nonneg (64 * (s - (11 / 8 + 1 / 128)))]
      obtain ⟨_, htbij, htinj⟩ := hTay hδout0 hδ_tay h10 h11
      rw [hHeq]; exact ⟨htbij, htinj⟩
    · have hχ₁1 : χ₁ s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have hHeq : H₃ s = fun w => Ψ_adj.toEquiv p_turn + (δ_out • (A (1 - χ₂ s)).comp (tgReflY2D flipW)) w := by
        funext w; simp [H₃, hχ₁1]
      have hL_bij : Function.Bijective (δ_out • (A (1 - χ₂ s)).comp (tgReflY2D flipW)) := by
        have hS : Function.Bijective (fun v : Euc 2 => δ_out • v) :=
          Function.bijective_iff_has_inverse.mpr ⟨fun v => δ_out⁻¹ • v,
            fun v => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hδout0.ne', one_smul],
            fun v => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hδout0.ne', one_smul]⟩
        exact hS.comp ((hA_bij (1 - χ₂ s)).comp hR_bij)
      refine ⟨fun w _ => ?_, fun w₁ _ w₂ _ hEq => ?_⟩
      · rw [hHeq, ((δ_out • (A (1 - χ₂ s)).comp (tgReflY2D flipW)).hasFDerivAt.const_add _).fderiv]
        exact hL_bij
      · rw [hHeq] at hEq; exact hL_bij.1 (add_left_cancel hEq)
  refine ⟨hG₃_cd, fun p hp => ?_, fun a ha b hb hEq => ?_⟩
  · have hwnorm : ‖(WithLp.toLp 2 ![p 1, p 2] : Euc 2)‖ < 3 / 2 := by
      have hsq : ‖(WithLp.toLp 2 ![p 1, p 2] : Euc 2)‖ ^ 2 = (p 1) ^ 2 + (p 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith only [hsq, hp, norm_nonneg (WithLp.toLp 2 ![p 1, p 2] : Euc 2)]
    have hr3_d : HasDerivAt (fun s => R_mid - σ s) (-deriv σ (p 0)) (p 0) :=
      (hσ_cd.differentiable (by simp) (p 0)).hasDerivAt.const_sub R_mid
    have hH_diff : DifferentiableAt ℝ (H₃ (p 0)) (WithLp.toLp 2 ![p 1, p 2]) := by
      have hcd : ContDiff ℝ ∞ (H₃ (p 0)) :=
        ((Ψ_adj.contDiff_toFun.comp (contDiff_const.add (contDiff_id.const_smul δ_out))).const_smul (1 - χ₁ (p 0))).add
          ((contDiff_const.add (((A (1 - χ₂ (p 0))).contDiff.comp (tgReflY2D flipW).contDiff).const_smul δ_out)).const_smul (χ₁ (p 0)))
      exact hcd.differentiable (by simp) _
    exact childBAnn_verticalDrop3D_bij (hG₃_cd.differentiable (by simp) p) hr3_d
      (neg_ne_zero.mpr (hσ_dpos (p 0)).ne') hH_diff ((hSlice (p 0)).1 _ hwnorm)
  · have hs_eq : a 0 = b 0 := by
      have h2 := congrArg (fun v : Euc 3 => v 2) hEq
      simp only [G₃, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
      exact hσ_mono.injective (by linarith)
    have hmemD2 : ∀ v : Euc 3, (v 1) ^ 2 + (v 2) ^ 2 ≤ 1 → (WithLp.toLp 2 ![v 1, v 2] : Euc 2) ∈ ClosedD2 :=
      fun v hv => by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖(WithLp.toLp 2 ![v 1, v 2] : Euc 2)‖ ^ 2 = (v 1) ^ 2 + (v 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        nlinarith only [hsq, hv, norm_nonneg (WithLp.toLp 2 ![v 1, v 2] : Euc 2)]
    have hHeq : H₃ (a 0) (WithLp.toLp 2 ![a 1, a 2]) = H₃ (a 0) (WithLp.toLp 2 ![b 1, b 2]) := by
      ext i; fin_cases i
      · simpa [G₃, hs_eq] using congrArg (fun v : Euc 3 => v 0) hEq
      · simpa [G₃, hs_eq] using congrArg (fun v : Euc 3 => v 1) hEq
    have hw_eq := (hSlice (a 0)).2 (hmemD2 a ha) (hmemD2 b hb) hHeq
    ext i; fin_cases i
    · exact hs_eq
    · simpa using congrArg (fun v : Euc 2 => v 0) hw_eq
    · simpa using congrArg (fun v : Euc 2 => v 1) hw_eq

end ExitTurnHelpers

#print axioms childBAnn_clm2_det_eq
#print axioms childBAnn_smoothEucDiffeo_det_pos_of_pos
#print axioms childBAnn_horizShrink3D_regular
#print axioms childBAnn_exitStage3_regular

end Poincare4DModern.Core
