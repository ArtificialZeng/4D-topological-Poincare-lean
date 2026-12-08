import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03C1_GluedNeckExt4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_06C5A_TubeNeckDisjMono4D

/-!
# Frontier #3 `Sub2.4` — Module 06C5C: Half-Open Monotone Glued-Neck Extension
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_06C5C_GluedNeckMonoExt4D`)

Upgrades `V0_03C1_GluedNeckExt4D.v0_exists_glued_neck_torus_chart_4d_ext` by swapping
`exists_matched_tubeNeck4D_disj` for `s24c_06c5_exists_matched_tubeNeck4D_disj_mono_halfOpen`,
producing `S24CGluedNeckFamilyMono` extending `V0GluedNeckFamilyExt` with two exact half-neck bounds:
1. **`hneck_outer_half_in_Ohalf`**: for ALL `0 < ρ' ≤ ρ_max`, `‖θ‖ = ‖φ‖ = 1`, `‖v‖ ≤ 17/16`,
   `1/16 ≤ ‖θ - e₀‖² + ‖φ - e₀‖² ≤ (9/32)²`, `torusMap ρ' (torusThickMap θ φ v) ∈ Ψ '' O_half`.
2. **`hneck_inner_half_s0_ge`**: for ALL `z ∈ modelPuncturedTorus4D`, `z ∈ torusChordOpenDom`,
   `9/32 ≤ ‖(torusChordInv z).1‖ < 5/16`, `torusMap ρ' z ∈ Ψ '' {p | y_min ≤ ‖p.1‖ ≤ R_cap ∧
   L/2 - ε_cap ≤ p.2 0 ≤ L + ε_cap ∧ |p.2 1| ≤ ε_cap}`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5
open scoped Manifold ContDiff RealInnerProductSpace

/-- Monotone half-open glued-neck bundle augmenting `V0GluedNeckFamilyExt` with:
- `hneck_outer_half_in_Ohalf`: outer half (`1/16 ≤ ‖θ-e₀‖²+‖φ-e₀‖² ≤ (9/32)²`, `‖v‖ ≤ 17/16`)
  lands strictly inside `Ψ '' O_half`;
- `hneck_inner_half_s0_ge`: inner half (`9/32 ≤ ‖q‖ < 5/16`) has `L / 2 - ε_cap ≤ s₀ ≤ L + ε_cap`
  and `y_min ≤ ‖y‖ ≤ R_cap`. -/
structure S24CGluedNeckFamilyMono
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (Ψ : Euc4 → M) (F_start : Euc4 → M) (T_end : Bool → Euc4 → M) (T_open : Bool → Set Euc4)
    (L R_cap ε_cap r_H : ℝ) (O_half : Set Euc4) where
  toExt : V0GluedNeckFamilyExt Ψ F_start T_end T_open L R_cap ε_cap r_H
  hneck_outer_half_in_Ohalf : ∀ {ρ'}, 0 < ρ' → ρ' ≤ toExt.toBase.ρ_max →
    ∀ {θ φ v : Euc 2}, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ ≤ 17 / 16 →
      (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 →
      ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 ≤ (9 / 32 : ℝ) ^ 2 →
      toExt.toBase.torusMap ρ' (torusThickMap θ φ v) ∈ Ψ '' O_half
  hneck_inner_half_s0_ge : ∀ {ρ'}, 0 < ρ' → ρ' ≤ toExt.toBase.ρ_max →
    ∀ z ∈ modelPuncturedTorus4D, z ∈ torusChordOpenDom →
      9 / 32 ≤ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ →
      ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16 →
      toExt.toBase.torusMap ρ' z ∈ Ψ '' {p : Euc4 |
        toExt.toBase.y_min ≤ ‖(euc4ToEuc2Prod p).1‖ ∧ ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
        L / 2 - ε_cap ≤ (euc4ToEuc2Prod p).2 0 ∧ (euc4ToEuc2Prod p).2 0 ≤ L + ε_cap ∧
        |(euc4ToEuc2Prod p).2 1| ≤ ε_cap}

section PrivateHelpers06C5C

private lemma bijective_fderiv_of_left_inv_nhds {n : ℕ} {f g : Euc n → Euc n} {z : Euc n}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g (f z))
    (hinv : g ∘ f =ᶠ[𝓝 z] id) :
    Function.Bijective (fderiv ℝ f z) := by
  have hcomp : (fderiv ℝ g (f z)).comp (fderiv ℝ f z) = ContinuousLinearMap.id ℝ (Euc n) := by
    rw [← fderiv_comp z (hg.differentiableAt (by simp)) (hf.differentiableAt (by simp)),
      hinv.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ f z) := fun a b hab => by
    calc a = fderiv ℝ g (f z) (fderiv ℝ f z a) := by
              simpa using (congrArg (fun L : Euc n →L[ℝ] Euc n => L a) hcomp).symm
      _ = fderiv ℝ g (f z) (fderiv ℝ f z b) := by rw [hab]
      _ = b := by simpa using congrArg (fun L : Euc n →L[ℝ] Euc n => L b) hcomp
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩


private def swarmNeckUInv (b_q : Bool) (u : Euc 2) : Euc 2 :=
  (((3 - ‖u‖) / 8) * ‖u‖⁻¹) • tgReflX2D b_q u

private lemma norm_swarmNeckU (b_q : Bool) {q : Euc 2} (hq0 : 0 < ‖q‖) (hq : ‖q‖ < 3 / 8) :
    ‖swarmNeckU b_q q‖ = 3 - 8 * ‖q‖ := by
  unfold swarmNeckU
  rw [tgReflX2D_norm, norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr hq0.le)),
    mul_assoc, inv_mul_cancel₀ hq0.ne', mul_one]

private lemma swarmNeckUInv_leftInv (b_q : Bool) {q : Euc 2} (hq0 : 0 < ‖q‖) (hq : ‖q‖ < 3 / 8) :
    swarmNeckUInv b_q (swarmNeckU b_q q) = q := by
  have hn : ‖swarmNeckU b_q q‖ = 3 - 8 * ‖q‖ := norm_swarmNeckU b_q hq0 hq
  have hn_pos : 0 < 3 - 8 * ‖q‖ := by linarith
  unfold swarmNeckUInv
  rw [hn]
  unfold swarmNeckU
  rw [map_smul, map_smul, tgReflX2D_invol, smul_smul]
  have hc : (3 - (3 - 8 * ‖q‖)) / 8 * (3 - 8 * ‖q‖)⁻¹ * ((3 - 8 * ‖q‖) * ‖q‖⁻¹) = 1 := by
    field_simp [hn_pos.ne', hq0.ne']; ring
  rw [hc, one_smul]

private lemma contDiffAt_swarmNeckU (b_q : Bool) {q : Euc 2} (hq0 : q ≠ 0) :
    ContDiffAt ℝ ∞ (swarmNeckU b_q) q :=
  (tgReflX2D b_q).contDiff.contDiffAt.comp q
    ((((contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.norm ℝ hq0))).mul
      ((contDiffAt_id.norm ℝ hq0).inv (norm_ne_zero_iff.mpr hq0))).smul contDiffAt_id))

private lemma contDiffAt_swarmNeckUInv (b_q : Bool) {u : Euc 2} (hu0 : u ≠ 0) :
    ContDiffAt ℝ ∞ (swarmNeckUInv b_q) u :=
  ((((contDiffAt_const.sub (contDiffAt_id.norm ℝ hu0)).div_const 8).mul
    ((contDiffAt_id.norm ℝ hu0).inv (norm_ne_zero_iff.mpr hu0))).smul
    (tgReflX2D b_q).contDiff.contDiffAt)


private def swarmTorRad2D (r : ℝ) (q : Euc 2) : Euc 2 :=
  (swarmTorMu r ‖q‖ * ‖q‖⁻¹) • q

private lemma norm_swarmTorRad2D {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 16)
    {q : Euc 2} (hq : 1 / 4 ≤ ‖q‖) :
    ‖swarmTorRad2D r q‖ = swarmTorMu r ‖q‖ := by
  have hq0 : 0 < ‖q‖ := by linarith
  have hm0 : 0 < swarmTorMu r ‖q‖ := swarmTorMu_pos hr0 hr hq
  unfold swarmTorRad2D
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hm0.le (inv_nonneg.mpr hq0.le)),
    mul_assoc, inv_mul_cancel₀ hq0.ne', mul_one]

private lemma injOn_swarmTorRad2D {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 16) :
    Set.InjOn (swarmTorRad2D r) {q : Euc 2 | 1 / 4 ≤ ‖q‖} := by
  intro q₁ hq₁ q₂ hq₂ hEq
  have hn : swarmTorMu r ‖q₁‖ = swarmTorMu r ‖q₂‖ := by
    rw [← norm_swarmTorRad2D hr0 hr hq₁, ← norm_swarmTorRad2D hr0 hr hq₂, hEq]
  have hnr : ‖q₁‖ = ‖q₂‖ := (strictMonoOn_swarmTorMu hr0 hr).injOn hq₁ hq₂ hn
  have hc_pos : 0 < swarmTorMu r ‖q₁‖ * ‖q₁‖⁻¹ :=
    mul_pos (swarmTorMu_pos hr0 hr hq₁) (inv_pos.mpr (by linarith [show (1 / 4 : ℝ) ≤ ‖q₁‖ from hq₁]))
  unfold swarmTorRad2D at hEq
  rw [← hnr] at hEq
  exact smul_right_injective (Euc 2) hc_pos.ne' hEq

private lemma contDiffAt_swarmTorRad2D (r : ℝ) {q : Euc 2} (hq0 : q ≠ 0) :
    ContDiffAt ℝ ∞ (swarmTorRad2D r) q :=
  (((contDiff_swarmTorMu r).contDiffAt.comp q (contDiffAt_id.norm ℝ hq0)).mul
    ((contDiffAt_id.norm ℝ hq0).inv (norm_ne_zero_iff.mpr hq0))).smul contDiffAt_id

private lemma bijective_fderiv_swarmTorRad2D {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 16)
    {q : Euc 2} (hq : 1 / 4 ≤ ‖q‖) :
    Function.Bijective (fderiv ℝ (swarmTorRad2D r) q) := by
  have hq0 : 0 < ‖q‖ := by linarith
  have hqne : q ≠ 0 := norm_pos_iff.mp hq0
  have hm0 : 0 < swarmTorMu r ‖q‖ := swarmTorMu_pos hr0 hr hq
  have hmd : 0 < deriv (swarmTorMu r) ‖q‖ := deriv_swarmTorMu_pos hr0 hr hq
  let h : ℝ → ℝ := fun s => swarmTorMu r s * s⁻¹
  have hd_h : HasDerivAt h ((deriv (swarmTorMu r) ‖q‖ * ‖q‖ - swarmTorMu r ‖q‖) / ‖q‖ ^ 2) ‖q‖ := by
    have h1 := ((contDiff_swarmTorMu r).differentiable (by simp) ‖q‖).hasDerivAt
    have h2 := hasDerivAt_inv hq0.ne'
    convert h1.mul h2 using 1
    field_simp [hq0.ne']; ring
  have hd_norm : HasFDerivAt (fun x : Euc 2 => ‖x‖)
      ((‖q‖⁻¹ : ℝ) • (innerSL ℝ q)) q := by
    have hsq : HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ q) q := by
      convert (hasFDerivAt_id q).inner ℝ (hasFDerivAt_id q) using 1
      · funext x; exact (real_inner_self_eq_norm_sq x).symm
      · ext v; simp [fderivInnerCLM_apply, real_inner_comm]; ring
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖q‖ ^ 2))) (‖q‖ ^ 2) :=
      Real.hasDerivAt_sqrt (sq_pos_of_pos hq0).ne'
    have hcomp := hsqrt.comp_hasFDerivAt q hsq
    have heq : (Real.sqrt ∘ fun x : Euc 2 => ‖x‖ ^ 2) = (fun x : Euc 2 => ‖x‖) := by
      funext x; exact Real.sqrt_sq (norm_nonneg x)
    rw [heq, Real.sqrt_sq hq0.le] at hcomp
    convert hcomp using 1
    ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    field_simp [hq0.ne']
  have hd_hq : HasFDerivAt (fun x : Euc 2 => h ‖x‖)
      (((deriv (swarmTorMu r) ‖q‖ * ‖q‖ - swarmTorMu r ‖q‖) / ‖q‖ ^ 2) •
        ((‖q‖⁻¹ : ℝ) • innerSL ℝ q)) q :=
    hd_h.comp_hasFDerivAt q hd_norm
  have hd_rad : HasFDerivAt (swarmTorRad2D r)
      ((((deriv (swarmTorMu r) ‖q‖ * ‖q‖ - swarmTorMu r ‖q‖) / ‖q‖ ^ 2) •
        ((‖q‖⁻¹ : ℝ) • innerSL ℝ q)).smulRight q + h ‖q‖ • ContinuousLinearMap.id ℝ (Euc 2)) q := by
    convert hd_hq.smul (hasFDerivAt_id q) using 1
    · funext x; rfl
    · exact add_comm ((((deriv (swarmTorMu r) ‖q‖ * ‖q‖ - swarmTorMu r ‖q‖) / ‖q‖ ^ 2) •
        ((‖q‖⁻¹ : ℝ) • innerSL ℝ q)).smulRight q) (h ‖q‖ • ContinuousLinearMap.id ℝ (Euc 2))
  have hinj : Function.Injective (fderiv ℝ (swarmTorRad2D r) q) := by
    rw [hd_rad.fderiv, injective_iff_map_eq_zero]
    intro w hw
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
      smul_eq_mul] at hw
    have hinn : ⟪q, (((deriv (swarmTorMu r) ‖q‖ * ‖q‖ - swarmTorMu r ‖q‖) / ‖q‖ ^ 2 *
        (‖q‖⁻¹ * ⟪q, w⟫)) • q + h ‖q‖ • w)⟫ = 0 := by rw [hw, inner_zero_right]
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq] at hinn
    have hsimp : (deriv (swarmTorMu r) ‖q‖ * ‖q‖ - swarmTorMu r ‖q‖) / ‖q‖ ^ 2 *
        (‖q‖⁻¹ * ⟪q, w⟫) * ‖q‖ ^ 2 + h ‖q‖ * ⟪q, w⟫ = deriv (swarmTorMu r) ‖q‖ * ⟪q, w⟫ := by
      dsimp only [h]; field_simp [hq0.ne']; ring
    rw [hsimp] at hinn
    have hqw : ⟪q, w⟫ = 0 := (mul_eq_zero.mp hinn).resolve_left hmd.ne'
    rw [hqw, mul_zero, mul_zero, zero_smul, zero_add] at hw
    have hh_pos : 0 < h ‖q‖ := mul_pos hm0 (inv_pos.mpr hq0)
    exact (smul_eq_zero.mp hw).resolve_left hh_pos.ne'
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma rotAngle2D_pi (u : Euc 2) : rotAngle2D Real.pi u = -u := by
  ext i; fin_cases i <;> simp [rotAngle2D]

private lemma rotAngle2D_sub (t : ℝ) (u v : Euc 2) :
    rotAngle2D t (u - v) = rotAngle2D t u - rotAngle2D t v := by
  ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

private lemma rotAngle2D_injective (t : ℝ) : Function.Injective (rotAngle2D t) := by
  intro u v h
  have hz : rotAngle2D t (u - v) = 0 := by rw [rotAngle2D_sub, h, sub_self]
  have hn : ‖u - v‖ = 0 := by rw [← norm_rotAngle2D t (u - v), hz, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

private lemma glue_rotAngle2D_add (t : ℝ) (u v : Euc 2) :
    rotAngle2D t (u + v) = rotAngle2D t u + rotAngle2D t v := by
  ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

private lemma glue_rotAngle2D_smul (t c : ℝ) (u : Euc 2) :
    rotAngle2D t (c • u) = c • rotAngle2D t u := by
  ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

private def rotAngle2DCLM (t : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := rotAngle2D t
      map_add' := glue_rotAngle2D_add t
      map_smul' := glue_rotAngle2D_smul t }

/-- 4D triangular chord-collar reparametrization
`(q, v) ↦ (swarmTorRad2D r q, swarmTorLambda ρ' ‖q‖ • rotAngle2D (swarmTorAngle ‖q‖) v)`. -/
private def swarmTorCollar4D (r ρ' : ℝ) (w : Euc4) : Euc4 :=
  euc2ProdToEuc4
    (swarmTorRad2D r (euc4ToEuc2Prod w).1,
     swarmTorLambda ρ' ‖(euc4ToEuc2Prod w).1‖ •
       rotAngle2D (swarmTorAngle ‖(euc4ToEuc2Prod w).1‖) (euc4ToEuc2Prod w).2)

private lemma contDiffAt_swarmTorCollar4D (r ρ' : ℝ) {w : Euc4}
    (hq0 : (euc4ToEuc2Prod w).1 ≠ 0) :
    ContDiffAt ℝ ∞ (swarmTorCollar4D r ρ') w := by
  have hn_cd : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖euc4FstCLM x‖) w :=
    euc4FstCLM.contDiff.contDiffAt.norm ℝ hq0
  have hang_cd : ContDiffAt ℝ ∞ (fun x : Euc4 => swarmTorAngle ‖euc4FstCLM x‖) w :=
    contDiff_swarmTorAngle.contDiffAt.comp w hn_cd
  have hcos_cd : ContDiffAt ℝ ∞ (fun x : Euc4 => Real.cos (swarmTorAngle ‖euc4FstCLM x‖)) w :=
    Real.contDiff_cos.contDiffAt.comp w hang_cd
  have hsin_cd : ContDiffAt ℝ ∞ (fun x : Euc4 => Real.sin (swarmTorAngle ‖euc4FstCLM x‖)) w :=
    Real.contDiff_sin.contDiffAt.comp w hang_cd
  have hv0_cd : ContDiffAt ℝ ∞ (fun x : Euc4 => (euc4SndCLM x) 0) w :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp w
      euc4SndCLM.contDiff.contDiffAt
  have hv1_cd : ContDiffAt ℝ ∞ (fun x : Euc4 => (euc4SndCLM x) 1) w :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp w
      euc4SndCLM.contDiff.contDiffAt
  have hrot_cd : ContDiffAt ℝ ∞
      (fun x : Euc4 => rotAngle2D (swarmTorAngle ‖euc4FstCLM x‖) (euc4SndCLM x)) w := by
    have hpi : ContDiffAt ℝ ∞
        (fun x : Euc4 => ![Real.cos (swarmTorAngle ‖euc4FstCLM x‖) * (euc4SndCLM x) 0 -
            Real.sin (swarmTorAngle ‖euc4FstCLM x‖) * (euc4SndCLM x) 1,
          Real.sin (swarmTorAngle ‖euc4FstCLM x‖) * (euc4SndCLM x) 0 +
            Real.cos (swarmTorAngle ‖euc4FstCLM x‖) * (euc4SndCLM x) 1]) w := by
      rw [contDiffAt_pi]
      intro i; fin_cases i
      · exact (hcos_cd.mul hv0_cd).sub (hsin_cd.mul hv1_cd)
      · exact (hsin_cd.mul hv0_cd).add (hcos_cd.mul hv1_cd)
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp w hpi
  have hrad_cd : ContDiffAt ℝ ∞ (fun x : Euc4 => swarmTorRad2D r (euc4FstCLM x)) w :=
    (contDiffAt_swarmTorRad2D r (q := euc4FstCLM w) hq0).comp w euc4FstCLM.contDiff.contDiffAt
  have hlam_cd : ContDiffAt ℝ ∞ (fun x : Euc4 => swarmTorLambda ρ' ‖euc4FstCLM x‖) w :=
    (contDiff_swarmTorLambda ρ').contDiffAt.comp w hn_cd
  have hpair : ContDiffAt ℝ ∞ (fun x : Euc4 =>
      (swarmTorRad2D r (euc4FstCLM x),
       swarmTorLambda ρ' ‖euc4FstCLM x‖ •
         rotAngle2D (swarmTorAngle ‖euc4FstCLM x‖) (euc4SndCLM x))) w :=
    hrad_cd.prodMk (hlam_cd.smul hrot_cd)
  exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp w hpair

private lemma bijective_fderiv_swarmTorCollar4D {r ρ' : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 1 / 16) (hρ0 : 0 < ρ') (hρ1 : ρ' ≤ 1)
    {w : Euc4} (hq : 1 / 4 ≤ ‖(euc4ToEuc2Prod w).1‖) :
    Function.Bijective (fderiv ℝ (swarmTorCollar4D r ρ') w) := by
  have hq0 : 0 < ‖(euc4ToEuc2Prod w).1‖ := by linarith
  have hqne : (euc4ToEuc2Prod w).1 ≠ 0 := norm_pos_iff.mp hq0
  have hd_col : DifferentiableAt ℝ (swarmTorCollar4D r ρ') w :=
    (contDiffAt_swarmTorCollar4D r ρ' hqne).differentiableAt (by simp)
  have hd_rad : DifferentiableAt ℝ (swarmTorRad2D r) (euc4ToEuc2Prod w).1 :=
    (contDiffAt_swarmTorRad2D r hqne).differentiableAt (by simp)
  have hinj : Function.Injective (fderiv ℝ (swarmTorCollar4D r ρ') w) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    -- First component: `euc4FstCLM ∘ swarmTorCollar4D = swarmTorRad2D r ∘ euc4FstCLM`
    have hf1 : euc4FstCLM (fderiv ℝ (swarmTorCollar4D r ρ') w v) =
        fderiv ℝ (swarmTorRad2D r) (euc4ToEuc2Prod w).1 (euc4FstCLM v) := by
      have hcomp1 : euc4FstCLM.comp (fderiv ℝ (swarmTorCollar4D r ρ') w) =
          fderiv ℝ (euc4FstCLM ∘ swarmTorCollar4D r ρ') w := by
        rw [fderiv_comp w euc4FstCLM.differentiableAt hd_col, euc4FstCLM.fderiv]
      have heq1 : euc4FstCLM ∘ swarmTorCollar4D r ρ' = swarmTorRad2D r ∘ euc4FstCLM := by
        funext x
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = swarmTorRad2D r (euc4FstCLM x)
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
      rw [← ContinuousLinearMap.comp_apply, hcomp1, heq1,
        fderiv_comp w hd_rad euc4FstCLM.differentiableAt, euc4FstCLM.fderiv]; rfl
    rw [hv, map_zero] at hf1
    have hv1 : (euc4ToEuc2Prod v).1 = 0 :=
      (injective_iff_map_eq_zero _).mp (bijective_fderiv_swarmTorRad2D hr0 hr hq).1 _ hf1.symm
    -- Second component along the vertical slice `y ↦ w + ι₂ y` (where `q = fst w` is constant!)
    let ι₂ : Euc 2 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)))
    let v₂ : Euc 2 := (euc4ToEuc2Prod v).2
    have hv_eq : v = ι₂ v₂ := by
      have hp : euc4ToEuc2Prod v = (0, v₂) := Prod.ext hv1 rfl
      calc v = euc2ProdToEuc4 (euc4ToEuc2Prod v) := (euc2ProdToEuc4_euc4ToEuc2Prod v).symm
        _ = euc2ProdToEuc4 (0, v₂) := by rw [hp]
        _ = ι₂ v₂ := rfl
    let g_slice : Euc 2 → Euc 2 := fun y => euc4SndCLM (swarmTorCollar4D r ρ' (w + ι₂ y))
    have hg_aff : ∀ y : Euc 2, g_slice y =
        swarmTorLambda ρ' ‖(euc4ToEuc2Prod w).1‖ •
          rotAngle2D (swarmTorAngle ‖(euc4ToEuc2Prod w).1‖) (euc4ToEuc2Prod w).2 +
        (swarmTorLambda ρ' ‖(euc4ToEuc2Prod w).1‖ •
          rotAngle2DCLM (swarmTorAngle ‖(euc4ToEuc2Prod w).1‖)) y := by
      intro y
      have hadd_p : euc4ToEuc2Prod (w + ι₂ y) = ((euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2 + y) := by
        have hι : ι₂ y = euc2ProdToEuc4 (0, y) := rfl
        rw [hι]
        apply Prod.ext <;>
          (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2, euc2ProdToEuc4])
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hadd_p, glue_rotAngle2D_add, smul_add]
      rfl
    have hfd_g1 : HasFDerivAt g_slice
        (swarmTorLambda ρ' ‖(euc4ToEuc2Prod w).1‖ •
          rotAngle2DCLM (swarmTorAngle ‖(euc4ToEuc2Prod w).1‖)) 0 := by
      rw [show g_slice = fun y => _ + _ from funext hg_aff]
      exact (ContinuousLinearMap.hasFDerivAt _).const_add _
    have hfd_g2 : HasFDerivAt g_slice
        (euc4SndCLM.comp ((fderiv ℝ (swarmTorCollar4D r ρ') w).comp ι₂)) 0 := by
      have h1 : HasFDerivAt (fun y : Euc 2 => w + ι₂ y) ι₂ 0 := ι₂.hasFDerivAt.const_add w
      have h2 : HasFDerivAt (swarmTorCollar4D r ρ') (fderiv ℝ (swarmTorCollar4D r ρ') w) (w + ι₂ 0) := by
        rw [map_zero, add_zero]; exact hd_col.hasFDerivAt
      have h21 : HasFDerivAt (swarmTorCollar4D r ρ' ∘ fun y : Euc 2 => w + ι₂ y)
          ((fderiv ℝ (swarmTorCollar4D r ρ') w).comp ι₂) 0 := h2.comp (0 : Euc 2) h1
      exact euc4SndCLM.hasFDerivAt.comp (0 : Euc 2) h21
    have hfd_eq := hfd_g1.unique hfd_g2
    have hval := congrArg (fun M : Euc 2 →L[ℝ] Euc 2 => M v₂) hfd_eq
    simp only [ContinuousLinearMap.comp_apply, smul_apply] at hval
    rw [← hv_eq, hv, map_zero] at hval
    have hlam_pos : 0 < swarmTorLambda ρ' ‖(euc4ToEuc2Prod w).1‖ :=
      hρ0.trans_le (swarmTorLambda_bounds hρ1 _).1
    have hrot0 : rotAngle2D (swarmTorAngle ‖(euc4ToEuc2Prod w).1‖) v₂ = 0 :=
      (smul_eq_zero.mp hval).resolve_left hlam_pos.ne'
    have hv2 : v₂ = 0 := norm_eq_zero.mp (by rw [← norm_rotAngle2D (swarmTorAngle ‖(euc4ToEuc2Prod w).1‖) v₂, hrot0, norm_zero])
    rw [hv_eq, hv2, map_zero]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma glue_norm_sq_euc4ToEuc2Prod (z : Euc4) :
    ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two, euc4ToEuc2Prod,
    mkEuc2, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma glue_norm_euc2ProdToEuc4_le (u v : Euc 2) :
    ‖euc2ProdToEuc4 (u, v)‖ ≤ ‖u‖ + ‖v‖ := by
  have hsq : ‖euc2ProdToEuc4 (u, v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [glue_norm_sq_euc4ToEuc2Prod, euc4ToEuc2Prod_euc2ProdToEuc4]
  nlinarith [norm_nonneg (euc2ProdToEuc4 (u, v)), norm_nonneg u, norm_nonneg v]

private lemma glue_modelPunc_chord_bounds {z : Euc4} (hz : z ∈ modelPuncturedTorus4D)
    (hcd : z ∈ torusChordOpenDom) :
    1 / 4 ≤ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ ∧
    ‖(euc4ToEuc2Prod (torusChordInv z)).2‖ ≤ 1 := by
  rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hp, _⟩, rfl⟩
  have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
  have hv0 : |v.1 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans hv).trans_lt (by norm_num)
  have hv1 : |v.1 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans hv).trans_lt (by norm_num)
  obtain ⟨k1, k2, k3, _⟩ := torusThickInv_leftInverse_open
    (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv0 hv1
  have hsq := torusChordInv_fst_norm_sq hcd; rw [k1, k2] at hsq
  have hp' : (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := hp
  have hve : (euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).2 = v.1 := by
    unfold torusChordInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4, k3]
  exact ⟨by nlinarith [hsq, norm_nonneg (euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1],
    by rwa [hve]⟩

end PrivateHelpers06C5C

set_option maxHeartbeats 2400000 in
/-- **Half-Open Monotone Glued-Neck Builder (`s24c_06c5c_exists_glued_neck_torus_chart_4d_mono`)**:
Wraps `s24c_06c5_exists_matched_tubeNeck4D_disj_mono_halfOpen` and glues the tube smoothly onto
`T_end sgnV1` over `modelPuncturedTorus4D`, certifying `S24CGluedNeckFamilyMono`. -/
theorem s24c_06c5c_exists_glued_neck_torus_chart_4d_mono
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {L R_cap ε_cap r_H r_start_max ρ_max_in : ℝ}
    (hL : 0 < L) (hRcap : 0 < R_cap) (hεcap : 0 < ε_cap)
    (hrH : 0 < r_H) (hrH_le : r_H ≤ 3 / 4)
    (hrs_max : 0 < r_start_max) (hρ_max_in : 0 < ρ_max_in)
    {Ψ : Euc4 → M} {U_Ψ : Set Euc4}
    (hUΨ_open : IsOpen U_Ψ)
    (hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_Ψ)
    (hΨ_bij : ∀ w ∈ U_Ψ, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ w) ∘ Ψ) w))
    (hΨ_inj : Set.InjOn Ψ U_Ψ)
    (hbox_sub : {p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
      (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (L + ε_cap) ∧
      |(euc4ToEuc2Prod p).2 1| ≤ ε_cap} ⊆ U_Ψ)
    {F_start : Euc4 → M} {H_start : Euc4 → Euc4}
    (hHs_cd : ContDiffOn ℝ ∞ H_start (Metric.ball (0 : Euc4) r_H)) (hHs0 : H_start 0 = 0)
    (hHs_bij : Function.Bijective (fderiv ℝ H_start 0))
    (hAs_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_start 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))))
    (hHs_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
      (euc4ToEuc2Prod (H_start (euc2ProdToEuc4 (u, 0)))).1 ≠ 0)
    (hHs_lift : ∀ w ∈ Metric.ball (0 : Euc4) r_H, H_start w ∈ U_Ψ ∧ Ψ (H_start w) = F_start w)
    {T_end : Bool → Euc4 → M} {T_open : Bool → Set Euc4}
    (hT_open : ∀ s, IsOpen (T_open s))
    (hT_dom : ∀ s, swarmFullThickTorus4D ⊆ T_open s)
    (hT_cd : ∀ s, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (T_end s) (T_open s))
    (hT_bij : ∀ s, ∀ z ∈ T_open s, Function.Bijective (fderiv ℝ (chartAt Euc4 (T_end s z) ∘ T_end s) z))
    (hT_inj : ∀ s, Set.InjOn (T_end s) swarmFullThickTorus4D)
    (hT_flip : ∀ s {θ φ w : Euc 2}, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖w‖ ≤ 1 →
      T_end false (torusThickMap θ φ (tgReflY2D (!s) w)) = T_end s (torusThickMap θ φ w))
    {H_end : Euc4 → Euc4}
    (hHe_cd : ContDiffOn ℝ ∞ H_end (Metric.ball (0 : Euc4) r_H)) (hHe0 : H_end 0 = 0)
    (hHe_bij : Function.Bijective (fderiv ℝ H_end 0))
    (hAe_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_end 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))))
    (hHe_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
      (euc4ToEuc2Prod (H_end (euc2ProdToEuc4 (u, 0)))).1 ≠ 0)
    (hHe_lift : ∀ w ∈ Metric.ball (0 : Euc4) r_H,
      euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0]) + H_end w ∈ U_Ψ ∧
      Ψ (euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0]) + H_end w) = T_end false (torusChordMap w))
    (hBox_disj_farT : ∀ s, Disjoint
      (Ψ '' {p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
        (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (L + ε_cap) ∧
        |(euc4ToEuc2Prod p).2 1| ≤ ε_cap})
      (T_end s '' (swarmFullThickTorus4D ∩
        {z : Euc4 | (r_H / 2) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi z - torusBaseE0‖ ^ 2})))
    {O_half : Set Euc4} (hOhalf_open : IsOpen O_half)
    (hOhalf_seg : ∀ s₀ : ℝ, 0 < s₀ → s₀ ≤ L / 2 + ε_cap →
      euc2ProdToEuc4 (0, WithLp.toLp 2 ![s₀, 0]) ∈ O_half)
    {g : Euc4 → ℝ} (hg_cd : ContDiffOn ℝ ∞ g (Metric.ball (0 : Euc4) r_H))
    (hg_sub : ∀ p ∈ Metric.ball (0 : Euc4) r_H, 0 < g p → p ∈ O_half)
    (hg_start : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H → 0 < g (H_start (euc2ProdToEuc4 (u, 0))))
    (hg_s0 : 0 < fderiv ℝ g 0 (euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0]))) :
    ∃ G : S24CGluedNeckFamilyMono Ψ F_start T_end T_open L R_cap ε_cap r_H O_half,
      G.toExt.toBase.r ≤ r_start_max ∧ G.toExt.toBase.ρ_max ≤ ρ_max_in := by
  classical
  let r_sm : ℝ := min r_start_max (1 / 16)
  have hr_sm : 0 < r_sm := lt_min hrs_max (by norm_num)
  let ρ_in : ℝ := min ρ_max_in (1 / 2)
  have hρ_in : 0 < ρ_in := lt_min hρ_max_in (by norm_num)
  obtain ⟨b_q, sgnV1, r, ρ, wScale, U_tube, φ_euc,
    hr_pos, hr_smax, hr_emax, hr_rH4,
    hρ_pos, hρ_le_in, hρ_rH4,
    hw0, hw_le_max, hw_eq_ρ,
    hUtube_open, hφeuc_cd, hφeuc_bij, hφeuc_inj,
    hTube_in, hOuter_match, hInner_match, hBox_bounds,
    hStart_disj, hEnd_disj, hMono_s0, hHalf_open⟩ :=
    s24c_06c5_exists_matched_tubeNeck4D_disj_mono_halfOpen hL hRcap hεcap hrH hr_sm
      (by norm_num : (0 : ℝ) < 1 / 16) hρ_in
      hHs_cd hHs0 hHs_bij hAs_bij hHs_axis hHe_cd hHe0 hHe_bij hAe_bij hHe_axis
      hOhalf_open hOhalf_seg hg_cd hg_sub hg_start hg_s0
  have hr_le_16 : r ≤ 1 / 16 := hr_smax.trans (min_le_right _ _)
  have hρ_le_half : ρ ≤ 1 / 2 := hρ_le_in.trans (min_le_right _ _)
  have hρ_le_one : ρ ≤ 1 := hρ_le_half.trans (by norm_num)
  let boxSet : Set Euc4 := {p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
    (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (L + ε_cap) ∧
    |(euc4ToEuc2Prod p).2 1| ≤ ε_cap}
  -- Compact domain of `tubeNeck4D`
  let K_ann : Set Euc4 := {z : Euc4 |
    63 / 128 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 129 / 128 ∧
    ‖(euc4ToEuc2Prod z).2‖ ≤ 9 / 8}
  have hKann_cpt : IsCompact K_ann := by
    have hcl : IsClosed K_ann :=
      (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Euc4) 4) hcl fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    have hsq := glue_norm_sq_euc4ToEuc2Prod z
    nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2,
      hz.2.1, hz.2.2]
  have hφt_cont : ContinuousOn (fun z => φ_euc (tubeNeck4D 1 L wScale z)) K_ann :=
    hφeuc_cd.continuousOn.comp
      ((tubeNeck4D_contDiffOn 1 L wScale).continuousOn.mono fun z hz =>
        norm_pos_iff.mp (by linarith [hz.1]))
      (fun z hz => hTube_in z hz.1 hz.2.1 hz.2.2)
  have hKann_ne : K_ann.Nonempty := by
    refine ⟨euc2ProdToEuc4 (WithLp.toLp 2 ![1, 0], 0), ?_⟩
    simp only [K_ann, mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]
    have hn : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    rw [hn]; norm_num
  obtain ⟨z_min, hz_min, hmin_le⟩ :=
    hKann_cpt.exists_isMinOn hKann_ne (euc4FstCLM.continuous.norm.comp_continuousOn hφt_cont)
  let y_min : ℝ := ‖(euc4ToEuc2Prod (φ_euc (tubeNeck4D 1 L wScale z_min))).1‖
  have hy_pos : 0 < y_min := (hBox_bounds z_min hz_min.1 hz_min.2.1 hz_min.2.2).1
  let K_neck_euc : Set Euc4 := {z : Euc4 |
    1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKne_sub : K_neck_euc ⊆ K_ann := fun z hz =>
    ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hKne_cpt : IsCompact K_neck_euc :=
    hKann_cpt.of_isClosed_subset
      ((isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const)))
      hKne_sub
  let K_neck : Set M := (fun z => Ψ (φ_euc (tubeNeck4D 1 L wScale z))) '' K_neck_euc
  have hK_cpt : IsCompact K_neck := by
    refine hKne_cpt.image_of_continuousOn (hΨ_cd.continuousOn.comp (hφt_cont.mono hKne_sub) fun z hz => ?_)
    have hb := hBox_bounds z (hKne_sub hz).1 (hKne_sub hz).2.1 (hKne_sub hz).2.2
    exact hbox_sub ⟨hb.2.1, hb.2.2.1, hb.2.2.2⟩
  have hK_sub_box : K_neck ⊆ Ψ '' {p : Euc4 |
      y_min ≤ ‖(euc4ToEuc2Prod p).1‖ ∧ ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
      (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (L + ε_cap) ∧
      |(euc4ToEuc2Prod p).2 1| ≤ ε_cap} := by
    rintro _ ⟨z, hz, rfl⟩
    have hza := hKne_sub hz
    have hb := hBox_bounds z hza.1 hza.2.1 hza.2.2
    exact ⟨φ_euc (tubeNeck4D 1 L wScale z), ⟨hmin_le hza, hb.2.1, hb.2.2.1, hb.2.2.2⟩, rfl⟩
  -- Open pieces and glued map for any `ρ' ∈ (0, ρ]`
  let U_neck : Set Euc4 := torusChordOpenDom ∩
    {z | 1 / 4 - 1 / 1024 < ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ ∧
         ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16 + 1 / 1024 ∧
         ‖(euc4ToEuc2Prod (torusChordInv z)).2‖ < 9 / 8}
  let U_mid : Set Euc4 := torusChordOpenDom ∩
    {z | 5 / 16 - 1 / 1024 < ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ ∧
         ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 1 / 2 ∧
         ‖(euc4ToEuc2Prod (torusChordInv z)).2‖ < 9 / 8}
  let U_ext : Set Euc4 := (torusThickOpenDom ∩ T_open sgnV1) ∩
    {z | (7 / 16 : ℝ) ^ 2 < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
      ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}
  have hUneck_open : IsOpen U_neck :=
    contDiffOn_torusChordInv.continuousOn.isOpen_inter_preimage isOpen_torusChordOpenDom
      ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
        ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
          (isOpen_lt euc4SndCLM.continuous.norm continuous_const)))
  have hUmid_open : IsOpen U_mid :=
    contDiffOn_torusChordInv.continuousOn.isOpen_inter_preimage isOpen_torusChordOpenDom
      ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
        ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
          (isOpen_lt euc4SndCLM.continuous.norm continuous_const)))
  have hUext_open : IsOpen U_ext := by
    have hθ : ContinuousOn torusThickInvTheta (torusThickOpenDom ∩ T_open sgnV1) :=
      (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn.mono inter_subset_left
    have hφ : ContinuousOn torusThickInvPhi (torusThickOpenDom ∩ T_open sgnV1) :=
      ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn.mono inter_subset_left
    have hsum : ContinuousOn (fun z => ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2) (torusThickOpenDom ∩ T_open sgnV1) :=
      ((hθ.sub continuousOn_const).norm.pow 2).add ((hφ.sub continuousOn_const).norm.pow 2)
    exact hsum.isOpen_inter_preimage (isOpen_torusThickOpenDom.inter (hT_open sgnV1))
      (isOpen_lt continuous_const continuous_id)
  let neckArg (ρ' : ℝ) (z : Euc4) : Euc4 :=
    euc2ProdToEuc4 (swarmNeckU b_q (euc4ToEuc2Prod (torusChordInv z)).1,
      (ρ' / ρ) • (euc4ToEuc2Prod (torusChordInv z)).2)
  let fNeck (ρ' : ℝ) (z : Euc4) : M := Ψ (φ_euc (tubeNeck4D 1 L wScale (neckArg ρ' z)))
  let midArg (ρ' : ℝ) (z : Euc4) : Euc4 :=
    torusChordMap (swarmTorCollar4D r ρ' (torusChordInv z))
  let fMid (ρ' : ℝ) (z : Euc4) : M := T_end sgnV1 (midArg ρ' z)
  let torusMap (ρ' : ℝ) (z : Euc4) : M :=
    if z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16 then fNeck ρ' z
    else if z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 7 / 16 then fMid ρ' z
    else T_end sgnV1 z
  -- Overlap agreement: `fNeck ρ' = fMid ρ'` on `U_neck ∩ U_mid`
  have hOv_nm : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ → ∀ z ∈ U_neck ∩ U_mid, fNeck ρ' z = fMid ρ' z := by
    intro ρ' hρ'0 hρ'le z ⟨hzn, hzm⟩
    set q := (euc4ToEuc2Prod (torusChordInv z)).1
    set v := (euc4ToEuc2Prod (torusChordInv z)).2
    have hq_lo : 5 / 16 - 1 / 1024 < ‖q‖ := hzm.2.1
    have hq_hi : ‖q‖ < 5 / 16 + 1 / 1024 := hzn.2.2.1
    have hv_lt : ‖v‖ < 9 / 8 := hzn.2.2.2
    have hq0 : 0 < ‖q‖ := by linarith
    set u := swarmNeckU b_q q
    have hun : ‖u‖ = 3 - 8 * ‖q‖ := norm_swarmNeckU b_q hq0 (by linarith)
    have hu_lo : 63 / 128 ≤ ‖u‖ := by linarith
    have hu_hi : ‖u‖ ≤ 65 / 128 := by linarith
    have hrat_pos : 0 < ρ' / ρ := div_pos hρ'0 hρ_pos
    have hrat_le : ρ' / ρ ≤ 1 := (div_le_one hρ_pos).mpr hρ'le
    have hvr : ‖(ρ' / ρ) • v‖ ≤ 9 / 8 := by
      rw [norm_smul, Real.norm_of_nonneg hrat_pos.le]; nlinarith [norm_nonneg v, hv_lt]
    have hinner := hInner_match u ((ρ' / ρ) • v) hu_lo hu_hi hvr
    have hu_cancel : r • tgReflX2D b_q (((3 / 2 - ‖u‖) * ‖u‖⁻¹) • u) = swarmTorRad2D r q := by
      rw [hun]
      dsimp only [u, swarmNeckU, swarmTorRad2D]
      rw [map_smul, map_smul, map_smul, tgReflX2D_invol, smul_smul, smul_smul,
        swarmTorMu_lo r (by linarith : ‖q‖ ≤ 161 / 512)]
      have hpos : (3 - 8 * ‖q‖) ≠ 0 := by linarith
      congr 1; field_simp [hpos, hq0.ne']; ring
    have hv_cancel : ρ • tgReflY2D sgnV1 (tgReflX2D false ((ρ' / ρ) • v)) =
        tgReflY2D (!sgnV1) (ρ' • rotAngle2D Real.pi v) := by
      rw [map_smul, map_smul, smul_smul, mul_div_cancel₀ _ hρ_pos.ne', map_smul]
      congr 1
      rw [rotAngle2D_pi]
      cases sgnV1 <;> ext i <;> fin_cases i <;> simp [tgReflY2D, tgReflX2D]
    have hmem_ball : euc2ProdToEuc4 (swarmTorRad2D r q,
        tgReflY2D (!sgnV1) (ρ' • rotAngle2D Real.pi v)) ∈ Metric.ball (0 : Euc4) r_H := by
      rw [mem_ball_zero_iff]
      have hn1 : ‖swarmTorRad2D r q‖ = r * (8 * ‖q‖ - 3 / 2) := by
        rw [norm_swarmTorRad2D hr_pos hr_le_16 (by linarith), swarmTorMu_lo r (by linarith)]
      have hn2 : ‖tgReflY2D (!sgnV1) (ρ' • rotAngle2D Real.pi v)‖ = ρ' * ‖v‖ := by
        rw [tgReflY2D_norm, norm_smul, Real.norm_of_nonneg hρ'0.le, norm_rotAngle2D]
      have hsq := glue_norm_euc2ProdToEuc4_le (swarmTorRad2D r q)
          (tgReflY2D (!sgnV1) (ρ' • rotAngle2D Real.pi v))
      rw [hn1, hn2] at hsq
      nlinarith [hr_rH4, hρ_rH4, hρ'le, hr_pos, hρ'0, hq_hi, hv_lt, norm_nonneg v]
    dsimp only [fNeck, neckArg, fMid, midArg, swarmTorCollar4D]
    rw [hinner, hu_cancel, hv_cancel, (hHe_lift _ hmem_ball).2,
      swarmTorLambda_lo ρ' (by linarith : ‖q‖ ≤ 3 / 8),
      swarmTorAngle_lo (by linarith : ‖q‖ ≤ 3 / 8)]
    unfold torusChordMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hrn : ‖swarmTorRad2D r q‖ ≤ 1 := by
      rw [norm_swarmTorRad2D hr_pos hr_le_16 (by linarith), swarmTorMu_lo r (by linarith)]
      nlinarith [hr_pos, hr_le_16, hq_hi]
    have hθ : ‖chordS1 ((swarmTorRad2D r q) 0)‖ = 1 :=
      norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (swarmTorRad2D r q) 0).trans hrn).trans (by norm_num))
    have hφ : ‖chordS1 ((swarmTorRad2D r q) 1)‖ = 1 :=
      norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (swarmTorRad2D r q) 1).trans hrn).trans (by norm_num))
    have hρv : ‖ρ' • rotAngle2D Real.pi v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hρ'0.le, norm_rotAngle2D]
      nlinarith [hρ'le, hρ_le_half, hv_lt, norm_nonneg v]
    exact hT_flip sgnV1 hθ hφ hρv
  -- Overlap agreement: `midArg ρ' z = z` (hence `fMid ρ' z = T_end sgnV1 z`) on `U_mid ∩ U_ext`
  have hOv_me : ∀ {ρ'}, ∀ z ∈ U_mid ∩ U_ext, midArg ρ' z = z := by
    intro ρ' z ⟨hzm, hze⟩
    set q := (euc4ToEuc2Prod (torusChordInv z)).1
    have hq_sq : ‖q‖ ^ 2 = ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 := torusChordInv_fst_norm_sq hzm.1
    have hze2 : (7 / 16 : ℝ) ^ 2 < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 := hze.2
    have hq_ge : 7 / 16 ≤ ‖q‖ := by nlinarith [hze2, hq_sq, norm_nonneg q]
    have hq0 : 0 < ‖q‖ := by linarith
    dsimp only [midArg, swarmTorCollar4D, swarmTorRad2D]
    rw [swarmTorMu_hi r (by linarith : 3 / 8 ≤ ‖q‖), mul_inv_cancel₀ hq0.ne', one_smul,
      swarmTorLambda_hi ρ' hq_ge, swarmTorAngle_hi hq_ge, rotAngle2D_zero, one_smul,
      euc2ProdToEuc4_euc4ToEuc2Prod]
    exact torusChordMap_torusChordInv hzm.1
  -- Outer collar identity helper
  have hOut_eq : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ → ∀ z ∈ U_neck,
      ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 1 / 4 + 1 / 1024 →
      fNeck ρ' z = F_start (euc2ProdToEuc4
        (r • swarmNeckU b_q (euc4ToEuc2Prod (torusChordInv z)).1,
         ρ' • (euc4ToEuc2Prod (torusChordInv z)).2)) := by
    intro ρ' hρ'0 hρ'le z hzn hq_hi
    set q := (euc4ToEuc2Prod (torusChordInv z)).1
    set v := (euc4ToEuc2Prod (torusChordInv z)).2
    have hq0 : 0 < ‖q‖ := by linarith [hzn.2.1]
    have hun : ‖swarmNeckU b_q q‖ = 3 - 8 * ‖q‖ := norm_swarmNeckU b_q hq0 (by linarith)
    have hrat_pos : 0 < ρ' / ρ := div_pos hρ'0 hρ_pos
    have hrat_le : ρ' / ρ ≤ 1 := (div_le_one hρ_pos).mpr hρ'le
    have hvr : ‖(ρ' / ρ) • v‖ ≤ 9 / 8 := by
      rw [norm_smul, Real.norm_of_nonneg hrat_pos.le]; nlinarith [norm_nonneg v, hzn.2.2.2]
    have hout := hOuter_match (swarmNeckU b_q q) ((ρ' / ρ) • v) (by linarith [hun, hq_hi])
      (by linarith [hun, hzn.2.1]) hvr
    have hscv : ρ • ((ρ' / ρ) • v) = ρ' • v := by rw [smul_smul, mul_div_cancel₀ _ hρ_pos.ne']
    have hmb : euc2ProdToEuc4 (r • swarmNeckU b_q q, ρ' • v) ∈ Metric.ball (0 : Euc4) r_H := by
      rw [mem_ball_zero_iff]
      have hsq := glue_norm_euc2ProdToEuc4_le (r • swarmNeckU b_q q) (ρ' • v)
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hun, norm_smul, Real.norm_of_nonneg hρ'0.le] at hsq
      nlinarith [hr_rH4, hρ_rH4, hρ'le, hr_pos, hρ'0, hzn.2.1, hzn.2.2.2, norm_nonneg v]
    dsimp only [fNeck, neckArg]
    rw [hout, hscv, (hHs_lift _ hmb).2]
  -- Smoothness on raw open union `U_raw ρ'` and extraction of maximal regular open domain
  let U_mid_ok (ρ' : ℝ) : Set Euc4 := U_mid ∩ midArg ρ' ⁻¹' T_open sgnV1
  let U_raw (ρ' : ℝ) : Set Euc4 := U_neck ∪ U_mid_ok ρ' ∪ U_ext
  have hmidArg_cd : ∀ ρ', ContDiffOn ℝ ∞ (midArg ρ') U_mid := fun ρ' z hz => by
    have hqne : (euc4ToEuc2Prod (torusChordInv z)).1 ≠ 0 := norm_pos_iff.mp (by linarith [hz.2.1])
    have hmu_lt : ‖(euc4ToEuc2Prod (swarmTorCollar4D r ρ' (torusChordInv z))).1‖ < 2 := by
      dsimp only [swarmTorCollar4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4,
        norm_swarmTorRad2D hr_pos hr_le_16 (by linarith [hz.2.1])]
      have := strictMonoOn_swarmTorMu hr_pos hr_le_16 (by linarith [hz.2.1] : (1 / 4 : ℝ) ≤ _)
        (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hz.2.2.1
      rw [swarmTorMu_hi r (s := 1 / 2) (by norm_num)] at this; linarith
    exact ((contDiffOn_torusChordMap.contDiffAt
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds hmu_lt)).comp z
      ((contDiffAt_swarmTorCollar4D r ρ' hqne).comp z
        (contDiffOn_torusChordInv.contDiffAt (isOpen_torusChordOpenDom.mem_nhds hz.1)))).contDiffWithinAt
  have hUraw_open : ∀ ρ', IsOpen (U_raw ρ') := fun ρ' =>
    (hUneck_open.union ((hmidArg_cd ρ').continuousOn.isOpen_inter_preimage hUmid_open (hT_open sgnV1))).union
      hUext_open
  -- Agreement of `torusMap ρ'` with each local piece
  have hTm_neck : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ → ∀ z ∈ U_neck, torusMap ρ' z = fNeck ρ' z := by
    intro ρ' hρ'0 hρ'le z hzn
    dsimp only [torusMap]
    by_cases h1 : ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16
    · exact ite_eq_left ⟨hzn.1, h1⟩
    · rw [ite_eq_right (fun h => h1 h.2), ite_eq_left ⟨hzn.1, by linarith [hzn.2.2.1]⟩]
      exact (hOv_nm hρ'0 hρ'le z ⟨hzn, ⟨hzn.1, by linarith, by linarith [hzn.2.2.1], hzn.2.2.2⟩⟩).symm
  have hTm_mid : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ → ∀ z ∈ U_mid, torusMap ρ' z = fMid ρ' z := by
    intro ρ' hρ'0 hρ'le z hzm
    dsimp only [torusMap]
    by_cases h1 : ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16
    · rw [ite_eq_left ⟨hzm.1, h1⟩]
      exact hOv_nm hρ'0 hρ'le z ⟨⟨hzm.1, by linarith [hzm.2.1], by linarith, hzm.2.2.2⟩, hzm⟩
    · by_cases h2 : ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 7 / 16
      · rw [ite_eq_right (fun h => h1 h.2), ite_eq_left ⟨hzm.1, h2⟩]
      · rw [ite_eq_right (fun h => h1 h.2), ite_eq_right (fun h => h2 h.2)]
        have hqge7 : 7 / 16 ≤ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ := not_lt.mp h2
        have hq0 : 0 < ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ := by linarith
        dsimp only [fMid, midArg, swarmTorCollar4D, swarmTorRad2D]
        rw [swarmTorMu_hi r (by linarith : 3 / 8 ≤ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖),
          mul_inv_cancel₀ hq0.ne', one_smul,
          swarmTorLambda_hi ρ' hqge7,
          swarmTorAngle_hi hqge7, rotAngle2D_zero, one_smul,
          euc2ProdToEuc4_euc4ToEuc2Prod, torusChordMap_torusChordInv hzm.1]
  have hTm_ext : ∀ {ρ'}, ∀ z ∈ U_ext, torusMap ρ' z = T_end sgnV1 z := by
    intro ρ' z hze
    dsimp only [torusMap]
    have hze2 : (7 / 16 : ℝ) ^ 2 < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 := hze.2
    have hnot : ∀ c : ℝ, c ≤ 7 / 16 → ¬ (z ∈ torusChordOpenDom ∧
        ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < c) := fun c hc ⟨hcd, hlt⟩ => by
      have hsq := torusChordInv_fst_norm_sq hcd
      nlinarith [hze2, hsq, norm_nonneg (euc4ToEuc2Prod (torusChordInv z)).1, hc]
    rw [ite_eq_right (hnot (5 / 16) (by norm_num)), ite_eq_right (hnot (7 / 16) (by norm_num))]
  -- Smoothness of `torusMap ρ'` on `U_raw ρ'`
  have hTm_cd : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ →
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap ρ') (U_raw ρ') := by
    intro ρ' hρ'0 hρ'le z hz
    rcases hz with (hzn | hzm) | hze
    · have hfN : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fNeck ρ') z := by
        have hq0 : 0 < ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ := by linarith [hzn.2.1]
        have hna_cd : ContDiffAt ℝ ∞ (neckArg ρ') z :=
          euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
            (((contDiffAt_swarmNeckU b_q (norm_pos_iff.mp hq0)).comp z
              (euc4FstCLM.contDiff.contDiffAt.comp z
                (contDiffOn_torusChordInv.contDiffAt (isOpen_torusChordOpenDom.mem_nhds hzn.1)))).prodMk
              ((contDiff_id.const_smul (ρ' / ρ)).contDiffAt.comp z
                (euc4SndCLM.contDiff.contDiffAt.comp z
                  (contDiffOn_torusChordInv.contDiffAt (isOpen_torusChordOpenDom.mem_nhds hzn.1)))))
        have hun : ‖(euc4ToEuc2Prod (neckArg ρ' z)).1‖ =
            3 - 8 * ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ := by
          dsimp only [neckArg]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          exact norm_swarmNeckU b_q hq0 (by linarith [hzn.2.2.1])
        have hvn : ‖(euc4ToEuc2Prod (neckArg ρ' z)).2‖ ≤ 9 / 8 := by
          dsimp only [neckArg]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
            Real.norm_of_nonneg (div_pos hρ'0 hρ_pos).le]
          have hle1 : ρ' / ρ ≤ 1 := (div_le_one hρ_pos).mpr hρ'le
          nlinarith [hzn.2.2.2, norm_nonneg (euc4ToEuc2Prod (torusChordInv z)).2]
        have htn_in : tubeNeck4D 1 L wScale (neckArg ρ' z) ∈ U_tube :=
          hTube_in _ (by linarith [hun, hzn.2.2.1]) (by linarith [hun, hzn.2.1]) hvn
        have hbox := hBox_bounds (neckArg ρ' z) (by linarith [hun, hzn.2.2.1])
          (by linarith [hun, hzn.2.1]) hvn
        have hφ_cd_at : ContDiffAt ℝ ∞ (fun x => φ_euc (tubeNeck4D 1 L wScale (neckArg ρ' x))) z :=
          (hφeuc_cd.contDiffAt (hUtube_open.mem_nhds htn_in)).comp z
            (((tubeNeck4D_contDiffOn 1 L wScale).contDiffAt
              ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds
                (show (euc4ToEuc2Prod (neckArg ρ' z)).1 ≠ 0 from
                  norm_pos_iff.mp (by linarith [hun, hzn.2.2.1])))).comp z hna_cd)
        exact (hΨ_cd.contMDiffAt (hUΨ_open.mem_nhds (hbox_sub ⟨hbox.2.1, hbox.2.2.1, hbox.2.2.2⟩))).comp
          z hφ_cd_at.contMDiffAt
      refine (hfN.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [hUneck_open.mem_nhds hzn] with y hy; exact hTm_neck hρ'0 hρ'le y hy
    · have hfM : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fMid ρ') z :=
        ((hT_cd sgnV1).contMDiffAt ((hT_open sgnV1).mem_nhds hzm.2)).comp z
          ((hmidArg_cd ρ').contDiffAt (hUmid_open.mem_nhds hzm.1)).contMDiffAt
      refine (hfM.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [hUmid_open.mem_nhds hzm.1] with y hy; exact hTm_mid hρ'0 hρ'le y hy
    · have hfE : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (T_end sgnV1) z :=
        (hT_cd sgnV1).contMDiffAt ((hT_open sgnV1).mem_nhds hze.1.2)
      refine (hfE.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [hUext_open.mem_nhds hze] with y hy; exact hTm_ext y hy
  -- Regular open domain = maximal open subset of `U_raw ρ'` where `fderiv` is bijective!
  let torusOpenDom (ρ' : ℝ) : Set Euc4 :=
    interior {z ∈ U_raw ρ' | Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap ρ' z) ∘ torusMap ρ') z)}
  have hMem_openDom : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ → ∀ {z : Euc4}, z ∈ U_raw ρ' →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap ρ' z) ∘ torusMap ρ') z) →
      z ∈ torusOpenDom ρ' := fun {ρ'} hρ'0 hρ'le {z} hz hbij => by
    obtain ⟨W, hW_open, hzW, hWU, hW_bij⟩ :=
      exists_open_bij_fderiv_mfld (hUraw_open ρ') (hTm_cd hρ'0 hρ'le) hz hbij
    exact mem_interior.mpr ⟨W, fun w hw => ⟨hWU hw, hW_bij w hw⟩, hW_open, hzW⟩
  -- Helper: bijective `fderiv` of `neckArg ρ'` on `U_neck`
  have hna_bij : ∀ {ρ'}, 0 < ρ' → ∀ z ∈ U_neck, Function.Bijective (fderiv ℝ (neckArg ρ') z) := by
    intro ρ' hρ'0 z hzn
    let scN : Euc4 → Euc4 := fun w =>
      euc2ProdToEuc4 (swarmNeckU b_q (euc4ToEuc2Prod w).1, (ρ' / ρ) • (euc4ToEuc2Prod w).2)
    let scNinv : Euc4 → Euc4 := fun w =>
      euc2ProdToEuc4 (swarmNeckUInv b_q (euc4ToEuc2Prod w).1, (ρ / ρ') • (euc4ToEuc2Prod w).2)
    have hq0 : 0 < ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ := by linarith [hzn.2.1]
    have hqlt : ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 3 / 8 := by linarith [hzn.2.2.1]
    have hscN_cd : ContDiffAt ℝ ∞ scN (torusChordInv z) :=
      euc2ProdToEuc4CLM.contDiff.contDiffAt.comp (torusChordInv z)
        (((contDiffAt_swarmNeckU b_q (norm_pos_iff.mp hq0)).comp (torusChordInv z) euc4FstCLM.contDiff.contDiffAt).prodMk
          ((contDiff_id.const_smul (ρ' / ρ)).contDiffAt.comp (torusChordInv z) euc4SndCLM.contDiff.contDiffAt))
    have hune : (euc4ToEuc2Prod (scN (torusChordInv z))).1 ≠ 0 := by
      dsimp only [scN]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact norm_pos_iff.mp (by rw [norm_swarmNeckU b_q hq0 hqlt]; linarith)
    have hscNinv_cd : ContDiffAt ℝ ∞ scNinv (scN (torusChordInv z)) :=
      euc2ProdToEuc4CLM.contDiff.contDiffAt.comp (scN (torusChordInv z))
        (((contDiffAt_swarmNeckUInv b_q hune).comp (scN (torusChordInv z)) euc4FstCLM.contDiff.contDiffAt).prodMk
          ((contDiff_id.const_smul (ρ / ρ')).contDiffAt.comp (scN (torusChordInv z)) euc4SndCLM.contDiff.contDiffAt))
    have hscN_bij : Function.Bijective (fderiv ℝ scN (torusChordInv z)) := by
      have hV : IsOpen {w : Euc4 | 0 < ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ < 3 / 8} :=
        (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
          (isOpen_lt euc4FstCLM.continuous.norm continuous_const)
      refine bijective_fderiv_of_left_inv_nhds hscN_cd hscNinv_cd ?_
      filter_upwards [hV.mem_nhds ⟨hq0, hqlt⟩] with w hw
      dsimp only [scNinv, scN, Function.comp_apply]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, swarmNeckUInv_leftInv b_q hw.1 hw.2, smul_smul,
        show (ρ / ρ') * (ρ' / ρ) = 1 by field_simp [hρ_pos.ne', hρ'0.ne'], one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod w
    have hci_bij := torusChordInv_bijective_fderiv hzn.1 (by linarith [hzn.2.2.1]) (by linarith [hzn.2.2.2])
    change Function.Bijective (fderiv ℝ (scN ∘ torusChordInv) z)
    rw [fderiv_comp z (hscN_cd.differentiableAt (by simp))
      ((contDiffOn_torusChordInv.contDiffAt (isOpen_torusChordOpenDom.mem_nhds hzn.1)).differentiableAt (by simp))]
    exact hscN_bij.comp hci_bij
  -- `modelPuncturedTorus4D ⊆ torusOpenDom ρ'`
  have htor_dom_pf : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ → modelPuncturedTorus4D ⊆ torusOpenDom ρ' := by
    intro ρ' hρ'0 hρ'le z hz
    rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpunc, _⟩, rfl⟩
    have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hφ : ‖φ.1‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
    have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    have hv0 : |v.1 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans hv).trans_lt (by norm_num)
    have hv1 : |v.1 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans hv).trans_lt (by norm_num)
    obtain ⟨h1, h2, h3, hdom⟩ := torusThickInv_leftInverse_open hθ hφ hv0 hv1
    set p := torusThickMap θ.1 φ.1 v.1
    by_cases hbig : (7 / 16 : ℝ) ^ 2 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2
    · have hp_full : p ∈ swarmFullThickTorus4D := ⟨θ.1, φ.1, v.1, hθ, hφ, hv, rfl⟩
      have hpe : p ∈ U_ext := ⟨⟨hdom, hT_dom sgnV1 hp_full⟩,
        by change (7 / 16 : ℝ) ^ 2 < ‖torusThickInvTheta p - torusBaseE0‖ ^ 2 +
             ‖torusThickInvPhi p - torusBaseE0‖ ^ 2; rwa [h1, h2]⟩
      refine hMem_openDom hρ'0 hρ'le (Or.inr hpe) ?_
      have hev : chartAt Euc4 (torusMap ρ' p) ∘ torusMap ρ' =ᶠ[𝓝 p]
          chartAt Euc4 (T_end sgnV1 p) ∘ T_end sgnV1 := by
        rw [hTm_ext p hpe]
        filter_upwards [hUext_open.mem_nhds hpe] with y hy; exact congrArg _ (hTm_ext y hy)
      rw [hev.fderiv_eq]; exact hT_bij sgnV1 p (hT_dom sgnV1 hp_full)
    · push Not at hbig
      have hcdom : p ∈ torusChordOpenDom :=
        mem_torusChordOpenDom_of_dist_sq_lt_one hdom (by rw [h1, h2]; linarith)
      have hqsq : ‖(euc4ToEuc2Prod (torusChordInv p)).1‖ ^ 2 =
          ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
        rw [torusChordInv_fst_norm_sq hcdom, h1, h2]
      have hq_lo : 1 / 4 ≤ ‖(euc4ToEuc2Prod (torusChordInv p)).1‖ := by
        have hp' : (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := hpunc
        nlinarith [hqsq, norm_nonneg (euc4ToEuc2Prod (torusChordInv p)).1]
      have hq_hi : ‖(euc4ToEuc2Prod (torusChordInv p)).1‖ ≤ 7 / 16 := by
        nlinarith [hqsq, hbig, norm_nonneg (euc4ToEuc2Prod (torusChordInv p)).1]
      have hv_eq : (euc4ToEuc2Prod (torusChordInv p)).2 = v.1 := by
        unfold torusChordInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4, h3]
      by_cases hmid : ‖(euc4ToEuc2Prod (torusChordInv p)).1‖ ≤ 5 / 16
      · have hpn : p ∈ U_neck := ⟨hcdom, by linarith, by linarith, by rw [hv_eq]; linarith⟩
        refine hMem_openDom hρ'0 hρ'le (Or.inl (Or.inl hpn)) ?_
        have hev : chartAt Euc4 (torusMap ρ' p) ∘ torusMap ρ' =ᶠ[𝓝 p]
            chartAt Euc4 (fNeck ρ' p) ∘ fNeck ρ' := by
          rw [hTm_neck hρ'0 hρ'le p hpn]
          filter_upwards [hUneck_open.mem_nhds hpn] with y hy
          exact congrArg _ (hTm_neck hρ'0 hρ'le y hy)
        rw [hev.fderiv_eq]
        have hun : ‖(euc4ToEuc2Prod (neckArg ρ' p)).1‖ =
            3 - 8 * ‖(euc4ToEuc2Prod (torusChordInv p)).1‖ := by
          dsimp only [neckArg]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          exact norm_swarmNeckU b_q (by linarith) (by linarith)
        have hvn : ‖(euc4ToEuc2Prod (neckArg ρ' p)).2‖ ≤ 1 := by
          dsimp only [neckArg]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hv_eq, norm_smul,
            Real.norm_of_nonneg (div_pos hρ'0 hρ_pos).le]
          have hle1 : ρ' / ρ ≤ 1 := (div_le_one hρ_pos).mpr hρ'le
          nlinarith [hv, norm_nonneg v.1]
        have htn_in : tubeNeck4D 1 L wScale (neckArg ρ' p) ∈ U_tube :=
          hTube_in _ (by linarith [hun, hmid]) (by linarith [hun, hq_lo]) (by linarith)
        have hbox := hBox_bounds (neckArg ρ' p) (by linarith [hun, hmid])
          (by linarith [hun, hq_lo]) (by linarith)
        have hna_cd : ContDiffAt ℝ ∞ (neckArg ρ') p :=
          euc2ProdToEuc4CLM.contDiff.contDiffAt.comp p
            (((contDiffAt_swarmNeckU b_q (show (euc4ToEuc2Prod (torusChordInv p)).1 ≠ 0 from
                norm_pos_iff.mp (by linarith [hq_lo]))).comp p
              (euc4FstCLM.contDiff.contDiffAt.comp p
                (contDiffOn_torusChordInv.contDiffAt (isOpen_torusChordOpenDom.mem_nhds hcdom)))).prodMk
              ((contDiff_id.const_smul (ρ' / ρ)).contDiffAt.comp p
                (euc4SndCLM.contDiff.contDiffAt.comp p
                  (contDiffOn_torusChordInv.contDiffAt (isOpen_torusChordOpenDom.mem_nhds hcdom)))))
        have htn_cd : ContDiffAt ℝ ∞ (tubeNeck4D 1 L wScale) (neckArg ρ' p) :=
          (tubeNeck4D_contDiffOn 1 L wScale).contDiffAt
            ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds
              (show (euc4ToEuc2Prod (neckArg ρ' p)).1 ≠ 0 from
                norm_pos_iff.mp (by linarith [hun, hmid])))
        have hφ_cd_at := hφeuc_cd.contDiffAt (hUtube_open.mem_nhds htn_in)
        have hcomp_bij : Function.Bijective
            (fderiv ℝ (fun x => φ_euc (tubeNeck4D 1 L wScale (neckArg ρ' x))) p) := by
          rw [show (fun x => φ_euc (tubeNeck4D 1 L wScale (neckArg ρ' x))) =
              φ_euc ∘ (tubeNeck4D 1 L wScale ∘ neckArg ρ') from rfl,
            fderiv_comp p (hφ_cd_at.differentiableAt (by simp))
              ((htn_cd.comp p hna_cd).differentiableAt (by simp)),
            fderiv_comp p (htn_cd.differentiableAt (by simp)) (hna_cd.differentiableAt (by simp))]
          exact (hφeuc_bij _ htn_in).comp
            ((tubeNeck4D_bijective_fderiv one_pos hL hw0 hw_le_max
              (by linarith [hun, hmid]) (by linarith [hun, hq_lo]) hvn).comp (hna_bij hρ'0 p hpn))
        exact comp_bij_fderiv_mfld hUΨ_open hΨ_cd hΨ_bij
          (hφ_cd_at.comp p (htn_cd.comp p hna_cd))
          (hbox_sub ⟨hbox.2.1, hbox.2.2.1, hbox.2.2.2⟩) hcomp_bij
      · push Not at hmid
        have hpm : p ∈ U_mid := ⟨hcdom, by linarith, by linarith, by rw [hv_eq]; linarith⟩
        have hma_full : midArg ρ' p ∈ swarmFullThickTorus4D := by
          dsimp only [midArg, swarmTorCollar4D, torusChordMap]
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          have hmn : ‖swarmTorRad2D r (euc4ToEuc2Prod (torusChordInv p)).1‖ ≤ 7 / 16 := by
            rw [norm_swarmTorRad2D hr_pos hr_le_16 hq_lo]
            have := (strictMonoOn_swarmTorMu hr_pos hr_le_16).monotoneOn hq_lo (by norm_num : (1 / 4 : ℝ) ≤ 7 / 16) hq_hi
            rwa [swarmTorMu_hi r (s := 7 / 16) (by norm_num)] at this
          have hlbd := swarmTorLambda_bounds (hρ'le.trans hρ_le_one) ‖(euc4ToEuc2Prod (torusChordInv p)).1‖
          refine ⟨_, _, _,
            norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (swarmTorRad2D r _) 0).trans hmn).trans (by norm_num)),
            norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (swarmTorRad2D r _) 1).trans hmn).trans (by norm_num)),
            ?_, rfl⟩
          rw [hv_eq, norm_smul, Real.norm_of_nonneg (hρ'0.trans_le hlbd.1).le, norm_rotAngle2D]
          nlinarith [hlbd.2, hρ'0, hlbd.1, norm_nonneg v.1, hv]
        refine hMem_openDom hρ'0 hρ'le (Or.inl (Or.inr ⟨hpm, hT_dom sgnV1 hma_full⟩)) ?_
        have hev : chartAt Euc4 (torusMap ρ' p) ∘ torusMap ρ' =ᶠ[𝓝 p]
            chartAt Euc4 (fMid ρ' p) ∘ fMid ρ' := by
          rw [hTm_mid hρ'0 hρ'le p hpm]
          filter_upwards [hUmid_open.mem_nhds hpm] with y hy
          exact congrArg _ (hTm_mid hρ'0 hρ'le y hy)
        rw [hev.fderiv_eq]
        have hmn_lt : ‖(euc4ToEuc2Prod (swarmTorCollar4D r ρ' (torusChordInv p))).1‖ < 2 := by
          dsimp only [swarmTorCollar4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4,
            norm_swarmTorRad2D hr_pos hr_le_16 hq_lo]
          have := (strictMonoOn_swarmTorMu hr_pos hr_le_16).monotoneOn hq_lo (by norm_num : (1 / 4 : ℝ) ≤ 7 / 16) hq_hi
          rw [swarmTorMu_hi r (s := 7 / 16) (by norm_num)] at this; linarith
        have hvn_lt : ‖(euc4ToEuc2Prod (swarmTorCollar4D r ρ' (torusChordInv p))).2‖ < 2 := by
          dsimp only [swarmTorCollar4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hv_eq]
          have hlbd := swarmTorLambda_bounds (hρ'le.trans hρ_le_one) ‖(euc4ToEuc2Prod (torusChordInv p)).1‖
          rw [norm_smul, Real.norm_of_nonneg (hρ'0.trans_le hlbd.1).le, norm_rotAngle2D]
          nlinarith [hv, norm_nonneg v.1]
        have hcol_cd := contDiffAt_swarmTorCollar4D r ρ'
          (show (euc4ToEuc2Prod (torusChordInv p)).1 ≠ 0 from norm_pos_iff.mp (by linarith [hq_lo]))
        have hci_cd := contDiffOn_torusChordInv.contDiffAt (isOpen_torusChordOpenDom.mem_nhds hcdom)
        have hma_bij : Function.Bijective (fderiv ℝ (midArg ρ') p) := by
          change Function.Bijective (fderiv ℝ (torusChordMap ∘ (swarmTorCollar4D r ρ' ∘ torusChordInv)) p)
          rw [fderiv_comp p ((contDiffOn_torusChordMap.contDiffAt
                ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds hmn_lt)).differentiableAt (by simp))
              ((hcol_cd.comp p hci_cd).differentiableAt (by simp)),
            fderiv_comp p (hcol_cd.differentiableAt (by simp)) (hci_cd.differentiableAt (by simp))]
          exact (swarmNeckGlue_torusChordMap_bijective_fderiv hmn_lt hvn_lt).comp
            ((bijective_fderiv_swarmTorCollar4D hr_pos hr_le_16 hρ'0 (hρ'le.trans hρ_le_one) hq_lo).comp
              (torusChordInv_bijective_fderiv hcdom (by linarith) (by rw [hv_eq]; linarith)))
        exact comp_bij_fderiv_mfld (hT_open sgnV1) (hT_cd sgnV1) (hT_bij sgnV1)
          ((hmidArg_cd ρ').contDiffAt (hUmid_open.mem_nhds hpm)) (hT_dom sgnV1 hma_full) hma_bij
  -- Helper classifying every `z ∈ modelPuncturedTorus4D` into neck (`< 5/16`) vs torus (`≥ 5/16`)
  have hTorRep_props : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ → ∀ z ∈ modelPuncturedTorus4D,
      ¬ (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16) →
      ∃ w : Euc4, w ∈ swarmFullThickTorus4D ∧ torusMap ρ' z = T_end sgnV1 w ∧
        (r ^ 2 ≤ ‖torusThickInvTheta w - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi w - torusBaseE0‖ ^ 2) ∧
        (‖torusThickInvTheta w - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi w - torusBaseE0‖ ^ 2 ≤ (3 / 8 : ℝ) ^ 2 →
          w ∈ torusChordOpenDom ∧
          r ≤ ‖(euc4ToEuc2Prod (torusChordInv w)).1‖ ∧
          ‖(euc4ToEuc2Prod (torusChordInv w)).1‖ ≤ 3 / 8 ∧
          ‖(euc4ToEuc2Prod (torusChordInv w)).2‖ ≤ ρ') ∧
        (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 7 / 16 →
          w = midArg ρ' z ∧ ‖(euc4ToEuc2Prod (torusChordInv w)).1‖ < 7 / 16) ∧
        (¬ (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 7 / 16) →
          w = z ∧ (7 / 16 : ℝ) ^ 2 ≤ ‖torusThickInvTheta w - torusBaseE0‖ ^ 2 +
            ‖torusThickInvPhi w - torusBaseE0‖ ^ 2) := by
    intro ρ' hρ'0 hρ'le z hz hnotN
    rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpunc, _⟩, rfl⟩
    have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hφ : ‖φ.1‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
    have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    obtain ⟨h1, h2, h3, hdom⟩ := torusThickInv_leftInverse_open hθ hφ
      (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans hv).trans_lt (by norm_num))
      (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans hv).trans_lt (by norm_num))
    set p := torusThickMap θ.1 φ.1 v.1
    by_cases hmid : p ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv p)).1‖ < 7 / 16
    · have hq_ge : 5 / 16 ≤ ‖(euc4ToEuc2Prod (torusChordInv p)).1‖ := not_lt.mp fun h => hnotN ⟨hmid.1, h⟩
      have hv_eq : (euc4ToEuc2Prod (torusChordInv p)).2 = v.1 := by
        unfold torusChordInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4, h3]
      set q := (euc4ToEuc2Prod (torusChordInv p)).1
      set q' := swarmTorRad2D r q
      set v' := swarmTorLambda ρ' ‖q‖ • rotAngle2D (swarmTorAngle ‖q‖) v.1
      have hq'n : ‖q'‖ = swarmTorMu r ‖q‖ := norm_swarmTorRad2D hr_pos hr_le_16 (by linarith)
      have hq'_ge : r ≤ ‖q'‖ := by
        rw [hq'n]
        have hmem_q : (1 / 4 : ℝ) ≤ ‖q‖ := by linarith [hq_ge]
        have := (strictMonoOn_swarmTorMu hr_pos hr_le_16).monotoneOn
          (Set.mem_Ici.mpr (by norm_num : (1 / 4 : ℝ) ≤ 5 / 16))
          (Set.mem_Ici.mpr hmem_q) hq_ge
        rwa [swarmTorMu_lo r (s := 5 / 16) (by norm_num), show r * (8 * (5 / 16 : ℝ) - 3 / 2) = r by ring] at this
      have hq'_lt : ‖q'‖ < 7 / 16 := by
        rw [hq'n]
        have hmem_q : (1 / 4 : ℝ) ≤ ‖q‖ := by linarith [hq_ge]
        have := strictMonoOn_swarmTorMu hr_pos hr_le_16
          (Set.mem_Ici.mpr hmem_q)
          (Set.mem_Ici.mpr (by norm_num : (1 / 4 : ℝ) ≤ 7 / 16)) hmid.2
        rwa [swarmTorMu_hi r (s := 7 / 16) (by norm_num)] at this
      have hlbd := swarmTorLambda_bounds (hρ'le.trans hρ_le_one) ‖q‖
      have hv'n : ‖v'‖ ≤ 1 := by
        dsimp only [v']; rw [norm_smul, Real.norm_of_nonneg (hρ'0.trans_le hlbd.1).le, norm_rotAngle2D]
        nlinarith [hlbd.2, hρ'0, hlbd.1, norm_nonneg v.1, hv]
      have hw_cd : midArg ρ' p ∈ torusChordOpenDom ∧ torusChordInv (midArg ρ' p) = euc2ProdToEuc4 (q', v') := by
        have hma : midArg ρ' p = torusChordMap (euc2ProdToEuc4 (q', v')) := by
          dsimp only [midArg, swarmTorCollar4D, q', v', q]; rw [hv_eq]
        rw [hma]
        exact torusChordInv_torusChordMap
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
      have hw_sq : ‖torusThickInvTheta (midArg ρ' p) - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi (midArg ρ' p) - torusBaseE0‖ ^ 2 = ‖q'‖ ^ 2 := by
        rw [← torusChordInv_fst_norm_sq hw_cd.1, hw_cd.2, euc4ToEuc2Prod_euc2ProdToEuc4]
      refine ⟨midArg ρ' p, ?_, ?_, ?_, ?_, fun _ => ⟨rfl, by
          rw [hw_cd.2, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq'_lt⟩, fun hn => absurd hmid hn⟩
      · have hma : midArg ρ' p = torusChordMap (euc2ProdToEuc4 (q', v')) := by
          dsimp only [midArg, swarmTorCollar4D, q', v', q]; rw [hv_eq]
        rw [hma]; unfold torusChordMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        exact ⟨_, _, _,
          norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q' 0).trans hq'_lt.le).trans (by norm_num)),
          norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q' 1).trans hq'_lt.le).trans (by norm_num)),
          hv'n, rfl⟩
      · dsimp only [torusMap]
        rw [ite_eq_right hnotN, ite_eq_left hmid]
      · rw [hw_sq]; nlinarith [hq'_ge, hr_pos]
      · intro hle_38
        rw [hw_sq] at hle_38
        have hq'_le : ‖q'‖ ≤ 3 / 8 := by nlinarith [hle_38, norm_nonneg q']
        have hq_le38 : ‖q‖ ≤ 3 / 8 := by
          by_contra hgt38; push Not at hgt38
          have hge38 : 3 / 8 < ‖q'‖ := by
            rw [hq'n, swarmTorMu_hi r hgt38.le]; exact hgt38
          linarith [hq'_le]
        refine ⟨hw_cd.1, ?_, ?_, ?_⟩
        · rw [hw_cd.2, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq'_ge
        · rw [hw_cd.2, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq'_le
        · rw [hw_cd.2, euc4ToEuc2Prod_euc2ProdToEuc4]
          dsimp only [v']
          rw [swarmTorLambda_lo ρ' hq_le38, norm_smul, Real.norm_of_nonneg hρ'0.le, norm_rotAngle2D]
          exact mul_le_of_le_one_right hρ'0.le hv
    · have hsq_ge : (7 / 16 : ℝ) ^ 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
        by_contra hlt; push Not at hlt
        have hcd := mem_torusChordOpenDom_of_dist_sq_lt_one hdom (by rw [h1, h2]; linarith)
        have hnsq := torusChordInv_fst_norm_sq hcd
        rw [h1, h2] at hnsq
        exact hmid ⟨hcd, by nlinarith [hnsq, hlt, norm_nonneg (euc4ToEuc2Prod (torusChordInv p)).1]⟩
      refine ⟨p, ⟨θ.1, φ.1, v.1, hθ, hφ, hv, rfl⟩, ?_, ?_, ?_, fun h => absurd h hmid,
        fun _ => ⟨rfl, by rwa [h1, h2]⟩⟩
      · dsimp only [torusMap]
        rw [ite_eq_right hnotN, ite_eq_right hmid]
      · rw [h1, h2]; nlinarith [hr_le_16, hr_pos, hsq_ge]
      · intro hle_38; rw [h1, h2] at hle_38; nlinarith [hsq_ge, hle_38]
  -- Neck-vs-torus disjointness helper (`1/4 ≤ ‖q₁‖ < 5/16` vs `¬ neck`)
  have hNeck_disj_tor : ∀ {ρ'}, 0 < ρ' → ρ' ≤ ρ →
      ∀ z₁ ∈ modelPuncturedTorus4D,
      (z₁ ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z₁)).1‖ < 5 / 16) →
      ∀ z₂ ∈ modelPuncturedTorus4D,
      ¬ (z₂ ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z₂)).1‖ < 5 / 16) →
      torusMap ρ' z₁ ≠ torusMap ρ' z₂ := by
    intro ρ' hρ'0 hρ'le z₁ hz₁ h1 z₂ hz₂ h2 hEq
    rcases hz₁ with ⟨⟨⟨θ₁, φ₁⟩, v₁⟩, ⟨hp₁, _⟩, rfl⟩
    have hv₁ : ‖v₁.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v₁.2
    obtain ⟨k1, k2, k3, _⟩ := torusThickInv_leftInverse_open
      (mem_sphere_zero_iff_norm.mp θ₁.2) (mem_sphere_zero_iff_norm.mp φ₁.2)
      (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₁.1 0).trans hv₁).trans_lt (by norm_num))
      (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₁.1 1).trans hv₁).trans_lt (by norm_num))
    set q₁ := (euc4ToEuc2Prod (torusChordInv (torusThickMap θ₁.1 φ₁.1 v₁.1))).1
    have hq₁_lo : 1 / 4 ≤ ‖q₁‖ := by
      have hsq := torusChordInv_fst_norm_sq h1.1; rw [k1, k2] at hsq
      have hp' : (1 / 16 : ℝ) ≤ ‖θ₁.1 - torusBaseE0‖ ^ 2 + ‖φ₁.1 - torusBaseE0‖ ^ 2 := hp₁
      nlinarith [hsq, norm_nonneg q₁]
    have hv₁_eq : (euc4ToEuc2Prod (torusChordInv (torusThickMap θ₁.1 φ₁.1 v₁.1))).2 = v₁.1 := by
      unfold torusChordInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4, k3]
    set u₁ := swarmNeckU b_q q₁
    have hu₁n : ‖u₁‖ = 3 - 8 * ‖q₁‖ := norm_swarmNeckU b_q (by linarith) (by linarith [h1.2])
    set w₁ := (ρ' / ρ) • v₁.1
    have hw₁n : ‖w₁‖ ≤ 1 := by
      dsimp only [w₁]; rw [norm_smul, Real.norm_of_nonneg (div_pos hρ'0 hρ_pos).le]
      have hrat := (div_le_one hρ_pos).mpr hρ'le
      nlinarith [hrat, div_pos hρ'0 hρ_pos, norm_nonneg v₁.1, hv₁]
    have hTm1 : torusMap ρ' (torusThickMap θ₁.1 φ₁.1 v₁.1) =
        Ψ (φ_euc (tubeNeck4D 1 L wScale (euc2ProdToEuc4 (u₁, w₁)))) := by
      dsimp only [torusMap]; rw [ite_eq_left h1]
      dsimp only [fNeck, neckArg, u₁, w₁, q₁]; rw [hv₁_eq]
    have hbox1 := hBox_bounds (euc2ProdToEuc4 (u₁, w₁))
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hu₁n, h1.2])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hu₁n, hq₁_lo])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
    obtain ⟨w, hw_full, hTm2, _, hw_near, _, _⟩ := hTorRep_props hρ'0 hρ'le z₂ hz₂ h2
    rw [hTm1, hTm2] at hEq
    by_cases hfar : (r_H / 2) ^ 2 ≤
        ‖torusThickInvTheta w - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi w - torusBaseE0‖ ^ 2
    · exact Set.disjoint_left.mp (hBox_disj_farT sgnV1)
        ⟨_, ⟨hbox1.2.1, hbox1.2.2.1, hbox1.2.2.2⟩, rfl⟩ ⟨w, ⟨hw_full, hfar⟩, hEq.symm⟩
    · have hle_rH : ‖torusThickInvTheta w - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi w - torusBaseE0‖ ^ 2 ≤ (r_H / 2) ^ 2 := le_of_not_ge hfar
      obtain ⟨hw_cd, hqe_lo, _, hwe_le⟩ := hw_near (hle_rH.trans (by nlinarith [hrH, hrH_le]))
      have hqe_hi : ‖(euc4ToEuc2Prod (torusChordInv w)).1‖ ≤ r_H / 2 := by
        have hnsq := torusChordInv_fst_norm_sq hw_cd
        nlinarith [hnsq, hle_rH, norm_nonneg (euc4ToEuc2Prod (torusChordInv w)).1, hrH]
      set q_e := (euc4ToEuc2Prod (torusChordInv w)).1
      set v_e := (euc4ToEuc2Prod (torusChordInv w)).2
      have hw_rec : w = torusChordMap (euc2ProdToEuc4 (q_e, v_e)) := by
        dsimp only [q_e, v_e]; rw [euc2ProdToEuc4_euc4ToEuc2Prod, torusChordMap_torusChordInv hw_cd]
      have hθe : ‖chordS1 (q_e 0)‖ = 1 := norm_chordS1
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q_e 0).trans hqe_hi).trans (by linarith [hrH_le]))
      have hφe : ‖chordS1 (q_e 1)‖ = 1 := norm_chordS1
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q_e 1).trans hqe_hi).trans (by linarith [hrH_le]))
      have hflip_eq : T_end sgnV1 w =
          T_end false (torusChordMap (euc2ProdToEuc4 (q_e, tgReflY2D (!sgnV1) v_e))) := by
        rw [hw_rec]; unfold torusChordMap
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        exact (hT_flip sgnV1 hθe hφe (hwe_le.trans (hρ'le.trans hρ_le_one))).symm
      have hmb_e : euc2ProdToEuc4 (q_e, tgReflY2D (!sgnV1) v_e) ∈ Metric.ball (0 : Euc4) r_H := by
        rw [mem_ball_zero_iff]
        have hsq := glue_norm_euc2ProdToEuc4_le q_e (tgReflY2D (!sgnV1) v_e)
        rw [tgReflY2D_norm] at hsq
        linarith [hqe_hi, hwe_le, hρ'le, hρ_rH4]
      rw [hflip_eq, ← (hHe_lift _ hmb_e).2] at hEq
      have hEuc := hΨ_inj (hbox_sub ⟨hbox1.2.1, hbox1.2.2.1, hbox1.2.2.2⟩) (hHe_lift _ hmb_e).1 hEq
      exact hEnd_disj u₁ w₁ q_e (tgReflY2D (!sgnV1) v_e)
        (by linarith [hu₁n, h1.2]) (by linarith [hu₁n, hq₁_lo]) hw₁n
        hqe_lo hqe_hi (by rw [tgReflY2D_norm]; exact hwe_le.trans hρ'le) hEuc
  let Gbase : SwarmV5.SwarmGluedNeckFamily Ψ F_start T_end L R_cap ε_cap r_H := {
    b_q := b_q
    sgnV1 := sgnV1
    r := r
    ρ_max := ρ
    y_min := y_min
    hr_pos := hr_pos
    hr_lt_rH := hr_rH4
    hr_le_16 := hr_le_16
    hρ_pos := hρ_pos
    hρ_le_one := hρ_le_one
    hy_pos := hy_pos
    K_neck := K_neck
    hK_compact := hK_cpt
    hK_sub_box := hK_sub_box
    seamParam := swarmNeckSeamParam b_q
    torusMap := torusMap
    torusOpenDom := torusOpenDom
    htor_open := fun _ _ => isOpen_interior
    htor_dom := fun hρ'0 hρ'le => htor_dom_pf hρ'0 hρ'le
    htor_cd := fun hρ'0 hρ'le => (hTm_cd hρ'0 hρ'le).mono (interior_subset.trans fun _ h => h.1)
    htor_bij := fun _ _ _ hz => (interior_subset hz).2
    htor_inj := by
      intro ρ' hρ'0 hρ'le z₁ hz₁ z₂ hz₂ hEq
      by_cases h1 : z₁ ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z₁)).1‖ < 5 / 16
      · by_cases h2 : z₂ ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z₂)).1‖ < 5 / 16
        · dsimp only [torusMap] at hEq
          rw [ite_eq_left h1, ite_eq_left h2] at hEq
          have hmem_k : ∀ z ∈ modelPuncturedTorus4D,
              (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16) →
              neckArg ρ' z ∈ K_neck_euc := fun z hz ⟨hcd, hlt⟩ => by
            obtain ⟨hqlo, hvle⟩ := glue_modelPunc_chord_bounds hz hcd
            have hun := norm_swarmNeckU b_q (q := (euc4ToEuc2Prod (torusChordInv z)).1)
              (by linarith [hqlo]) (by linarith [hlt])
            dsimp only [K_neck_euc, neckArg]; rw [mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
            refine ⟨by linarith [hun, hlt], by linarith [hun, hqlo], ?_⟩
            rw [norm_smul, Real.norm_of_nonneg (div_pos hρ'0 hρ_pos).le]
            have hrat := (div_le_one hρ_pos).mpr hρ'le
            nlinarith [hrat, div_pos hρ'0 hρ_pos, norm_nonneg (euc4ToEuc2Prod (torusChordInv z)).2, hvle]
          have hk1 := hmem_k z₁ hz₁ h1
          have hk2 := hmem_k z₂ hz₂ h2
          have hb1 := hBox_bounds _ (hKne_sub hk1).1 (hKne_sub hk1).2.1 (hKne_sub hk1).2.2
          have hb2 := hBox_bounds _ (hKne_sub hk2).1 (hKne_sub hk2).2.1 (hKne_sub hk2).2.2
          have hφeq := hΨ_inj (hbox_sub ⟨hb1.2.1, hb1.2.2.1, hb1.2.2.2⟩)
            (hbox_sub ⟨hb2.2.1, hb2.2.2.1, hb2.2.2.2⟩) hEq
          have hteq := hφeuc_inj (hTube_in _ (hKne_sub hk1).1 (hKne_sub hk1).2.1 (hKne_sub hk1).2.2)
            (hTube_in _ (hKne_sub hk2).1 (hKne_sub hk2).2.1 (hKne_sub hk2).2.2) hφeq
          have hneq := tubeNeck4D_injOn one_pos hL hw0 hw_le_max hk1 hk2 hteq
          have hp := congrArg euc4ToEuc2Prod hneq
          dsimp only [neckArg] at hp
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hp
          have hq1_pos : 0 < ‖(euc4ToEuc2Prod (torusChordInv z₁)).1‖ :=
            lt_of_lt_of_le (by norm_num) (glue_modelPunc_chord_bounds hz₁ h1.1).1
          have hq2_pos : 0 < ‖(euc4ToEuc2Prod (torusChordInv z₂)).1‖ :=
            lt_of_lt_of_le (by norm_num) (glue_modelPunc_chord_bounds hz₂ h2.1).1
          have hqeq : (euc4ToEuc2Prod (torusChordInv z₁)).1 = (euc4ToEuc2Prod (torusChordInv z₂)).1 := by
            rw [← swarmNeckUInv_leftInv b_q hq1_pos (by linarith [h1.2]),
              ← swarmNeckUInv_leftInv b_q hq2_pos (by linarith [h2.2]), hp.1]
          have hveq : (euc4ToEuc2Prod (torusChordInv z₁)).2 = (euc4ToEuc2Prod (torusChordInv z₂)).2 :=
            smul_right_injective (Euc 2) (div_pos hρ'0 hρ_pos).ne' hp.2
          have hcieq : torusChordInv z₁ = torusChordInv z₂ := by
            rw [← euc2ProdToEuc4_euc4ToEuc2Prod (torusChordInv z₁),
              ← euc2ProdToEuc4_euc4ToEuc2Prod (torusChordInv z₂), Prod.ext hqeq hveq]
          rw [← torusChordMap_torusChordInv h1.1, ← torusChordMap_torusChordInv h2.1, hcieq]
        · exact absurd hEq (hNeck_disj_tor hρ'0 hρ'le z₁ hz₁ h1 z₂ hz₂ h2)
      · by_cases h2 : z₂ ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z₂)).1‖ < 5 / 16
        · exact absurd hEq.symm (hNeck_disj_tor hρ'0 hρ'le z₂ hz₂ h2 z₁ hz₁ h1)
        · obtain ⟨w₁, hw₁, hTm1, _, _, hm1, he1⟩ := hTorRep_props hρ'0 hρ'le z₁ hz₁ h1
          obtain ⟨w₂, hw₂, hTm2, _, _, hm2, he2⟩ := hTorRep_props hρ'0 hρ'le z₂ hz₂ h2
          rw [hTm1, hTm2] at hEq
          have hweq : w₁ = w₂ := hT_inj sgnV1 hw₁ hw₂ hEq
          by_cases hc1 : z₁ ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z₁)).1‖ < 7 / 16
          · by_cases hc2 : z₂ ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z₂)).1‖ < 7 / 16
            · have hma : midArg ρ' z₁ = midArg ρ' z₂ := (hm1 hc1).1.symm.trans (hweq.trans (hm2 hc2).1)
              have hq1_ge : 5 / 16 ≤ ‖(euc4ToEuc2Prod (torusChordInv z₁)).1‖ :=
                not_lt.mp fun h => h1 ⟨hc1.1, h⟩
              have hq2_ge : 5 / 16 ≤ ‖(euc4ToEuc2Prod (torusChordInv z₂)).1‖ :=
                not_lt.mp fun h => h2 ⟨hc2.1, h⟩
              have hmid_cd : ∀ z ∈ modelPuncturedTorus4D,
                  (z ∈ torusChordOpenDom ∧ 5 / 16 ≤ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ ∧
                    ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 7 / 16) →
                  midArg ρ' z ∈ torusChordOpenDom ∧
                    torusChordInv (midArg ρ' z) = swarmTorCollar4D r ρ' (torusChordInv z) := by
                intro z hz ⟨hcd, hge, hlt⟩
                have hvle := (glue_modelPunc_chord_bounds hz hcd).2
                refine torusChordInv_torusChordMap ?_ ?_
                · dsimp only [swarmTorCollar4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4,
                    norm_swarmTorRad2D hr_pos hr_le_16 (by linarith)]
                  have := strictMonoOn_swarmTorMu hr_pos hr_le_16
                    (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by norm_num : (1 / 4 : ℝ) ≤ 7 / 16)) hlt
                  rw [swarmTorMu_hi r (s := 7 / 16) (by norm_num)] at this; linarith
                · dsimp only [swarmTorCollar4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
                  have hl := swarmTorLambda_bounds (hρ'le.trans hρ_le_one)
                    ‖(euc4ToEuc2Prod (torusChordInv z)).1‖
                  rw [norm_smul, Real.norm_of_nonneg (hρ'0.trans_le hl.1).le, norm_rotAngle2D]
                  nlinarith [hvle, norm_nonneg (euc4ToEuc2Prod (torusChordInv z)).2, hl.2]
              have hcol_eq : swarmTorCollar4D r ρ' (torusChordInv z₁) =
                  swarmTorCollar4D r ρ' (torusChordInv z₂) := by
                rw [← (hmid_cd z₁ hz₁ ⟨hc1.1, hq1_ge, hc1.2⟩).2,
                    ← (hmid_cd z₂ hz₂ ⟨hc2.1, hq2_ge, hc2.2⟩).2, hma]
              have hp := congrArg euc4ToEuc2Prod hcol_eq
              dsimp only [swarmTorCollar4D] at hp
              rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hp
              have hqeq := injOn_swarmTorRad2D hr_pos hr_le_16 (by linarith : (1 / 4 : ℝ) ≤ _)
                (by linarith : (1 / 4 : ℝ) ≤ _) hp.1
              have hveq : (euc4ToEuc2Prod (torusChordInv z₁)).2 = (euc4ToEuc2Prod (torusChordInv z₂)).2 := by
                rw [hqeq] at hp
                exact rotAngle2D_injective _ (smul_right_injective (Euc 2)
                  (hρ'0.trans_le (swarmTorLambda_bounds (hρ'le.trans hρ_le_one)
                    ‖(euc4ToEuc2Prod (torusChordInv z₂)).1‖).1).ne' hp.2)
              have hcieq : torusChordInv z₁ = torusChordInv z₂ := by
                rw [← euc2ProdToEuc4_euc4ToEuc2Prod (torusChordInv z₁),
                  ← euc2ProdToEuc4_euc4ToEuc2Prod (torusChordInv z₂), Prod.ext hqeq hveq]
              rw [← torusChordMap_torusChordInv hc1.1, ← torusChordMap_torusChordInv hc2.1, hcieq]
            · exfalso
              have hlt := (hm1 hc1).2
              have hge := (he2 hc2).2
              rw [← hweq, (hm1 hc1).1] at hge
              have hq1_ge : 5 / 16 ≤ ‖(euc4ToEuc2Prod (torusChordInv z₁)).1‖ :=
                not_lt.mp fun h => h1 ⟨hc1.1, h⟩
              have hv1 := (glue_modelPunc_chord_bounds hz₁ hc1.1).2
              have hcd_w : midArg ρ' z₁ ∈ torusChordOpenDom := by
                refine (torusChordInv_torusChordMap ?_ ?_).1
                · dsimp only [swarmTorCollar4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4,
                    norm_swarmTorRad2D hr_pos hr_le_16 (by linarith)]
                  have := strictMonoOn_swarmTorMu hr_pos hr_le_16
                    (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by norm_num : (1 / 4 : ℝ) ≤ 7 / 16)) hc1.2
                  rw [swarmTorMu_hi r (s := 7 / 16) (by norm_num)] at this; linarith
                · dsimp only [swarmTorCollar4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
                  have hl := swarmTorLambda_bounds (hρ'le.trans hρ_le_one)
                    ‖(euc4ToEuc2Prod (torusChordInv z₁)).1‖
                  rw [norm_smul, Real.norm_of_nonneg (hρ'0.trans_le hl.1).le, norm_rotAngle2D]
                  nlinarith [hv1, norm_nonneg (euc4ToEuc2Prod (torusChordInv z₁)).2, hl.2]
              have hsq := torusChordInv_fst_norm_sq hcd_w
              rw [(hm1 hc1).1] at hlt
              nlinarith [hsq, hlt, hge, norm_nonneg (euc4ToEuc2Prod (torusChordInv (midArg ρ' z₁))).1]
          · by_cases hc2 : z₂ ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z₂)).1‖ < 7 / 16
            · exfalso
              have hlt := (hm2 hc2).2
              have hge := (he1 hc1).2
              rw [hweq, (hm2 hc2).1] at hge
              have hq2_ge : 5 / 16 ≤ ‖(euc4ToEuc2Prod (torusChordInv z₂)).1‖ :=
                not_lt.mp fun h => h2 ⟨hc2.1, h⟩
              have hv2 := (glue_modelPunc_chord_bounds hz₂ hc2.1).2
              have hcd_w : midArg ρ' z₂ ∈ torusChordOpenDom := by
                refine (torusChordInv_torusChordMap ?_ ?_).1
                · dsimp only [swarmTorCollar4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4,
                    norm_swarmTorRad2D hr_pos hr_le_16 (by linarith)]
                  have := strictMonoOn_swarmTorMu hr_pos hr_le_16
                    (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by norm_num : (1 / 4 : ℝ) ≤ 7 / 16)) hc2.2
                  rw [swarmTorMu_hi r (s := 7 / 16) (by norm_num)] at this; linarith
                · dsimp only [swarmTorCollar4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
                  have hl := swarmTorLambda_bounds (hρ'le.trans hρ_le_one)
                    ‖(euc4ToEuc2Prod (torusChordInv z₂)).1‖
                  rw [norm_smul, Real.norm_of_nonneg (hρ'0.trans_le hl.1).le, norm_rotAngle2D]
                  nlinarith [hv2, norm_nonneg (euc4ToEuc2Prod (torusChordInv z₂)).2, hl.2]
              have hsq := torusChordInv_fst_norm_sq hcd_w
              rw [(hm2 hc2).1] at hlt
              nlinarith [hsq, hlt, hge, norm_nonneg (euc4ToEuc2Prod (torusChordInv (midArg ρ' z₂))).1]
            · exact (he1 hc1).1.symm.trans (hweq.trans (he2 hc2).1)
    himg_sub := by
      rintro ρ' hρ'0 hρ'le _ ⟨z, hz, rfl⟩
      by_cases h1 : z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16
      · left
        dsimp only [torusMap]; rw [ite_eq_left h1]
        obtain ⟨hqlo, hvle⟩ := glue_modelPunc_chord_bounds hz h1.1
        have hun := norm_swarmNeckU b_q (q := (euc4ToEuc2Prod (torusChordInv z)).1)
          (by linarith [hqlo]) (by linarith [h1.2])
        refine ⟨neckArg ρ' z, ?_, rfl⟩
        dsimp only [K_neck_euc, neckArg]; rw [mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
        refine ⟨by linarith [hun, h1.2], by linarith [hun, hqlo], ?_⟩
        rw [norm_smul, Real.norm_of_nonneg (div_pos hρ'0 hρ_pos).le]
        have hrat := (div_le_one hρ_pos).mpr hρ'le
        nlinarith [hrat, div_pos hρ'0 hρ_pos, norm_nonneg (euc4ToEuc2Prod (torusChordInv z)).2, hvle]
      · right
        obtain ⟨w, hw, hEq, _, _, _, _⟩ := hTorRep_props hρ'0 hρ'le z hz h1
        exact ⟨w, hw, hEq.symm⟩
    himg_sub_sharp := by
      rintro ρ' hρ'0 hρ'le _ ⟨z, hz, rfl⟩
      by_cases h1 : z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16
      · left; left
        dsimp only [torusMap]; rw [ite_eq_left h1]
        obtain ⟨hqlo, hvle⟩ := glue_modelPunc_chord_bounds hz h1.1
        have hun := norm_swarmNeckU b_q (q := (euc4ToEuc2Prod (torusChordInv z)).1)
          (by linarith [hqlo]) (by linarith [h1.2])
        refine ⟨neckArg ρ' z, ?_, rfl⟩
        dsimp only [K_neck_euc, neckArg]; rw [mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
        refine ⟨by linarith [hun, h1.2], by linarith [hun, hqlo], ?_⟩
        rw [norm_smul, Real.norm_of_nonneg (div_pos hρ'0 hρ_pos).le]
        have hrat := (div_le_one hρ_pos).mpr hρ'le
        nlinarith [hrat, div_pos hρ'0 hρ_pos, norm_nonneg (euc4ToEuc2Prod (torusChordInv z)).2, hvle]
      · obtain ⟨w, hw, hEq, _, hnear, _, _⟩ := hTorRep_props hρ'0 hρ'le z hz h1
        by_cases hfar : (3 / 8 : ℝ) ^ 2 ≤
            ‖torusThickInvTheta w - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi w - torusBaseE0‖ ^ 2
        · left; right; exact ⟨w, ⟨hw, hfar⟩, hEq.symm⟩
        · right
          obtain ⟨hw_cd, hqlo, hqhi, hvle⟩ := hnear (le_of_not_ge hfar)
          refine ⟨w, ⟨torusChordInv w, ⟨hqlo, hqhi, hvle⟩, torusChordMap_torusChordInv hw_cd⟩,
            hEq.symm⟩
    houter_torus_sub := by
      intro ρ' hρ'0 hρ'le z hz h1
      obtain ⟨w, hw, hEq, _, hnear, _, _⟩ := hTorRep_props hρ'0 hρ'le z hz h1
      by_cases hfar : (3 / 8 : ℝ) ^ 2 ≤
          ‖torusThickInvTheta w - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi w - torusBaseE0‖ ^ 2
      · left; exact ⟨w, ⟨hw, hfar⟩, hEq.symm⟩
      · right
        obtain ⟨hw_cd, hqlo, hqhi, hvle⟩ := hnear (le_of_not_ge hfar)
        exact ⟨w, ⟨torusChordInv w, ⟨hqlo, hqhi, hvle⟩, torusChordMap_torusChordInv hw_cd⟩,
          hEq.symm⟩
    hseam_glue := by
      intro ρ' hρ'0 hρ'le p
      set q : Euc 2 := (1 / 4 : ℝ) • tgReflX2D b_q p.1.1.1
      have hqn : ‖q‖ = 1 / 4 := by
        dsimp only [q]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), tgReflX2D_norm,
          mem_sphere_zero_iff_norm.mp p.2, mul_one]
      have hv : ‖p.1.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
      have hcd := torusChordInv_torusChordMap (w := euc2ProdToEuc4 (q, p.1.2.1))
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hqn]; norm_num)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
      have hz_eq : torusThickMap (swarmNeckSeamParam b_q ⟨p.1.1.1, p.2⟩).1.1.1
          (swarmNeckSeamParam b_q ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1 =
          torusChordMap (euc2ProdToEuc4 (q, p.1.2.1)) := by
        unfold torusChordMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
      rw [hz_eq]
      have hzn : torusChordMap (euc2ProdToEuc4 (q, p.1.2.1)) ∈ U_neck := by
        refine ⟨hcd.1, ?_, ?_, ?_⟩ <;> rw [hcd.2, euc4ToEuc2Prod_euc2ProdToEuc4]
        · rw [hqn]; norm_num
        · rw [hqn]; norm_num
        · linarith
      rw [hTm_neck hρ'0 hρ'le _ hzn,
        hOut_eq hρ'0 hρ'le _ hzn (by rw [hcd.2, euc4ToEuc2Prod_euc2ProdToEuc4, hqn]; norm_num),
        hcd.2, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hnu : swarmNeckU b_q q = p.1.1.1 := by
        unfold swarmNeckU; rw [hqn]
        dsimp only [q]; rw [smul_smul, map_smul, tgReflX2D_invol]; norm_num
      rw [hnu]
    houter_collar := by
      intro ρ' hρ'0 hρ'le q v hq_lo hq_hi hv
      have hcd := torusChordInv_torusChordMap (w := euc2ProdToEuc4 (q, v))
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
      set z := torusChordMap (euc2ProdToEuc4 (q, v))
      have hzn : z ∈ U_neck := by
        refine ⟨hcd.1, ?_, ?_, ?_⟩ <;> rw [hcd.2, euc4ToEuc2Prod_euc2ProdToEuc4] <;> linarith
      have hval : torusMap ρ' z = F_start (euc2ProdToEuc4 (r • swarmNeckU b_q q, ρ' • v)) := by
        rw [hTm_neck hρ'0 hρ'le z hzn,
          hOut_eq hρ'0 hρ'le z hzn (by rw [hcd.2, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq_hi),
          hcd.2, euc4ToEuc2Prod_euc2ProdToEuc4]
      refine ⟨?_, hval⟩
      refine hMem_openDom hρ'0 hρ'le (Or.inl (Or.inl hzn)) ?_
      have hV_col : IsOpen (U_neck ∩ {y | ‖(euc4ToEuc2Prod (torusChordInv y)).1‖ < 1 / 4 + 1 / 1024}) :=
        (euc4FstCLM.continuous.norm.comp_continuousOn
          (contDiffOn_torusChordInv.continuousOn.mono fun _ hy => hy.1)).isOpen_inter_preimage
          hUneck_open (isOpen_lt continuous_id continuous_const)
      have hz_col : z ∈ U_neck ∩ {y | ‖(euc4ToEuc2Prod (torusChordInv y)).1‖ < 1 / 4 + 1 / 1024} :=
        ⟨hzn, by change ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 1 / 4 + 1 / 1024
                 rw [hcd.2, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq_hi⟩
      let sc : Euc4 → Euc4 := fun x =>
        euc2ProdToEuc4 (r • swarmNeckU b_q (euc4ToEuc2Prod (torusChordInv x)).1,
          ρ' • (euc4ToEuc2Prod (torusChordInv x)).2)
      have hsc_z : sc z = euc2ProdToEuc4 (r • swarmNeckU b_q q, ρ' • v) := by
        dsimp only [sc]; rw [hcd.2, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hsc_ball : ∀ y ∈ U_neck ∩ {y | ‖(euc4ToEuc2Prod (torusChordInv y)).1‖ < 1 / 4 + 1 / 1024},
          sc y ∈ Metric.ball (0 : Euc4) r_H := fun y hy => by
        rw [mem_ball_zero_iff]
        set qy := (euc4ToEuc2Prod (torusChordInv y)).1
        set vy := (euc4ToEuc2Prod (torusChordInv y)).2
        have hy2 : ‖qy‖ < 1 / 4 + 1 / 1024 := hy.2
        have hun := norm_swarmNeckU b_q (q := qy) (by linarith [hy.1.2.1]) (by linarith [hy2])
        have hsq := glue_norm_euc2ProdToEuc4_le (r • swarmNeckU b_q qy) (ρ' • vy)
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hun, norm_smul, Real.norm_of_nonneg hρ'0.le] at hsq
        nlinarith [hr_rH4, hρ_rH4, hρ'le, hr_pos, hρ'0, hy.1.2.1, hy.1.2.2.2, norm_nonneg vy]
      have hev : chartAt Euc4 (torusMap ρ' z) ∘ torusMap ρ' =ᶠ[𝓝 z]
          chartAt Euc4 (Ψ (H_start (sc z))) ∘ (Ψ ∘ (H_start ∘ sc)) := by
        have htz : torusMap ρ' z = Ψ (H_start (sc z)) := by
          rw [hval, ← hsc_z, (hHs_lift _ (hsc_ball z hz_col)).2]
        rw [htz]
        filter_upwards [hV_col.mem_nhds hz_col] with y hy
        change chartAt Euc4 _ (torusMap ρ' y) = chartAt Euc4 _ (Ψ (H_start (sc y)))
        rw [hTm_neck hρ'0 hρ'le y hy.1, hOut_eq hρ'0 hρ'le y hy.1 hy.2, (hHs_lift _ (hsc_ball y hy)).2]
      rw [hev.fderiv_eq]
      -- `H_start (sc y) = φ_euc (tubeNeck4D 1 L wScale (neckArg ρ' y))` near `z`, use `hφeuc_bij`? No,
      -- even simpler: `sc z` is at `‖r • u‖ ≤ (129/128) r`, `fderiv H_start (sc z)`? Wait: `tubeNeck4D`
      -- on the outer collar `63/64 ≤ ‖u‖ ≤ 129/128` IS `euc2ProdToEuc4 (u, ρ • v)`, so `φ_euc` IS
      -- already proved to have bijective `fderiv` on `U_tube`!
      have hev2 : chartAt Euc4 (Ψ (H_start (sc z))) ∘ (Ψ ∘ (H_start ∘ sc)) =ᶠ[𝓝 z]
          chartAt Euc4 (fNeck ρ' z) ∘ fNeck ρ' := by
        have htz : Ψ (H_start (sc z)) = fNeck ρ' z := by
          rw [(hHs_lift _ (hsc_ball z hz_col)).2, hsc_z, ← hval, hTm_neck hρ'0 hρ'le z hzn]
        rw [htz]
        filter_upwards [hV_col.mem_nhds hz_col] with y hy
        change chartAt Euc4 _ (Ψ (H_start (sc y))) = chartAt Euc4 _ (fNeck ρ' y)
        rw [(hHs_lift _ (hsc_ball y hy)).2, ← hOut_eq hρ'0 hρ'le y hy.1 hy.2]
      rw [hev2.fderiv_eq]
      have hun := norm_swarmNeckU b_q (q := q) (by linarith [hq_lo]) (by linarith [hq_hi])
      have hna_z : neckArg ρ' z = euc2ProdToEuc4 (swarmNeckU b_q q, (ρ' / ρ) • v) := by
        dsimp only [neckArg]; rw [hcd.2, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hvr : ‖(ρ' / ρ) • v‖ ≤ 9 / 8 := by
        rw [norm_smul, Real.norm_of_nonneg (div_pos hρ'0 hρ_pos).le]
        have := (div_le_one hρ_pos).mpr hρ'le; nlinarith [hv, norm_nonneg v]
      have htn_in : tubeNeck4D 1 L wScale (neckArg ρ' z) ∈ U_tube := by
        rw [hna_z]; exact hTube_in _ (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hun, hq_hi])
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hun, hq_lo])
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hvr)
      have hbox := hBox_bounds (neckArg ρ' z)
        (by rw [hna_z, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hun, hq_hi])
        (by rw [hna_z, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hun, hq_lo])
        (by rw [hna_z, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hvr)
      have htn_outer_ev : (fun x : Euc4 => tubeNeck4D 1 L wScale x) =ᶠ[𝓝 (neckArg ρ' z)]
          (fun x : Euc4 => euc2ProdToEuc4 ((euc4ToEuc2Prod x).1, ρ • (euc4ToEuc2Prod x).2)) := by
        have hVo : IsOpen {x : Euc4 | 7 / 8 < ‖(euc4ToEuc2Prod x).1‖} :=
          isOpen_lt continuous_const euc4FstCLM.continuous.norm
        filter_upwards [hVo.mem_nhds (by
          change 7 / 8 < ‖(euc4ToEuc2Prod (neckArg ρ' z)).1‖
          rw [hna_z, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hun, hq_hi])]
          with x hx
        have := tubeNeck4D_outer_collar hw_eq_ρ (u := (euc4ToEuc2Prod x).1) (v := (euc4ToEuc2Prod x).2)
          (le_of_lt hx)
        rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at this
      let linOut : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (ρ • euc4SndCLM))
      have hlin_bij : Function.Bijective linOut := by
        have hinj : Function.Injective linOut := by
          intro a b hab
          have hp := congrArg euc4ToEuc2Prod hab
          change euc4ToEuc2Prod (euc2ProdToEuc4 (euc4FstCLM a, ρ • euc4SndCLM a)) =
            euc4ToEuc2Prod (euc2ProdToEuc4 (euc4FstCLM b, ρ • euc4SndCLM b)) at hp
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hp
          have h2 : (euc4ToEuc2Prod a).2 = (euc4ToEuc2Prod b).2 :=
            smul_right_injective (Euc 2) hρ_pos.ne' hp.2
          rw [← euc2ProdToEuc4_euc4ToEuc2Prod a, ← euc2ProdToEuc4_euc4ToEuc2Prod b, Prod.ext hp.1 h2]
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      have htn_bij : Function.Bijective (fderiv ℝ (tubeNeck4D 1 L wScale) (neckArg ρ' z)) := by
        have : fderiv ℝ (tubeNeck4D 1 L wScale) (neckArg ρ' z) = linOut := by
          rw [htn_outer_ev.fderiv_eq]; exact linOut.fderiv
        rw [this]; exact hlin_bij
      have hna_cd : ContDiffAt ℝ ∞ (neckArg ρ') z :=
        euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
          (((contDiffAt_swarmNeckU b_q (show (euc4ToEuc2Prod (torusChordInv z)).1 ≠ 0 from
              norm_pos_iff.mp (by linarith [hzn.2.1]))).comp z
            (euc4FstCLM.contDiff.contDiffAt.comp z
              (contDiffOn_torusChordInv.contDiffAt (isOpen_torusChordOpenDom.mem_nhds hzn.1)))).prodMk
            ((contDiff_id.const_smul (ρ' / ρ)).contDiffAt.comp z
              (euc4SndCLM.contDiff.contDiffAt.comp z
                (contDiffOn_torusChordInv.contDiffAt (isOpen_torusChordOpenDom.mem_nhds hzn.1)))))
      have htn_cd : ContDiffAt ℝ ∞ (tubeNeck4D 1 L wScale) (neckArg ρ' z) :=
        (tubeNeck4D_contDiffOn 1 L wScale).contDiffAt
          ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds
            (show (euc4ToEuc2Prod (neckArg ρ' z)).1 ≠ 0 from
              norm_pos_iff.mp (by rw [hna_z, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hun, hq_hi])))
      have hφ_cd_at := hφeuc_cd.contDiffAt (hUtube_open.mem_nhds htn_in)
      have hcomp_bij : Function.Bijective
          (fderiv ℝ (fun x => φ_euc (tubeNeck4D 1 L wScale (neckArg ρ' x))) z) := by
        rw [show (fun x => φ_euc (tubeNeck4D 1 L wScale (neckArg ρ' x))) =
            φ_euc ∘ (tubeNeck4D 1 L wScale ∘ neckArg ρ') from rfl,
          fderiv_comp z (hφ_cd_at.differentiableAt (by simp))
            ((htn_cd.comp z hna_cd).differentiableAt (by simp)),
          fderiv_comp z (htn_cd.differentiableAt (by simp)) (hna_cd.differentiableAt (by simp))]
        exact (hφeuc_bij _ htn_in).comp (htn_bij.comp (hna_bij hρ'0 z hzn))
      exact comp_bij_fderiv_mfld hUΨ_open hΨ_cd hΨ_bij
        (hφ_cd_at.comp z (htn_cd.comp z hna_cd))
        (hbox_sub ⟨hbox.2.1, hbox.2.2.1, hbox.2.2.2⟩) hcomp_bij
    hstart_local_disj := by
      intro ρ' hρ'0 hρ'le z hz ⟨hcd, hq_gt, hq_le⟩ u_s w_s hus1 hus2 hws hEq
      rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, _, rfl⟩
      have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
      obtain ⟨_, _, k3, _⟩ := torusThickInv_leftInverse_open
        (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans hv).trans_lt (by norm_num))
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans hv).trans_lt (by norm_num))
      set p := torusThickMap θ.1 φ.1 v.1
      have hve : (euc4ToEuc2Prod (torusChordInv p)).2 = v.1 := by
        unfold torusChordInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4, k3]
      have hpn : p ∈ U_neck := ⟨hcd, by linarith, by linarith, by rw [hve]; linarith⟩
      rw [hTm_neck hρ'0 hρ'le p hpn] at hEq
      set u := swarmNeckU b_q (euc4ToEuc2Prod (torusChordInv p)).1
      have hun := norm_swarmNeckU b_q (q := (euc4ToEuc2Prod (torusChordInv p)).1)
        (by linarith [hq_gt]) (by linarith [hq_le])
      set w := (ρ' / ρ) • v.1
      have hwn : ‖w‖ ≤ 1 := by
        dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg (div_pos hρ'0 hρ_pos).le]
        have hrat := (div_le_one hρ_pos).mpr hρ'le
        nlinarith [hrat, div_pos hρ'0 hρ_pos, norm_nonneg v.1, hv]
      have hbox := hBox_bounds (euc2ProdToEuc4 (u, w))
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hun, hq_le])
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hun, hq_gt])
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
      have hmb_s : euc2ProdToEuc4 (u_s, w_s) ∈ Metric.ball (0 : Euc4) r_H := by
        rw [mem_ball_zero_iff]
        have hsq := glue_norm_euc2ProdToEuc4_le u_s w_s
        linarith [hus2, hws, hρ'le, hρ_rH4]
      dsimp only [fNeck, neckArg] at hEq
      rw [hve, ← (hHs_lift _ hmb_s).2] at hEq
      have hEuc := hΨ_inj (hbox_sub ⟨hbox.2.1, hbox.2.2.1, hbox.2.2.2⟩) (hHs_lift _ hmb_s).1 hEq
      exact hStart_disj u w u_s w_s (by linarith [hun, hq_le]) (by linarith [hun, hq_gt]) hwn
        hus1 hus2 (hws.trans hρ'le) hEuc
    hbasisA_eq := by
      intro ρ' _ _ p
      obtain ⟨hdom, hgt⟩ := torusBasisA_dist_sq_gt_half p
      have hfull : torusBasisAMap p ∈ swarmFullThickTorus4D := by
        unfold torusBasisAMap
        refine ⟨_, _, _, mem_sphere_zero_iff_norm.mp p.2, ?_, ?_, rfl⟩
        · rw [norm_rotAngle2D]; unfold torusAntiE0; simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        · rw [norm_rotAngle2D, norm_torusBaseE0]
      exact hTm_ext (torusBasisAMap p) ⟨⟨hdom, hT_dom sgnV1 hfull⟩,
        by change (7 / 16 : ℝ) ^ 2 < _; linarith⟩
    hbasisB_eq := by
      intro ρ' _ _ p
      obtain ⟨hdom, hgt⟩ := torusBasisB_dist_sq_gt_half p
      have hfull : torusBasisBMap p ∈ swarmFullThickTorus4D := by
        unfold torusBasisBMap
        refine ⟨_, _, _, ?_, mem_sphere_zero_iff_norm.mp p.2, ?_, rfl⟩
        · rw [norm_rotAngle2D]; unfold torusAntiE0; simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        · rw [norm_rotAngle2D]; unfold torusAntiE0; simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      exact hTm_ext (torusBasisBMap p) ⟨⟨hdom, hT_dom sgnV1 hfull⟩,
        by change (7 / 16 : ℝ) ^ 2 < _; linarith⟩
  }
  let Gext : V0GluedNeckFamilyExt Ψ F_start T_end T_open L R_cap ε_cap r_H := {
    toBase := Gbase
    htor_ext_open_and_eq := by
      intro ρ' hρ'0 hρ'le z hz hgt
      have hze : z ∈ U_ext := ⟨hz, hgt⟩
      refine ⟨hMem_openDom hρ'0 hρ'le (Or.inr hze) ?_, hTm_ext z hze⟩
      have hev : chartAt Euc4 (torusMap ρ' z) ∘ torusMap ρ' =ᶠ[𝓝 z]
          chartAt Euc4 (T_end sgnV1 z) ∘ T_end sgnV1 := by
        rw [hTm_ext z hze]
        filter_upwards [hUext_open.mem_nhds hze] with y hy
        exact congrArg _ (hTm_ext y hy)
      rw [hev.fderiv_eq]
      exact hT_bij sgnV1 z hz.2
    himg_split_516 := by
      intro ρ' hρ'0 hρ'le z hz
      refine ⟨fun h1 => ?_, fun h1 => ?_⟩
      · change torusMap ρ' z ∈ K_neck
        dsimp only [torusMap]; rw [ite_eq_left h1]
        obtain ⟨hqlo, hvle⟩ := glue_modelPunc_chord_bounds hz h1.1
        have hun := norm_swarmNeckU b_q (q := (euc4ToEuc2Prod (torusChordInv z)).1)
          (by linarith [hqlo]) (by linarith [h1.2])
        refine ⟨neckArg ρ' z, ?_, rfl⟩
        dsimp only [K_neck_euc, neckArg]; rw [mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
        refine ⟨by linarith [hun, h1.2], by linarith [hun, hqlo], ?_⟩
        rw [norm_smul, Real.norm_of_nonneg (div_pos hρ'0 hρ_pos).le]
        have hrat := (div_le_one hρ_pos).mpr hρ'le
        nlinarith [hrat, div_pos hρ'0 hρ_pos, norm_nonneg (euc4ToEuc2Prod (torusChordInv z)).2, hvle]
      · obtain ⟨w, hw, hEq, _, _, _, _⟩ := hTorRep_props hρ'0 hρ'le z hz h1
        exact ⟨w, hw, hEq.symm⟩
  }
  refine ⟨{
    toExt := Gext
    hneck_outer_half_in_Ohalf := by
      intro ρ' hρ'0 hρ'le θ φ v hθ hφ hv hq_lo_sq hq_hi_sq
      have hv0 : |v 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans hv).trans_lt (by norm_num)
      have hv1 : |v 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans hv).trans_lt (by norm_num)
      obtain ⟨k1, k2, k3, hdom⟩ := torusThickInv_leftInverse_open hθ hφ hv0 hv1
      set p := torusThickMap θ φ v
      have hcd : p ∈ torusChordOpenDom :=
        mem_torusChordOpenDom_of_dist_sq_lt_one hdom (by rw [k1, k2]; linarith)
      have hqsq : ‖(euc4ToEuc2Prod (torusChordInv p)).1‖ ^ 2 =
          ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
        rw [torusChordInv_fst_norm_sq hcd, k1, k2]
      have hq_lo : 1 / 4 ≤ ‖(euc4ToEuc2Prod (torusChordInv p)).1‖ := by
        nlinarith [hqsq, hq_lo_sq, norm_nonneg (euc4ToEuc2Prod (torusChordInv p)).1]
      have hq_hi : ‖(euc4ToEuc2Prod (torusChordInv p)).1‖ ≤ 9 / 32 := by
        nlinarith [hqsq, hq_hi_sq, norm_nonneg (euc4ToEuc2Prod (torusChordInv p)).1]
      have hve : (euc4ToEuc2Prod (torusChordInv p)).2 = v := by
        unfold torusChordInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4, k3]
      have hpn : p ∈ U_neck := ⟨hcd, by linarith, by linarith, by rw [hve]; linarith⟩
      change torusMap ρ' p ∈ Ψ '' O_half
      rw [hTm_neck hρ'0 hρ'le p hpn]
      have hun := norm_swarmNeckU b_q (q := (euc4ToEuc2Prod (torusChordInv p)).1)
        (by linarith) (by linarith)
      have hna_fst : ‖(euc4ToEuc2Prod (neckArg ρ' p)).1‖ =
          3 - 8 * ‖(euc4ToEuc2Prod (torusChordInv p)).1‖ := by
        dsimp only [neckArg]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hun
      have hna_snd : ‖(euc4ToEuc2Prod (neckArg ρ' p)).2‖ ≤ 9 / 8 := by
        dsimp only [neckArg]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hve, norm_smul,
          Real.norm_of_nonneg (div_pos hρ'0 hρ_pos).le]
        have hrat := (div_le_one hρ_pos).mpr hρ'le
        nlinarith [hrat, div_pos hρ'0 hρ_pos, norm_nonneg v, hv]
      exact ⟨φ_euc (tubeNeck4D 1 L wScale (neckArg ρ' p)),
        hHalf_open (neckArg ρ' p) (by linarith [hna_fst, hq_hi]) (by linarith [hna_fst, hq_lo]) hna_snd, rfl⟩
    hneck_inner_half_s0_ge := by
      intro ρ' hρ'0 hρ'le z hz hcd hq_lo hq_hi
      obtain ⟨_, hvle⟩ := glue_modelPunc_chord_bounds hz hcd
      have hzn : z ∈ U_neck := ⟨hcd, by linarith, by linarith, by linarith⟩
      change torusMap ρ' z ∈ _
      rw [hTm_neck hρ'0 hρ'le z hzn]
      have hun := norm_swarmNeckU b_q (q := (euc4ToEuc2Prod (torusChordInv z)).1)
        (by linarith) (by linarith)
      have hna_fst : ‖(euc4ToEuc2Prod (neckArg ρ' z)).1‖ =
          3 - 8 * ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ := by
        dsimp only [neckArg]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hun
      have hna_snd : ‖(euc4ToEuc2Prod (neckArg ρ' z)).2‖ ≤ 9 / 8 := by
        dsimp only [neckArg]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
          Real.norm_of_nonneg (div_pos hρ'0 hρ_pos).le]
        have hrat := (div_le_one hρ_pos).mpr hρ'le
        nlinarith [hrat, div_pos hρ'0 hρ_pos, norm_nonneg (euc4ToEuc2Prod (torusChordInv z)).2, hvle]
      have hna_ann : neckArg ρ' z ∈ K_ann :=
        ⟨by linarith [hna_fst, hq_hi], by linarith [hna_fst, hq_lo], hna_snd⟩
      have hb := hBox_bounds (neckArg ρ' z) hna_ann.1 hna_ann.2.1 hna_ann.2.2
      have hm := (hMono_s0 (neckArg ρ' z) hna_ann.1 hna_ann.2.1 hna_ann.2.2).2 (by linarith [hna_fst, hq_lo])
      exact ⟨φ_euc (tubeNeck4D 1 L wScale (neckArg ρ' z)),
        ⟨hmin_le hna_ann, hb.2.1, hm, hb.2.2.1.2, hb.2.2.2⟩, rfl⟩
  }, hr_smax.trans (min_le_left _ _), hρ_le_in.trans (min_le_left _ _)⟩

#print axioms s24c_06c5c_exists_glued_neck_torus_chart_4d_mono

end Poincare4DModern.Core
