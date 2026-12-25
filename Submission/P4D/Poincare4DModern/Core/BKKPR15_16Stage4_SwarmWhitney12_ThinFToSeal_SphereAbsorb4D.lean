import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney07B_PipeTubingEngine4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 12 — Step 3B: Orientation-Absorbing Sphere Matcher (Exposing `flip_b` Core Formula)

Re-exports `07B`'s `swarmW07_sphere_absorb_and_match_all_w` as `swarmW12_sphere_absorb_and_match_all_w`
with the literal orthogonal-reflection core formula `g_m.core y = g.core (swarmW12SphereFlipCLM u_g flip_b y)`
exposed (leaving `07B` untouched).

Also adds `swarmW12SphereFlipCLM_minus` and the global homeomorphism `swarmW12SphereFlipHomeo`.
All results use only standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section SphereAbsorb

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma swarmW12p_sphereLocalParam4D_coord (x : SphereS2) :
    sphereLocalParam4D x (sphereLocalCoord4D x) = x.1 := by
  have hnorm1 : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp x.2
    have hsq : ‖(x : Euc 3)‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  unfold sphereLocalParam4D sphereLocalCoord4D
  split_ifs with hx2
  · have hpos : 0 < 1 + x.1 2 := by linarith
    have hden_eq : 1 + (x.1 0 / (1 + x.1 2)) ^ 2 + (x.1 1 / (1 + x.1 2)) ^ 2 =
        2 / (1 + x.1 2) := by
      field_simp [hpos.ne']; nlinarith
    ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom]
    · rw [hden_eq]; field_simp [hpos.ne']
    · rw [hden_eq]; field_simp [hpos.ne']
    · rw [hden_eq]; field_simp [hpos.ne']; nlinarith
  · have hx2_neg : x.1 2 < 0 := not_le.mp hx2
    have hpos : 0 < 1 - x.1 2 := by linarith
    have hden_eq : 1 + (x.1 0 / (1 - x.1 2)) ^ 2 + (x.1 1 / (1 - x.1 2)) ^ 2 =
        2 / (1 - x.1 2) := by
      field_simp [hpos.ne']; nlinarith
    ext i; fin_cases i <;> simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom]
    · rw [hden_eq]; field_simp [hpos.ne']
    · rw [hden_eq]; field_simp [hpos.ne']
    · rw [hden_eq]; field_simp [hpos.ne']; nlinarith

private def swarmW12pSphereCoordOf (s : SphereS2) (w : Euc 3) : Euc 2 :=
  if 0 ≤ s.1 2 then WithLp.toLp 2 ![w 0 / (1 + w 2), w 1 / (1 + w 2)]
  else WithLp.toLp 2 ![w 0 / (1 - w 2), -(w 1 / (1 - w 2))]

private lemma swarmW12pSphereCoordOf_contDiffAt (s w₀ : SphereS2)
    (hw₀ : if 0 ≤ s.1 2 then -1 < w₀.1 2 else w₀.1 2 < 1) :
    ContDiffAt ℝ ∞ (swarmW12pSphereCoordOf s) w₀.1 := by
  unfold swarmW12pSphereCoordOf
  split_ifs with hs
  · simp only [hs, ↓reduceIte] at hw₀
    have hden : (1 : ℝ) + w₀.1 2 ≠ 0 := by linarith
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.div
        (contDiffAt_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hden
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.div
        (contDiffAt_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hden
  · simp only [hs, ↓reduceIte] at hw₀
    have hden : (1 : ℝ) - w₀.1 2 ≠ 0 := by linarith
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.div
        (contDiffAt_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hden
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.div
        (contDiffAt_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hden).neg

private lemma swarmW12pSphereCoordOf_param (s w : SphereS2)
    (hw : if 0 ≤ s.1 2 then -1 < w.1 2 else w.1 2 < 1) :
    sphereLocalParam4D s (swarmW12pSphereCoordOf s w.1) = w.1 := by
  have hwsq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq w.1
    rw [mem_sphere_zero_iff_norm.mp w.2, one_pow, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  unfold sphereLocalParam4D swarmW12pSphereCoordOf
  split_ifs with hs
  · simp only [hs, ↓reduceIte] at hw
    have hd : 1 + w.1 2 ≠ 0 := by linarith
    have hst : stereoDenom (WithLp.toLp 2 ![w.1 0 / (1 + w.1 2), w.1 1 / (1 + w.1 2)]) = 2 / (1 + w.1 2) := by
      unfold stereoDenom; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hd]; linear_combination hwsq
    ext i; fin_cases i
    · change (2 * (w.1 0 / (1 + w.1 2))) / stereoDenom _ = w.1 0
      rw [hst]; field_simp [hd]
    · change (2 * (w.1 1 / (1 + w.1 2))) / stereoDenom _ = w.1 1
      rw [hst]; field_simp [hd]
    · change (1 - (w.1 0 / (1 + w.1 2)) ^ 2 - (w.1 1 / (1 + w.1 2)) ^ 2) / stereoDenom _ = w.1 2
      rw [hst]; field_simp [hd]; linear_combination -hwsq
  · simp only [hs, ↓reduceIte] at hw
    have hd : 1 - w.1 2 ≠ 0 := by linarith
    let b : Euc 2 := WithLp.toLp 2 ![w.1 0 / (1 - w.1 2), w.1 1 / (1 - w.1 2)]
    have hb_eq : (WithLp.toLp 2 ![(WithLp.toLp 2 ![w.1 0 / (1 - w.1 2), -(w.1 1 / (1 - w.1 2))] : Euc 2) 0,
        -(WithLp.toLp 2 ![w.1 0 / (1 - w.1 2), -(w.1 1 / (1 - w.1 2))] : Euc 2) 1] : Euc 2) = b := by
      ext i; fin_cases i <;> simp [b]
    have hst : stereoDenom b = 2 / (1 - w.1 2) := by
      unfold stereoDenom b; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hd]; linear_combination hwsq
    change sphereS2HemisphereMinus _ = w.1
    rw [hb_eq]
    ext i; fin_cases i
    · change (2 * (w.1 0 / (1 - w.1 2))) / stereoDenom b = w.1 0
      rw [hst]; field_simp [hd]
    · change (2 * (w.1 1 / (1 - w.1 2))) / stereoDenom b = w.1 1
      rw [hst]; field_simp [hd]
    · change ((w.1 0 / (1 - w.1 2)) ^ 2 + (w.1 1 / (1 - w.1 2)) ^ 2 - 1) / stereoDenom b = w.1 2
      rw [hst]; field_simp [hd]; linear_combination hwsq

private lemma swarmW12pSphereCoordOf_left_inv (s : SphereS2) (a : Euc 2) :
    swarmW12pSphereCoordOf s (sphereLocalParam4D s a) = a := by
  have hst : 0 < stereoDenom a := by unfold stereoDenom; linarith [sq_nonneg (a 0), sq_nonneg (a 1)]
  unfold sphereLocalParam4D swarmW12pSphereCoordOf
  split_ifs with hs
  · ext i; fin_cases i
    · simp [sphereS2HemispherePlus, stereoDenom]; field_simp [hst.ne']; ring
    · simp [sphereS2HemispherePlus, stereoDenom]; field_simp [hst.ne']; ring
  · ext i; fin_cases i
    · simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom]; field_simp [hst.ne']; ring
    · simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom]; field_simp [hst.ne']; ring

private lemma swarmW12p_sphereLocalParam4D_contDiff (s : SphereS2) :
    ContDiff ℝ ∞ (sphereLocalParam4D s) := by
  unfold sphereLocalParam4D
  by_cases hs : 0 ≤ s.1 2
  · simpa [hs] using contDiff_sphereS2HemispherePlus
  · simp only [hs, ↓reduceIte]; exact contDiff_sphereS2HemisphereMinusOriented

private lemma swarmW12p_sphereLocalParam4D_mem_S2 (s : SphereS2) (a : Euc 2) :
    sphereLocalParam4D s a ∈ SphereS2 := by
  unfold sphereLocalParam4D
  split_ifs
  · exact sphereS2HemispherePlus_mem_sphere a
  · exact sphereS2HemisphereMinusOriented_mem_sphere a


def swarmW12SphereFlipCLM (u₀ : SphereS2) (flip_b : Bool) : Euc 3 →L[ℝ] Euc 3 :=
  if !flip_b then ContinuousLinearMap.id ℝ (Euc 3)
  else
    let R : Euc 3 →L[ℝ] Euc 3 :=
      if u₀.1 = northPoleS2.1 then ContinuousLinearMap.id ℝ (Euc 3)
      else
        let w : Euc 3 := u₀.1 - northPoleS2.1
        ContinuousLinearMap.id ℝ (Euc 3) - ((2 / ‖w‖ ^ 2) • innerSL ℝ w).smulRight w
    let F : Euc 3 →L[ℝ] Euc 3 :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 3 =>
          match i with
          | ⟨0, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
          | ⟨1, _⟩ => -(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))
          | ⟨2, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))
    R.comp (F.comp R)

lemma swarmW12SphereFlipCLM_apply_true (u₀ : SphereS2) (v : Euc 3) :
    swarmW12SphereFlipCLM u₀ true v =
      sphereReflectTo u₀ (WithLp.toLp 2 ![(sphereReflectTo u₀ v) 0, -(sphereReflectTo u₀ v) 1, (sphereReflectTo u₀ v) 2]) := by
  have hR_eq : ∀ x : Euc 3,
      (if u₀.1 = northPoleS2.1 then ContinuousLinearMap.id ℝ (Euc 3)
       else ContinuousLinearMap.id ℝ (Euc 3) -
         ((2 / ‖u₀.1 - northPoleS2.1‖ ^ 2) • innerSL ℝ (u₀.1 - northPoleS2.1)).smulRight (u₀.1 - northPoleS2.1)) x =
      sphereReflectTo u₀ x := fun x => by
    unfold sphereReflectTo
    split_ifs with h
    · rfl
    · simp only [sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply]
      congr 1; rw [real_inner_comm]; ring_nf
  unfold swarmW12SphereFlipCLM
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ContinuousLinearMap.comp_apply]
  rw [hR_eq, hR_eq]
  congr 1
  ext i; fin_cases i <;> rfl

lemma swarmW12SphereFlipCLM_norm (u₀ : SphereS2) (flip_b : Bool) (v : Euc 3) :
    ‖swarmW12SphereFlipCLM u₀ flip_b v‖ = ‖v‖ := by
  cases flip_b
  · simp [swarmW12SphereFlipCLM]
  · rw [swarmW12SphereFlipCLM_apply_true, sphereReflectTo_norm]
    have hsq : ‖(WithLp.toLp 2 ![(sphereReflectTo u₀ v) 0, -(sphereReflectTo u₀ v) 1,
        (sphereReflectTo u₀ v) 2] : Euc 3)‖ ^ 2 = ‖sphereReflectTo u₀ v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
    have hEq : ‖(WithLp.toLp 2 ![(sphereReflectTo u₀ v) 0, -(sphereReflectTo u₀ v) 1,
        (sphereReflectTo u₀ v) 2] : Euc 3)‖ = ‖sphereReflectTo u₀ v‖ := by
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(sphereReflectTo u₀ v) 0, -(sphereReflectTo u₀ v) 1,
        (sphereReflectTo u₀ v) 2] : Euc 3), norm_nonneg (sphereReflectTo u₀ v)]
    rw [hEq, sphereReflectTo_norm]

lemma swarmW12SphereFlipCLM_involutive (u₀ : SphereS2) (flip_b : Bool) (v : Euc 3) :
    swarmW12SphereFlipCLM u₀ flip_b (swarmW12SphereFlipCLM u₀ flip_b v) = v := by
  cases flip_b
  · simp [swarmW12SphereFlipCLM]
  · rw [swarmW12SphereFlipCLM_apply_true, swarmW12SphereFlipCLM_apply_true, sphereReflectTo_involutive]
    have h1 : (WithLp.toLp 2 ![(WithLp.toLp 2 ![(sphereReflectTo u₀ v) 0, -(sphereReflectTo u₀ v) 1,
        (sphereReflectTo u₀ v) 2] : Euc 3) 0,
      -(WithLp.toLp 2 ![(sphereReflectTo u₀ v) 0, -(sphereReflectTo u₀ v) 1, (sphereReflectTo u₀ v) 2] : Euc 3) 1,
      (WithLp.toLp 2 ![(sphereReflectTo u₀ v) 0, -(sphereReflectTo u₀ v) 1, (sphereReflectTo u₀ v) 2] : Euc 3) 2] : Euc 3) =
      sphereReflectTo u₀ v := by ext i; fin_cases i <;> simp
    rw [h1, sphereReflectTo_involutive]

lemma swarmW12SphereFlipCLM_plus (u₀ : SphereS2) (flip_b : Bool) (q : Euc 2) :
    swarmW12SphereFlipCLM u₀ flip_b (sphereReflectTo u₀ (sphereS2HemispherePlus q)) =
      sphereReflectTo u₀ (sphereS2HemispherePlus (flipEuc2 flip_b q)) := by
  cases flip_b
  · simp [swarmW12SphereFlipCLM, flipEuc2]
  · rw [swarmW12SphereFlipCLM_apply_true, sphereReflectTo_involutive]
    congr 1
    ext i; fin_cases i
    · simp [sphereS2HemispherePlus, stereoDenom, flipEuc2]
    · simp [sphereS2HemispherePlus, stereoDenom, flipEuc2]; ring
    · simp [sphereS2HemispherePlus, stereoDenom, flipEuc2]

lemma swarmW12SphereFlipCLM_fix_pole (u₀ : SphereS2) (flip_b : Bool) :
    swarmW12SphereFlipCLM u₀ flip_b u₀.1 = u₀.1 := by
  have hnp : sphereS2HemispherePlus (0 : Euc 2) = northPoleS2.1 := by
    ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
  have h := swarmW12SphereFlipCLM_plus u₀ flip_b 0
  rwa [flipEuc2_zero, hnp, sphereReflectTo_northPole] at h

private lemma swarmW12p_sphereS2HemisphereMinus_inj :
    Function.Injective sphereS2HemisphereMinus := by
  have hinv : ∀ a : Euc 2, WithLp.toLp 2 ![sphereS2HemisphereMinus a 0 / (1 - sphereS2HemisphereMinus a 2),
      sphereS2HemisphereMinus a 1 / (1 - sphereS2HemisphereMinus a 2)] = a := fun a => by
    have hden : 0 < stereoDenom a := by unfold stereoDenom; linarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    have h1m : 1 - sphereS2HemisphereMinus a 2 = 2 / stereoDenom a := by
      change 1 - (a 0 ^ 2 + a 1 ^ 2 - 1) / stereoDenom a = 2 / stereoDenom a
      rw [one_sub_div hden.ne']; congr 1; unfold stereoDenom; ring
    ext i; fin_cases i
    · change sphereS2HemisphereMinus a 0 / (1 - sphereS2HemisphereMinus a 2) = a 0
      rw [h1m]; change (2 * a 0 / stereoDenom a) / (2 / stereoDenom a) = a 0
      field_simp [hden.ne']
    · change sphereS2HemisphereMinus a 1 / (1 - sphereS2HemisphereMinus a 2) = a 1
      rw [h1m]; change (2 * a 1 / stereoDenom a) / (2 / stereoDenom a) = a 1
      field_simp [hden.ne']
  intro a b hab
  rw [← hinv a, ← hinv b, hab]

private lemma swarmW12p_flip_continuous : Continuous swarmW04CFlip := by
  have hEq : swarmW04CFlip = (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ fun w : Euc 2 => ![-w 0, w 1] := rfl
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.neg
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous

private lemma swarmW12p_flip_involutive : Function.Involutive swarmW04CFlip := fun w => by
  ext i; fin_cases i <;> simp [swarmW04CFlip]

private def swarmW12pDualPsi1 (u_g : SphereS2) (c : ℝ) (a : ClosedD2) : SphereS2 :=
  ⟨sphereReflectTo u_g (sphereS2HemisphereMinus (c • (a : Euc 2))),
    sphereReflectTo_mem_sphere u_g (sphereS2HemisphereMinus_mem_sphere _)⟩

private lemma swarmW12pDualPsi1_continuous (u_g : SphereS2) (c : ℝ) :
    Continuous (swarmW12pDualPsi1 u_g c) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous (fun a : ClosedD2 => c • (a : Euc 2)) := continuous_subtype_val.const_smul c
  have h2 : Continuous (fun a : ClosedD2 => sphereS2HemisphereMinus (c • (a : Euc 2))) :=
    contDiff_sphereS2HemisphereMinus.continuous.comp h1
  exact (contDiff_sphereReflectTo u_g).continuous.comp h2

private lemma swarmW12pDualPsi1_injective (u_g : SphereS2) {c : ℝ} (hc : c ≠ 0) :
    Function.Injective (swarmW12pDualPsi1 u_g c) := fun a₁ a₂ h => by
  have h1 := congrArg (fun q : SphereS2 => sphereReflectTo u_g q.1) h
  dsimp only [swarmW12pDualPsi1] at h1
  rw [sphereReflectTo_involutive, sphereReflectTo_involutive] at h1
  exact Subtype.ext (smul_right_injective (Euc 2) hc (swarmW12p_sphereS2HemisphereMinus_inj h1))

private def swarmW12pDualPsi2 (w : ClosedD2) : ClosedD2 :=
  ⟨swarmW04CFlip w.1, by rw [mem_closedBall_zero_iff, swarmW04C_norm_flip]; exact mem_closedBall_zero_iff.mp w.2⟩

private lemma swarmW12pDualPsi2_continuous : Continuous swarmW12pDualPsi2 :=
  (swarmW12p_flip_continuous.comp continuous_subtype_val).subtype_mk _

private lemma swarmW12pDualPsi2_injective : Function.Injective swarmW12pDualPsi2 := fun _ _ h =>
  Subtype.ext (swarmW12p_flip_involutive.injective (congrArg Subtype.val h))

private lemma swarmW12p_dual_loc_inj_of_sphere
    {K : Set M} (g_m : CInfFramedSphere M K) (u_g : SphereS2) {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀) :
    ∀ (u v : ClosedD2), ∃ U ∈ 𝓝 (u, v), Set.InjOn
      (fun p : ClosedD2 × ClosedD2 =>
        g_m.extMap (sphereReflectTo u_g (sphereS2HemisphereMinus ((2 * (ρ₀ / 4))⁻¹ • (p.1 : Euc 2))),
          WithLp.toLp 2 ![-(p.2 : Euc 2) 0, (p.2 : Euc 2) 1])) U := by
  intro u v
  let c : ℝ := (2 * (ρ₀ / 4))⁻¹
  have hc : c ≠ 0 := inv_ne_zero (by positivity)
  let ψ_map : ClosedD2 × ClosedD2 → SphereS2 × ClosedD2 :=
    Prod.map (swarmW12pDualPsi1 u_g c) swarmW12pDualPsi2
  have hψ_cont : Continuous ψ_map :=
    (swarmW12pDualPsi1_continuous u_g c).prodMap swarmW12pDualPsi2_continuous
  have hψ_inj : Function.Injective ψ_map :=
    (swarmW12pDualPsi1_injective u_g hc).prodMap swarmW12pDualPsi2_injective
  obtain ⟨U, hU, hUinj⟩ := g_m.locally_injective (ψ_map (u, v))
  refine ⟨ψ_map ⁻¹' U, hψ_cont.continuousAt.preimage_mem_nhds hU, fun p₁ hp₁ p₂ hp₂ hEq => ?_⟩
  have hEq' : g_m.framing (ψ_map p₁) = g_m.framing (ψ_map p₂) := by
    rw [← g_m.extMap_eq (ψ_map p₁).1 (ψ_map p₁).2, ← g_m.extMap_eq (ψ_map p₂).1 (ψ_map p₂).2]
    exact hEq
  exact hψ_inj (hUinj hp₁ hp₂ hEq')

set_option maxHeartbeats 600000 in
/-- **Orientation Absorption + Radial Normalization + All-`w` Sphere Matching Glue**:
Given `g_al : CInfFramedSphere M K` (`hg_bij`) matching `pipeChart` with arbitrary `flip_b, ε_g`
for `‖q‖ ≤ (6/5) * ρ₀`, `‖w'‖ ^ 2 ≤ 2`, constructs `g_m : CInfFramedSphere M K` with:
- `Set.range g_m.core = Set.range g_al.core` and `Set.range g_m.framing = Set.range g_al.framing`,
- `g_m.framing (y, v) = g_al.framing (⟨R_flip y, ...⟩, ⟨S_eps v, ...⟩)` (fixing `u_g`!),
- full `g_m_bij`,
- LITERAL unbounded-`w` `match_dual` with `flip_b = false` and `ε_g = 1` (`latR = ρ₀ / 4`),
- AND `dual_loc_inj` for `SmoothPipeTubingData`! -/
theorem swarmW12_sphere_absorb_and_match_all_w
    {K : Set M} (g : CInfFramedSphere M K)
    (hg_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (y, v)) ∘ sphereLocalFramedMap4D g y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    (pipeChart : SmoothChart4D M K)
    (hpipe_tgt : pipeChart.e.target = Set.univ)
    (hpipe_ctr : pipeChart.center = 0) (hpipe_sc : pipeChart.scale = 1)
    (u_g : SphereS2) (flip_b : Bool) (ε_g : ℝ) (hε_g : ε_g = 1 ∨ ε_g = -1)
    {ρ₀ η : ℝ} (hρ₀_pos : 0 < ρ₀) (hρ₀_le_half : ρ₀ ≤ 1 / 2)
    (hmatch_bd : ∀ q w' : Euc 2, ‖q‖ < (6 / 5 : ℝ) * ρ₀ → ‖w'‖ ^ 2 ≤ 2 →
      g.extMap (sphereReflectTo u_g (sphereS2HemispherePlus (flipEuc2 flip_b q)), w') =
        pipeChart.scaledEmbed (euc2ProdToEuc4 (WithLp.toLp 2 ![1 + η * w' 0, ε_g * η * w' 1], ρ₀⁻¹ • q))) :
    ∃ g_m : CInfFramedSphere M K,
      (∀ y : SphereS2, g_m.core y = g.core ⟨swarmW12SphereFlipCLM u_g flip_b y.1,
        by change _ ∈ Metric.sphere (0 : Euc 3) 1
           rw [mem_sphere_zero_iff_norm, swarmW12SphereFlipCLM_norm,
             mem_sphere_zero_iff_norm.mp y.2]⟩) ∧
      Set.range g_m.core = Set.range g.core ∧
      Set.range g_m.framing = Set.range g.framing ∧
      (∀ (y : SphereS2) (v : ClosedD2),
        ∃ (y' : SphereS2) (v' : ClosedD2),
          (y' = u_g ↔ y = u_g) ∧
          (v = ⟨0, mem_closedBall_self zero_le_one⟩ → v' = ⟨0, mem_closedBall_self zero_le_one⟩) ∧
          g_m.framing (y, v) = g.framing (y', v')) ∧
      (∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g_m.framing (y, v)) ∘ sphereLocalFramedMap4D g_m y)
          (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))) ∧
      (∀ (x₀ x w : Euc 2), 1 / 2 * ρ₀ ≤ ‖x - x₀‖ → ‖x - x₀‖ < 9 / 16 * ρ₀ →
        g_m.extMap (sphereReflectTo u_g (sphereS2HemisphereMinus ((2 * (ρ₀ / 4))⁻¹ • (ρ₀⁻¹ • (x - x₀)))),
            WithLp.toLp 2 ![-w 0, w 1]) =
          pipeChart.scaledEmbed (euc2ProdToEuc4
            (WithLp.toLp 2 ![1 - η * w 0, η * w 1],
              ((1 / (2 * ‖ρ₀⁻¹ • (x - x₀)‖ ^ 2)) : ℝ) • (ρ₀⁻¹ • (x - x₀))))) ∧
      (∀ (u v : ClosedD2), ∃ U ∈ 𝓝 (u, v), Set.InjOn
        (fun p : ClosedD2 × ClosedD2 =>
          g_m.extMap (sphereReflectTo u_g (sphereS2HemisphereMinus ((2 * (ρ₀ / 4))⁻¹ • (p.1 : Euc 2))),
            WithLp.toLp 2 ![-(p.2 : Euc 2) 0, (p.2 : Euc 2) 1])) U) := by
  let R : Euc 3 →L[ℝ] Euc 3 := swarmW12SphereFlipCLM u_g flip_b
  let S : Euc 2 →L[ℝ] Euc 2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
        | ⟨1, _⟩ => ε_g • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  have hS_apply : ∀ v : Euc 2, S v = WithLp.toLp 2 ![v 0, ε_g * v 1] := fun v => by
    ext i; fin_cases i <;> simp [S]
  have hS_norm : ∀ v : Euc 2, ‖S v‖ = ‖v‖ := fun v => by
    have hsq : ‖S v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [hS_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      rcases hε_g with rfl | rfl <;> ring
    nlinarith [norm_nonneg (S v), norm_nonneg v]
  have hS_inv : ∀ v : Euc 2, S (S v) = v := fun v => by
    rw [hS_apply, hS_apply]; ext i; fin_cases i
    · simp
    · simp; rcases hε_g with rfl | rfl <;> ring
  have hR_S2 : ∀ y : SphereS2, R y.1 ∈ SphereS2 := fun y => by
    change R y.1 ∈ Metric.sphere (0 : Euc 3) 1
    rw [mem_sphere_zero_iff_norm, swarmW12SphereFlipCLM_norm, mem_sphere_zero_iff_norm.mp y.2]
  have hS_D2 : ∀ v : ClosedD2, S v.1 ∈ ClosedD2 := fun v => by
    rw [mem_closedBall_zero_iff, hS_norm]; exact mem_closedBall_zero_iff.mp v.2
  -- Step 1: Normalized orientation-absorbed sphere `g_norm.extMap (y, v) = g.extMap (R (normProj y), S v)`
  let normProj : Euc 3 → Euc 3 := fun y =>
    if ‖y‖ ^ 2 ≤ 1 / 3 then 0 else Real.smoothTransition (4 * (‖y‖ ^ 2 - 1 / 2)) • (‖y‖⁻¹ • y)
  have hnp_cd : ContDiff ℝ ∞ normProj := by
    have hnsq : ContDiff ℝ ∞ (fun y : Euc 3 => ‖y‖ ^ 2) := by
      have hEq : (fun y : Euc 3 => ‖y‖ ^ 2) = fun y => y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
        funext y; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
      rw [hEq]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.pow 2)).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.pow 2)
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases h : ‖y‖ ^ 2 < 1 / 2
    · refine (contDiffAt_const (c := (0 : Euc 3))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt (continuous_norm.pow 2) continuous_const).mem_nhds h] with x hx
      change ‖x‖ ^ 2 < 1 / 2 at hx
      dsimp only [normProj]
      split_ifs with h1
      · rfl
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
    · push Not at h
      have hne : ∀ x : Euc 3, 1 / 3 < ‖x‖ ^ 2 → x ≠ 0 := fun x hx =>
        norm_pos_iff.mp (by nlinarith [norm_nonneg x])
      have hO : IsOpen {x : Euc 3 | 1 / 3 < ‖x‖ ^ 2} := isOpen_lt continuous_const (continuous_norm.pow 2)
      have hyO : 1 / 3 < ‖y‖ ^ 2 := by linarith
      have hf : ContDiffAt ℝ ∞ (fun x : Euc 3 => Real.smoothTransition (4 * (‖x‖ ^ 2 - 1 / 2)) • (‖x‖⁻¹ • x)) y :=
        ((Real.smoothTransition.contDiff.comp (contDiff_const.mul (hnsq.sub contDiff_const))).contDiffAt).smul
          (((contDiffAt_norm ℝ (hne y hyO)).inv (norm_pos_iff.mpr (hne y hyO)).ne').smul contDiffAt_id)
      exact hf.congr_of_eventuallyEq (Filter.eventually_of_mem (hO.mem_nhds hyO) fun x hx => by
        change 1 / 3 < ‖x‖ ^ 2 at hx
        dsimp only [normProj]; simp only [not_le.mpr hx, ↓reduceIte])
  have hnp_eq : ∀ y : Euc 3, (3 / 4 : ℝ) ≤ ‖y‖ ^ 2 → normProj y = ‖y‖⁻¹ • y := fun y hy => by
    dsimp only [normProj]
    have hst : Real.smoothTransition (4 * (‖y‖ ^ 2 - 1 / 2)) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    simp only [show ¬(‖y‖ ^ 2 ≤ 1 / 3) by linarith, ↓reduceIte, hst, one_smul]
  have hnp_S2 : ∀ y : SphereS2, normProj y.1 = y.1 := fun y => by
    have h1 : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
    rw [hnp_eq y.1 (by rw [h1]; norm_num), h1, inv_one, one_smul]
  -- Step 2: Stereographic coordinate `q_st` on the open north cap `W_cap` around `u_g`
  let u_dir : Euc 3 → Euc 3 := fun y => ‖sphereReflectTo u_g y‖⁻¹ • sphereReflectTo u_g y
  let q_st : Euc 3 → Euc 2 := fun y =>
    WithLp.toLp 2 ![(u_dir y) 0 / (1 + (u_dir y) 2), (u_dir y) 1 / (1 + (u_dir y) 2)]
  let W_north : Set (Euc 3) := {y : Euc 3 | 7 / 8 < ‖y‖ ∧ 0 < (sphereReflectTo u_g y) 2}
  have hW_north_open : IsOpen W_north :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (contDiff_sphereReflectTo u_g).continuous))
  have hudir_cd : ContDiffOn ℝ ∞ u_dir W_north := fun y hy => by
    have hnr : ‖sphereReflectTo u_g y‖ = ‖y‖ := sphereReflectTo_norm u_g y
    have hne : sphereReflectTo u_g y ≠ 0 := norm_pos_iff.mp (by rw [hnr]; linarith [hy.1])
    have h1 : ContDiffAt ℝ ∞ (fun x : Euc 3 => ‖sphereReflectTo u_g x‖⁻¹) y :=
      ((contDiffAt_norm ℝ hne).comp y (contDiff_sphereReflectTo u_g).contDiffAt).inv (norm_pos_iff.mpr hne).ne'
    exact (h1.smul (contDiff_sphereReflectTo u_g).contDiffAt).contDiffWithinAt
  have hudir_norm : ∀ y ∈ W_north, ‖u_dir y‖ = 1 := fun y hy => by
    have hpos : 0 < ‖sphereReflectTo u_g y‖ := by rw [sphereReflectTo_norm]; linarith [hy.1]
    dsimp only [u_dir]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have hudir_zpos : ∀ y ∈ W_north, 0 < (u_dir y) 2 := fun y hy => by
    have hpos : 0 < ‖sphereReflectTo u_g y‖ := by rw [sphereReflectTo_norm]; linarith [hy.1]
    change ‖sphereReflectTo u_g y‖⁻¹ * (sphereReflectTo u_g y) 2 > 0
    exact mul_pos (inv_pos.mpr hpos) hy.2
  have hqst_cd : ContDiffOn ℝ ∞ q_st W_north := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
    have hden_ne : ∀ y ∈ W_north, 1 + (u_dir y) 2 ≠ 0 := fun y hy => by linarith [hudir_zpos y hy]
    have hden_cd : ContDiffOn ℝ ∞ (fun y => 1 + (u_dir y) 2) W_north :=
      contDiffOn_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn hudir_cd)
    fin_cases i
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp_contDiffOn hudir_cd).div hden_cd hden_ne
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp_contDiffOn hudir_cd).div hden_cd hden_ne
  have hplus_qst : ∀ y ∈ W_north, sphereS2HemispherePlus (q_st y) = u_dir y := fun y hy => by
    have hu1 : (u_dir y) 0 ^ 2 + (u_dir y) 1 ^ 2 + (u_dir y) 2 ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (u_dir y)
      rw [hudir_norm y hy, one_pow, Fin.sum_univ_three] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hd : 1 + (u_dir y) 2 ≠ 0 := by linarith [hudir_zpos y hy]
    have hst : stereoDenom (q_st y) = 2 / (1 + (u_dir y) 2) := by
      unfold stereoDenom q_st
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hd]
      linear_combination hu1
    ext i; fin_cases i
    · change (2 * ((u_dir y) 0 / (1 + (u_dir y) 2))) / stereoDenom (q_st y) = (u_dir y) 0
      rw [hst]; field_simp [hd]
    · change (2 * ((u_dir y) 1 / (1 + (u_dir y) 2))) / stereoDenom (q_st y) = (u_dir y) 1
      rw [hst]; field_simp [hd]
    · change (1 - ((u_dir y) 0 / (1 + (u_dir y) 2)) ^ 2 - ((u_dir y) 1 / (1 + (u_dir y) 2)) ^ 2) / stereoDenom (q_st y) = (u_dir y) 2
      rw [hst]; field_simp [hd]; linear_combination -hu1
  have hnormProj_qst : ∀ y ∈ W_north, normProj y = sphereReflectTo u_g (sphereS2HemispherePlus (q_st y)) := fun y hy => by
    rw [hplus_qst y hy]
    have hy34 : (3 / 4 : ℝ) ≤ ‖y‖ ^ 2 := by nlinarith [hy.1]
    rw [hnp_eq y hy34]
    dsimp only [u_dir]
    rw [sphereReflectTo_smul, sphereReflectTo_involutive, sphereReflectTo_norm]
  -- Step 3: Blend `g_norm` with `pipeChart` on `U_g_open = {y ∈ W_north | ‖q_st y‖ < (6/5) * ρ₀}`!
  let U_g : Set (Euc 3) := {y : Euc 3 | 7 / 8 < ‖y‖ ∧ 0 < (sphereReflectTo u_g y) 2 ∧ ‖q_st y‖ < (6 / 5 : ℝ) * ρ₀}
  have hUg_open : IsOpen U_g := by
    have hq_cont : ContinuousOn (fun y => ‖q_st y‖) W_north := hqst_cd.continuousOn.norm
    have hEq : U_g = W_north ∩ (fun y => ‖q_st y‖) ⁻¹' Set.Iio ((6 / 5 : ℝ) * ρ₀) := by ext y; simp [U_g, W_north, and_assoc]
    rw [hEq]; exact hq_cont.isOpen_inter_preimage hW_north_open isOpen_Iio
  have hUg_sub : U_g ⊆ W_north := fun _ hy => ⟨hy.1, hy.2.1⟩
  let β_g : Euc 3 → ℝ := fun y =>
    Real.smoothTransition (10 * ((11 / 10 : ℝ) - ‖q_st y‖ ^ 2 / ρ₀ ^ 2)) *
      Real.smoothTransition (16 * (‖y‖ ^ 2 - 13 / 16))
  have hβg_cd : ContDiffOn ℝ ∞ β_g W_north := by
    have hnsq_q : ContDiffOn ℝ ∞ (fun y : Euc 3 => ‖q_st y‖ ^ 2) W_north := by
      have hEq : (fun y : Euc 3 => ‖q_st y‖ ^ 2) = fun y => (q_st y) 0 ^ 2 + (q_st y) 1 ^ 2 := by
        funext y; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      rw [hEq]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hqst_cd).pow 2).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hqst_cd).pow 2)
    have hnsq_y : ContDiff ℝ ∞ (fun y : Euc 3 => ‖y‖ ^ 2) := by
      have hEq : (fun y : Euc 3 => ‖y‖ ^ 2) = fun y => y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
        funext y; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
      rw [hEq]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.pow 2)).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.pow 2)
    exact (Real.smoothTransition.contDiff.comp_contDiffOn
      (contDiffOn_const.mul (contDiffOn_const.sub (hnsq_q.div_const _)))).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul (hnsq_y.sub contDiff_const))).contDiffOn
  have hpipe_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ pipeChart.scaledEmbed := by
    intro z
    have h1 : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ pipeChart.e.symm Set.univ := by
      rw [← hpipe_tgt]; exact contMDiffOn_symm_of_mem_maximalAtlas pipeChart.e_mem_atlas
    have hEq : pipeChart.scaledEmbed = pipeChart.e.symm := by
      funext w; change pipeChart.e.symm (pipeChart.center + pipeChart.scale • w) = _
      rw [hpipe_ctr, hpipe_sc, zero_add, one_smul]
    rw [hEq]; exact h1.contMDiffAt Filter.univ_mem
  let f_in : Euc 3 × Euc 2 → M := fun p =>
    let v_bl : Euc 2 := (1 - β_g p.1) • swarmW07SqWide p.2 + β_g p.1 • p.2
    pipeChart.scaledEmbed (euc2ProdToEuc4 (WithLp.toLp 2 ![1 + η * v_bl 0, η * v_bl 1], ρ₀⁻¹ • q_st p.1))
  let f_out : Euc 3 × Euc 2 → M := fun p => g.extMap (R (normProj p.1), S (swarmW07SqWide p.2))
  let extM : Euc 3 × Euc 2 → M := fun p => if p.1 ∈ U_g then f_in p else f_out p
  have hmatch_norm : ∀ y ∈ U_g, ∀ v : Euc 2, ‖v‖ ^ 2 ≤ 2 →
      g.extMap (R (normProj y), S v) =
        pipeChart.scaledEmbed (euc2ProdToEuc4 (WithLp.toLp 2 ![1 + η * v 0, η * v 1], ρ₀⁻¹ • q_st y)) := fun y hy v hv => by
    rw [hnormProj_qst y (hUg_sub hy), swarmW12SphereFlipCLM_plus]
    have hSv : ‖S v‖ ^ 2 ≤ 2 := by rw [hS_norm]; exact hv
    rw [hmatch_bd (q_st y) (S v) hy.2.2 hSv]
    congr 1; congr 1; apply Prod.ext
    · ext i; fin_cases i
      · simp [hS_apply]
      · simp [hS_apply]; rcases hε_g with rfl | rfl <;> ring
    · rfl
  have hfout_sm : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_out :=
    g.contMDiff_extMap.comp
      ((R.contDiff.comp (hnp_cd.comp contDiff_fst)).prodMk (S.contDiff.comp (swarmW07SqWide_contDiff.comp contDiff_snd))).contMDiff
  have hfin_sm : ContMDiffOn (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_in (W_north ×ˢ Set.univ) := by
    have hβ_p : ContDiffOn ℝ ∞ (fun p : Euc 3 × Euc 2 => β_g p.1) (W_north ×ˢ Set.univ) :=
      hβg_cd.comp contDiff_fst.contDiffOn fun _ h => (by exact h.1)
    have hq_p : ContDiffOn ℝ ∞ (fun p : Euc 3 × Euc 2 => q_st p.1) (W_north ×ˢ Set.univ) :=
      hqst_cd.comp contDiff_fst.contDiffOn fun _ h => (by exact h.1)
    have hvbl : ContDiffOn ℝ ∞ (fun p : Euc 3 × Euc 2 =>
        (1 - β_g p.1) • swarmW07SqWide p.2 + β_g p.1 • p.2) (W_north ×ˢ Set.univ) :=
      ((contDiffOn_const.sub hβ_p).smul (swarmW07SqWide_contDiff.comp contDiff_snd).contDiffOn).add
        (hβ_p.smul contDiff_snd.contDiffOn)
    have hfst : ContDiffOn ℝ ∞ (fun p : Euc 3 × Euc 2 => WithLp.toLp 2 ![
        1 + η * ((1 - β_g p.1) • swarmW07SqWide p.2 + β_g p.1 • p.2) 0,
        η * ((1 - β_g p.1) • swarmW07SqWide p.2 + β_g p.1 • p.2) 1]) (W_north ×ˢ Set.univ) := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
      fin_cases i
      · exact contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hvbl))
      · exact contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hvbl)
    exact hpipe_sm.comp_contMDiffOn
      (euc4ProdCLE.symm.contDiff.comp_contDiffOn (hfst.prodMk (hq_p.const_smul ρ₀⁻¹))).contMDiffOn
  have hext_sm : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extM := fun p => by
    by_cases hp : p.1 ∈ U_g
    · refine (hfin_sm.contMDiffAt (Filter.mem_of_superset
        ((hUg_open.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩) (Set.prod_mono_left hUg_sub))).congr_of_eventuallyEq ?_
      filter_upwards [(hUg_open.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩] with q hq
      simp only [extM, hq.1, ↓reduceIte]
    · -- Outside `U_g`: find an open neighborhood of `p.1` on which `β_g = 0` whenever `q.1 ∈ U_g`!
      refine (hfout_sm p).congr_of_eventuallyEq ?_
      -- Define open set `V_out` containing `p.1` on which `y ∈ U_g → β_g y = 0`!
      have hV : ∃ V : Set (Euc 3), IsOpen V ∧ p.1 ∈ V ∧ ∀ y ∈ V, y ∈ U_g → β_g y = 0 := by
        by_cases hnorm : ‖p.1‖ ^ 2 < 13 / 16
        · refine ⟨{y : Euc 3 | ‖y‖ ^ 2 < 13 / 16}, isOpen_lt (continuous_norm.pow 2) continuous_const, hnorm, fun y hy _ => ?_⟩
          dsimp only [β_g]
          change ‖y‖ ^ 2 < 13 / 16 at hy
          have h2 : Real.smoothTransition (16 * (‖y‖ ^ 2 - 13 / 16)) = 0 :=
            Real.smoothTransition.zero_of_nonpos (by linarith)
          rw [h2, mul_zero]
        · push Not at hnorm
          have h78 : 7 / 8 < ‖p.1‖ := by nlinarith [norm_nonneg p.1]
          by_cases hz : 0 < (sphereReflectTo u_g p.1) 2
          · have hpW : p.1 ∈ W_north := ⟨h78, hz⟩
            have hqge : (6 / 5 : ℝ) * ρ₀ ≤ ‖q_st p.1‖ := by
              by_contra hlt; push Not at hlt; exact hp ⟨h78, hz, hlt⟩
            have hqgt : (11 / 10 : ℝ) * ρ₀ ^ 2 < ‖q_st p.1‖ ^ 2 := by nlinarith [norm_nonneg (q_st p.1)]
            have hO : IsOpen (W_north ∩ (fun y => ‖q_st y‖ ^ 2) ⁻¹' Set.Ioi ((11 / 10 : ℝ) * ρ₀ ^ 2)) :=
              (hqst_cd.continuousOn.norm.pow 2).isOpen_inter_preimage hW_north_open isOpen_Ioi
            refine ⟨_, hO, ⟨hpW, hqgt⟩, fun y hy _ => ?_⟩
            dsimp only [β_g]
            have hdiv : (11 / 10 : ℝ) ≤ ‖q_st y‖ ^ 2 / ρ₀ ^ 2 := (le_div_iff₀ (sq_pos_of_pos hρ₀_pos)).mpr hy.2.le
            rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
          · -- `(sphereReflectTo u_g p.1) 2 ≤ 0` while `‖p.1‖ > 7/8`: near `p.1`, `q_st y` blows up (`‖q_st y‖ ≥ 1 > (6/5)*ρ₀` since `ρ₀ ≤ 1/2`)!
            have hO : IsOpen {y : Euc 3 | 7 / 8 < ‖y‖ ∧ (sphereReflectTo u_g y) 2 < (1 / 4 : ℝ) * ‖y‖} :=
              (isOpen_lt continuous_const continuous_norm).inter
                (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (contDiff_sphereReflectTo u_g).continuous)
                  (continuous_const.mul continuous_norm))
            refine ⟨_, hO, ⟨h78, by linarith⟩, fun y hy hyUg => ?_⟩
            -- On `y ∈ U_g` with `(sphereReflectTo u_g y) 2 < 1/4 * ‖y‖`, `(u_dir y) 2 < 1/4`, so `‖q_st y‖ ^ 2 = (1 - z)/(1 + z) > 3/5 > (11/10)*(1/2)^2 ≥ (11/10)*ρ₀^2`!
            have hnr : ‖sphereReflectTo u_g y‖ = ‖y‖ := sphereReflectTo_norm u_g y
            have hu_zlt : (u_dir y) 2 < 1 / 4 := by
              change ‖sphereReflectTo u_g y‖⁻¹ * (sphereReflectTo u_g y) 2 < 1 / 4
              rw [hnr, inv_mul_lt_iff₀ (by linarith [hy.1])]; linarith [hy.2]
            have hu_zpos := hudir_zpos y (hUg_sub hyUg)
            have hu1 : (u_dir y) 0 ^ 2 + (u_dir y) 1 ^ 2 + (u_dir y) 2 ^ 2 = 1 := by
              have h := EuclideanSpace.norm_sq_eq (u_dir y)
              rw [hudir_norm y (hUg_sub hyUg), one_pow, Fin.sum_univ_three] at h
              simpa [Real.norm_eq_abs, sq_abs] using h.symm
            have hqsq : ‖q_st y‖ ^ 2 = (1 - (u_dir y) 2) / (1 + (u_dir y) 2) := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              simp only [q_st, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
              have hd : 1 + (u_dir y) 2 ≠ 0 := by linarith
              field_simp [hd]; linear_combination hu1
            have hq_big : (11 / 10 : ℝ) * ρ₀ ^ 2 ≤ ‖q_st y‖ ^ 2 := by
              rw [hqsq, le_div_iff₀ (by linarith)]
              nlinarith [hρ₀_le_half, hρ₀_pos]
            dsimp only [β_g]
            have hdiv : (11 / 10 : ℝ) ≤ ‖q_st y‖ ^ 2 / ρ₀ ^ 2 := (le_div_iff₀ (sq_pos_of_pos hρ₀_pos)).mpr hq_big
            rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
      obtain ⟨V, hV_open, hpV, hV_zero⟩ := hV
      filter_upwards [(hV_open.prod isOpen_univ).mem_nhds ⟨hpV, trivial⟩] with q hq
      dsimp only [extM]
      split_ifs with hqU
      · dsimp only [f_in, f_out]
        rw [hV_zero q.1 hq.1 hqU, sub_zero, one_smul, zero_smul, add_zero]
        exact (hmatch_norm q.1 hqU _ ((swarmW07SqWide_norm_sq_le _).trans (by norm_num))).symm
      · rfl
  -- On `{p | ‖p.2‖ ^ 2 < 3 / 2}` (an open neighborhood of `SphereS2 × ClosedD2`), `extM (y, v) = g.extMap (R (normProj y), S v)`!
  have hext_eq_near : ∀ p : Euc 3 × Euc 2, ‖p.2‖ ^ 2 < 3 / 2 → extM p = g.extMap (R (normProj p.1), S p.2) := fun p hv => by
    have hsq := swarmW07SqWide_eq_self hv.le
    dsimp only [extM]
    split_ifs with hpU
    · dsimp only [f_in]
      rw [hsq, ← add_smul, sub_add_cancel, one_smul]
      exact (hmatch_norm p.1 hpU p.2 (by linarith)).symm
    · dsimp only [f_out]; rw [hsq]
  let Φ_dom : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun p => (⟨R p.1.1, hR_S2 p.1⟩, ⟨S p.2.1, hS_D2 p.2⟩)
  have hext_framing : ∀ (y : SphereS2) (v : ClosedD2), extM (y.1, v.1) = g.framing (Φ_dom (y, v)) := fun y v => by
    have hv : ‖v.1‖ ^ 2 < 3 / 2 := by nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1]
    rw [hext_eq_near (y.1, v.1) hv, hnp_S2 y]
    exact g.extMap_eq ⟨R y.1, hR_S2 y⟩ ⟨S v.1, hS_D2 v⟩
  have hΦ_cont : Continuous Φ_dom :=
    (Continuous.subtype_mk (R.continuous.comp (continuous_subtype_val.comp continuous_fst)) _).prodMk
      (Continuous.subtype_mk (S.continuous.comp (continuous_subtype_val.comp continuous_snd)) _)
  have hΦ_inv : ∀ p, Φ_dom (Φ_dom p) = p := fun p =>
    Prod.ext (Subtype.ext (swarmW12SphereFlipCLM_involutive u_g flip_b p.1.1)) (Subtype.ext (hS_inv p.2.1))
  let g_m : CInfFramedSphere M K := {
    framing := ⟨fun p => g.framing (Φ_dom p), g.framing.continuous.comp hΦ_cont⟩
    disjoint_K := g.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨Φ_dom p, rfl⟩)
    locally_injective := fun p => by
      obtain ⟨U, hU, hUinj⟩ := g.locally_injective (Φ_dom p)
      exact ⟨Φ_dom ⁻¹' U, hΦ_cont.continuousAt.preimage_mem_nhds hU,
        fun p₁ hp₁ p₂ hp₂ hEq => by
          have := hUinj hp₁ hp₂ hEq
          rw [← hΦ_inv p₁, ← hΦ_inv p₂, this]⟩
    extMap := extM
    contMDiff_extMap := hext_sm
    extMap_eq := hext_framing }
  -- Prove `g_m_bij` using `R` involution + stereographic transition `h`!
  have hgm_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g_m.framing (y, v)) ∘ sphereLocalFramedMap4D g_m y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))) := by
    intro y v
    let y' : SphereS2 := ⟨R y.1, hR_S2 y⟩
    let v' : ClosedD2 := ⟨S v.1, hS_D2 v⟩
    let h : Euc 2 → Euc 2 := fun a => swarmW12pSphereCoordOf y' (R (sphereLocalParam4D y a))
    let h_inv : Euc 2 → Euc 2 := fun b => swarmW12pSphereCoordOf y (R (sphereLocalParam4D y' b))
    have hh0 : h (sphereLocalCoord4D y) = sphereLocalCoord4D y' := by
      dsimp only [h]; rw [swarmW12p_sphereLocalParam4D_coord]
      have : sphereLocalCoord4D y' = swarmW12pSphereCoordOf y' y'.1 := by
        unfold sphereLocalCoord4D swarmW12pSphereCoordOf; split_ifs <;> rfl
      rw [this]
    have hh_cd : ContDiffAt ℝ ∞ h (sphereLocalCoord4D y) := by
      have hy'_cond : (if 0 ≤ y'.1 2 then -1 < y'.1 2 else y'.1 2 < 1) := by
        split_ifs with h0 <;> linarith
      have harg : ContDiffAt ℝ ∞ (fun a => R (sphereLocalParam4D y a)) (sphereLocalCoord4D y) :=
        (R.contDiff.comp (swarmW12p_sphereLocalParam4D_contDiff y)).contDiffAt
      have hval : R (sphereLocalParam4D y (sphereLocalCoord4D y)) = y'.1 := by
        rw [swarmW12p_sphereLocalParam4D_coord]
      have hco : ContDiffAt ℝ ∞ (swarmW12pSphereCoordOf y') (R (sphereLocalParam4D y (sphereLocalCoord4D y))) :=
        hval.symm ▸ swarmW12pSphereCoordOf_contDiffAt y' y' hy'_cond
      exact hco.comp (sphereLocalCoord4D y) harg
    have hhinv_cd : ContDiffAt ℝ ∞ h_inv (sphereLocalCoord4D y') := by
      have hy_cond : (if 0 ≤ y.1 2 then -1 < y.1 2 else y.1 2 < 1) := by
        split_ifs with h0 <;> linarith
      have harg : ContDiffAt ℝ ∞ (fun b => R (sphereLocalParam4D y' b)) (sphereLocalCoord4D y') :=
        (R.contDiff.comp (swarmW12p_sphereLocalParam4D_contDiff y')).contDiffAt
      have hRy' : R (sphereLocalParam4D y' (sphereLocalCoord4D y')) = y.1 := by
        rw [swarmW12p_sphereLocalParam4D_coord]; exact swarmW12SphereFlipCLM_involutive u_g flip_b y.1
      have hco : ContDiffAt ℝ ∞ (swarmW12pSphereCoordOf y) (R (sphereLocalParam4D y' (sphereLocalCoord4D y'))) :=
        hRy'.symm ▸ swarmW12pSphereCoordOf_contDiffAt y y hy_cond
      exact hco.comp (sphereLocalCoord4D y') harg
    have hh_ev : ∀ᶠ a in 𝓝 (sphereLocalCoord4D y), sphereLocalParam4D y' (h a) = R (sphereLocalParam4D y a) := by
      have hopen : IsOpen {w : Euc 3 | if 0 ≤ y'.1 2 then -1 < w 2 else w 2 < 1} := by
        split_ifs
        · exact isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
        · exact isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const
      have hmem : R (sphereLocalParam4D y (sphereLocalCoord4D y)) ∈ {w : Euc 3 | if 0 ≤ y'.1 2 then -1 < w 2 else w 2 < 1} := by
        rw [swarmW12p_sphereLocalParam4D_coord]; change if 0 ≤ y'.1 2 then -1 < y'.1 2 else y'.1 2 < 1; split_ifs <;> linarith
      filter_upwards [(R.continuous.comp (swarmW12p_sphereLocalParam4D_contDiff y).continuous).continuousAt.preimage_mem_nhds
        (hopen.mem_nhds hmem)] with a ha
      exact swarmW12pSphereCoordOf_param y' ⟨R (sphereLocalParam4D y a), by
        change R (sphereLocalParam4D y a) ∈ Metric.sphere (0 : Euc 3) 1
        rw [mem_sphere_zero_iff_norm, swarmW12SphereFlipCLM_norm]
        exact mem_sphere_zero_iff_norm.mp (swarmW12p_sphereLocalParam4D_mem_S2 y a)⟩ ha
    have hcomp_id : h_inv ∘ h =ᶠ[𝓝 (sphereLocalCoord4D y)] id := by
      filter_upwards [hh_ev] with a ha
      change swarmW12pSphereCoordOf y (R (sphereLocalParam4D y' (h a))) = a
      rw [ha, swarmW12SphereFlipCLM_involutive, swarmW12pSphereCoordOf_left_inv]
    have hh_bij : Function.Bijective (fderiv ℝ h (sphereLocalCoord4D y)) := by
      have hfd := fderiv_comp (sphereLocalCoord4D y) (hh0.symm ▸ hhinv_cd.differentiableAt (by simp))
        (hh_cd.differentiableAt (by simp))
      rw [hcomp_id.fderiv_eq, fderiv_id] at hfd
      have hinj : Function.Injective (fderiv ℝ h (sphereLocalCoord4D y)) := fun a₁ a₂ ha => by
        have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L a₁) hfd
        have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L a₂) hfd
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
        rw [h1, h2, ha]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    let T4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (h (euc4ToEuc2Prod z).1, S (euc4ToEuc2Prod z).2)
    let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)
    let z₀' : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D y', v'.1)
    have hT4_z0 : T4 z₀ = z₀' := by
      dsimp only [T4, z₀, z₀']; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hh0]
    have hT4_hfd : HasFDerivAt T4
        ((euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
          (((fderiv ℝ h (sphereLocalCoord4D y)).prodMap S).comp (euc4ProdCLE : Euc4 →L[ℝ] (Euc 2 × Euc 2)))) z₀ := by
      have h1 : HasFDerivAt (h ∘ Prod.fst)
          ((fderiv ℝ h (sphereLocalCoord4D y)).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))) (euc4ToEuc2Prod z₀) := by
        have heq : (euc4ToEuc2Prod z₀).1 = sphereLocalCoord4D y := by simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4]
        have h1' : HasFDerivAt h (fderiv ℝ h (sphereLocalCoord4D y)) (euc4ToEuc2Prod z₀).1 := by
          rw [heq]; exact (hh_cd.differentiableAt (by simp)).hasFDerivAt
        exact h1'.comp _ hasFDerivAt_fst
      have h2 : HasFDerivAt (S ∘ Prod.snd) (S.comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))) (euc4ToEuc2Prod z₀) :=
        S.hasFDerivAt.comp _ hasFDerivAt_snd
      exact euc4ProdCLE.symm.hasFDerivAt.comp z₀ ((h1.prodMk h2).comp z₀ euc4ProdCLE.hasFDerivAt)
    have hS_bij : Function.Bijective S :=
      ⟨fun a b hab => by rw [← hS_inv a, ← hS_inv b, hab], fun w => ⟨S w, hS_inv w⟩⟩
    have hT4_bij : Function.Bijective (fderiv ℝ T4 z₀) := by
      rw [hT4_hfd.fderiv]
      exact euc4ProdCLE.symm.bijective.comp ((hh_bij.prodMap hS_bij).comp euc4ProdCLE.bijective)
    have hev_map : sphereLocalFramedMap4D g_m y =ᶠ[𝓝 z₀] sphereLocalFramedMap4D g y' ∘ T4 := by
      have hO1 : {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 3 / 2} ∈ 𝓝 z₀ :=
        (isOpen_lt ((continuous_snd.comp continuous_euc4ToEuc2Prod).norm.pow 2) continuous_const).mem_nhds
          (by change ‖(euc4ToEuc2Prod z₀).2‖ ^ 2 < 3 / 2
              rw [show (euc4ToEuc2Prod z₀).2 = v.1 by simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4]]
              nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1])
      have hO2 : (fun z : Euc4 => (euc4ToEuc2Prod z).1) ⁻¹' {a | sphereLocalParam4D y' (h a) = R (sphereLocalParam4D y a)} ∈ 𝓝 z₀ :=
        (continuous_fst.comp continuous_euc4ToEuc2Prod).continuousAt.preimage_mem_nhds
          (by change {a | sphereLocalParam4D y' (h a) = R (sphereLocalParam4D y a)} ∈ 𝓝 (euc4ToEuc2Prod z₀).1
              rw [show (euc4ToEuc2Prod z₀).1 = sphereLocalCoord4D y by simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4]]; exact hh_ev)
      filter_upwards [Filter.inter_mem hO1 hO2] with z ⟨hz1, hz2⟩
      change extM (sphereLocalParam4D y (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) =
        g.extMap (sphereLocalParam4D y' (euc4ToEuc2Prod (T4 z)).1, (euc4ToEuc2Prod (T4 z)).2)
      rw [hext_eq_near (sphereLocalParam4D y (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) hz1]
      have hnp_z : normProj (sphereLocalParam4D y (euc4ToEuc2Prod z).1) = sphereLocalParam4D y (euc4ToEuc2Prod z).1 :=
        hnp_S2 ⟨sphereLocalParam4D y (euc4ToEuc2Prod z).1, swarmW12p_sphereLocalParam4D_mem_S2 y _⟩
      rw [hnp_z]
      dsimp only [T4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hz2]
    have hcd_g : ContDiffAt ℝ ∞ (chartAt Euc4 (g.framing (y', v')) ∘ sphereLocalFramedMap4D g y') z₀' := by
      have hsm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalFramedMap4D g y') :=
        g.contMDiff_extMap.comp (((swarmW12p_sphereLocalParam4D_contDiff y').comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
          (contDiff_snd.comp euc4ProdCLE.contDiff)).contMDiff
      let c := chartAt Euc4 (g.framing (y', v'))
      have hpt : sphereLocalFramedMap4D g y' z₀' = g.framing (y', v') := by
        dsimp only [sphereLocalFramedMap4D, z₀']
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, swarmW12p_sphereLocalParam4D_coord]; exact g.extMap_eq y' v'
      exact contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (hpt ▸ mem_chart_source _ _))).comp z₀' hsm.contMDiffAt
    have hval_eq : g_m.framing (y, v) = g.framing (y', v') := rfl
    rw [hval_eq, (hev_map.fun_comp (chartAt Euc4 (g.framing (y', v')))).fderiv_eq]
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (g.framing (y', v')) ∘ sphereLocalFramedMap4D g y') ∘ T4) z₀)
    rw [fderiv_comp z₀ (hT4_z0.symm ▸ hcd_g.differentiableAt (by simp)) hT4_hfd.differentiableAt, hT4_z0]
    exact (hg_bij y' v').comp hT4_bij
  refine ⟨g_m, fun y => ?_, ?_, ?_, ?_, hgm_bij, ?_, ?_⟩
  · change g.framing (⟨R y.1, hR_S2 y⟩, ⟨S 0, hS_D2 ⟨0, mem_closedBall_self zero_le_one⟩⟩) = _
    have hS0 : (⟨S 0, hS_D2 ⟨0, mem_closedBall_self zero_le_one⟩⟩ : ClosedD2) = ⟨0, mem_closedBall_self zero_le_one⟩ :=
      Subtype.ext (map_zero S)
    rw [hS0]; rfl
  · ext m; constructor
    · rintro ⟨y, rfl⟩; exact ⟨⟨R y.1, hR_S2 y⟩, by
        change g.core ⟨R y.1, hR_S2 y⟩ = g.framing (⟨R y.1, hR_S2 y⟩, ⟨S 0, _⟩)
        have hS0 : (⟨S 0, hS_D2 ⟨0, mem_closedBall_self zero_le_one⟩⟩ : ClosedD2) = ⟨0, mem_closedBall_self zero_le_one⟩ :=
          Subtype.ext (map_zero S)
        rw [hS0]; rfl⟩
    · rintro ⟨y, rfl⟩; refine ⟨⟨R y.1, hR_S2 y⟩, ?_⟩
      change g.framing (⟨R (R y.1), _⟩, ⟨S 0, _⟩) = g.core y
      have hRR : (⟨R (R y.1), hR_S2 ⟨R y.1, hR_S2 y⟩⟩ : SphereS2) = y :=
        Subtype.ext (swarmW12SphereFlipCLM_involutive u_g flip_b y.1)
      have hS0 : (⟨S 0, hS_D2 ⟨0, mem_closedBall_self zero_le_one⟩⟩ : ClosedD2) = ⟨0, mem_closedBall_self zero_le_one⟩ :=
        Subtype.ext (map_zero S)
      rw [hRR, hS0]; rfl
  · ext m; constructor
    · rintro ⟨p, rfl⟩; exact ⟨Φ_dom p, rfl⟩
    · rintro ⟨p, rfl⟩; exact ⟨Φ_dom p, by change g.framing (Φ_dom (Φ_dom p)) = _; rw [hΦ_inv]⟩
  · intro y v
    refine ⟨⟨R y.1, hR_S2 y⟩, ⟨S v.1, hS_D2 v⟩, ?_, fun hv => by subst hv; exact Subtype.ext (map_zero S), rfl⟩
    constructor
    · intro h
      have h1 := congrArg (fun s : SphereS2 => R s.1) h
      dsimp only at h1
      rw [swarmW12SphereFlipCLM_involutive, swarmW12SphereFlipCLM_fix_pole] at h1
      exact Subtype.ext h1
    · intro h; rw [h]; exact Subtype.ext (swarmW12SphereFlipCLM_fix_pole u_g flip_b)
  · -- Unbounded `match_dual` for ALL `w : Euc 2`!
    intro x₀ x w hx_lo hx_hi
    set u : Euc 2 := ρ₀⁻¹ • (x - x₀)
    have hu_norm : ‖u‖ = ρ₀⁻¹ * ‖x - x₀‖ := by
      dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos]
    have hu_lo : 1 / 2 ≤ ‖u‖ := by rw [hu_norm, inv_mul_eq_div, le_div_iff₀ hρ₀_pos]; linarith
    have hu_ne : u ≠ 0 := norm_pos_iff.mp (by linarith)
    set z : Euc 2 := ((1 / (2 * ‖u‖ ^ 2)) : ℝ) • u
    have hz_norm : ‖z‖ ≤ 1 := by
      dsimp only [z]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * ‖u‖ ^ 2))]
      have hpos : 0 < ‖u‖ := by linarith
      calc 1 / (2 * ‖u‖ ^ 2) * ‖u‖ = 1 / (2 * ‖u‖) := by field_simp [hpos.ne']
        _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    set q : Euc 2 := ρ₀ • z
    have hq_norm : ‖q‖ ≤ ρ₀ := by
      dsimp only [q]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos]; nlinarith
    have h4lat : (4 * (ρ₀ / 4)) • z = q := by dsimp only [q]; congr 1; ring
    have hpt_eq : sphereS2HemisphereMinus ((2 * (ρ₀ / 4))⁻¹ • u) = sphereS2HemispherePlus q := by
      have h := sphereS2HemisphereMinus_eq_plus_inv false (by positivity : 0 < ρ₀ / 4) hu_ne
      simp only [flipEuc2, Bool.false_eq_true, ↓reduceIte] at h
      rw [h, ← h4lat]
    let y : Euc 3 := sphereReflectTo u_g (sphereS2HemispherePlus q)
    have hy_norm : ‖y‖ = 1 := by
      dsimp only [y]; rw [sphereReflectTo_norm]
      exact mem_sphere_zero_iff_norm.mp (sphereS2HemispherePlus_mem_sphere q)
    have hy_refl : sphereReflectTo u_g y = sphereS2HemispherePlus q := sphereReflectTo_involutive u_g _
    have hy_zpos : 0 < (sphereReflectTo u_g y) 2 := by
      rw [hy_refl]
      change 0 < (1 - q 0 ^ 2 - q 1 ^ 2) / stereoDenom q
      have hden : 0 < stereoDenom q := by unfold stereoDenom; linarith [sq_nonneg (q 0), sq_nonneg (q 1)]
      have hqsq : q 0 ^ 2 + q 1 ^ 2 ≤ 1 / 4 := by
        have h1 : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        nlinarith [hq_norm, hρ₀_le_half, norm_nonneg q]
      exact div_pos (by linarith) hden
    have hqst_y : q_st y = q := by
      have hud : u_dir y = sphereS2HemispherePlus q := by
        dsimp only [u_dir]; rw [hy_refl, mem_sphere_zero_iff_norm.mp (sphereS2HemispherePlus_mem_sphere q), inv_one, one_smul]
      have hden : 0 < stereoDenom q := by unfold stereoDenom; linarith [sq_nonneg (q 0), sq_nonneg (q 1)]
      ext i; fin_cases i <;> simp [q_st, hud, sphereS2HemispherePlus, stereoDenom] <;> (field_simp [hden.ne']; ring)
    have hy_Ug : y ∈ U_g := ⟨by rw [hy_norm]; norm_num, hy_zpos, by rw [hqst_y]; linarith⟩
    have hβ_one : β_g y = 1 := by
      dsimp only [β_g]
      have h1 : Real.smoothTransition (10 * ((11 / 10 : ℝ) - ‖q_st y‖ ^ 2 / ρ₀ ^ 2)) = 1 :=
        Real.smoothTransition.one_of_one_le (by
          rw [hqst_y]
          have : ‖q‖ ^ 2 / ρ₀ ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hρ₀_pos)).mpr (by nlinarith [norm_nonneg q])
          linarith)
      have h2 : Real.smoothTransition (16 * (‖y‖ ^ 2 - 13 / 16)) = 1 :=
        Real.smoothTransition.one_of_one_le (by rw [hy_norm]; norm_num)
      rw [h1, h2, mul_one]
    change extM (sphereReflectTo u_g (sphereS2HemisphereMinus ((2 * (ρ₀ / 4))⁻¹ • u)), WithLp.toLp 2 ![-w 0, w 1]) = _
    rw [hpt_eq]
    change extM (y, WithLp.toLp 2 ![-w 0, w 1]) = _
    dsimp only [extM]; simp only [hy_Ug, ↓reduceIte]
    dsimp only [f_in]; rw [hβ_one, sub_self, zero_smul, zero_add, one_smul, hqst_y]
    congr 1; congr 1; apply Prod.ext
    · ext i; fin_cases i
      · simp; ring
      · simp
    · dsimp only [q]; rw [smul_smul, inv_mul_cancel₀ hρ₀_pos.ne', one_smul]
  · -- `dual_loc_inj` for `SmoothPipeTubingData`:
    exact swarmW12p_dual_loc_inj_of_sphere g_m u_g hρ₀_pos


lemma swarmW12SphereFlipCLM_mem_sphere (u₀ : SphereS2) (flip_b : Bool) (y : SphereS2) :
    swarmW12SphereFlipCLM u₀ flip_b y.1 ∈ SphereS2 := by
  change _ ∈ Metric.sphere (0 : Euc 3) 1
  rw [mem_sphere_zero_iff_norm, swarmW12SphereFlipCLM_norm,
    mem_sphere_zero_iff_norm.mp y.2]

lemma swarmW12SphereFlipCLM_minus (u₀ : SphereS2) (flip_b : Bool) (q : Euc 2) :
    swarmW12SphereFlipCLM u₀ flip_b (sphereReflectTo u₀ (sphereS2HemisphereMinus q)) =
      sphereReflectTo u₀ (sphereS2HemisphereMinus (flipEuc2 flip_b q)) := by
  cases flip_b
  · simp [swarmW12SphereFlipCLM, flipEuc2]
  · rw [swarmW12SphereFlipCLM_apply_true, sphereReflectTo_involutive]
    congr 1; ext i; fin_cases i <;>
      simp [sphereS2HemisphereMinus, flipEuc2, stereoDenom, neg_div]

def swarmW12SphereFlipHomeo (u₀ : SphereS2) (flip_b : Bool) : SphereS2 ≃ₜ SphereS2 where
  toFun y := ⟨swarmW12SphereFlipCLM u₀ flip_b y.1, swarmW12SphereFlipCLM_mem_sphere u₀ flip_b y⟩
  invFun y := ⟨swarmW12SphereFlipCLM u₀ flip_b y.1, swarmW12SphereFlipCLM_mem_sphere u₀ flip_b y⟩
  left_inv y := Subtype.ext (swarmW12SphereFlipCLM_involutive u₀ flip_b y.1)
  right_inv y := Subtype.ext (swarmW12SphereFlipCLM_involutive u₀ flip_b y.1)
  continuous_toFun := ((swarmW12SphereFlipCLM u₀ flip_b).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((swarmW12SphereFlipCLM u₀ flip_b).continuous.comp continuous_subtype_val).subtype_mk _

lemma swarmW12SphereFlipHomeo_fix_pole (u₀ : SphereS2) (flip_b : Bool) :
    swarmW12SphereFlipHomeo u₀ flip_b u₀ = u₀ :=
  Subtype.ext (swarmW12SphereFlipCLM_fix_pole u₀ flip_b)

end SphereAbsorb

end Poincare4DModern.Core
