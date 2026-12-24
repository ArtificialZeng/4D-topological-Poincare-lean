import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_PartnerDualClearance5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_IntrinsicFrameSign5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_GuideSheetSigns5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A7_CollarSystem5D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushOff4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Step 3 Swarm Module 2: Generic Paired Partner Spheres (`BKKPR20_Step3_Swarm_GenericPartners5D`)

Given regular attaching-sphere geometric duals from `BKKPR20_Step3_Swarm_A7AttDuals5D`,
produces a locally finite, regular, oriented, offset-aligned, general-position system
of paired opposite-sign partner spheres `(G₀ k, v₁ k, v₂ k, r_base k)` satisfying every
transversality, zone, clearance, distinct-pole-hit, orientation, and opposite-sign
algebraic cancellation obligation needed for `SmoothDoubleTubedCliffordNeckFamily`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace

/-! ## Section 1: Fiber Saturation & Upper-Hemisphere Perturbation Gluing -/

section UpperHemispherePerturb

private def satFiber_Swarm (v : Euc 2) : Euc 2 :=
  (1 - Real.smoothTransition ((‖v‖ ^ 2 - (3 / 4 : ℝ) ^ 2) / ((7 / 8 : ℝ) ^ 2 - (3 / 4 : ℝ) ^ 2))) • v

private lemma contDiff_satFiber_Swarm : ContDiff ℝ ∞ satFiber_Swarm :=
  (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _))).smul contDiff_id

private lemma satFiber_Swarm_eq_self {v : Euc 2} (hv : ‖v‖ ≤ 3 / 4) : satFiber_Swarm v = v := by
  have hden : (0 : ℝ) < (7 / 8 : ℝ) ^ 2 - (3 / 4 : ℝ) ^ 2 := by norm_num
  have hnum : ‖v‖ ^ 2 - (3 / 4 : ℝ) ^ 2 ≤ 0 := by nlinarith [norm_nonneg v]
  unfold satFiber_Swarm
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le), sub_zero, one_smul]

private lemma satFiber_Swarm_norm_lt (v : Euc 2) : ‖satFiber_Swarm v‖ < 7 / 8 := by
  have hden : (0 : ℝ) < (7 / 8 : ℝ) ^ 2 - (3 / 4 : ℝ) ^ 2 := by norm_num
  let t := (‖v‖ ^ 2 - (3 / 4 : ℝ) ^ 2) / ((7 / 8 : ℝ) ^ 2 - (3 / 4 : ℝ) ^ 2)
  by_cases hv : ‖v‖ < 7 / 8
  · change ‖(1 - Real.smoothTransition t) • v‖ < 7 / 8
    have h0 : 0 ≤ 1 - Real.smoothTransition t := sub_nonneg.mpr (Real.smoothTransition.le_one _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg v) (by linarith [Real.smoothTransition.nonneg t])).trans_lt hv
  · have h1 : 1 ≤ t := (one_le_div hden).mpr (by nlinarith [norm_nonneg v, le_of_not_gt hv])
    change ‖(1 - Real.smoothTransition t) • v‖ < 7 / 8
    rw [Real.smoothTransition.one_of_one_le h1, sub_self, zero_smul, norm_zero]
    norm_num

private lemma satFiber_Swarm_half_eq {v : Euc 2} (hv : ‖v‖ < 3 / 2) :
    satFiber_Swarm ((1 / 2 : ℝ) • v) = (1 / 2 : ℝ) • v := by
  apply satFiber_Swarm_eq_self
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

private def stereoInvPlus_Swarm (w : Euc 3) : Euc 2 :=
  WithLp.toLp 2 ![w 0 / (1 + w 2), w 1 / (1 + w 2)]

private lemma contDiffAt_stereoInvPlus_Swarm {w : Euc 3} (hw : -1 < w 2) :
    ContDiffAt ℝ ∞ stereoInvPlus_Swarm w := by
  have hc (i : Fin 3) : ContDiffAt ℝ ∞ (fun x : Euc 3 => x i) w :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have hden : ContDiffAt ℝ ∞ (fun x : Euc 3 => 1 + x 2) w := contDiffAt_const.add (hc 2)
  have hne : (1 : ℝ) + w 2 ≠ 0 := by linarith
  have hpi : ContDiffAt ℝ ∞ (fun x : Euc 3 => ![x 0 / (1 + x 2), x 1 / (1 + x 2)]) w :=
    contDiffAt_pi.mpr fun i => match i with
      | 0 => (hc 0).div hden hne
      | 1 => (hc 1).div hden hne
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.contDiffAt.comp w hpi

private lemma stereoInvPlus_Swarm_norm_sq {w : SphereS2} (hw : -1 < w.1 2) :
    ‖stereoInvPlus_Swarm w.1‖ ^ 2 = (1 - w.1 2) / (1 + w.1 2) := by
  have hsq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hd : 0 < 1 + w.1 2 := by linarith
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [stereoInvPlus_Swarm, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  field_simp [hd.ne']
  nlinarith

private lemma stereoInvPlus_Swarm_norm_le_one {w : SphereS2} (hw : 0 ≤ w.1 2) :
    ‖stereoInvPlus_Swarm w.1‖ ≤ 1 := by
  have h := stereoInvPlus_Swarm_norm_sq (w := w) (by linarith)
  have hd : 0 < 1 + w.1 2 := by linarith
  have hle : (1 - w.1 2) / (1 + w.1 2) ≤ 1 := (div_le_one hd).mpr (by linarith)
  nlinarith [norm_nonneg (stereoInvPlus_Swarm w.1)]

private lemma stereoInvPlus_Swarm_norm_lt_one {w : SphereS2} (hw : 0 < w.1 2) :
    ‖stereoInvPlus_Swarm w.1‖ < 1 := by
  have h := stereoInvPlus_Swarm_norm_sq (w := w) (by linarith)
  have hd : 0 < 1 + w.1 2 := by linarith
  have hlt : (1 - w.1 2) / (1 + w.1 2) < 1 := (div_lt_one hd).mpr (by linarith)
  nlinarith [norm_nonneg (stereoInvPlus_Swarm w.1)]

private lemma sphereS2HemispherePlus_stereoInvPlus_Swarm {w : SphereS2} (hw : -1 < w.1 2) :
    sphereS2HemispherePlus (stereoInvPlus_Swarm w.1) = w.1 := by
  have hsq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hd : 0 < 1 + w.1 2 := by linarith
  have hns := stereoInvPlus_Swarm_norm_sq hw
  have hst : stereoDenom (stereoInvPlus_Swarm w.1) = 2 / (1 + w.1 2) := by
    have hnorm : (stereoInvPlus_Swarm w.1 0) ^ 2 + (stereoInvPlus_Swarm w.1 1) ^ 2 = (1 - w.1 2) / (1 + w.1 2) := by
      have := EuclideanSpace.norm_sq_eq (stereoInvPlus_Swarm w.1)
      rw [Fin.sum_univ_two] at this
      simp only [Real.norm_eq_abs, sq_abs] at this
      linarith
    unfold stereoDenom
    rw [add_assoc, hnorm]
    field_simp [hd.ne']; ring
  ext i; fin_cases i
  · change 2 * (w.1 0 / (1 + w.1 2)) / stereoDenom (stereoInvPlus_Swarm w.1) = w.1 0
    rw [hst]; field_simp [hd.ne']
  · change 2 * (w.1 1 / (1 + w.1 2)) / stereoDenom (stereoInvPlus_Swarm w.1) = w.1 1
    rw [hst]; field_simp [hd.ne']
  · change (1 - (w.1 0 / (1 + w.1 2)) ^ 2 - (w.1 1 / (1 + w.1 2)) ^ 2) /
      stereoDenom (stereoInvPlus_Swarm w.1) = w.1 2
    rw [hst]; field_simp [hd.ne']; nlinarith

private lemma stereoInvPlus_Swarm_hemispherePlus (u : Euc 2) :
    stereoInvPlus_Swarm (sphereS2HemispherePlus u) = u := by
  have hden : 0 < stereoDenom u := by unfold stereoDenom; positivity
  have h1z : 1 + sphereS2HemispherePlus u 2 = 2 / stereoDenom u := by
    change 1 + (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u = 2 / stereoDenom u
    field_simp [hden.ne']; unfold stereoDenom; ring
  ext i; fin_cases i
  · change (2 * u 0 / stereoDenom u) / (1 + sphereS2HemispherePlus u 2) = u 0
    rw [h1z]; field_simp [hden.ne']
  · change (2 * u 1 / stereoDenom u) / (1 + sphereS2HemispherePlus u 2) = u 1
    rw [h1z]; field_simp [hden.ne']

private lemma sphereS2HemispherePlus_z_iff (u : Euc 2) :
    (0 < sphereS2HemispherePlus u 2 ↔ ‖u‖ < 1) ∧
    (0 ≤ sphereS2HemispherePlus u 2 ↔ ‖u‖ ≤ 1) ∧
    (sphereS2HemispherePlus u 2 = 0 ↔ ‖u‖ = 1) := by
  have hden : 0 < stereoDenom u := by unfold stereoDenom; positivity
  have hns : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
    have := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two] at this
    simpa [Real.norm_eq_abs, sq_abs] using this.symm
  have hz : sphereS2HemispherePlus u 2 = (1 - ‖u‖ ^ 2) / stereoDenom u := by
    change (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u = _; rw [sub_sub, hns]
  refine ⟨?_, ?_, ?_⟩
  · rw [hz, div_pos_iff_of_pos_right hden]
    constructor <;> intro h <;> nlinarith [norm_nonneg u]
  · rw [hz, div_nonneg_iff]
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · nlinarith [norm_nonneg u]
      · linarith
    · intro h; exact Or.inl ⟨by nlinarith [norm_nonneg u], hden.le⟩
  · rw [hz, div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · nlinarith [norm_nonneg u]
      · linarith
    · intro h; exact Or.inl (by rw [h]; norm_num)

private lemma sphereLocalCoord4D_norm_le_one (w : SphereS2) : ‖sphereLocalCoord4D w‖ ≤ 1 := by
  by_cases hw : 0 ≤ w.1 2
  · have hEq : sphereLocalCoord4D w = stereoInvPlus_Swarm w.1 := by
      unfold sphereLocalCoord4D stereoInvPlus_Swarm; rw [ite_eq_left hw]
    rw [hEq]; exact stereoInvPlus_Swarm_norm_le_one hw
  · push Not at hw
    have hsq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
      have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hd : 0 < 1 - w.1 2 := by linarith
    have hn : ‖sphereLocalCoord4D w‖ ^ 2 = (1 + w.1 2) / (1 - w.1 2) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      unfold sphereLocalCoord4D; rw [ite_eq_right (not_le_of_gt hw)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, neg_sq]
      field_simp [hd.ne']; nlinarith
    have hle : (1 + w.1 2) / (1 - w.1 2) ≤ 1 := (div_le_one hd).mpr (by linarith)
    nlinarith [norm_nonneg (sphereLocalCoord4D w)]

private lemma exists_uniform_fiber_ball_swarm
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {S : Set X} (hS : IsCompact S) (y₀ : Y)
    {U : Set (X × Y)} (hU : IsOpen U) (h : ∀ x ∈ S, (x, y₀) ∈ U) :
    ∃ ρ > 0, ∀ x ∈ S, ∀ y : Y, dist y y₀ < ρ → (x, y) ∈ U := by
  have hc : IsCompact (S ×ˢ ({y₀} : Set Y)) := hS.prod isCompact_singleton
  have hsub : S ×ˢ ({y₀} : Set Y) ⊆ U := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩; have he : y = y₀ := Set.mem_singleton_iff.mp hy; subst he; exact h x hx
  obtain ⟨ρ, hρ, hthick⟩ := hc.exists_thickening_subset_open hU hsub
  refine ⟨ρ, hρ, fun x hx y hy => hthick ?_⟩
  refine Metric.mem_thickening_iff.mpr ⟨(x, y₀), ⟨hx, Set.mem_singleton _⟩, ?_⟩
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hy

private def scaleRightHalfCLE_Swarm : Euc4 ≃L[ℝ] Euc4 :=
  ({ toFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (1 / 2 : ℝ) • (euc4ToEuc2Prod z).2)
     invFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (2 : ℝ) • (euc4ToEuc2Prod z).2)
     left_inv := fun z => by
       dsimp only; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]; norm_num
     right_inv := fun z => by
       dsimp only; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]; norm_num
     map_add' := fun a b => by ext i; fin_cases i <;> (simp [euc2ProdToEuc4, euc4ToEuc2Prod]; try ring)
     map_smul' := fun c a => by ext i; fin_cases i <;> (simp [euc2ProdToEuc4, euc4ToEuc2Prod]; try ring) } :
    Euc4 ≃ₗ[ℝ] Euc4).toContinuousLinearEquiv

private lemma halfClosedD2_mem (v : ClosedD2) :
    (1 / 2 : ℝ) • v.1 ∈ ClosedD2 := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [mem_closedBall_zero_iff.mp v.2]

private lemma isManifoldTransverseAt_congr_left_Swarm
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {α₁ α₂ β : Euc 2 → M} {x y : Euc 2}
    (hα : α₁ =ᶠ[𝓝 x] α₂) :
    IsManifoldTransverseAt 4 α₁ β x y ↔ IsManifoldTransverseAt 4 α₂ β x y := by
  have h0 : α₁ x = α₂ x := hα.eq_of_nhds
  unfold IsManifoldTransverseAt
  dsimp only
  rw [h0]
  have hfd : fderiv ℝ (chartAt Euc4 (α₂ x) ∘ α₁) x = fderiv ℝ (chartAt Euc4 (α₂ x) ∘ α₂) x :=
    (hα.fun_comp (chartAt Euc4 (α₂ x))).fderiv_eq
  rw [hfd]

private lemma isManifoldTransverseAt_congr_right_Swarm
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {α β₁ β₂ : Euc 2 → M} {x y : Euc 2}
    (hβ : β₁ =ᶠ[𝓝 y] β₂) :
    IsManifoldTransverseAt 4 α β₁ x y ↔ IsManifoldTransverseAt 4 α β₂ x y := by
  have h0 : β₁ y = β₂ y := hβ.eq_of_nhds
  unfold IsManifoldTransverseAt
  dsimp only
  rw [h0]
  have hfd : fderiv ℝ (chartAt Euc4 (α x) ∘ β₁) y = fderiv ℝ (chartAt Euc4 (α x) ∘ β₂) y :=
    (hβ.fun_comp (chartAt Euc4 (α x))).fderiv_eq
  rw [hfd]

set_option maxHeartbeats 1200000 in
/-- **Upper-Hemisphere Transverse Perturbation of an `AnnularCInfFramedSphere`**:
Perturbs `G` exclusively on the open northern hemisphere `{w | 0 < w.1 2}` inside `V_cap`
(halving the normal fiber radius and keeping the entire closed southern hemisphere `{w | w.1 2 ≤ 0}`
identical up to the normal `1/2`-scaling), making `G'.core` self-transverse and transverse to
all finitely many smooth 2D sheets `E l` on compact `KE l` with all intersections strictly in `{0 < w.1 2}`. -/
theorem exists_perturbation_upperHemisphere_annular_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (G : AnnularCInfFramedSphere M ∅)
    (hG_bij : ∀ (w : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (w, v)) ∘ annularSphereLocalFramedMap4D G w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))))
    (hG_south_inj : Set.InjOn G.framing ({w : SphereS2 | w.1 2 ≤ 0} ×ˢ Set.univ))
    (hG_open_disj_south : Disjoint
      (G.framing '' ({w : SphereS2 | 0 < w.1 2} ×ˢ Set.univ))
      (G.framing '' ({w : SphereS2 | w.1 2 ≤ 0} ×ˢ Set.univ)))
    {L : ℕ} {E : Fin L → Euc 2 → M} {KE UE : Fin L → Set (Euc 2)}
    (hKE_cpt : ∀ l, IsCompact (KE l)) (hUE_open : ∀ l, IsOpen (UE l)) (hKE_sub : ∀ l, KE l ⊆ UE l)
    (hE_cd : ∀ l, ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (E l) (UE l))
    (hE_disj_south : ∀ l, Disjoint (E l '' KE l) (G.framing '' ({w : SphereS2 | w.1 2 ≤ 0} ×ˢ Set.univ)))
    (V_cap : Set M) (hV_open : IsOpen V_cap)
    (hV_sub : G.framing '' ({w : SphereS2 | 0 < w.1 2} ×ˢ Set.univ) ⊆ V_cap)
    (hV_disj_south : Disjoint V_cap (G.framing '' ({w : SphereS2 | w.1 2 ≤ 0} ×ˢ Set.univ))) :
    ∃ G' : AnnularCInfFramedSphere M ∅,
      (∀ (w : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G'.framing (w, v)) ∘ annularSphereLocalFramedMap4D G' w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) ∧
      (∀ (w : SphereS2) (v : ClosedD2), w.1 2 ≤ 0 →
        G'.framing (w, v) = G.framing (w, ⟨(1 / 2 : ℝ) • v.1, halfClosedD2_mem v⟩)) ∧
      (∀ w : SphereS2, w.1 2 ≤ 0 → G'.core w = G.core w) ∧
      (annularSphereLocalCoreMap4D G' southPoleS2 =ᶠ[𝓝 (sphereLocalCoord4D southPoleS2)]
        annularSphereLocalCoreMap4D G southPoleS2) ∧
      (∀ (w : SphereS2) (v : ClosedD2), 0 < w.1 2 → G'.framing (w, v) ∈ V_cap) ∧
      {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ G'.core p.1 = G'.core p.2}.Finite ∧
      (∀ w₁ w₂ : SphereS2, w₁ ≠ w₂ → G'.core w₁ = G'.core w₂ →
        0 < w₁.1 2 ∧ 0 < w₂.1 2 ∧
        IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D G' w₁) (annularSphereLocalCoreMap4D G' w₂)
          (sphereLocalCoord4D w₁) (sphereLocalCoord4D w₂)) ∧
      (∀ l : Fin L, {p : SphereS2 × Euc 2 | p.2 ∈ KE l ∧ G'.core p.1 = E l p.2}.Finite) ∧
      (∀ (l : Fin L) (w : SphereS2) (y : Euc 2), y ∈ KE l → G'.core w = E l y →
        0 < w.1 2 ∧
        IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D G' w) (E l) (sphereLocalCoord4D w) y) := by
  classical
  let : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace attachingRegion := by
    have hcl : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ BoundaryS1} :=
      Metric.isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  let hPlus_mem : ∀ u : Euc 2, sphereS2HemispherePlus u ∈ SphereS2 := sphereS2HemispherePlus_mem_sphere
  let bMap : attachingRegion → M := fun p =>
    G.framing (⟨sphereS2HemispherePlus p.1.1.1, hPlus_mem p.1.1.1⟩, p.1.2)
  have hbMap_cont : Continuous bMap :=
    G.framing.continuous.comp ((Continuous.subtype_mk
      (contDiff_sphereS2HemispherePlus.continuous.comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))) _).prodMk
      (continuous_snd.comp continuous_subtype_val))
  have hbMap_inj : Function.Injective bMap := fun p₁ p₂ hEq => by
    have hz1 : sphereS2HemispherePlus p₁.1.1.1 2 = 0 :=
      (sphereS2HemispherePlus_z_iff p₁.1.1.1).2.2.mpr (mem_sphere_zero_iff_norm.mp p₁.2)
    have hz2 : sphereS2HemispherePlus p₂.1.1.1 2 = 0 :=
      (sphereS2HemispherePlus_z_iff p₂.1.1.1).2.2.mpr (mem_sphere_zero_iff_norm.mp p₂.2)
    have hpair := hG_south_inj
      (show (⟨sphereS2HemispherePlus p₁.1.1.1, hPlus_mem _⟩, p₁.1.2) ∈ {w : SphereS2 | w.1 2 ≤ 0} ×ˢ Set.univ from
        ⟨le_of_eq hz1, trivial⟩)
      (show (⟨sphereS2HemispherePlus p₂.1.1.1, hPlus_mem _⟩, p₂.1.2) ∈ {w : SphereS2 | w.1 2 ≤ 0} ×ˢ Set.univ from
        ⟨le_of_eq hz2, trivial⟩) hEq
    have hw : sphereS2HemispherePlus p₁.1.1.1 = sphereS2HemispherePlus p₂.1.1.1 :=
      congrArg (fun q : SphereS2 × ClosedD2 => q.1.1) hpair
    have hu : p₁.1.1.1 = p₂.1.1.1 := by
      have := congrArg stereoInvPlus_Swarm hw
      rwa [stereoInvPlus_Swarm_hemispherePlus, stereoInvPlus_Swarm_hemispherePlus] at this
    exact Subtype.ext (Prod.ext (Subtype.ext hu) (Prod.mk.inj hpair).2)
  let b : FramedDiskBoundary M ∅ :=
    { map := bMap
      isEmbedding := (hbMap_cont.isClosedEmbedding hbMap_inj).isEmbedding
      disjoint_obstacle := Set.disjoint_empty _ }
  have hb_range_sub : Set.range b.map ⊆ G.framing '' ({w : SphereS2 | w.1 2 ≤ 0} ×ˢ Set.univ) := by
    rintro _ ⟨p, rfl⟩
    have hz : sphereS2HemispherePlus p.1.1.1 2 = 0 :=
      (sphereS2HemispherePlus_z_iff p.1.1.1).2.2.mpr (mem_sphere_zero_iff_norm.mp p.2)
    exact ⟨(⟨sphereS2HemispherePlus p.1.1.1, hPlus_mem _⟩, p.1.2), ⟨le_of_eq hz, trivial⟩, rfl⟩
  let capFrm : StandardHandle → M := fun p =>
    G.framing (⟨sphereS2HemispherePlus p.1.1, hPlus_mem p.1.1⟩, p.2)
  have hcapFrm_cont : Continuous capFrm :=
    G.framing.continuous.comp ((Continuous.subtype_mk
      (contDiff_sphereS2HemispherePlus.continuous.comp (continuous_subtype_val.comp continuous_fst)) _).prodMk
      continuous_snd)
  let capExt : Euc4 → M := fun z =>
    G.extMap (sphereS2HemispherePlus (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hcapExt_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ capExt :=
    G.contMDiffOn_extMap.comp_contMDiff
      (((contDiff_sphereS2HemispherePlus.comp (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).prodMk
        (contDiff_snd.comp contDiff_euc4ToEuc2Prod)).contMDiff)
      (fun z => mem_annularSphereDomain_of_sphere ⟨_, hPlus_mem _⟩ _)
  have hcap_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (capExt (handleToEuc4 p)) ∘ capExt) (handleToEuc4 p)) := fun p => by
    let w : SphereS2 := ⟨sphereS2HemispherePlus p.1.1, hPlus_mem p.1.1⟩
    have hw_ge : 0 ≤ w.1 2 :=
      (sphereS2HemispherePlus_z_iff p.1.1).2.1.mpr (mem_closedBall_zero_iff.mp p.1.2)
    have hcoord : sphereLocalCoord4D w = p.1.1 := by
      unfold sphereLocalCoord4D; rw [ite_eq_left hw_ge]
      exact stereoInvPlus_Swarm_hemispherePlus p.1.1
    have hEq_fun : capExt = annularSphereLocalFramedMap4D G w := by
      funext z
      unfold capExt annularSphereLocalFramedMap4D annularLocalFramedMap4D sphereLocalParam4D
      rw [ite_eq_left hw_ge]
    have hpt : handleToEuc4 p = euc2ProdToEuc4 (sphereLocalCoord4D w, p.2.1) := by
      rw [hcoord]; rfl
    have hval : capExt (handleToEuc4 p) = G.framing (w, p.2) := by
      change G.extMap (sphereS2HemispherePlus (euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).1,
        (euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).2) = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact G.extMap_eq w p.2
    rw [hval, hpt, hEq_fun]
    exact hG_bij w p.2
  have hcap_loc_inj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p, Set.InjOn capFrm U := fun p => by
    let w : SphereS2 := ⟨sphereS2HemispherePlus p.1.1, hPlus_mem p.1.1⟩
    obtain ⟨W, hW, hWinj⟩ := G.locally_injective (w, p.2)
    let g : StandardHandle → SphereS2 × ClosedD2 := fun q =>
      (⟨sphereS2HemispherePlus q.1.1, hPlus_mem q.1.1⟩, q.2)
    have hg_cont : Continuous g :=
      (Continuous.subtype_mk (contDiff_sphereS2HemispherePlus.continuous.comp
        (continuous_subtype_val.comp continuous_fst)) _).prodMk continuous_snd
    refine ⟨g ⁻¹' W, hg_cont.continuousAt.preimage_mem_nhds hW, fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    have hpair := hWinj hq₁ hq₂ hEq
    have hw : sphereS2HemispherePlus q₁.1.1 = sphereS2HemispherePlus q₂.1.1 :=
      congrArg (fun a : SphereS2 × ClosedD2 => a.1.1) hpair
    have hu : q₁.1.1 = q₂.1.1 := by
      have := congrArg stereoInvPlus_Swarm hw
      rwa [stereoInvPlus_Swarm_hemispherePlus, stereoInvPlus_Swarm_hemispherePlus] at this
    exact Prod.ext (Subtype.ext hu) (Prod.mk.inj hpair).2
  let C_disc : CInfFramedDisc b :=
    { framing := ⟨capFrm, hcapFrm_cont⟩
      agrees_boundary := fun _ => rfl
      disjoint_K := Set.disjoint_empty _
      locally_injective := hcap_loc_inj
      extMap := capExt
      contMDiff_extMap := hcapExt_cd
      extMap_eq := fun p => by
        change G.extMap (sphereS2HemispherePlus (euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).1,
          (euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).2) = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact G.extMap_eq ⟨_, hPlus_mem p.1.1⟩ p.2 }
  have hC_open_sub : C_disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
      G.framing '' ({w : SphereS2 | 0 < w.1 2} ×ˢ Set.univ) := by
    rintro _ ⟨p, hp, rfl⟩
    have hz : 0 < sphereS2HemispherePlus p.1.1 2 :=
      (sphereS2HemispherePlus_z_iff p.1.1).1.mpr (mem_ball_zero_iff.mp hp)
    exact ⟨(⟨sphereS2HemispherePlus p.1.1, hPlus_mem _⟩, p.2), ⟨hz, trivial⟩, rfl⟩
  let C : SmoothCap4D b :=
    { disc := C_disc
      bij_fderiv := hcap_bij
      open_disj_bdy := hG_open_disj_south.mono hC_open_sub hb_range_sub }
  obtain ⟨C', r_col, hr_col_lt1, hC'_bdy, hC'_V, hC'_self_tr, hC'_self_fin, hC'_E_tr, hC'_E_fin⟩ :=
    exists_transverse_cap_perturbation C hKE_cpt hUE_open hKE_sub hE_cd
      (fun l => (hE_disj_south l).mono_right hb_range_sub)
      V_cap hV_open (hC_open_sub.trans hV_sub) (Set.disjoint_empty _)
      (hV_disj_south.mono_right hb_range_sub)
  let r_col' : ℝ := max r_col (1 / 2)
  have hr_col'_pos : 0 < r_col' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr_col'_lt1 : r_col' < 1 := max_lt hr_col_lt1 (by norm_num)
  let c_col : ℝ := (1 - r_col' ^ 2) / (1 + r_col' ^ 2)
  have hc_col_pos : 0 < c_col := div_pos (by nlinarith) (by positivity)
  -- Glued `extMap` on `annularSphereDomain`:
  let extG' : Euc 3 × Euc 2 → M := fun p =>
    let u := unitVec3 p.1
    let v := satFiber_Swarm ((1 / 2 : ℝ) • p.2)
    if 0 < u 2 then C'.disc.extMap (euc2ProdToEuc4 (stereoInvPlus_Swarm u, v))
    else G.extMap (u, v)
  have hoverlap : ∀ p : Euc 3 × Euc 2, p.1 ≠ 0 → 0 < (unitVec3 p.1) 2 → (unitVec3 p.1) 2 < c_col →
      C'.disc.extMap (euc2ProdToEuc4 (stereoInvPlus_Swarm (unitVec3 p.1), satFiber_Swarm ((1 / 2 : ℝ) • p.2))) =
        G.extMap (unitVec3 p.1, satFiber_Swarm ((1 / 2 : ℝ) • p.2)) := fun p hp hpos hlt => by
    let w : SphereS2 := ⟨unitVec3 p.1, unitVec3_mem_sphere hp⟩
    let u := stereoInvPlus_Swarm w.1
    let v := satFiber_Swarm ((1 / 2 : ℝ) • p.2)
    have hu_le : ‖u‖ ≤ 1 := stereoInvPlus_Swarm_norm_le_one hpos.le
    have hu_sq : ‖u‖ ^ 2 = (1 - w.1 2) / (1 + w.1 2) := stereoInvPlus_Swarm_norm_sq (by linarith)
    have hu_ge' : r_col' < ‖u‖ := by
      have hd1 : 0 < 1 + w.1 2 := by linarith
      have hd2 : 0 < 1 + r_col' ^ 2 := by positivity
      have h1 : r_col' ^ 2 < (1 - w.1 2) / (1 + w.1 2) := by
        rw [lt_div_iff₀ hd1]
        have hlt' : w.1 2 * (1 + r_col' ^ 2) < 1 - r_col' ^ 2 := (lt_div_iff₀ hd2).mp hlt
        nlinarith
      nlinarith [norm_nonneg u]
    have hu_ge : r_col ≤ ‖u‖ := (le_max_left _ _).trans hu_ge'.le
    have hv_le : ‖v‖ ≤ 1 := (satFiber_Swarm_norm_lt _).le.trans (by norm_num)
    let q : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_le⟩, ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩)
    calc C'.disc.extMap (euc2ProdToEuc4 (u, v))
        = C'.disc.framing q := C'.disc.extMap_eq q
      _ = C.disc.framing q := hC'_bdy q hu_ge
      _ = G.framing (⟨sphereS2HemispherePlus u, hPlus_mem u⟩, q.2) := rfl
      _ = G.extMap (sphereS2HemispherePlus u, v) := (G.extMap_eq _ _).symm
      _ = G.extMap (w.1, v) := by rw [sphereS2HemispherePlus_stereoInvPlus_Swarm (by linarith)]
  have hextG'_upper : ∀ p : Euc 3 × Euc 2, p.1 ≠ 0 → 0 < (unitVec3 p.1) 2 →
      extG' p = C'.disc.extMap (euc2ProdToEuc4 (stereoInvPlus_Swarm (unitVec3 p.1), satFiber_Swarm ((1 / 2 : ℝ) • p.2))) :=
    fun p _ hpos => ite_eq_left hpos
  have hextG'_lower : ∀ p : Euc 3 × Euc 2, p.1 ≠ 0 → (unitVec3 p.1) 2 < c_col →
      extG' p = G.extMap (unitVec3 p.1, satFiber_Swarm ((1 / 2 : ℝ) • p.2)) := fun p hp hlt => by
    dsimp only [extG']
    split_ifs with hpos
    · exact hoverlap p hp hpos hlt
    · rfl
  have hextG'_cd : ContMDiffOn (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extG' annularSphereDomain := fun p hp => by
    have hp1 : p.1 ≠ 0 := hp.1
    have hunit_cd : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => unitVec3 q.1) p :=
      (contDiffAt_unitVec3 hp1).comp p contDiffAt_fst
    have hsat_cd : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => satFiber_Swarm ((1 / 2 : ℝ) • q.2)) p :=
      contDiff_satFiber_Swarm.contDiffAt.comp p (contDiffAt_snd.const_smul (1 / 2 : ℝ))
    by_cases hpos : 0 < (unitVec3 p.1) 2
    · have hnhds : {q : Euc 3 × Euc 2 | q.1 ≠ 0 ∧ 0 < (unitVec3 q.1) 2} ∈ 𝓝 p := by
        have h1 : ∀ᶠ q : Euc 3 × Euc 2 in 𝓝 p, q.1 ≠ 0 :=
          (isOpen_ne_fun continuous_fst continuous_const).mem_nhds hp1
        have h2 : ∀ᶠ q : Euc 3 × Euc 2 in 𝓝 p, 0 < (unitVec3 q.1) 2 :=
          ((PiLp.continuous_apply 2 _ (2 : Fin 3)).continuousAt.comp hunit_cd.continuousAt).eventually
            (isOpen_Ioi.mem_nhds hpos)
        exact Filter.inter_mem h1 h2
      have hev : extG' =ᶠ[𝓝 p] fun q =>
          C'.disc.extMap (euc2ProdToEuc4 (stereoInvPlus_Swarm (unitVec3 q.1), satFiber_Swarm ((1 / 2 : ℝ) • q.2))) :=
        Filter.mem_of_superset hnhds fun q hq => hextG'_upper q hq.1 hq.2
      have hcd_rhs : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
          (fun q : Euc 3 × Euc 2 => C'.disc.extMap
            (euc2ProdToEuc4 (stereoInvPlus_Swarm (unitVec3 q.1), satFiber_Swarm ((1 / 2 : ℝ) • q.2)))) p :=
        C'.disc.contMDiff_extMap.contMDiffAt.comp p
          (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp p
            (((contDiffAt_stereoInvPlus_Swarm (by linarith)).comp p hunit_cd).prodMk hsat_cd)).contMDiffAt
      exact (hcd_rhs.congr_of_eventuallyEq hev).contMDiffWithinAt
    · push Not at hpos
      have hlt : (unitVec3 p.1) 2 < c_col := lt_of_le_of_lt hpos hc_col_pos
      have hnhds : {q : Euc 3 × Euc 2 | q.1 ≠ 0 ∧ (unitVec3 q.1) 2 < c_col} ∈ 𝓝 p := by
        have h1 : ∀ᶠ q : Euc 3 × Euc 2 in 𝓝 p, q.1 ≠ 0 :=
          (isOpen_ne_fun continuous_fst continuous_const).mem_nhds hp1
        have h2 : ∀ᶠ q : Euc 3 × Euc 2 in 𝓝 p, (unitVec3 q.1) 2 < c_col :=
          ((PiLp.continuous_apply 2 _ (2 : Fin 3)).continuousAt.comp hunit_cd.continuousAt).eventually
            (isOpen_Iio.mem_nhds hlt)
        exact Filter.inter_mem h1 h2
      have hev : extG' =ᶠ[𝓝 p] fun q => G.extMap (unitVec3 q.1, satFiber_Swarm ((1 / 2 : ℝ) • q.2)) :=
        Filter.mem_of_superset hnhds fun q hq => hextG'_lower q hq.1 hq.2
      have hcd_rhs : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
          (fun q : Euc 3 × Euc 2 => G.extMap (unitVec3 q.1, satFiber_Swarm ((1 / 2 : ℝ) • q.2))) p :=
        (G.contMDiffOn_extMap.contMDiffAt
          (isOpen_annularSphereDomain.mem_nhds (mem_annularSphereDomain_of_sphere ⟨_, unitVec3_mem_sphere hp1⟩ _))).comp p
          (hunit_cd.prodMk hsat_cd).contMDiffAt
      exact (hcd_rhs.congr_of_eventuallyEq hev).contMDiffWithinAt
  let frmG' : SphereS2 × ClosedD2 → M := fun p => extG' (p.1.1, p.2.1)
  have hw_ne : ∀ w : SphereS2, w.1 ≠ 0 := fun w h0 => by
    have h := mem_sphere_zero_iff_norm.mp w.2; rw [h0, norm_zero] at h; norm_num at h
  have hfrmG'_cont : Continuous frmG' := continuous_iff_continuousAt.mpr fun p =>
    ContinuousAt.comp (g := extG') (f := fun q : SphereS2 × ClosedD2 => (q.1.1, q.2.1))
      (hextG'_cd.continuousOn.continuousAt
        (isOpen_annularSphereDomain.mem_nhds (mem_annularSphereDomain_of_sphere p.1 p.2.1)))
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt
  have hfrmG'_eq_lower : ∀ (w : SphereS2) (v : ClosedD2), w.1 2 < c_col →
      frmG' (w, v) = G.framing (w, ⟨(1 / 2 : ℝ) • v.1, halfClosedD2_mem v⟩) := fun w v hlt => by
    have hlt' : (unitVec3 w.1) 2 < c_col := by rwa [unitVec3_of_mem_sphere w.2]
    change extG' (w.1, v.1) = _
    rw [hextG'_lower (w.1, v.1) (hw_ne w) hlt', unitVec3_of_mem_sphere w.2,
      satFiber_Swarm_half_eq ((mem_closedBall_zero_iff.mp v.2).trans_lt (by norm_num))]
    exact G.extMap_eq w ⟨(1 / 2 : ℝ) • v.1, halfClosedD2_mem v⟩
  have hfrmG'_eq_upper : ∀ (w : SphereS2) (v : ClosedD2) (hpos : 0 < w.1 2),
      frmG' (w, v) = C'.disc.framing (⟨stereoInvPlus_Swarm w.1, mem_closedBall_zero_iff.mpr
          (stereoInvPlus_Swarm_norm_le_one hpos.le)⟩, ⟨(1 / 2 : ℝ) • v.1, halfClosedD2_mem v⟩) := fun w v hpos => by
    have hpos' : 0 < (unitVec3 w.1) 2 := by rwa [unitVec3_of_mem_sphere w.2]
    change extG' (w.1, v.1) = _
    rw [hextG'_upper (w.1, v.1) (hw_ne w) hpos', unitVec3_of_mem_sphere w.2,
      satFiber_Swarm_half_eq ((mem_closedBall_zero_iff.mp v.2).trans_lt (by norm_num))]
    exact C'.disc.extMap_eq (⟨stereoInvPlus_Swarm w.1, mem_closedBall_zero_iff.mpr
      (stereoInvPlus_Swarm_norm_le_one hpos.le)⟩, ⟨(1 / 2 : ℝ) • v.1, halfClosedD2_mem v⟩)
  have hfrmG'_loc_inj : ∀ p : SphereS2 × ClosedD2, ∃ U ∈ 𝓝 p, Set.InjOn frmG' U := fun p => by
    by_cases hpos : 0 < p.1.1 2
    · let u₀ : ClosedD2 := ⟨stereoInvPlus_Swarm p.1.1, mem_closedBall_zero_iff.mpr (stereoInvPlus_Swarm_norm_le_one hpos.le)⟩
      let v₀ : ClosedD2 := ⟨(1 / 2 : ℝ) • p.2.1, halfClosedD2_mem p.2⟩
      obtain ⟨W, hW, hWinj⟩ := C'.disc.locally_injective (u₀, v₀)
      let O : Set (SphereS2 × ClosedD2) := {q | 0 < q.1.1 2}
      have hO_open : IsOpen O := isOpen_Ioi.preimage
        ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp (continuous_subtype_val.comp continuous_fst))
      let ψ : SphereS2 × ClosedD2 → Euc 2 × Euc 2 := fun q => (stereoInvPlus_Swarm q.1.1, (1 / 2 : ℝ) • q.2.1)
      have hψ_cont : ContinuousAt ψ p :=
        (ContinuousAt.comp (g := stereoInvPlus_Swarm) (f := fun q : SphereS2 × ClosedD2 => q.1.1)
          (contDiffAt_stereoInvPlus_Swarm (w := p.1.1) (by linarith)).continuousAt
          (continuous_subtype_val.comp continuous_fst).continuousAt).prodMk
          ((continuousAt_const : ContinuousAt (fun _ : SphereS2 × ClosedD2 => (1 / 2 : ℝ)) p).smul
            (continuous_subtype_val.comp continuous_snd).continuousAt)
      obtain ⟨rW, hrW, hrW_sub⟩ := Metric.mem_nhds_iff.mp hW
      let W_euc : Set (Euc 2 × Euc 2) := Metric.ball (u₀.1, v₀.1) rW
      have hWeuc_mem : ∀ q : StandardHandle, (q.1.1, q.2.1) ∈ W_euc → q ∈ W := fun q hq => by
        apply hrW_sub
        rw [Metric.mem_ball, Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq]
        simpa [W_euc, Metric.mem_ball, Prod.dist_eq] using hq
      refine ⟨O ∩ ψ ⁻¹' W_euc, Filter.inter_mem (hO_open.mem_nhds hpos)
        (hψ_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrW))), fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
      have h1 : 0 < q₁.1.1 2 := hq₁.1
      have h2 : 0 < q₂.1.1 2 := hq₂.1
      rw [hfrmG'_eq_upper q₁.1 q₁.2 h1, hfrmG'_eq_upper q₂.1 q₂.2 h2] at hEq
      let s₁ : StandardHandle :=
        (⟨stereoInvPlus_Swarm q₁.1.1, mem_closedBall_zero_iff.mpr (stereoInvPlus_Swarm_norm_le_one h1.le)⟩,
         ⟨(1 / 2 : ℝ) • q₁.2.1, halfClosedD2_mem q₁.2⟩)
      let s₂ : StandardHandle :=
        (⟨stereoInvPlus_Swarm q₂.1.1, mem_closedBall_zero_iff.mpr (stereoInvPlus_Swarm_norm_le_one h2.le)⟩,
         ⟨(1 / 2 : ℝ) • q₂.2.1, halfClosedD2_mem q₂.2⟩)
      have hpair : s₁ = s₂ := hWinj (hWeuc_mem s₁ hq₁.2) (hWeuc_mem s₂ hq₂.2) hEq
      have hu : stereoInvPlus_Swarm q₁.1.1 = stereoInvPlus_Swarm q₂.1.1 :=
        congrArg (fun a : StandardHandle => a.1.1) hpair
      have hv : (1 / 2 : ℝ) • q₁.2.1 = (1 / 2 : ℝ) • q₂.2.1 :=
        congrArg (fun a : StandardHandle => a.2.1) hpair
      have hw : q₁.1 = q₂.1 := Subtype.ext (by
        have := congrArg sphereS2HemispherePlus hu
        rwa [sphereS2HemispherePlus_stereoInvPlus_Swarm (by linarith),
          sphereS2HemispherePlus_stereoInvPlus_Swarm (by linarith)] at this)
      have hv' : q₁.2 = q₂.2 := Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) hv)
      exact Prod.ext hw hv'
    · push Not at hpos
      have hlt : p.1.1 2 < c_col := lt_of_le_of_lt hpos hc_col_pos
      let v₀ : ClosedD2 := ⟨(1 / 2 : ℝ) • p.2.1, halfClosedD2_mem p.2⟩
      obtain ⟨W, hW, hWinj⟩ := G.locally_injective (p.1, v₀)
      let O : Set (SphereS2 × ClosedD2) := {q | q.1.1 2 < c_col}
      have hO_open : IsOpen O := isOpen_Iio.preimage
        ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp (continuous_subtype_val.comp continuous_fst))
      let ψ : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun q => (q.1, ⟨(1 / 2 : ℝ) • q.2.1, halfClosedD2_mem q.2⟩)
      have hψ_cont : Continuous ψ := continuous_fst.prodMk
        (Continuous.subtype_mk ((continuous_const : Continuous fun _ : SphereS2 × ClosedD2 => (1 / 2 : ℝ)).smul
          (continuous_subtype_val.comp continuous_snd)) _)
      refine ⟨O ∩ ψ ⁻¹' W, Filter.inter_mem (hO_open.mem_nhds hlt)
        (hψ_cont.continuousAt.preimage_mem_nhds hW), fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
      rw [hfrmG'_eq_lower q₁.1 q₁.2 hq₁.1, hfrmG'_eq_lower q₂.1 q₂.2 hq₂.1] at hEq
      have hpair := hWinj hq₁.2 hq₂.2 hEq
      have hv : (1 / 2 : ℝ) • q₁.2.1 = (1 / 2 : ℝ) • q₂.2.1 :=
        congrArg (fun a : SphereS2 × ClosedD2 => a.2.1) hpair
      exact Prod.ext (Prod.mk.inj hpair).1
        (Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) hv))
  let G' : AnnularCInfFramedSphere M ∅ :=
    { framing := ⟨frmG', hfrmG'_cont⟩
      disjoint_K := Set.disjoint_empty _
      locally_injective := hfrmG'_loc_inj
      extMap := extG'
      contMDiffOn_extMap := hextG'_cd
      extMap_eq := fun _ _ => rfl }
  -- Full bijective fderiv at EVERY `(w, v) : SphereS2 × ClosedD2`:
  have hG'_bij : ∀ (w : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G'.framing (w, v)) ∘ annularSphereLocalFramedMap4D G' w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))) := fun w v => by
    let z₀ := euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)
    by_cases hpos : 0 < w.1 2
    · have hw_ge : 0 ≤ w.1 2 := hpos.le
      have hcoord : sphereLocalCoord4D w = stereoInvPlus_Swarm w.1 := by
        unfold sphereLocalCoord4D stereoInvPlus_Swarm; rw [ite_eq_left hw_ge]
      let p : StandardHandle := (⟨sphereLocalCoord4D w, mem_closedBall_zero_iff.mpr (sphereLocalCoord4D_norm_le_one w)⟩,
        ⟨(1 / 2 : ℝ) • v.1, halfClosedD2_mem v⟩)
      have hEq_val : G'.framing (w, v) = C'.disc.extMap (handleToEuc4 p) := by
        change frmG' (w, v) = C'.disc.extMap (handleToEuc4 p)
        rw [hfrmG'_eq_upper w v hpos, C'.disc.extMap_eq]
        congr 1; exact Prod.ext (Subtype.ext hcoord.symm) rfl
      have hpt : scaleRightHalfCLE_Swarm z₀ = handleToEuc4 p := by
        ext i; fin_cases i <;> rfl
      have hev : annularSphereLocalFramedMap4D G' w =ᶠ[𝓝 z₀] C'.disc.extMap ∘ scaleRightHalfCLE_Swarm := by
        have h1 : ∀ᶠ z : Euc4 in 𝓝 z₀, ‖(euc4ToEuc2Prod z).1‖ < 1 :=
          (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).continuousAt.eventually
            (isOpen_Iio.preimage continuous_norm |>.mem_nhds (by
              change ‖(euc4ToEuc2Prod z₀).1‖ < 1
              rw [euc4ToEuc2Prod_euc2ProdToEuc4, hcoord]; exact stereoInvPlus_Swarm_norm_lt_one hpos))
        have h2 : ∀ᶠ z : Euc4 in 𝓝 z₀, ‖(euc4ToEuc2Prod z).2‖ < 3 / 2 :=
          (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous).continuousAt.eventually
            (isOpen_Iio.preimage continuous_norm |>.mem_nhds (by
              change ‖(euc4ToEuc2Prod z₀).2‖ < 3 / 2
              rw [euc4ToEuc2Prod_euc2ProdToEuc4]
              exact (mem_closedBall_zero_iff.mp v.2).trans_lt (by norm_num)))
        filter_upwards [h1, h2] with z hz1 hz2
        have hpar : sphereLocalParam4D w (euc4ToEuc2Prod z).1 = sphereS2HemispherePlus (euc4ToEuc2Prod z).1 := by
          unfold sphereLocalParam4D; rw [ite_eq_left hw_ge]
        have hmem : sphereS2HemispherePlus (euc4ToEuc2Prod z).1 ∈ SphereS2 := hPlus_mem _
        have hne : sphereS2HemispherePlus (euc4ToEuc2Prod z).1 ≠ 0 := hw_ne ⟨_, hmem⟩
        have hzpos : 0 < (unitVec3 (sphereS2HemispherePlus (euc4ToEuc2Prod z).1)) 2 := by
          rw [unitVec3_of_mem_sphere hmem]; exact (sphereS2HemispherePlus_z_iff _).1.mpr hz1
        change extG' (sphereLocalParam4D w (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) = _
        rw [hpar, hextG'_upper (sphereS2HemispherePlus (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) hne hzpos,
          unitVec3_of_mem_sphere hmem, stereoInvPlus_Swarm_hemispherePlus, satFiber_Swarm_half_eq hz2]
        rfl
      have hcd_C' : DifferentiableAt ℝ (chartAt Euc4 (C'.disc.extMap (handleToEuc4 p)) ∘ C'.disc.extMap) (handleToEuc4 p) := by
        have hc := (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (n := ∞) (x := C'.disc.extMap (handleToEuc4 p))).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))
        exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ C'.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      rw [hEq_val, (hev.fun_comp _).fderiv_eq]
      change Function.Bijective
        (fderiv ℝ ((chartAt Euc4 (C'.disc.extMap (handleToEuc4 p)) ∘ C'.disc.extMap) ∘ scaleRightHalfCLE_Swarm) z₀)
      rw [fderiv_comp z₀ (hpt.symm ▸ hcd_C') scaleRightHalfCLE_Swarm.differentiableAt,
        scaleRightHalfCLE_Swarm.hasFDerivAt.fderiv, hpt]
      exact (C'.bij_fderiv p).comp scaleRightHalfCLE_Swarm.bijective
    · push Not at hpos
      have hlt : w.1 2 < c_col := lt_of_le_of_lt hpos hc_col_pos
      let v' : ClosedD2 := ⟨(1 / 2 : ℝ) • v.1, halfClosedD2_mem v⟩
      have hEq_val : G'.framing (w, v) = G.framing (w, v') := hfrmG'_eq_lower w v hlt
      have hpt : scaleRightHalfCLE_Swarm z₀ = euc2ProdToEuc4 (sphereLocalCoord4D w, v'.1) := by
        ext i; fin_cases i <;> rfl
      have hev : annularSphereLocalFramedMap4D G' w =ᶠ[𝓝 z₀] annularSphereLocalFramedMap4D G w ∘ scaleRightHalfCLE_Swarm := by
        have h1 : ∀ᶠ z : Euc4 in 𝓝 z₀, (sphereLocalParam4D w (euc4ToEuc2Prod z).1) 2 < c_col :=
          ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp
            ((contDiff_sphereLocalParam4D w).continuous.comp (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous))).continuousAt.eventually
            (isOpen_Iio.mem_nhds (by
              change (sphereLocalParam4D w (euc4ToEuc2Prod z₀).1) 2 < c_col
              rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]; exact hlt))
        have h2 : ∀ᶠ z : Euc4 in 𝓝 z₀, ‖(euc4ToEuc2Prod z).2‖ < 3 / 2 :=
          (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous).continuousAt.eventually
            (isOpen_Iio.preimage continuous_norm |>.mem_nhds (by
              change ‖(euc4ToEuc2Prod z₀).2‖ < 3 / 2
              rw [euc4ToEuc2Prod_euc2ProdToEuc4]
              exact (mem_closedBall_zero_iff.mp v.2).trans_lt (by norm_num)))
        filter_upwards [h1, h2] with z hz1 hz2
        have hmem := sphereLocalParam4D_mem_sphere w (euc4ToEuc2Prod z).1
        have hne := hw_ne ⟨_, hmem⟩
        have hz1' : (unitVec3 (sphereLocalParam4D w (euc4ToEuc2Prod z).1)) 2 < c_col := by
          rwa [unitVec3_of_mem_sphere hmem]
        change extG' (sphereLocalParam4D w (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) = _
        rw [hextG'_lower (sphereLocalParam4D w (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) hne hz1',
          unitVec3_of_mem_sphere hmem, satFiber_Swarm_half_eq hz2]
        change G.extMap (sphereLocalParam4D w (euc4ToEuc2Prod z).1, (1 / 2 : ℝ) • (euc4ToEuc2Prod z).2) =
          G.extMap (sphereLocalParam4D w (euc4ToEuc2Prod (scaleRightHalfCLE_Swarm z)).1,
            (euc4ToEuc2Prod (scaleRightHalfCLE_Swarm z)).2)
        have hsc : euc4ToEuc2Prod (scaleRightHalfCLE_Swarm z) = ((euc4ToEuc2Prod z).1, (1 / 2 : ℝ) • (euc4ToEuc2Prod z).2) :=
          euc4ToEuc2Prod_euc2ProdToEuc4 _
        rw [hsc]
      have hcd_G : DifferentiableAt ℝ (chartAt Euc4 (G.framing (w, v')) ∘ annularSphereLocalFramedMap4D G w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v'.1)) := by
        have hptG : annularSphereLocalFramedMap4D G w (euc2ProdToEuc4 (sphereLocalCoord4D w, v'.1)) = G.framing (w, v') := by
          dsimp only [annularSphereLocalFramedMap4D, annularLocalFramedMap4D]
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord]; exact G.extMap_eq w v'
        have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (G.framing (w, v')))
            (annularSphereLocalFramedMap4D G w (euc2ProdToEuc4 (sphereLocalCoord4D w, v'.1))) := by
          rw [hptG]
          exact (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (n := ∞) (x := G.framing (w, v'))).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 (G.framing (w, v'))))
        exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _
          (contMDiff_annularSphereLocalFramedMap4D G w).contMDiffAt)).differentiableAt (by simp)
      rw [hEq_val, (hev.fun_comp _).fderiv_eq]
      change Function.Bijective
        (fderiv ℝ ((chartAt Euc4 (G.framing (w, v')) ∘ annularSphereLocalFramedMap4D G w) ∘ scaleRightHalfCLE_Swarm) z₀)
      rw [fderiv_comp z₀ (hpt.symm ▸ hcd_G) scaleRightHalfCLE_Swarm.differentiableAt,
        scaleRightHalfCLE_Swarm.hasFDerivAt.fderiv, hpt]
      exact (hG_bij w v').comp scaleRightHalfCLE_Swarm.bijective
  -- Upper hemisphere framing lands in `V_cap`:
  have hG'_upper_V : ∀ (w : SphereS2) (v : ClosedD2), 0 < w.1 2 → G'.framing (w, v) ∈ V_cap := fun w v hpos => by
    change frmG' (w, v) ∈ V_cap
    rw [hfrmG'_eq_upper w v hpos]
    let p : StandardHandle :=
      (⟨stereoInvPlus_Swarm w.1, mem_closedBall_zero_iff.mpr (stereoInvPlus_Swarm_norm_le_one hpos.le)⟩,
       ⟨(1 / 2 : ℝ) • v.1, halfClosedD2_mem v⟩)
    exact hC'_V ⟨p, mem_ball_zero_iff.mpr (stereoInvPlus_Swarm_norm_lt_one hpos), rfl⟩
  have hG'_south_core : ∀ w : SphereS2, w.1 2 ≤ 0 → G'.core w = G.core w := fun w hw => by
    change frmG' (w, ⟨0, mem_closedBall_self zero_le_one⟩) = G.framing (w, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hfrmG'_eq_lower w ⟨0, mem_closedBall_self zero_le_one⟩ (lt_of_le_of_lt hw hc_col_pos)]
    exact congrArg G.framing (Prod.ext rfl (Subtype.ext (smul_zero _)))
  have hG'_south_loc : annularSphereLocalCoreMap4D G' southPoleS2 =ᶠ[𝓝 (sphereLocalCoord4D southPoleS2)]
      annularSphereLocalCoreMap4D G southPoleS2 := by
    have h1 : ∀ᶠ u : Euc 2 in 𝓝 (sphereLocalCoord4D southPoleS2),
        (sphereLocalParam4D southPoleS2 u) 2 < c_col :=
      ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp (contDiff_sphereLocalParam4D southPoleS2).continuous).continuousAt.eventually
        (isOpen_Iio.mem_nhds (by
          change (sphereLocalParam4D southPoleS2 (sphereLocalCoord4D southPoleS2)) 2 < c_col
          rw [sphereLocalParam4D_apply_coord]; change (-1 : ℝ) < c_col; linarith))
    filter_upwards [h1] with u hu
    have hmem := sphereLocalParam4D_mem_sphere southPoleS2 u
    have hne := hw_ne ⟨_, hmem⟩
    have hu' : (unitVec3 (sphereLocalParam4D southPoleS2 u)) 2 < c_col := by rwa [unitVec3_of_mem_sphere hmem]
    change extG' (sphereLocalParam4D southPoleS2 u, 0) = G.extMap (sphereLocalParam4D southPoleS2 u, 0)
    rw [hextG'_lower (sphereLocalParam4D southPoleS2 u, 0) hne hu', unitVec3_of_mem_sphere hmem, smul_zero,
      satFiber_Swarm_eq_self (by simp; norm_num)]
  -- Helper: on `{w | 0 < w.1 2}`, `annularSphereLocalCoreMap4D G' w` agrees near `sphereLocalCoord4D w` with `C'.disc`'s core map!
  have hG'_upper_core_loc : ∀ w : SphereS2, 0 < w.1 2 →
      annularSphereLocalCoreMap4D G' w =ᶠ[𝓝 (sphereLocalCoord4D w)]
        (fun u : Euc 2 => C'.disc.extMap (euc2ProdToEuc4 (u, 0))) := fun w hpos => by
    have hge : 0 ≤ w.1 2 := hpos.le
    have hcoord : sphereLocalCoord4D w = stereoInvPlus_Swarm w.1 := by
      unfold sphereLocalCoord4D stereoInvPlus_Swarm; rw [ite_eq_left hge]
    have h1 : ∀ᶠ u : Euc 2 in 𝓝 (sphereLocalCoord4D w), ‖u‖ < 1 :=
      (isOpen_Iio.preimage continuous_norm).mem_nhds (by rw [hcoord]; exact stereoInvPlus_Swarm_norm_lt_one hpos)
    filter_upwards [h1] with u hu
    have hpar : sphereLocalParam4D w u = sphereS2HemispherePlus u := by
      unfold sphereLocalParam4D; rw [ite_eq_left hge]
    have hmem := hPlus_mem u
    have hne := hw_ne ⟨_, hmem⟩
    have hzpos : 0 < (unitVec3 (sphereS2HemispherePlus u)) 2 := by
      rw [unitVec3_of_mem_sphere hmem]; exact (sphereS2HemispherePlus_z_iff u).1.mpr hu
    change extG' (sphereLocalParam4D w u, 0) = C'.disc.extMap (euc2ProdToEuc4 (u, 0))
    rw [hpar, hextG'_upper (sphereS2HemispherePlus u, 0) hne hzpos, unitVec3_of_mem_sphere hmem,
      stereoInvPlus_Swarm_hemispherePlus, smul_zero, satFiber_Swarm_eq_self (by simp; norm_num)]
  have hG'_upper_core : ∀ (w : SphereS2) (hpos : 0 < w.1 2),
      G'.core w = C'.disc.core ⟨stereoInvPlus_Swarm w.1, mem_closedBall_zero_iff.mpr
        (stereoInvPlus_Swarm_norm_le_one hpos.le)⟩ := fun w hpos => by
    change frmG' (w, ⟨0, mem_closedBall_self zero_le_one⟩) =
      C'.disc.framing (⟨stereoInvPlus_Swarm w.1, mem_closedBall_zero_iff.mpr
        (stereoInvPlus_Swarm_norm_le_one hpos.le)⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hfrmG'_eq_upper w ⟨0, mem_closedBall_self zero_le_one⟩ hpos]
    exact congrArg C'.disc.framing (Prod.ext rfl (Subtype.ext (smul_zero _)))
  -- Self-intersections: strictly in `{0 < w.1 2}`, finite, transverse!
  have hG'_self_pos : ∀ w₁ w₂ : SphereS2, w₁ ≠ w₂ → G'.core w₁ = G'.core w₂ →
      0 < w₁.1 2 ∧ 0 < w₂.1 2 := fun w₁ w₂ hne hEq => by
    by_cases h1 : 0 < w₁.1 2
    · by_cases h2 : 0 < w₂.1 2
      · exact ⟨h1, h2⟩
      · push Not at h2
        have hm1 : G'.core w₁ ∈ V_cap := hG'_upper_V w₁ ⟨0, mem_closedBall_self zero_le_one⟩ h1
        have hm2 : G'.core w₂ ∈ G.framing '' ({w : SphereS2 | w.1 2 ≤ 0} ×ˢ Set.univ) := by
          rw [hG'_south_core w₂ h2]; exact ⟨(w₂, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨h2, trivial⟩, rfl⟩
        exact (Set.disjoint_left.mp hV_disj_south hm1 (hEq ▸ hm2)).elim
    · push Not at h1
      by_cases h2 : 0 < w₂.1 2
      · have hm2 : G'.core w₂ ∈ V_cap := hG'_upper_V w₂ ⟨0, mem_closedBall_self zero_le_one⟩ h2
        have hm1 : G'.core w₁ ∈ G.framing '' ({w : SphereS2 | w.1 2 ≤ 0} ×ˢ Set.univ) := by
          rw [hG'_south_core w₁ h1]; exact ⟨(w₁, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨h1, trivial⟩, rfl⟩
        exact (Set.disjoint_left.mp hV_disj_south hm2 (hEq.symm ▸ hm1)).elim
      · push Not at h2
        rw [hG'_south_core w₁ h1, hG'_south_core w₂ h2] at hEq
        have hpair := hG_south_inj
          (show (w₁, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ {w : SphereS2 | w.1 2 ≤ 0} ×ˢ Set.univ from ⟨h1, trivial⟩)
          (show (w₂, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ {w : SphereS2 | w.1 2 ≤ 0} ×ˢ Set.univ from ⟨h2, trivial⟩)
          hEq
        exact (hne (congrArg Prod.fst hpair)).elim
  have hG'_self_fin : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ G'.core p.1 = G'.core p.2}.Finite := by
    let φ : ClosedD2 × ClosedD2 → SphereS2 × SphereS2 := fun q =>
      (⟨sphereS2HemispherePlus q.1.1, hPlus_mem q.1.1⟩, ⟨sphereS2HemispherePlus q.2.1, hPlus_mem q.2.1⟩)
    refine (hC'_self_fin.image φ).subset ?_
    rintro ⟨w₁, w₂⟩ ⟨hne, hEq⟩
    obtain ⟨h1, h2⟩ := hG'_self_pos w₁ w₂ hne hEq
    let u₁ : ClosedD2 := ⟨stereoInvPlus_Swarm w₁.1, mem_closedBall_zero_iff.mpr (stereoInvPlus_Swarm_norm_le_one h1.le)⟩
    let u₂ : ClosedD2 := ⟨stereoInvPlus_Swarm w₂.1, mem_closedBall_zero_iff.mpr (stereoInvPlus_Swarm_norm_le_one h2.le)⟩
    refine ⟨(u₁, u₂), ⟨?_, ?_⟩, ?_⟩
    · intro hu; apply hne; apply Subtype.ext
      have hu' : stereoInvPlus_Swarm w₁.1 = stereoInvPlus_Swarm w₂.1 := congrArg Subtype.val hu
      have := congrArg sphereS2HemispherePlus hu'
      rwa [sphereS2HemispherePlus_stereoInvPlus_Swarm (by linarith),
        sphereS2HemispherePlus_stereoInvPlus_Swarm (by linarith)] at this
    · rw [← hG'_upper_core w₁ h1, ← hG'_upper_core w₂ h2]; exact hEq
    · exact Prod.ext (Subtype.ext (sphereS2HemispherePlus_stereoInvPlus_Swarm (by linarith)))
        (Subtype.ext (sphereS2HemispherePlus_stereoInvPlus_Swarm (by linarith)))
  have hG'_self_tr : ∀ w₁ w₂ : SphereS2, w₁ ≠ w₂ → G'.core w₁ = G'.core w₂ →
      0 < w₁.1 2 ∧ 0 < w₂.1 2 ∧
      IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D G' w₁) (annularSphereLocalCoreMap4D G' w₂)
        (sphereLocalCoord4D w₁) (sphereLocalCoord4D w₂) := fun w₁ w₂ hne hEq => by
    obtain ⟨h1, h2⟩ := hG'_self_pos w₁ w₂ hne hEq
    refine ⟨h1, h2, ?_⟩
    rw [isManifoldTransverseAt_congr_left_Swarm (hG'_upper_core_loc w₁ h1),
      isManifoldTransverseAt_congr_right_Swarm (hG'_upper_core_loc w₂ h2)]
    have hc1 : sphereLocalCoord4D w₁ = stereoInvPlus_Swarm w₁.1 := by
      unfold sphereLocalCoord4D stereoInvPlus_Swarm; rw [ite_eq_left h1.le]
    have hc2 : sphereLocalCoord4D w₂ = stereoInvPlus_Swarm w₂.1 := by
      unfold sphereLocalCoord4D stereoInvPlus_Swarm; rw [ite_eq_left h2.le]
    have hne_c : sphereLocalCoord4D w₁ ≠ sphereLocalCoord4D w₂ := fun h => hne (Subtype.ext (by
      rw [hc1, hc2] at h
      have := congrArg sphereS2HemispherePlus h
      rwa [sphereS2HemispherePlus_stereoInvPlus_Swarm (by linarith),
        sphereS2HemispherePlus_stereoInvPlus_Swarm (by linarith)] at this))
    exact hC'_self_tr (sphereLocalCoord4D w₁) (mem_closedBall_zero_iff.mpr (sphereLocalCoord4D_norm_le_one w₁))
      (sphereLocalCoord4D w₂) (mem_closedBall_zero_iff.mpr (sphereLocalCoord4D_norm_le_one w₂)) hne_c
  -- Intersections with `E l` on `KE l`: strictly in `{0 < w.1 2}`, finite, transverse!
  have hG'_E_pos : ∀ (l : Fin L) (w : SphereS2) (y : Euc 2), y ∈ KE l → G'.core w = E l y → 0 < w.1 2 := by
    intro l w y hy hEq
    by_contra hle; push Not at hle
    have hmem : E l y ∈ G.framing '' ({w : SphereS2 | w.1 2 ≤ 0} ×ˢ Set.univ) := by
      rw [← hEq, hG'_south_core w hle]; exact ⟨(w, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hle, trivial⟩, rfl⟩
    exact Set.disjoint_left.mp (hE_disj_south l) ⟨y, hy, rfl⟩ hmem
  have hG'_E_fin : ∀ l : Fin L, {p : SphereS2 × Euc 2 | p.2 ∈ KE l ∧ G'.core p.1 = E l p.2}.Finite := fun l => by
    let φ : ClosedD2 × Euc 2 → SphereS2 × Euc 2 := fun q =>
      (⟨sphereS2HemispherePlus q.1.1, hPlus_mem q.1.1⟩, q.2)
    refine ((hC'_E_fin l).image φ).subset ?_
    rintro ⟨w, y⟩ ⟨hy, hEq⟩
    have h1 := hG'_E_pos l w y hy hEq
    let u : ClosedD2 := ⟨stereoInvPlus_Swarm w.1, mem_closedBall_zero_iff.mpr (stereoInvPlus_Swarm_norm_le_one h1.le)⟩
    refine ⟨(u, y), ⟨hy, (hG'_upper_core w h1).symm.trans hEq⟩, ?_⟩
    exact Prod.ext (Subtype.ext (sphereS2HemispherePlus_stereoInvPlus_Swarm (by linarith))) rfl
  have hG'_E_tr : ∀ (l : Fin L) (w : SphereS2) (y : Euc 2), y ∈ KE l → G'.core w = E l y →
      0 < w.1 2 ∧
      IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D G' w) (E l) (sphereLocalCoord4D w) y := fun l w y hy hEq => by
    have h1 := hG'_E_pos l w y hy hEq
    refine ⟨h1, ?_⟩
    rw [isManifoldTransverseAt_congr_left_Swarm (hG'_upper_core_loc w h1)]
    exact hC'_E_tr l (sphereLocalCoord4D w) (mem_closedBall_zero_iff.mpr (sphereLocalCoord4D_norm_le_one w)) y hy
  exact ⟨G', hG'_bij, fun w v hw => hfrmG'_eq_lower w v (lt_of_le_of_lt hw hc_col_pos),
    hG'_south_core, hG'_south_loc, hG'_upper_V, hG'_self_fin, hG'_self_tr, hG'_E_fin, hG'_E_tr⟩

end UpperHemispherePerturb

#print axioms exists_perturbation_upperHemisphere_annular_4d

/-! ## Section 2: Generic Paired Partner Spheres (`Step3GenericPairedPartners_Swarm`) -/

section GenericPairedPartners

private lemma exists_uniform_fiber_ball_Swarm
    {S : Set SphereS2} (hS : IsCompact S)
    {U : Set (SphereS2 × ClosedD2)} (hU : IsOpen U)
    (h : ∀ w ∈ S, (w, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ U) :
    ∃ ρ > 0, ∀ w ∈ S, ∀ v : ClosedD2, ‖v.1‖ < ρ → (w, v) ∈ U := by
  let z₀ : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hc : IsCompact (S ×ˢ ({z₀} : Set ClosedD2)) := hS.prod isCompact_singleton
  have hsub : S ×ˢ ({z₀} : Set ClosedD2) ⊆ U := by
    rintro ⟨w, v⟩ ⟨hw, hv⟩
    have hv' : v = z₀ := Set.mem_singleton_iff.mp hv
    subst hv'
    exact h w hw
  obtain ⟨ρ, hρ, hthick⟩ := hc.exists_thickening_subset_open hU hsub
  refine ⟨ρ, hρ, fun w hw v hv => hthick ?_⟩
  rw [Metric.mem_thickening_iff]
  refine ⟨(w, z₀), ⟨hw, Set.mem_singleton _⟩, ?_⟩
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  simpa [z₀, Subtype.dist_eq, dist_eq_norm] using hv

private lemma manifoldTransverseSign4D_ne_zero_of_isManifoldTransverseAt_Swarm
    {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α β : Euc 2 → M} {x y : Euc 2}
    (hEq : α x = β y) (htr : IsManifoldTransverseAt 4 α β x y) :
    manifoldTransverseSign4D orient α β x y ≠ 0 := by
  let e := chartAt Euc4 (α x)
  have hcs := orient.chartSign_eq_pm_one e
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (α x)) (α x) (mem_chart_source _ _)
  have hcs_ne : orient.chartSign e (α x) ≠ 0 := by rcases hcs with h | h <;> simp [h]
  have hdet : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ α) (e ∘ β) x y).toLinearMap ≠ 0 :=
    (transverseDiffMap_det_ne_zero_iff (show 2 + 2 = 4 by norm_num) (e ∘ α) (e ∘ β) x y).mpr (htr hEq)
  unfold manifoldTransverseSign4D transverseSign
  dsimp only
  change orient.chartSign e (α x) * (if 0 < LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ α) (e ∘ β) x y).toLinearMap then 1
    else if LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ α) (e ∘ β) x y).toLinearMap < 0 then -1 else 0) ≠ 0
  rcases lt_or_gt_of_ne hdet with hlt | hgt
  · simp [hlt, not_lt_of_ge hlt.le, hcs_ne]
  · simp [hgt, hcs_ne]

private lemma isManifoldTransverseAt_symm_Swarm
    {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α β : Euc 2 → M} {x y : Euc 2}
    (hEq : α x = β y) (htr : IsManifoldTransverseAt 4 α β x y) :
    IsManifoldTransverseAt 4 β α y x := by
  have hne := manifoldTransverseSign4D_ne_zero_of_isManifoldTransverseAt_Swarm orient hEq htr
  rw [← manifoldTransverseSign4D_swap_s3b orient hEq] at hne
  exact isManifoldTransverseAt_of_sign_ne_zero_A7 orient hne

private lemma dist_southPoleS2_sq_Swarm (w : SphereS2) :
    dist w southPoleS2 ^ 2 = 2 * (1 + w.1 2) := by
  have hsq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hs0 : southPoleS2.1 0 = 0 := by norm_num [southPoleS2]
  have hs1 : southPoleS2.1 1 = 0 := by norm_num [southPoleS2]
  have hs2 : southPoleS2.1 2 = -1 := by norm_num [southPoleS2]
  rw [Subtype.dist_eq, dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, hs0, hs1, hs2, Real.norm_eq_abs, sq_abs]
  nlinarith

private lemma mobiusBoostZ_z_sub_mu_Swarm {μ : ℝ} (hμ : |μ| < 1) (w : SphereS2) :
    (mobiusBoostZ μ w.1) 2 - μ = w.1 2 * (1 - μ ^ 2) / (1 + μ * w.1 2) := by
  have hd : 0 < 1 + μ * w.1 2 := mobiusBoostZ_denom_pos hμ
  change (w.1 2 + μ) / (1 + μ * w.1 2) - μ = _
  have h : (w.1 2 + μ) / (1 + μ * w.1 2) - μ = ((w.1 2 + μ) - μ * (1 + μ * w.1 2)) / (1 + μ * w.1 2) := by
    rw [sub_div, mul_div_cancel_right₀ _ hd.ne']
  rw [h]; congr 1; ring

private lemma mobiusBoostZ_southPole_Swarm {μ : ℝ} (hμ : |μ| < 1) :
    mobiusBoostZ μ southPoleS2.1 = southPoleS2.1 := by
  have hd : 1 + μ * (-1 : ℝ) ≠ 0 := by have := abs_lt.mp hμ; linarith
  ext i; fin_cases i
  · simp [mobiusBoostZ, southPoleS2]
  · simp [mobiusBoostZ, southPoleS2]
  · change (-1 + μ) / (1 + μ * (-1)) = -1
    rw [div_eq_iff hd]; ring

private lemma annular_plus_minus_coreMap_Swarm
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (G : AnnularCInfFramedSphere M ∅) :
    ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun u : Euc 2 => G.extMap (sphereS2HemispherePlus u, 0)) ∧
    ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun u : Euc 2 => G.extMap (sphereS2HemisphereMinusOriented u, 0)) := by
  have hp : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
      (fun u : Euc 2 => G.extMap (sphereS2HemispherePlus u, 0)) :=
    G.contMDiffOn_extMap.comp_contMDiff
      ((contDiff_sphereS2HemispherePlus.prodMk contDiff_const).contMDiff)
      (fun u => mem_annularSphereDomain_of_sphere ⟨_, sphereS2HemispherePlus_mem_sphere u⟩ _)
  have hm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
      (fun u : Euc 2 => G.extMap (sphereS2HemisphereMinusOriented u, 0)) :=
    G.contMDiffOn_extMap.comp_contMDiff
      ((contDiff_sphereS2HemisphereMinusOriented.prodMk contDiff_const).contMDiff)
      (fun u => mem_annularSphereDomain_of_sphere ⟨_, sphereS2HemisphereMinusOriented_mem_sphere u⟩ _)
  exact ⟨hp, hm⟩

private lemma annular_coreMap_eq_plus_of_nonneg_Swarm
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (G : AnnularCInfFramedSphere M ∅) {w : SphereS2} (hw : 0 ≤ w.1 2) :
    annularSphereLocalCoreMap4D G w = fun u : Euc 2 => G.extMap (sphereS2HemispherePlus u, 0) := by
  funext u
  change G.extMap (sphereLocalParam4D w u, 0) = _
  unfold sphereLocalParam4D; rw [ite_eq_left hw]

private lemma annular_coreMap_eq_minus_of_neg_Swarm
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (G : AnnularCInfFramedSphere M ∅) {w : SphereS2} (hw : w.1 2 < 0) :
    annularSphereLocalCoreMap4D G w = fun u : Euc 2 => G.extMap (sphereS2HemisphereMinusOriented u, 0) := by
  funext u
  change G.extMap (sphereLocalParam4D w u, 0) = _
  unfold sphereLocalParam4D; rw [ite_eq_right (not_le_of_gt hw)]

private lemma annular_core_eq_extMap_zero_Swarm
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (G : AnnularCInfFramedSphere M ∅) (w : SphereS2) :
    G.core w = G.extMap (sphereLocalParam4D w (sphereLocalCoord4D w), 0) := by
  rw [sphereLocalParam4D_apply_coord]
  exact (G.extMap_eq w ⟨0, mem_closedBall_self zero_le_one⟩).symm

/-- Step A + B + C: Align, separate, shrink, and Möbius-boost the attaching-sphere duals into
locally finite carriers `W0 k` and pairwise-disjoint pole neighborhoods `B' k` satisfying
all hypotheses of `exists_perturbation_upperHemisphere_annular_4d`. -/
private theorem exists_step3_boostedSeparatedPartners_Swarm
    {M : Type} [MetricSpace M] [SecondCountableTopology M] [LocallyCompactSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {ι κ : Type}
    {belt : ι → AnnularCInfFramedSphere M ∅}
    {att : κ → AnnularCInfFramedSphere M ∅}
    {perm : ι ≃ κ} {p : ι → M}
    (D : Step3GeometricDualPackage_A7 belt att)
    (Col : Step3OuterCollarAvoidingDuals_A7 perm p D)
    (hreg : ∀ (j : κ) (w : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((D.dual (Sum.inr j)).framing (w, v)) ∘
        annularSphereLocalFramedMap4D (D.dual (Sum.inr j)) w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))))
    (hatt_inj : ∀ j : κ, Function.Injective (att j).core)
    {K_D : Set M} {b_D : Col.χ → FramedDiskBoundary M K_D}
    (discCInf : ∀ l : Col.χ, CInfFramedDisc (b_D l))
    (hdisc_lf : LocallyFinite (fun l => Set.range (discCInf l).core))
    (hdisc_disj_sph : ∀ l i, Disjoint (Set.range (discCInf l).core)
      (Set.range (SmoothOuterCollarSystem.sph belt att i).core)) :
    let Ocol : Set M := ⋃ l, closure (Col.C.φ l '' whitneyModelOuterThickOpen)
    let Osph : Set M := ⋃ i, Set.range (SmoothOuterCollarSystem.sph belt att i).core
    ∃ (W0 B' : Col.χ → Set M) (G_boost : Col.χ → AnnularCInfFramedSphere M ∅) (x_hit : Col.χ → SphereS2),
      (∀ k, IsOpen (W0 k)) ∧ (∀ k, IsCompact (closure (W0 k))) ∧
      LocallyFinite (fun k => closure (W0 k)) ∧
      (∀ k, IsOpen (B' k)) ∧ (∀ k, IsCompact (closure (B' k))) ∧
      Pairwise (Disjoint on fun k => closure (B' k)) ∧
      LocallyFinite (fun k => closure (B' k)) ∧
      (∀ k, closure (B' k) ⊆ W0 k ∩ Ocolᶜ ∩ (⋃ l, Set.range (discCInf l).core)ᶜ) ∧
      (∀ k (w : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((G_boost k).framing (w, v)) ∘
          annularSphereLocalFramedMap4D (G_boost k) w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) ∧
      (∀ k, Set.range (G_boost k).framing ⊆ W0 k ∩ Ocolᶜ ∩
        (⋃ k' : {k' : Col.χ // k' ≠ k}, closure (B' k'.1))ᶜ) ∧
      (∀ k, (att (Col.pairY k)).core (x_hit k) = (G_boost k).core southPoleS2) ∧
      (∀ k (i : ι ⊕ κ), i ≠ Sum.inr (Col.pairY k) →
        (G_boost k).core southPoleS2 ∉ Set.range (SmoothOuterCollarSystem.sph belt att i).core) ∧
      (∀ k w, (G_boost k).core w ∈ Osph → w = southPoleS2) ∧
      (∀ k, manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (att (Col.pairY k)) (x_hit k))
        (annularSphereLocalCoreMap4D (G_boost k) southPoleS2)
        (sphereLocalCoord4D (x_hit k)) (sphereLocalCoord4D southPoleS2) ≠ 0) ∧
      (∀ k, Set.InjOn (G_boost k).framing ({w : SphereS2 | w.1 2 ≤ 0} ×ˢ Set.univ)) ∧
      (∀ k, Disjoint ((G_boost k).framing '' ({w : SphereS2 | 0 < w.1 2} ×ˢ Set.univ))
        ((G_boost k).framing '' ({w : SphereS2 | w.1 2 ≤ 0} ×ˢ Set.univ))) ∧
      (∀ k, (G_boost k).framing '' ({w : SphereS2 | w.1 2 ≤ 0} ×ˢ Set.univ) ⊆ B' k) ∧
      (∀ k (w : SphereS2) (v : ClosedD2), 0 ≤ w.1 2 → (G_boost k).framing (w, v) ∉ Osph) := by
  classical
  let : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let z₀ : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  let Ocol : Set M := ⋃ l, closure (Col.C.φ l '' whitneyModelOuterThickOpen)
  let Osph : Set M := ⋃ i, Set.range (SmoothOuterCollarSystem.sph belt att i).core
  let Odisc : Set M := ⋃ l, Set.range (discCInf l).core
  have hOcol_cl : IsClosed Ocol := Col.C.φ_lf.closure.isClosed_iUnion fun _ => isClosed_closure
  have hsf_lf : LocallyFinite (fun i => Set.range (SmoothOuterCollarSystem.sph belt att i).core) :=
    D.sph_framing_lf.subset fun i => (SmoothOuterCollarSystem.sph belt att i).range_core_subset
  have hOsph_cl : IsClosed Osph := hsf_lf.isClosed_iUnion fun i =>
    (isCompact_range (SmoothOuterCollarSystem.sph belt att i).core.continuous).isClosed
  have hOdisc_cl : IsClosed Odisc := hdisc_lf.isClosed_iUnion fun l =>
    (isCompact_range (discCInf l).core.continuous).isClosed
  -- Step A: For each `j : κ`, align `D.dual (Sum.inr j)` to `southPoleS2`, narrow off `Ocol`,
  -- offset-align, and obtain `ρ_al j` from `exists_step3_alignedPartner_poleHits_4d`.
  have hstepA : ∀ j : κ, ∃ (g_al : AnnularCInfFramedSphere M ∅) (ρ_al : ℝ),
      Set.range g_al.framing ⊆ Set.range (D.dual (Sum.inr j)).framing ∧
      (∀ (w : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g_al.framing (w, v)) ∘ annularSphereLocalFramedMap4D g_al w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) ∧
      0 < ρ_al ∧ ρ_al ≤ 1 / 4 ∧
      (∀ (v : ClosedD2), ‖v.1‖ < ρ_al → ∀ w : SphereS2,
        g_al.framing (w, v) ∈ Set.range (att j).core ↔ w = southPoleS2) ∧
      (∀ (v : ClosedD2), ‖v.1‖ < ρ_al → ∀ w : SphereS2,
        g_al.framing (w, v) ∉ ((⋃ i : {i : ι ⊕ κ // i ≠ Sum.inr j},
          Set.range (SmoothOuterCollarSystem.sph belt att i.1).core) ∪ Ocol)) ∧
      Set.InjOn (fun v : ClosedD2 => g_al.framing (southPoleS2, v)) {v | ‖v.1‖ < ρ_al} ∧
      (∀ (v : Euc 2), ‖v‖ < ρ_al → ∀ (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1),
        let Gv := g_al.shiftFrame v r hr hb
        (∃! x : SphereS2, (att j).core x = Gv.core southPoleS2) ∧
        ∀ x : SphereS2, (att j).core x = Gv.core southPoleS2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att j) x)
            (annularSphereLocalCoreMap4D Gv southPoleS2) (sphereLocalCoord4D x)
            (sphereLocalCoord4D southPoleS2) ≠ 0) := by
    intro j
    obtain ⟨Φ, hΦ⟩ := exists_so3ToSouthPoleDiffeo (D.pole (Sum.inr j))
    let g₀ := (D.dual (Sum.inr j)).reparamS2 Φ
    have hg₀_reg := (D.dual (Sum.inr j)).reparamS2_bijective_fderiv Φ (hreg j)
    have hg₀_hit : (att j).core (D.s_dual (Sum.inr j)) = g₀.core southPoleS2 := by
      rw [AnnularCInfFramedSphere.reparamS2_core, hΦ]
      exact D.hit (Sum.inr j)
    have hg₀_uniq : ∀ w : SphereS2, g₀.core w ∈ Osph → w = southPoleS2 := by
      intro w hw
      apply Φ.toHomeomorph.injective
      rw [hΦ]
      exact D.unique_hit_sph (Sum.inr j) _ hw
    have hg₀_tr : manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (att j) (D.s_dual (Sum.inr j)))
        (annularSphereLocalCoreMap4D g₀ southPoleS2)
        (sphereLocalCoord4D (D.s_dual (Sum.inr j))) (sphereLocalCoord4D southPoleS2) ≠ 0 := by
      have hzero : sphereS2HemispherePlus 0 = Core.northPoleS2.1 := by
        ext i; fin_cases i <;> simp [sphereS2HemispherePlus, Core.northPoleS2, stereoDenom]
      have hs0 : (⟨sphereReflectTo (D.s_dual (Sum.inr j)) (sphereS2HemispherePlus 0),
          sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere 0)⟩ : SphereS2) = D.s_dual (Sum.inr j) :=
        Subtype.ext (by change sphereReflectTo _ (sphereS2HemispherePlus 0) = _; rw [hzero, sphereReflectTo_northPole])
      have hp0 : (⟨sphereReflectTo (D.pole (Sum.inr j)) (sphereS2HemispherePlus 0),
          sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere 0)⟩ : SphereS2) = D.pole (Sum.inr j) :=
        Subtype.ext (by change sphereReflectTo _ (sphereS2HemispherePlus 0) = _; rw [hzero, sphereReflectTo_northPole])
      have hs0_v : sphereReflectTo (D.s_dual (Sum.inr j)) (sphereS2HemispherePlus 0) = (D.s_dual (Sum.inr j)).1 :=
        congrArg Subtype.val hs0
      have hp0_v : sphereReflectTo (D.pole (Sum.inr j)) (sphereS2HemispherePlus 0) = (D.pole (Sum.inr j)).1 :=
        congrArg Subtype.val hp0
      have hEq0 : (att j).extMap (sphereReflectTo (D.s_dual (Sum.inr j)) (sphereS2HemispherePlus 0), 0) =
          (D.dual (Sum.inr j)).extMap (sphereReflectTo (D.pole (Sum.inr j)) (sphereS2HemispherePlus 0), 0) := by
        have h1 : (att j).extMap (sphereReflectTo (D.s_dual (Sum.inr j)) (sphereS2HemispherePlus 0), 0) =
            (att j).core (D.s_dual (Sum.inr j)) := by
          rw [hs0_v]; exact (att j).extMap_eq _ z₀
        have h2 : (D.dual (Sum.inr j)).extMap (sphereReflectTo (D.pole (Sum.inr j)) (sphereS2HemispherePlus 0), 0) =
            (D.dual (Sum.inr j)).core (D.pole (Sum.inr j)) := by
          rw [hp0_v]; exact (D.dual (Sum.inr j)).extMap_eq _ z₀
        rw [h1, h2]; exact D.hit (Sum.inr j)
      have hne0 : manifoldTransverseSign4D orient
          (fun u => (att j).extMap (sphereReflectTo (D.s_dual (Sum.inr j)) (sphereS2HemispherePlus u), 0))
          (fun v => (D.dual (Sum.inr j)).extMap (sphereReflectTo (D.pole (Sum.inr j)) (sphereS2HemispherePlus v), 0))
          0 0 ≠ 0 :=
        manifoldTransverseSign4D_ne_zero_of_isManifoldTransverseAt_Swarm orient hEq0 (D.transverse (Sum.inr j))
      obtain ⟨ε₁, hε₁, hsign₁⟩ := annular_sphere_plus_constant_sign_S3 (D.s_dual (Sum.inr j))
      obtain ⟨ε₂, hε₂, hsign₂⟩ := annular_sphere_plus_constant_sign_S3 (D.pole (Sum.inr j))
      have h1_eq : (att j).core ⟨sphereReflectTo (D.s_dual (Sum.inr j)) (sphereS2HemispherePlus 0),
          sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere 0)⟩ =
          (D.dual (Sum.inr j)).extMap (sphereReflectTo (D.pole (Sum.inr j)) (sphereS2HemispherePlus 0), 0) := by
        rw [hs0, ← hEq0, hs0_v]; exact ((att j).extMap_eq _ z₀).symm
      have hs1 := hsign₁ orient (att j) (fun v => (D.dual (Sum.inr j)).extMap (sphereReflectTo (D.pole (Sum.inr j)) (sphereS2HemispherePlus v), 0)) 0 0 h1_eq
      rw [hs0] at hs1
      rw [hs1] at hne0
      have hne1 : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att j) (D.s_dual (Sum.inr j)))
          (fun v => (D.dual (Sum.inr j)).extMap (sphereReflectTo (D.pole (Sum.inr j)) (sphereS2HemispherePlus v), 0))
          (sphereLocalCoord4D (D.s_dual (Sum.inr j))) 0 ≠ 0 := right_ne_zero_of_mul hne0
      have hEq1 : annularSphereLocalCoreMap4D (att j) (D.s_dual (Sum.inr j)) (sphereLocalCoord4D (D.s_dual (Sum.inr j))) =
          (D.dual (Sum.inr j)).extMap (sphereReflectTo (D.pole (Sum.inr j)) (sphereS2HemispherePlus 0), 0) := by
        rw [annularSphereLocalCoreMap4D_apply_coord, hp0_v, (D.dual (Sum.inr j)).extMap_eq _ z₀]
        exact D.hit (Sum.inr j)
      rw [← manifoldTransverseSign4D_swap_s3b orient hEq1] at hne1
      have h2_eq : (D.dual (Sum.inr j)).core ⟨sphereReflectTo (D.pole (Sum.inr j)) (sphereS2HemispherePlus 0),
          sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere 0)⟩ =
          annularSphereLocalCoreMap4D (att j) (D.s_dual (Sum.inr j)) (sphereLocalCoord4D (D.s_dual (Sum.inr j))) := by
        rw [hp0, annularSphereLocalCoreMap4D_apply_coord]; exact (D.hit (Sum.inr j)).symm
      have hs2 := hsign₂ orient (D.dual (Sum.inr j)) (annularSphereLocalCoreMap4D (att j) (D.s_dual (Sum.inr j)))
        0 (sphereLocalCoord4D (D.s_dual (Sum.inr j))) h2_eq
      rw [hp0] at hs2
      rw [hs2] at hne1
      have hne2 : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (D.dual (Sum.inr j)) (D.pole (Sum.inr j)))
          (annularSphereLocalCoreMap4D (att j) (D.s_dual (Sum.inr j)))
          (sphereLocalCoord4D (D.pole (Sum.inr j))) (sphereLocalCoord4D (D.s_dual (Sum.inr j))) ≠ 0 :=
        right_ne_zero_of_mul hne1
      have hEq2 : annularSphereLocalCoreMap4D (D.dual (Sum.inr j)) (D.pole (Sum.inr j)) (sphereLocalCoord4D (D.pole (Sum.inr j))) =
          annularSphereLocalCoreMap4D (att j) (D.s_dual (Sum.inr j)) (sphereLocalCoord4D (D.s_dual (Sum.inr j))) := by
        rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]
        exact (D.hit (Sum.inr j)).symm
      rw [← manifoldTransverseSign4D_swap_s3b orient hEq2] at hne2
      have hre := manifoldTransverseSign4D_annular_reparamS2_right orient
        (annularSphereLocalCoreMap4D (att j) (D.s_dual (Sum.inr j))) (D.dual (Sum.inr j)) Φ
        (sphereLocalCoord4D (D.s_dual (Sum.inr j))) southPoleS2
        (by rw [annularSphereLocalCoreMap4D_apply_coord, hΦ]; exact D.hit (Sum.inr j))
      rw [hΦ] at hre
      rwa [hre]
    obtain ⟨_, g_al, _, _, hcore_al, hloc_al, hsub_al, hreg_al, hfixed_al, _⟩ :=
      exists_step3_offsetAlignedPartner_4d orient (att j) g₀ hg₀_reg (D.s_dual (Sum.inr j)) hg₀_hit hg₀_tr
    let Bad_j : Set M := (⋃ i : {i : ι ⊕ κ // i ≠ Sum.inr j},
      Set.range (SmoothOuterCollarSystem.sph belt att i.1).core) ∪ Ocol
    have hBad_cl : IsClosed Bad_j :=
      ((hsf_lf.comp_injective (g := (Subtype.val : {i : ι ⊕ κ // i ≠ Sum.inr j} → ι ⊕ κ))
        Subtype.val_injective).isClosed_iUnion fun i =>
        (isCompact_range (SmoothOuterCollarSystem.sph belt att i.1).core.continuous).isClosed).union hOcol_cl
    have hBad_disj : Disjoint (Set.range g_al.core) Bad_j := by
      rw [hcore_al, Set.disjoint_left]
      rintro _ ⟨w, rfl⟩ (hsph | hcol)
      · rcases mem_iUnion.mp hsph with ⟨⟨i, hi⟩, hwi⟩
        have hw : w = southPoleS2 := hg₀_uniq w (mem_iUnion.mpr ⟨i, hwi⟩)
        subst w
        rw [← hg₀_hit] at hwi
        exact D.hit_out_sph (Sum.inr j) (mem_iUnion₂.mpr ⟨i, hi, hwi⟩)
      · rcases mem_iUnion.mp hcol with ⟨l, hl⟩
        exact Set.disjoint_left.mp (Col.coll_disj_dual l (Sum.inr j)) hl ⟨Φ.toHomeomorph w, rfl⟩
    have htr_al : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att j) (D.s_dual (Sum.inr j)))
        (annularSphereLocalCoreMap4D g_al southPoleS2) (sphereLocalCoord4D (D.s_dual (Sum.inr j)))
        (sphereLocalCoord4D southPoleS2) ≠ 0 := by rw [hloc_al]; exact hg₀_tr
    obtain ⟨ρ_al, hρ_pos, hρ_le, huniq_al, havoid_al, hinj_al, hshift_al⟩ :=
      exists_step3_alignedPartner_poleHits_4d orient (att j) g_al (hatt_inj j)
        (D.s_dual (Sum.inr j)) (hcore_al.symm ▸ hg₀_hit)
        (fun w hw => hg₀_uniq w (hcore_al ▸ mem_iUnion.mpr ⟨Sum.inr j, hw⟩))
        hfixed_al htr_al hBad_cl hBad_disj
    refine ⟨g_al, ρ_al, hsub_al.trans (le_of_eq ((D.dual (Sum.inr j)).reparamS2_range_framing Φ)),
      hreg_al, hρ_pos, hρ_le, huniq_al, havoid_al, hinj_al, fun v hv r hr hb => ?_⟩
    obtain ⟨h1, h2⟩ := hshift_al v hv r hr hb
    exact ⟨h1, fun x hx => by rw [h2 x hx]; exact htr_al⟩
  choose g_al ρ_al hg_al_sub hg_al_reg hρ_al_pos hρ_al_le hg_al_uniq hg_al_avoid hg_al_inj hg_al_shift using hstepA
  -- Choose distinct normal shifts `u_k` per `k` sharing the same `Col.pairY k` via `Finite.equivFin`!
  let e_inc (j : κ) : {k : Col.χ // Col.pairY k = j} ≃ Fin (Nat.card {k : Col.χ // Col.pairY k = j}) :=
    letI : Finite {k : Col.χ // Col.pairY k = j} := (Col.att_incidence_finite D j).to_subtype
    Finite.equivFin _
  let u_k (k : Col.χ) : Euc 2 :=
    let j := Col.pairY k
    let N := Nat.card {k' : Col.χ // Col.pairY k' = j}
    let m := (e_inc j ⟨k, rfl⟩).1
    WithLp.toLp 2 ![((m + 1 : ℝ) * ρ_al j) / (2 * (N + 1 : ℝ)), 0]
  have hu_k_norm : ∀ k : Col.χ, ‖u_k k‖ < ρ_al (Col.pairY k) / 2 := fun k => by
    let j := Col.pairY k
    let N := Nat.card {k' : Col.χ // Col.pairY k' = j}
    let m := (e_inc j ⟨k, rfl⟩).1
    have hm_lt : m < N := (e_inc j ⟨k, rfl⟩).2
    have hm_pos : (0 : ℝ) < (m + 1 : ℝ) * ρ_al j / (2 * (N + 1 : ℝ)) :=
      div_pos (mul_pos (by positivity) (hρ_al_pos j)) (by positivity)
    have hval : ‖u_k k‖ = ((m + 1 : ℝ) * ρ_al j) / (2 * (N + 1 : ℝ)) := by
      have hsq : ‖u_k k‖ ^ 2 = (((m + 1 : ℝ) * ρ_al j) / (2 * (N + 1 : ℝ))) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have hu0 : (u_k k) 0 = ((m + 1 : ℝ) * ρ_al j) / (2 * (N + 1 : ℝ)) := rfl
        have hu1 : (u_k k) 1 = 0 := rfl
        rw [hu0, hu1, Real.norm_eq_abs, sq_abs, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      nlinarith [norm_nonneg (u_k k)]
    rw [hval]
    have hN : (0 : ℝ) < N + 1 := by positivity
    have hlt : (m + 1 : ℝ) < N + 1 := by exact_mod_cast Nat.succ_lt_succ hm_lt
    have hmul : (m + 1 : ℝ) * ρ_al j < (N + 1 : ℝ) * ρ_al j := mul_lt_mul_of_pos_right hlt (hρ_al_pos j)
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hu_k_inj : ∀ k₁ k₂ : Col.χ, Col.pairY k₁ = Col.pairY k₂ → u_k k₁ = u_k k₂ → k₁ = k₂ := by
    intro k₁ k₂ hY hu
    have h0 := congrArg (fun v : Euc 2 => v 0) hu
    dsimp only [u_k] at h0
    simp only [Matrix.cons_val_zero] at h0
    have hden : (0 : ℝ) < 2 * (Nat.card {k' : Col.χ // Col.pairY k' = Col.pairY k₁} + 1 : ℝ) := by positivity
    have hsub : ∀ (j₁ j₂ : κ) (hj : j₁ = j₂) (a : {k' : Col.χ // Col.pairY k' = j₁}) (b : {k' : Col.χ // Col.pairY k' = j₂}),
        ((e_inc j₁ a).1 + 1 : ℝ) * ρ_al j₁ / (2 * (Nat.card {k' : Col.χ // Col.pairY k' = j₁} + 1 : ℝ)) =
        ((e_inc j₂ b).1 + 1 : ℝ) * ρ_al j₂ / (2 * (Nat.card {k' : Col.χ // Col.pairY k' = j₂} + 1 : ℝ)) →
        a.1 = b.1 := by
      intro j₁ j₂ hj a b heq
      subst hj
      have hden' : (0 : ℝ) < 2 * (Nat.card {k' : Col.χ // Col.pairY k' = j₁} + 1 : ℝ) := by positivity
      have h1 := (div_left_inj' hden'.ne').mp heq
      have h2 := mul_right_cancel₀ (hρ_al_pos j₁).ne' h1
      have h3 : (e_inc j₁ a).1 = (e_inc j₁ b).1 := by exact_mod_cast add_right_cancel h2
      exact congrArg Subtype.val ((e_inc j₁).injective (Fin.ext h3))
    exact hsub (Col.pairY k₁) (Col.pairY k₂) hY ⟨k₁, rfl⟩ ⟨k₂, rfl⟩ h0
  let s_k (k : Col.χ) : ℝ := ρ_al (Col.pairY k) / 4
  have hs_k_pos : ∀ k, 0 < s_k k := fun k => by dsimp [s_k]; linarith [hρ_al_pos (Col.pairY k)]
  have hb_k : ∀ k, ‖u_k k‖ + s_k k ≤ 1 := fun k => by
    dsimp [s_k]; linarith [hu_k_norm k, hρ_al_le (Col.pairY k)]
  let G₁ (k : Col.χ) : AnnularCInfFramedSphere M ∅ :=
    (g_al (Col.pairY k)).shiftFrame (u_k k) (s_k k) (hs_k_pos k) (hb_k k)
  have hG₁_reg (k : Col.χ) := (g_al (Col.pairY k)).shiftFrame_bijective_fderiv
    (hg_al_reg (Col.pairY k)) (u_k k) (s_k k) (hs_k_pos k) (hb_k k)
  have hG₁_sub (k : Col.χ) : Set.range (G₁ k).framing ⊆ Set.range (D.dual (Sum.inr (Col.pairY k))).framing :=
    ((g_al (Col.pairY k)).shiftFrame_range_subset _ _ _ _).trans (hg_al_sub (Col.pairY k))
  have hG₁_lf : LocallyFinite (fun k => Set.range (G₁ k).framing) :=
    (step3_locallyFinite_of_finite_incidence
      (D.dual_framing_lf.comp_injective (g := Sum.inr) Sum.inr_injective)
      Col.pairY (Col.att_incidence_finite D)).subset hG₁_sub
  have hG₁_core_eq (k : Col.χ) (w : SphereS2) :
      (G₁ k).core w = (g_al (Col.pairY k)).framing (w, ⟨u_k k, mem_closedBall_zero_iff.mpr (by linarith [hb_k k, hs_k_pos k])⟩) := by
    change (g_al (Col.pairY k)).framing (w, ⟨u_k k + s_k k • 0, _⟩) = _
    congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
  have hG₁_avoid_Ocol (k : Col.χ) (w : SphereS2) (v : ClosedD2) : (G₁ k).framing (w, v) ∉ Ocol := by
    let v' : ClosedD2 := ⟨u_k k + s_k k • v.1, by
      rw [mem_closedBall_zero_iff]
      have hv := mem_closedBall_zero_iff.mp v.2
      calc ‖u_k k + s_k k • v.1‖ ≤ ‖u_k k‖ + ‖s_k k • v.1‖ := norm_add_le _ _
        _ = ‖u_k k‖ + s_k k * ‖v.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs_k_pos k)]
        _ ≤ ‖u_k k‖ + s_k k := by nlinarith [hs_k_pos k]
        _ ≤ 1 := hb_k k⟩
    have hv'_lt : ‖v'.1‖ < ρ_al (Col.pairY k) := by
      have hv := mem_closedBall_zero_iff.mp v.2
      have h1 : ‖u_k k + s_k k • v.1‖ ≤ ‖u_k k‖ + s_k k * ‖v.1‖ := by
        calc ‖u_k k + s_k k • v.1‖ ≤ ‖u_k k‖ + ‖s_k k • v.1‖ := norm_add_le _ _
          _ = ‖u_k k‖ + s_k k * ‖v.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs_k_pos k)]
      have h2 : s_k k * ‖v.1‖ ≤ s_k k := by nlinarith [hs_k_pos k]
      dsimp [v', s_k] at h1 h2 ⊢
      linarith [hu_k_norm k, hρ_al_pos (Col.pairY k)]
    intro hm
    exact hg_al_avoid (Col.pairY k) v' hv'_lt w (Or.inr hm)
  have hG₁_hit_ex (k : Col.χ) := hg_al_shift (Col.pairY k) (u_k k)
    ((hu_k_norm k).trans (by linarith [hρ_al_pos (Col.pairY k)])) (s_k k) (hs_k_pos k) (hb_k k)
  choose x_hit hx_hit_eq _ using fun k => (hG₁_hit_ex k).1
  have hx_hit_tr (k : Col.χ) := (hG₁_hit_ex k).2 (x_hit k) (hx_hit_eq k)
  have hG₁_uniq_sph (k : Col.χ) (w : SphereS2) (hw : (G₁ k).core w ∈ Osph) : w = southPoleS2 := by
    rw [hG₁_core_eq k w] at hw
    rcases mem_iUnion.mp hw with ⟨i, hi⟩
    have hu_lt : ‖u_k k‖ < ρ_al (Col.pairY k) := (hu_k_norm k).trans (by linarith [hρ_al_pos (Col.pairY k)])
    by_cases hiy : i = Sum.inr (Col.pairY k)
    · subst hiy
      exact (hg_al_uniq (Col.pairY k) ⟨u_k k, _⟩ hu_lt w).mp hi
    · exact (hg_al_avoid (Col.pairY k) ⟨u_k k, _⟩ hu_lt w (Or.inl (mem_iUnion.mpr ⟨⟨i, hiy⟩, hi⟩))).elim
  -- Pole points `pk k := (G₁ k).core southPoleS2` are pairwise distinct and avoid every other `G₁ k'`!
  let pk (k : Col.χ) : M := (G₁ k).core southPoleS2
  have hpk_not_other (k k' : Col.χ) (hne : k' ≠ k) : pk k ∉ Set.range (G₁ k').core := by
    rintro ⟨w, hw⟩
    have hmem_att : (G₁ k').core w ∈ Set.range (att (Col.pairY k)).core := by
      rw [hw]; exact ⟨x_hit k, hx_hit_eq k⟩
    have hw_s : w = southPoleS2 := hG₁_uniq_sph k' w (mem_iUnion.mpr ⟨Sum.inr (Col.pairY k), hmem_att⟩)
    subst w
    have hu'_lt : ‖u_k k'‖ < ρ_al (Col.pairY k') := (hu_k_norm k').trans (by linarith [hρ_al_pos (Col.pairY k')])
    have hu_lt : ‖u_k k‖ < ρ_al (Col.pairY k) := (hu_k_norm k).trans (by linarith [hρ_al_pos (Col.pairY k)])
    by_cases hY : Col.pairY k' = Col.pairY k
    · let v₁ : ClosedD2 := ⟨u_k k', mem_closedBall_zero_iff.mpr (by linarith [hb_k k', hs_k_pos k'])⟩
      let v₂ : ClosedD2 := ⟨u_k k, mem_closedBall_zero_iff.mpr (by linarith [hb_k k, hs_k_pos k])⟩
      have hG_eq : (g_al (Col.pairY k')).framing (southPoleS2, v₁) =
          (g_al (Col.pairY k)).framing (southPoleS2, v₂) :=
        (hG₁_core_eq k' southPoleS2).symm.trans (hw.trans (hG₁_core_eq k southPoleS2))
      have hsub_inj : ∀ (j₁ j₂ : κ) (hj : j₁ = j₂) (a b : ClosedD2),
          ‖a.1‖ < ρ_al j₁ → ‖b.1‖ < ρ_al j₂ →
          (g_al j₁).framing (southPoleS2, a) = (g_al j₂).framing (southPoleS2, b) → a = b := by
        intro j₁ j₂ hj a b ha hb heq
        subst hj
        exact hg_al_inj j₁ ha hb heq
      have huv := hsub_inj (Col.pairY k') (Col.pairY k) hY v₁ v₂ hu'_lt hu_lt hG_eq
      exact hne (hu_k_inj k' k hY (congrArg Subtype.val huv))
    · rw [hG₁_core_eq k' southPoleS2] at hmem_att
      exact hg_al_avoid (Col.pairY k') ⟨u_k k', _⟩ hu'_lt southPoleS2
        (Or.inl (mem_iUnion.mpr ⟨⟨Sum.inr (Col.pairY k), fun h => hY (Sum.inr.inj h).symm⟩, hmem_att⟩))
  -- Step B: Locally finite perturbation carriers `W0 k` and pairwise-disjoint pole neighborhoods `B' k`.
  obtain ⟨W0, hW0_open, hG₁_W0, hW0_cpt, hW0_lf⟩ :=
    exists_step3_local_perturbation_carriers (fun k => Set.range (G₁ k).framing)
      (fun k => isCompact_annular_framing_A7 (G₁ k)) hG₁_lf
  have hloc_inj (k : Col.χ) : ∃ r_inj > 0, Set.InjOn (G₁ k).framing (Metric.ball (southPoleS2, z₀) r_inj) := by
    obtain ⟨U, hU, hinj⟩ := (G₁ k).locally_injective (southPoleS2, z₀)
    obtain ⟨r_inj, hr_pos, hrU⟩ := Metric.mem_nhds_iff.mp hU
    exact ⟨r_inj, hr_pos, hinj.mono hrU⟩
  choose r_inj hr_inj_pos hr_inj_on using hloc_inj
  let S_out (k : Col.χ) : Set SphereS2 := {w : SphereS2 | r_inj k / 2 ≤ dist w southPoleS2}
  have hS_out_cpt (k : Col.χ) : IsCompact (S_out k) :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
  let O_B (k : Col.χ) : Set M :=
    W0 k ∩ Ocolᶜ ∩ Odiscᶜ ∩
      (⋃ k' : {k' : Col.χ // k' ≠ k}, Set.range (G₁ k'.1).core)ᶜ ∩
      ((G₁ k).core '' S_out k)ᶜ
  have hG₁_core_lf : LocallyFinite (fun k => Set.range (G₁ k).core) :=
    hG₁_lf.subset fun k => (G₁ k).range_core_subset
  have hOB_open (k : Col.χ) : IsOpen (O_B k) := by
    have h1 : IsClosed (⋃ k' : {k' : Col.χ // k' ≠ k}, Set.range (G₁ k'.1).core) :=
      (hG₁_core_lf.comp_injective (g := (Subtype.val : {k' : Col.χ // k' ≠ k} → Col.χ))
        Subtype.val_injective).isClosed_iUnion fun k' => (isCompact_annular_core_A7 (G₁ k'.1)).isClosed
    have h2 : IsClosed ((G₁ k).core '' S_out k) := ((hS_out_cpt k).image (G₁ k).core.continuous).isClosed
    exact ((((hW0_open k).inter hOcol_cl.isOpen_compl).inter hOdisc_cl.isOpen_compl).inter
      h1.isOpen_compl).inter h2.isOpen_compl
  have hpk_OB (k : Col.χ) : pk k ∈ O_B k := by
    refine ⟨⟨⟨⟨hG₁_W0 k ⟨(southPoleS2, z₀), rfl⟩, hG₁_avoid_Ocol k southPoleS2 z₀⟩, ?_⟩, ?_⟩, ?_⟩
    · intro hmem
      rcases mem_iUnion.mp hmem with ⟨l, hl⟩
      exact Set.disjoint_left.mp (hdisc_disj_sph l (Sum.inr (Col.pairY k))) hl ⟨x_hit k, hx_hit_eq k⟩
    · intro hmem
      rcases mem_iUnion.mp hmem with ⟨⟨k', hk'⟩, hk'm⟩
      exact hpk_not_other k k' hk' hk'm
    · rintro ⟨w, hw_out, hw_eq⟩
      have hw_s : w = southPoleS2 := hG₁_uniq_sph k w (by rw [hw_eq]; exact mem_iUnion.mpr ⟨Sum.inr (Col.pairY k), ⟨x_hit k, hx_hit_eq k⟩⟩)
      subst w
      have hdist : r_inj k / 2 ≤ dist southPoleS2 southPoleS2 := hw_out
      rw [dist_self] at hdist
      linarith [hr_inj_pos k]
  have hpk_pw : Pairwise (Disjoint on fun k : Col.χ => ({pk k} : Set M)) := by
    intro k₁ k₂ hne
    change Disjoint {pk k₁} {pk k₂}
    rw [Set.disjoint_singleton]
    intro heq
    exact hpk_not_other k₁ k₂ hne.symm ⟨southPoleS2, heq.symm⟩
  have hpk_lf : LocallyFinite (fun k : Col.χ => ({pk k} : Set M)) :=
    hG₁_core_lf.subset fun k => singleton_subset_iff.mpr ⟨southPoleS2, rfl⟩
  obtain ⟨B', hB'_open, hpk_B', hB'_sub, hB'_cpt, hB'_pw, hB'_lf⟩ :=
    step3_exists_compact_disjoint_neighborhoods (fun k => {pk k}) O_B
      (fun _ => isCompact_singleton) (fun k => ⟨pk k, mem_singleton _⟩)
      hpk_pw hpk_lf hOB_open (fun k => singleton_subset_iff.mpr (hpk_OB k))
  -- Step C: For each `k`, pick cap radius `ε_k`, shrink fiber to `s'_k`, and apply `mobiusBoostZ (-1 + ε_k)`.
  have hstepC : ∀ k : Col.χ, ∃ G_b : AnnularCInfFramedSphere M ∅,
      (∀ (w : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G_b.framing (w, v)) ∘ annularSphereLocalFramedMap4D G_b w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) ∧
      Set.range G_b.framing ⊆ W0 k ∩ Ocolᶜ ∩
        (⋃ k' : {k' : Col.χ // k' ≠ k}, closure (B' k'.1))ᶜ ∧
      (att (Col.pairY k)).core (x_hit k) = G_b.core southPoleS2 ∧
      (∀ w, G_b.core w ∈ Osph → w = southPoleS2) ∧
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (att (Col.pairY k)) (x_hit k))
        (annularSphereLocalCoreMap4D G_b southPoleS2)
        (sphereLocalCoord4D (x_hit k)) (sphereLocalCoord4D southPoleS2) ≠ 0 ∧
      Set.InjOn G_b.framing ({w : SphereS2 | w.1 2 ≤ 0} ×ˢ Set.univ) ∧
      Disjoint (G_b.framing '' ({w : SphereS2 | 0 < w.1 2} ×ˢ Set.univ))
        (G_b.framing '' ({w : SphereS2 | w.1 2 ≤ 0} ×ˢ Set.univ)) ∧
      G_b.framing '' ({w : SphereS2 | w.1 2 ≤ 0} ×ˢ Set.univ) ⊆ B' k ∧
      (∀ (w : SphereS2) (v : ClosedD2), 0 ≤ w.1 2 → G_b.framing (w, v) ∉ Osph) := by
    intro k
    have hcont_at : ContinuousAt (G₁ k).core southPoleS2 := (G₁ k).core.continuous.continuousAt
    obtain ⟨δ_B, hδ_B_pos, hδ_B_mem⟩ := Metric.mem_nhds_iff.mp
      (hcont_at.preimage_mem_nhds ((hB'_open k).mem_nhds (hpk_B' k (mem_singleton _))))
    let rad := min (r_inj k / 2) δ_B
    have hrad_pos : 0 < rad := lt_min (half_pos (hr_inj_pos k)) hδ_B_pos
    let ε_k : ℝ := min (1 / 8) (rad ^ 2 / 8)
    have hε_pos : 0 < ε_k := lt_min (by norm_num) (by positivity)
    have hε_lt : ε_k < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
    have hcap_dist (w : SphereS2) (hw : w.1 2 ≤ -1 + 2 * ε_k) : dist w southPoleS2 < rad := by
      have hsq := dist_southPoleS2_sq_Swarm w
      have hle : 2 * (1 + w.1 2) ≤ 4 * ε_k := by linarith
      have h4 : 4 * ε_k ≤ rad ^ 2 / 2 := by
        have := min_le_right (1 / 8 : ℝ) (rad ^ 2 / 8)
        linarith
      have hlt : dist w southPoleS2 ^ 2 < rad ^ 2 := by nlinarith [sq_pos_of_pos hrad_pos]
      nlinarith [dist_nonneg (x := w) (y := southPoleS2)]
    let K_lo : Set SphereS2 := {w : SphereS2 | w.1 2 ≤ -1 + ε_k}
    let K_hi : Set SphereS2 := {w : SphereS2 | -1 + ε_k / 2 ≤ w.1 2}
    have hKlo_cpt : IsCompact K_lo :=
      (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val)
        continuous_const).isCompact
    have hKhi_cpt : IsCompact K_hi :=
      (isClosed_le continuous_const
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val)).isCompact
    let C_other : Set M := ⋃ k' : {k' : Col.χ // k' ≠ k}, closure (B' k'.1)
    have hCother_cl : IsClosed C_other :=
      (hB'_lf.comp_injective (g := (Subtype.val : {k' : Col.χ // k' ≠ k} → Col.χ))
        Subtype.val_injective).isClosed_iUnion fun _ => isClosed_closure
    have hcore_not_other (w : SphereS2) : (G₁ k).core w ∉ C_other := by
      intro hm
      rcases mem_iUnion.mp hm with ⟨⟨k', hk'⟩, hk'm⟩
      have hOB' := hB'_sub k' hk'm
      exact hOB'.1.2 (mem_iUnion.mpr ⟨⟨k, hk'.symm⟩, ⟨w, rfl⟩⟩)
    -- Uniform fiber balls for the 4 conditions
    obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := exists_uniform_fiber_ball_Swarm (isCompact_univ : IsCompact (Set.univ : Set SphereS2))
      (((hW0_open k).inter hOcol_cl.isOpen_compl).inter hCother_cl.isOpen_compl |>.preimage (G₁ k).framing.continuous)
      (fun w _ => ⟨⟨hG₁_W0 k ⟨(w, z₀), rfl⟩, hG₁_avoid_Ocol k w z₀⟩, hcore_not_other w⟩)
    obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := exists_uniform_fiber_ball_Swarm hKlo_cpt
      ((hB'_open k).preimage (G₁ k).framing.continuous)
      (fun w hw => hδ_B_mem (Metric.mem_ball.mpr ((hcap_dist w (by change w.1 2 ≤ -1 + ε_k at hw; linarith)).trans_le (min_le_right _ _))))
    obtain ⟨ρ₃, hρ₃_pos, hρ₃⟩ := exists_uniform_fiber_ball_Swarm (hS_out_cpt k)
      (isClosed_closure.isOpen_compl.preimage (G₁ k).framing.continuous)
      (fun w hw => fun hcl => (hB'_sub k hcl).2 ⟨w, hw, rfl⟩)
    obtain ⟨ρ₄, hρ₄_pos, hρ₄⟩ := exists_uniform_fiber_ball_Swarm hKhi_cpt
      (hOsph_cl.isOpen_compl.preimage (G₁ k).framing.continuous)
      (fun w hw hsph => by
        have hws := hG₁_uniq_sph k w hsph
        subst w
        change -1 + ε_k / 2 ≤ (-1 : ℝ) at hw
        linarith)
    let s' := min (1 / 2 : ℝ) (min (r_inj k / 2) (min ρ₁ (min ρ₂ (min ρ₃ ρ₄)))) / 2
    have hs'_pos : 0 < s' := by
      dsimp [s']
      have := lt_min (by norm_num : (0 : ℝ) < 1 / 2)
        (lt_min (half_pos (hr_inj_pos k)) (lt_min hρ₁_pos (lt_min hρ₂_pos (lt_min hρ₃_pos hρ₄_pos))))
      linarith
    have hs'_le1 : ‖(0 : Euc 2)‖ + s' ≤ 1 := by
      simp only [norm_zero, zero_add]
      dsimp [s']; linarith [min_le_left (1 / 2 : ℝ) (min (r_inj k / 2) (min ρ₁ (min ρ₂ (min ρ₃ ρ₄))))]
    have hs'_lt_r : s' < r_inj k / 2 := by
      dsimp [s']
      have h1 : min (1 / 2 : ℝ) (min (r_inj k / 2) (min ρ₁ (min ρ₂ (min ρ₃ ρ₄)))) ≤ r_inj k / 2 :=
        (min_le_right _ _).trans (min_le_left _ _)
      linarith [hr_inj_pos k]
    have hs'_lt_ρ (v : ClosedD2) :
        ‖s' • v.1‖ < ρ₁ ∧ ‖s' • v.1‖ < ρ₂ ∧ ‖s' • v.1‖ < ρ₃ ∧ ‖s' • v.1‖ < ρ₄ := by
      have hv := mem_closedBall_zero_iff.mp v.2
      have hle : ‖s' • v.1‖ ≤ s' := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs'_pos]; nlinarith
      have hm_all : min (1 / 2 : ℝ) (min (r_inj k / 2) (min ρ₁ (min ρ₂ (min ρ₃ ρ₄)))) ≤ min ρ₁ (min ρ₂ (min ρ₃ ρ₄)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have h1 : s' < ρ₁ := by dsimp [s']; linarith [hm_all.trans (min_le_left ρ₁ (min ρ₂ (min ρ₃ ρ₄))), hρ₁_pos]
      have h2 : s' < ρ₂ := by dsimp [s']; linarith [hm_all.trans ((min_le_right ρ₁ _).trans (min_le_left ρ₂ (min ρ₃ ρ₄))), hρ₂_pos]
      have h3 : s' < ρ₃ := by dsimp [s']; linarith [hm_all.trans ((min_le_right ρ₁ _).trans ((min_le_right ρ₂ _).trans (min_le_left ρ₃ ρ₄))), hρ₃_pos]
      have h4 : s' < ρ₄ := by dsimp [s']; linarith [hm_all.trans ((min_le_right ρ₁ _).trans ((min_le_right ρ₂ _).trans (min_le_right ρ₃ ρ₄))), hρ₄_pos]
      exact ⟨hle.trans_lt h1, hle.trans_lt h2, hle.trans_lt h3, hle.trans_lt h4⟩
    let G_sh := (G₁ k).shiftFrame 0 s' hs'_pos hs'_le1
    have hGsh_frm (w : SphereS2) (v : ClosedD2) :
        G_sh.framing (w, v) = (G₁ k).framing (w, ⟨s' • v.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs'_pos]
          have hv := mem_closedBall_zero_iff.mp v.2
          have hs1 : s' ≤ 1 := by simpa using hs'_le1
          nlinarith⟩) := by
      change (G₁ k).framing (w, ⟨0 + s' • v.1, _⟩) = _
      congr 1; exact Prod.ext rfl (Subtype.ext (zero_add _))
    have hGsh_core : G_sh.core = (G₁ k).core := by
      ext w
      change G_sh.framing (w, z₀) = (G₁ k).framing (w, z₀)
      rw [hGsh_frm]
      exact congrArg (G₁ k).framing (Prod.ext rfl (Subtype.ext (smul_zero s')))
    have hGsh_loc (w : SphereS2) : annularSphereLocalCoreMap4D G_sh w = annularSphereLocalCoreMap4D (G₁ k) w := by
      funext u; change (G₁ k).extMap (sphereLocalParam4D w u, 0 + s' • 0) = _; simp [annularSphereLocalCoreMap4D, annularLocalCoreMap4D]
    -- Apply Möbius boost `μ = -1 + ε_k`!
    let μ : ℝ := -1 + ε_k
    have hμ : |μ| < 1 := abs_lt.mpr ⟨by dsimp [μ]; linarith, by dsimp [μ]; linarith⟩
    obtain ⟨Φ, hΦ_to, _⟩ := exists_mobiusBoostZDiffeo hμ
    have hΦ_south : Φ.toHomeomorph southPoleS2 = southPoleS2 :=
      Subtype.ext (by change Φ.toFun southPoleS2.1 = _; rw [hΦ_to]; exact mobiusBoostZ_southPole_Swarm hμ)
    have hΦ_z_le (w : SphereS2) : (Φ.toHomeomorph w).1 2 ≤ -1 + ε_k ↔ w.1 2 ≤ 0 := by
      have hz := mobiusBoostZ_z_sub_mu_Swarm hμ w
      have heq : (Φ.toHomeomorph w).1 2 = (mobiusBoostZ μ w.1) 2 := congrArg (fun x : Euc 3 => x 2) (hΦ_to w.1)
      have h1 : 0 < 1 - μ ^ 2 := by have := abs_lt.mp hμ; nlinarith
      have h2 : 0 < 1 + μ * w.1 2 := mobiusBoostZ_denom_pos hμ
      rw [heq]; change _ ≤ μ ↔ _
      constructor
      · intro hle
        have hsub : w.1 2 * (1 - μ ^ 2) / (1 + μ * w.1 2) ≤ 0 := by linarith
        have hmul : w.1 2 * (1 - μ ^ 2) ≤ 0 := by
          by_contra hgt; push Not at hgt
          have := div_pos hgt h2; linarith
        nlinarith
      · intro hle
        have hmul : w.1 2 * (1 - μ ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle h1.le
        have hdiv : w.1 2 * (1 - μ ^ 2) / (1 + μ * w.1 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hmul h2.le
        linarith
    have hΦ_z_nonneg (w : SphereS2) (hw : 0 ≤ w.1 2) : -1 + ε_k ≤ (Φ.toHomeomorph w).1 2 := by
      have hz := mobiusBoostZ_z_sub_mu_Swarm hμ w
      have heq : (Φ.toHomeomorph w).1 2 = (mobiusBoostZ μ w.1) 2 := congrArg (fun x : Euc 3 => x 2) (hΦ_to w.1)
      have h1 : 0 < 1 - μ ^ 2 := by have := abs_lt.mp hμ; nlinarith
      have h2 : 0 < 1 + μ * w.1 2 := mobiusBoostZ_denom_pos hμ
      rw [heq]; change μ ≤ _
      have hdiv : 0 ≤ w.1 2 * (1 - μ ^ 2) / (1 + μ * w.1 2) := div_nonneg (mul_nonneg hw h1.le) h2.le
      linarith
    let G_b := G_sh.reparamS2 Φ
    refine ⟨G_b, G_sh.reparamS2_bijective_fderiv Φ ((G₁ k).shiftFrame_bijective_fderiv (hG₁_reg k) 0 s' hs'_pos hs'_le1),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨⟨w, v⟩, rfl⟩
      change G_sh.framing (Φ.toHomeomorph w, v) ∈ _
      rw [hGsh_frm]
      exact hρ₁ (Φ.toHomeomorph w) (mem_univ _) ⟨s' • v.1, _⟩ (hs'_lt_ρ v).1
    · rw [AnnularCInfFramedSphere.reparamS2_core, hΦ_south, hGsh_core]; exact hx_hit_eq k
    · intro w hw
      rw [AnnularCInfFramedSphere.reparamS2_core, hGsh_core] at hw
      apply Φ.toHomeomorph.injective
      rw [hΦ_south]
      exact hG₁_uniq_sph k (Φ.toHomeomorph w) hw
    · rw [manifoldTransverseSign4D_annular_reparamS2_right orient _ G_sh Φ _ southPoleS2
        (by rw [annularSphereLocalCoreMap4D_apply_coord, hΦ_south, hGsh_core]; exact hx_hit_eq k),
        hΦ_south, hGsh_loc]
      exact hx_hit_tr k
    · rintro ⟨w₁, v₁⟩ ⟨hw₁, _⟩ ⟨w₂, v₂⟩ ⟨hw₂, _⟩ hEq
      change G_sh.framing (Φ.toHomeomorph w₁, v₁) = G_sh.framing (Φ.toHomeomorph w₂, v₂) at hEq
      rw [hGsh_frm, hGsh_frm] at hEq
      let mkSv (v : ClosedD2) : ClosedD2 := ⟨s' • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs'_pos]
        have hv := mem_closedBall_zero_iff.mp v.2
        have hs1 : s' ≤ 1 := by simpa using hs'_le1
        nlinarith⟩
      have hball (w : SphereS2) (hw : w.1 2 ≤ 0) (v : ClosedD2) :
          (Φ.toHomeomorph w, mkSv v) ∈ Metric.ball (southPoleS2, z₀) (r_inj k) := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        have h1 : (Φ.toHomeomorph w).1 2 ≤ -1 + ε_k := (hΦ_z_le w).mpr hw
        have hd1 : dist (Φ.toHomeomorph w) southPoleS2 < r_inj k / 2 :=
          (hcap_dist _ (by linarith)).trans_le (min_le_left _ _)
        have hd2 : dist (mkSv v) z₀ < r_inj k / 2 := by
          change ‖s' • v.1 - 0‖ < r_inj k / 2
          rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hs'_pos]
          have hv := mem_closedBall_zero_iff.mp v.2
          have : s' * ‖v.1‖ ≤ s' := by nlinarith
          linarith [hs'_lt_r]
        exact ⟨by linarith [hr_inj_pos k], by linarith [hr_inj_pos k]⟩
      have hpair := hr_inj_on k (hball w₁ hw₁ v₁) (hball w₂ hw₂ v₂) hEq
      have hw_eq : w₁ = w₂ := Φ.toHomeomorph.injective (congrArg Prod.fst hpair)
      have hv_eq : v₁ = v₂ := Subtype.ext (smul_right_injective (Euc 2) hs'_pos.ne' (congrArg (fun p : SphereS2 × ClosedD2 => p.2.1) hpair))
      exact Prod.ext hw_eq hv_eq
    · rw [Set.disjoint_left]
      rintro _ ⟨⟨w₁, v₁⟩, ⟨hw₁, _⟩, rfl⟩ ⟨⟨w₂, v₂⟩, ⟨hw₂, _⟩, hEq⟩
      change G_sh.framing (Φ.toHomeomorph w₂, v₂) = G_sh.framing (Φ.toHomeomorph w₁, v₁) at hEq
      rw [hGsh_frm, hGsh_frm] at hEq
      let mkSv (v : ClosedD2) : ClosedD2 := ⟨s' • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs'_pos]
        have hv := mem_closedBall_zero_iff.mp v.2
        have hs1 : s' ≤ 1 := by simpa using hs'_le1
        nlinarith⟩
      have hw₂_lo : Φ.toHomeomorph w₂ ∈ K_lo := (hΦ_z_le w₂).mpr hw₂
      have hm₂ : (G₁ k).framing (Φ.toHomeomorph w₂, mkSv v₂) ∈ B' k :=
        hρ₂ _ hw₂_lo (mkSv v₂) (hs'_lt_ρ v₂).2.1
      by_cases hout : Φ.toHomeomorph w₁ ∈ S_out k
      · have hm₁ : (G₁ k).framing (Φ.toHomeomorph w₁, mkSv v₁) ∉ closure (B' k) :=
          hρ₃ _ hout (mkSv v₁) (hs'_lt_ρ v₁).2.2.1
        rw [← hEq] at hm₁
        exact hm₁ (subset_closure hm₂)
      · have hd1 : dist (Φ.toHomeomorph w₁) southPoleS2 < r_inj k / 2 := lt_of_not_ge hout
        have hd2 : dist (Φ.toHomeomorph w₂) southPoleS2 < r_inj k / 2 :=
          (hcap_dist _ (by change (Φ.toHomeomorph w₂).1 2 ≤ -1 + ε_k at hw₂_lo; linarith)).trans_le (min_le_left _ _)
        have hball' (w : SphereS2) (hd : dist w southPoleS2 < r_inj k / 2) (v : ClosedD2) :
            (w, mkSv v) ∈ Metric.ball (southPoleS2, z₀) (r_inj k) := by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          have hdv : dist (mkSv v) z₀ < r_inj k / 2 := by
            change ‖s' • v.1 - 0‖ < r_inj k / 2
            rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hs'_pos]
            have hv := mem_closedBall_zero_iff.mp v.2
            have : s' * ‖v.1‖ ≤ s' := by nlinarith
            linarith [hs'_lt_r]
          exact ⟨by linarith [hr_inj_pos k], by linarith [hr_inj_pos k]⟩
        have hpair := hr_inj_on k (hball' _ hd2 v₂) (hball' _ hd1 v₁) hEq
        have hweq : w₂ = w₁ := Φ.toHomeomorph.injective (congrArg Prod.fst hpair)
        rw [hweq] at hw₂
        exact not_lt_of_ge (show w₁.1 2 ≤ 0 from hw₂) (show 0 < w₁.1 2 from hw₁)
    · rintro _ ⟨⟨w, v⟩, ⟨hw, _⟩, rfl⟩
      change G_sh.framing (Φ.toHomeomorph w, v) ∈ B' k
      rw [hGsh_frm]
      exact hρ₂ (Φ.toHomeomorph w) ((hΦ_z_le w).mpr hw) ⟨s' • v.1, _⟩ (hs'_lt_ρ v).2.1
    · intro w v hw
      change G_sh.framing (Φ.toHomeomorph w, v) ∉ Osph
      rw [hGsh_frm]
      have hge := hΦ_z_nonneg w hw
      exact hρ₄ (Φ.toHomeomorph w) (by change -1 + ε_k / 2 ≤ (Φ.toHomeomorph w).1 2; linarith)
        ⟨s' • v.1, _⟩ (hs'_lt_ρ v).2.2.2
  choose G_boost hGb_reg hGb_sub hGb_hit hGb_uniq hGb_tr hGb_inj hGb_disj hGb_B' hGb_hi using hstepC
  exact ⟨W0, B', G_boost, x_hit, hW0_open, hW0_cpt, hW0_lf, hB'_open, hB'_cpt, hB'_pw, hB'_lf,
    fun k x hx => ⟨⟨(hB'_sub k hx).1.1.1.1, (hB'_sub k hx).1.1.1.2⟩, (hB'_sub k hx).1.1.2⟩,
    hGb_reg, hGb_sub, hGb_hit,
    fun k i hi hmem => by
      rw [← hGb_hit k, hx_hit_eq k, hG₁_core_eq k southPoleS2] at hmem
      have hu_lt : ‖u_k k‖ < ρ_al (Col.pairY k) := (hu_k_norm k).trans (by linarith [hρ_al_pos (Col.pairY k)])
      exact hg_al_avoid (Col.pairY k) ⟨u_k k, _⟩ hu_lt southPoleS2 (Or.inl (mem_iUnion.mpr ⟨⟨i, hi⟩, hmem⟩)),
    hGb_uniq, hGb_tr, hGb_inj, hGb_disj, hGb_B', hGb_hi⟩

/-- Step D: Inductively perturb the upper hemispheres of `G_boost k` into global general position
(finite transverse self-intersections, mutual intersections, and disc intersections, ALL strictly
in `{0 < w.1 2}`, with the south pole neighborhood untouched up to fiber halving). -/
private theorem exists_step3_generalPositionPartners_Swarm
    {M : Type} [MetricSpace M] [SecondCountableTopology M] [LocallyCompactSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {χ : Type} (f : χ ↪ ℕ)
    (Ocol Osph : Set M) (hOcol : IsClosed Ocol) (hOsph : IsClosed Osph)
    (W0 B' : χ → Set M)
    (hW0_open : ∀ k, IsOpen (W0 k)) (hW0_cpt : ∀ k, IsCompact (closure (W0 k)))
    (hW0_lf : LocallyFinite (fun k => closure (W0 k)))
    (_hB'_open : ∀ k, IsOpen (B' k)) (hB'_lf : LocallyFinite (fun k => closure (B' k)))
    {K_D : Set M} {b_D : χ → FramedDiskBoundary M K_D}
    (discCInf : ∀ l : χ, CInfFramedDisc (b_D l))
    (hdisc_lf : LocallyFinite (fun l => Set.range (discCInf l).core))
    (hB'_sub : ∀ k, closure (B' k) ⊆ W0 k ∩ Ocolᶜ ∩ (⋃ l, Set.range (discCInf l).core)ᶜ)
    (G_boost : χ → AnnularCInfFramedSphere M ∅)
    (hGb_reg : ∀ k (w : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((G_boost k).framing (w, v)) ∘
        annularSphereLocalFramedMap4D (G_boost k) w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))))
    (hGb_sub : ∀ k, Set.range (G_boost k).framing ⊆ W0 k ∩ Ocolᶜ ∩
      (⋃ k' : {k' : χ // k' ≠ k}, closure (B' k'.1))ᶜ)
    (hGb_inj : ∀ k, Set.InjOn (G_boost k).framing ({w : SphereS2 | w.1 2 ≤ 0} ×ˢ Set.univ))
    (hGb_disj : ∀ k, Disjoint ((G_boost k).framing '' ({w : SphereS2 | 0 < w.1 2} ×ˢ Set.univ))
      ((G_boost k).framing '' ({w : SphereS2 | w.1 2 ≤ 0} ×ˢ Set.univ)))
    (hGb_B' : ∀ k, (G_boost k).framing '' ({w : SphereS2 | w.1 2 ≤ 0} ×ˢ Set.univ) ⊆ B' k)
    (hGb_hi : ∀ k (w : SphereS2) (v : ClosedD2), 0 ≤ w.1 2 → (G_boost k).framing (w, v) ∉ Osph) :
    ∃ G₂ : χ → AnnularCInfFramedSphere M ∅,
      (∀ k (w : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((G₂ k).framing (w, v)) ∘ annularSphereLocalFramedMap4D (G₂ k) w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) ∧
      (∀ k, Set.range (G₂ k).framing ⊆ W0 k ∩ Ocolᶜ ∩
        (⋃ k' : {k' : χ // k' ≠ k}, closure (B' k'.1))ᶜ) ∧
      (∀ k (w : SphereS2), w.1 2 ≤ 0 → (G₂ k).core w = (G_boost k).core w) ∧
      (∀ k, annularSphereLocalCoreMap4D (G₂ k) southPoleS2 =ᶠ[𝓝 (sphereLocalCoord4D southPoleS2)]
        annularSphereLocalCoreMap4D (G_boost k) southPoleS2) ∧
      (∀ k (w : SphereS2) (v : ClosedD2), 0 < w.1 2 → (G₂ k).framing (w, v) ∉ Osph) ∧
      (∀ k, {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (G₂ k).core q.1 = (G₂ k).core q.2}.Finite) ∧
      (∀ k (w₁ w₂ : SphereS2), w₁ ≠ w₂ → (G₂ k).core w₁ = (G₂ k).core w₂ →
        0 < w₁.1 2 ∧ 0 < w₂.1 2 ∧
        IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D (G₂ k) w₁)
          (annularSphereLocalCoreMap4D (G₂ k) w₂) (sphereLocalCoord4D w₁) (sphereLocalCoord4D w₂)) ∧
      (∀ k l, {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = (G₂ k).core q.2}.Finite) ∧
      (∀ k l (u : ClosedD2) (w : SphereS2), (discCInf l).core u = (G₂ k).core w →
        0 < w.1 2 ∧
        IsManifoldTransverseAt 4 (discCoreMap4D (discCInf l))
          (annularSphereLocalCoreMap4D (G₂ k) w) u.1 (sphereLocalCoord4D w)) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → {q : SphereS2 × SphereS2 | (G₂ k₁).core q.1 = (G₂ k₂).core q.2}.Finite) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → ∀ w₁ w₂, (G₂ k₁).core w₁ = (G₂ k₂).core w₂ →
        0 < w₁.1 2 ∧ 0 < w₂.1 2 ∧
        IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D (G₂ k₁) w₁)
          (annularSphereLocalCoreMap4D (G₂ k₂) w₂) (sphereLocalCoord4D w₁) (sphereLocalCoord4D w₂)) := by
  classical
  let : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let State (n : ℕ) :=
    { G : ∀ k : χ, f k < n → AnnularCInfFramedSphere M ∅ //
      (∀ k (hk : f k < n) (w : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((G k hk).framing (w, v)) ∘ annularSphereLocalFramedMap4D (G k hk) w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) ∧
      (∀ k (hk : f k < n), Set.range (G k hk).framing ⊆ W0 k ∩ Ocolᶜ ∩
        (⋃ k' : {k' : χ // k' ≠ k}, closure (B' k'.1))ᶜ) ∧
      (∀ k (hk : f k < n) (w : SphereS2), w.1 2 ≤ 0 → (G k hk).core w = (G_boost k).core w) ∧
      (∀ k (hk : f k < n), annularSphereLocalCoreMap4D (G k hk) southPoleS2 =ᶠ[𝓝 (sphereLocalCoord4D southPoleS2)]
        annularSphereLocalCoreMap4D (G_boost k) southPoleS2) ∧
      (∀ k (hk : f k < n) (w : SphereS2) (v : ClosedD2), 0 < w.1 2 → (G k hk).framing (w, v) ∉ Osph) ∧
      (∀ k (hk : f k < n), {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (G k hk).core q.1 = (G k hk).core q.2}.Finite) ∧
      (∀ k (hk : f k < n) (w₁ w₂ : SphereS2), w₁ ≠ w₂ → (G k hk).core w₁ = (G k hk).core w₂ →
        0 < w₁.1 2 ∧ 0 < w₂.1 2 ∧
        IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D (G k hk) w₁)
          (annularSphereLocalCoreMap4D (G k hk) w₂) (sphereLocalCoord4D w₁) (sphereLocalCoord4D w₂)) ∧
      (∀ k (hk : f k < n) l, {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = (G k hk).core q.2}.Finite) ∧
      (∀ k (hk : f k < n) l (u : ClosedD2) (w : SphereS2), (discCInf l).core u = (G k hk).core w →
        0 < w.1 2 ∧
        IsManifoldTransverseAt 4 (discCoreMap4D (discCInf l))
          (annularSphereLocalCoreMap4D (G k hk) w) u.1 (sphereLocalCoord4D w)) ∧
      (∀ k₁ (hk₁ : f k₁ < n) k₂ (hk₂ : f k₂ < n), k₁ ≠ k₂ →
        {q : SphereS2 × SphereS2 | (G k₁ hk₁).core q.1 = (G k₂ hk₂).core q.2}.Finite) ∧
      (∀ k₁ (hk₁ : f k₁ < n) k₂ (hk₂ : f k₂ < n), k₁ ≠ k₂ → ∀ w₁ w₂,
        (G k₁ hk₁).core w₁ = (G k₂ hk₂).core w₂ →
        0 < w₁.1 2 ∧ 0 < w₂.1 2 ∧
        IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D (G k₁ hk₁) w₁)
          (annularSphereLocalCoreMap4D (G k₂ hk₂) w₂) (sphereLocalCoord4D w₁) (sphereLocalCoord4D w₂)) }
  have hstep : ∀ (n : ℕ) (st : State n), Nonempty { st' : State (n + 1) // ∀ k (hk : f k < n), st'.1 k (Nat.lt_succ_of_lt hk) = st.1 k hk } := by
    intro n st
    rcases st with ⟨G, hbij, hsub, hsc, hsl, hup, hsfin, hstr, hdfin, hdtr, hmfin, hmtr⟩
    by_cases hex : ∃ k₀ : χ, f k₀ = n
    · obtain ⟨k₀, hk₀⟩ := hex
      -- Collect finite active discs and past spheres meeting `closure (W0 k₀)`.
      let S_d := {l : χ | (Set.range (discCInf l).core ∩ closure (W0 k₀)).Nonempty}
      have hSd_fin : S_d.Finite := hdisc_lf.finite_nonempty_inter_compact (hW0_cpt k₀)
      let : Finite S_d := hSd_fin.to_subtype
      let eD := Finite.equivFin S_d
      let nD := Nat.card S_d
      let S_p := {k' : χ | f k' < n ∧ (closure (W0 k') ∩ closure (W0 k₀)).Nonempty}
      have hSp_fin : S_p.Finite := (hW0_lf.finite_nonempty_inter_compact (hW0_cpt k₀)).subset fun _ h => h.2
      let : Finite S_p := hSp_fin.to_subtype
      let eP := Finite.equivFin S_p
      let nP := Nat.card S_p
      -- Build the combined finite sheet array `E : Fin (nD + 2 * nP) → Euc 2 → M` on `KE := closedBall 0 1`.
      let E : Fin (nD + (nP + nP)) → Euc 2 → M := fun idx =>
        if h1 : idx.1 < nD then
          discCoreMap4D (discCInf (eD.symm ⟨idx.1, h1⟩).1)
        else if h2 : idx.1 - nD < nP then
          let k' := eP.symm ⟨idx.1 - nD, h2⟩
          fun u => (G k'.1 k'.2.1).extMap (sphereS2HemispherePlus u, 0)
        else
          let k' := eP.symm ⟨idx.1 - nD - nP, by omega⟩
          fun u => (G k'.1 k'.2.1).extMap (sphereS2HemisphereMinusOriented u, 0)
      let KE : Fin (nD + (nP + nP)) → Set (Euc 2) := fun _ => Metric.closedBall 0 1
      have hE_sm : ∀ idx, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (E idx) := fun idx => by
        dsimp only [E]
        split_ifs with h1 h2
        · exact (discCInf _).contMDiff_extMap.comp
            ((contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff)
        · exact (annular_plus_minus_coreMap_Swarm _).1
        · exact (annular_plus_minus_coreMap_Swarm _).2
      have hE_disj_south : ∀ idx, Disjoint (E idx '' KE idx)
          ((G_boost k₀).framing '' ({w : SphereS2 | w.1 2 ≤ 0} ×ˢ Set.univ)) := fun idx => by
        rw [Set.disjoint_left]
        rintro x ⟨u, hu, rfl⟩ hS
        have hB : E idx u ∈ B' k₀ := hGb_B' k₀ hS
        dsimp only [E] at hB
        split_ifs at hB with h1 h2
        · have hmem : discCoreMap4D (discCInf (eD.symm ⟨idx.1, h1⟩).1) u ∈
              Set.range (discCInf (eD.symm ⟨idx.1, h1⟩).1).core :=
            ⟨⟨u, hu⟩, ((discCInf _).extMap_eq (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).symm⟩
          exact (hB'_sub k₀ (subset_closure hB)).2 (mem_iUnion.mpr ⟨_, hmem⟩)
        · let k' := eP.symm ⟨idx.1 - nD, h2⟩
          have hne' : k₀ ≠ k'.1 := fun h => by have := k'.2.1; rw [← h, hk₀] at this; omega
          have hmem : (G k'.1 k'.2.1).extMap (sphereS2HemispherePlus u, 0) ∈ Set.range (G k'.1 k'.2.1).framing :=
            ⟨(⟨sphereS2HemispherePlus u, sphereS2HemispherePlus_mem_sphere u⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
              ((G k'.1 k'.2.1).extMap_eq _ _).symm⟩
          exact (hsub k'.1 k'.2.1 hmem).2 (mem_iUnion.mpr ⟨⟨k₀, hne'⟩, subset_closure hB⟩)
        · let k' := eP.symm ⟨idx.1 - nD - nP, by omega⟩
          have hne' : k₀ ≠ k'.1 := fun h => by have := k'.2.1; rw [← h, hk₀] at this; omega
          have hmem : (G k'.1 k'.2.1).extMap (sphereS2HemisphereMinusOriented u, 0) ∈ Set.range (G k'.1 k'.2.1).framing :=
            ⟨(⟨sphereS2HemisphereMinusOriented u, sphereS2HemisphereMinusOriented_mem_sphere u⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
              ((G k'.1 k'.2.1).extMap_eq _ _).symm⟩
          exact (hsub k'.1 k'.2.1 hmem).2 (mem_iUnion.mpr ⟨⟨k₀, hne'⟩, subset_closure hB⟩)
      -- Open perturbation neighborhood `V_cap` for the upper hemisphere of `G_boost k₀`
      let C_other : Set M := ⋃ k' : {k' : χ // k' ≠ k₀}, closure (B' k'.1)
      have hCother_cl : IsClosed C_other :=
        (hB'_lf.comp_injective (g := (Subtype.val : {k' : χ // k' ≠ k₀} → χ))
          Subtype.val_injective).isClosed_iUnion fun _ => isClosed_closure
      have hSouth_cl : IsClosed ((G_boost k₀).framing '' ({w : SphereS2 | w.1 2 ≤ 0} ×ˢ Set.univ)) := by
        apply IsCompact.isClosed
        exact (((isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val)
          continuous_const).isCompact).prod isCompact_univ).image (G_boost k₀).framing.continuous
      let V_cap : Set M := W0 k₀ ∩ Ocolᶜ ∩ Osphᶜ ∩ C_otherᶜ ∩
        ((G_boost k₀).framing '' ({w : SphereS2 | w.1 2 ≤ 0} ×ˢ Set.univ))ᶜ
      have hV_open : IsOpen V_cap :=
        ((((hW0_open k₀).inter hOcol.isOpen_compl).inter hOsph.isOpen_compl).inter
          hCother_cl.isOpen_compl).inter hSouth_cl.isOpen_compl
      have hV_sub : (G_boost k₀).framing '' ({w : SphereS2 | 0 < w.1 2} ×ˢ Set.univ) ⊆ V_cap := by
        rintro _ ⟨⟨w, v⟩, ⟨hw, _⟩, rfl⟩
        have h1 := hGb_sub k₀ ⟨(w, v), rfl⟩
        refine ⟨⟨⟨⟨h1.1.1, h1.1.2⟩, hGb_hi k₀ w v hw.le⟩, h1.2⟩, ?_⟩
        exact Set.disjoint_left.mp (hGb_disj k₀) ⟨(w, v), ⟨hw, trivial⟩, rfl⟩
      have hV_disj : Disjoint V_cap ((G_boost k₀).framing '' ({w : SphereS2 | w.1 2 ≤ 0} ×ˢ Set.univ)) :=
        Set.disjoint_left.mpr fun _ hV hS => hV.2 hS
      obtain ⟨G₀', hG₀'_bij, hG₀'_sfrm, hG₀'_score, hG₀'_sloc, hG₀'_upV,
          hG₀'_sfin, hG₀'_str, hG₀'_Efin, hG₀'_Etr⟩ :=
        exists_perturbation_upperHemisphere_annular_4d (G_boost k₀) (hGb_reg k₀)
          (hGb_inj k₀) (hGb_disj k₀) (E := E) (KE := KE) (UE := fun _ => Set.univ)
          (fun _ => isCompact_closedBall 0 1) (fun _ => isOpen_univ) (fun _ => subset_univ _)
          (fun idx => (hE_sm idx).contMDiffOn) hE_disj_south
          V_cap hV_open hV_sub hV_disj
      have hG₀'_sub : Set.range G₀'.framing ⊆ W0 k₀ ∩ Ocolᶜ ∩ C_otherᶜ := by
        rintro _ ⟨⟨w, v⟩, rfl⟩
        by_cases hw : 0 < w.1 2
        · have hv := hG₀'_upV w v hw
          exact ⟨⟨hv.1.1.1.1, hv.1.1.1.2⟩, hv.1.2⟩
        · push Not at hw
          rw [hG₀'_sfrm w v hw]
          exact hGb_sub k₀ ⟨(w, ⟨(1 / 2 : ℝ) • v.1, _⟩), rfl⟩
      have hG₀'_up_sph : ∀ (w : SphereS2) (v : ClosedD2), 0 < w.1 2 → G₀'.framing (w, v) ∉ Osph :=
        fun w v hw => (hG₀'_upV w v hw).1.1.2
      -- Disc intersections for `G₀'`
      have hG₀'_disc_fin : ∀ l, {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = G₀'.core q.2}.Finite := fun l => by
        by_cases hl : l ∈ S_d
        · let idx : Fin (nD + (nP + nP)) := ⟨(eD ⟨l, hl⟩).1, Nat.lt_of_lt_of_le (eD ⟨l, hl⟩).2 (Nat.le_add_right _ _)⟩
          have hE_eq : E idx = discCoreMap4D (discCInf l) := by
            dsimp only [E, idx]
            rw [dite_eq_left (eD ⟨l, hl⟩).2]
            have : eD.symm ⟨(eD ⟨l, hl⟩).1, (eD ⟨l, hl⟩).2⟩ = ⟨l, hl⟩ := eD.symm_apply_apply _
            rw [this]
          have hfinE := hG₀'_Efin idx
          rw [hE_eq] at hfinE
          let φ : SphereS2 × Euc 2 → ClosedD2 × SphereS2 := fun q =>
            (⟨if h : q.2 ∈ Metric.closedBall (0 : Euc 2) 1 then q.2 else 0, by
              split_ifs with h; exact h; exact mem_closedBall_self zero_le_one⟩, q.1)
          refine (hfinE.image φ).subset ?_
          rintro ⟨u, w⟩ hEq
          refine ⟨(w, u.1), ⟨u.2, ?_⟩, ?_⟩
          · change G₀'.core w = (discCInf l).extMap (euc2ProdToEuc4 (u.1, 0))
            rw [← hEq]; exact ((discCInf l).extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
          · exact Prod.ext (Subtype.ext (dite_eq_left u.2)) rfl
        · have hemp : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = G₀'.core q.2} = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            rintro ⟨u, w⟩ hEq
            exact hl ⟨(discCInf l).core u, ⟨u, rfl⟩, subset_closure (hG₀'_sub ⟨(w, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm⟩).1.1⟩
          rw [hemp]; exact Set.finite_empty
      have hG₀'_disc_tr : ∀ l (u : ClosedD2) (w : SphereS2), (discCInf l).core u = G₀'.core w →
          0 < w.1 2 ∧ IsManifoldTransverseAt 4 (discCoreMap4D (discCInf l))
            (annularSphereLocalCoreMap4D G₀' w) u.1 (sphereLocalCoord4D w) := fun l u w hEq => by
        have hl : l ∈ S_d := ⟨(discCInf l).core u, ⟨u, rfl⟩,
          subset_closure (hG₀'_sub ⟨(w, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm⟩).1.1⟩
        let idx : Fin (nD + (nP + nP)) := ⟨(eD ⟨l, hl⟩).1, Nat.lt_of_lt_of_le (eD ⟨l, hl⟩).2 (Nat.le_add_right _ _)⟩
        have hE_eq : E idx = discCoreMap4D (discCInf l) := by
          dsimp only [E, idx]
          rw [dite_eq_left (eD ⟨l, hl⟩).2]
          have : eD.symm ⟨(eD ⟨l, hl⟩).1, (eD ⟨l, hl⟩).2⟩ = ⟨l, hl⟩ := eD.symm_apply_apply _
          rw [this]
        have hEqE : G₀'.core w = E idx u.1 := by
          rw [hE_eq, ← hEq]; exact ((discCInf l).extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        obtain ⟨hpos, htr⟩ := hG₀'_Etr idx w u.1 u.2 hEqE
        rw [hE_eq] at htr
        have hEq_loc : annularSphereLocalCoreMap4D G₀' w (sphereLocalCoord4D w) = discCoreMap4D (discCInf l) u.1 := by
          rw [annularSphereLocalCoreMap4D_apply_coord, hEqE, hE_eq]
        exact ⟨hpos, isManifoldTransverseAt_symm_Swarm orient hEq_loc htr⟩
      -- Mutual intersections between `G₀'` and `G k' hk'` (`f k' < n`)
      have hG₀'_past_fin : ∀ k' (hk' : f k' < n),
          {q : SphereS2 × SphereS2 | G₀'.core q.1 = (G k' hk').core q.2}.Finite := fun k' hk' => by
        by_cases hmem : k' ∈ S_p
        · have hltP := (eP ⟨k', hmem⟩).2
          let i1 : Fin (nD + (nP + nP)) := ⟨nD + (eP ⟨k', hmem⟩).1, by omega⟩
          let i2 : Fin (nD + (nP + nP)) := ⟨nD + nP + (eP ⟨k', hmem⟩).1, by omega⟩
          have hE1 : E i1 = fun u => (G k' hk').extMap (sphereS2HemispherePlus u, 0) := by
            dsimp only [E, i1]
            have h1 : ¬ nD + (eP ⟨k', hmem⟩).1 < nD := by omega
            have h2 : nD + (eP ⟨k', hmem⟩).1 - nD < nP := by rw [Nat.add_sub_cancel_left]; exact hltP
            rw [dite_eq_right h1, dite_eq_left h2]
            have heq : (⟨nD + (eP ⟨k', hmem⟩).1 - nD, h2⟩ : Fin nP) = eP ⟨k', hmem⟩ := Fin.ext (Nat.add_sub_cancel_left _ _)
            rw [heq, eP.symm_apply_apply]
          have hE2 : E i2 = fun u => (G k' hk').extMap (sphereS2HemisphereMinusOriented u, 0) := by
            dsimp only [E, i2]
            have h1 : ¬ nD + nP + (eP ⟨k', hmem⟩).1 < nD := by omega
            have h2 : ¬ nD + nP + (eP ⟨k', hmem⟩).1 - nD < nP := by omega
            rw [dite_eq_right h1, dite_eq_right h2]
            have hsub_idx : nD + nP + (eP ⟨k', hmem⟩).1 - nD - nP = (eP ⟨k', hmem⟩).1 := by
              rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
            have heq : (⟨nD + nP + (eP ⟨k', hmem⟩).1 - nD - nP, hsub_idx.symm ▸ hltP⟩ : Fin nP) = eP ⟨k', hmem⟩ :=
              Fin.ext hsub_idx
            rw [heq, eP.symm_apply_apply]
          let φ₁ : SphereS2 × Euc 2 → SphereS2 × SphereS2 := fun q => (q.1, ⟨sphereS2HemispherePlus q.2, sphereS2HemispherePlus_mem_sphere q.2⟩)
          let φ₂ : SphereS2 × Euc 2 → SphereS2 × SphereS2 := fun q => (q.1, ⟨sphereS2HemisphereMinusOriented q.2, sphereS2HemisphereMinusOriented_mem_sphere q.2⟩)
          refine (((hG₀'_Efin i1).image φ₁).union ((hG₀'_Efin i2).image φ₂)).subset ?_
          rintro ⟨w₁, w₂⟩ hEq
          by_cases hw₂ : 0 ≤ w₂.1 2
          · left
            refine ⟨(w₁, sphereLocalCoord4D w₂), ⟨mem_closedBall_zero_iff.mpr (sphereLocalCoord4D_norm_le_one w₂), ?_⟩, ?_⟩
            · rw [hE1, hEq, annular_core_eq_extMap_zero_Swarm]; unfold sphereLocalParam4D; rw [ite_eq_left hw₂]
            · exact Prod.ext rfl (Subtype.ext (by
                have h := sphereLocalParam4D_apply_coord w₂; unfold sphereLocalParam4D at h; rw [ite_eq_left hw₂] at h; exact h))
          · right; push Not at hw₂
            refine ⟨(w₁, sphereLocalCoord4D w₂), ⟨mem_closedBall_zero_iff.mpr (sphereLocalCoord4D_norm_le_one w₂), ?_⟩, ?_⟩
            · rw [hE2, hEq, annular_core_eq_extMap_zero_Swarm]; unfold sphereLocalParam4D; rw [ite_eq_right (not_le_of_gt hw₂)]
            · exact Prod.ext rfl (Subtype.ext (by
                have h := sphereLocalParam4D_apply_coord w₂; unfold sphereLocalParam4D at h; rw [ite_eq_right (not_le_of_gt hw₂)] at h; exact h))
        · have hemp : {q : SphereS2 × SphereS2 | G₀'.core q.1 = (G k' hk').core q.2} = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            rintro ⟨w₁, w₂⟩ hEq
            exact hmem ⟨hk', G₀'.core w₁,
              subset_closure (hsub k' hk' ⟨(w₂, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm⟩).1.1,
              subset_closure (hG₀'_sub ⟨(w₁, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩).1.1⟩
          rw [hemp]; exact Set.finite_empty
      have hG₀'_past_tr : ∀ k' (hk' : f k' < n) w₁ w₂, G₀'.core w₁ = (G k' hk').core w₂ →
          0 < w₁.1 2 ∧ 0 < w₂.1 2 ∧
          IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D G₀' w₁)
            (annularSphereLocalCoreMap4D (G k' hk') w₂) (sphereLocalCoord4D w₁) (sphereLocalCoord4D w₂) := by
        intro k' hk' w₁ w₂ hEq
        have hmem : k' ∈ S_p := ⟨hk', G₀'.core w₁,
          subset_closure (hsub k' hk' ⟨(w₂, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm⟩).1.1,
          subset_closure (hG₀'_sub ⟨(w₁, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩).1.1⟩
        have hw₂_pos : 0 < w₂.1 2 := by
          by_contra hle; push Not at hle
          have hB' : (G k' hk').core w₂ ∈ B' k' := by
            rw [hsc k' hk' w₂ hle]
            exact hGb_B' k' ⟨(w₂, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hle, trivial⟩, rfl⟩
          have hne' : k' ≠ k₀ := fun h => by rw [h, hk₀] at hk'; omega
          exact (hG₀'_sub ⟨(w₁, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩).2
            (mem_iUnion.mpr ⟨⟨k', hne'⟩, hEq ▸ subset_closure hB'⟩)
        let i1 : Fin (nD + (nP + nP)) := ⟨nD + (eP ⟨k', hmem⟩).1, by have := (eP ⟨k', hmem⟩).2; omega⟩
        have hE1 : E i1 = fun u => (G k' hk').extMap (sphereS2HemispherePlus u, 0) := by
          dsimp only [E, i1]
          have h1 : ¬ nD + (eP ⟨k', hmem⟩).1 < nD := by omega
          have h2 : nD + (eP ⟨k', hmem⟩).1 - nD < nP := by rw [Nat.add_sub_cancel_left]; exact (eP ⟨k', hmem⟩).2
          rw [dite_eq_right h1, dite_eq_left h2]
          have heq : (⟨nD + (eP ⟨k', hmem⟩).1 - nD, h2⟩ : Fin nP) = eP ⟨k', hmem⟩ := Fin.ext (Nat.add_sub_cancel_left _ _)
          rw [heq, eP.symm_apply_apply]
        have hEqE : G₀'.core w₁ = E i1 (sphereLocalCoord4D w₂) := by
          rw [hE1, hEq, annular_core_eq_extMap_zero_Swarm]; unfold sphereLocalParam4D; rw [ite_eq_left hw₂_pos.le]
        obtain ⟨hw₁_pos, htr⟩ := hG₀'_Etr i1 w₁ (sphereLocalCoord4D w₂)
          (mem_closedBall_zero_iff.mpr (sphereLocalCoord4D_norm_le_one w₂)) hEqE
        rw [hE1, ← annular_coreMap_eq_plus_of_nonneg_Swarm (G k' hk') hw₂_pos.le] at htr
        exact ⟨hw₁_pos, hw₂_pos, htr⟩
      -- Assemble `State (n + 1)`
      let G' : ∀ k : χ, f k < n + 1 → AnnularCInfFramedSphere M ∅ := fun k hk =>
        if hlt : f k < n then G k hlt else G₀'
      have hG'_eq_old : ∀ k (hk : f k < n), G' k (Nat.lt_succ_of_lt hk) = G k hk :=
        fun k hk => dite_eq_left hk
      have hG'_eq_new : ∀ k (hk : f k < n + 1), ¬ f k < n → k = k₀ := fun k hk hnl =>
        f.injective (by rw [hk₀]; omega)
      refine ⟨⟨⟨G', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hG'_eq_old⟩⟩
      · intro k hk w v; dsimp only [G']; split_ifs with hlt
        · exact hbij k hlt w v
        · have heq := hG'_eq_new k hk hlt; subst heq; exact hG₀'_bij w v
      · intro k hk; dsimp only [G']; split_ifs with hlt
        · exact hsub k hlt
        · have heq := hG'_eq_new k hk hlt; subst heq; exact hG₀'_sub
      · intro k hk w hw; dsimp only [G']; split_ifs with hlt
        · exact hsc k hlt w hw
        · have heq := hG'_eq_new k hk hlt; subst heq; exact hG₀'_score w hw
      · intro k hk; dsimp only [G']; split_ifs with hlt
        · exact hsl k hlt
        · have heq := hG'_eq_new k hk hlt; subst heq; exact hG₀'_sloc
      · intro k hk w v hw; dsimp only [G']; split_ifs with hlt
        · exact hup k hlt w v hw
        · have heq := hG'_eq_new k hk hlt; subst heq; exact hG₀'_up_sph w v hw
      · intro k hk; dsimp only [G']; split_ifs with hlt
        · exact hsfin k hlt
        · have heq := hG'_eq_new k hk hlt; subst heq; exact hG₀'_sfin
      · intro k hk w₁ w₂ hne hEq; dsimp only [G'] at hEq ⊢; split_ifs at hEq ⊢ with hlt
        · exact hstr k hlt w₁ w₂ hne hEq
        · have heq := hG'_eq_new k hk hlt; subst heq; exact hG₀'_str w₁ w₂ hne hEq
      · intro k hk l; dsimp only [G']; split_ifs with hlt
        · exact hdfin k hlt l
        · have heq := hG'_eq_new k hk hlt; subst heq; exact hG₀'_disc_fin l
      · intro k hk l u w hEq; dsimp only [G'] at hEq ⊢; split_ifs at hEq ⊢ with hlt
        · exact hdtr k hlt l u w hEq
        · have heq := hG'_eq_new k hk hlt; subst heq; exact hG₀'_disc_tr l u w hEq
      · intro k₁ hk₁ k₂ hk₂ hne
        dsimp only [G']
        by_cases h1 : f k₁ < n <;> by_cases h2 : f k₂ < n
        · rw [dite_eq_left h1, dite_eq_left h2]; exact hmfin k₁ h1 k₂ h2 hne
        · rw [dite_eq_left h1, dite_eq_right h2]
          have hk₂' := hG'_eq_new k₂ hk₂ h2; subst hk₂'
          have hfin := hG₀'_past_fin k₁ h1
          let sw : SphereS2 × SphereS2 → SphereS2 × SphereS2 := fun q => (q.2, q.1)
          exact (hfin.image sw).subset fun q hq => ⟨(q.2, q.1), hq.symm, rfl⟩
        · rw [dite_eq_right h1, dite_eq_left h2]
          have hk₁' := hG'_eq_new k₁ hk₁ h1; subst hk₁'
          exact hG₀'_past_fin k₂ h2
        · exact (hne ((hG'_eq_new k₁ hk₁ h1).trans (hG'_eq_new k₂ hk₂ h2).symm)).elim
      · intro k₁ hk₁ k₂ hk₂ hne w₁ w₂ hEq
        dsimp only [G'] at hEq ⊢
        by_cases h1 : f k₁ < n <;> by_cases h2 : f k₂ < n
        · rw [dite_eq_left h1, dite_eq_left h2] at hEq ⊢
          exact hmtr k₁ h1 k₂ h2 hne w₁ w₂ hEq
        · rw [dite_eq_left h1, dite_eq_right h2] at hEq ⊢
          have hk₂' := hG'_eq_new k₂ hk₂ h2; subst hk₂'
          obtain ⟨h2p, h1p, htr⟩ := hG₀'_past_tr k₁ h1 w₂ w₁ hEq.symm
          have hEq_loc : annularSphereLocalCoreMap4D G₀' w₂ (sphereLocalCoord4D w₂) =
              annularSphereLocalCoreMap4D (G k₁ h1) w₁ (sphereLocalCoord4D w₁) := by
            rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hEq.symm
          exact ⟨h1p, h2p, isManifoldTransverseAt_symm_Swarm orient hEq_loc htr⟩
        · rw [dite_eq_right h1, dite_eq_left h2] at hEq ⊢
          have hk₁' := hG'_eq_new k₁ hk₁ h1; subst hk₁'
          exact hG₀'_past_tr k₂ h2 w₁ w₂ hEq
        · exact (hne ((hG'_eq_new k₁ hk₁ h1).trans (hG'_eq_new k₂ hk₂ h2).symm)).elim
    · -- No `k₀` with `f k₀ = n`: trivial lift from `n` to `n + 1`.
      have hlt_of : ∀ k, f k < n + 1 → f k < n := fun k hk => by
        by_contra hnl; exact hex ⟨k, by omega⟩
      refine ⟨⟨⟨fun k hk => G k (hlt_of k hk),
        fun k hk => hbij k (hlt_of k hk),
        fun k hk => hsub k (hlt_of k hk),
        fun k hk => hsc k (hlt_of k hk),
        fun k hk => hsl k (hlt_of k hk),
        fun k hk => hup k (hlt_of k hk),
        fun k hk => hsfin k (hlt_of k hk),
        fun k hk => hstr k (hlt_of k hk),
        fun k hk => hdfin k (hlt_of k hk),
        fun k hk => hdtr k (hlt_of k hk),
        fun k₁ hk₁ k₂ hk₂ => hmfin k₁ (hlt_of k₁ hk₁) k₂ (hlt_of k₂ hk₂),
        fun k₁ hk₁ k₂ hk₂ => hmtr k₁ (hlt_of k₁ hk₁) k₂ (hlt_of k₂ hk₂)⟩,
        fun _ _ => rfl⟩⟩
  let step : ∀ (n : ℕ) (st : State n), { st' : State (n + 1) // ∀ k (hk : f k < n), st'.1 k (Nat.lt_succ_of_lt hk) = st.1 k hk } :=
    fun n st => Classical.choice (hstep n st)
  let st0 : State 0 := ⟨fun k hk => absurd hk (Nat.not_lt_zero _),
    fun k hk => absurd hk (Nat.not_lt_zero _), fun k hk => absurd hk (Nat.not_lt_zero _),
    fun k hk => absurd hk (Nat.not_lt_zero _), fun k hk => absurd hk (Nat.not_lt_zero _),
    fun k hk => absurd hk (Nat.not_lt_zero _), fun k hk => absurd hk (Nat.not_lt_zero _),
    fun k hk => absurd hk (Nat.not_lt_zero _), fun k hk => absurd hk (Nat.not_lt_zero _),
    fun k hk => absurd hk (Nat.not_lt_zero _), fun k hk => absurd hk (Nat.not_lt_zero _),
    fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  let seq : ∀ n : ℕ, State n := Nat.rec st0 (fun n s => (step n s).1)
  have hseq_mono : ∀ m n (hmn : m ≤ n) k (hk : f k < m),
      (seq n).1 k (lt_of_lt_of_le hk hmn) = (seq m).1 k hk := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _; rfl
    | @step d hmd ih =>
      intro k hk
      exact ((step d (seq d)).2 k (lt_of_lt_of_le hk hmd)).trans (ih k hk)
  let G₂ : χ → AnnularCInfFramedSphere M ∅ := fun k => (seq (f k + 1)).1 k (Nat.lt_succ_self _)
  refine ⟨G₂,
    fun k => (seq (f k + 1)).2.1 k _,
    fun k => (seq (f k + 1)).2.2.1 k _,
    fun k => (seq (f k + 1)).2.2.2.1 k _,
    fun k => (seq (f k + 1)).2.2.2.2.1 k _,
    fun k => (seq (f k + 1)).2.2.2.2.2.1 k _,
    fun k => (seq (f k + 1)).2.2.2.2.2.2.1 k _,
    fun k => (seq (f k + 1)).2.2.2.2.2.2.2.1 k _,
    fun k => (seq (f k + 1)).2.2.2.2.2.2.2.2.1 k _,
    fun k => (seq (f k + 1)).2.2.2.2.2.2.2.2.2.1 k _, ?_, ?_⟩
  · intro k₁ k₂ hne
    let N := max (f k₁) (f k₂) + 1
    have h1 : G₂ k₁ = (seq N).1 k₁ (by omega) := (hseq_mono (f k₁ + 1) N (by omega) k₁ (Nat.lt_succ_self _)).symm
    have h2 : G₂ k₂ = (seq N).1 k₂ (by omega) := (hseq_mono (f k₂ + 1) N (by omega) k₂ (Nat.lt_succ_self _)).symm
    rw [h1, h2]
    exact (seq N).2.2.2.2.2.2.2.2.2.2.1 k₁ (by omega) k₂ (by omega) hne
  · intro k₁ k₂ hne w₁ w₂ hEq
    let N := max (f k₁) (f k₂) + 1
    have h1 : G₂ k₁ = (seq N).1 k₁ (by omega) := (hseq_mono (f k₁ + 1) N (by omega) k₁ (Nat.lt_succ_self _)).symm
    have h2 : G₂ k₂ = (seq N).1 k₂ (by omega) := (hseq_mono (f k₂ + 1) N (by omega) k₂ (Nat.lt_succ_self _)).symm
    rw [h1, h2] at hEq ⊢
    exact (seq N).2.2.2.2.2.2.2.2.2.2.2 k₁ (by omega) k₂ (by omega) hne w₁ w₂ hEq

/-- Public output bundle of Section 2: a locally finite, regular, oriented, offset-aligned,
general-position system of paired opposite-sign partner spheres with exact algebraic
cancellation against discs, themselves, and each other. -/
structure Step3GenericPairedPartners_Swarm
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {ι κ : Type}
    {belt : ι → AnnularCInfFramedSphere M ∅}
    {att : κ → AnnularCInfFramedSphere M ∅}
    {perm : ι ≃ κ} {p : ι → M}
    (D : Step3GeometricDualPackage_A7 belt att)
    (Col : Step3OuterCollarAvoidingDuals_A7 perm p D)
    {K_D : Set M} {b_D : Col.χ → FramedDiskBoundary M K_D}
    (discCInf : ∀ l : Col.χ, CInfFramedDisc (b_D l))
    (targetSign targetFrameSign : Col.χ → ℤ) where
  G₀ : Col.χ → AnnularCInfFramedSphere M ∅
  v₁ : Col.χ → Euc 2
  v₂ : Col.χ → Euc 2
  ρ_pole : Col.χ → ℝ
  hρ_pos : ∀ k, 0 < ρ_pole k
  hρ_le : ∀ k, ρ_pole k ≤ 1 / 4
  hv₁_lt : ∀ k, ‖v₁ k‖ < ρ_pole k / 2
  hv₂_lt : ∀ k, ‖v₂ k‖ < ρ_pole k / 2
  hv_ne : ∀ k, v₁ k ≠ v₂ k
  -- Reference pushoffs (using radius `ρ_pole k / 4`; core & localCoreMap are independent of radius!)
  gP₀ : Col.χ → AnnularCInfFramedSphere M ∅
  gN₀ : Col.χ → AnnularCInfFramedSphere M ∅
  hgP₀_def : ∀ k, gP₀ k = (G₀ k).shiftFrame (v₁ k) (ρ_pole k / 4) (by linarith [hρ_pos k])
    (by linarith [hv₁_lt k, hρ_le k])
  hgN₀_def : ∀ k, gN₀ k = ((G₀ k).shiftFrame (v₂ k) (ρ_pole k / 4) (by linarith [hρ_pos k])
    (by linarith [hv₂_lt k, hρ_le k])).reverseOrientZ4D
  -- Regularity, LF, collar avoidance
  hG₀_bij : ∀ (k : Col.χ) (w : SphereS2) (v : ClosedD2),
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((G₀ k).framing (w, v)) ∘ annularSphereLocalFramedMap4D (G₀ k) w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))
  hG₀_lf : LocallyFinite (fun k => Set.range (G₀ k).framing)
  hG₀_disj_Ocol : ∀ k, Disjoint (Set.range (G₀ k).framing)
    (⋃ l, closure (Col.C.φ l '' whitneyModelOuterThickOpen))
  -- Intrinsic frame orientation and pole-ball isolation
  hG₀_frameSign : ∀ k, step3AnnularFrameSign orient (G₀ k) southPoleS2
    ⟨0, mem_closedBall_self zero_le_one⟩ = targetFrameSign k
  hG₀_pole_unique : ∀ (k : Col.χ) (v : ClosedD2), ‖v.1‖ < ρ_pole k → ∀ w : SphereS2,
    (G₀ k).framing (w, v) ∈ Set.range (att (Col.pairY k)).core ↔ w = southPoleS2
  hG₀_pole_avoid_other : ∀ (k : Col.χ) (v : ClosedD2), ‖v.1‖ < ρ_pole k → ∀ (w : SphereS2) (i : ι ⊕ κ),
    i ≠ Sum.inr (Col.pairY k) →
    (G₀ k).framing (w, v) ∉ Set.range (SmoothOuterCollarSystem.sph belt att i).core
  hG₀_pole_hits_inj : ∀ k : Col.χ,
    Set.InjOn (fun v : ClosedD2 => (G₀ k).framing (southPoleS2, v)) {v | ‖v.1‖ < ρ_pole k}
  hG₀_pole_hits_disj : ∀ (k₁ k₂ : Col.χ), k₁ ≠ k₂ → ∀ (v₁' v₂' : ClosedD2),
    ‖v₁'.1‖ < ρ_pole k₁ → ‖v₂'.1‖ < ρ_pole k₂ →
    (G₀ k₁).framing (southPoleS2, v₁') ≠ (G₀ k₂).framing (southPoleS2, v₂')
  hG₀_shift_hit_sign : ∀ (k : Col.χ) (v : Euc 2), ‖v‖ < ρ_pole k →
    ∀ (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1),
      let Gv := (G₀ k).shiftFrame v r hr hb
      (∃! x : SphereS2, (att (Col.pairY k)).core x = Gv.core southPoleS2) ∧
      ∀ x : SphereS2, (att (Col.pairY k)).core x = Gv.core southPoleS2 →
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att (Col.pairY k)) x)
          (annularSphereLocalCoreMap4D Gv southPoleS2) (sphereLocalCoord4D x)
          (sphereLocalCoord4D southPoleS2) = targetSign k
  -- Self & mutual intersections of `(gP₀ k, gN₀ k)`
  hself_PP_fin : ∀ k, {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gP₀ k).core q.1 = (gP₀ k).core q.2}.Finite
  hself_NN_fin : ∀ k, {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gN₀ k).core q.1 = (gN₀ k).core q.2}.Finite
  hself_PN_fin : ∀ k, {q : SphereS2 × SphereS2 | (gP₀ k).core q.1 = (gN₀ k).core q.2}.Finite
  hself_PP_zone : ∀ k w₁ w₂, w₁ ≠ w₂ → (gP₀ k).core w₁ = (gP₀ k).core w₂ → -1 / 4 < w₁.1 2 ∧ -1 / 4 < w₂.1 2
  hself_NN_zone : ∀ k w₁ w₂, w₁ ≠ w₂ → (gN₀ k).core w₁ = (gN₀ k).core w₂ → w₁.1 2 < 1 / 4 ∧ w₂.1 2 < 1 / 4
  hself_PN_zone : ∀ k wP wN, (gP₀ k).core wP = (gN₀ k).core wN → -1 / 4 < wP.1 2 ∧ wN.1 2 < 1 / 4
  hself_PP_tr : ∀ k (q : SphereS2 × SphereS2), q.1 ≠ q.2 → (gP₀ k).core q.1 = (gP₀ k).core q.2 →
    manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP₀ k) q.1)
      (annularSphereLocalCoreMap4D (gP₀ k) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  hself_NN_tr : ∀ k (q : SphereS2 × SphereS2), q.1 ≠ q.2 → (gN₀ k).core q.1 = (gN₀ k).core q.2 →
    manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gN₀ k) q.1)
      (annularSphereLocalCoreMap4D (gN₀ k) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  hself_PN_tr : ∀ k (q : SphereS2 × SphereS2), (gP₀ k).core q.1 = (gN₀ k).core q.2 →
    manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP₀ k) q.1)
      (annularSphereLocalCoreMap4D (gN₀ k) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  hself_cancel : ∀ k,
    letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gP₀ k).core q.1 = (gP₀ k).core q.2} := (hself_PP_fin k).fintype
    letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gN₀ k).core q.1 = (gN₀ k).core q.2} := (hself_NN_fin k).fintype
    letI : Fintype {q : SphereS2 × SphereS2 | (gP₀ k).core q.1 = (gN₀ k).core q.2} := (hself_PN_fin k).fintype
    (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gP₀ k).core q.1 = (gP₀ k).core q.2},
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP₀ k) q.1.1)
        (annularSphereLocalCoreMap4D (gP₀ k) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
    (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gN₀ k).core q.1 = (gN₀ k).core q.2},
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gN₀ k) q.1.1)
        (annularSphereLocalCoreMap4D (gN₀ k) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
    2 * (∑ q : {q : SphereS2 × SphereS2 | (gP₀ k).core q.1 = (gN₀ k).core q.2},
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP₀ k) q.1.1)
        (annularSphereLocalCoreMap4D (gN₀ k) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0
  -- Disc intersections with `(gP₀ k, gN₀ k)`
  hdisc_P_fin : ∀ l k, {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = (gP₀ k).core q.2}.Finite
  hdisc_N_fin : ∀ l k, {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = (gN₀ k).core q.2}.Finite
  hdisc_P_zone : ∀ l k u w, (discCInf l).core u = (gP₀ k).core w → -1 / 4 < w.1 2
  hdisc_N_zone : ∀ l k u w, (discCInf l).core u = (gN₀ k).core w → w.1 2 < 1 / 4
  hdisc_P_tr : ∀ l k (q : ClosedD2 × SphereS2), (discCInf l).core q.1 = (gP₀ k).core q.2 →
    manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
      (annularSphereLocalCoreMap4D (gP₀ k) q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0
  hdisc_N_tr : ∀ l k (q : ClosedD2 × SphereS2), (discCInf l).core q.1 = (gN₀ k).core q.2 →
    manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
      (annularSphereLocalCoreMap4D (gN₀ k) q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0
  hdisc_cancel : ∀ l k,
    letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = (gP₀ k).core q.2} := (hdisc_P_fin l k).fintype
    letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = (gN₀ k).core q.2} := (hdisc_N_fin l k).fintype
    (∑ q : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = (gP₀ k).core q.2},
      manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
        (annularSphereLocalCoreMap4D (gP₀ k) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) +
    (∑ q : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = (gN₀ k).core q.2},
      manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
        (annularSphereLocalCoreMap4D (gN₀ k) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = 0
  -- Cross-index intersections (`k₁ ≠ k₂`): ALL 4 pairings `(P/N) × (P/N)` are finite, transverse, in zone, and cancel!
  hcross_PP_fin : ∀ k₁ k₂, k₁ ≠ k₂ → {q : SphereS2 × SphereS2 | (gP₀ k₁).core q.1 = (gP₀ k₂).core q.2}.Finite
  hcross_PN_fin : ∀ k₁ k₂, k₁ ≠ k₂ → {q : SphereS2 × SphereS2 | (gP₀ k₁).core q.1 = (gN₀ k₂).core q.2}.Finite
  hcross_NP_fin : ∀ k₁ k₂, k₁ ≠ k₂ → {q : SphereS2 × SphereS2 | (gN₀ k₁).core q.1 = (gP₀ k₂).core q.2}.Finite
  hcross_NN_fin : ∀ k₁ k₂, k₁ ≠ k₂ → {q : SphereS2 × SphereS2 | (gN₀ k₁).core q.1 = (gN₀ k₂).core q.2}.Finite
  hcross_PP_zone : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ w₁ w₂, (gP₀ k₁).core w₁ = (gP₀ k₂).core w₂ → -1 / 4 < w₁.1 2 ∧ -1 / 4 < w₂.1 2
  hcross_PN_zone : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ w₁ w₂, (gP₀ k₁).core w₁ = (gN₀ k₂).core w₂ → -1 / 4 < w₁.1 2 ∧ w₂.1 2 < 1 / 4
  hcross_NP_zone : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ w₁ w₂, (gN₀ k₁).core w₁ = (gP₀ k₂).core w₂ → w₁.1 2 < 1 / 4 ∧ -1 / 4 < w₂.1 2
  hcross_NN_zone : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ w₁ w₂, (gN₀ k₁).core w₁ = (gN₀ k₂).core w₂ → w₁.1 2 < 1 / 4 ∧ w₂.1 2 < 1 / 4
  hcross_PP_tr : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ q : SphereS2 × SphereS2, (gP₀ k₁).core q.1 = (gP₀ k₂).core q.2 →
    manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP₀ k₁) q.1)
      (annularSphereLocalCoreMap4D (gP₀ k₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  hcross_PN_tr : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ q : SphereS2 × SphereS2, (gP₀ k₁).core q.1 = (gN₀ k₂).core q.2 →
    manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP₀ k₁) q.1)
      (annularSphereLocalCoreMap4D (gN₀ k₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  hcross_NP_tr : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ q : SphereS2 × SphereS2, (gN₀ k₁).core q.1 = (gP₀ k₂).core q.2 →
    manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gN₀ k₁) q.1)
      (annularSphereLocalCoreMap4D (gP₀ k₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  hcross_NN_tr : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ q : SphereS2 × SphereS2, (gN₀ k₁).core q.1 = (gN₀ k₂).core q.2 →
    manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gN₀ k₁) q.1)
      (annularSphereLocalCoreMap4D (gN₀ k₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  hcross_cancel : ∀ (k₁ k₂ : Col.χ) (hne : k₁ ≠ k₂),
    letI : Fintype {q : SphereS2 × SphereS2 | (gP₀ k₁).core q.1 = (gP₀ k₂).core q.2} := (hcross_PP_fin k₁ k₂ hne).fintype
    letI : Fintype {q : SphereS2 × SphereS2 | (gP₀ k₁).core q.1 = (gN₀ k₂).core q.2} := (hcross_PN_fin k₁ k₂ hne).fintype
    letI : Fintype {q : SphereS2 × SphereS2 | (gN₀ k₁).core q.1 = (gP₀ k₂).core q.2} := (hcross_NP_fin k₁ k₂ hne).fintype
    letI : Fintype {q : SphereS2 × SphereS2 | (gN₀ k₁).core q.1 = (gN₀ k₂).core q.2} := (hcross_NN_fin k₁ k₂ hne).fintype
    ((∑ q : {q : SphereS2 × SphereS2 | (gP₀ k₁).core q.1 = (gP₀ k₂).core q.2},
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP₀ k₁) q.1.1)
        (annularSphereLocalCoreMap4D (gP₀ k₂) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
     (∑ q : {q : SphereS2 × SphereS2 | (gN₀ k₁).core q.1 = (gP₀ k₂).core q.2},
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gN₀ k₁) q.1.1)
        (annularSphereLocalCoreMap4D (gP₀ k₂) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2))) +
    ((∑ q : {q : SphereS2 × SphereS2 | (gP₀ k₁).core q.1 = (gN₀ k₂).core q.2},
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP₀ k₁) q.1.1)
        (annularSphereLocalCoreMap4D (gN₀ k₂) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
     (∑ q : {q : SphereS2 × SphereS2 | (gN₀ k₁).core q.1 = (gN₀ k₂).core q.2},
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gN₀ k₁) q.1.1)
        (annularSphereLocalCoreMap4D (gN₀ k₂) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2))) = 0

/-- Helper: `shiftFrame` core and `annularSphereLocalCoreMap4D` depend only on the center `v`,
NOT on the normal radius `r`. -/
lemma annular_shiftFrame_core_indep_radius_Swarm
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (G : AnnularCInfFramedSphere M K)
    (v : Euc 2) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hb₁ : ‖v‖ + r₁ ≤ 1)
    (hr₂ : 0 < r₂) (hb₂ : ‖v‖ + r₂ ≤ 1) :
    (G.shiftFrame v r₁ hr₁ hb₁).core = (G.shiftFrame v r₂ hr₂ hb₂).core ∧
    ∀ w : SphereS2, annularSphereLocalCoreMap4D (G.shiftFrame v r₁ hr₁ hb₁) w =
      annularSphereLocalCoreMap4D (G.shiftFrame v r₂ hr₂ hb₂) w := by
  refine ⟨?_, fun w => ?_⟩
  · ext w
    change G.framing (w, ⟨v + r₁ • 0, _⟩) = G.framing (w, ⟨v + r₂ • 0, _⟩)
    congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
  · funext u
    change G.extMap (sphereLocalParam4D w u, v + r₁ • 0) =
      G.extMap (sphereLocalParam4D w u, v + r₂ • 0)
    simp

lemma annular_shiftFrame_revZ_core_indep_radius_Swarm
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (G : AnnularCInfFramedSphere M K)
    (v : Euc 2) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hb₁ : ‖v‖ + r₁ ≤ 1)
    (hr₂ : 0 < r₂) (hb₂ : ‖v‖ + r₂ ≤ 1) :
    (G.shiftFrame v r₁ hr₁ hb₁).reverseOrientZ4D.core =
      (G.shiftFrame v r₂ hr₂ hb₂).reverseOrientZ4D.core ∧
    ∀ w : SphereS2, annularSphereLocalCoreMap4D (G.shiftFrame v r₁ hr₁ hb₁).reverseOrientZ4D w =
      annularSphereLocalCoreMap4D (G.shiftFrame v r₂ hr₂ hb₂).reverseOrientZ4D w := by
  refine ⟨?_, fun w => ?_⟩
  · ext w
    change G.framing (reflectZSphereS2 w, ⟨v + r₁ • reflectV0Euc2CLE 0, _⟩) =
      G.framing (reflectZSphereS2 w, ⟨v + r₂ • reflectV0Euc2CLE 0, _⟩)
    congr 1; exact Prod.ext rfl (Subtype.ext (by simp [reflectV0Euc2CLE_zero]))
  · funext u
    change G.extMap (reflectZEuc3CLE (sphereLocalParam4D w u), v + r₁ • reflectV0Euc2CLE 0) =
      G.extMap (reflectZEuc3CLE (sphereLocalParam4D w u), v + r₂ • reflectV0Euc2CLE 0)
    simp [reflectV0Euc2CLE_zero]

private lemma sum_swap_annular_Swarm
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (A B : AnnularCInfFramedSphere M ∅)
    (hfinAB : {q : SphereS2 × SphereS2 | A.core q.1 = B.core q.2}.Finite)
    (hfinBA : {q : SphereS2 × SphereS2 | B.core q.1 = A.core q.2}.Finite) :
    letI : Fintype {q : SphereS2 × SphereS2 | A.core q.1 = B.core q.2} := hfinAB.fintype
    letI : Fintype {q : SphereS2 × SphereS2 | B.core q.1 = A.core q.2} := hfinBA.fintype
    (∑ q : {q : SphereS2 × SphereS2 | A.core q.1 = B.core q.2},
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A q.1.1)
        (annularSphereLocalCoreMap4D B q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) =
    (∑ q : {q : SphereS2 × SphereS2 | B.core q.1 = A.core q.2},
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D B q.1.1)
        (annularSphereLocalCoreMap4D A q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) := by
  let : Fintype {q : SphereS2 × SphereS2 | A.core q.1 = B.core q.2} := hfinAB.fintype
  let : Fintype {q : SphereS2 × SphereS2 | B.core q.1 = A.core q.2} := hfinBA.fintype
  let e : {q : SphereS2 × SphereS2 | A.core q.1 = B.core q.2} ≃
      {q : SphereS2 × SphereS2 | B.core q.1 = A.core q.2} :=
    { toFun := fun q => ⟨(q.1.2, q.1.1), q.2.symm⟩
      invFun := fun q => ⟨(q.1.2, q.1.1), q.2.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv e _ _ fun q => ?_
  exact manifoldTransverseSign4D_swap_s3b orient (by
    rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact q.2.symm)

set_option maxHeartbeats 1600000 in
/-- Main theorem of Section 2: builds `Step3GenericPairedPartners_Swarm` from regular A7 duals. -/
theorem exists_step3_genericPairedPartners_Swarm
    {M : Type} [MetricSpace M] [SecondCountableTopology M] [LocallyCompactSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {ι κ : Type}
    {belt : ι → AnnularCInfFramedSphere M ∅}
    {att : κ → AnnularCInfFramedSphere M ∅}
    {perm : ι ≃ κ} {p : ι → M}
    (D : Step3GeometricDualPackage_A7 belt att)
    (Col : Step3OuterCollarAvoidingDuals_A7 perm p D)
    (hreg : ∀ (j : κ) (w : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((D.dual (Sum.inr j)).framing (w, v)) ∘
        annularSphereLocalFramedMap4D (D.dual (Sum.inr j)) w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))))
    (hatt_inj : ∀ j : κ, Function.Injective (att j).core)
    {K_D : Set M} {b_D : Col.χ → FramedDiskBoundary M K_D}
    (discCInf : ∀ l : Col.χ, CInfFramedDisc (b_D l))
    (hdisc_lf : LocallyFinite (fun l => Set.range (discCInf l).core))
    (hdisc_disj_sph : ∀ l i, Disjoint (Set.range (discCInf l).core)
      (Set.range (SmoothOuterCollarSystem.sph belt att i).core))
    (hdisc_bdy_sub : ∀ l, Set.range (b_D l).map ⊆
      ⋃ m, closure (Col.C.φ m '' whitneyModelOuterThickOpen))
    (targetSign targetFrameSign : Col.χ → ℤ)
    (htSign : ∀ k, targetSign k = 1 ∨ targetSign k = -1)
    (htFrame : ∀ k, targetFrameSign k = 1 ∨ targetFrameSign k = -1) :
    Nonempty (Step3GenericPairedPartners_Swarm orient D Col discCInf targetSign targetFrameSign) := by
  classical
  let : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let z₀ : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  let Ocol : Set M := ⋃ l, closure (Col.C.φ l '' whitneyModelOuterThickOpen)
  let Osph : Set M := ⋃ i, Set.range (SmoothOuterCollarSystem.sph belt att i).core
  have hOcol_cl : IsClosed Ocol := Col.C.φ_lf.closure.isClosed_iUnion fun _ => isClosed_closure
  have hsf_lf : LocallyFinite (fun i => Set.range (SmoothOuterCollarSystem.sph belt att i).core) :=
    D.sph_framing_lf.subset fun i => (SmoothOuterCollarSystem.sph belt att i).range_core_subset
  have hOsph_cl : IsClosed Osph := hsf_lf.isClosed_iUnion fun i =>
    (isCompact_range (SmoothOuterCollarSystem.sph belt att i).core.continuous).isClosed
  -- Steps A + B + C
  obtain ⟨W0, B', G_boost, x_hit, hW0_open, hW0_cpt, hW0_lf, hB'_open, hB'_cpt, hB'_pw, hB'_lf,
      hB'_sub, hGb_reg, hGb_sub, hGb_hit, hGb_out_other, hGb_uniq, hGb_tr, hGb_inj, hGb_disj, hGb_B', hGb_hi⟩ :=
    exists_step3_boostedSeparatedPartners_Swarm orient D Col hreg hatt_inj discCInf hdisc_lf hdisc_disj_sph
  -- Countability & injection `f : Col.χ ↪ ℕ`
  have hcnt : Countable Col.χ :=
    countable_of_locallyFinite_nonempty_A7 hB'_lf fun k =>
      ⟨(G_boost k).core southPoleS2, subset_closure (hGb_B' k ⟨(southPoleS2, z₀), ⟨by norm_num [southPoleS2], trivial⟩, rfl⟩)⟩
  obtain ⟨f_fun, hf_inj⟩ := @Countable.exists_injective_nat Col.χ hcnt
  let f : Col.χ ↪ ℕ := ⟨f_fun, hf_inj⟩
  -- Step D: general-position upper-hemisphere perturbation
  obtain ⟨G₂, hG₂_bij, hG₂_sub, hG₂_score, hG₂_sloc, hG₂_up_sph,
      hG₂_sfin, hG₂_str, hG₂_dfin, hG₂_dtr, hG₂_mfin, hG₂_mtr⟩ :=
    exists_step3_generalPositionPartners_Swarm orient f Ocol Osph hOcol_cl hOsph_cl
      W0 B' hW0_open hW0_cpt hW0_lf hB'_open hB'_lf discCInf hdisc_lf hB'_sub
      G_boost hGb_reg hGb_sub hGb_inj hGb_disj hGb_B' hGb_hi
  -- Step E: Per-index offset alignment + orientation alignment + pole-ball isolation + `B'` fiber ball
  have hstepE : ∀ k : Col.χ, ∃ (G₄ : AnnularCInfFramedSphere M ∅) (flipS : Bool) (ρ_B : ℝ),
      (∀ (w : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G₄.framing (w, v)) ∘ annularSphereLocalFramedMap4D G₄ w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) ∧
      Set.range G₄.framing ⊆ W0 k ∩ Ocolᶜ ∩
        (⋃ k' : {k' : Col.χ // k' ≠ k}, closure (B' k'.1))ᶜ ∧
      (∀ w : SphereS2, G₄.core w = (G₂ k).core (if flipS then reflectX0SphereS2 w else w)) ∧
      (∀ w : SphereS2, annularSphereLocalCoreMap4D G₄ w =
        annularSphereLocalCoreMap4D (if flipS then (G₂ k).reverseOrient else G₂ k) w) ∧
      step3AnnularFrameSign orient G₄ southPoleS2 z₀ = targetFrameSign k ∧
      0 < ρ_B ∧ ρ_B ≤ 1 / 4 ∧
      (∀ (w : SphereS2) (v : ClosedD2), w.1 2 ≤ 0 → ‖v.1‖ < ρ_B → G₄.framing (w, v) ∈ B' k) ∧
      (∀ (v : ClosedD2), ‖v.1‖ < ρ_B → ∀ w : SphereS2,
        G₄.framing (w, v) ∈ Set.range (att (Col.pairY k)).core ↔ w = southPoleS2) ∧
      (∀ (v : ClosedD2), ‖v.1‖ < ρ_B → ∀ (w : SphereS2) (i : ι ⊕ κ), i ≠ Sum.inr (Col.pairY k) →
        G₄.framing (w, v) ∉ Set.range (SmoothOuterCollarSystem.sph belt att i).core) ∧
      Set.InjOn (fun v : ClosedD2 => G₄.framing (southPoleS2, v)) {v | ‖v.1‖ < ρ_B} ∧
      (∀ (v : Euc 2), ‖v‖ < ρ_B → ∀ (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1),
        let Gv := G₄.shiftFrame v r hr hb
        (∃! x : SphereS2, (att (Col.pairY k)).core x = Gv.core southPoleS2) ∧
        ∀ x : SphereS2, (att (Col.pairY k)).core x = Gv.core southPoleS2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att (Col.pairY k)) x)
            (annularSphereLocalCoreMap4D Gv southPoleS2) (sphereLocalCoord4D x)
            (sphereLocalCoord4D southPoleS2) = targetSign k) := by
    intro k
    have hG₂_hit : (att (Col.pairY k)).core (x_hit k) = (G₂ k).core southPoleS2 := by
      rw [hG₂_score k southPoleS2 (by norm_num [southPoleS2])]; exact hGb_hit k
    have hG₂_uniq : ∀ w : SphereS2, (G₂ k).core w ∈ Osph → w = southPoleS2 := fun w hw => by
      by_cases hpos : 0 < w.1 2
      · exact (hG₂_up_sph k w z₀ hpos hw).elim
      · push Not at hpos
        rw [hG₂_score k w hpos] at hw
        exact hGb_uniq k w hw
    have hG₂_tr : manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (att (Col.pairY k)) (x_hit k))
        (annularSphereLocalCoreMap4D (G₂ k) southPoleS2)
        (sphereLocalCoord4D (x_hit k)) (sphereLocalCoord4D southPoleS2) ≠ 0 := by
      have hev := hG₂_sloc k
      have hfd : fderiv ℝ (chartAt Euc4 ((annularSphereLocalCoreMap4D (att (Col.pairY k)) (x_hit k)) (sphereLocalCoord4D (x_hit k))) ∘
          annularSphereLocalCoreMap4D (G₂ k) southPoleS2) (sphereLocalCoord4D southPoleS2) =
          fderiv ℝ (chartAt Euc4 ((annularSphereLocalCoreMap4D (att (Col.pairY k)) (x_hit k)) (sphereLocalCoord4D (x_hit k))) ∘
          annularSphereLocalCoreMap4D (G_boost k) southPoleS2) (sphereLocalCoord4D southPoleS2) :=
        (hev.fun_comp _).fderiv_eq
      have hEqSign : manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D (att (Col.pairY k)) (x_hit k))
          (annularSphereLocalCoreMap4D (G₂ k) southPoleS2)
          (sphereLocalCoord4D (x_hit k)) (sphereLocalCoord4D southPoleS2) =
          manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D (att (Col.pairY k)) (x_hit k))
          (annularSphereLocalCoreMap4D (G_boost k) southPoleS2)
          (sphereLocalCoord4D (x_hit k)) (sphereLocalCoord4D southPoleS2) := by
        unfold manifoldTransverseSign4D transverseSign transverseDiffMap; dsimp only; rw [hfd]
      rw [hEqSign]; exact hGb_tr k
    obtain ⟨_, G₃, _, _, hG₃_core, hG₃_loc, hG₃_sub, hG₃_bij, hG₃_fixed, _⟩ :=
      exists_step3_offsetAlignedPartner_4d orient (att (Col.pairY k)) (G₂ k) (hG₂_bij k)
        (x_hit k) hG₂_hit hG₂_tr
    let c₀ := orient.chartSign (chartAt Euc4 (G₃.core southPoleS2)) (G₃.core southPoleS2)
    have hc₀ : c₀ = 1 ∨ c₀ = -1 := orient.chartSign_eq_pm_one _
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _) _ (mem_chart_source _ _)
    let pos : Bool := decide (targetFrameSign k = c₀)
    obtain ⟨G₄, flipS, flipN, hG₄_def, hG₄_frange, _, hG₄_sp, hG₄_frm, hG₄_bij, hG₄_tsign, hG₄_det⟩ :=
      exists_step3_orientAlignedPartner_4d orient G₃ hG₃_bij
        (annularSphereLocalCoreMap4D (att (Col.pairY k)) (x_hit k)) (sphereLocalCoord4D (x_hit k))
        (by rw [annularSphereLocalCoreMap4D_apply_coord, hG₃_core]; exact hG₂_hit)
        (by rw [hG₃_loc]; exact hG₂_tr) (targetSign k) (htSign k) pos
    have hG₄_core : ∀ w : SphereS2, G₄.core w = (G₂ k).core (if flipS then reflectX0SphereS2 w else w) := fun w => by
      change G₄.framing (w, z₀) = _
      rw [hG₄_frm w z₀]
      have hv0 : (if flipN then reflectV0ClosedD2 z₀ else z₀) = z₀ := by
        cases flipN <;> simp [z₀, reflectV0ClosedD2, reflectV0Euc2CLE_zero]
      rw [hv0]
      change G₃.core (if flipS then reflectX0SphereS2 w else w) = _
      rw [hG₃_core]
    have hG₄_loc : ∀ w : SphereS2, annularSphereLocalCoreMap4D G₄ w =
        annularSphereLocalCoreMap4D (if flipS then (G₂ k).reverseOrient else G₂ k) w := fun w => by
      have h1 : annularSphereLocalCoreMap4D G₄ w =
          annularSphereLocalCoreMap4D (if flipS then G₃.reverseOrient else G₃) w := by
        rw [hG₄_def]; cases flipN
        · rfl
        · exact (if flipS then G₃.reverseOrient else G₃).reflectNormal_coreMap w
      rw [h1]
      cases flipS
      · exact hG₃_loc w
      · funext u
        change G₃.extMap (reflectX0Euc3CLE (sphereLocalParam4D w u), 0) =
          (G₂ k).extMap (reflectX0Euc3CLE (sphereLocalParam4D w u), 0)
        have hp : reflectX0Euc3CLE (sphereLocalParam4D w u) =
            sphereLocalParam4D (reflectX0SphereS2 w) (reflectV0Euc2CLE u) := by
          have h2 : (reflectX0SphereS2 w).1 2 = w.1 2 := rfl
          by_cases hw : 0 ≤ w.1 2
          · ext i; fin_cases i <;> (simp [sphereLocalParam4D, hw, h2, reflectX0Euc3CLE, reflectV0Euc2CLE,
              sphereS2HemispherePlus, stereoDenom]; try ring)
          · ext i; fin_cases i <;> (simp [sphereLocalParam4D, hw, h2, reflectX0Euc3CLE, reflectV0Euc2CLE,
              sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom]; try ring)
        rw [hp]
        exact congrFun (hG₃_loc (reflectX0SphereS2 w)) (reflectV0Euc2CLE u)
    have hG₄_fsign : step3AnnularFrameSign orient G₄ southPoleS2 z₀ = targetFrameSign k := by
      rw [step3AnnularFrameSign_eq_det orient G₄ southPoleS2 z₀ (hG₄_bij southPoleS2 z₀)]
      have hpt : G₄.framing (southPoleS2, z₀) = G₃.core southPoleS2 := hG₄_sp
      change orient.chartSign (chartAt Euc4 (G₄.framing (southPoleS2, z₀))) (G₄.framing (southPoleS2, z₀)) *
        (if 0 < step3FrameDet G₄ southPoleS2 z₀ then 1 else -1) = targetFrameSign k
      rw [hpt]
      change c₀ * (if 0 < step3FrameDet G₄ southPoleS2 z₀ then 1 else -1) = targetFrameSign k
      by_cases hteq : targetFrameSign k = c₀
      · have hpos : 0 < step3FrameDet G₄ southPoleS2 z₀ := hG₄_det.mpr (by simp [pos, hteq])
        rw [ite_eq_left hpos, mul_one, hteq]
      · have hnpos : ¬ 0 < step3FrameDet G₄ southPoleS2 z₀ := fun hp => hteq (of_decide_eq_true (hG₄_det.mp hp))
        rw [ite_eq_right hnpos]
        rcases hc₀ with h1 | h1 <;> rcases htFrame k with h2 | h2
        · exact absurd (h2.trans h1.symm) hteq
        · rw [h1, h2]; norm_num
        · rw [h1, h2]; norm_num
        · exact absurd (h2.trans h1.symm) hteq
    have hG₄_fixed : ∀ v : ClosedD2, G₄.framing (southPoleS2, v) ∈ Set.range (att (Col.pairY k)).core := fun v => by
      rw [hG₄_frm southPoleS2 v]
      have hsp : (if flipS then reflectX0SphereS2 southPoleS2 else southPoleS2) = southPoleS2 := by
        cases flipS <;> simp [step3_reflectX0_south]
      rw [hsp]; exact hG₃_fixed _
    let Bad_k : Set M := (⋃ i : {i : ι ⊕ κ // i ≠ Sum.inr (Col.pairY k)},
      Set.range (SmoothOuterCollarSystem.sph belt att i.1).core) ∪ Ocol
    have hBad_cl : IsClosed Bad_k :=
      ((hsf_lf.comp_injective (g := (Subtype.val : {i : ι ⊕ κ // i ≠ Sum.inr (Col.pairY k)} → ι ⊕ κ))
        Subtype.val_injective).isClosed_iUnion fun i =>
        (isCompact_range (SmoothOuterCollarSystem.sph belt att i.1).core.continuous).isClosed).union hOcol_cl
    have hBad_disj : Disjoint (Set.range G₄.core) Bad_k := by
      rw [Set.disjoint_left]
      rintro _ ⟨w, rfl⟩ (hsph | hcol)
      · rcases mem_iUnion.mp hsph with ⟨⟨i, hi⟩, hwi⟩
        rw [hG₄_core w] at hwi
        have hw' := hG₂_uniq _ (mem_iUnion.mpr ⟨i, hwi⟩)
        rw [hw', hG₂_score k southPoleS2 (by norm_num [southPoleS2])] at hwi
        exact hGb_out_other k i hi hwi
      · exact (hG₂_sub k (hG₃_sub (hG₄_frange ▸ ⟨(w, z₀), rfl⟩))).1.2 hcol
    have hG₄_hit : (att (Col.pairY k)).core (x_hit k) = G₄.core southPoleS2 := by
      rw [hG₄_core southPoleS2]
      have hsp : (if flipS then reflectX0SphereS2 southPoleS2 else southPoleS2) = southPoleS2 := by
        cases flipS <;> simp [step3_reflectX0_south]
      rw [hsp]; exact hG₂_hit
    have hG₄_uniq_att : ∀ w : SphereS2, G₄.core w ∈ Set.range (att (Col.pairY k)).core → w = southPoleS2 := by
      intro w hw
      rw [hG₄_core w] at hw
      have hw' := hG₂_uniq _ (mem_iUnion.mpr ⟨Sum.inr (Col.pairY k), hw⟩)
      cases flipS
      · exact hw'
      · simp only [ite_true] at hw'
        have h1 : reflectX0SphereS2 (reflectX0SphereS2 w) = reflectX0SphereS2 southPoleS2 :=
          congrArg reflectX0SphereS2 hw'
        have hinvol : reflectX0SphereS2 (reflectX0SphereS2 w) = w := by
          apply Subtype.ext; ext i; fin_cases i <;> simp [reflectX0SphereS2, reflectX0Euc3CLE]
        rw [hinvol, step3_reflectX0_south] at h1
        exact h1
    have hG₄_tr_ne : manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (att (Col.pairY k)) (x_hit k))
        (annularSphereLocalCoreMap4D G₄ southPoleS2)
        (sphereLocalCoord4D (x_hit k)) (sphereLocalCoord4D southPoleS2) ≠ 0 := by
      rw [hG₄_tsign]; rcases htSign k with h | h <;> simp [h]
    obtain ⟨ρ_pole, hρp_pos, hρp_le, hρp_uniq, hρp_avoid, hρp_inj, hρp_shift⟩ :=
      exists_step3_alignedPartner_poleHits_4d orient (att (Col.pairY k)) G₄ (hatt_inj (Col.pairY k))
        (x_hit k) hG₄_hit hG₄_uniq_att hG₄_fixed hG₄_tr_ne hBad_cl hBad_disj
    -- Uniform fiber ball keeping `G₄.framing` inside `B' k` on `{w.1 2 ≤ 0}`
    let S_lo : Set SphereS2 := {w : SphereS2 | w.1 2 ≤ 0}
    have hSlo_cpt : IsCompact S_lo :=
      (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val)
        continuous_const).isCompact
    obtain ⟨ρ_cap, hρc_pos, hρc⟩ := exists_uniform_fiber_ball_Swarm hSlo_cpt
      ((hB'_open k).preimage G₄.framing.continuous)
      (fun w hw => by
        change G₄.core w ∈ B' k
        rw [hG₄_core w]
        change w.1 2 ≤ 0 at hw
        have hw' : (if flipS then reflectX0SphereS2 w else w).1 2 ≤ 0 := by
          cases flipS <;> simpa [reflectX0SphereS2, reflectX0Euc3CLE] using hw
        rw [hG₂_score k _ hw']
        exact hGb_B' k ⟨(_, z₀), ⟨hw', trivial⟩, rfl⟩)
    let ρ_B := min ρ_pole ρ_cap
    have hρB_pos : 0 < ρ_B := lt_min hρp_pos hρc_pos
    have hρB_le_p : ρ_B ≤ ρ_pole := min_le_left _ _
    have hρB_le_c : ρ_B ≤ ρ_cap := min_le_right _ _
    refine ⟨G₄, flipS, ρ_B, hG₄_bij, (hG₄_frange ▸ hG₃_sub).trans (hG₂_sub k),
      hG₄_core, hG₄_loc, hG₄_fsign, hρB_pos, hρB_le_p.trans hρp_le,
      fun w v hw hv => hρc w hw v (hv.trans_le hρB_le_c),
      fun v hv w => hρp_uniq v (hv.trans_le hρB_le_p) w,
      fun v hv w i hi hmem => hρp_avoid v (hv.trans_le hρB_le_p) w (Or.inl (mem_iUnion.mpr ⟨⟨i, hi⟩, hmem⟩)),
      hρp_inj.mono fun v hv => lt_of_lt_of_le hv hρB_le_p,
      fun v hv r hr hb => ?_⟩
    obtain ⟨h1, h2⟩ := hρp_shift v (hv.trans_le hρB_le_p) r hr hb
    exact ⟨h1, fun x hx => (h2 x hx).trans hG₄_tsign⟩
  choose G₄ flipS ρ_B hG₄_bij hG₄_sub hG₄_core hG₄_loc hG₄_fsign hρB_pos hρB_le
    hG₄_B' hG₄_uniq hG₄_other hG₄_inj hG₄_shift using hstepE
  -- Transport Step D transversality & finiteness from `G₂` to `G₄`!
  let flipW (k : Col.χ) (w : SphereS2) : SphereS2 := if flipS k then reflectX0SphereS2 w else w
  have hflipW_invol (k : Col.χ) (w : SphereS2) : flipW k (flipW k w) = w := by
    dsimp [flipW]; cases flipS k
    · rfl
    · exact reflectX0SphereS2.left_inv w
  have hflipW_inj (k : Col.χ) : Function.Injective (flipW k) :=
    Function.LeftInverse.injective (hflipW_invol k)
  have hflipW_z (k : Col.χ) (w : SphereS2) : (flipW k w).1 2 = w.1 2 := by
    dsimp [flipW]; cases flipS k <;> rfl
  have hsign_flip_right : ∀ (k : Col.χ) (α : Euc 2 → M) (a : Euc 2) (w : SphereS2),
      α a = (G₄ k).core w →
      manifoldTransverseSign4D orient α (annularSphereLocalCoreMap4D (G₂ k) (flipW k w))
        a (sphereLocalCoord4D (flipW k w)) ≠ 0 →
      manifoldTransverseSign4D orient α (annularSphereLocalCoreMap4D (G₄ k) w)
        a (sphereLocalCoord4D w) ≠ 0 := by
    intro k α a w hEq hne
    rw [hG₄_loc k w]
    cases hf : flipS k
    · simpa [flipW, hf] using hne
    · simp only [ite_true]
      have hEq' : α a = (G₂ k).reverseOrient.core w := by
        rw [hEq, hG₄_core k w, hf]; rfl
      rw [manifoldTransverseSign4D_annular_reverseOrient_right orient (G₂ k) w hEq']
      simpa [flipW, hf] using neg_ne_zero.mpr hne
  have hG₄_self_fin (k : Col.χ) :
      {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (G₄ k).core q.1 = (G₄ k).core q.2}.Finite := by
    refine ((hG₂_sfin k).image (fun q => (flipW k q.1, flipW k q.2))).subset ?_
    rintro ⟨w₁, w₂⟩ ⟨hne, hEq⟩
    refine ⟨(flipW k w₁, flipW k w₂), ⟨fun h => hne (hflipW_inj k h), ?_⟩,
      Prod.ext (hflipW_invol k w₁) (hflipW_invol k w₂)⟩
    rw [← hG₄_core k w₁, ← hG₄_core k w₂]; exact hEq
  have hG₄_self_zone (k : Col.χ) (q : SphereS2 × SphereS2) (hne : q.1 ≠ q.2)
      (hEq : (G₄ k).core q.1 = (G₄ k).core q.2) : -1 / 4 < q.1.1 2 ∧ -1 / 4 < q.2.1 2 := by
    rw [hG₄_core k q.1, hG₄_core k q.2] at hEq
    obtain ⟨h1, h2, _⟩ := hG₂_str k _ _ (fun h => hne (hflipW_inj k h)) hEq
    rw [hflipW_z k q.1] at h1; rw [hflipW_z k q.2] at h2
    exact ⟨by linarith, by linarith⟩
  have hG₄_self_tr (k : Col.χ) (q : SphereS2 × SphereS2) (hne : q.1 ≠ q.2)
      (hEq : (G₄ k).core q.1 = (G₄ k).core q.2) :
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (G₄ k) q.1)
        (annularSphereLocalCoreMap4D (G₄ k) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0 := by
    have hEq2 : (G₂ k).core (flipW k q.1) = (G₂ k).core (flipW k q.2) := by
      rw [← hG₄_core k q.1, ← hG₄_core k q.2]; exact hEq
    obtain ⟨_, _, htr2⟩ := hG₂_str k _ _ (fun h => hne (hflipW_inj k h)) hEq2
    have hne2 := manifoldTransverseSign4D_ne_zero_of_isManifoldTransverseAt_Swarm orient
      (by rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hEq2) htr2
    have h1 := hsign_flip_right k (annularSphereLocalCoreMap4D (G₂ k) (flipW k q.1))
      (sphereLocalCoord4D (flipW k q.1)) q.2
      (by rw [annularSphereLocalCoreMap4D_apply_coord, hG₄_core k q.2]; exact hEq2) hne2
    have hEq_mid : annularSphereLocalCoreMap4D (G₂ k) (flipW k q.1) (sphereLocalCoord4D (flipW k q.1)) =
        annularSphereLocalCoreMap4D (G₄ k) q.2 (sphereLocalCoord4D q.2) := by
      rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord, hG₄_core k q.2]; exact hEq2
    rw [← manifoldTransverseSign4D_swap_s3b orient hEq_mid] at h1
    have h2 := hsign_flip_right k (annularSphereLocalCoreMap4D (G₄ k) q.2)
      (sphereLocalCoord4D q.2) q.1
      (by rw [annularSphereLocalCoreMap4D_apply_coord]; exact hEq.symm) h1
    rw [← manifoldTransverseSign4D_swap_s3b orient
      (by rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hEq.symm)] at h2
    exact h2
  have hG₄_disc_fin (k l : Col.χ) :
      {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = (G₄ k).core q.2}.Finite := by
    refine ((hG₂_dfin k l).image (fun q => (q.1, flipW k q.2))).subset ?_
    rintro ⟨u, w⟩ hEq
    refine ⟨(u, flipW k w), ?_, Prod.ext rfl (hflipW_invol k w)⟩
    change (discCInf l).core u = (G₂ k).core (flipW k w)
    rw [← hG₄_core k w]; exact hEq
  have hG₄_disc_zone (k l : Col.χ) (u : ClosedD2) (w : SphereS2) (hEq : (discCInf l).core u = (G₄ k).core w) :
      -1 / 4 < w.1 2 := by
    rw [hG₄_core k w] at hEq
    have hpos := (hG₂_dtr k l u _ hEq).1
    rw [hflipW_z k w] at hpos; linarith
  have hG₄_disc_open (k l : Col.χ) (u : ClosedD2) (w : SphereS2) (hEq : (discCInf l).core u = (G₄ k).core w) :
      u.1 ∈ OpenD2 := by
    rw [mem_ball_zero_iff]
    have hle : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
    apply lt_of_le_of_ne hle
    intro heq1
    let z : BoundaryS1 := ⟨u.1, mem_sphere_zero_iff_norm.mpr heq1⟩
    have hu_eq : boundaryS1ToD2 z = u := Subtype.ext rfl
    have hbdy : (discCInf l).core u ∈ Ocol := by
      rw [← hu_eq, (discCInf l).core_agrees_boundary z]
      exact hdisc_bdy_sub l ⟨_, rfl⟩
    rw [hEq] at hbdy
    exact (hG₄_sub k ⟨(w, z₀), rfl⟩).1.2 hbdy
  have hG₄_disc_tr (k l : Col.χ) (u : ClosedD2) (w : SphereS2) (hEq : (discCInf l).core u = (G₄ k).core w) :
      manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
        (annularSphereLocalCoreMap4D (G₄ k) w) u.1 (sphereLocalCoord4D w) ≠ 0 := by
    have hEq2 : (discCInf l).core u = (G₂ k).core (flipW k w) := by rw [← hG₄_core k w]; exact hEq
    have htr2 := (hG₂_dtr k l u _ hEq2).2
    have hEq_loc : discCoreMap4D (discCInf l) u.1 =
        annularSphereLocalCoreMap4D (G₂ k) (flipW k w) (sphereLocalCoord4D (flipW k w)) := by
      rw [annularSphereLocalCoreMap4D_apply_coord, ← hEq2]
      exact (discCInf l).extMap_eq (u, z₀)
    have hne2 := manifoldTransverseSign4D_ne_zero_of_isManifoldTransverseAt_Swarm orient hEq_loc htr2
    exact hsign_flip_right k (discCoreMap4D (discCInf l)) u.1 w
      (by rw [← hEq]; exact (discCInf l).extMap_eq (u, z₀)) hne2
  have hG₄_mut_fin (k₁ k₂ : Col.χ) (hne : k₁ ≠ k₂) :
      {q : SphereS2 × SphereS2 | (G₄ k₁).core q.1 = (G₄ k₂).core q.2}.Finite := by
    refine ((hG₂_mfin k₁ k₂ hne).image (fun q => (flipW k₁ q.1, flipW k₂ q.2))).subset ?_
    rintro ⟨w₁, w₂⟩ hEq
    refine ⟨(flipW k₁ w₁, flipW k₂ w₂), ?_, Prod.ext (hflipW_invol k₁ w₁) (hflipW_invol k₂ w₂)⟩
    change (G₂ k₁).core (flipW k₁ w₁) = (G₂ k₂).core (flipW k₂ w₂)
    rw [← hG₄_core k₁ w₁, ← hG₄_core k₂ w₂]; exact hEq
  have hG₄_mut_zone (k₁ k₂ : Col.χ) (hne : k₁ ≠ k₂) (w₁ w₂ : SphereS2)
      (hEq : (G₄ k₁).core w₁ = (G₄ k₂).core w₂) : -1 / 4 < w₂.1 2 := by
    rw [hG₄_core k₁ w₁, hG₄_core k₂ w₂] at hEq
    have h2 := (hG₂_mtr k₁ k₂ hne _ _ hEq).2.1
    rw [hflipW_z k₂ w₂] at h2; linarith
  have hG₄_mut_tr (k₁ k₂ : Col.χ) (hne : k₁ ≠ k₂) (w₁ w₂ : SphereS2)
      (hEq : (G₄ k₁).core w₁ = (G₄ k₂).core w₂) :
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (G₄ k₁) w₁)
        (annularSphereLocalCoreMap4D (G₄ k₂) w₂) (sphereLocalCoord4D w₁) (sphereLocalCoord4D w₂) ≠ 0 := by
    have hEq2 : (G₂ k₁).core (flipW k₁ w₁) = (G₂ k₂).core (flipW k₂ w₂) := by
      rw [← hG₄_core k₁ w₁, ← hG₄_core k₂ w₂]; exact hEq
    have htr2 := (hG₂_mtr k₁ k₂ hne _ _ hEq2).2.2
    have hne2 := manifoldTransverseSign4D_ne_zero_of_isManifoldTransverseAt_Swarm orient
      (by rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hEq2) htr2
    have h1 := hsign_flip_right k₂ (annularSphereLocalCoreMap4D (G₂ k₁) (flipW k₁ w₁))
      (sphereLocalCoord4D (flipW k₁ w₁)) w₂
      (by rw [annularSphereLocalCoreMap4D_apply_coord, hG₄_core k₂ w₂]; exact hEq2) hne2
    have hEq_mid : annularSphereLocalCoreMap4D (G₂ k₁) (flipW k₁ w₁) (sphereLocalCoord4D (flipW k₁ w₁)) =
        annularSphereLocalCoreMap4D (G₄ k₂) w₂ (sphereLocalCoord4D w₂) := by
      rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord, hG₄_core k₂ w₂]; exact hEq2
    rw [← manifoldTransverseSign4D_swap_s3b orient hEq_mid] at h1
    have h2 := hsign_flip_right k₁ (annularSphereLocalCoreMap4D (G₄ k₂) w₂)
      (sphereLocalCoord4D w₂) w₁
      (by rw [annularSphereLocalCoreMap4D_apply_coord]; exact hEq.symm) h1
    rw [← manifoldTransverseSign4D_swap_s3b orient
      (by rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hEq.symm)] at h2
    exact h2
  -- Helper: any intersection between `G₄ k₁` (any fiber) and a shift of `G₄ k₂` (`‖v‖ < ρ_B k₂`)
  -- has `0 < w.1 2` (so `-1/4 < w.1 2`) on the `k₂` side (and `w.1 2 < 0 < 1/4` after `reverseOrientZ4D`).
  have hcross_pos_of_B' : ∀ (k₁ k₂ : Col.χ), k₁ ≠ k₂ → ∀ (y : M),
      y ∈ Set.range (G₄ k₁).framing → ∀ (v : Euc 2), ‖v‖ < ρ_B k₂ →
      ∀ (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1) (w : SphereS2),
      y = ((G₄ k₂).shiftFrame v r hr hb).core w → 0 < w.1 2 := by
    intro k₁ k₂ hne y hy v hv r hr hb w hEq
    by_contra hle; push Not at hle
    have hv' : (⟨v, mem_closedBall_zero_iff.mpr (by linarith)⟩ : ClosedD2).1 = v := rfl
    have hcore_eq : ((G₄ k₂).shiftFrame v r hr hb).core w =
        (G₄ k₂).framing (w, ⟨v, mem_closedBall_zero_iff.mpr (by linarith)⟩) := by
      change (G₄ k₂).framing (w, ⟨v + r • 0, _⟩) = _
      congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
    have hB : y ∈ B' k₂ := by
      rw [hEq, hcore_eq]; exact hG₄_B' k₂ w ⟨v, _⟩ hle hv
    exact (hG₄_sub k₁ hy).2 (mem_iUnion.mpr ⟨⟨k₂, hne.symm⟩, subset_closure hB⟩)
  -- Step F: Second `Nat.rec` using `exists_oppositeSign_annular_parallelPushoff_pair_immersed_4d`!
  let r_ref (k : Col.χ) : ℝ := ρ_B k / 4
  have hr_ref_pos (k : Col.χ) : 0 < r_ref k := by dsimp [r_ref]; linarith [hρB_pos k]
  let mkGP (k : Col.χ) (v : Euc 2) (hv : ‖v‖ < ρ_B k / 2) : AnnularCInfFramedSphere M ∅ :=
    (G₄ k).shiftFrame v (r_ref k) (hr_ref_pos k) (by dsimp [r_ref]; linarith [hρB_le k])
  let mkGN (k : Col.χ) (v : Euc 2) (hv : ‖v‖ < ρ_B k / 2) : AnnularCInfFramedSphere M ∅ :=
    ((G₄ k).shiftFrame v (r_ref k) (hr_ref_pos k) (by dsimp [r_ref]; linarith [hρB_le k])).reverseOrientZ4D
  -- Bundle the inductive invariants for Step F in a Prop predicate on `(v₁, v₂)` up to `n`.
  let PairInv (n : ℕ)
      (v₁ v₂ : ∀ k : Col.χ, f k < n → Euc 2)
      (hv₁ : ∀ k hk, ‖v₁ k hk‖ < ρ_B k / 2)
      (hv₂ : ∀ k hk, ‖v₂ k hk‖ < ρ_B k / 2) : Prop :=
    let gP := fun k hk => mkGP k (v₁ k hk) (hv₁ k hk)
    let gN := fun k hk => mkGN k (v₂ k hk) (hv₂ k hk)
    (∀ k hk, v₁ k hk ≠ v₂ k hk) ∧
    -- Self & mutual cancellation for each `k` (`f k < n`)
    (∀ k hk,
      ∃ (hfinPP : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gP k hk).core q.1 = (gP k hk).core q.2}.Finite)
        (hfinNN : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gN k hk).core q.1 = (gN k hk).core q.2}.Finite)
        (hfinPN : {q : SphereS2 × SphereS2 | (gP k hk).core q.1 = (gN k hk).core q.2}.Finite),
        (∀ w₁ w₂, w₁ ≠ w₂ → (gP k hk).core w₁ = (gP k hk).core w₂ → -1 / 4 < w₁.1 2 ∧ -1 / 4 < w₂.1 2) ∧
        (∀ w₁ w₂, w₁ ≠ w₂ → (gN k hk).core w₁ = (gN k hk).core w₂ → w₁.1 2 < 1 / 4 ∧ w₂.1 2 < 1 / 4) ∧
        (∀ wP wN, (gP k hk).core wP = (gN k hk).core wN → -1 / 4 < wP.1 2 ∧ wN.1 2 < 1 / 4) ∧
        (∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → (gP k hk).core q.1 = (gP k hk).core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP k hk) q.1)
            (annularSphereLocalCoreMap4D (gP k hk) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → (gN k hk).core q.1 = (gN k hk).core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gN k hk) q.1)
            (annularSphereLocalCoreMap4D (gN k hk) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (∀ q : SphereS2 × SphereS2, (gP k hk).core q.1 = (gN k hk).core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP k hk) q.1)
            (annularSphereLocalCoreMap4D (gN k hk) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gP k hk).core q.1 = (gP k hk).core q.2} := hfinPP.fintype
         letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gN k hk).core q.1 = (gN k hk).core q.2} := hfinNN.fintype
         letI : Fintype {q : SphereS2 × SphereS2 | (gP k hk).core q.1 = (gN k hk).core q.2} := hfinPN.fintype
         (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gP k hk).core q.1 = (gP k hk).core q.2},
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP k hk) q.1.1)
              (annularSphereLocalCoreMap4D (gP k hk) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
          (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (gN k hk).core q.1 = (gN k hk).core q.2},
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gN k hk) q.1.1)
              (annularSphereLocalCoreMap4D (gN k hk) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
          2 * (∑ q : {q : SphereS2 × SphereS2 | (gP k hk).core q.1 = (gN k hk).core q.2},
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP k hk) q.1.1)
              (annularSphereLocalCoreMap4D (gN k hk) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0)) ∧
    -- Disc cancellation for each `l` and `k` (`f k < n`)
    (∀ l k hk,
      ∃ (hfinP : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = (gP k hk).core q.2}.Finite)
        (hfinN : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = (gN k hk).core q.2}.Finite),
        (∀ u w, (discCInf l).core u = (gP k hk).core w → -1 / 4 < w.1 2) ∧
        (∀ u w, (discCInf l).core u = (gN k hk).core w → w.1 2 < 1 / 4) ∧
        (∀ q : ClosedD2 × SphereS2, (discCInf l).core q.1 = (gP k hk).core q.2 →
          manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
            (annularSphereLocalCoreMap4D (gP k hk) q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) ∧
        (∀ q : ClosedD2 × SphereS2, (discCInf l).core q.1 = (gN k hk).core q.2 →
          manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
            (annularSphereLocalCoreMap4D (gN k hk) q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) ∧
        (letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = (gP k hk).core q.2} := hfinP.fintype
         letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = (gN k hk).core q.2} := hfinN.fintype
         (∑ q : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = (gP k hk).core q.2},
            manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
              (annularSphereLocalCoreMap4D (gP k hk) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) +
          (∑ q : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = (gN k hk).core q.2},
            manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
              (annularSphereLocalCoreMap4D (gN k hk) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = 0)) ∧
    -- Cross-index cancellation for `f k₁ < f k₂ < n` (row-wise cancellation on `gP k₁` and `gN k₁`!)
    (∀ k₁ hk₁ k₂ hk₂, f k₁ < f k₂ →
      ∀ (T : AnnularCInfFramedSphere M ∅), (T = gP k₁ hk₁ ∨ T = gN k₁ hk₁) →
        ∃ (hfinP : {q : SphereS2 × SphereS2 | T.core q.1 = (gP k₂ hk₂).core q.2}.Finite)
          (hfinN : {q : SphereS2 × SphereS2 | T.core q.1 = (gN k₂ hk₂).core q.2}.Finite),
          (∀ y x, T.core y = (gP k₂ hk₂).core x → -1 / 4 < x.1 2) ∧
          (∀ y x, T.core y = (gN k₂ hk₂).core x → x.1 2 < 1 / 4) ∧
          (∀ q : SphereS2 × SphereS2, T.core q.1 = (gP k₂ hk₂).core q.2 →
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D T q.1)
              (annularSphereLocalCoreMap4D (gP k₂ hk₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
          (∀ q : SphereS2 × SphereS2, T.core q.1 = (gN k₂ hk₂).core q.2 →
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D T q.1)
              (annularSphereLocalCoreMap4D (gN k₂ hk₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
          (letI : Fintype {q : SphereS2 × SphereS2 | T.core q.1 = (gP k₂ hk₂).core q.2} := hfinP.fintype
           letI : Fintype {q : SphereS2 × SphereS2 | T.core q.1 = (gN k₂ hk₂).core q.2} := hfinN.fintype
           (∑ q : {q : SphereS2 × SphereS2 | T.core q.1 = (gP k₂ hk₂).core q.2},
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D T q.1.1)
                (annularSphereLocalCoreMap4D (gP k₂ hk₂) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
            (∑ q : {q : SphereS2 × SphereS2 | T.core q.1 = (gN k₂ hk₂).core q.2},
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D T q.1.1)
                (annularSphereLocalCoreMap4D (gN k₂ hk₂) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0)) ∧
    -- Future transversality for `f k₁ < n ≤ f k₂` (`gP k₁`, `gN k₁` transverse to `G₄ k₂`)
    (∀ k₁ hk₁ (k₂ : Col.χ), f k₁ < f k₂ →
      ∀ (T : AnnularCInfFramedSphere M ∅), (T = gP k₁ hk₁ ∨ T = gN k₁ hk₁) →
        {q : SphereS2 × SphereS2 | T.core q.1 = (G₄ k₂).core q.2}.Finite ∧
        ∀ q : SphereS2 × SphereS2, T.core q.1 = (G₄ k₂).core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D T q.1)
            (annularSphereLocalCoreMap4D (G₄ k₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0)
  let FState (n : ℕ) :=
    Σ' (v₁ v₂ : ∀ k : Col.χ, f k < n → Euc 2)
       (hv₁ : ∀ k hk, ‖v₁ k hk‖ < ρ_B k / 2)
       (hv₂ : ∀ k hk, ‖v₂ k hk‖ < ρ_B k / 2),
       PairInv n v₁ v₂ hv₁ hv₂
  have hfstep : ∀ (n : ℕ) (st : FState n), Nonempty { st' : FState (n + 1) //
      ∀ k (hk : f k < n), st'.1 k (Nat.lt_succ_of_lt hk) = st.1 k hk ∧
        st'.2.1 k (Nat.lt_succ_of_lt hk) = st.2.1 k hk } := by
    intro n st
    rcases st with ⟨v₁, v₂, hv₁, hv₂, hne_v, hself, hdisc, hpast, hfut⟩
    by_cases hex : ∃ k₀ : Col.χ, f k₀ = n
    · obtain ⟨k₀, hk₀⟩ := hex
      -- Finite active sets meeting `closure (W0 k₀)`
      let S_d := {l : Col.χ | (Set.range (discCInf l).core ∩ closure (W0 k₀)).Nonempty}
      have hSd_fin : S_d.Finite := hdisc_lf.finite_nonempty_inter_compact (hW0_cpt k₀)
      let : Finite S_d := hSd_fin.to_subtype
      let eD := Finite.equivFin S_d
      let nD := Nat.card S_d
      let S_p := {k₁ : Col.χ | f k₁ < n ∧ (closure (W0 k₁) ∩ closure (W0 k₀)).Nonempty}
      have hSp_fin : S_p.Finite := (hW0_lf.finite_nonempty_inter_compact (hW0_cpt k₀)).subset fun _ h => h.2
      let : Finite S_p := hSp_fin.to_subtype
      let eP := Finite.equivFin S_p
      let nP := Nat.card S_p
      let S_f := {k₂ : Col.χ | n < f k₂ ∧ (closure (W0 k₂) ∩ closure (W0 k₀)).Nonempty}
      have hSf_fin : S_f.Finite := (hW0_lf.finite_nonempty_inter_compact (hW0_cpt k₀)).subset fun _ h => h.2
      let : Finite S_f := hSf_fin.to_subtype
      let eF := Finite.equivFin S_f
      let nF := Nat.card S_f
      -- Combined external sphere array `T : Fin (nP + nP + nF) → AnnularCInfFramedSphere M ∅`
      let T : Fin (nP + (nP + nF)) → AnnularCInfFramedSphere M ∅ := fun idx =>
        if h1 : idx.1 < nP then
          let k₁ := eP.symm ⟨idx.1, h1⟩
          mkGP k₁.1 (v₁ k₁.1 k₁.2.1) (hv₁ k₁.1 k₁.2.1)
        else if h2 : idx.1 - nP < nP then
          let k₁ := eP.symm ⟨idx.1 - nP, h2⟩
          mkGN k₁.1 (v₂ k₁.1 k₁.2.1) (hv₂ k₁.1 k₁.2.1)
        else
          let k₂ := eF.symm ⟨idx.1 - nP - nP, by omega⟩
          G₄ k₂.1
      have hT_fin : ∀ b, {q : SphereS2 × SphereS2 | (T b).core q.1 = (G₄ k₀).core q.2}.Finite := fun b => by
        dsimp only [T]; split_ifs with h1 h2
        · let k₁ := eP.symm ⟨b.1, h1⟩
          exact (hfut k₁.1 k₁.2.1 k₀ (hk₀.symm ▸ k₁.2.1) _ (Or.inl rfl)).1
        · let k₁ := eP.symm ⟨b.1 - nP, h2⟩
          exact (hfut k₁.1 k₁.2.1 k₀ (hk₀.symm ▸ k₁.2.1) _ (Or.inr rfl)).1
        · let k₂ := eF.symm ⟨b.1 - nP - nP, by omega⟩
          exact hG₄_mut_fin k₂.1 k₀ (fun h => by have := k₂.2.1; rw [h, hk₀] at this; omega)
      have hT_tr : ∀ b y x, (T b).core y = (G₄ k₀).core x →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) y)
            (annularSphereLocalCoreMap4D (G₄ k₀) x) (sphereLocalCoord4D y) (sphereLocalCoord4D x) ≠ 0 := fun b y x hEq => by
        dsimp only [T] at hEq ⊢; split_ifs at hEq ⊢ with h1 h2
        · let k₁ := eP.symm ⟨b.1, h1⟩
          exact (hfut k₁.1 k₁.2.1 k₀ (hk₀.symm ▸ k₁.2.1) _ (Or.inl rfl)).2 (y, x) hEq
        · let k₁ := eP.symm ⟨b.1 - nP, h2⟩
          exact (hfut k₁.1 k₁.2.1 k₀ (hk₀.symm ▸ k₁.2.1) _ (Or.inr rfl)).2 (y, x) hEq
        · let k₂ := eF.symm ⟨b.1 - nP - nP, by omega⟩
          exact hG₄_mut_tr k₂.1 k₀ (fun h => by have := k₂.2.1; rw [h, hk₀] at this; omega) y x hEq
      have hT_zone : ∀ b y x, (T b).core y = (G₄ k₀).core x → -1 / 4 < x.1 2 := fun b y x hEq => by
        dsimp only [T] at hEq; split_ifs at hEq with h1 h2
        · let k₁ := eP.symm ⟨b.1, h1⟩
          have hy_mem : (mkGP k₁.1 (v₁ k₁.1 k₁.2.1) (hv₁ k₁.1 k₁.2.1)).core y ∈ Set.range (G₄ k₁.1).framing :=
            ((G₄ k₁.1).shiftFrame_range_subset (v₁ k₁.1 k₁.2.1) (r_ref k₁.1) (hr_ref_pos k₁.1)
              (by dsimp [r_ref]; linarith [hv₁ k₁.1 k₁.2.1, hρB_le k₁.1])) ⟨(y, z₀), rfl⟩
          have hne' : k₁.1 ≠ k₀ := fun h => by have := k₁.2.1; rw [h, hk₀] at this; omega
          have hpos : 0 < x.1 2 := by
            have h0 := hcross_pos_of_B' k₁.1 k₀ hne' _ hy_mem 0 (by simp [hρB_pos k₀]) (r_ref k₀)
              (hr_ref_pos k₀) (by simp [r_ref]; linarith [hρB_le k₀]) x
              (by rw [hEq]; change (G₄ k₀).framing (x, z₀) = (G₄ k₀).framing (x, ⟨0 + r_ref k₀ • 0, _⟩)
                  exact congrArg (G₄ k₀).framing (Prod.ext rfl (Subtype.ext (by simp [z₀]))))
            exact h0
          linarith
        · let k₁ := eP.symm ⟨b.1 - nP, h2⟩
          have hy_mem : (mkGN k₁.1 (v₂ k₁.1 k₁.2.1) (hv₂ k₁.1 k₁.2.1)).core y ∈ Set.range (G₄ k₁.1).framing := by
            have hm : (mkGN k₁.1 (v₂ k₁.1 k₁.2.1) (hv₂ k₁.1 k₁.2.1)).core y ∈
                Set.range ((G₄ k₁.1).shiftFrame (v₂ k₁.1 k₁.2.1) (r_ref k₁.1) (hr_ref_pos k₁.1)
                  (by dsimp [r_ref]; linarith [hv₂ k₁.1 k₁.2.1, hρB_le k₁.1])).reverseOrientZ4D.framing := ⟨(y, z₀), rfl⟩
            rw [AnnularCInfFramedSphere.reverseOrientZ4D_range_framing] at hm
            exact (G₄ k₁.1).shiftFrame_range_subset _ _ _ _ hm
          have hne' : k₁.1 ≠ k₀ := fun h => by have := k₁.2.1; rw [h, hk₀] at this; omega
          have hpos : 0 < x.1 2 := hcross_pos_of_B' k₁.1 k₀ hne' _ hy_mem 0 (by simp [hρB_pos k₀]) (r_ref k₀)
            (hr_ref_pos k₀) (by simp [r_ref]; linarith [hρB_le k₀]) x
            (by rw [hEq]; change (G₄ k₀).framing (x, z₀) = (G₄ k₀).framing (x, ⟨0 + r_ref k₀ • 0, _⟩)
                exact congrArg (G₄ k₀).framing (Prod.ext rfl (Subtype.ext (by simp [z₀]))))
          linarith
        · let k₂ := eF.symm ⟨b.1 - nP - nP, by omega⟩
          exact hG₄_mut_zone k₂.1 k₀ (fun h => by have := k₂.2.1; rw [h, hk₀] at this; omega) y x hEq
      -- Apply `exists_oppositeSign_annular_parallelPushoff_pair_immersed_4d`!
      obtain ⟨w₁, w₂, r_ret, hr_ret, hbw₁, hbw₂, hw₁_lt, hw₂_lt, hr_lt, hw_ne,
          _, _, _, _, _, _, hT_res, hF_res, hSelf_res⟩ :=
        exists_oppositeSign_annular_parallelPushoff_pair_immersed_4d orient (G₄ k₀) (hG₄_bij k₀)
          (hG₄_self_fin k₀) (hG₄_self_tr k₀) (hG₄_self_zone k₀)
          (k_obs := 0) Fin.elim0 (fun r => Fin.elim0 r) Fin.elim0 (fun r => Fin.elim0 r) (fun r => Fin.elim0 r)
          T hT_fin hT_tr hT_zone
          (b_D := fun j : Fin nD => b_D (eD.symm j).1) (fun j => discCInf (eD.symm j).1)
          (fun j => hG₄_disc_fin k₀ (eD.symm j).1)
          (fun j => hG₄_disc_open k₀ (eD.symm j).1)
          (fun j => hG₄_disc_tr k₀ (eD.symm j).1)
          (fun j => hG₄_disc_zone k₀ (eD.symm j).1)
          (half_pos (hρB_pos k₀))
      -- Transport core/localCoreMap from `r_ret` to `r_ref k₀`!
      have hcoreP_eq := annular_shiftFrame_core_indep_radius_Swarm (G₄ k₀) w₁ hr_ret hbw₁
        (hr_ref_pos k₀) (by dsimp [r_ref]; linarith [hρB_le k₀])
      have hcoreN_eq := annular_shiftFrame_revZ_core_indep_radius_Swarm (G₄ k₀) w₂ hr_ret hbw₂
        (hr_ref_pos k₀) (by dsimp [r_ref]; linarith [hρB_le k₀])
      let gP₀ := mkGP k₀ w₁ hw₁_lt
      let gN₀ := mkGN k₀ w₂ hw₂_lt
      have hSelf_g₀ :
          ∃ (hfinPP : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gP₀.core q.1 = gP₀.core q.2}.Finite)
            (hfinNN : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gN₀.core q.1 = gN₀.core q.2}.Finite)
            (hfinPN : {q : SphereS2 × SphereS2 | gP₀.core q.1 = gN₀.core q.2}.Finite),
            (∀ a b, a ≠ b → gP₀.core a = gP₀.core b → -1 / 4 < a.1 2 ∧ -1 / 4 < b.1 2) ∧
            (∀ a b, a ≠ b → gN₀.core a = gN₀.core b → a.1 2 < 1 / 4 ∧ b.1 2 < 1 / 4) ∧
            (∀ a b, gP₀.core a = gN₀.core b → -1 / 4 < a.1 2 ∧ b.1 2 < 1 / 4) ∧
            (∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → gP₀.core q.1 = gP₀.core q.2 →
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gP₀ q.1)
                (annularSphereLocalCoreMap4D gP₀ q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
            (∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → gN₀.core q.1 = gN₀.core q.2 →
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gN₀ q.1)
                (annularSphereLocalCoreMap4D gN₀ q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
            (∀ q : SphereS2 × SphereS2, gP₀.core q.1 = gN₀.core q.2 →
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gP₀ q.1)
                (annularSphereLocalCoreMap4D gN₀ q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
            (letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gP₀.core q.1 = gP₀.core q.2} := hfinPP.fintype
             letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gN₀.core q.1 = gN₀.core q.2} := hfinNN.fintype
             letI : Fintype {q : SphereS2 × SphereS2 | gP₀.core q.1 = gN₀.core q.2} := hfinPN.fintype
             (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gP₀.core q.1 = gP₀.core q.2},
                manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gP₀ q.1.1)
                  (annularSphereLocalCoreMap4D gP₀ q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
              (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gN₀.core q.1 = gN₀.core q.2},
                manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gN₀ q.1.1)
                  (annularSphereLocalCoreMap4D gN₀ q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
              2 * (∑ q : {q : SphereS2 × SphereS2 | gP₀.core q.1 = gN₀.core q.2},
                manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gP₀ q.1.1)
                  (annularSphereLocalCoreMap4D gN₀ q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0) := by
        rcases hSelf_res with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
        have hcP : ((G₄ k₀).shiftFrame w₁ r_ret hr_ret hbw₁).core = gP₀.core := hcoreP_eq.1
        have hcN : ((G₄ k₀).shiftFrame w₂ r_ret hr_ret hbw₂).reverseOrientZ4D.core = gN₀.core := hcoreN_eq.1
        have hlP := hcoreP_eq.2
        have hlN := hcoreN_eq.2
        have h1' : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gP₀.core q.1 = gP₀.core q.2}.Finite := by simpa only [hcP] using h1
        have h2' : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gN₀.core q.1 = gN₀.core q.2}.Finite := by simpa only [hcN] using h2
        have h3' : {q : SphereS2 × SphereS2 | gP₀.core q.1 = gN₀.core q.2}.Finite := by simpa only [hcP, hcN] using h3
        refine ⟨h1', h2', h3', by simpa only [hcP] using h4, by simpa only [hcN] using h5,
          by simpa only [hcP, hcN] using h6, by simpa only [hcP, hlP] using h7,
          by simpa only [hcN, hlN] using h8, by simpa only [hcP, hcN, hlP, hlN] using h9, ?_⟩
        let : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gP₀.core q.1 = gP₀.core q.2} := h1'.fintype
        let : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gN₀.core q.1 = gN₀.core q.2} := h2'.fintype
        let : Fintype {q : SphereS2 × SphereS2 | gP₀.core q.1 = gN₀.core q.2} := h3'.fintype
        let : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ ((G₄ k₀).shiftFrame w₁ r_ret hr_ret hbw₁).core q.1 = ((G₄ k₀).shiftFrame w₁ r_ret hr_ret hbw₁).core q.2} := h1.fintype
        let : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ ((G₄ k₀).shiftFrame w₂ r_ret hr_ret hbw₂).reverseOrientZ4D.core q.1 = ((G₄ k₀).shiftFrame w₂ r_ret hr_ret hbw₂).reverseOrientZ4D.core q.2} := h2.fintype
        let : Fintype {q : SphereS2 × SphereS2 | ((G₄ k₀).shiftFrame w₁ r_ret hr_ret hbw₁).core q.1 = ((G₄ k₀).shiftFrame w₂ r_ret hr_ret hbw₂).reverseOrientZ4D.core q.2} := h3.fintype
        have s1 : (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gP₀.core q.1 = gP₀.core q.2},
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gP₀ q.1.1)
              (annularSphereLocalCoreMap4D gP₀ q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) =
            (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ ((G₄ k₀).shiftFrame w₁ r_ret hr_ret hbw₁).core q.1 = ((G₄ k₀).shiftFrame w₁ r_ret hr_ret hbw₁).core q.2},
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D ((G₄ k₀).shiftFrame w₁ r_ret hr_ret hbw₁) q.1.1)
                (annularSphereLocalCoreMap4D ((G₄ k₀).shiftFrame w₁ r_ret hr_ret hbw₁) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) :=
          Fintype.sum_equiv
            ({ toFun := fun q => ⟨q.1, by simpa only [mem_ofPred_eq, hcP] using q.2⟩
               invFun := fun q => ⟨q.1, by simpa only [mem_ofPred_eq, hcP] using q.2⟩
               left_inv := fun _ => rfl, right_inv := fun _ => rfl } :
              {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gP₀.core q.1 = gP₀.core q.2} ≃
              {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ ((G₄ k₀).shiftFrame w₁ r_ret hr_ret hbw₁).core q.1 = ((G₄ k₀).shiftFrame w₁ r_ret hr_ret hbw₁).core q.2})
            _ _ fun q => by simp only [Equiv.coe_fn_mk, hlP]; rfl
        have s2 : (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gN₀.core q.1 = gN₀.core q.2},
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gN₀ q.1.1)
              (annularSphereLocalCoreMap4D gN₀ q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) =
            (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ ((G₄ k₀).shiftFrame w₂ r_ret hr_ret hbw₂).reverseOrientZ4D.core q.1 = ((G₄ k₀).shiftFrame w₂ r_ret hr_ret hbw₂).reverseOrientZ4D.core q.2},
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D ((G₄ k₀).shiftFrame w₂ r_ret hr_ret hbw₂).reverseOrientZ4D q.1.1)
                (annularSphereLocalCoreMap4D ((G₄ k₀).shiftFrame w₂ r_ret hr_ret hbw₂).reverseOrientZ4D q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) :=
          Fintype.sum_equiv
            ({ toFun := fun q => ⟨q.1, by simpa only [mem_ofPred_eq, hcN] using q.2⟩
               invFun := fun q => ⟨q.1, by simpa only [mem_ofPred_eq, hcN] using q.2⟩
               left_inv := fun _ => rfl, right_inv := fun _ => rfl } :
              {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gN₀.core q.1 = gN₀.core q.2} ≃
              {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ ((G₄ k₀).shiftFrame w₂ r_ret hr_ret hbw₂).reverseOrientZ4D.core q.1 = ((G₄ k₀).shiftFrame w₂ r_ret hr_ret hbw₂).reverseOrientZ4D.core q.2})
            _ _ fun q => by simp only [Equiv.coe_fn_mk, hlN]; rfl
        have s3 : (∑ q : {q : SphereS2 × SphereS2 | gP₀.core q.1 = gN₀.core q.2},
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gP₀ q.1.1)
              (annularSphereLocalCoreMap4D gN₀ q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) =
            (∑ q : {q : SphereS2 × SphereS2 | ((G₄ k₀).shiftFrame w₁ r_ret hr_ret hbw₁).core q.1 = ((G₄ k₀).shiftFrame w₂ r_ret hr_ret hbw₂).reverseOrientZ4D.core q.2},
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D ((G₄ k₀).shiftFrame w₁ r_ret hr_ret hbw₁) q.1.1)
                (annularSphereLocalCoreMap4D ((G₄ k₀).shiftFrame w₂ r_ret hr_ret hbw₂).reverseOrientZ4D q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) :=
          Fintype.sum_equiv
            ({ toFun := fun q => ⟨q.1, by simpa only [mem_ofPred_eq, hcP, hcN] using q.2⟩
               invFun := fun q => ⟨q.1, by simpa only [mem_ofPred_eq, hcP, hcN] using q.2⟩
               left_inv := fun _ => rfl, right_inv := fun _ => rfl } :
              {q : SphereS2 × SphereS2 | gP₀.core q.1 = gN₀.core q.2} ≃
              {q : SphereS2 × SphereS2 | ((G₄ k₀).shiftFrame w₁ r_ret hr_ret hbw₁).core q.1 = ((G₄ k₀).shiftFrame w₂ r_ret hr_ret hbw₂).reverseOrientZ4D.core q.2})
            _ _ fun q => by simp only [Equiv.coe_fn_mk, hlP, hlN]; rfl
        rw [s1, s2, s3]; exact h10
      have hDisc_g₀ : ∀ l : Col.χ,
          ∃ (hfinP : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gP₀.core q.2}.Finite)
            (hfinN : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gN₀.core q.2}.Finite),
            (∀ u w, (discCInf l).core u = gP₀.core w → -1 / 4 < w.1 2) ∧
            (∀ u w, (discCInf l).core u = gN₀.core w → w.1 2 < 1 / 4) ∧
            (∀ q : ClosedD2 × SphereS2, (discCInf l).core q.1 = gP₀.core q.2 →
              manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
                (annularSphereLocalCoreMap4D gP₀ q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) ∧
            (∀ q : ClosedD2 × SphereS2, (discCInf l).core q.1 = gN₀.core q.2 →
              manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
                (annularSphereLocalCoreMap4D gN₀ q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) ∧
            (letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gP₀.core q.2} := hfinP.fintype
             letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gN₀.core q.2} := hfinN.fintype
             (∑ q : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gP₀.core q.2},
                manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
                  (annularSphereLocalCoreMap4D gP₀ q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) +
              (∑ q : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gN₀.core q.2},
                manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
                  (annularSphereLocalCoreMap4D gN₀ q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = 0) := fun l => by
        by_cases hl : l ∈ S_d
        · have hsub_d : ∀ (j : Fin nD), (eD.symm j).1 = l →
              ∃ (hfinP : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gP₀.core q.2}.Finite)
                (hfinN : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gN₀.core q.2}.Finite),
                (∀ u w, (discCInf l).core u = gP₀.core w → -1 / 4 < w.1 2) ∧
                (∀ u w, (discCInf l).core u = gN₀.core w → w.1 2 < 1 / 4) ∧
                (∀ q : ClosedD2 × SphereS2, (discCInf l).core q.1 = gP₀.core q.2 →
                  manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
                    (annularSphereLocalCoreMap4D gP₀ q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) ∧
                (∀ q : ClosedD2 × SphereS2, (discCInf l).core q.1 = gN₀.core q.2 →
                  manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
                    (annularSphereLocalCoreMap4D gN₀ q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) ∧
                (letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gP₀.core q.2} := hfinP.fintype
                 letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gN₀.core q.2} := hfinN.fintype
                 (∑ q : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gP₀.core q.2},
                    manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
                      (annularSphereLocalCoreMap4D gP₀ q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) +
                  (∑ q : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gN₀.core q.2},
                    manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
                      (annularSphereLocalCoreMap4D gN₀ q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = 0) := by
            intro j hj
            rcases hF_res j with ⟨h1, h2, h3, h4, h5, h6, h7⟩
            subst hj
            have hcP : ((G₄ k₀).shiftFrame w₁ r_ret hr_ret hbw₁).core = gP₀.core := hcoreP_eq.1
            have hcN : ((G₄ k₀).shiftFrame w₂ r_ret hr_ret hbw₂).reverseOrientZ4D.core = gN₀.core := hcoreN_eq.1
            have hlP := hcoreP_eq.2
            have hlN := hcoreN_eq.2
            have h1' : {q : ClosedD2 × SphereS2 | (discCInf (eD.symm j).1).core q.1 = gP₀.core q.2}.Finite := by simpa only [hcP] using h1
            have h2' : {q : ClosedD2 × SphereS2 | (discCInf (eD.symm j).1).core q.1 = gN₀.core q.2}.Finite := by simpa only [hcN] using h2
            refine ⟨h1', h2', by simpa only [hcP] using h3, by simpa only [hcN] using h4,
              by simpa only [hcP, hlP] using h5, by simpa only [hcN, hlN] using h6, ?_⟩
            let : Fintype {q : ClosedD2 × SphereS2 | (discCInf (eD.symm j).1).core q.1 = gP₀.core q.2} := h1'.fintype
            let : Fintype {q : ClosedD2 × SphereS2 | (discCInf (eD.symm j).1).core q.1 = gN₀.core q.2} := h2'.fintype
            let : Fintype {q : ClosedD2 × SphereS2 | (discCInf (eD.symm j).1).core q.1 = ((G₄ k₀).shiftFrame w₁ r_ret hr_ret hbw₁).core q.2} := h1.fintype
            let : Fintype {q : ClosedD2 × SphereS2 | (discCInf (eD.symm j).1).core q.1 = ((G₄ k₀).shiftFrame w₂ r_ret hr_ret hbw₂).reverseOrientZ4D.core q.2} := h2.fintype
            have s1 := Fintype.sum_equiv
              ({ toFun := fun q => ⟨q.1, by simpa only [mem_ofPred_eq, hcP] using q.2⟩
                 invFun := fun q => ⟨q.1, by simpa only [mem_ofPred_eq, hcP] using q.2⟩
                 left_inv := fun _ => rfl, right_inv := fun _ => rfl } :
                {q : ClosedD2 × SphereS2 | (discCInf (eD.symm j).1).core q.1 = gP₀.core q.2} ≃
                {q : ClosedD2 × SphereS2 | (discCInf (eD.symm j).1).core q.1 = ((G₄ k₀).shiftFrame w₁ r_ret hr_ret hbw₁).core q.2})
              (fun q : {q : ClosedD2 × SphereS2 | (discCInf (eD.symm j).1).core q.1 = gP₀.core q.2} =>
                manifoldTransverseSign4D orient (discCoreMap4D (discCInf (eD.symm j).1))
                  (annularSphereLocalCoreMap4D gP₀ q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2))
              (fun q : {q : ClosedD2 × SphereS2 | (discCInf (eD.symm j).1).core q.1 = ((G₄ k₀).shiftFrame w₁ r_ret hr_ret hbw₁).core q.2} =>
                manifoldTransverseSign4D orient (discCoreMap4D (discCInf (eD.symm j).1))
                  (annularSphereLocalCoreMap4D ((G₄ k₀).shiftFrame w₁ r_ret hr_ret hbw₁) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2))
              (fun q => by simp only [Equiv.coe_fn_mk, hlP]; rfl)
            have s2 := Fintype.sum_equiv
              ({ toFun := fun q => ⟨q.1, by simpa only [mem_ofPred_eq, hcN] using q.2⟩
                 invFun := fun q => ⟨q.1, by simpa only [mem_ofPred_eq, hcN] using q.2⟩
                 left_inv := fun _ => rfl, right_inv := fun _ => rfl } :
                {q : ClosedD2 × SphereS2 | (discCInf (eD.symm j).1).core q.1 = gN₀.core q.2} ≃
                {q : ClosedD2 × SphereS2 | (discCInf (eD.symm j).1).core q.1 = ((G₄ k₀).shiftFrame w₂ r_ret hr_ret hbw₂).reverseOrientZ4D.core q.2})
              (fun q : {q : ClosedD2 × SphereS2 | (discCInf (eD.symm j).1).core q.1 = gN₀.core q.2} =>
                manifoldTransverseSign4D orient (discCoreMap4D (discCInf (eD.symm j).1))
                  (annularSphereLocalCoreMap4D gN₀ q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2))
              (fun q : {q : ClosedD2 × SphereS2 | (discCInf (eD.symm j).1).core q.1 = ((G₄ k₀).shiftFrame w₂ r_ret hr_ret hbw₂).reverseOrientZ4D.core q.2} =>
                manifoldTransverseSign4D orient (discCoreMap4D (discCInf (eD.symm j).1))
                  (annularSphereLocalCoreMap4D ((G₄ k₀).shiftFrame w₂ r_ret hr_ret hbw₂).reverseOrientZ4D q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2))
              (fun q => by simp only [Equiv.coe_fn_mk, hlN]; rfl)
            rw [s1, s2]; exact h7
          exact hsub_d (eD ⟨l, hl⟩) (congrArg Subtype.val (eD.symm_apply_apply ⟨l, hl⟩))
        · have heP : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gP₀.core q.2} = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr; rintro ⟨u, w⟩ hEq
            have hm : gP₀.core w ∈ Set.range (G₄ k₀).framing :=
              ((G₄ k₀).shiftFrame_range_subset w₁ (r_ref k₀) (hr_ref_pos k₀) (by dsimp [r_ref]; linarith [hw₁_lt, hρB_le k₀]))
                (gP₀.range_core_subset ⟨w, rfl⟩)
            exact hl ⟨(discCInf l).core u, ⟨u, rfl⟩, subset_closure (hG₄_sub k₀ (hEq ▸ hm)).1.1⟩
          have heN : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gN₀.core q.2} = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr; rintro ⟨u, w⟩ hEq
            have hm0 : gN₀.core w ∈ Set.range ((G₄ k₀).shiftFrame w₂ (r_ref k₀) (hr_ref_pos k₀) (by dsimp [r_ref]; linarith [hw₂_lt, hρB_le k₀])).reverseOrientZ4D.framing :=
              gN₀.range_core_subset ⟨w, rfl⟩
            rw [AnnularCInfFramedSphere.reverseOrientZ4D_range_framing] at hm0
            have hm := (G₄ k₀).shiftFrame_range_subset _ _ _ _ hm0
            exact hl ⟨(discCInf l).core u, ⟨u, rfl⟩, subset_closure (hG₄_sub k₀ (hEq ▸ hm)).1.1⟩
          refine ⟨heP.symm ▸ Set.finite_empty, heN.symm ▸ Set.finite_empty,
            fun u w h => (heP ▸ (show (u, w) ∈ _ from h) : (u, w) ∈ (∅ : Set _)).elim,
            fun u w h => (heN ▸ (show (u, w) ∈ _ from h) : (u, w) ∈ (∅ : Set _)).elim,
            fun q h => (heP ▸ (show q ∈ _ from h) : q ∈ (∅ : Set _)).elim,
            fun q h => (heN ▸ (show q ∈ _ from h) : q ∈ (∅ : Set _)).elim, ?_⟩
          let : Fintype {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gP₀.core q.2} := (heP.symm ▸ Set.finite_empty).fintype
          let : Fintype {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gN₀.core q.2} := (heN.symm ▸ Set.finite_empty).fintype
          rw [Finset.sum_eq_zero (fun q _ => (heP ▸ q.2 : q.1 ∈ (∅ : Set _)).elim),
              Finset.sum_eq_zero (fun q _ => (heN ▸ q.2 : q.1 ∈ (∅ : Set _)).elim), add_zero]
      have hPast_g₀ : ∀ k₁ (hk₁ : f k₁ < n) (Ts : AnnularCInfFramedSphere M ∅),
          (Ts = mkGP k₁ (v₁ k₁ hk₁) (hv₁ k₁ hk₁) ∨ Ts = mkGN k₁ (v₂ k₁ hk₁) (hv₂ k₁ hk₁)) →
          ∃ (hfinP : {q : SphereS2 × SphereS2 | Ts.core q.1 = gP₀.core q.2}.Finite)
            (hfinN : {q : SphereS2 × SphereS2 | Ts.core q.1 = gN₀.core q.2}.Finite),
            (∀ y x, Ts.core y = gP₀.core x → -1 / 4 < x.1 2) ∧
            (∀ y x, Ts.core y = gN₀.core x → x.1 2 < 1 / 4) ∧
            (∀ q : SphereS2 × SphereS2, Ts.core q.1 = gP₀.core q.2 →
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D Ts q.1)
                (annularSphereLocalCoreMap4D gP₀ q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
            (∀ q : SphereS2 × SphereS2, Ts.core q.1 = gN₀.core q.2 →
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D Ts q.1)
                (annularSphereLocalCoreMap4D gN₀ q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
            (letI : Fintype {q : SphereS2 × SphereS2 | Ts.core q.1 = gP₀.core q.2} := hfinP.fintype
             letI : Fintype {q : SphereS2 × SphereS2 | Ts.core q.1 = gN₀.core q.2} := hfinN.fintype
             (∑ q : {q : SphereS2 × SphereS2 | Ts.core q.1 = gP₀.core q.2},
                manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D Ts q.1.1)
                  (annularSphereLocalCoreMap4D gP₀ q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
              (∑ q : {q : SphereS2 × SphereS2 | Ts.core q.1 = gN₀.core q.2},
                manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D Ts q.1.1)
                  (annularSphereLocalCoreMap4D gN₀ q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0) := by
        intro k₁ hk₁ Ts hTs
        by_cases hmem : k₁ ∈ S_p
        · have hidx : ∃ b : Fin (nP + (nP + nF)), T b = Ts := by
            rcases hTs with rfl | rfl
            · refine ⟨⟨(eP ⟨k₁, hmem⟩).1, by have := (eP ⟨k₁, hmem⟩).2; omega⟩, ?_⟩
              dsimp only [T]; rw [dite_eq_left (eP ⟨k₁, hmem⟩).2]
              have heq : eP.symm ⟨(eP ⟨k₁, hmem⟩).1, (eP ⟨k₁, hmem⟩).2⟩ = ⟨k₁, hmem⟩ := eP.symm_apply_apply _
              rw [heq]
            · refine ⟨⟨nP + (eP ⟨k₁, hmem⟩).1, by have := (eP ⟨k₁, hmem⟩).2; omega⟩, ?_⟩
              dsimp only [T]
              have h1 : ¬ nP + (eP ⟨k₁, hmem⟩).1 < nP := by omega
              have h2 : nP + (eP ⟨k₁, hmem⟩).1 - nP < nP := by rw [Nat.add_sub_cancel_left]; exact (eP ⟨k₁, hmem⟩).2
              rw [dite_eq_right h1, dite_eq_left h2]
              have heq : eP.symm ⟨nP + (eP ⟨k₁, hmem⟩).1 - nP, h2⟩ = ⟨k₁, hmem⟩ := by
                have : (⟨nP + (eP ⟨k₁, hmem⟩).1 - nP, h2⟩ : Fin nP) = eP ⟨k₁, hmem⟩ := Fin.ext (Nat.add_sub_cancel_left _ _)
                rw [this, eP.symm_apply_apply]
              rw [heq]
          obtain ⟨b, rfl⟩ := hidx
          rcases hT_res b with ⟨h1, h2, h3, h4, h5, h6, h7⟩
          have hcP : ((G₄ k₀).shiftFrame w₁ r_ret hr_ret hbw₁).core = gP₀.core := hcoreP_eq.1
          have hcN : ((G₄ k₀).shiftFrame w₂ r_ret hr_ret hbw₂).reverseOrientZ4D.core = gN₀.core := hcoreN_eq.1
          have hlP := hcoreP_eq.2
          have hlN := hcoreN_eq.2
          have h1' : {q : SphereS2 × SphereS2 | (T b).core q.1 = gP₀.core q.2}.Finite := by simpa only [hcP] using h1
          have h2' : {q : SphereS2 × SphereS2 | (T b).core q.1 = gN₀.core q.2}.Finite := by simpa only [hcN] using h2
          refine ⟨h1', h2', by simpa only [hcP] using h3, by simpa only [hcN] using h4,
            by simpa only [hcP, hlP] using h5, by simpa only [hcN, hlN] using h6, ?_⟩
          let : Fintype {q : SphereS2 × SphereS2 | (T b).core q.1 = gP₀.core q.2} := h1'.fintype
          let : Fintype {q : SphereS2 × SphereS2 | (T b).core q.1 = gN₀.core q.2} := h2'.fintype
          let : Fintype {q : SphereS2 × SphereS2 | (T b).core q.1 = ((G₄ k₀).shiftFrame w₁ r_ret hr_ret hbw₁).core q.2} := h1.fintype
          let : Fintype {q : SphereS2 × SphereS2 | (T b).core q.1 = ((G₄ k₀).shiftFrame w₂ r_ret hr_ret hbw₂).reverseOrientZ4D.core q.2} := h2.fintype
          have s1 := Fintype.sum_equiv
            ({ toFun := fun q => ⟨q.1, by simpa only [mem_ofPred_eq, hcP] using q.2⟩
               invFun := fun q => ⟨q.1, by simpa only [mem_ofPred_eq, hcP] using q.2⟩
               left_inv := fun _ => rfl, right_inv := fun _ => rfl } :
              {q : SphereS2 × SphereS2 | (T b).core q.1 = gP₀.core q.2} ≃
              {q : SphereS2 × SphereS2 | (T b).core q.1 = ((G₄ k₀).shiftFrame w₁ r_ret hr_ret hbw₁).core q.2})
            (fun q : {q : SphereS2 × SphereS2 | (T b).core q.1 = gP₀.core q.2} =>
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) q.1.1)
                (annularSphereLocalCoreMap4D gP₀ q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2))
            (fun q : {q : SphereS2 × SphereS2 | (T b).core q.1 = ((G₄ k₀).shiftFrame w₁ r_ret hr_ret hbw₁).core q.2} =>
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) q.1.1)
                (annularSphereLocalCoreMap4D ((G₄ k₀).shiftFrame w₁ r_ret hr_ret hbw₁) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2))
            (fun q => by simp only [Equiv.coe_fn_mk, hlP]; rfl)
          have s2 := Fintype.sum_equiv
            ({ toFun := fun q => ⟨q.1, by simpa only [mem_ofPred_eq, hcN] using q.2⟩
               invFun := fun q => ⟨q.1, by simpa only [mem_ofPred_eq, hcN] using q.2⟩
               left_inv := fun _ => rfl, right_inv := fun _ => rfl } :
              {q : SphereS2 × SphereS2 | (T b).core q.1 = gN₀.core q.2} ≃
              {q : SphereS2 × SphereS2 | (T b).core q.1 = ((G₄ k₀).shiftFrame w₂ r_ret hr_ret hbw₂).reverseOrientZ4D.core q.2})
            (fun q : {q : SphereS2 × SphereS2 | (T b).core q.1 = gN₀.core q.2} =>
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) q.1.1)
                (annularSphereLocalCoreMap4D gN₀ q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2))
            (fun q : {q : SphereS2 × SphereS2 | (T b).core q.1 = ((G₄ k₀).shiftFrame w₂ r_ret hr_ret hbw₂).reverseOrientZ4D.core q.2} =>
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) q.1.1)
                (annularSphereLocalCoreMap4D ((G₄ k₀).shiftFrame w₂ r_ret hr_ret hbw₂).reverseOrientZ4D q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2))
            (fun q => by simp only [Equiv.coe_fn_mk, hlN]; rfl)
          rw [s1, s2]; exact h7
        · have hTs_sub : Set.range Ts.core ⊆ Set.range (G₄ k₁).framing := by
            rcases hTs with rfl | rfl
            · exact (mkGP k₁ (v₁ k₁ hk₁) (hv₁ k₁ hk₁)).range_core_subset.trans
                ((G₄ k₁).shiftFrame_range_subset (v₁ k₁ hk₁) (r_ref k₁) (hr_ref_pos k₁) (by dsimp [r_ref]; linarith [hv₁ k₁ hk₁, hρB_le k₁]))
            · exact (mkGN k₁ (v₂ k₁ hk₁) (hv₂ k₁ hk₁)).range_core_subset.trans
                (by rw [AnnularCInfFramedSphere.reverseOrientZ4D_range_framing]
                    exact (G₄ k₁).shiftFrame_range_subset (v₂ k₁ hk₁) (r_ref k₁) (hr_ref_pos k₁) (by dsimp [r_ref]; linarith [hv₂ k₁ hk₁, hρB_le k₁]))
          have heP : {q : SphereS2 × SphereS2 | Ts.core q.1 = gP₀.core q.2} = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr; rintro ⟨a, b⟩ hEq
            have hm1 := hTs_sub ⟨a, rfl⟩
            have hm2 : gP₀.core b ∈ Set.range (G₄ k₀).framing :=
              ((G₄ k₀).shiftFrame_range_subset w₁ (r_ref k₀) (hr_ref_pos k₀) (by dsimp [r_ref]; linarith [hw₁_lt, hρB_le k₀]))
                (gP₀.range_core_subset ⟨b, rfl⟩)
            exact hmem ⟨hk₁, Ts.core a, subset_closure (hG₄_sub k₁ hm1).1.1, subset_closure (hG₄_sub k₀ (hEq ▸ hm2)).1.1⟩
          have heN : {q : SphereS2 × SphereS2 | Ts.core q.1 = gN₀.core q.2} = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr; rintro ⟨a, b⟩ hEq
            have hm1 := hTs_sub ⟨a, rfl⟩
            have hm0 : gN₀.core b ∈ Set.range ((G₄ k₀).shiftFrame w₂ (r_ref k₀) (hr_ref_pos k₀) (by dsimp [r_ref]; linarith [hw₂_lt, hρB_le k₀])).reverseOrientZ4D.framing :=
              gN₀.range_core_subset ⟨b, rfl⟩
            rw [AnnularCInfFramedSphere.reverseOrientZ4D_range_framing] at hm0
            have hm2 := (G₄ k₀).shiftFrame_range_subset _ _ _ _ hm0
            exact hmem ⟨hk₁, Ts.core a, subset_closure (hG₄_sub k₁ hm1).1.1, subset_closure (hG₄_sub k₀ (hEq ▸ hm2)).1.1⟩
          refine ⟨heP.symm ▸ Set.finite_empty, heN.symm ▸ Set.finite_empty,
            fun a b h => (heP ▸ (show (a, b) ∈ _ from h) : (a, b) ∈ (∅ : Set _)).elim,
            fun a b h => (heN ▸ (show (a, b) ∈ _ from h) : (a, b) ∈ (∅ : Set _)).elim,
            fun q h => (heP ▸ (show q ∈ _ from h) : q ∈ (∅ : Set _)).elim,
            fun q h => (heN ▸ (show q ∈ _ from h) : q ∈ (∅ : Set _)).elim, ?_⟩
          let : Fintype {q : SphereS2 × SphereS2 | Ts.core q.1 = gP₀.core q.2} := (heP.symm ▸ Set.finite_empty).fintype
          let : Fintype {q : SphereS2 × SphereS2 | Ts.core q.1 = gN₀.core q.2} := (heN.symm ▸ Set.finite_empty).fintype
          rw [Finset.sum_eq_zero (fun q _ => (heP ▸ q.2 : q.1 ∈ (∅ : Set _)).elim),
              Finset.sum_eq_zero (fun q _ => (heN ▸ q.2 : q.1 ∈ (∅ : Set _)).elim), add_zero]
      have hFut_g₀ : ∀ (k₂ : Col.χ), n < f k₂ →
          ∀ (Ts : AnnularCInfFramedSphere M ∅), (Ts = gP₀ ∨ Ts = gN₀) →
            {q : SphereS2 × SphereS2 | Ts.core q.1 = (G₄ k₂).core q.2}.Finite ∧
            ∀ q : SphereS2 × SphereS2, Ts.core q.1 = (G₄ k₂).core q.2 →
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D Ts q.1)
                (annularSphereLocalCoreMap4D (G₄ k₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0 := by
        intro k₂ hk₂ Ts hTs
        by_cases hmem : k₂ ∈ S_f
        · have hltF := (eF ⟨k₂, hmem⟩).2
          let b : Fin (nP + (nP + nF)) := ⟨nP + nP + (eF ⟨k₂, hmem⟩).1, by omega⟩
          have hTb : T b = G₄ k₂ := by
            dsimp only [T, b]
            have h1 : ¬ nP + nP + (eF ⟨k₂, hmem⟩).1 < nP := by omega
            have h2 : ¬ nP + nP + (eF ⟨k₂, hmem⟩).1 - nP < nP := by omega
            rw [dite_eq_right h1, dite_eq_right h2]
            have hsub_idx : nP + nP + (eF ⟨k₂, hmem⟩).1 - nP - nP = (eF ⟨k₂, hmem⟩).1 := by
              rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
            have heq : (⟨nP + nP + (eF ⟨k₂, hmem⟩).1 - nP - nP, hsub_idx.symm ▸ hltF⟩ : Fin nF) = eF ⟨k₂, hmem⟩ :=
              Fin.ext hsub_idx
            rw [heq, eF.symm_apply_apply]
          rcases hT_res b with ⟨hfinP, hfinN, _, _, htrP, htrN, _⟩
          have hcP : ((G₄ k₀).shiftFrame w₁ r_ret hr_ret hbw₁).core = gP₀.core := hcoreP_eq.1
          have hcN : ((G₄ k₀).shiftFrame w₂ r_ret hr_ret hbw₂).reverseOrientZ4D.core = gN₀.core := hcoreN_eq.1
          have hlP := hcoreP_eq.2
          have hlN := hcoreN_eq.2
          rw [hTb] at hfinP hfinN htrP htrN
          simp only [hcP, hcN, hlP, hlN] at hfinP hfinN htrP htrN
          rcases hTs with rfl | rfl
          · refine ⟨(hfinP.image (fun q => (q.2, q.1))).subset (fun q hq => ⟨(q.2, q.1), hq.symm, rfl⟩), fun q hq => ?_⟩
            rw [manifoldTransverseSign4D_swap_s3b orient
              (by rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hq.symm)]
            exact htrP (q.2, q.1) hq.symm
          · refine ⟨(hfinN.image (fun q => (q.2, q.1))).subset (fun q hq => ⟨(q.2, q.1), hq.symm, rfl⟩), fun q hq => ?_⟩
            rw [manifoldTransverseSign4D_swap_s3b orient
              (by rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hq.symm)]
            exact htrN (q.2, q.1) hq.symm
        · have hTs_sub : Set.range Ts.core ⊆ Set.range (G₄ k₀).framing := by
            rcases hTs with rfl | rfl
            · exact gP₀.range_core_subset.trans
                ((G₄ k₀).shiftFrame_range_subset w₁ (r_ref k₀) (hr_ref_pos k₀) (by dsimp [r_ref]; linarith [hw₁_lt, hρB_le k₀]))
            · exact gN₀.range_core_subset.trans
                (by rw [AnnularCInfFramedSphere.reverseOrientZ4D_range_framing]
                    exact (G₄ k₀).shiftFrame_range_subset w₂ (r_ref k₀) (hr_ref_pos k₀) (by dsimp [r_ref]; linarith [hw₂_lt, hρB_le k₀]))
          have hemp : {q : SphereS2 × SphereS2 | Ts.core q.1 = (G₄ k₂).core q.2} = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr; rintro ⟨a, b⟩ hEq
            have hm1 := hTs_sub ⟨a, rfl⟩
            exact hmem ⟨hk₂, Ts.core a, subset_closure (hG₄_sub k₂ ⟨(b, z₀), hEq.symm⟩).1.1,
              subset_closure (hG₄_sub k₀ hm1).1.1⟩
          exact ⟨hemp.symm ▸ Set.finite_empty, fun q hq => (hemp ▸ (show q ∈ _ from hq) : q ∈ (∅ : Set _)).elim⟩
      -- Assemble `FState (n + 1)`
      let v₁' : ∀ k : Col.χ, f k < n + 1 → Euc 2 := fun k hk => if h : f k < n then v₁ k h else w₁
      let v₂' : ∀ k : Col.χ, f k < n + 1 → Euc 2 := fun k hk => if h : f k < n then v₂ k h else w₂
      have hv₁' : ∀ k hk, ‖v₁' k hk‖ < ρ_B k / 2 := fun k hk => by
        dsimp only [v₁']; split_ifs with h
        · exact hv₁ k h
        · have heq : k = k₀ := f.injective (by rw [hk₀]; omega); subst heq; exact hw₁_lt
      have hv₂' : ∀ k hk, ‖v₂' k hk‖ < ρ_B k / 2 := fun k hk => by
        dsimp only [v₂']; split_ifs with h
        · exact hv₂ k h
        · have heq : k = k₀ := f.injective (by rw [hk₀]; omega); subst heq; exact hw₂_lt
      have hmkGP_old : ∀ k (hk : f k < n), mkGP k (v₁' k (Nat.lt_succ_of_lt hk)) (hv₁' k (Nat.lt_succ_of_lt hk)) = mkGP k (v₁ k hk) (hv₁ k hk) := by
        intro k hk; simp only [mkGP, v₁', dite_eq_left hk]
      have hmkGN_old : ∀ k (hk : f k < n), mkGN k (v₂' k (Nat.lt_succ_of_lt hk)) (hv₂' k (Nat.lt_succ_of_lt hk)) = mkGN k (v₂ k hk) (hv₂ k hk) := by
        intro k hk; simp only [mkGN, v₂', dite_eq_left hk]
      have hEq_cast : ∀ {Q : AnnularCInfFramedSphere M ∅ → AnnularCInfFramedSphere M ∅ → Prop}
          {a b c d : AnnularCInfFramedSphere M ∅}, a = b → c = d → Q b d → Q a c := by
        rintro Q _ _ _ _ rfl rfl h; exact h
      have hk0_nlt : ¬ f k₀ < n := by rw [hk₀]; omega
      have hmkGP_new : ∀ (hk : f k₀ < n + 1), mkGP k₀ (v₁' k₀ hk) (hv₁' k₀ hk) = gP₀ := by
        intro hk; simp only [mkGP, v₁', dite_eq_right hk0_nlt, gP₀]
      have hmkGN_new : ∀ (hk : f k₀ < n + 1), mkGN k₀ (v₂' k₀ hk) (hv₂' k₀ hk) = gN₀ := by
        intro hk; simp only [mkGN, v₂', dite_eq_right hk0_nlt, gN₀]
      refine ⟨⟨⟨v₁', v₂', hv₁', hv₂', ?_, ?_, ?_, ?_, ?_⟩, fun k hk => ⟨dite_eq_left hk, dite_eq_left hk⟩⟩⟩
      · intro k hk; dsimp only [v₁', v₂']; split_ifs with h
        · exact hne_v k h
        · exact hw_ne
      · intro k hk
        by_cases h : f k < n
        · exact hEq_cast (Q := fun gP gN =>
            ∃ (hfinPP : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gP.core q.1 = gP.core q.2}.Finite)
              (hfinNN : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gN.core q.1 = gN.core q.2}.Finite)
              (hfinPN : {q : SphereS2 × SphereS2 | gP.core q.1 = gN.core q.2}.Finite),
              (∀ w₁ w₂, w₁ ≠ w₂ → gP.core w₁ = gP.core w₂ → -1 / 4 < w₁.1 2 ∧ -1 / 4 < w₂.1 2) ∧
              (∀ w₁ w₂, w₁ ≠ w₂ → gN.core w₁ = gN.core w₂ → w₁.1 2 < 1 / 4 ∧ w₂.1 2 < 1 / 4) ∧
              (∀ wP wN, gP.core wP = gN.core wN → -1 / 4 < wP.1 2 ∧ wN.1 2 < 1 / 4) ∧
              (∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → gP.core q.1 = gP.core q.2 →
                manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gP q.1)
                  (annularSphereLocalCoreMap4D gP q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
              (∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → gN.core q.1 = gN.core q.2 →
                manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gN q.1)
                  (annularSphereLocalCoreMap4D gN q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
              (∀ q : SphereS2 × SphereS2, gP.core q.1 = gN.core q.2 →
                manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gP q.1)
                  (annularSphereLocalCoreMap4D gN q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
              (letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gP.core q.1 = gP.core q.2} := hfinPP.fintype
               letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gN.core q.1 = gN.core q.2} := hfinNN.fintype
               letI : Fintype {q : SphereS2 × SphereS2 | gP.core q.1 = gN.core q.2} := hfinPN.fintype
               (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gP.core q.1 = gP.core q.2},
                  manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gP q.1.1)
                    (annularSphereLocalCoreMap4D gP q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
                (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gN.core q.1 = gN.core q.2},
                  manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gN q.1.1)
                    (annularSphereLocalCoreMap4D gN q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
                2 * (∑ q : {q : SphereS2 × SphereS2 | gP.core q.1 = gN.core q.2},
                  manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gP q.1.1)
                    (annularSphereLocalCoreMap4D gN q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0))
            (hmkGP_old k h) (hmkGN_old k h) (hself k h)
        · have heq : k = k₀ := f.injective (by rw [hk₀]; omega); subst k
          exact hEq_cast (Q := fun gP gN =>
            ∃ (hfinPP : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gP.core q.1 = gP.core q.2}.Finite)
              (hfinNN : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gN.core q.1 = gN.core q.2}.Finite)
              (hfinPN : {q : SphereS2 × SphereS2 | gP.core q.1 = gN.core q.2}.Finite),
              (∀ w₁ w₂, w₁ ≠ w₂ → gP.core w₁ = gP.core w₂ → -1 / 4 < w₁.1 2 ∧ -1 / 4 < w₂.1 2) ∧
              (∀ w₁ w₂, w₁ ≠ w₂ → gN.core w₁ = gN.core w₂ → w₁.1 2 < 1 / 4 ∧ w₂.1 2 < 1 / 4) ∧
              (∀ wP wN, gP.core wP = gN.core wN → -1 / 4 < wP.1 2 ∧ wN.1 2 < 1 / 4) ∧
              (∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → gP.core q.1 = gP.core q.2 →
                manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gP q.1)
                  (annularSphereLocalCoreMap4D gP q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
              (∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → gN.core q.1 = gN.core q.2 →
                manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gN q.1)
                  (annularSphereLocalCoreMap4D gN q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
              (∀ q : SphereS2 × SphereS2, gP.core q.1 = gN.core q.2 →
                manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gP q.1)
                  (annularSphereLocalCoreMap4D gN q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
              (letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gP.core q.1 = gP.core q.2} := hfinPP.fintype
               letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gN.core q.1 = gN.core q.2} := hfinNN.fintype
               letI : Fintype {q : SphereS2 × SphereS2 | gP.core q.1 = gN.core q.2} := hfinPN.fintype
               (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gP.core q.1 = gP.core q.2},
                  manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gP q.1.1)
                    (annularSphereLocalCoreMap4D gP q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
                (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gN.core q.1 = gN.core q.2},
                  manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gN q.1.1)
                    (annularSphereLocalCoreMap4D gN q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
                2 * (∑ q : {q : SphereS2 × SphereS2 | gP.core q.1 = gN.core q.2},
                  manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gP q.1.1)
                    (annularSphereLocalCoreMap4D gN q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0))
            (hmkGP_new hk) (hmkGN_new hk) hSelf_g₀
      · intro l k hk
        by_cases h : f k < n
        · exact hEq_cast (Q := fun gP gN =>
            ∃ (hfinP : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gP.core q.2}.Finite)
              (hfinN : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gN.core q.2}.Finite),
              (∀ u w, (discCInf l).core u = gP.core w → -1 / 4 < w.1 2) ∧
              (∀ u w, (discCInf l).core u = gN.core w → w.1 2 < 1 / 4) ∧
              (∀ q : ClosedD2 × SphereS2, (discCInf l).core q.1 = gP.core q.2 →
                manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
                  (annularSphereLocalCoreMap4D gP q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) ∧
              (∀ q : ClosedD2 × SphereS2, (discCInf l).core q.1 = gN.core q.2 →
                manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
                  (annularSphereLocalCoreMap4D gN q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) ∧
              (letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gP.core q.2} := hfinP.fintype
               letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gN.core q.2} := hfinN.fintype
               (∑ q : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gP.core q.2},
                  manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
                    (annularSphereLocalCoreMap4D gP q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) +
                (∑ q : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gN.core q.2},
                  manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
                    (annularSphereLocalCoreMap4D gN q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = 0))
            (hmkGP_old k h) (hmkGN_old k h) (hdisc l k h)
        · have heq : k = k₀ := f.injective (by rw [hk₀]; omega); subst k
          exact hEq_cast (Q := fun gP gN =>
            ∃ (hfinP : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gP.core q.2}.Finite)
              (hfinN : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gN.core q.2}.Finite),
              (∀ u w, (discCInf l).core u = gP.core w → -1 / 4 < w.1 2) ∧
              (∀ u w, (discCInf l).core u = gN.core w → w.1 2 < 1 / 4) ∧
              (∀ q : ClosedD2 × SphereS2, (discCInf l).core q.1 = gP.core q.2 →
                manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
                  (annularSphereLocalCoreMap4D gP q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) ∧
              (∀ q : ClosedD2 × SphereS2, (discCInf l).core q.1 = gN.core q.2 →
                manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
                  (annularSphereLocalCoreMap4D gN q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) ∧
              (letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gP.core q.2} := hfinP.fintype
               letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gN.core q.2} := hfinN.fintype
               (∑ q : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gP.core q.2},
                  manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
                    (annularSphereLocalCoreMap4D gP q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) +
                (∑ q : {q : ClosedD2 × SphereS2 | (discCInf l).core q.1 = gN.core q.2},
                  manifoldTransverseSign4D orient (discCoreMap4D (discCInf l))
                    (annularSphereLocalCoreMap4D gN q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = 0))
            (hmkGP_new hk) (hmkGN_new hk) (hDisc_g₀ l)
      · intro k₁ hk₁ k₂ hk₂ hlt Ts hTs
        have hk₁_lt : f k₁ < n := by omega
        have hTs' : Ts = mkGP k₁ (v₁ k₁ hk₁_lt) (hv₁ k₁ hk₁_lt) ∨ Ts = mkGN k₁ (v₂ k₁ hk₁_lt) (hv₂ k₁ hk₁_lt) := by
          rcases hTs with h | h
          · exact Or.inl (h.trans (hmkGP_old k₁ hk₁_lt))
          · exact Or.inr (h.trans (hmkGN_old k₁ hk₁_lt))
        by_cases h2 : f k₂ < n
        · exact hEq_cast (Q := fun gP gN =>
            ∃ (hfinP : {q : SphereS2 × SphereS2 | Ts.core q.1 = gP.core q.2}.Finite)
              (hfinN : {q : SphereS2 × SphereS2 | Ts.core q.1 = gN.core q.2}.Finite),
              (∀ y x, Ts.core y = gP.core x → -1 / 4 < x.1 2) ∧
              (∀ y x, Ts.core y = gN.core x → x.1 2 < 1 / 4) ∧
              (∀ q : SphereS2 × SphereS2, Ts.core q.1 = gP.core q.2 →
                manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D Ts q.1)
                  (annularSphereLocalCoreMap4D gP q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
              (∀ q : SphereS2 × SphereS2, Ts.core q.1 = gN.core q.2 →
                manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D Ts q.1)
                  (annularSphereLocalCoreMap4D gN q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
              (letI : Fintype {q : SphereS2 × SphereS2 | Ts.core q.1 = gP.core q.2} := hfinP.fintype
               letI : Fintype {q : SphereS2 × SphereS2 | Ts.core q.1 = gN.core q.2} := hfinN.fintype
               (∑ q : {q : SphereS2 × SphereS2 | Ts.core q.1 = gP.core q.2},
                  manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D Ts q.1.1)
                    (annularSphereLocalCoreMap4D gP q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
                (∑ q : {q : SphereS2 × SphereS2 | Ts.core q.1 = gN.core q.2},
                  manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D Ts q.1.1)
                    (annularSphereLocalCoreMap4D gN q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0))
            (hmkGP_old k₂ h2) (hmkGN_old k₂ h2) (hpast k₁ hk₁_lt k₂ h2 hlt Ts hTs')
        · have heq : k₂ = k₀ := f.injective (by rw [hk₀]; omega); subst k₂
          exact hEq_cast (Q := fun gP gN =>
            ∃ (hfinP : {q : SphereS2 × SphereS2 | Ts.core q.1 = gP.core q.2}.Finite)
              (hfinN : {q : SphereS2 × SphereS2 | Ts.core q.1 = gN.core q.2}.Finite),
              (∀ y x, Ts.core y = gP.core x → -1 / 4 < x.1 2) ∧
              (∀ y x, Ts.core y = gN.core x → x.1 2 < 1 / 4) ∧
              (∀ q : SphereS2 × SphereS2, Ts.core q.1 = gP.core q.2 →
                manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D Ts q.1)
                  (annularSphereLocalCoreMap4D gP q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
              (∀ q : SphereS2 × SphereS2, Ts.core q.1 = gN.core q.2 →
                manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D Ts q.1)
                  (annularSphereLocalCoreMap4D gN q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
              (letI : Fintype {q : SphereS2 × SphereS2 | Ts.core q.1 = gP.core q.2} := hfinP.fintype
               letI : Fintype {q : SphereS2 × SphereS2 | Ts.core q.1 = gN.core q.2} := hfinN.fintype
               (∑ q : {q : SphereS2 × SphereS2 | Ts.core q.1 = gP.core q.2},
                  manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D Ts q.1.1)
                    (annularSphereLocalCoreMap4D gP q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
                (∑ q : {q : SphereS2 × SphereS2 | Ts.core q.1 = gN.core q.2},
                  manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D Ts q.1.1)
                    (annularSphereLocalCoreMap4D gN q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0))
            (hmkGP_new hk₂) (hmkGN_new hk₂) (hPast_g₀ k₁ hk₁_lt Ts hTs')
      · intro k₁ hk₁ k₂ hlt Ts hTs
        by_cases h1 : f k₁ < n
        · have hTs' : Ts = mkGP k₁ (v₁ k₁ h1) (hv₁ k₁ h1) ∨ Ts = mkGN k₁ (v₂ k₁ h1) (hv₂ k₁ h1) := by
            rcases hTs with h | h
            · exact Or.inl (h.trans (hmkGP_old k₁ h1))
            · exact Or.inr (h.trans (hmkGN_old k₁ h1))
          exact hfut k₁ h1 k₂ hlt Ts hTs'
        · have heq : k₁ = k₀ := f.injective (by rw [hk₀]; omega); subst k₁
          have hTs' : Ts = gP₀ ∨ Ts = gN₀ := by
            rcases hTs with h | h
            · exact Or.inl (h.trans (hmkGP_new hk₁))
            · exact Or.inr (h.trans (hmkGN_new hk₁))
          exact hFut_g₀ k₂ (hk₀ ▸ hlt) Ts hTs'
    · -- No `k₀` with `f k₀ = n`: trivial lift
      have hlt_of : ∀ k, f k < n + 1 → f k < n := fun k hk => by
        by_contra hnl; exact hex ⟨k, by omega⟩
      refine ⟨⟨⟨fun k hk => v₁ k (hlt_of k hk), fun k hk => v₂ k (hlt_of k hk),
        fun k hk => hv₁ k (hlt_of k hk), fun k hk => hv₂ k (hlt_of k hk),
        fun k hk => hne_v k (hlt_of k hk), fun k hk => hself k (hlt_of k hk),
        fun l k hk => hdisc l k (hlt_of k hk),
        fun k₁ hk₁ k₂ hk₂ => hpast k₁ (hlt_of k₁ hk₁) k₂ (hlt_of k₂ hk₂),
        fun k₁ hk₁ => hfut k₁ (hlt_of k₁ hk₁)⟩, fun _ _ => ⟨rfl, rfl⟩⟩⟩
  let fstep : ∀ (n : ℕ) (st : FState n), { st' : FState (n + 1) //
      ∀ k (hk : f k < n), st'.1 k (Nat.lt_succ_of_lt hk) = st.1 k hk ∧
        st'.2.1 k (Nat.lt_succ_of_lt hk) = st.2.1 k hk } :=
    fun n st => Classical.choice (hfstep n st)
  let fst0 : FState 0 := ⟨fun k hk => absurd hk (Nat.not_lt_zero _),
    fun k hk => absurd hk (Nat.not_lt_zero _),
    fun k hk => absurd hk (Nat.not_lt_zero _),
    fun k hk => absurd hk (Nat.not_lt_zero _),
    fun k hk => absurd hk (Nat.not_lt_zero _),
    fun k hk => absurd hk (Nat.not_lt_zero _),
    fun _ k hk => absurd hk (Nat.not_lt_zero _),
    fun k hk => absurd hk (Nat.not_lt_zero _),
    fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  let fseq : ∀ n : ℕ, FState n := Nat.rec fst0 (fun n s => (fstep n s).1)
  have hfseq_mono : ∀ m n (hmn : m ≤ n) k (hk : f k < m),
      (fseq n).1 k (lt_of_lt_of_le hk hmn) = (fseq m).1 k hk ∧
      (fseq n).2.1 k (lt_of_lt_of_le hk hmn) = (fseq m).2.1 k hk := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _; exact ⟨rfl, rfl⟩
    | @step d hmd ih =>
      intro k hk
      have hs := (fstep d (fseq d)).2 k (lt_of_lt_of_le hk hmd)
      exact ⟨hs.1.trans (ih k hk).1, hs.2.trans (ih k hk).2⟩
  let v₁_fin : Col.χ → Euc 2 := fun k => (fseq (f k + 1)).1 k (Nat.lt_succ_self _)
  let v₂_fin : Col.χ → Euc 2 := fun k => (fseq (f k + 1)).2.1 k (Nat.lt_succ_self _)
  have hv₁_fin : ∀ k, ‖v₁_fin k‖ < ρ_B k / 2 := fun k => (fseq (f k + 1)).2.2.1 k (Nat.lt_succ_self _)
  have hv₂_fin : ∀ k, ‖v₂_fin k‖ < ρ_B k / 2 := fun k => (fseq (f k + 1)).2.2.2.1 k (Nat.lt_succ_self _)
  have hv_ne_fin : ∀ k, v₁_fin k ≠ v₂_fin k := fun k => (fseq (f k + 1)).2.2.2.2.1 k (Nat.lt_succ_self _)
  let gP_fin : Col.χ → AnnularCInfFramedSphere M ∅ := fun k => mkGP k (v₁_fin k) (hv₁_fin k)
  let gN_fin : Col.χ → AnnularCInfFramedSphere M ∅ := fun k => mkGN k (v₂_fin k) (hv₂_fin k)
  -- Helper: pull `fseq N` past-index results back to `gP_fin, gN_fin` for `f k₁ < f k₂`.
  have hordered : ∀ k₁ k₂ : Col.χ, f k₁ < f k₂ →
      ∀ (Ts : AnnularCInfFramedSphere M ∅), (Ts = gP_fin k₁ ∨ Ts = gN_fin k₁) →
        ∃ (hfinP : {q : SphereS2 × SphereS2 | Ts.core q.1 = (gP_fin k₂).core q.2}.Finite)
          (hfinN : {q : SphereS2 × SphereS2 | Ts.core q.1 = (gN_fin k₂).core q.2}.Finite),
          (∀ y x, Ts.core y = (gP_fin k₂).core x → -1 / 4 < x.1 2) ∧
          (∀ y x, Ts.core y = (gN_fin k₂).core x → x.1 2 < 1 / 4) ∧
          (∀ q : SphereS2 × SphereS2, Ts.core q.1 = (gP_fin k₂).core q.2 →
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D Ts q.1)
              (annularSphereLocalCoreMap4D (gP_fin k₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
          (∀ q : SphereS2 × SphereS2, Ts.core q.1 = (gN_fin k₂).core q.2 →
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D Ts q.1)
              (annularSphereLocalCoreMap4D (gN_fin k₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
          (letI : Fintype {q : SphereS2 × SphereS2 | Ts.core q.1 = (gP_fin k₂).core q.2} := hfinP.fintype
           letI : Fintype {q : SphereS2 × SphereS2 | Ts.core q.1 = (gN_fin k₂).core q.2} := hfinN.fintype
           (∑ q : {q : SphereS2 × SphereS2 | Ts.core q.1 = (gP_fin k₂).core q.2},
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D Ts q.1.1)
                (annularSphereLocalCoreMap4D (gP_fin k₂) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
            (∑ q : {q : SphereS2 × SphereS2 | Ts.core q.1 = (gN_fin k₂).core q.2},
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D Ts q.1.1)
                (annularSphereLocalCoreMap4D (gN_fin k₂) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0) := by
    intro k₁ k₂ hlt Ts hTs
    let N := f k₂ + 1
    have hm1 := hfseq_mono (f k₁ + 1) N (by omega) k₁ (Nat.lt_succ_self _)
    have h1P : mkGP k₁ ((fseq N).1 k₁ (by omega)) ((fseq N).2.2.1 k₁ (by omega)) = gP_fin k₁ := by
      simp only [mkGP, gP_fin, v₁_fin, hm1.1]
    have h1N : mkGN k₁ ((fseq N).2.1 k₁ (by omega)) ((fseq N).2.2.2.1 k₁ (by omega)) = gN_fin k₁ := by
      simp only [mkGN, gN_fin, v₂_fin, hm1.2]
    have hTs' : Ts = mkGP k₁ ((fseq N).1 k₁ (by omega)) ((fseq N).2.2.1 k₁ (by omega)) ∨
        Ts = mkGN k₁ ((fseq N).2.1 k₁ (by omega)) ((fseq N).2.2.2.1 k₁ (by omega)) := by
      rw [h1P, h1N]; exact hTs
    exact (fseq N).2.2.2.2.2.2.2.1 k₁ (by omega) k₂ (Nat.lt_succ_self _) hlt Ts hTs'
  -- Symmetry-independent cross-index zone helper from `B'`
  have hzone_gP_any : ∀ k₁ k₂ : Col.χ, k₁ ≠ k₂ → ∀ (y : M), y ∈ Set.range (G₄ k₁).framing →
      ∀ w : SphereS2, y = (gP_fin k₂).core w → -1 / 4 < w.1 2 := fun k₁ k₂ hne y hy w hEq => by
    have hpos := hcross_pos_of_B' k₁ k₂ hne y hy (v₁_fin k₂) ((hv₁_fin k₂).trans (by linarith [hρB_pos k₂]))
      (r_ref k₂) (hr_ref_pos k₂) (by dsimp [r_ref]; linarith [hv₁_fin k₂, hρB_le k₂]) w hEq
    linarith
  have hzone_gN_any : ∀ k₁ k₂ : Col.χ, k₁ ≠ k₂ → ∀ (y : M), y ∈ Set.range (G₄ k₁).framing →
      ∀ w : SphereS2, y = (gN_fin k₂).core w → w.1 2 < 1 / 4 := fun k₁ k₂ hne y hy w hEq => by
    have hEq' : y = ((G₄ k₂).shiftFrame (v₂_fin k₂) (r_ref k₂) (hr_ref_pos k₂)
        (by dsimp [r_ref]; linarith [hv₂_fin k₂, hρB_le k₂])).core (reflectZSphereS2 w) := by
      rw [hEq]; exact AnnularCInfFramedSphere.reverseOrientZ4D_core _ w
    have hpos := hcross_pos_of_B' k₁ k₂ hne y hy (v₂_fin k₂) ((hv₂_fin k₂).trans (by linarith [hρB_pos k₂]))
      (r_ref k₂) (hr_ref_pos k₂) (by dsimp [r_ref]; linarith [hv₂_fin k₂, hρB_le k₂]) (reflectZSphereS2 w) hEq'
    change 0 < -w.1 2 at hpos; linarith
  have hgP_range (k : Col.χ) : Set.range (gP_fin k).core ⊆ Set.range (G₄ k).framing :=
    (gP_fin k).range_core_subset.trans
      ((G₄ k).shiftFrame_range_subset (v₁_fin k) (r_ref k) (hr_ref_pos k) (by dsimp [r_ref]; linarith [hv₁_fin k, hρB_le k]))
  have hgN_range (k : Col.χ) : Set.range (gN_fin k).core ⊆ Set.range (G₄ k).framing :=
    (gN_fin k).range_core_subset.trans (by
      rw [AnnularCInfFramedSphere.reverseOrientZ4D_range_framing]
      exact (G₄ k).shiftFrame_range_subset (v₂_fin k) (r_ref k) (hr_ref_pos k) (by dsimp [r_ref]; linarith [hv₂_fin k, hρB_le k]))
  -- Extract all cross-index finiteness, transversality, and 4-term cancellation for ANY `k₁ ≠ k₂`!
  have hcross_all : ∀ k₁ k₂ : Col.χ, k₁ ≠ k₂ →
      ∃ (hPP : {q : SphereS2 × SphereS2 | (gP_fin k₁).core q.1 = (gP_fin k₂).core q.2}.Finite)
        (hPN : {q : SphereS2 × SphereS2 | (gP_fin k₁).core q.1 = (gN_fin k₂).core q.2}.Finite)
        (hNP : {q : SphereS2 × SphereS2 | (gN_fin k₁).core q.1 = (gP_fin k₂).core q.2}.Finite)
        (hNN : {q : SphereS2 × SphereS2 | (gN_fin k₁).core q.1 = (gN_fin k₂).core q.2}.Finite),
        (∀ q : SphereS2 × SphereS2, (gP_fin k₁).core q.1 = (gP_fin k₂).core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP_fin k₁) q.1)
            (annularSphereLocalCoreMap4D (gP_fin k₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (∀ q : SphereS2 × SphereS2, (gP_fin k₁).core q.1 = (gN_fin k₂).core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP_fin k₁) q.1)
            (annularSphereLocalCoreMap4D (gN_fin k₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (∀ q : SphereS2 × SphereS2, (gN_fin k₁).core q.1 = (gP_fin k₂).core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gN_fin k₁) q.1)
            (annularSphereLocalCoreMap4D (gP_fin k₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (∀ q : SphereS2 × SphereS2, (gN_fin k₁).core q.1 = (gN_fin k₂).core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gN_fin k₁) q.1)
            (annularSphereLocalCoreMap4D (gN_fin k₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (letI : Fintype {q : SphereS2 × SphereS2 | (gP_fin k₁).core q.1 = (gP_fin k₂).core q.2} := hPP.fintype
         letI : Fintype {q : SphereS2 × SphereS2 | (gP_fin k₁).core q.1 = (gN_fin k₂).core q.2} := hPN.fintype
         letI : Fintype {q : SphereS2 × SphereS2 | (gN_fin k₁).core q.1 = (gP_fin k₂).core q.2} := hNP.fintype
         letI : Fintype {q : SphereS2 × SphereS2 | (gN_fin k₁).core q.1 = (gN_fin k₂).core q.2} := hNN.fintype
         ((∑ q : {q : SphereS2 × SphereS2 | (gP_fin k₁).core q.1 = (gP_fin k₂).core q.2},
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP_fin k₁) q.1.1)
              (annularSphereLocalCoreMap4D (gP_fin k₂) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
          (∑ q : {q : SphereS2 × SphereS2 | (gN_fin k₁).core q.1 = (gP_fin k₂).core q.2},
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gN_fin k₁) q.1.1)
              (annularSphereLocalCoreMap4D (gP_fin k₂) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2))) +
         ((∑ q : {q : SphereS2 × SphereS2 | (gP_fin k₁).core q.1 = (gN_fin k₂).core q.2},
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gP_fin k₁) q.1.1)
              (annularSphereLocalCoreMap4D (gN_fin k₂) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
          (∑ q : {q : SphereS2 × SphereS2 | (gN_fin k₁).core q.1 = (gN_fin k₂).core q.2},
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (gN_fin k₁) q.1.1)
              (annularSphereLocalCoreMap4D (gN_fin k₂) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2))) = 0) := by
    intro k₁ k₂ hne
    rcases lt_or_gt_of_ne (fun h => hne (f.injective h)) with hlt | hgt
    · obtain ⟨hPP, hPN, _, _, htrPP, htrPN, hsumP⟩ := hordered k₁ k₂ hlt (gP_fin k₁) (Or.inl rfl)
      obtain ⟨hNP, hNN, _, _, htrNP, htrNN, hsumN⟩ := hordered k₁ k₂ hlt (gN_fin k₁) (Or.inr rfl)
      refine ⟨hPP, hPN, hNP, hNN, htrPP, htrPN, htrNP, htrNN, ?_⟩
      linarith
    · obtain ⟨hPP', hPN', _, _, htrPP', htrPN', hsumP'⟩ := hordered k₂ k₁ hgt (gP_fin k₂) (Or.inl rfl)
      obtain ⟨hNP', hNN', _, _, htrNP', htrNN', hsumN'⟩ := hordered k₂ k₁ hgt (gN_fin k₂) (Or.inr rfl)
      have hPP : {q : SphereS2 × SphereS2 | (gP_fin k₁).core q.1 = (gP_fin k₂).core q.2}.Finite :=
        (hPP'.image (fun q => (q.2, q.1))).subset fun q hq => ⟨(q.2, q.1), hq.symm, rfl⟩
      have hPN : {q : SphereS2 × SphereS2 | (gP_fin k₁).core q.1 = (gN_fin k₂).core q.2}.Finite :=
        (hNP'.image (fun q => (q.2, q.1))).subset fun q hq => ⟨(q.2, q.1), hq.symm, rfl⟩
      have hNP : {q : SphereS2 × SphereS2 | (gN_fin k₁).core q.1 = (gP_fin k₂).core q.2}.Finite :=
        (hPN'.image (fun q => (q.2, q.1))).subset fun q hq => ⟨(q.2, q.1), hq.symm, rfl⟩
      have hNN : {q : SphereS2 × SphereS2 | (gN_fin k₁).core q.1 = (gN_fin k₂).core q.2}.Finite :=
        (hNN'.image (fun q => (q.2, q.1))).subset fun q hq => ⟨(q.2, q.1), hq.symm, rfl⟩
      refine ⟨hPP, hPN, hNP, hNN,
        fun q hq => by rw [manifoldTransverseSign4D_swap_s3b orient (by rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hq.symm)]; exact htrPP' (q.2, q.1) hq.symm,
        fun q hq => by rw [manifoldTransverseSign4D_swap_s3b orient (by rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hq.symm)]; exact htrNP' (q.2, q.1) hq.symm,
        fun q hq => by rw [manifoldTransverseSign4D_swap_s3b orient (by rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hq.symm)]; exact htrPN' (q.2, q.1) hq.symm,
        fun q hq => by rw [manifoldTransverseSign4D_swap_s3b orient (by rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hq.symm)]; exact htrNN' (q.2, q.1) hq.symm,
        ?_⟩
      have s1 := sum_swap_annular_Swarm orient (gP_fin k₁) (gP_fin k₂) hPP hPP'
      have s2 := sum_swap_annular_Swarm orient (gN_fin k₁) (gP_fin k₂) hNP hPN'
      have s3 := sum_swap_annular_Swarm orient (gP_fin k₁) (gN_fin k₂) hPN hNP'
      have s4 := sum_swap_annular_Swarm orient (gN_fin k₁) (gN_fin k₂) hNN hNN'
      rw [s1, s2, s3, s4, hsumP', hsumN', add_zero]
  -- Assemble the final `Step3GenericPairedPartners_Swarm`!
  refine ⟨{
    G₀ := G₄
    v₁ := v₁_fin
    v₂ := v₂_fin
    ρ_pole := ρ_B
    hρ_pos := hρB_pos
    hρ_le := hρB_le
    hv₁_lt := hv₁_fin
    hv₂_lt := hv₂_fin
    hv_ne := hv_ne_fin
    gP₀ := gP_fin
    gN₀ := gN_fin
    hgP₀_def := fun _ => rfl
    hgN₀_def := fun _ => rfl
    hG₀_bij := hG₄_bij
    hG₀_lf := hW0_lf.subset fun k x hx => subset_closure (hG₄_sub k hx).1.1
    hG₀_disj_Ocol := fun k => Set.disjoint_left.mpr fun _ hx => (hG₄_sub k hx).1.2
    hG₀_frameSign := hG₄_fsign
    hG₀_pole_unique := hG₄_uniq
    hG₀_pole_avoid_other := hG₄_other
    hG₀_pole_hits_inj := hG₄_inj
    hG₀_pole_hits_disj := fun k₁ k₂ hne v₁' v₂' hv₁' hv₂' hEq => by
      have h1 : (G₄ k₁).framing (southPoleS2, v₁') ∈ B' k₁ := hG₄_B' k₁ southPoleS2 v₁' (by norm_num [southPoleS2]) hv₁'
      have h2 : (G₄ k₂).framing (southPoleS2, v₂') ∈ B' k₂ := hG₄_B' k₂ southPoleS2 v₂' (by norm_num [southPoleS2]) hv₂'
      exact Set.disjoint_left.mp (hB'_pw hne) (subset_closure h1) (hEq ▸ subset_closure h2)
    hG₀_shift_hit_sign := hG₄_shift
    hself_PP_fin := fun k => ((fseq (f k + 1)).2.2.2.2.2.1 k (Nat.lt_succ_self _)).choose
    hself_NN_fin := fun k => ((fseq (f k + 1)).2.2.2.2.2.1 k (Nat.lt_succ_self _)).choose_spec.choose
    hself_PN_fin := fun k => ((fseq (f k + 1)).2.2.2.2.2.1 k (Nat.lt_succ_self _)).choose_spec.choose_spec.choose
    hself_PP_zone := fun k => ((fseq (f k + 1)).2.2.2.2.2.1 k (Nat.lt_succ_self _)).choose_spec.choose_spec.choose_spec.1
    hself_NN_zone := fun k => ((fseq (f k + 1)).2.2.2.2.2.1 k (Nat.lt_succ_self _)).choose_spec.choose_spec.choose_spec.2.1
    hself_PN_zone := fun k => ((fseq (f k + 1)).2.2.2.2.2.1 k (Nat.lt_succ_self _)).choose_spec.choose_spec.choose_spec.2.2.1
    hself_PP_tr := fun k => ((fseq (f k + 1)).2.2.2.2.2.1 k (Nat.lt_succ_self _)).choose_spec.choose_spec.choose_spec.2.2.2.1
    hself_NN_tr := fun k => ((fseq (f k + 1)).2.2.2.2.2.1 k (Nat.lt_succ_self _)).choose_spec.choose_spec.choose_spec.2.2.2.2.1
    hself_PN_tr := fun k => ((fseq (f k + 1)).2.2.2.2.2.1 k (Nat.lt_succ_self _)).choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
    hself_cancel := fun k => ((fseq (f k + 1)).2.2.2.2.2.1 k (Nat.lt_succ_self _)).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2
    hdisc_P_fin := fun l k => ((fseq (f k + 1)).2.2.2.2.2.2.1 l k (Nat.lt_succ_self _)).choose
    hdisc_N_fin := fun l k => ((fseq (f k + 1)).2.2.2.2.2.2.1 l k (Nat.lt_succ_self _)).choose_spec.choose
    hdisc_P_zone := fun l k => ((fseq (f k + 1)).2.2.2.2.2.2.1 l k (Nat.lt_succ_self _)).choose_spec.choose_spec.1
    hdisc_N_zone := fun l k => ((fseq (f k + 1)).2.2.2.2.2.2.1 l k (Nat.lt_succ_self _)).choose_spec.choose_spec.2.1
    hdisc_P_tr := fun l k => ((fseq (f k + 1)).2.2.2.2.2.2.1 l k (Nat.lt_succ_self _)).choose_spec.choose_spec.2.2.1
    hdisc_N_tr := fun l k => ((fseq (f k + 1)).2.2.2.2.2.2.1 l k (Nat.lt_succ_self _)).choose_spec.choose_spec.2.2.2.1
    hdisc_cancel := fun l k => ((fseq (f k + 1)).2.2.2.2.2.2.1 l k (Nat.lt_succ_self _)).choose_spec.choose_spec.2.2.2.2
    hcross_PP_fin := fun k₁ k₂ hne => (hcross_all k₁ k₂ hne).choose
    hcross_PN_fin := fun k₁ k₂ hne => (hcross_all k₁ k₂ hne).choose_spec.choose
    hcross_NP_fin := fun k₁ k₂ hne => (hcross_all k₁ k₂ hne).choose_spec.choose_spec.choose
    hcross_NN_fin := fun k₁ k₂ hne => (hcross_all k₁ k₂ hne).choose_spec.choose_spec.choose_spec.choose
    hcross_PP_zone := fun k₁ k₂ hne w₁ w₂ hEq =>
      ⟨hzone_gP_any k₂ k₁ hne.symm _ (hgP_range k₂ ⟨w₂, rfl⟩) w₁ hEq.symm,
       hzone_gP_any k₁ k₂ hne _ (hgP_range k₁ ⟨w₁, rfl⟩) w₂ hEq⟩
    hcross_PN_zone := fun k₁ k₂ hne w₁ w₂ hEq =>
      ⟨hzone_gP_any k₂ k₁ hne.symm _ (hgN_range k₂ ⟨w₂, rfl⟩) w₁ hEq.symm,
       hzone_gN_any k₁ k₂ hne _ (hgP_range k₁ ⟨w₁, rfl⟩) w₂ hEq⟩
    hcross_NP_zone := fun k₁ k₂ hne w₁ w₂ hEq =>
      ⟨hzone_gN_any k₂ k₁ hne.symm _ (hgP_range k₂ ⟨w₂, rfl⟩) w₁ hEq.symm,
       hzone_gP_any k₁ k₂ hne _ (hgN_range k₁ ⟨w₁, rfl⟩) w₂ hEq⟩
    hcross_NN_zone := fun k₁ k₂ hne w₁ w₂ hEq =>
      ⟨hzone_gN_any k₂ k₁ hne.symm _ (hgN_range k₂ ⟨w₂, rfl⟩) w₁ hEq.symm,
       hzone_gN_any k₁ k₂ hne _ (hgN_range k₁ ⟨w₁, rfl⟩) w₂ hEq⟩
    hcross_PP_tr := fun k₁ k₂ hne => (hcross_all k₁ k₂ hne).choose_spec.choose_spec.choose_spec.choose_spec.1
    hcross_PN_tr := fun k₁ k₂ hne => (hcross_all k₁ k₂ hne).choose_spec.choose_spec.choose_spec.choose_spec.2.1
    hcross_NP_tr := fun k₁ k₂ hne => (hcross_all k₁ k₂ hne).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
    hcross_NN_tr := fun k₁ k₂ hne => (hcross_all k₁ k₂ hne).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
    hcross_cancel := fun k₁ k₂ hne => (hcross_all k₁ k₂ hne).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2
  }⟩

end GenericPairedPartners

#print axioms exists_step3_genericPairedPartners_Swarm

end Poincare4DModern.Outer
