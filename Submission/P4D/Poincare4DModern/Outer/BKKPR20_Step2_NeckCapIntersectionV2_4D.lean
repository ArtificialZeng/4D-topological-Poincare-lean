import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_FramedNeckSlidePart2_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Signed cap intersection formula in the neck-slide geometry
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold InnerProductSpace
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

section Part4SingleAnnularHandleSlide


lemma step2DetNonzero {L : Euc 2 →L[ℝ] Euc 2} (h : Function.Bijective L) :
    LinearMap.det L.toLinearMap ≠ 0 := by
  let e := LinearEquiv.ofBijective L.toLinearMap h
  intro hz
  have he : e.symm.toLinearMap.comp L.toLinearMap = LinearMap.id :=
    LinearMap.ext fun x => e.symm_apply_apply x
  have hh := congrArg LinearMap.det he
  rw [LinearMap.det_comp, LinearMap.det_id, hz, mul_zero] at hh
  norm_num at hh

lemma step2ContDiffSphereLocalParam (θ : SphereS2) :
    ContDiff ℝ ∞ (sphereLocalParam4D θ) := by
  unfold sphereLocalParam4D
  split_ifs
  · exact contDiff_sphereS2HemispherePlus
  · unfold sphereS2HemisphereMinusOriented
    refine contDiff_sphereS2HemisphereMinus.comp ?_
    have hpi : ContDiff ℝ ∞ (fun u : Euc 2 => fun i : Fin 2 => ![u 0, -u 1] i) := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

lemma step2TransverseSignCompNonzero
    {f₁ f₂ : Euc 2 → Euc4} {T : Euc 2 → Euc 2} {x₁ x₂ : Euc 2}
    (hf₂ : DifferentiableAt ℝ f₂ (T x₂)) (hT : DifferentiableAt ℝ T x₂)
    (hdetT : LinearMap.det (fderiv ℝ T x₂).toLinearMap ≠ 0) :
    transverseSign (show 2 + 2 = 4 by norm_num) f₁ (f₂ ∘ T) x₁ x₂ =
      (if 0 < LinearMap.det (fderiv ℝ T x₂).toLinearMap then (1 : ℤ) else -1) *
        transverseSign (show 2 + 2 = 4 by norm_num) f₁ f₂ x₁ (T x₂) := by
  rw [transverseSign_comp_diffeo_right_a5d hf₂ hT]
  by_cases h : 0 < LinearMap.det (fderiv ℝ T x₂).toLinearMap
  · simp [h]
  · have hn : LinearMap.det (fderiv ℝ T x₂).toLinearMap < 0 :=
      lt_of_le_of_ne (le_of_not_gt h) hdetT
    simp [h, hn]


set_option maxHeartbeats 1200000 in
/-- **Exact Cap-Sum Algebraic Intersection Formula (`annularSphereAlgInter_single_slide_cap_v2_4d`)**:
Computes transversality and exact `annularSphereAlgInter` of `T` against the slid sphere `att_a'`
from: (i) local identity at all original intersections of `T` with `att_a`, (ii) exact cap parametrization
`att_a' ∘ h_cap = g_shift ∘ capRayMap` on `Metric.ball 0 (3 / 256)` with sign `pos : Bool`, and
(iii) zero intersections outside those two disjoint sets! -/
lemma annularSphereAlgInter_single_slide_cap_v2_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    (T att_a g_shift att_a' : AnnularCInfFramedSphere M ∅)
    (hg_inj : Function.Injective g_shift.core)
    (pos : Bool) (θ_min : SphereS2) (h_cap : Euc 2 → Euc 2)
    (hcap_cd : ContDiffOn ℝ ∞ h_cap (Metric.ball 0 (3 / 256)))
    (hcap_bij : ∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256), Function.Bijective (fderiv ℝ h_cap u))
    (hcap_det0 :
      let sp : SphereS2 := ⟨WithLp.toLp 2 ![0, 0, -1], by
        change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_three]⟩
      0 < LinearMap.det (fderiv ℝ (fun v => sphereLocalInv4D sp (capRayMap v)) 0).toLinearMap *
          LinearMap.det (fderiv ℝ h_cap 0).toLinearMap ↔ pos = true)
    (hcap_eq : ∀ u (hu : u ∈ Metric.ball (0 : Euc 2) (3 / 256)),
      att_a'.core ⟨sphereLocalParam4D θ_min (h_cap u), sphereLocalParam4D_mem_sphere θ_min (h_cap u)⟩ =
        g_shift.core ⟨capRayMap u, capRayMap_mem_sphere (by
          rw [Metric.mem_ball, dist_zero_right] at hu
          have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg u])⟩)
    (hfin_a : {p : SphereS2 × SphereS2 | T.core p.1 = att_a.core p.2}.Finite)
    (htr_a : ∀ x y : SphereS2, T.core x = att_a.core y →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D T x) (annularLocalCoreMap4D att_a y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0)
    (hfin_g : {p : SphereS2 × SphereS2 | T.core p.1 = g_shift.core p.2}.Finite)
    (htr_g : ∀ x y : SphereS2, T.core x = g_shift.core y →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D T x) (annularLocalCoreMap4D g_shift y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0)
    (hsouth_g : ∀ x w : SphereS2, T.core x = g_shift.core w → w.1 2 < -(3 / 4 : ℝ))
    (horig_loc : ∀ x θ : SphereS2, T.core x = att_a.core θ →
      (∃ V_θ : Set SphereS2, IsOpen V_θ ∧ θ ∈ V_θ ∧ ∀ θ' ∈ V_θ, att_a'.core θ' = att_a.core θ') ∧
      ∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256), θ.1 ≠ sphereLocalParam4D θ_min (h_cap u))
    (hpart : ∀ x θ : SphereS2, T.core x = att_a'.core θ →
      (T.core x = att_a.core θ ∧ ∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256), θ.1 ≠ sphereLocalParam4D θ_min (h_cap u)) ∨
      (∃ u ∈ Metric.ball (0 : Euc 2) (3 / 256), θ.1 = sphereLocalParam4D θ_min (h_cap u))) :
    ∃ hfin' : {p : SphereS2 × SphereS2 | T.core p.1 = att_a'.core p.2}.Finite,
      (∀ x y : SphereS2, T.core x = att_a'.core y →
        manifoldTransverseSign4D orient (annularLocalCoreMap4D T x) (annularLocalCoreMap4D att_a' y)
          (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) ∧
      annularSphereAlgInter orient T att_a' hfin' =
        annularSphereAlgInter orient T att_a hfin_a +
          (if pos then (1 : ℤ) else -1) * annularSphereAlgInter orient T g_shift hfin_g := by
  classical
  let sp : SphereS2 := ⟨WithLp.toLp 2 ![0, 0, -1], by
    change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]⟩
  let σ : Euc 2 → Euc 2 := fun v => sphereLocalInv4D sp (capRayMap v)
  have hσ_props := capRayMap_coord_smooth_and_bijective
  -- Step 1: Constant sign of `det(Dσ(u)) * det(Dh_cap(u))` across `Metric.ball 0 (3 / 256)`!
  have hsign_u : ∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256),
      (0 < LinearMap.det (fderiv ℝ σ u).toLinearMap * LinearMap.det (fderiv ℝ h_cap u).toLinearMap ↔ pos = true) ∧
      LinearMap.det (fderiv ℝ σ u).toLinearMap ≠ 0 ∧
      LinearMap.det (fderiv ℝ h_cap u).toLinearMap ≠ 0 := fun u hu => by
    have hσ_eq := det_const_sign_on_ball_2d (R := 3 / 256) (by norm_num) hσ_props.1 (fun v hv => step2DetNonzero (hσ_props.2 v hv)) u hu
    have hh_eq := det_const_sign_on_ball_2d (R := 3 / 256) (by norm_num) hcap_cd (fun v hv => step2DetNonzero (hcap_bij v hv)) u hu
    have hσ_ne : LinearMap.det (fderiv ℝ σ u).toLinearMap ≠ 0 := step2DetNonzero (hσ_props.2 u hu)
    have hh_ne : LinearMap.det (fderiv ℝ h_cap u).toLinearMap ≠ 0 := step2DetNonzero (hcap_bij u hu)
    have hσ0_ne : LinearMap.det (fderiv ℝ σ 0).toLinearMap ≠ 0 :=
      step2DetNonzero (hσ_props.2 0 (Metric.mem_ball_self (by norm_num)))
    have hh0_ne : LinearMap.det (fderiv ℝ h_cap 0).toLinearMap ≠ 0 :=
      step2DetNonzero (hcap_bij 0 (Metric.mem_ball_self (by norm_num)))
    refine ⟨?_, hσ_ne, hh_ne⟩
    have hdet0 : (0 < LinearMap.det (fderiv ℝ σ 0).toLinearMap * LinearMap.det (fderiv ℝ h_cap 0).toLinearMap ↔ pos = true) := hcap_det0
    rw [← hdet0]
    have hmul_pos_iff : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → (0 < a * b ↔ (0 < a ↔ 0 < b)) := fun a b ha hb => by
      rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
      · exact ⟨fun _ => ⟨fun h => absurd h (not_lt.mpr ha'.le), fun h => absurd h (not_lt.mpr hb'.le)⟩,
          fun _ => mul_pos_of_neg_of_neg ha' hb'⟩
      · exact ⟨fun h => absurd h (not_lt.mpr (mul_neg_of_neg_of_pos ha' hb').le),
          fun h => absurd (h.mpr hb') (not_lt.mpr ha'.le)⟩
      · exact ⟨fun h => absurd h (not_lt.mpr (mul_neg_of_pos_of_neg ha' hb').le),
          fun h => absurd (h.mp ha') (not_lt.mpr hb'.le)⟩
      · exact ⟨fun _ => ⟨fun _ => hb', fun _ => ha'⟩, fun _ => mul_pos ha' hb'⟩
    rw [hmul_pos_iff _ _ hσ_ne hh_ne, hmul_pos_iff _ _ hσ0_ne hh0_ne, hσ_eq, hh_eq]
  -- Step 2: Sign equality at original hits `(x, θ)` and at cap hits `(x, θ_u)`!
  have hsgn_orig : ∀ x θ : SphereS2, T.core x = att_a.core θ →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D T x) (annularLocalCoreMap4D att_a' θ)
        (sphereLocalCoord4D x) (sphereLocalCoord4D θ) =
      manifoldTransverseSign4D orient (annularLocalCoreMap4D T x) (annularLocalCoreMap4D att_a θ)
        (sphereLocalCoord4D x) (sphereLocalCoord4D θ) := fun x θ hEq => by
    obtain ⟨⟨V_θ, hV_op, hθ_V, hV_eq⟩, _⟩ := horig_loc x θ hEq
    have hparam_cont : Continuous (fun v : Euc 2 => (⟨sphereLocalParam4D θ v, sphereLocalParam4D_mem_sphere θ v⟩ : SphereS2)) :=
      Continuous.subtype_mk (step2ContDiffSphereLocalParam θ).continuous (fun v => sphereLocalParam4D_mem_sphere θ v)
    have hnhds : (fun v : Euc 2 => (⟨sphereLocalParam4D θ v, sphereLocalParam4D_mem_sphere θ v⟩ : SphereS2)) ⁻¹' V_θ ∈
        𝓝 (sphereLocalCoord4D θ) :=
      (hV_op.preimage hparam_cont).mem_nhds (by
        show (⟨sphereLocalParam4D θ (sphereLocalCoord4D θ), sphereLocalParam4D_mem_sphere θ _⟩ : SphereS2) ∈ V_θ
        have : (⟨sphereLocalParam4D θ (sphereLocalCoord4D θ), sphereLocalParam4D_mem_sphere θ _⟩ : SphereS2) = θ :=
          Subtype.ext (sphereLocalParam4D_apply_coord θ)
        rwa [this])
    have hev : annularLocalCoreMap4D att_a' θ =ᶠ[𝓝 (sphereLocalCoord4D θ)] annularLocalCoreMap4D att_a θ := by
      filter_upwards [hnhds] with v hv
      change att_a'.extMap (sphereLocalParam4D θ v, 0) = att_a.extMap (sphereLocalParam4D θ v, 0)
      rw [att_a'.extMap_eq ⟨sphereLocalParam4D θ v, sphereLocalParam4D_mem_sphere θ v⟩ ⟨0, mem_closedBall_self zero_le_one⟩,
          att_a.extMap_eq ⟨sphereLocalParam4D θ v, sphereLocalParam4D_mem_sphere θ v⟩ ⟨0, mem_closedBall_self zero_le_one⟩]
      exact hV_eq _ hv
    unfold manifoldTransverseSign4D transverseSign transverseDiffMap
    congr 1; dsimp only
    rw [(hev.fun_comp (chartAt Euc4 (annularLocalCoreMap4D T x (sphereLocalCoord4D x)))).fderiv_eq]
  have hsgn_cap : ∀ (x : SphereS2) (u : Euc 2) (hu : u ∈ Metric.ball (0 : Euc 2) (3 / 256)),
      let θ_u : SphereS2 := ⟨sphereLocalParam4D θ_min (h_cap u), sphereLocalParam4D_mem_sphere θ_min (h_cap u)⟩
      let w_u : SphereS2 := ⟨capRayMap u, capRayMap_mem_sphere (by
        rw [Metric.mem_ball, dist_zero_right] at hu
        have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg u])⟩
      T.core x = g_shift.core w_u →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D T x) (annularLocalCoreMap4D att_a' θ_u)
        (sphereLocalCoord4D x) (sphereLocalCoord4D θ_u) =
      (if pos then (1 : ℤ) else -1) *
        manifoldTransverseSign4D orient (annularLocalCoreMap4D T x) (annularLocalCoreMap4D g_shift w_u)
          (sphereLocalCoord4D x) (sphereLocalCoord4D w_u) := by
    intro x u hu
    let θ_u : SphereS2 := ⟨sphereLocalParam4D θ_min (h_cap u), sphereLocalParam4D_mem_sphere θ_min (h_cap u)⟩
    let w_u : SphereS2 := ⟨capRayMap u, capRayMap_mem_sphere (by
      rw [Metric.mem_ball, dist_zero_right] at hu
      have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg u])⟩
    change T.core x = g_shift.core w_u → _
    intro hEq
    have hsp_lt : w_u.1 2 < 1 / 2 := capRayMap_z_lt_half hu
    have hparam_g : sphereLocalParam4D sp (σ u) = w_u.1 :=
      sphereLocalParam4D_sphereLocalInv4D sp w_u.2 (by
        have hsp2 : ¬(0 ≤ sp.1 2) := by simp [sp]
        rw [if_neg hsp2]; change 1 - w_u.1 2 ≠ 0; linarith)
    have hinv_a := manifoldTransverseSign4D_annular_invariant_right orient att_a'
      (α := annularLocalCoreMap4D T x) (a := sphereLocalCoord4D x) (y₀ := θ_min) (y := θ_u) (u := h_cap u) rfl
    have hinv_g := manifoldTransverseSign4D_annular_invariant_right orient g_shift
      (α := annularLocalCoreMap4D T x) (a := sphereLocalCoord4D x) (y₀ := sp) (y := w_u) (u := σ u) hparam_g
    change manifoldTransverseSign4D orient (annularLocalCoreMap4D T x) (annularSphereLocalCoreMap4D att_a' θ_u)
        (sphereLocalCoord4D x) (sphereLocalCoord4D θ_u) =
      (if pos then (1 : ℤ) else -1) *
        manifoldTransverseSign4D orient (annularLocalCoreMap4D T x) (annularSphereLocalCoreMap4D g_shift w_u)
          (sphereLocalCoord4D x) (sphereLocalCoord4D w_u)
    rw [← hinv_a, ← hinv_g]
    unfold manifoldTransverseSign4D; dsimp only
    rw [← mul_assoc, mul_comm (if pos then (1 : ℤ) else -1) _, mul_assoc]
    congr 1
    let e := chartAt Euc4 (annularLocalCoreMap4D T x (sphereLocalCoord4D x))
    let f₁ : Euc 2 → Euc4 := e ∘ annularLocalCoreMap4D T x
    let f_a : Euc 2 → Euc4 := e ∘ annularSphereLocalCoreMap4D att_a' θ_min
    let f_g : Euc 2 → Euc4 := e ∘ annularSphereLocalCoreMap4D g_shift sp
    have hev : (f_a ∘ h_cap) =ᶠ[𝓝 u] (f_g ∘ σ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu] with v hv
      change e (att_a'.extMap (sphereLocalParam4D θ_min (h_cap v), 0)) =
        e (g_shift.extMap (sphereLocalParam4D sp (σ v), 0))
      have hvw : capRayMap v ∈ SphereS2 := capRayMap_mem_sphere (by
        rw [Metric.mem_ball, dist_zero_right] at hv
        have hsq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg v])
      have hpg : sphereLocalParam4D sp (σ v) = capRayMap v :=
        sphereLocalParam4D_sphereLocalInv4D sp hvw (by
          have hsp2 : ¬(0 ≤ sp.1 2) := by simp [sp]
          rw [if_neg hsp2]; linarith [capRayMap_z_lt_half hv])
      rw [hpg, att_a'.extMap_eq ⟨sphereLocalParam4D θ_min (h_cap v), sphereLocalParam4D_mem_sphere θ_min _⟩ ⟨0, mem_closedBall_self zero_le_one⟩,
          g_shift.extMap_eq ⟨capRayMap v, hvw⟩ ⟨0, mem_closedBall_self zero_le_one⟩]
      exact congrArg e (hcap_eq v hv)
    have hpt_T : annularLocalCoreMap4D T x (sphereLocalCoord4D x) = T.core x := by
      change T.extMap (sphereLocalParam4D x (sphereLocalCoord4D x), 0) = T.core x
      rw [sphereLocalParam4D_apply_coord]; exact T.extMap_eq x ⟨0, mem_closedBall_self zero_le_one⟩
    have hfa_diff : DifferentiableAt ℝ f_a (h_cap u) := by
      have hsrc : annularSphereLocalCoreMap4D att_a' θ_min (h_cap u) ∈ e.source := by
        change att_a'.extMap (sphereLocalParam4D θ_min (h_cap u), 0) ∈ e.source
        rw [att_a'.extMap_eq θ_u ⟨0, mem_closedBall_self zero_le_one⟩]
        change att_a'.core θ_u ∈ e.source
        have hc : att_a'.core θ_u = g_shift.core w_u := hcap_eq u hu
        rw [hc, ← hEq, ← hpt_T]; exact mem_chart_source Euc4 _
      have hmd := ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) _)).contMDiffAt
        (e.open_source.mem_nhds hsrc)).comp (h_cap u) (contMDiff_annularSphereLocalCoreMap4D att_a' θ_min).contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
    have hfg_diff : DifferentiableAt ℝ f_g (σ u) := by
      have hsrc : annularSphereLocalCoreMap4D g_shift sp (σ u) ∈ e.source := by
        change g_shift.extMap (sphereLocalParam4D sp (σ u), 0) ∈ e.source
        rw [hparam_g, g_shift.extMap_eq w_u ⟨0, mem_closedBall_self zero_le_one⟩]
        change g_shift.core w_u ∈ e.source
        rw [← hEq, ← hpt_T]; exact mem_chart_source Euc4 _
      have hmd := ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) _)).contMDiffAt
        (e.open_source.mem_nhds hsrc)).comp (σ u) (contMDiff_annularSphereLocalCoreMap4D g_shift sp).contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
    have hh_diff : DifferentiableAt ℝ h_cap u :=
      (hcap_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hu)).differentiableAt (by simp)
    have hσ_diff : DifferentiableAt ℝ σ u :=
      (hσ_props.1.contDiffAt (Metric.isOpen_ball.mem_nhds hu)).differentiableAt (by simp)
    obtain ⟨hpos_iff, hσ_ne, hh_ne⟩ := hsign_u u hu
    have hts_eq : transverseSign (show 2 + 2 = 4 by norm_num) f₁ (f_a ∘ h_cap) (sphereLocalCoord4D x) u =
        transverseSign (show 2 + 2 = 4 by norm_num) f₁ (f_g ∘ σ) (sphereLocalCoord4D x) u := by
      unfold transverseSign transverseDiffMap; rw [hev.fderiv_eq]
    rw [step2TransverseSignCompNonzero hfa_diff hh_diff hh_ne,
        step2TransverseSignCompNonzero hfg_diff hσ_diff hσ_ne] at hts_eq
    set sa : ℤ := if 0 < LinearMap.det (fderiv ℝ h_cap u).toLinearMap then 1 else -1
    set sg : ℤ := if 0 < LinearMap.det (fderiv ℝ σ u).toLinearMap then 1 else -1
    have hsa_sq : sa * sa = 1 := by dsimp only [sa]; split_ifs <;> norm_num
    have hmul_eq : sa * sg = if pos then (1 : ℤ) else -1 := by
      dsimp only [sa, sg]
      rcases lt_or_gt_of_ne hσ_ne with hσ | hσ <;> rcases lt_or_gt_of_ne hh_ne with hh | hh
      · rw [if_neg (not_lt.mpr hh.le), if_neg (not_lt.mpr hσ.le)]
        have hp : pos = true := hpos_iff.mp (mul_pos_of_neg_of_neg hσ hh)
        rw [hp]; norm_num
      · rw [if_pos hh, if_neg (not_lt.mpr hσ.le)]
        have hp : pos = false := Bool.eq_false_iff.mpr fun h =>
          not_lt.mpr (mul_neg_of_neg_of_pos hσ hh).le (hpos_iff.mpr h)
        rw [hp]; norm_num
      · rw [if_neg (not_lt.mpr hh.le), if_pos hσ]
        have hp : pos = false := Bool.eq_false_iff.mpr fun h =>
          not_lt.mpr (mul_neg_of_pos_of_neg hσ hh).le (hpos_iff.mpr h)
        rw [hp]; norm_num
      · rw [if_pos hh, if_pos hσ]
        have hp : pos = true := hpos_iff.mp (mul_pos hσ hh)
        rw [hp]; norm_num
    have hstep := congrArg (fun z : ℤ => sa * z) hts_eq
    rw [← mul_assoc, hsa_sq, one_mul, ← mul_assoc, hmul_eq] at hstep
    exact hstep
  -- Step 3: Build explicit bijection `(Hit_a ⊕ Hit_g) ≃ Hit_a'`!
  let Hit_a := {p : SphereS2 × SphereS2 | T.core p.1 = att_a.core p.2}
  let Hit_g := {p : SphereS2 × SphereS2 | T.core p.1 = g_shift.core p.2}
  let Hit_a' := {p : SphereS2 × SphereS2 | T.core p.1 = att_a'.core p.2}
  have hu_of_w : ∀ q : Hit_g, ∃! u : Euc 2, u ∈ Metric.ball (0 : Euc 2) (3 / 256) ∧ capRayMap u = q.1.2.1 := fun q => by
    have hlt := hsouth_g q.1.1 q.1.2 q.2
    obtain ⟨u₀, ⟨hu₀_bd, hu₀_eq⟩, hu₀_uniq⟩ := capRayMap_existsUnique_of_z_le_zero (w := q.1.2) (by linarith)
    have hu₀_ball : u₀ ∈ Metric.ball (0 : Euc 2) (3 / 256) := by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖u₀‖ ^ 2 = u₀ 0 ^ 2 + u₀ 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have hlt2 := capRayMap_norm_lt_of_z_le_zero hu₀_bd (by rw [hu₀_eq]; linarith)
      nlinarith [norm_nonneg u₀]
    refine ⟨u₀, ⟨hu₀_ball, hu₀_eq⟩, fun u ⟨hu_b, hu_eq⟩ => hu₀_uniq u ⟨?_, hu_eq⟩⟩
    rw [Metric.mem_ball, dist_zero_right] at hu_b
    have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg u]
  let toHit : Hit_a ⊕ Hit_g → Hit_a' := fun s =>
    match s with
    | Sum.inl q => ⟨q.1, by
        obtain ⟨⟨V, _, hV, hV_eq⟩, _⟩ := horig_loc q.1.1 q.1.2 q.2
        change T.core q.1.1 = att_a'.core q.1.2
        rw [hV_eq _ hV]; exact q.2⟩
    | Sum.inr q =>
        let u := (hu_of_w q).choose
        let hu := (hu_of_w q).choose_spec.1.1
        let hw := (hu_of_w q).choose_spec.1.2
        ⟨(q.1.1, ⟨sphereLocalParam4D θ_min (h_cap u), sphereLocalParam4D_mem_sphere θ_min _⟩), by
          change T.core q.1.1 = att_a'.core ⟨sphereLocalParam4D θ_min (h_cap u), _⟩
          rw [hcap_eq u hu]
          exact q.2.trans (congrArg g_shift.core (Subtype.ext hw)).symm⟩
  have htoHit_bij : Function.Bijective toHit := by
    constructor
    · rintro (q₁ | q₁) (q₂ | q₂) hEq
      · have he := congrArg (fun p : Hit_a' => p.1) hEq
        exact congrArg Sum.inl (Subtype.ext (show q₁.1 = q₂.1 from he))
      · exfalso
        have hθ : q₁.1.2.1 = sphereLocalParam4D θ_min (h_cap (hu_of_w q₂).choose) :=
          congrArg (fun p : Hit_a' => p.1.2.1) hEq
        exact (horig_loc q₁.1.1 q₁.1.2 q₁.2).2 _ (hu_of_w q₂).choose_spec.1.1 hθ
      · exfalso
        have hθ : q₂.1.2.1 = sphereLocalParam4D θ_min (h_cap (hu_of_w q₁).choose) :=
          (congrArg (fun p : Hit_a' => p.1.2.1) hEq).symm
        exact (horig_loc q₂.1.1 q₂.1.2 q₂.2).2 _ (hu_of_w q₁).choose_spec.1.1 hθ
      · congr 1; apply Subtype.ext
        have hx : q₁.1.1 = q₂.1.1 := congrArg (fun p : Hit_a' => p.1.1) hEq
        have hθ : (⟨sphereLocalParam4D θ_min (h_cap (hu_of_w q₁).choose), _⟩ : SphereS2) =
            ⟨sphereLocalParam4D θ_min (h_cap (hu_of_w q₂).choose), _⟩ :=
          congrArg (fun p : Hit_a' => p.1.2) hEq
        have hcore := congrArg att_a'.core hθ
        rw [hcap_eq _ (hu_of_w q₁).choose_spec.1.1, hcap_eq _ (hu_of_w q₂).choose_spec.1.1] at hcore
        have hw12 := hg_inj hcore
        have hw : q₁.1.2 = q₂.1.2 := Subtype.ext (by
          rw [← (hu_of_w q₁).choose_spec.1.2, ← (hu_of_w q₂).choose_spec.1.2]
          exact congrArg Subtype.val hw12)
        exact Prod.ext hx hw
    · intro p
      rcases hpart p.1.1 p.1.2 p.2 with ⟨horig, _⟩ | ⟨u, hu, hθu⟩
      · exact ⟨Sum.inl ⟨p.1, horig⟩, Subtype.ext rfl⟩
      · let w : SphereS2 := ⟨capRayMap u, capRayMap_mem_sphere (by
          rw [Metric.mem_ball, dist_zero_right] at hu
          have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg u])⟩
        have hp_sub : p.1.2 = ⟨sphereLocalParam4D θ_min (h_cap u), sphereLocalParam4D_mem_sphere θ_min _⟩ :=
          Subtype.ext hθu
        have hgw : T.core p.1.1 = g_shift.core w := by
          rw [p.2, hp_sub, hcap_eq u hu]
        let q : Hit_g := ⟨(p.1.1, w), hgw⟩
        have hu_eq : (hu_of_w q).choose = u := ((hu_of_w q).choose_spec.2 u ⟨hu, rfl⟩).symm
        refine ⟨Sum.inr q, Subtype.ext (Prod.ext rfl (Subtype.ext ?_))⟩
        dsimp only [toHit]; rw [hu_eq, hθu]
  let eBij : (Hit_a ⊕ Hit_g) ≃ Hit_a' := Equiv.ofBijective toHit htoHit_bij
  haveI : Finite Hit_a := hfin_a.to_subtype
  haveI : Finite Hit_g := hfin_g.to_subtype
  have hfin' : Hit_a'.Finite := Set.finite_coe_iff.mp (Finite.of_equiv _ eBij)
  refine ⟨hfin', fun x y hxy => ?_, ?_⟩
  · rcases hpart x y hxy with ⟨horig, _⟩ | ⟨u, hu, hθu⟩
    · rw [hsgn_orig x y horig]; exact htr_a x y horig
    · let w : SphereS2 := ⟨capRayMap u, capRayMap_mem_sphere (by
        rw [Metric.mem_ball, dist_zero_right] at hu
        have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg u])⟩
      have hy_sub : y = ⟨sphereLocalParam4D θ_min (h_cap u), sphereLocalParam4D_mem_sphere θ_min _⟩ := Subtype.ext hθu
      have hgw : T.core x = g_shift.core w := by rw [hxy, hy_sub, hcap_eq u hu]
      rw [hy_sub, hsgn_cap x u hu hgw]
      exact mul_ne_zero (by split_ifs <;> norm_num) (htr_g x w hgw)
  · unfold annularSphereAlgInter
    letI : Fintype Hit_a' := hfin'.fintype
    letI : Fintype Hit_a := hfin_a.fintype
    letI : Fintype Hit_g := hfin_g.fintype
    rw [← Equiv.sum_comp eBij, Fintype.sum_sum_type, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun q _ => hsgn_orig q.1.1 q.1.2 q.2
    · exact Finset.sum_congr rfl fun q _ => by
        dsimp only [eBij, Equiv.ofBijective_apply, toHit]
        let u := (hu_of_w q).choose
        have hu : u ∈ Metric.ball (0 : Euc 2) (3 / 256) := (hu_of_w q).choose_spec.1.1
        let w : SphereS2 := ⟨capRayMap u, capRayMap_mem_sphere (by
          have h : ‖u‖ < 3 / 256 := by simpa [Metric.mem_ball] using hu
          have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg u])⟩
        have hw : w = q.1.2 := Subtype.ext (hu_of_w q).choose_spec.1.2
        have hgw : T.core q.1.1 = g_shift.core w := q.2.trans (congrArg g_shift.core hw).symm
        have h1 : manifoldTransverseSign4D orient (annularLocalCoreMap4D T q.1.1)
              (annularLocalCoreMap4D att_a' ⟨sphereLocalParam4D θ_min (h_cap u), sphereLocalParam4D_mem_sphere θ_min _⟩)
              (sphereLocalCoord4D q.1.1)
              (sphereLocalCoord4D ⟨sphereLocalParam4D θ_min (h_cap u), sphereLocalParam4D_mem_sphere θ_min _⟩) =
            (if pos then (1 : ℤ) else -1) *
              manifoldTransverseSign4D orient (annularLocalCoreMap4D T q.1.1)
                (annularLocalCoreMap4D g_shift w) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D w) :=
          hsgn_cap q.1.1 u hu hgw
        rw [hw] at h1
        exact h1


#print axioms annularSphereAlgInter_single_slide_cap_v2_4d
end Part4SingleAnnularHandleSlide
end Poincare4DModern.Outer
