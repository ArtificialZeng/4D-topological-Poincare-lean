import Poincare4DModern.Outer.BKKPR20_Step2_FramedNeckSlidePart3_4D

/-!
# BKKPR Ch. 20 Step 2C — Smooth 4D Framed Handle-Slide Diffeotopy (`BKKPR20_Step2_FramedNeckSlide4D`)
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold InnerProductSpace
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

section Part4SingleAnnularHandleSlide

set_option maxHeartbeats 1200000 in
/-- **Exact Cap-Sum Algebraic Intersection Formula (`annularSphereAlgInter_single_slide_cap_4d`)**:
Computes transversality and exact `annularSphereAlgInter` of `T` against the slid sphere `att_a'`
from: (i) local identity at all original intersections of `T` with `att_a`, (ii) exact cap parametrization
`att_a' ∘ h_cap = g_shift ∘ capRayMap` on `Metric.ball 0 (3 / 256)` with sign `pos : Bool`, and
(iii) zero intersections outside those two disjoint sets! -/
lemma annularSphereAlgInter_single_slide_cap_4d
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
    (hcap_eq : ∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256),
      att_a'.core ⟨sphereLocalParam4D θ_min (h_cap u), sphereLocalParam4D_mem_sphere θ_min (h_cap u)⟩ =
        g_shift.core ⟨capRayMap u, capRayMap_mem_sphere (by
          rw [Metric.mem_ball, dist_zero_right] at *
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
    have hσ_eq := det_const_sign_on_ball_2d (R := 3 / 256) (by norm_num) hσ_props.1 hσ_props.2 u hu
    have hh_eq := det_const_sign_on_ball_2d (R := 3 / 256) (by norm_num) hcap_cd hcap_bij u hu
    have hσ_ne : LinearMap.det (fderiv ℝ σ u).toLinearMap ≠ 0 := LinearMap.det_ne_zero_of_bijective (hσ_props.2 u hu)
    have hh_ne : LinearMap.det (fderiv ℝ h_cap u).toLinearMap ≠ 0 := LinearMap.det_ne_zero_of_bijective (hcap_bij u hu)
    have hσ0_ne : LinearMap.det (fderiv ℝ σ 0).toLinearMap ≠ 0 :=
      LinearMap.det_ne_zero_of_bijective (hσ_props.2 0 (Metric.mem_ball_self (by norm_num)))
    have hh0_ne : LinearMap.det (fderiv ℝ h_cap 0).toLinearMap ≠ 0 :=
      LinearMap.det_ne_zero_of_bijective (hcap_bij 0 (Metric.mem_ball_self (by norm_num)))
    refine ⟨?_, hσ_ne, hh_ne⟩
    rw [← hcap_det0]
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
      Continuous.subtype_mk (contDiff_sphereLocalParam4D_ann θ).continuous (fun v => sphereLocalParam4D_mem_sphere θ v)
    have hnhds : (fun v : Euc 2 => (⟨sphereLocalParam4D θ v, sphereLocalParam4D_mem_sphere θ v⟩ : SphereS2)) ⁻¹' V_θ ∈
        𝓝 (sphereLocalCoord4D θ) :=
      (hV_op.preimage hparam_cont).mem_nhds (by
        show (⟨sphereLocalParam4D θ (sphereLocalCoord4D θ), sphereLocalParam4D_mem_sphere θ _⟩ : SphereS2) ∈ V_θ
        have : (⟨sphereLocalParam4D θ (sphereLocalCoord4D θ), sphereLocalParam4D_mem_sphere θ _⟩ : SphereS2) = θ :=
          Subtype.ext (sphereLocalParam4D_coord θ)
        rwa [this])
    have hev : annularLocalCoreMap4D att_a' θ =ᶠ[𝓝 (sphereLocalCoord4D θ)] annularLocalCoreMap4D att_a θ := by
      filter_upwards [hnhds] with v hv
      change att_a'.extMap (sphereLocalParam4D θ v, 0) = att_a.extMap (sphereLocalParam4D θ v, 0)
      rw [att_a'.extMap_eq ⟨sphereLocalParam4D θ v, sphereLocalParam4D_mem_sphere θ v⟩ 0,
          att_a.extMap_eq ⟨sphereLocalParam4D θ v, sphereLocalParam4D_mem_sphere θ v⟩ 0]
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
          (sphereLocalCoord4D x) (sphereLocalCoord4D w_u) := fun x u hu θ_u w_u hEq => by
    have hsp_lt : w_u.1 2 < 1 / 2 := capRayMap_z_lt_half hu
    have hparam_g : sphereLocalParam4D sp (σ u) = w_u.1 :=
      sphereLocalParam4D_sphereLocalInv4D sp w_u.2 (by
        have hsp2 : ¬(0 ≤ sp.1 2) := by simp [sp]
        rw [if_neg hsp2]; exact hsp_lt)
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
          rw [if_neg hsp2]; exact capRayMap_z_lt_half hv)
      rw [hpg, att_a'.extMap_eq ⟨sphereLocalParam4D θ_min (h_cap v), sphereLocalParam4D_mem_sphere θ_min _⟩ 0,
          g_shift.extMap_eq ⟨capRayMap v, hvw⟩ 0, hcap_eq v hv]
    have hpt_T : annularLocalCoreMap4D T x (sphereLocalCoord4D x) = T.core x := by
      change T.extMap (sphereLocalParam4D x (sphereLocalCoord4D x), 0) = T.core x
      rw [sphereLocalParam4D_coord]; exact T.extMap_eq x 0
    have hfa_diff : DifferentiableAt ℝ f_a (h_cap u) := by
      have hsrc : annularSphereLocalCoreMap4D att_a' θ_min (h_cap u) ∈ e.source := by
        change att_a'.extMap (sphereLocalParam4D θ_min (h_cap u), 0) ∈ e.source
        rw [att_a'.extMap_eq θ_u 0, hcap_eq u hu, ← hEq, ← hpt_T]; exact mem_chart_source Euc4 _
      have hmd := ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) _)).contMDiffAt
        (e.open_source.mem_nhds hsrc)).comp (h_cap u) (contMDiff_annularSphereLocalCoreMap4D att_a' θ_min).contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
    have hfg_diff : DifferentiableAt ℝ f_g (σ u) := by
      have hsrc : annularSphereLocalCoreMap4D g_shift sp (σ u) ∈ e.source := by
        change g_shift.extMap (sphereLocalParam4D sp (σ u), 0) ∈ e.source
        rw [hparam_g, g_shift.extMap_eq w_u 0, ← hEq, ← hpt_T]; exact mem_chart_source Euc4 _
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
    rw [transverseSign_comp_right_nonzero_det hfa_diff hh_diff hh_ne,
        transverseSign_comp_right_nonzero_det hfg_diff hσ_diff hσ_ne] at hts_eq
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
    dsimp only at hstep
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
        rw [hV_eq _ hV]; exact q.2⟩
    | Sum.inr q =>
        let u := (hu_of_w q).choose
        let hu := (hu_of_w q).choose_spec.1.1
        let hw := (hu_of_w q).choose_spec.1.2
        ⟨(q.1.1, ⟨sphereLocalParam4D θ_min (h_cap u), sphereLocalParam4D_mem_sphere θ_min _⟩), by
          rw [hcap_eq u hu]; convert q.2 using 2; exact Subtype.ext hw⟩
  have htoHit_bij : Function.Bijective toHit := by
    constructor
    · rintro (q₁ | q₁) (q₂ | q₂) hEq
      · congr 1; exact Subtype.ext (congrArg Subtype.val hEq)
      · exfalso
        have hθ : q₁.1.2.1 = sphereLocalParam4D θ_min (h_cap (hu_of_w q₂).choose) :=
          congrArg (fun p : Hit_a' => p.1.2.1) hEq
        exact (horig_loc q₁.1.1 q₁.1.2 q₁.2).2 _ (hu_of_w q₂).choose_spec.1.1 hθ
      · exfalso
        have hθ : q₂.1.2.1 = sphereLocalParam4D θ_min (h_cap (hu_of_w q₁).choose) :=
          (congrArg (fun p : Hit_a' => p.1.2.1) hEq).symm
        exact (horig_loc q₂.1.1 q₂.1.2 q₂.2).2 _ (hu_of_w q₁).choose_spec.1.1 hθ
      · congr 1; apply Subtype.ext
        have hx : q₁.1.1 = q₂.1.1 := congrArg (fun p : Hit_a' => p.1.1.1) hEq
        have hθ : (⟨sphereLocalParam4D θ_min (h_cap (hu_of_w q₁).choose), _⟩ : SphereS2) =
            ⟨sphereLocalParam4D θ_min (h_cap (hu_of_w q₂).choose), _⟩ :=
          congrArg (fun p : Hit_a' => p.1.1.2) hEq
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
        have h1 := hsgn_cap q.1.1 (hu_of_w q).choose (hu_of_w q).choose_spec.1.1 (by
          convert q.2 using 2; exact Subtype.ext (hu_of_w q).choose_spec.1.2)
        convert h1 using 2; exact Subtype.ext (hu_of_w q).choose_spec.1.2.symm

set_option maxHeartbeats 1600000 in
/-- **4D Middle-Level Single-Slide Geometric Engine (`exists_single_slide_mid_map_4d`)**:
Given regular embedded `att_a`, `att_b2` (with `att_b2` already polar-concentrated so all intersections with `T i`
have `w.1 2 < -7/8` and `Set.range att_b2.framing ⊆ U_blk` disjoint from `att_a.core` and `Z_other`),
runs Global Pushoff Persistence + Theorem A + Extended Belt Chart + Theorem B + `Φ_3 = Φ_dent.comp Φ_exp`,
and builds the slid framed sphere `att_a'` with exact algebraic intersection additivity/subtraction and the
exact 2-case `beltMap` bridge needed by `slideUpperHalf_5d`! -/
lemma exists_single_slide_mid_map_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    (att_a att_b2 : AnnularCInfFramedSphere M ∅)
    (ha_inj : Function.Injective att_a.framing) (ha_reg : att_a.IsRegular)
    (hb_inj : Function.Injective att_b2.framing) (hb_reg : att_b2.IsRegular)
    (hdisj_ab : Disjoint (Set.range att_a.core) (Set.range att_b2.framing))
    {U_blk Z_other : Set M} (hU_open : IsOpen U_blk) (hU_path : IsPathConnected U_blk)
    (ha_U : Set.range att_a.core ⊆ U_blk) (hb_U : Set.range att_b2.framing ⊆ U_blk)
    (hZ_cl : IsClosed Z_other) (hZ_tr : IsSmooth2DTrace Z_other)
    (hZ_disj_a : Disjoint (Set.range att_a.core) Z_other)
    (hZ_disj_b : Disjoint (Set.range att_b2.framing) Z_other)
    {m : ℕ} (T : Fin m → AnnularCInfFramedSphere M ∅)
    (hT_fin_a : ∀ i : Fin m, {p : SphereS2 × SphereS2 | (T i).core p.1 = att_a.core p.2}.Finite)
    (hT_tr_a : ∀ (i : Fin m) (x y : SphereS2), (T i).core x = att_a.core y →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x) (annularLocalCoreMap4D att_a y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0)
    (hT_fin_b : ∀ i : Fin m, {p : SphereS2 × SphereS2 | (T i).core p.1 = att_b2.core p.2}.Finite)
    (hT_tr_b : ∀ (i : Fin m) (x y : SphereS2), (T i).core x = att_b2.core y →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x) (annularLocalCoreMap4D att_b2 y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0)
    (hsouth_b : ∀ (i : Fin m) (x y : SphereS2), (T i).core x = att_b2.core y → y.1 2 < -(7 / 8 : ℝ))
    (pos : Bool) :
    ∃ (Ψ_12 : ManifoldSmoothIsotopy4D M) (K_12 : Set M)
      (cT_b2' : ℝ) (Φ_3 : SmoothAmbientIsotopy4D beltEucDom)
      (ρ_a : ℝ) (att_a' : AnnularCInfFramedSphere M ∅),
      IsCompact K_12 ∧ K_12 ⊆ U_blk ∧ Disjoint K_12 Z_other ∧
      0 < cT_b2' ∧ 4 * cT_b2' ≤ 1 ∧
      Disjoint K_12 (att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * cT_b2'})) ∧
      (∀ t p, p ∉ K_12 → Ψ_12.toGlobal.homeo t p = p) ∧
      (∀ t (x : Euc4), ((99 / 64 : ℝ) ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∨ Real.pi / 4 < |x 3|) →
        Φ_3.toAmbient.homeo t x = x) ∧
      0 < ρ_a ∧ 2 * ρ_a ≤ 1 ∧
      Function.Injective att_a'.framing ∧ att_a'.IsRegular ∧
      Set.range att_a'.framing ⊆ U_blk ∧
      Disjoint (Set.range att_a'.framing) Z_other ∧
      Disjoint (Set.range att_a'.framing) (att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * cT_b2'})) ∧
      (∀ (θ : SphereS2) (v : ClosedD2),
        let p₀ := att_a.framing (θ, ⟨ρ_a • v.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ‹0 < ρ_a›]
          nlinarith [mem_closedBall_zero_iff.mp v.2])⟩)
        let p₂ := Ψ_12.toGlobal.homeo 1 p₀
        p₂ ∉ att_b2.framing '' (Set.univ ×ˢ {w : ClosedD2 | ‖w.1‖ ≤ cT_b2'}) ∧
        ((att_a'.framing (θ, v) = p₂ ∧
            ∀ (x : Euc4), x ∈ beltAnnDom → x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 → |x 3| ≤ Real.pi / 4 →
              let Y : Euc 3 := WithLp.toLp 2 ![x 0, x 1, x 2]
              p₂ ≠ att_b2.extMap (‖Y‖⁻¹ • Y, (2 * cT_b2' * ‖Y‖) • WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)])) ∨
         (∃ x ∈ beltAnnDom, Φ_3.toAmbient.homeo 1 x ∈ beltAnnDom ∧
            let Y : Euc 3 := WithLp.toLp 2 ![x 0, x 1, x 2]
            let y := Φ_3.toAmbient.homeo 1 x
            let Y' : Euc 3 := WithLp.toLp 2 ![y 0, y 1, y 2]
            p₂ = att_b2.extMap (‖Y‖⁻¹ • Y, (2 * cT_b2' * ‖Y‖) • WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)]) ∧
            att_a'.framing (θ, v) =
              att_b2.extMap (‖Y'‖⁻¹ • Y', (2 * cT_b2' * ‖Y'‖) • WithLp.toLp 2 ![Real.cos (y 3), Real.sin (y 3)])))) ∧
      (∀ i : Fin m,
        ∃ hfin' : {p : SphereS2 × SphereS2 | (T i).core p.1 = att_a'.core p.2}.Finite,
          (∀ x y : SphereS2, (T i).core x = att_a'.core y →
            manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x) (annularLocalCoreMap4D att_a' y)
              (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) ∧
          annularSphereAlgInter orient (T i) att_a' hfin' =
            annularSphereAlgInter orient (T i) att_a (hT_fin_a i) +
              (if pos then (1 : ℤ) else -1) * annularSphereAlgInter orient (T i) att_b2 (hT_fin_b i)) := by
  classical
  -- Step 1: Global parallel-pushoff persistence for `att_b2` against `T`:
  obtain ⟨ρ_tr, hρtr_pos, hρtr_spec⟩ :=
    exists_global_annular_pushoff_persistence_4d orient att_b2 hb_reg T hT_fin_b hT_tr_b hsouth_b
  let r_q : ℝ := min (1 / 4) (ρ_tr / 4)
  have hrq_pos : 0 < r_q := lt_min (by norm_num) (by positivity)
  have hrq_le : r_q ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hrq_lt_tr : r_q < ρ_tr := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  -- Step 2: Run Theorem A (`exists_push_to_north_ray_4d`) avoiding `Z_extra := (⋃ i, range (T i).core) ∪ Z_other`!
  let Z_T : Set M := ⋃ i : Fin m, Set.range (T i).core
  let Z_extra : Set M := Z_T ∪ Z_other
  have hZT_cl : IsClosed Z_T := isClosed_iUnion_of_finite fun i => (isCompact_range (T i).core.continuous).isClosed
  have hZex_cl : IsClosed Z_extra := hZT_cl.union hZ_cl
  have hZT_tr : IsSmooth2DTrace Z_T := by
    have hfin : ∀ s : Finset (Fin m), IsSmooth2DTrace (⋃ i ∈ s, Set.range (T i).core) := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using isSmooth2DTrace_empty (M := M)
      | insert i s _ ih =>
        rw [Finset.set_biUnion_insert]
        exact (isSmooth2DTrace_annularCore (T i)).union ih
    have heq : Z_T = ⋃ i ∈ (Finset.univ : Finset (Fin m)), Set.range (T i).core := by simp [Z_T]
    rw [heq]; exact hfin Finset.univ
  have hZex_tr : IsSmooth2DTrace Z_extra := hZT_tr.union hZ_tr
  let F_bad_a : Set SphereS2 := ⋃ i : Fin m, Prod.snd '' {p : SphereS2 × SphereS2 | (T i).core p.1 = att_a.core p.2}
  have hFbad_fin : F_bad_a.Finite := Set.finite_iUnion fun i => (hT_fin_a i).image Prod.snd
  have hFbad_cov : ∀ θ : SphereS2, att_a.core θ ∈ Z_extra → θ ∈ F_bad_a := fun θ hmem => by
    rcases hmem with hT | hZ
    · rcases mem_iUnion.mp hT with ⟨i, x, hx⟩
      exact mem_iUnion.mpr ⟨i, (x, θ), hx, rfl⟩
    · exact False.elim (Set.disjoint_left.mp hZ_disj_a ⟨θ, rfl⟩ hZ)
  have hdisj_ab_core : Disjoint (Set.range att_a.core) (Set.range att_b2.core) :=
    hdisj_ab.mono_right fun _ ⟨θ, hθ⟩ => ⟨(θ, 0), hθ⟩
  have hq_good : let q₀ := att_b2.framing (northPoleS2, ⟨WithLp.toLp 2 ![r_q, 0], by
        rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [abs_of_pos hrq_pos]; linarith⟩)
      q₀ ∈ U_blk ∧ q₀ ∉ Z_extra ∧ q₀ ∉ Set.range att_a.core ∧ q₀ ∉ Set.range att_b2.core := by
    intro q₀
    have hq_rng : q₀ ∈ Set.range att_b2.framing := ⟨_, rfl⟩
    refine ⟨hb_U hq_rng, ?_, fun h => Set.disjoint_left.mp hdisj_ab h hq_rng, fun ⟨θ, hθ⟩ => ?_⟩
    · rintro (hT | hZ)
      · rcases mem_iUnion.mp hT with ⟨i, x, hx⟩
        let v_q : Euc 2 := WithLp.toLp 2 ![r_q, 0]
        have hvq_norm : ‖v_q‖ = r_q := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [v_q, abs_of_pos hrq_pos]
        obtain ⟨_, hpers⟩ := hρtr_spec v_q (by rw [hvq_norm]; exact hrq_lt_tr) (1 / 4) (by norm_num)
          (by rw [hvq_norm]; linarith [min_le_left (1 / 4 : ℝ) (ρ_tr / 4)])
        obtain ⟨_, hsouth, _, _⟩ := hpers i
        have hhit : (T i).core x = (att_b2.shiftFrameStep2 v_q (1 / 4) (by norm_num)
            (by rw [hvq_norm]; linarith [min_le_left (1 / 4 : ℝ) (ρ_tr / 4)])).core northPoleS2 := by
          rw [hx]; change q₀ = att_b2.framing (northPoleS2, ⟨v_q + (1 / 4 : ℝ) • 0, _⟩)
          congr 1; apply Prod.ext rfl (Subtype.ext (by simp [v_q]))
        have hlt := hsouth x northPoleS2 hhit
        simp [northPoleS2] at hlt; linarith
      · exact Set.disjoint_left.mp hZ_disj_b hq_rng hZ
    · have hEq := hb_inj hθ
      have hv0 := congrArg (fun p : SphereS2 × ClosedD2 => p.2.1 0) hEq
      simp at hv0; linarith
  obtain ⟨Ψ_1, K_1, t_min, r_clear, hK1_cpt, hK1_U, hK1_Zex, hK1_bcore, hΨ1_fix,
    hrc_pos, hrc_lt_tmin, htmin_le_rq, hq_tmin_hit, hq_ray_miss, hrc_disj⟩ :=
    exists_push_to_north_ray_4d att_a att_b2 ha_inj ha_reg hb_inj hdisj_ab_core
      hU_open hU_path hZex_cl hZex_tr ha_U hFbad_fin hFbad_cov hrq_pos hrq_le hq_good
  -- Shrink `cT_b2'` so `att_b2.framing '' {‖v‖ ≤ 2 * cT_b2'}` avoids `K_1` AND `4 * cT_b2' ≤ r_clear / 2`!
  have hK1_b_rad : ∃ r_k1 > 0, Disjoint K_1 (att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ r_k1})) := by
    haveI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    let O : Set (SphereS2 × ClosedD2) := att_b2.framing ⁻¹' K_1ᶜ
    have hO_op : IsOpen O := hK1_cpt.isClosed.isOpen_compl.preimage att_b2.framing.continuous
    have hcov : ∀ θ : SphereS2, ∃ r > 0, Metric.ball θ r ×ˢ Metric.ball (0 : ClosedD2) r ⊆ O := fun θ => by
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hO_op (θ, 0) (fun h => Set.disjoint_left.mp hK1_bcore h ⟨θ, rfl⟩)
      exact ⟨r, hr, fun p hp => hsub (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball.mp hp.1, Metric.mem_ball.mp hp.2⟩)⟩
    obtain ⟨S_fin, hS_cov⟩ := isCompact_univ.elim_finite_subcover
      (fun θ : SphereS2 => Metric.ball θ (Classical.choose (hcov θ))) (fun _ => Metric.isOpen_ball)
      (fun θ _ => mem_iUnion.mpr ⟨θ, Metric.mem_ball_self (Classical.choose_spec (hcov θ)).1⟩)
    let r_c : ℝ := if hne : S_fin.Nonempty then (S_fin.inf' hne fun θ => Classical.choose (hcov θ)) / 2 else 1 / 2
    have hrc_p : 0 < r_c := by
      dsimp only [r_c]; split_ifs with hne
      · exact half_pos ((Finset.lt_inf'_iff hne).mpr fun θ _ => (Classical.choose_spec (hcov θ)).1)
      · norm_num
    refine ⟨r_c, hrc_p, ?_⟩
    rw [Set.disjoint_left]; rintro _ hK ⟨⟨θ, v⟩, ⟨_, hv⟩, rfl⟩
    rcases mem_iUnion₂.mp (hS_cov (Set.mem_univ θ)) with ⟨θ₀, hθ₀S, hθ_b⟩
    have hv_b : v ∈ Metric.ball (0 : ClosedD2) (Classical.choose (hcov θ₀)) := by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right]
      have hle : r_c ≤ Classical.choose (hcov θ₀) / 2 := by
        dsimp only [r_c]; rw [dite_eq_left ⟨θ₀, hθ₀S⟩]
        exact div_le_div_of_nonneg_right (Finset.inf'_le _ hθ₀S) (by norm_num)
      linarith [(Classical.choose_spec (hcov θ₀)).1]
    exact (Classical.choose_spec (hcov θ₀)).2 ⟨hθ_b, hv_b⟩ hK
  obtain ⟨r_k1, hrk1_pos, hrk1_disj⟩ := hK1_b_rad
  let cT_b2' : ℝ := min (r_clear / 8) (r_k1 / 4)
  have hcT_pos : 0 < cT_b2' := lt_min (by positivity) (by positivity)
  have hcT_le_rc : cT_b2' ≤ r_clear / 8 := min_le_left _ _
  have hcT_le_rk1 : cT_b2' ≤ r_k1 / 4 := min_le_right _ _
  have hcT4_le1 : 4 * cT_b2' ≤ 1 := by linarith [min_le_left (1 / 4 : ℝ) (ρ_tr / 4)]
  -- Step 3: Extended belt chart `e_big` (`R_big := t_min / (2 * cT_b2') + 1 > 2`)!
  let y_min : ℝ := t_min / (2 * cT_b2')
  let R_big : ℝ := y_min + 1
  have hy_gt2 : 2 < y_min := by
    dsimp only [y_min]; rw [lt_div_iff₀ (by positivity)]; linarith
  have hR_gt : y_min < R_big := by dsimp only [R_big]; linarith
  have h2cTR_eq : 2 * cT_b2' * R_big = t_min + 2 * cT_b2' := by
    dsimp only [R_big, y_min]; field_simp [hcT_pos.ne']; ring
  have h2cTR_le1 : 2 * cT_b2' * R_big ≤ 1 := by
    rw [h2cTR_eq]; linarith [min_le_left (1 / 4 : ℝ) (ρ_tr / 4)]
  have h2cTR_lt_tr : 2 * cT_b2' * R_big < ρ_tr := by
    rw [h2cTR_eq]; linarith [min_le_right (1 / 4 : ℝ) (ρ_tr / 4)]
  obtain ⟨e_big, he_big, he_tgt, he_symm⟩ :=
    exists_extendedBeltSmoothChart att_b2 hb_inj (R := R_big) (cT_b := cT_b2') (ρ_reg := ρ_tr)
      (by linarith) hcT_pos h2cTR_le1 h2cTR_lt_tr
      (fun v₀ r₀ hr₀ hball hv₀ => (hρtr_spec v₀ hv₀ r₀ hr₀ hball).1)
  have he_symm_ext : ∀ (x : Euc4), x ∈ beltAnnDomOf R_big →
      let Y : Euc 3 := WithLp.toLp 2 ![x 0, x 1, x 2]
      e_big.symm x = att_b2.extMap (‖Y‖⁻¹ • Y, (2 * cT_b2' * ‖Y‖) • WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)]) :=
    fun x hx => by
      have h1 := he_symm x hx
      dsimp only at h1 ⊢
      rw [h1, ← att_b2.extMap_eq]
  -- Helper: `e_big.symm x ∈ Set.range att_b2.framing` for ALL `x ∈ beltAnnDomOf R_big`!
  have he_in_b2 : ∀ x ∈ beltAnnDomOf R_big, e_big.symm x ∈ Set.range att_b2.framing := fun x hx => by
    rw [he_symm x hx]; exact ⟨_, rfl⟩
  -- Check Theorem B hypotheses on `e_big`:
  have hq_hit_B : e_big.symm (WithLp.toLp 2 ![0, 0, y_min, 0]) ∈ Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core := by
    have hdom : WithLp.toLp 2 ![(0 : ℝ), 0, y_min, 0] ∈ beltAnnDomOf R_big :=
      ⟨by change (1 / 4 : ℝ) < 0 ^ 2 + 0 ^ 2 + y_min ^ 2; nlinarith,
       by change (0 : ℝ) ^ 2 + 0 ^ 2 + y_min ^ 2 < R_big ^ 2; nlinarith,
       by change |(0 : ℝ)| < Real.pi / 2; rw [abs_zero]; positivity⟩
    rw [he_symm _ hdom]
    convert hq_tmin_hit using 2
    apply Prod.ext <;> apply Subtype.ext <;> ext i
    · have hnorm : ‖(WithLp.toLp 2 ![(0 : ℝ), 0, y_min] : Euc 3)‖ = y_min := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [abs_of_pos (by linarith : 0 < y_min)]
      fin_cases i <;> simp [northPoleS2, hnorm, PiLp.smul_apply]
      exact inv_mul_cancel₀ (by linarith)
    · have hnorm : ‖(WithLp.toLp 2 ![(0 : ℝ), 0, y_min] : Euc 3)‖ = y_min := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [abs_of_pos (by linarith : 0 < y_min)]
      fin_cases i
      · simp [hnorm, PiLp.smul_apply, y_min]; field_simp [hcT_pos.ne']
      · simp [hnorm, PiLp.smul_apply]
  have hA3_out2_B : ∀ x ∈ beltAnnDomOf R_big, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4 →
      e_big.symm x ∉ Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core := fun x hx hx4 hmem => by
    rw [he_symm x hx] at hmem
    apply Set.disjoint_left.mp hrc_disj hmem
    refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
    change ‖(2 * cT_b2' * ‖(WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)‖) •
      WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)]‖ ≤ r_clear
    have hY_le2 : ‖(WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)‖ ≤ 2 := by
      have hsq : ‖(WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring
      nlinarith [norm_nonneg (WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)]
    have hu1 : ‖(WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ = 1 := by
      have hsq : ‖(WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), hu1, mul_one]
    nlinarith
  have hA3_ray_B : ∀ y : ℝ, 2 ≤ y → y < y_min →
      e_big.symm (WithLp.toLp 2 ![0, 0, y, 0]) ∉ Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core := fun y hy2 hylt hmem => by
    have hdom : WithLp.toLp 2 ![(0 : ℝ), 0, y, 0] ∈ beltAnnDomOf R_big :=
      ⟨by change (1 / 4 : ℝ) < 0 ^ 2 + 0 ^ 2 + y ^ 2; nlinarith,
       by change (0 : ℝ) ^ 2 + 0 ^ 2 + y ^ 2 < R_big ^ 2; nlinarith,
       by change |(0 : ℝ)| < Real.pi / 2; rw [abs_zero]; positivity⟩
    rw [he_symm _ hdom] at hmem
    have ht_lt : 2 * cT_b2' * y < t_min := by
      have h1 : y < t_min / (2 * cT_b2') := hylt
      rw [lt_div_iff₀ (by positivity)] at h1; linarith
    apply hq_ray_miss (2 * cT_b2' * y) (by positivity) ht_lt
    convert hmem using 2
    apply Prod.ext <;> apply Subtype.ext <;> ext i
    · have hnorm : ‖(WithLp.toLp 2 ![(0 : ℝ), 0, y] : Euc 3)‖ = y := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [abs_of_pos (by linarith : 0 < y)]
      fin_cases i <;> simp [northPoleS2, hnorm, PiLp.smul_apply]
      exact (inv_mul_cancel₀ (by linarith)).symm
    · have hnorm : ‖(WithLp.toLp 2 ![(0 : ℝ), 0, y] : Euc 3)‖ = y := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [abs_of_pos (by linarith : 0 < y)]
      fin_cases i <;> simp [hnorm, PiLp.smul_apply]
  -- Step 4: Run Theorem B (`exists_push2_in_extendedBelt_4d`)!
  obtain ⟨Φ_2, K_2_euc, θ_min, h_cap, hK2_cpt, hK2_sub, hK2_geom, hΦ2_fix,
    hhcap_cd, hΦ2_cap, hhcap_bij, hhcap_hemi, hhcap_det0, hΦ2_dich⟩ :=
    exists_push2_in_extendedBelt_4d att_a ha_inj ha_reg Ψ_1 pos e_big he_big hy_gt2 hR_gt he_tgt
      hq_hit_B hA3_out2_B hA3_ray_B
  let Ψ_2 : ManifoldSmoothIsotopy4D M := Φ_2.liftToManifold e_big he_big (by rw [he_tgt])
  let Ψ_12 : ManifoldSmoothIsotopy4D M := Ψ_1.trans Ψ_2
  let K_2 : Set M := e_big.symm '' K_2_euc
  let K_12 : Set M := K_1 ∪ K_2
  have hK2_M_cpt : IsCompact K_2 := hK2_cpt.image_of_continuousOn (e_big.continuousOn_symm.mono (by rw [he_tgt]; exact hK2_sub))
  have hK12_cpt : IsCompact K_12 := hK1_cpt.union hK2_M_cpt
  have hK2_in_b2 : K_2 ⊆ Set.range att_b2.framing := by rintro _ ⟨x, hx, rfl⟩; exact he_in_b2 x (hK2_sub hx)
  have hK12_U : K_12 ⊆ U_blk := Set.union_subset hK1_U (hK2_in_b2.trans hb_U)
  have hK12_Zother : Disjoint K_12 Z_other :=
    Set.disjoint_union_left.mpr ⟨hK1_Zex.mono_right Set.subset_union_right, hZ_disj_b.symm.mono_left hK2_in_b2⟩
  have hK2_disj_tube : Disjoint K_2 (att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * cT_b2'})) := by
    rw [Set.disjoint_left]; rintro _ ⟨x, hxK, rfl⟩ ⟨⟨θ, v⟩, ⟨_, hv⟩, hEq⟩
    rw [he_symm x (hK2_sub hxK)] at hEq
    have hv_eq := congrArg (fun p : SphereS2 × ClosedD2 => ‖p.2.1‖) (hb_inj hEq)
    have hu1 : ‖(WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ = 1 := by
      have hsq : ‖(WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)]
    have hY_gt1 : 1 < ‖(WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)‖ := by
      have hsq : ‖(WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring
      nlinarith [(hK2_geom x hxK).1, sq_nonneg (x 0), sq_nonneg (x 1), norm_nonneg (WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)]
    dsimp only at hv_eq
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), hu1, mul_one] at hv_eq
    nlinarith
  have hK12_disj_tube : Disjoint K_12 (att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * cT_b2'})) :=
    Set.disjoint_union_left.mpr
      ⟨hrk1_disj.mono_right (Set.image_mono fun p ⟨_, hv⟩ => ⟨trivial, by linarith⟩), hK2_disj_tube⟩
  have hΨ2_fix : ∀ t p, p ∉ K_2 → Ψ_2.toGlobal.homeo t p = p := fun t p hp => by
    by_cases hps : p ∈ e_big.source
    · change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_2.toAmbient).homeo t p = p
      rw [DiffTop.extendIsotopyOfChart_apply_source e_big (by rw [he_tgt]) Φ_2.toAmbient t hps]
      rw [hΦ2_fix t (e_big p) (fun h => hp ⟨e_big p, h, e_big.left_inv hps⟩), e_big.left_inv hps]
    · exact DiffTop.extendIsotopyOfChart_apply_outside e_big (by rw [he_tgt]) Φ_2.toAmbient t
        fun ⟨x, hx, hxp⟩ => hps (hxp ▸ e_big.map_target (by rwa [he_tgt]))
  have hΨ12_fix : ∀ t p, p ∉ K_12 → Ψ_12.toGlobal.homeo t p = p := fun t p hp => by
    unfold Ψ_12 ManifoldSmoothIsotopy4D.trans GlobalIsotopy.trans GlobalIsotopy.homeo; dsimp only; split_ifs
    · exact hΨ1_fix _ p fun h => hp (Or.inl h)
    · rw [hΨ1_fix 1 p fun h => hp (Or.inl h)]; exact hΨ2_fix _ p fun h => hp (Or.inr h)
  have hΨ12_one : ∀ p : M, Ψ_12.toGlobal.homeo 1 p = Ψ_2.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 p) := fun p => by
    unfold Ψ_12 ManifoldSmoothIsotopy4D.trans GlobalIsotopy.trans GlobalIsotopy.homeo; dsimp only
    rw [if_neg (by change ¬((1 : ℝ) ≤ 1 / 2); norm_num)]
    have h1 : (⟨2 * (1 : ℝ) - 1, by norm_num, by norm_num⟩ : unitInterval) = 1 := Subtype.ext (by norm_num)
    rw [h1]
  -- Crucial: `K_2` is ALSO disjoint from `Z_T = ⋃ i, range (T i).core` (since `x 2 ≥ 5/4 > 0` gives `θ.1 2 > 0 > -3/4`!)
  have hK2_disj_ZT : Disjoint K_2 Z_T := by
    rw [Set.disjoint_left]; rintro _ ⟨x, hxK, rfl⟩ hZT
    rcases mem_iUnion.mp hZT with ⟨i, θT, hEq⟩
    rw [he_symm x (hK2_sub hxK)] at hEq
    let Y : Euc 3 := WithLp.toLp 2 ![x 0, x 1, x 2]
    have hY_sq : ‖Y‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Y, Real.norm_eq_abs, sq_abs]; ring
    have hY_pos : 0 < ‖Y‖ := by nlinarith [norm_nonneg Y, (hK2_sub hxK).1]
    have hY_ltR : ‖Y‖ < R_big := by nlinarith [norm_nonneg Y, (hK2_sub hxK).2.1]
    let v : Euc 2 := (2 * cT_b2' * ‖Y‖) • WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)]
    have hu1 : ‖(WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ = 1 := by
      have hsq : ‖(WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)]
    have hv_norm : ‖v‖ = 2 * cT_b2' * ‖Y‖ := by
      dsimp only [v]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hu1, mul_one]
    have hv_lt_tr : ‖v‖ < ρ_tr := by rw [hv_norm]; nlinarith
    have hv_lt1 : ‖v‖ < 1 := by rw [hv_norm]; nlinarith
    let r_v : ℝ := (1 - ‖v‖) / 2
    have hrv_pos : 0 < r_v := by dsimp only [r_v]; linarith
    obtain ⟨_, hpers⟩ := hρtr_spec v hv_lt_tr r_v hrv_pos (by dsimp only [r_v]; linarith)
    obtain ⟨_, hsouth, _, _⟩ := hpers i
    let w : SphereS2 := ⟨‖Y‖⁻¹ • Y, by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hY_pos, inv_mul_cancel₀ hY_pos.ne']⟩
    have hhit : (T i).core θT = (att_b2.shiftFrameStep2 v r_v hrv_pos (by dsimp only [r_v]; linarith)).core w := by
      rw [hEq]; change att_b2.framing (w, ⟨v, _⟩) = att_b2.framing (w, ⟨v + r_v • 0, _⟩)
      congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
    have hlt := hsouth θT w hhit
    have hw2_pos : 0 < w.1 2 := by
      change 0 < ‖Y‖⁻¹ * x 2; exact mul_pos (inv_pos.mpr hY_pos) (by linarith [(hK2_geom x hxK).1])
    linarith
  -- Step 5: Construct `Φ_3 := Φ_dent.comp Φ_exp` and the glued local `C^∞` diffeomorphism `F_3` on `O_out ∪ O_belt`!
  obtain ⟨Φ_3, h3_out, h3_cap, h3_skirt, h3_upper⟩ := dent_beltExpand_exact_geometry_4d
  let K_3_euc : Set Euc4 := {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 ∧ |x 3| ≤ Real.pi / 4}
  have hK3_euc_sub_dom : K_3_euc ∩ beltAnnDom ⊆ beltAnnDomOf R_big := fun x ⟨_, hdom⟩ =>
    ⟨hdom.1, by nlinarith [hdom.2.1], hdom.2.2⟩
  let K_3_ann : Set Euc4 := {x : Euc4 | (1 / 2 : ℝ) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∧
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 ∧ |x 3| ≤ Real.pi / 4}
  -- Note: `K_3_M := att_b2.framing '' {q | ‖q.2.1‖ ≤ 2 * cT_b2' * (99 / 64)}` is compact; even simpler,
  -- `K_3_b := att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | cT_b2' ≤ ‖v.1‖ ∧ ‖v.1‖ ≤ 2 * cT_b2' * (99 / 64)})`?
  -- Better: `K_3_M := e_big.symm '' (K_3_euc ∩ {x | (3 / 4 : ℝ) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2})` vs `C_b`!
  -- Actually `K_3_M := (att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * cT_b2'})) ∪ (e_big.symm '' {x | (3/4)^2 ≤ x₀²+x₁²+x₂² ≤ (99/64)^2 ∧ |x₃| ≤ π/4})`!
  let K_3_hi : Set Euc4 := {x : Euc4 | (3 / 4 : ℝ) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∧
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 ∧ |x 3| ≤ Real.pi / 4}
  have hK3hi_sub : K_3_hi ⊆ beltAnnDom := fun x ⟨h1, h2, h3⟩ =>
    ⟨by nlinarith, by nlinarith, by linarith [Real.pi_pos]⟩
  have hK3hi_subR : K_3_hi ⊆ beltAnnDomOf R_big := fun x hx =>
    ⟨(hK3hi_sub hx).1, by nlinarith [(hK3hi_sub hx).2.1], (hK3hi_sub hx).2.2⟩
  have hK3hi_cpt : IsCompact K_3_hi := by
    have hcl : IsClosed K_3_hi :=
      (isClosed_le continuous_const ((((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)).add
        ((PiLp.continuous_apply 2 _ 2).pow 2))).inter
      ((isClosed_le ((((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)).add
        ((PiLp.continuous_apply 2 _ 2).pow 2)) continuous_const).inter
       (isClosed_le (PiLp.continuous_apply 2 _ 3).abs continuous_const))
    refine (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset hcl fun x ⟨_, h2, h3⟩ => ?_
    rw [mem_closedBall_zero_iff]
    have hsq : ‖x‖ ^ 2 = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + x 3 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]; ring
    have h3s : x 3 ^ 2 ≤ (Real.pi / 4) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 3), Real.pi_pos]
    nlinarith [norm_nonneg x, Real.pi_lt_four]
  haveI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  haveI : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let B_tube : Set M := att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * cT_b2'})
  have hBtube_cpt : IsCompact B_tube :=
    (isCompact_univ.prod (isClosed_le (continuous_subtype_val.norm) continuous_const).isCompact).image att_b2.framing.continuous
  let K_3_M : Set M := B_tube ∪ e_big.symm '' K_3_hi
  have hK3M_cpt : IsCompact K_3_M :=
    hBtube_cpt.union (hK3hi_cpt.image_of_continuousOn (e_big.continuousOn_symm.mono (by rw [he_tgt]; exact hK3hi_subR)))
  let O_out : Set M := K_3_Mᶜ
  have hOout_open : IsOpen O_out := hK3M_cpt.isClosed.isOpen_compl
  let V_belt : Set Euc4 := beltAnnDom ∩ (Φ_3.toAmbient.homeo 1) ⁻¹' beltAnnDom
  have hVbelt_open : IsOpen V_belt := isOpen_beltAnnDom.inter (isOpen_beltAnnDom.preimage (Φ_3.toAmbient.homeo 1).continuous)
  have hVbelt_subR : V_belt ⊆ beltAnnDomOf R_big := fun x hx =>
    ⟨hx.1.1, by nlinarith [hx.1.2.1], hx.1.2.2⟩
  let O_belt : Set M := e_big.source ∩ e_big ⁻¹' V_belt
  have hObelt_open : IsOpen O_belt := e_big.continuousOn.isOpen_inter_preimage e_big.open_source hVbelt_open
  let F_3 : M → M := fun p => if p ∈ O_belt then e_big.symm (Φ_3.toAmbient.homeo 1 (e_big p)) else p
  have hF3_eq_id_out : ∀ p ∈ O_out, F_3 p = p := fun p hp => by
    dsimp only [F_3]; split_ifs with hB
    · have hx_ann : e_big p ∈ beltAnnDom := hB.2.1
      have hnot3 : e_big p ∉ K_3_hi := fun h3 => hp (Or.inr ⟨e_big p, h3, e_big.left_inv hB.1⟩)
      have hgt34 : (3 / 4 : ℝ) ^ 2 < e_big p 0 ^ 2 + e_big p 1 ^ 2 + e_big p 2 ^ 2 := by
        by_contra hle; push Not at hle
        apply hp; left
        have hp_eq : p = e_big.symm (e_big p) := (e_big.left_inv hB.1).symm
        rw [hp_eq, he_symm (e_big p) (hVbelt_subR hB.2)]
        refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
        change ‖(2 * cT_b2' * ‖(WithLp.toLp 2 ![e_big p 0, e_big p 1, e_big p 2] : Euc 3)‖) •
          WithLp.toLp 2 ![Real.cos (e_big p 3), Real.sin (e_big p 3)]‖ ≤ 2 * cT_b2'
        have hY_le : ‖(WithLp.toLp 2 ![e_big p 0, e_big p 1, e_big p 2] : Euc 3)‖ ≤ 3 / 4 := by
          have hsq : ‖(WithLp.toLp 2 ![e_big p 0, e_big p 1, e_big p 2] : Euc 3)‖ ^ 2 =
              e_big p 0 ^ 2 + e_big p 1 ^ 2 + e_big p 2 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring
          nlinarith [norm_nonneg (WithLp.toLp 2 ![e_big p 0, e_big p 1, e_big p 2] : Euc 3)]
        have hu1 : ‖(WithLp.toLp 2 ![Real.cos (e_big p 3), Real.sin (e_big p 3)] : Euc 2)‖ = 1 := by
          have hsq : ‖(WithLp.toLp 2 ![Real.cos (e_big p 3), Real.sin (e_big p 3)] : Euc 2)‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (e_big p 3), Real.sin (e_big p 3)] : Euc 2)]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), hu1, mul_one]
        nlinarith
      have hout_x : (99 / 64 : ℝ) ^ 2 < e_big p 0 ^ 2 + e_big p 1 ^ 2 + e_big p 2 ^ 2 ∨ Real.pi / 4 < |e_big p 3| := by
        by_contra hall; push Not at hall; exact hnot3 ⟨hgt34.le, hall.1, hall.2⟩
      rw [h3_out 1 (e_big p) hout_x, e_big.left_inv hB.1]
    · rfl
  let O_3 : Set M := O_out ∪ O_belt
  have hO3_open : IsOpen O_3 := hOout_open.union hObelt_open
  have hF3_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_3 O_3 := fun p hp => by
    rcases hp with hout | hbelt
    · refine (contMDiffAt_id.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [hOout_open.mem_nhds hout] with q hq; exact hF3_eq_id_out q hq
    · have hev : F_3 =ᶠ[𝓝 p] fun q => e_big.symm (Φ_3.toAmbient.homeo 1 (e_big q)) := by
        filter_upwards [hObelt_open.mem_nhds hbelt] with q hq; dsimp only [F_3]; rw [if_pos hq]
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e_big p :=
        (contMDiffOn_of_mem_maximalAtlas he_big).contMDiffAt (e_big.open_source.mem_nhds hbelt.1)
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_3.toAmbient.homeo 1) (e_big p) :=
        Φ_3.contDiff_one.contMDiff.contMDiffAt
      have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e_big.symm (Φ_3.toAmbient.homeo 1 (e_big p)) :=
        (contMDiffOn_symm_of_mem_maximalAtlas he_big).contMDiffAt
          (e_big.open_target.mem_nhds (by rw [he_tgt]; exact ⟨hbelt.2.2.1, by nlinarith [hbelt.2.2.2.1], hbelt.2.2.2.2⟩))
      exact ((h3.comp p (h2.comp p h1)).congr_of_eventuallyEq hev).contMDiffWithinAt
  have hF3_inj : Set.InjOn F_3 O_3 := fun p₁ hp₁ p₂ hp₂ hEq => by
    by_cases h1 : p₁ ∈ O_belt <;> by_cases h2 : p₂ ∈ O_belt
    · dsimp only [F_3] at hEq; rw [if_pos h1, if_pos h2] at hEq
      have ht1 : Φ_3.toAmbient.homeo 1 (e_big p₁) ∈ e_big.target := by
        rw [he_tgt]; exact ⟨h1.2.2.1, by nlinarith [h1.2.2.2.1], h1.2.2.2.2⟩
      have ht2 : Φ_3.toAmbient.homeo 1 (e_big p₂) ∈ e_big.target := by
        rw [he_tgt]; exact ⟨h2.2.2.1, by nlinarith [h2.2.2.2.1], h2.2.2.2.2⟩
      exact e_big.injOn h1.1 h2.1 ((Φ_3.toAmbient.homeo 1).injective (e_big.symm.injOn ht1 ht2 hEq))
    · have hp₂_out : p₂ ∈ O_out := hp₂.resolve_right h2
      rw [hF3_eq_id_out p₂ hp₂_out] at hEq
      dsimp only [F_3] at hEq; rw [if_pos h1] at hEq
      have ht1 : Φ_3.toAmbient.homeo 1 (e_big p₁) ∈ e_big.target := by
        rw [he_tgt]; exact ⟨h1.2.2.1, by nlinarith [h1.2.2.2.1], h1.2.2.2.2⟩
      have hp₂_src : p₂ ∈ e_big.source := hEq ▸ e_big.map_target ht1
      have he2 : e_big p₂ = Φ_3.toAmbient.homeo 1 (e_big p₁) := by rw [← hEq, e_big.right_inv ht1]
      have hfix2 : Φ_3.toAmbient.homeo 1 (e_big p₂) = e_big p₂ := by
        have hnot3 : e_big p₂ ∉ K_3_hi := fun h3 => hp₂_out (Or.inr ⟨e_big p₂, h3, e_big.left_inv hp₂_src⟩)
        have hgt34 : (3 / 4 : ℝ) ^ 2 < e_big p₂ 0 ^ 2 + e_big p₂ 1 ^ 2 + e_big p₂ 2 ^ 2 := by
          by_contra hle; push Not at hle
          apply hp₂_out; left
          have hp_eq : p₂ = e_big.symm (e_big p₂) := (e_big.left_inv hp₂_src).symm
          rw [hp_eq, he_symm (e_big p₂) (by rw [← he_tgt]; exact e_big.map_source hp₂_src)]
          refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
          change ‖(2 * cT_b2' * ‖(WithLp.toLp 2 ![e_big p₂ 0, e_big p₂ 1, e_big p₂ 2] : Euc 3)‖) •
            WithLp.toLp 2 ![Real.cos (e_big p₂ 3), Real.sin (e_big p₂ 3)]‖ ≤ 2 * cT_b2'
          have hY_le : ‖(WithLp.toLp 2 ![e_big p₂ 0, e_big p₂ 1, e_big p₂ 2] : Euc 3)‖ ≤ 3 / 4 := by
            have hsq : ‖(WithLp.toLp 2 ![e_big p₂ 0, e_big p₂ 1, e_big p₂ 2] : Euc 3)‖ ^ 2 =
                e_big p₂ 0 ^ 2 + e_big p₂ 1 ^ 2 + e_big p₂ 2 ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring
            nlinarith [norm_nonneg (WithLp.toLp 2 ![e_big p₂ 0, e_big p₂ 1, e_big p₂ 2] : Euc 3)]
          have hu1 : ‖(WithLp.toLp 2 ![Real.cos (e_big p₂ 3), Real.sin (e_big p₂ 3)] : Euc 2)‖ = 1 := by
            have hsq : ‖(WithLp.toLp 2 ![Real.cos (e_big p₂ 3), Real.sin (e_big p₂ 3)] : Euc 2)‖ ^ 2 = 1 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
            nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (e_big p₂ 3), Real.sin (e_big p₂ 3)] : Euc 2)]
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), hu1, mul_one]
          nlinarith
        have hout_x : (99 / 64 : ℝ) ^ 2 < e_big p₂ 0 ^ 2 + e_big p₂ 1 ^ 2 + e_big p₂ 2 ^ 2 ∨ Real.pi / 4 < |e_big p₂ 3| := by
          by_contra hall; push Not at hall; exact hnot3 ⟨hgt34.le, hall.1, hall.2⟩
        exact h3_out 1 (e_big p₂) hout_x
      exact e_big.injOn h1.1 hp₂_src ((Φ_3.toAmbient.homeo 1).injective (he2.symm.trans hfix2.symm))
    · have hp₁_out : p₁ ∈ O_out := hp₁.resolve_right h1
      rw [hF3_eq_id_out p₁ hp₁_out] at hEq
      dsimp only [F_3] at hEq; rw [if_pos h2] at hEq
      have ht2 : Φ_3.toAmbient.homeo 1 (e_big p₂) ∈ e_big.target := by
        rw [he_tgt]; exact ⟨h2.2.2.1, by nlinarith [h2.2.2.2.1], h2.2.2.2.2⟩
      have hp₁_src : p₁ ∈ e_big.source := hEq.symm ▸ e_big.map_target ht2
      have he1 : e_big p₁ = Φ_3.toAmbient.homeo 1 (e_big p₂) := by rw [hEq, e_big.right_inv ht2]
      have hfix1 : Φ_3.toAmbient.homeo 1 (e_big p₁) = e_big p₁ := by
        have hnot3 : e_big p₁ ∉ K_3_hi := fun h3 => hp₁_out (Or.inr ⟨e_big p₁, h3, e_big.left_inv hp₁_src⟩)
        have hgt34 : (3 / 4 : ℝ) ^ 2 < e_big p₁ 0 ^ 2 + e_big p₁ 1 ^ 2 + e_big p₁ 2 ^ 2 := by
          by_contra hle; push Not at hle
          apply hp₁_out; left
          have hp_eq : p₁ = e_big.symm (e_big p₁) := (e_big.left_inv hp₁_src).symm
          rw [hp_eq, he_symm (e_big p₁) (by rw [← he_tgt]; exact e_big.map_source hp₁_src)]
          refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
          change ‖(2 * cT_b2' * ‖(WithLp.toLp 2 ![e_big p₁ 0, e_big p₁ 1, e_big p₁ 2] : Euc 3)‖) •
            WithLp.toLp 2 ![Real.cos (e_big p₁ 3), Real.sin (e_big p₁ 3)]‖ ≤ 2 * cT_b2'
          have hY_le : ‖(WithLp.toLp 2 ![e_big p₁ 0, e_big p₁ 1, e_big p₁ 2] : Euc 3)‖ ≤ 3 / 4 := by
            have hsq : ‖(WithLp.toLp 2 ![e_big p₁ 0, e_big p₁ 1, e_big p₁ 2] : Euc 3)‖ ^ 2 =
                e_big p₁ 0 ^ 2 + e_big p₁ 1 ^ 2 + e_big p₁ 2 ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring
            nlinarith [norm_nonneg (WithLp.toLp 2 ![e_big p₁ 0, e_big p₁ 1, e_big p₁ 2] : Euc 3)]
          have hu1 : ‖(WithLp.toLp 2 ![Real.cos (e_big p₁ 3), Real.sin (e_big p₁ 3)] : Euc 2)‖ = 1 := by
            have hsq : ‖(WithLp.toLp 2 ![Real.cos (e_big p₁ 3), Real.sin (e_big p₁ 3)] : Euc 2)‖ ^ 2 = 1 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
            nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (e_big p₁ 3), Real.sin (e_big p₁ 3)] : Euc 2)]
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), hu1, mul_one]
          nlinarith
        have hout_x : (99 / 64 : ℝ) ^ 2 < e_big p₁ 0 ^ 2 + e_big p₁ 1 ^ 2 + e_big p₁ 2 ^ 2 ∨ Real.pi / 4 < |e_big p₁ 3| := by
          by_contra hall; push Not at hall; exact hnot3 ⟨hgt34.le, hall.1, hall.2⟩
        exact h3_out 1 (e_big p₁) hout_x
      exact e_big.injOn hp₁_src h2.1 ((Φ_3.toAmbient.homeo 1).injective (hfix1.trans he1))
    · rw [hF3_eq_id_out p₁ (hp₁.resolve_right h1), hF3_eq_id_out p₂ (hp₂.resolve_right h2)] at hEq; exact hEq
  have hF3_imm : ∀ p ∈ O_3, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_3 p) ∘ F_3 ∘ (chartAt Euc4 p).symm) (chartAt Euc4 p p)) := fun p hp => by
    let chp := chartAt Euc4 p
    let chq := chartAt Euc4 (F_3 p)
    rcases hp with hout | hbelt
    · have hFp : F_3 p = p := hF3_eq_id_out p hout
      have hev : (chq ∘ F_3 ∘ chp.symm) =ᶠ[𝓝 (chp p)] id := by
        have h1 : ∀ᶠ z in 𝓝 (chp p), z ∈ chp.target := chp.open_target.mem_nhds (chp.map_source (mem_chart_source Euc4 p))
        have h2 : ∀ᶠ z in 𝓝 (chp p), chp.symm z ∈ O_out :=
          (chp.continuousOn_symm.continuousAt (chp.open_target.mem_nhds (chp.map_source (mem_chart_source Euc4 p)))).eventually
            (by rw [chp.left_inv (mem_chart_source Euc4 p)]; exact hOout_open.mem_nhds hout)
        filter_upwards [h1, h2] with z hz1 hz2
        change chartAt Euc4 (F_3 p) (F_3 (chp.symm z)) = z
        rw [hFp, hF3_eq_id_out _ hz2]; exact chp.right_inv hz1
      rw [hev.fderiv_eq, (hasFDerivAt_id (chp p)).fderiv]; exact Function.bijective_id
    · have ht_img : Φ_3.toAmbient.homeo 1 (e_big p) ∈ e_big.target := by
        rw [he_tgt]; exact ⟨hbelt.2.2.1, by nlinarith [hbelt.2.2.2.1], hbelt.2.2.2.2⟩
      have hFp_eq : F_3 p = e_big.symm (Φ_3.toAmbient.homeo 1 (e_big p)) := by dsimp only [F_3]; rw [if_pos hbelt]
      let g_inv : Euc4 → Euc4 := chp ∘ e_big.symm ∘ (Φ_3.toAmbient.homeo 1).symm ∘ e_big ∘ chq.symm
      have hfwd_cd : ContDiffAt ℝ ∞ (chq ∘ F_3 ∘ chp.symm) (chp p) := by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chp.symm (chp p) :=
          (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)).contMDiffAt
            (chp.open_target.mem_nhds (chp.map_source (mem_chart_source Euc4 p)))
        have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_3 (chp.symm (chp p)) := by
          rw [chp.left_inv (mem_chart_source Euc4 p)]; exact hF3_sm.contMDiffAt (hO3_open.mem_nhds (Or.inr hbelt))
        have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chq (F_3 (chp.symm (chp p))) :=
          (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (F_3 p))).contMDiffAt
            (chq.open_source.mem_nhds (by rw [chp.left_inv (mem_chart_source Euc4 p)]; exact mem_chart_source Euc4 (F_3 p)))
        exact contMDiffAt_iff_contDiffAt.mp (h3.comp (chp p) (h2.comp (chp p) h1))
      have hΦ3_symm_cd : ContDiffAt ℝ ∞ (Φ_3.toAmbient.homeo 1).symm (Φ_3.toAmbient.homeo 1 (e_big p)) := by
        let L := (LinearEquiv.ofBijective (fderiv ℝ (Φ_3.toAmbient.homeo 1) (e_big p)).toLinearMap
          (Φ_3.bijective_fderiv_one (e_big p))).toContinuousLinearEquiv
        have hfd : HasFDerivAt (Φ_3.toAmbient.homeo 1) (L : Euc4 →L[ℝ] Euc4) (e_big p) := by
          have : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (Φ_3.toAmbient.homeo 1) (e_big p) := ContinuousLinearMap.ext fun _ => rfl
          rw [this]; exact (Φ_3.contDiff_one.contDiffAt.differentiableAt (by simp)).hasFDerivAt
        let ph := Φ_3.contDiff_one.contDiffAt.toOpenPartialHomeomorph _ hfd (by simp)
        have h0s : e_big p ∈ ph.source := Φ_3.contDiff_one.contDiffAt.mem_toOpenPartialHomeomorph_source hfd (by simp)
        have h0t : Φ_3.toAmbient.homeo 1 (e_big p) ∈ ph.target := ph.map_source h0s
        have hcd_symm : ContDiffAt ℝ ∞ ph.symm (Φ_3.toAmbient.homeo 1 (e_big p)) :=
          ph.contDiffAt_symm h0t (by rwa [ph.left_inv h0s]) (by rwa [ph.left_inv h0s]; exact Φ_3.contDiff_one.contDiffAt)
        refine hcd_symm.congr_of_eventuallyEq ?_
        filter_upwards [ph.open_target.mem_nhds h0t] with y hy
        exact (Φ_3.toAmbient.homeo 1).injective (by rw [(Φ_3.toAmbient.homeo 1).apply_symm_apply]; exact (ph.right_inv hy).symm)
      have hinv_cd : ContDiffAt ℝ ∞ g_inv (chq (F_3 p)) := by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chq.symm (chq (F_3 p)) :=
          (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (F_3 p))).contMDiffAt
            (chq.open_target.mem_nhds (chq.map_source (mem_chart_source Euc4 (F_3 p))))
        have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e_big (chq.symm (chq (F_3 p))) :=
          (contMDiffOn_of_mem_maximalAtlas he_big).contMDiffAt
            (e_big.open_source.mem_nhds (by rw [chq.left_inv (mem_chart_source Euc4 (F_3 p)), hFp_eq]; exact e_big.map_target ht_img))
        have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_3.toAmbient.homeo 1).symm (e_big (chq.symm (chq (F_3 p)))) := by
          rw [chq.left_inv (mem_chart_source Euc4 (F_3 p)), hFp_eq, e_big.right_inv ht_img]
          exact contMDiffAt_iff_contDiffAt.mpr hΦ3_symm_cd
        have h4 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e_big.symm ((Φ_3.toAmbient.homeo 1).symm (e_big (chq.symm (chq (F_3 p))))) :=
          (contMDiffOn_symm_of_mem_maximalAtlas he_big).contMDiffAt (e_big.open_target.mem_nhds (by
            rw [chq.left_inv (mem_chart_source Euc4 (F_3 p)), hFp_eq, e_big.right_inv ht_img, (Φ_3.toAmbient.homeo 1).symm_apply_apply]
            exact e_big.map_source hbelt.1))
        have h5 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chp (e_big.symm ((Φ_3.toAmbient.homeo 1).symm (e_big (chq.symm (chq (F_3 p)))))) :=
          (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)).contMDiffAt (chp.open_source.mem_nhds (by
            rw [chq.left_inv (mem_chart_source Euc4 (F_3 p)), hFp_eq, e_big.right_inv ht_img,
                (Φ_3.toAmbient.homeo 1).symm_apply_apply, e_big.left_inv hbelt.1]
            exact mem_chart_source Euc4 p))
        exact contMDiffAt_iff_contDiffAt.mp (h5.comp (chq (F_3 p)) (h4.comp (chq (F_3 p))
          (h3.comp (chq (F_3 p)) (h2.comp (chq (F_3 p)) h1))))
      have hleft : (g_inv ∘ (chq ∘ F_3 ∘ chp.symm)) =ᶠ[𝓝 (chp p)] id := by
        have h1 : ∀ᶠ z in 𝓝 (chp p), z ∈ chp.target := chp.open_target.mem_nhds (chp.map_source (mem_chart_source Euc4 p))
        have h2 : ∀ᶠ z in 𝓝 (chp p), chp.symm z ∈ O_belt :=
          (chp.continuousOn_symm.continuousAt (chp.open_target.mem_nhds (chp.map_source (mem_chart_source Euc4 p)))).eventually
            (by rw [chp.left_inv (mem_chart_source Euc4 p)]; exact hObelt_open.mem_nhds hbelt)
        have h3 : ∀ᶠ z in 𝓝 (chp p), F_3 (chp.symm z) ∈ chq.source :=
          ((hF3_sm.continuousOn.continuousAt (hO3_open.mem_nhds (Or.inr hbelt))).comp
            (by rw [chp.left_inv (mem_chart_source Euc4 p)]; exact chp.continuousOn_symm.continuousAt
              (chp.open_target.mem_nhds (chp.map_source (mem_chart_source Euc4 p))))).eventually
            (by rw [chp.left_inv (mem_chart_source Euc4 p)]; exact chq.open_source.mem_nhds (mem_chart_source Euc4 (F_3 p)))
        filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
        dsimp only [Function.comp_apply, g_inv]
        rw [chq.left_inv hz3]
        have hFz : F_3 (chp.symm z) = e_big.symm (Φ_3.toAmbient.homeo 1 (e_big (chp.symm z))) := by
          dsimp only [F_3]; rw [if_pos hz2]
        rw [hFz, e_big.right_inv (by rw [he_tgt]; exact ⟨hz2.2.2.1, by nlinarith [hz2.2.2.2.1], hz2.2.2.2.2⟩),
            (Φ_3.toAmbient.homeo 1).symm_apply_apply, e_big.left_inv hz2.1, chp.right_inv hz1]
      have hpt : (chq ∘ F_3 ∘ chp.symm) (chp p) = chq (F_3 p) := by
        dsimp only [Function.comp_apply]; rw [chp.left_inv (mem_chart_source Euc4 p)]
      have hcomp := fderiv_comp (chp p) (by rw [hpt]; exact hinv_cd.differentiableAt (by simp))
        (hfwd_cd.differentiableAt (by simp))
      have hid : fderiv ℝ (g_inv ∘ (chq ∘ F_3 ∘ chp.symm)) (chp p) = ContinuousLinearMap.id ℝ Euc4 := by
        rw [hleft.fderiv_eq, (hasFDerivAt_id (chp p)).fderiv]
      have hinj : Function.Injective (fderiv ℝ (chq ∘ F_3 ∘ chp.symm) (chp p)) := fun a b hEq => by
        have h1 := congrArg (fderiv ℝ g_inv ((chq ∘ F_3 ∘ chp.symm) (chp p))) hEq
        change ((fderiv ℝ g_inv _).comp (fderiv ℝ (chq ∘ F_3 ∘ chp.symm) (chp p))) a =
          ((fderiv ℝ g_inv _).comp (fderiv ℝ (chq ∘ F_3 ∘ chp.symm) (chp p))) b at h1
        rw [← hcomp, hid] at h1; exact h1
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  -- Step 6: Verify `F_sl := F_3 ∘ Ψ_12.homeo 1` maps `att_a.core` into `U_blk \ (Z_other ∪ B_tube)` inside open `W_safe`!
  let F_sl : M → M := F_3 ∘ Ψ_12.toGlobal.homeo 1
  let W_0 : Set M := (Ψ_12.toGlobal.homeo 1) ⁻¹' O_3
  have hW0_open : IsOpen W_0 := hO3_open.preimage (Ψ_12.toGlobal.homeo 1).continuous
  let W_safe : Set M := W_0 ∩ (F_sl ⁻¹' (U_blk \ (Z_other ∪ B_tube)))
  have hWsafe_open : IsOpen W_safe := by
    have hFsl_cont : ContinuousOn F_sl W_0 :=
      hF3_sm.continuousOn.comp (Ψ_12.toGlobal.homeo 1).continuous.continuousOn fun _ hx => hx
    exact hFsl_cont.isOpen_inter_preimage hW0_open (hU_open.sdiff (hZ_cl.union hBtube_cpt.isClosed))
  -- Check EVERY `θ : SphereS2` has `att_a.core θ ∈ W_safe` (and track its exact image!):
  have hcore_good : ∀ θ : SphereS2,
      let p₂ := Ψ_12.toGlobal.homeo 1 (att_a.core θ)
      p₂ ∈ O_3 ∧ F_sl (att_a.core θ) ∈ U_blk \ (Z_other ∪ B_tube) ∧
      ((p₂ ∈ O_out ∧ F_sl (att_a.core θ) = p₂) ∨
       (∃ x ∈ beltAnnDom, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 ∧ |x 3| ≤ 1 / 4 ∧
          p₂ = e_big.symm x ∧ Φ_3.toAmbient.homeo 1 x ∈ beltAnnDom ∧
          F_sl (att_a.core θ) = e_big.symm (Φ_3.toAmbient.homeo 1 x) ∧
          ((∃ u ∈ Metric.ball (0 : Euc 2) (3 / 256),
              θ.1 = sphereLocalParam4D θ_min (h_cap u) ∧
              Φ_3.toAmbient.homeo 1 x = WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0,
                (3 / 2 : ℝ) * capRayMap u 1, (3 / 2 : ℝ) * capRayMap u 2, 0]) ∨
           ((3 / 2 : ℝ) ^ 2 ≤ (Φ_3.toAmbient.homeo 1 x) 0 ^ 2 + (Φ_3.toAmbient.homeo 1 x) 1 ^ 2 +
              (Φ_3.toAmbient.homeo 1 x) 2 ^ 2 ∧
            (Φ_3.toAmbient.homeo 1 x) 0 ^ 2 + (Φ_3.toAmbient.homeo 1 x) 1 ^ 2 +
              (Φ_3.toAmbient.homeo 1 x) 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 ∧
            |(Φ_3.toAmbient.homeo 1 x) 3| ≤ 1 / 4 ∧ 0 < (Φ_3.toAmbient.homeo 1 x) 2)))) := fun θ => by
    intro p₂
    have hp2_not_Btube : p₂ ∉ B_tube := fun hbt => by
      have hfix := hΨ12_fix 1 p₂ (fun hK => Set.disjoint_left.mp hK12_disj_tube hK hbt)
      have ha_eq : att_a.core θ = p₂ := (Ψ_12.toGlobal.homeo 1).injective (hfix.symm)
      exact Set.disjoint_left.mp hdisj_ab ⟨θ, ha_eq⟩ (by rcases hbt with ⟨q, _, rfl⟩; exact ⟨q, rfl⟩)
    have hp2_U : p₂ ∈ U_blk := by
      by_cases hK : att_a.core θ ∈ K_12
      · by_contra hnotU
        have hnotK : p₂ ∉ K_12 := fun h => hnotU (hK12_U h)
        have hEq := (Ψ_12.toGlobal.homeo 1).injective (hΨ12_fix 1 p₂ hnotK)
        exact hnotK (hEq ▸ hK)
      · rw [show p₂ = att_a.core θ from hΨ12_fix 1 (att_a.core θ) hK]; exact ha_U ⟨θ, rfl⟩
    have hp2_notZ : p₂ ∉ Z_other := fun hZ => by
      have hfix := hΨ12_fix 1 p₂ (fun hK => Set.disjoint_left.mp hK12_Zother hK hZ)
      have ha_eq : att_a.core θ = p₂ := (Ψ_12.toGlobal.homeo 1).injective hfix.symm
      exact Set.disjoint_left.mp hZ_disj_a ⟨θ, ha_eq⟩ hZ
    by_cases hp2_out : p₂ ∈ O_out
    · have hF_eq : F_sl (att_a.core θ) = p₂ := hF3_eq_id_out p₂ hp2_out
      refine ⟨Or.inl hp2_out, ?_, Or.inl ⟨hp2_out, hF_eq⟩⟩
      rw [hF_eq]; exact ⟨hp2_U, fun h => h.elim hp2_notZ hp2_not_Btube⟩
    · have hp2_K3 : p₂ ∈ K_3_M := by by_contra hnot; exact hp2_out hnot
      have hp2_hi : p₂ ∈ e_big.symm '' K_3_hi := hp2_K3.resolve_left hp2_not_Btube
      rcases hp2_hi with ⟨x, hx3, hpx⟩
      have hx_dom : x ∈ beltAnnDom := hK3hi_sub hx3
      have hx_domR : x ∈ beltAnnDomOf R_big := hK3hi_subR hx3
      have hHit : Ψ_2.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 (att_a.core θ)) = e_big.symm x := by
        rw [← hΨ12_one]; exact hpx.symm
      -- Notice `x ∈ K_2_euc`, so `|x 3| ≤ 1 / 4`! (Because `A_3` avoids `{‖Y‖ ≤ 2}`!)
      have hx_abs3 : |x 3| ≤ 1 / 4 := by
        have hxK2 : x ∈ K_2_euc := by
          by_contra hnotK2
          have hp2_notK2 : e_big.symm x ∉ K_2 := fun ⟨y, hy, hyEq⟩ =>
            hnotK2 ((e_big.symm.injOn (by rw [he_tgt]; exact hK2_sub hy) (by rw [he_tgt]; exact hx_domR) hyEq) ▸ hy)
          have hfix2 := hΨ2_fix 1 (e_big.symm x) hp2_notK2
          have h1 : Ψ_1.toGlobal.homeo 1 (att_a.core θ) = e_big.symm x :=
            (Ψ_2.toGlobal.homeo 1).injective (hHit.trans hfix2.symm)
          exact hA3_out2_B x hx_domR (by nlinarith [hx3.2.1]) ⟨att_a.core θ, ⟨θ, rfl⟩, h1⟩
        exact (hK2_geom x hxK2).2
      have hdich := hΦ2_dich θ x hx_domR hx3.2.1 hx3.2.2 hHit
      have h3_props : Φ_3.toAmbient.homeo 1 x ∈ beltAnnDom ∧
          (3 / 2 : ℝ) ^ 2 ≤ (Φ_3.toAmbient.homeo 1 x) 0 ^ 2 + (Φ_3.toAmbient.homeo 1 x) 1 ^ 2 + (Φ_3.toAmbient.homeo 1 x) 2 ^ 2 ∧
          ((∃ u ∈ Metric.ball (0 : Euc 2) (3 / 256),
              θ.1 = sphereLocalParam4D θ_min (h_cap u) ∧
              Φ_3.toAmbient.homeo 1 x = WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0,
                (3 / 2 : ℝ) * capRayMap u 1, (3 / 2 : ℝ) * capRayMap u 2, 0]) ∨
           ((3 / 2 : ℝ) ^ 2 ≤ (Φ_3.toAmbient.homeo 1 x) 0 ^ 2 + (Φ_3.toAmbient.homeo 1 x) 1 ^ 2 +
              (Φ_3.toAmbient.homeo 1 x) 2 ^ 2 ∧
            (Φ_3.toAmbient.homeo 1 x) 0 ^ 2 + (Φ_3.toAmbient.homeo 1 x) 1 ^ 2 +
              (Φ_3.toAmbient.homeo 1 x) 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 ∧
            |(Φ_3.toAmbient.homeo 1 x) 3| ≤ 1 / 4 ∧ 0 < (Φ_3.toAmbient.homeo 1 x) 2)) := by
        rcases hdich with ⟨u, hu16, hθu, hxu⟩ | ⟨hx2_ge, hnot_dent⟩
        · rw [hxu]
          by_cases hu_ball : ‖u‖ < 3 / 256
          · have hu_m : u ∈ Metric.ball (0 : Euc 2) (3 / 256) := by rwa [Metric.mem_ball, dist_zero_right]
            have hcap := h3_cap u hu_m
            have hsph := capRayMap_mem_sphere (u := u) (by
              have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
              nlinarith [norm_nonneg u])
            have hsq1 : capRayMap u 0 ^ 2 + capRayMap u 1 ^ 2 + capRayMap u 2 ^ 2 = 1 := by
              have h1 := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp hsph)
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1; simpa [Real.norm_eq_abs, sq_abs] using h1
            rw [hcap]
            refine ⟨⟨by simp; nlinarith, by simp; nlinarith, by simp; positivity⟩, by simp; nlinarith,
              Or.inl ⟨u, hu_m, hθu, rfl⟩⟩
          · push Not at hu_ball
            have hsk := h3_skirt u hu16 hu_ball
            refine ⟨⟨by nlinarith [hsk.1], by nlinarith [hsk.2.1], by rw [hsk.2.2.1, abs_zero]; positivity⟩,
              hsk.1, Or.inr ⟨hsk.1, hsk.2.1, by rw [hsk.2.2.1, abs_zero]; norm_num, hsk.2.2.2⟩⟩
        · have hup := h3_upper x hx3.2.1 hx_abs3 hx2_ge hnot_dent
          refine ⟨⟨by nlinarith [hup.1], by nlinarith [hup.2.1], by rw [hup.2.2.1]; linarith [Real.two_le_pi]⟩,
            hup.1, Or.inr ⟨hup.1, hup.2.1, by rw [hup.2.2.1]; exact hx_abs3, hup.2.2.2⟩⟩
      have hp2_belt : p₂ ∈ O_belt := ⟨hpx ▸ e_big.map_target (by rw [he_tgt]; exact hx_domR), by
        rw [← hpx, e_big.right_inv (by rw [he_tgt]; exact hx_domR)]; exact ⟨hx_dom, h3_props.1⟩⟩
      have hF_eq : F_sl (att_a.core θ) = e_big.symm (Φ_3.toAmbient.homeo 1 x) := by
        change F_3 p₂ = _; dsimp only [F_3]; rw [if_pos hp2_belt, ← hpx, e_big.right_inv (by rw [he_tgt]; exact hx_domR)]
      have hy_domR : Φ_3.toAmbient.homeo 1 x ∈ beltAnnDomOf R_big :=
        ⟨h3_props.1.1, by nlinarith [h3_props.1.2.1], h3_props.1.2.2⟩
      have hF_not_Btube : F_sl (att_a.core θ) ∉ B_tube := by
        rw [hF_eq, he_symm _ hy_domR]
        rintro ⟨⟨θ', v'⟩, ⟨_, hv'⟩, hEq⟩
        have hv_eq := congrArg (fun p : SphereS2 × ClosedD2 => ‖p.2.1‖) (hb_inj hEq)
        set y := Φ_3.toAmbient.homeo 1 x
        have hu1 : ‖(WithLp.toLp 2 ![Real.cos (y 3), Real.sin (y 3)] : Euc 2)‖ = 1 := by
          have hsq : ‖(WithLp.toLp 2 ![Real.cos (y 3), Real.sin (y 3)] : Euc 2)‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (y 3), Real.sin (y 3)] : Euc 2)]
        have hY_ge : 3 / 2 ≤ ‖(WithLp.toLp 2 ![y 0, y 1, y 2] : Euc 3)‖ := by
          have hsq : ‖(WithLp.toLp 2 ![y 0, y 1, y 2] : Euc 3)‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring
          nlinarith [norm_nonneg (WithLp.toLp 2 ![y 0, y 1, y 2] : Euc 3), h3_props.2.1]
        dsimp only at hv_eq
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), hu1, mul_one] at hv_eq
        nlinarith
      refine ⟨Or.inr hp2_belt, ⟨hb_U (hF_eq ▸ he_in_b2 _ hy_domR),
        fun h => h.elim (fun hZ => Set.disjoint_left.mp hZ_disj_b (hF_eq ▸ he_in_b2 _ hy_domR) hZ) hF_not_Btube⟩,
        Or.inr ⟨x, hx_dom, hx3.2.1, hx_abs3, hpx.symm, h3_props.1, hF_eq, h3_props.2.2⟩⟩
  -- Shrink `ρ_a` so `att_a.framing '' (S² × closedBall 0 (2 * ρ_a)) ⊆ W_safe`!
  have hρa_ex : ∃ ρ_a > 0, 2 * ρ_a ≤ 1 ∧ ∀ (θ : SphereS2) (v : Euc 2), ‖v‖ ≤ 2 * ρ_a →
      att_a.framing (θ, ⟨v, mem_closedBall_zero_iff.mpr (by linarith)⟩) ∈ W_safe := by
    let O : Set (SphereS2 × ClosedD2) := att_a.framing ⁻¹' W_safe
    have hO_op : IsOpen O := hWsafe_open.preimage att_a.framing.continuous
    have hcov : ∀ θ : SphereS2, ∃ r > 0, Metric.ball θ r ×ˢ Metric.ball (0 : ClosedD2) r ⊆ O := fun θ => by
      have hm : att_a.core θ ∈ W_safe := ⟨(hcore_good θ).1, (hcore_good θ).2.1⟩
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hO_op (θ, 0) hm
      exact ⟨r, hr, fun p hp => hsub (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball.mp hp.1, Metric.mem_ball.mp hp.2⟩)⟩
    obtain ⟨S_fin, hS_cov⟩ := isCompact_univ.elim_finite_subcover
      (fun θ : SphereS2 => Metric.ball θ (Classical.choose (hcov θ))) (fun _ => Metric.isOpen_ball)
      (fun θ _ => mem_iUnion.mpr ⟨θ, Metric.mem_ball_self (Classical.choose_spec (hcov θ)).1⟩)
    let r_c : ℝ := min (1 / 2) (if hne : S_fin.Nonempty then (S_fin.inf' hne fun θ => Classical.choose (hcov θ)) / 4 else 1 / 4)
    have hrc_p : 0 < r_c := lt_min (by norm_num) (by
      split_ifs with hne
      · exact div_pos ((Finset.lt_inf'_iff hne).mpr fun θ _ => (Classical.choose_spec (hcov θ)).1) (by norm_num)
      · norm_num)
    refine ⟨r_c, hrc_p, by linarith [min_le_left (1 / 2 : ℝ) _], fun θ v hv => ?_⟩
    rcases mem_iUnion₂.mp (hS_cov (Set.mem_univ θ)) with ⟨θ₀, hθ₀S, hθ_b⟩
    have hv_b : (⟨v, mem_closedBall_zero_iff.mpr (by linarith [min_le_left (1 / 2 : ℝ) _])⟩ : ClosedD2) ∈
        Metric.ball (0 : ClosedD2) (Classical.choose (hcov θ₀)) := by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right]
      have hle : r_c ≤ Classical.choose (hcov θ₀) / 4 := by
        refine (min_le_right _ _).trans ?_
        rw [dite_eq_left ⟨θ₀, hθ₀S⟩]
        exact div_le_div_of_nonneg_right (Finset.inf'_le _ hθ₀S) (by norm_num)
      linarith [(Classical.choose_spec (hcov θ₀)).1]
    exact (Classical.choose_spec (hcov θ₀)).2 ⟨hθ_b, hv_b⟩
  obtain ⟨ρ_a, hρa_pos, h2ρa_le1, hρa_W⟩ := hρa_ex
  -- Step 7: Build `att_a'` via `pushForwardAnnularSphere4D`!
  have hFsl_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_sl W_safe :=
    hF3_sm.comp Ψ_12.contMDiff_one.contMDiffOn fun _ hx => hx.1
  have hFsl_inj : Set.InjOn F_sl W_safe := fun p₁ hp₁ p₂ hp₂ hEq =>
    (Ψ_12.toGlobal.homeo 1).injective (hF3_inj hp₁.1 hp₂.1 hEq)
  have hFsl_imm : ∀ p ∈ W_safe,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F_sl p) ∘ F_sl ∘ (chartAt Euc4 p).symm) (chartAt Euc4 p p)) :=
    fun p hp => by
      let q := Ψ_12.toGlobal.homeo 1 p
      let chp := chartAt Euc4 p
      let chq := chartAt Euc4 q
      let chr := chartAt Euc4 (F_3 q)
      let G1 : Euc4 → Euc4 := chq ∘ Ψ_12.toGlobal.homeo 1 ∘ chp.symm
      let G2 : Euc4 → Euc4 := chr ∘ F_3 ∘ chq.symm
      have hev : (chr ∘ F_sl ∘ chp.symm) =ᶠ[𝓝 (chp p)] G2 ∘ G1 := by
        have hcont : ContinuousAt (fun z => Ψ_12.toGlobal.homeo 1 (chp.symm z)) (chp p) :=
          (Ψ_12.toGlobal.homeo 1).continuous.continuousAt.comp
            (chp.continuousOn_symm.continuousAt (chp.open_target.mem_nhds (chp.map_source (mem_chart_source Euc4 p))))
        filter_upwards [hcont.eventually (by rw [chp.left_inv (mem_chart_source Euc4 p)]; exact chq.open_source.mem_nhds (mem_chart_source Euc4 q))] with z hz
        change chr (F_3 (Ψ_12.toGlobal.homeo 1 (chp.symm z))) = chr (F_3 (chq.symm (chq (Ψ_12.toGlobal.homeo 1 (chp.symm z)))))
        rw [chq.left_inv hz]
      have hG1_cd : ContDiffAt ℝ ∞ G1 (chp p) := by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chp.symm (chp p) :=
          (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)).contMDiffAt
            (chp.open_target.mem_nhds (chp.map_source (mem_chart_source Euc4 p)))
        have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Ψ_12.toGlobal.homeo 1) (chp.symm (chp p)) :=
          Ψ_12.contMDiff_one.contMDiffAt
        have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chq (Ψ_12.toGlobal.homeo 1 (chp.symm (chp p))) :=
          (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q)).contMDiffAt
            (chq.open_source.mem_nhds (by rw [chp.left_inv (mem_chart_source Euc4 p)]; exact mem_chart_source Euc4 q))
        exact contMDiffAt_iff_contDiffAt.mp (h3.comp (chp p) (h2.comp (chp p) h1))
      have hG1_pt : G1 (chp p) = chq q := by
        change chq (Ψ_12.toGlobal.homeo 1 (chp.symm (chp p))) = chq q; rw [chp.left_inv (mem_chart_source Euc4 p)]
      have hG2_cd : ContDiffAt ℝ ∞ G2 (chq q) := by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chq.symm (chq q) :=
          (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q)).contMDiffAt
            (chq.open_target.mem_nhds (chq.map_source (mem_chart_source Euc4 q)))
        have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_3 (chq.symm (chq q)) := by
          rw [chq.left_inv (mem_chart_source Euc4 q)]; exact hF3_sm.contMDiffAt (hO3_open.mem_nhds hp.1)
        have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chr (F_3 (chq.symm (chq q))) :=
          (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (F_3 q))).contMDiffAt
            (chr.open_source.mem_nhds (by rw [chq.left_inv (mem_chart_source Euc4 q)]; exact mem_chart_source Euc4 (F_3 q)))
        exact contMDiffAt_iff_contDiffAt.mp (h3.comp (chq q) (h2.comp (chq q) h1))
      have hG1_bij : Function.Bijective (fderiv ℝ G1 (chp p)) := by
        let G1inv : Euc4 → Euc4 := chp ∘ (Ψ_12.toGlobal.homeo 1).symm ∘ chq.symm
        have hinv_cd : ContDiffAt ℝ ∞ G1inv (chq q) := by
          have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chq.symm (chq q) :=
            (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q)).contMDiffAt
              (chq.open_target.mem_nhds (chq.map_source (mem_chart_source Euc4 q)))
          have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Ψ_12.toGlobal.homeo 1).symm (chq.symm (chq q)) :=
            Ψ_12.contMDiff_one_symm.contMDiffAt
          have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chp ((Ψ_12.toGlobal.homeo 1).symm (chq.symm (chq q))) :=
            (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)).contMDiffAt
              (chp.open_source.mem_nhds (by rw [chq.left_inv (mem_chart_source Euc4 q), (Ψ_12.toGlobal.homeo 1).symm_apply_apply]; exact mem_chart_source Euc4 p))
          exact contMDiffAt_iff_contDiffAt.mp (h3.comp (chq q) (h2.comp (chq q) h1))
        have hleft : (G1inv ∘ G1) =ᶠ[𝓝 (chp p)] id := by
          have h1 : ∀ᶠ z in 𝓝 (chp p), z ∈ chp.target := chp.open_target.mem_nhds (chp.map_source (mem_chart_source Euc4 p))
          have h2 : ∀ᶠ z in 𝓝 (chp p), Ψ_12.toGlobal.homeo 1 (chp.symm z) ∈ chq.source :=
            ((Ψ_12.toGlobal.homeo 1).continuous.continuousAt.comp
              (chp.continuousOn_symm.continuousAt (chp.open_target.mem_nhds (chp.map_source (mem_chart_source Euc4 p))))).eventually
              (by rw [chp.left_inv (mem_chart_source Euc4 p)]; exact chq.open_source.mem_nhds (mem_chart_source Euc4 q))
          filter_upwards [h1, h2] with z hz1 hz2
          dsimp only [Function.comp_apply, G1inv, G1]
          rw [chq.left_inv hz2, (Ψ_12.toGlobal.homeo 1).symm_apply_apply, chp.right_inv hz1]
        have hcomp := fderiv_comp (chp p) (by rw [hG1_pt]; exact hinv_cd.differentiableAt (by simp))
          (hG1_cd.differentiableAt (by simp))
        have hid : fderiv ℝ (G1inv ∘ G1) (chp p) = ContinuousLinearMap.id ℝ Euc4 := by
          rw [hleft.fderiv_eq, (hasFDerivAt_id (chp p)).fderiv]
        have hinj : Function.Injective (fderiv ℝ G1 (chp p)) := fun a b hEq => by
          have h1 := congrArg (fderiv ℝ G1inv (G1 (chp p))) hEq
          change ((fderiv ℝ G1inv (G1 (chp p))).comp (fderiv ℝ G1 (chp p))) a =
            ((fderiv ℝ G1inv (G1 (chp p))).comp (fderiv ℝ G1 (chp p))) b at h1
          rw [← hcomp, hid] at h1; exact h1
        exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      rw [hev.fderiv_eq, fderiv_comp (chp p) (by rw [hG1_pt]; exact hG2_cd.differentiableAt (by simp))
        (hG1_cd.differentiableAt (by simp)), hG1_pt]
      exact (hF3_imm q hp.1).comp hG1_bij
  let pf := pushForwardAnnularSphere4D att_a ha_inj ha_reg hWsafe_open F_sl hFsl_sm hFsl_inj hFsl_imm
    hρa_pos h2ρa_le1 hρa_W
  let att_a' : AnnularCInfFramedSphere M ∅ := pf.1
  have hatt_a'_fr : ∀ (θ : SphereS2) (v : ClosedD2),
      att_a'.framing (θ, v) = F_sl (att_a.framing (θ, ⟨ρ_a • v.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρa_pos]; nlinarith [mem_closedBall_zero_iff.mp v.2])⟩)) :=
    pf.2.1
  have hatt_a'_core : ∀ θ : SphereS2, att_a'.core θ = F_sl (att_a.core θ) := fun θ => by
    change att_a'.framing (θ, 0) = _
    rw [hatt_a'_fr θ 0]; congr 2; apply Prod.ext rfl (Subtype.ext (by simp))
  -- Step 8: Verify algebraic intersection formula against every `T i` via `annularSphereAlgInter_single_slide_cap_4d`!
  let v_sh : Euc 2 := WithLp.toLp 2 ![3 * cT_b2', 0]
  have hvsh_norm : ‖v_sh‖ = 3 * cT_b2' := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [v_sh, abs_of_pos hcT_pos]
  have hvsh_lt_tr : ‖v_sh‖ < ρ_tr := by rw [hvsh_norm]; linarith [min_le_right (1 / 4 : ℝ) (ρ_tr / 4)]
  have hvsh_ball : ‖v_sh‖ + cT_b2' ≤ 1 := by rw [hvsh_norm]; linarith
  let g_shift : AnnularCInfFramedSphere M ∅ := att_b2.shiftFrameStep2 v_sh cT_b2' hcT_pos hvsh_ball
  have hg_inj : Function.Injective g_shift.core := fun w₁ w₂ hEq =>
    congrArg Prod.fst (hb_inj hEq)
  have hcap_eq_g : ∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256),
      att_a'.core ⟨sphereLocalParam4D θ_min (h_cap u), sphereLocalParam4D_mem_sphere θ_min (h_cap u)⟩ =
        g_shift.core ⟨capRayMap u, capRayMap_mem_sphere (by
          rw [Metric.mem_ball, dist_zero_right] at *
          have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg u])⟩ := fun u hu => by
    rw [hatt_a'_core]
    have hu16 : u ∈ Metric.closedBall (0 : Euc 2) (1 / 16) := by
      rw [Metric.mem_ball, dist_zero_right] at hu; rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have h2u : Ψ_12.toGlobal.homeo 1 (att_a.core ⟨sphereLocalParam4D θ_min (h_cap u),
        sphereLocalParam4D_mem_sphere θ_min (h_cap u)⟩) = e_big.symm (WithLp.toLp 2 ![u 0, u 1, 13 / 8, 0]) := by
      rw [hΨ12_one]; exact hΦ2_cap u hu16
    let xu : Euc4 := WithLp.toLp 2 ![u 0, u 1, 13 / 8, 0]
    have hxu_ann : xu ∈ beltAnnDom := by
      have hsq : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      rw [Metric.mem_ball, dist_zero_right] at hu
      exact ⟨by simp [xu]; nlinarith, by simp [xu]; nlinarith, by simp [xu]; positivity⟩
    have hxu_domR : xu ∈ beltAnnDomOf R_big := ⟨hxu_ann.1, by nlinarith [hxu_ann.2.1], hxu_ann.2.2⟩
    have hcap3 := h3_cap u hu
    have hsph := capRayMap_mem_sphere (u := u) (by
      rw [Metric.mem_ball, dist_zero_right] at hu
      have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg u])
    have hsq1 : capRayMap u 0 ^ 2 + capRayMap u 1 ^ 2 + capRayMap u 2 ^ 2 = 1 := by
      have h1 := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp hsph)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1; simpa [Real.norm_eq_abs, sq_abs] using h1
    have h3u_ann : Φ_3.toAmbient.homeo 1 xu ∈ beltAnnDom := by
      rw [hcap3]; exact ⟨by simp; nlinarith, by simp; nlinarith, by simp; positivity⟩
    have h3u_domR : Φ_3.toAmbient.homeo 1 xu ∈ beltAnnDomOf R_big := ⟨h3u_ann.1, by nlinarith [h3u_ann.2.1], h3u_ann.2.2⟩
    have hbelt_u : e_big.symm xu ∈ O_belt := ⟨e_big.map_target (by rw [he_tgt]; exact hxu_domR), by
      rw [e_big.right_inv (by rw [he_tgt]; exact hxu_domR)]; exact ⟨hxu_ann, h3u_ann⟩⟩
    change F_3 (Ψ_12.toGlobal.homeo 1 _) = _
    rw [h2u]; dsimp only [F_3]; rw [if_pos hbelt_u, e_big.right_inv (by rw [he_tgt]; exact hxu_domR),
        he_symm _ h3u_domR]
    dsimp only [g_shift, AnnularCInfFramedSphere.shiftFrameStep2, AnnularCInfFramedSphere.core]
    congr 1; apply Prod.ext <;> apply Subtype.ext <;> ext j
    · rw [hcap3]
      have hnorm : ‖(WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0, (3 / 2 : ℝ) * capRayMap u 1, (3 / 2 : ℝ) * capRayMap u 2] : Euc 3)‖ = 3 / 2 := by
        have hsq : ‖(WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0, (3 / 2 : ℝ) * capRayMap u 1, (3 / 2 : ℝ) * capRayMap u 2] : Euc 3)‖ ^ 2 = (3 / 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; nlinarith
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0, (3 / 2 : ℝ) * capRayMap u 1, (3 / 2 : ℝ) * capRayMap u 2] : Euc 3)]
      fin_cases j <;> simp [hnorm, PiLp.smul_apply] <;> ring
    · rw [hcap3]
      have hnorm : ‖(WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0, (3 / 2 : ℝ) * capRayMap u 1, (3 / 2 : ℝ) * capRayMap u 2] : Euc 3)‖ = 3 / 2 := by
        have hsq : ‖(WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0, (3 / 2 : ℝ) * capRayMap u 1, (3 / 2 : ℝ) * capRayMap u 2] : Euc 3)‖ ^ 2 = (3 / 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; nlinarith
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0, (3 / 2 : ℝ) * capRayMap u 1, (3 / 2 : ℝ) * capRayMap u 2] : Euc 3)]
      fin_cases j <;> simp [hnorm, v_sh, PiLp.smul_apply] <;> ring
  refine ⟨Ψ_12, K_12, cT_b2', Φ_3, ρ_a, att_a', hK12_cpt, hK12_U, hK12_Zother, hcT_pos, hcT4_le1,
    hK12_disj_tube, hΨ12_fix, h3_out, hρa_pos, h2ρa_le1, pf.2.2.1, pf.2.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨θ, v⟩, rfl⟩
    rw [hatt_a'_fr θ v]
    exact (hρa_W θ (ρ_a • v.1) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρa_pos]; nlinarith [mem_closedBall_zero_iff.mp v.2])).2.1
  · rw [Set.disjoint_left]; rintro _ ⟨⟨θ, v⟩, rfl⟩ hZ
    rw [hatt_a'_fr θ v] at hZ
    exact (hρa_W θ (ρ_a • v.1) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρa_pos]; nlinarith [mem_closedBall_zero_iff.mp v.2])).2.2 (Or.inl hZ)
  · rw [Set.disjoint_left]; rintro _ ⟨⟨θ, v⟩, rfl⟩ hB
    rw [hatt_a'_fr θ v] at hB
    exact (hρa_W θ (ρ_a • v.1) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρa_pos]; nlinarith [mem_closedBall_zero_iff.mp v.2])).2.2 (Or.inr hB)
  · -- Exact 2-case `beltMap` bridge on `(θ, v) ∈ SphereS2 × ClosedD2`:
    intro θ v p₀ p₂
    have hp0_W : p₀ ∈ W_safe := hρa_W θ (ρ_a • v.1) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρa_pos]; nlinarith [mem_closedBall_zero_iff.mp v.2])
    have hp2_not_Cb : p₂ ∉ att_b2.framing '' (Set.univ ×ˢ {w : ClosedD2 | ‖w.1‖ ≤ cT_b2'}) := fun ⟨⟨θ', w'⟩, ⟨_, hw'⟩, hEq⟩ => by
      have hp2_Btube : p₂ ∈ B_tube := ⟨(θ', w'), ⟨trivial, by linarith⟩, hEq⟩
      rcases hp0_W.1 with hout | hbelt
      · exact hout (Or.inl hp2_Btube)
      · have h2 := he_symm (e_big p₂) (hVbelt_subR hbelt.2)
        rw [e_big.left_inv hbelt.1] at h2
        have hv_eq := congrArg (fun q : SphereS2 × ClosedD2 => ‖q.2.1‖) (hb_inj (h2.symm.trans hEq.symm))
        have hu1 : ‖(WithLp.toLp 2 ![Real.cos (e_big p₂ 3), Real.sin (e_big p₂ 3)] : Euc 2)‖ = 1 := by
          have hsq : ‖(WithLp.toLp 2 ![Real.cos (e_big p₂ 3), Real.sin (e_big p₂ 3)] : Euc 2)‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (e_big p₂ 3), Real.sin (e_big p₂ 3)] : Euc 2)]
        have hY_gt : 1 / 2 < ‖(WithLp.toLp 2 ![e_big p₂ 0, e_big p₂ 1, e_big p₂ 2] : Euc 3)‖ := by
          have hsq : ‖(WithLp.toLp 2 ![e_big p₂ 0, e_big p₂ 1, e_big p₂ 2] : Euc 3)‖ ^ 2 =
              e_big p₂ 0 ^ 2 + e_big p₂ 1 ^ 2 + e_big p₂ 2 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring
          nlinarith [norm_nonneg (WithLp.toLp 2 ![e_big p₂ 0, e_big p₂ 1, e_big p₂ 2] : Euc 3), hbelt.2.1.1]
        dsimp only at hv_eq
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), hu1, mul_one] at hv_eq
        nlinarith
    refine ⟨hp2_not_Cb, ?_⟩
    rcases hp0_W.1 with hout | hbelt
    · left
      refine ⟨by rw [hatt_a'_fr θ v]; exact hF3_eq_id_out p₂ hout, fun x hx_ann hx99 hx3 hEq => ?_⟩
      have hx_domR : x ∈ beltAnnDomOf R_big := ⟨hx_ann.1, by nlinarith [hx_ann.2.1], hx_ann.2.2⟩
      rw [← he_symm_ext x hx_domR] at hEq
      by_cases hx34 : (3 / 4 : ℝ) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
      · exact hout (Or.inr ⟨x, ⟨hx34, hx99, hx3⟩, hEq.symm⟩)
      · push Not at hx34
        apply hout; left; rw [hEq, he_symm x hx_domR]
        refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
        change ‖(2 * cT_b2' * ‖(WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)‖) •
          WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)]‖ ≤ 2 * cT_b2'
        have hY_le : ‖(WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)‖ ≤ 3 / 4 := by
          have hsq : ‖(WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring
          nlinarith [norm_nonneg (WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)]
        have hu1 : ‖(WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ = 1 := by
          have hsq : ‖(WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), hu1, mul_one]
        nlinarith
    · right
      refine ⟨e_big p₂, hbelt.2.1, hbelt.2.2, ?_, ?_⟩
      · rw [← he_symm_ext (e_big p₂) (hVbelt_subR hbelt.2), e_big.left_inv hbelt.1]
      · rw [hatt_a'_fr θ v]; change F_3 p₂ = _; dsimp only [F_3]; rw [if_pos hbelt]
        exact he_symm_ext _ ⟨hbelt.2.2.1, by nlinarith [hbelt.2.2.2.1], hbelt.2.2.2.2⟩
  · -- Exact transversality & algebraic intersection additivity/subtraction for every `i : Fin m`!
    intro i
    obtain ⟨_, hpers⟩ := hρtr_spec v_sh hvsh_lt_tr cT_b2' hcT_pos hvsh_ball
    obtain ⟨hfin_g, hsouth_g, htr_g, halg_g⟩ := hpers i
    have hK12_disj_Ti : Disjoint K_12 (Set.range (T i).core) :=
      Set.disjoint_union_left.mpr
        ⟨hK1_Zex.mono_right (Set.subset_union_of_subset_left (Set.subset_iUnion (fun j => Set.range (T j).core) i) _),
         hK2_disj_ZT.mono_right (Set.subset_iUnion (fun j => Set.range (T j).core) i)⟩
    have horig_loc : ∀ x θ : SphereS2, (T i).core x = att_a.core θ →
        (∃ V_θ : Set SphereS2, IsOpen V_θ ∧ θ ∈ V_θ ∧ ∀ θ' ∈ V_θ, att_a'.core θ' = att_a.core θ') ∧
        ∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256), θ.1 ≠ sphereLocalParam4D θ_min (h_cap u) := fun x θ hEq => by
      have ha_notK12 : att_a.core θ ∉ K_12 := fun h => Set.disjoint_left.mp hK12_disj_Ti h ⟨x, hEq⟩
      have ha_notK3 : att_a.core θ ∉ K_3_M := fun h => by
        rcases h with hbt | ⟨y, hy3, hyEq⟩
        · exact Set.disjoint_left.mp hdisj_ab ⟨θ, rfl⟩ (by rcases hbt with ⟨q, _, rfl⟩; exact ⟨q, rfl⟩)
        · exact Set.disjoint_left.mp hdisj_ab ⟨θ, rfl⟩ (hyEq ▸ he_in_b2 y (hK3hi_subR hy3))
      let V_M : Set M := K_12ᶜ ∩ O_out
      have hVM_op : IsOpen V_M := hK12_cpt.isClosed.isOpen_compl.inter hOout_open
      let V_θ : Set SphereS2 := att_a.core ⁻¹' V_M
      refine ⟨⟨V_θ, hVM_op.preimage att_a.core.continuous, ⟨ha_notK12, ha_notK3⟩, fun θ' hθ' => ?_⟩,
        fun u hu hθu => ?_⟩
      · rw [hatt_a'_core]
        change F_3 (Ψ_12.toGlobal.homeo 1 (att_a.core θ')) = att_a.core θ'
        rw [hΨ12_fix 1 (att_a.core θ') hθ'.1, hF3_eq_id_out (att_a.core θ') hθ'.2]
      · have hθ_sub : θ = ⟨sphereLocalParam4D θ_min (h_cap u), sphereLocalParam4D_mem_sphere θ_min _⟩ := Subtype.ext hθu
        have h1 : att_a'.core θ = att_a.core θ := by
          rw [hatt_a'_core]; change F_3 (Ψ_12.toGlobal.homeo 1 (att_a.core θ)) = att_a.core θ
          rw [hΨ12_fix 1 (att_a.core θ) ha_notK12, hF3_eq_id_out (att_a.core θ) ha_notK3]
        rw [hθ_sub, hcap_eq_g u hu] at h1
        exact Set.disjoint_left.mp hdisj_ab ⟨θ, rfl⟩ (h1 ▸ ⟨_, rfl⟩)
    have hpart : ∀ x θ : SphereS2, (T i).core x = att_a'.core θ →
        ((T i).core x = att_a.core θ ∧ ∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256), θ.1 ≠ sphereLocalParam4D θ_min (h_cap u)) ∨
        (∃ u ∈ Metric.ball (0 : Euc 2) (3 / 256), θ.1 = sphereLocalParam4D θ_min (h_cap u)) := fun x θ hEq => by
      rw [hatt_a'_core] at hEq
      rcases (hcore_good θ).2.2 with ⟨_, hF_p2⟩ | ⟨x_e, hx_ann, hx99, hx3, hp2_eq, hy_ann, hF_y, hcap_or_pos⟩
      · rw [hF_p2] at hEq
        have hp2_notK12 : Ψ_12.toGlobal.homeo 1 (att_a.core θ) ∉ K_12 := fun h =>
          Set.disjoint_left.mp hK12_disj_Ti h ⟨x, hEq⟩
        have hfix := hΨ12_fix 1 (Ψ_12.toGlobal.homeo 1 (att_a.core θ)) hp2_notK12
        have ha_eq : att_a.core θ = Ψ_12.toGlobal.homeo 1 (att_a.core θ) := (Ψ_12.toGlobal.homeo 1).injective hfix.symm
        have horig : (T i).core x = att_a.core θ := hEq.trans ha_eq.symm
        exact Or.inl ⟨horig, (horig_loc x θ horig).2⟩
      · rcases hcap_or_pos with ⟨u, hu, hθu, _⟩ | ⟨hy32, hy99, hy3, hy2_pos⟩
        · exact Or.inr ⟨u, hu, hθu⟩
        · exfalso
          set y := Φ_3.toAmbient.homeo 1 x_e
          have hy_domR : y ∈ beltAnnDomOf R_big := ⟨hy_ann.1, by nlinarith [hy_ann.2.1], hy_ann.2.2⟩
          rw [hF_y, he_symm y hy_domR] at hEq
          let Y : Euc 3 := WithLp.toLp 2 ![y 0, y 1, y 2]
          have hY_sq : ‖Y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Y, Real.norm_eq_abs, sq_abs]; ring
          have hY_pos : 0 < ‖Y‖ := by nlinarith [norm_nonneg Y, hy32]
          have hY_lt2 : ‖Y‖ < 2 := by nlinarith [norm_nonneg Y, hy99]
          let v : Euc 2 := (2 * cT_b2' * ‖Y‖) • WithLp.toLp 2 ![Real.cos (y 3), Real.sin (y 3)]
          have hu1 : ‖(WithLp.toLp 2 ![Real.cos (y 3), Real.sin (y 3)] : Euc 2)‖ = 1 := by
            have hsq : ‖(WithLp.toLp 2 ![Real.cos (y 3), Real.sin (y 3)] : Euc 2)‖ ^ 2 = 1 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
            nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (y 3), Real.sin (y 3)] : Euc 2)]
          have hv_norm : ‖v‖ = 2 * cT_b2' * ‖Y‖ := by
            dsimp only [v]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hu1, mul_one]
          have hv_lt_tr : ‖v‖ < ρ_tr := by rw [hv_norm]; linarith [min_le_right (1 / 4 : ℝ) (ρ_tr / 4)]
          have hv_lt1 : ‖v‖ < 1 := by rw [hv_norm]; linarith [min_le_left (1 / 4 : ℝ) (ρ_tr / 4)]
          let r_v : ℝ := (1 - ‖v‖) / 2
          have hrv_pos : 0 < r_v := by dsimp only [r_v]; linarith
          obtain ⟨_, hpers_v⟩ := hρtr_spec v hv_lt_tr r_v hrv_pos (by dsimp only [r_v]; linarith)
          obtain ⟨_, hsouth_v, _, _⟩ := hpers_v i
          let w : SphereS2 := ⟨‖Y‖⁻¹ • Y, by
            change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hY_pos, inv_mul_cancel₀ hY_pos.ne']⟩
          have hhit : (T i).core x = (att_b2.shiftFrameStep2 v r_v hrv_pos (by dsimp only [r_v]; linarith)).core w := by
            rw [hEq]; change att_b2.framing (w, ⟨v, _⟩) = att_b2.framing (w, ⟨v + r_v • 0, _⟩)
            congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
          have hlt := hsouth_v x w hhit
          have hw2_pos : 0 < w.1 2 := by change 0 < ‖Y‖⁻¹ * y 2; exact mul_pos (inv_pos.mpr hY_pos) hy2_pos
          linarith
    obtain ⟨hfin', htr', halg'⟩ :=
      annularSphereAlgInter_single_slide_cap_4d orient (T i) att_a g_shift att_a' hg_inj pos θ_min h_cap
        (hhcap_cd.mono (Metric.ball_subset_ball (by norm_num))) hhcap_bij hhcap_det0 hcap_eq_g
        (hT_fin_a i) (hT_tr_a i) hfin_g htr_g hsouth_g horig_loc hpart
    exact ⟨hfin', htr', by rw [halg', halg_g]⟩

/-- Helper: `m₁ ∈ U_top H k` forces `(H.hi.collarHiHomeo.symm (m₁, 0)).1` to lie in `H.hi.H3 k ∪ H.hi.botEmb '' range (H.hiTube k)`. -/
lemma collarZero_mem_of_mem_U_top {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (k : κ) {m₁ : M₁} (hm₁ : m₁ ∈ U_top H k) :
    (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ H.hi.H3 k ∨
    (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ H.hi.botEmb '' Set.range (H.hiTube k) := by
  rcases hm₁ with ⟨p, _, rfl⟩
  by_cases hp1 : ‖p.1.1‖ ≤ 1
  · left
    rw [topSliceUpperHalf_le_one H k p hp1]
    set qB := (modelH3ToDiskCap (H.hi_r₀_pos k)).symm (⟨p.1.1, mem_closedBall_zero_iff.mpr hp1⟩,
      ⟨p.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p.2.2))⟩)
    have hqB_belt : qB.1 ∈ ModelBelt3 :=
      (modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos k) qB).mpr (by
        rw [Equiv.apply_symm_apply]; exact p.2.2)
    have hcol := H.hiBelt3_collar k ⟨qB.1, hqB_belt⟩
    change (H.hi.collarHiHomeo.symm (H.hiBelt3 k ⟨qB.1, hqB_belt⟩, 0)).1 ∈ H.hi.H3 k
    rw [hcol]; exact ((H.hi.h3Chart k).symm ⟨qB.1, hqB_belt.1⟩).2
  · push Not at hp1
    right
    rw [topSliceUpperHalf_ge_one H k p hp1.le, H.hiFlow_collar]
    exact ⟨_, ⟨_, rfl⟩, rfl⟩

set_option maxHeartbeats 1600000 in
/-- **Theorem C (`exists_single_annular_handle_slide_upperHalf_5d`)**:
Performs a single genuine, zero-quotient, in-place 5D annular 3-handle slide of `a` over `b` with sign `pos : Bool`
inside an open path-connected block region `U_blk ⊆ M_mid` (containing `S_blk := insert a (insert b K_other)` and
disjoint from all other `H.hiTube k`), updating `H` in place to `H'` and `att a` to `att_a'` while:
- keeping `botEmb` 100% IDENTICAL,
- keeping every handle `k ∉ S_blk` (`hiTube`, `H3`, `h3Chart`) 100% IDENTICAL,
- keeping `collarHiHomeo.symm (m₁, s)` 100% IDENTICAL for all `s ≥ s₀` AND for all `m₁` outside `U_blk` / `H.hi.H3 k` (`k ∈ S_blk`),
- preserving `att k` 100% IDENTICAL for all `k ∈ insert b K_other` (with updated tube scale `cT' k`),
- achieving exact transversality and exact algebraic intersection additivity/subtraction:
  `I(T i, att_a') = I(T i, att_a) + (±1) · I(T i, att_b)` for every `i : Fin m`! -/
lemma beltChartUpperHalfPeeled_mem_H3_of_le_one
    {W_hi M_mid M₁ κ : Type}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {b : κ} (hb : b ∉ S_active)
    (x : Metric.ball (0 : Euc 3) 2) (hx : ‖x.1‖ ≤ 1) (u : unitSphere 2) :
    (beltChartUpperHalfPeeled H S_active hb (x, u)).1 ∈ H.hi.H3 b := by
  dsimp only [beltChartUpperHalfPeeled]
  rw [topSliceUpperHalf_le_one H b _ hx]
  unfold hiBelt3DiskCap; dsimp only
  rw [H.hiBelt3_collar b]
  exact ((H.hi.h3Chart b).symm _).2

theorem exists_single_annular_handle_slide_upperHalf_5d
    {W_hi M_mid M₁ κ : Type}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (orient : SmoothOrientation4D M_mid)
    (a b : κ) (hab : a ≠ b) (pos : Bool)
    (K_other : Finset κ) (ha_other : a ∉ K_other) (hb_other : b ∉ K_other)
    {U_blk : Set M_mid} (hU_open : IsOpen U_blk) (hU_path : IsPathConnected U_blk)
    (hU_contains : ∀ k ∈ insert a (insert b K_other), Set.range (H.hiTube k) ⊆ U_blk)
    (hU_disj : ∀ k : κ, k ∉ insert a (insert b K_other) → Disjoint U_blk (Set.range (H.hiTube k)))
    (att : ∀ k ∈ insert a (insert b K_other), AnnularCInfFramedSphere M_mid ∅)
    (cT : κ → ℝ)
    (hcT_pos : ∀ k ∈ insert a (insert b K_other), 0 < cT k)
    (hcT_le : ∀ k ∈ insert a (insert b K_other), 2 * cT k ≤ 1)
    (hatt_inj : ∀ k (hk : k ∈ insert a (insert b K_other)), Function.Injective (att k hk).framing)
    (hatt_reg : ∀ k (hk : k ∈ insert a (insert b K_other)), (att k hk).IsRegular)
    (hatt_tube : ∀ k (hk : k ∈ insert a (insert b K_other)) (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
      H.hiTube k (θ, w) = (att k hk).framing (θ, ⟨cT k • w.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos k hk)]
        nlinarith [mem_closedBall_zero_iff.mp w.2, hcT_le k hk])⟩))
    {m : ℕ} (T : Fin m → AnnularCInfFramedSphere M_mid ∅)
    (hT_fin_a : ∀ i : Fin m, {p : SphereS2 × SphereS2 | (T i).core p.1 = (att a (Finset.mem_insert_self _ _)).core p.2}.Finite)
    (hT_tr_a : ∀ (i : Fin m) (x y : SphereS2), (T i).core x = (att a (Finset.mem_insert_self _ _)).core y →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x)
        (annularLocalCoreMap4D (att a (Finset.mem_insert_self _ _)) y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0)
    (hT_fin_b : ∀ i : Fin m, {p : SphereS2 × SphereS2 | (T i).core p.1 =
      (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).core p.2}.Finite)
    (hT_tr_b : ∀ (i : Fin m) (x y : SphereS2), (T i).core x =
      (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).core y →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x)
        (annularLocalCoreMap4D (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0)
    {s₀ : ℝ} (hs₀_lo : (1 / 2 : ℝ) ≤ s₀) (hs₀_hi : s₀ < 1) :
    ∃ (H' : RegularUpper3Half5D W_hi M_mid M₁ κ)
      (att_a' : AnnularCInfFramedSphere M_mid ∅)
      (cT' : κ → ℝ)
      (hcT' : ∀ k ∈ insert a (insert b K_other), 0 < cT' k ∧ 2 * cT' k ≤ 1),
      H'.hi.botEmb = H.hi.botEmb ∧
      H'.hi_r₀ = H.hi_r₀ ∧
      (∀ k : κ, k ∉ insert a (insert b K_other) →
        H'.hiBelt3 k = H.hiBelt3 k) ∧
      (∀ k : κ, k ∉ insert a (insert b K_other) →
        H'.hiTube k = H.hiTube k ∧ H'.hi.H3 k = H.hi.H3 k ∧
        ∀ q : ModelH3, ((H'.hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1) ∧
      (∀ (m₁ : M₁) (s : unitInterval), s₀ ≤ s.1 →
        (H'.hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
      (∀ (m₁ : M₁),
        (∀ k ∈ insert a (insert b K_other), (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H.hi.H3 k) →
        (∀ m ∈ U_blk, H.hi.botEmb m ≠ (H.hi.collarHiHomeo.symm (m₁, 0)).1) →
        (∀ s : unitInterval, (H'.hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
        (∀ k ∈ insert a (insert b K_other), (H'.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H'.hi.H3 k)) ∧
      Function.Injective att_a'.framing ∧ att_a'.IsRegular ∧
      (∀ k ∈ insert a (insert b K_other), Set.range (H'.hiTube k) ⊆ U_blk) ∧
      (∀ (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
        H'.hiTube a (θ, w) = att_a'.framing (θ, ⟨cT' a • w.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hcT' a (Finset.mem_insert_self _ _)).1]
          nlinarith [mem_closedBall_zero_iff.mp w.2, (hcT' a (Finset.mem_insert_self _ _)).2])⟩)) ∧
      (∀ k (hk : k ∈ insert b K_other) (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
        H'.hiTube k (θ, w) = (att k (Finset.mem_insert_of_mem hk)).framing (θ, ⟨cT' k • w.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hcT' k (Finset.mem_insert_of_mem hk)).1]
          nlinarith [mem_closedBall_zero_iff.mp w.2, (hcT' k (Finset.mem_insert_of_mem hk)).2])⟩)) ∧
      (∀ i : Fin m,
        ∃ hfin' : {p : SphereS2 × SphereS2 | (T i).core p.1 = att_a'.core p.2}.Finite,
          (∀ x y : SphereS2, (T i).core x = att_a'.core y →
            manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x) (annularLocalCoreMap4D att_a' y)
              (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) ∧
          annularSphereAlgInter orient (T i) att_a' hfin' =
            annularSphereAlgInter orient (T i) (att a (Finset.mem_insert_self _ _)) (hT_fin_a i) +
              (if pos then (1 : ℤ) else -1) *
                annularSphereAlgInter orient (T i)
                  (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) (hT_fin_b i)) := by
  classical
  let S_blk : Finset κ := insert a (insert b K_other)
  have ha_S : a ∈ S_blk := Finset.mem_insert_self _ _
  have hb_S : b ∈ S_blk := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  let att_a := att a ha_S
  let att_b := att b hb_S
  -- Step 1: Polar-concentrate `att_b` via `φ_b`, shift to `att_b2` (`range = range (H.hiTube b)`), and reparam `H → H_1`!
  let F_b : Set SphereS2 := ⋃ i : Fin m, Prod.snd '' {p : SphereS2 × SphereS2 | (T i).core p.1 = att_b.core p.2}
  have hFb_fin : F_b.Finite := Set.finite_iUnion fun i => (hT_fin_b i).image Prod.snd
  obtain ⟨θ₀, hθ₀⟩ := exists_sphereS2_not_mem_finite hFb_fin
  obtain ⟨φ_b, _, hφb_south⟩ := exists_orientPreservingS2_push_finite_south hFb_fin hθ₀
  let att_b1 := att_b.reparamS2Step2 φ_b
  have hb1_inj : Function.Injective att_b1.framing := (hatt_inj b hb_S).reparamS2_framing_injStep2 φ_b
  have hb1_reg : att_b1.IsRegular := (hatt_reg b hb_S).reparamS2_isRegularStep2 φ_b
  let att_b2 := att_b1.shiftFrameStep2 0 (2 * cT b) (by linarith [hcT_pos b hb_S]) (by simp; exact hcT_le b hb_S)
  have hb2_inj : Function.Injective att_b2.framing := fun p₁ p₂ hEq => by
    have h1 := hb1_inj hEq
    have hθ : p₁.1 = p₂.1 := congrArg Prod.fst h1
    have hv : (2 * cT b) • p₁.2.1 = (2 * cT b) • p₂.2.1 := by
      have := congrArg (fun z : SphereS2 × ClosedD2 => z.2.1) h1; simpa using this
    exact Prod.ext hθ (Subtype.ext (smul_right_injective (Euc 2) (by linarith [hcT_pos b hb_S]) hv))
  have hb2_reg : att_b2.IsRegular :=
    hb1_reg.shiftFrame_zero_isRegularStep2 (2 * cT b) (by linarith [hcT_pos b hb_S]) (by simp; exact hcT_le b hb_S)
  have hb2_core : att_b2.core = att_b1.core := att_b1.shiftFrame_zero_coreStep2 _ _ _
  have hb2_range : Set.range att_b2.framing = Set.range (H.hiTube b) := by
    ext p; constructor
    · rintro ⟨⟨θ, v⟩, rfl⟩
      refine ⟨(φ_b.toHomeo θ, ⟨(2 : ℝ) • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        nlinarith [mem_closedBall_zero_iff.mp v.2]⟩), ?_⟩
      rw [hatt_tube b hb_S]
      change att_b.framing (φ_b.toHomeo θ, ⟨cT b • ((2 : ℝ) • v.1), _⟩) =
        att_b.framing (φ_b.toHomeo θ, ⟨0 + (2 * cT b) • v.1, _⟩)
      congr 1; exact Prod.ext rfl (Subtype.ext (by rw [zero_add, smul_smul]; congr 1; ring))
    · rintro ⟨⟨θ, w⟩, rfl⟩
      rw [hatt_tube b hb_S]
      refine ⟨(φ_b.toHomeo.symm θ, ⟨(1 / 2 : ℝ) • w.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        nlinarith [mem_closedBall_zero_iff.mp w.2]⟩), ?_⟩
      change att_b.framing (φ_b.toHomeo (φ_b.toHomeo.symm θ), ⟨0 + (2 * cT b) • ((1 / 2 : ℝ) • w.1), _⟩) = _
      congr 1; apply Prod.ext (φ_b.toHomeo.apply_symm_apply θ); apply Subtype.ext
      rw [zero_add, smul_smul]; congr 1; ring
  have hT_b2_props : ∀ i : Fin m,
      ∃ hfin2 : {p : SphereS2 × SphereS2 | (T i).core p.1 = att_b2.core p.2}.Finite,
        (∀ x y : SphereS2, (T i).core x = att_b2.core y →
          manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x) (annularLocalCoreMap4D att_b2 y)
            (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) ∧
        (∀ x y : SphereS2, (T i).core x = att_b2.core y → y.1 2 < -(7 / 8 : ℝ)) ∧
        annularSphereAlgInter orient (T i) att_b2 hfin2 = annularSphereAlgInter orient (T i) att_b (hT_fin_b i) := fun i => by
    obtain ⟨hfin1, halg1⟩ := annularSphereAlgInter_reparamS2_rightStep2 orient (T i) att_b φ_b (hT_fin_b i)
    have hfin2 : {p : SphereS2 × SphereS2 | (T i).core p.1 = att_b2.core p.2}.Finite := by rwa [hb2_core]
    refine ⟨hfin2, fun x y hxy => ?_, fun x y hxy => ?_, ?_⟩
    · rw [att_b1.shiftFrame_zero_localCoreMapStep2 _ _ _ y]
      have hxy1 : (T i).core x = att_b.core (φ_b.toHomeo y) := by rw [hb2_core] at hxy; exact hxy
      have h1 := manifoldTransverseSign4D_reparamS2_right orient (annularLocalCoreMap4D (T i) x) att_b φ_b
        (sphereLocalCoord4D x) y (by rw [annularLocalCoreMap4D_apply_coord]; exact hxy1)
      rw [h1]; exact hT_tr_b i x (φ_b.toHomeo y) hxy1
    · rw [hb2_core] at hxy
      exact hφb_south y (mem_iUnion.mpr ⟨i, (x, φ_b.toHomeo y), hxy, rfl⟩)
    · rw [← halg1]; unfold annularSphereAlgInter
      have hset : {p : SphereS2 × SphereS2 | (T i).core p.1 = att_b2.core p.2} =
          {p : SphereS2 × SphereS2 | (T i).core p.1 = att_b1.core p.2} := by rw [hb2_core]
      let eSet : ↥{p : SphereS2 × SphereS2 | (T i).core p.1 = att_b2.core p.2} ≃
          ↥{p : SphereS2 × SphereS2 | (T i).core p.1 = att_b1.core p.2} := Equiv.setCongr hset
      letI : Fintype ↥{p : SphereS2 × SphereS2 | (T i).core p.1 = att_b2.core p.2} := hfin2.fintype
      letI : Fintype ↥{p : SphereS2 × SphereS2 | (T i).core p.1 = att_b1.core p.2} := hfin1.fintype
      rw [← Equiv.sum_comp eSet.symm]
      exact Finset.sum_congr rfl fun p _ => by
        dsimp only [eSet, Equiv.setCongr_symm, Equiv.setCongr_apply]
        rw [att_b1.shiftFrame_zero_localCoreMapStep2]
  let φ_fn : κ → (unitSphere 3 ≃ₜ unitSphere 3) := fun k => if k = b then φ_b.toHomeo else Homeomorph.refl _
  let H_1 : RegularUpper3Half5D W_hi M_mid M₁ κ := reparamUpperHalf_5d H φ_fn
  -- Step 2: Run 4D geometric engine `exists_single_slide_mid_map_4d`!
  -- Avoid dependent binder inside biUnion using `dite`:
  let coreOf : κ → Set M_mid := fun k => if hk : k ∈ S_blk then Set.range (att k hk).core else ∅
  let Z_oth : Set M_mid := ⋃ k ∈ K_other, coreOf k
  have hZoth_cl : IsClosed Z_oth := isClosed_biUnion_finset fun k _ => by
    dsimp only [coreOf]; split_ifs; exact (isCompact_range (att k _).core.continuous).isClosed; exact isClosed_empty
  have hZoth_tr : IsSmooth2DTrace Z_oth := by
    have hind : ∀ s : Finset κ, IsSmooth2DTrace (⋃ k ∈ s, coreOf k) := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using isSmooth2DTrace_empty (M := M_mid)
      | insert k s _ ih =>
        rw [Finset.set_biUnion_insert]
        refine IsSmooth2DTrace.union ?_ ih
        dsimp only [coreOf]; split_ifs
        · exact isSmooth2DTrace_annularCore (att k _)
        · exact isSmooth2DTrace_empty
    exact hind K_other
  have hcore_sub_tube : ∀ k (hk : k ∈ S_blk), Set.range (att k hk).core ⊆ Set.range (H.hiTube k) := fun k hk => by
    rintro _ ⟨θ, rfl⟩
    refine ⟨(θ, 0), ?_⟩; rw [hatt_tube k hk]; congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
  have hdisj_ab : Disjoint (Set.range att_a.core) (Set.range att_b2.framing) := by
    rw [hb2_range]; exact (H.disjoint_hiTube hab).mono_left (hcore_sub_tube a ha_S)
  have hZoth_disj_a : Disjoint (Set.range att_a.core) Z_oth := by
    rw [Set.disjoint_left]; rintro p hp hZ
    rcases mem_iUnion₂.mp hZ with ⟨k, hk, hpk⟩
    have hka : a ≠ k := fun h => ha_other (h ▸ hk)
    dsimp only [coreOf] at hpk; rw [dite_eq_left (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk))] at hpk
    exact Set.disjoint_left.mp (H.disjoint_hiTube hka) (hcore_sub_tube a ha_S hp) (hcore_sub_tube k _ hpk)
  have hZoth_disj_b : Disjoint (Set.range att_b2.framing) Z_oth := by
    rw [hb2_range, Set.disjoint_left]; rintro p hp hZ
    rcases mem_iUnion₂.mp hZ with ⟨k, hk, hpk⟩
    have hkb : b ≠ k := fun h => hb_other (h ▸ hk)
    dsimp only [coreOf] at hpk; rw [dite_eq_left (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk))] at hpk
    exact Set.disjoint_left.mp (H.disjoint_hiTube hkb) hp (hcore_sub_tube k _ hpk)
  obtain ⟨Ψ_12, K_12, cT_b2', Φ_3, ρ_a, att_a'_raw,
    hK12_cpt, hK12_U, hK12_Zoth, hcT'_pos, hcT'4, hK12_disj_btube, hΨ12_fix, h3_out,
    hρa_pos, h2ρa_le1, hatt_a'_inj_raw, hatt_a'_reg_raw, hatt_a'_U, hatt_a'_Zoth, hatt_a'_btube,
    hbridge, halg_raw⟩ :=
    exists_single_slide_mid_map_4d orient att_a att_b2 (hatt_inj a ha_S) (hatt_reg a ha_S) hb2_inj hb2_reg
      hdisj_ab hU_open hU_path ((hcore_sub_tube a ha_S).trans (hU_contains a ha_S))
      (hb2_range ▸ hU_contains b hb_S) hZoth_cl hZoth_tr hZoth_disj_a hZoth_disj_b T
      hT_fin_a hT_tr_a (fun i => (hT_b2_props i).choose) (fun i => (hT_b2_props i).choose_spec.1)
      (fun i => (hT_b2_props i).choose_spec.2.1) pos
  -- Step 3: Shrink `insert b K_other` on `H_1` so `b` has scale `cT_b2'` and `K_other` avoids `K_12 ∪ range att_a'_raw.framing`!
  haveI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  haveI : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let K_avoid : Set M_mid := K_12 ∪ Set.range att_a'_raw.framing
  have hKavoid_cpt : IsCompact K_avoid := hK12_cpt.union (isCompact_range att_a'_raw.framing.continuous)
  have hρk_ex : ∀ k : κ, ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧
      (∀ hk : k ∈ K_other, Disjoint K_avoid
        ((att k (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk))).framing ''
          (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * r * cT k}))) := fun k => by
    by_cases hk : k ∈ K_other
    · have hkS : k ∈ S_blk := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk)
      have hdisj_core : Disjoint K_avoid (Set.range (att k hkS).core) :=
        Set.disjoint_union_left.mpr
          ⟨hK12_Zoth.mono_right (fun p hp => mem_iUnion₂.mpr ⟨k, hk, by dsimp only [coreOf]; rw [dite_eq_left hkS]; exact hp⟩),
           hatt_a'_Zoth.mono_right (fun p hp => mem_iUnion₂.mpr ⟨k, hk, by dsimp only [coreOf]; rw [dite_eq_left hkS]; exact hp⟩)⟩
      let O : Set (SphereS2 × ClosedD2) := (att k hkS).framing ⁻¹' K_avoidᶜ
      have hO_op : IsOpen O := hKavoid_cpt.isClosed.isOpen_compl.preimage (att k hkS).framing.continuous
      have hcov : ∀ θ : SphereS2, ∃ r > 0, Metric.ball θ r ×ˢ Metric.ball (0 : ClosedD2) r ⊆ O := fun θ => by
        obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hO_op (θ, 0) (fun h => Set.disjoint_left.mp hdisj_core h ⟨θ, rfl⟩)
        exact ⟨r, hr, fun p hp => hsub (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball.mp hp.1, Metric.mem_ball.mp hp.2⟩)⟩
      obtain ⟨S_fin, hS_cov⟩ := isCompact_univ.elim_finite_subcover
        (fun θ : SphereS2 => Metric.ball θ (Classical.choose (hcov θ))) (fun _ => Metric.isOpen_ball)
        (fun θ _ => mem_iUnion.mpr ⟨θ, Metric.mem_ball_self (Classical.choose_spec (hcov θ)).1⟩)
      let r_rad : ℝ := if hne : S_fin.Nonempty then (S_fin.inf' hne fun θ => Classical.choose (hcov θ)) / 2 else 1 / 2
      have hrr_pos : 0 < r_rad := by
        dsimp only [r_rad]; split_ifs with hne
        · exact half_pos ((Finset.lt_inf'_iff hne).mpr fun θ _ => (Classical.choose_spec (hcov θ)).1)
        · norm_num
      let r : ℝ := min (1 / 2) (r_rad / (2 * cT k))
      have hr_pos : 0 < r := lt_min (by norm_num) (div_pos hrr_pos (by linarith [hcT_pos k hkS]))
      refine ⟨r, hr_pos, min_le_left _ _, fun _ => ?_⟩
      rw [Set.disjoint_left]; rintro _ hKA ⟨⟨θ, v⟩, ⟨_, hv⟩, rfl⟩
      rcases mem_iUnion₂.mp (hS_cov (Set.mem_univ θ)) with ⟨θ₀, hθ₀S, hθ_b⟩
      have hv_le_rr : ‖v.1‖ ≤ r_rad := by
        have hr_le : r ≤ r_rad / (2 * cT k) := min_le_right _ _
        have hmul : 2 * r * cT k ≤ r_rad := by
          have := mul_le_mul_of_nonneg_right hr_le (show 0 ≤ 2 * cT k by linarith [hcT_pos k hkS])
          rw [div_mul_cancel₀ _ (by linarith [hcT_pos k hkS])] at this; linarith
        linarith
      have hv_b : v ∈ Metric.ball (0 : ClosedD2) (Classical.choose (hcov θ₀)) := by
        rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right]
        have hle : r_rad ≤ Classical.choose (hcov θ₀) / 2 := by
          dsimp only [r_rad]; rw [dite_eq_left ⟨θ₀, hθ₀S⟩]
          exact div_le_div_of_nonneg_right (Finset.inf'_le _ hθ₀S) (by norm_num)
        linarith [(Classical.choose_spec (hcov θ₀)).1]
      exact (Classical.choose_spec (hcov θ₀)).2 ⟨hθ_b, hv_b⟩ hKA
    · exact ⟨1 / 2, by norm_num, le_rfl, fun h => False.elim (hk h)⟩
  let S_shr2 : Set κ := insert b (K_other : Set κ)
  let ρ_2 : κ → ℝ := fun k => if k = b then 2 * cT_b2' else Classical.choose (hρk_ex k)
  have hρ2_pos : ∀ k, 0 < ρ_2 k := fun k => by
    dsimp only [ρ_2]; split_ifs; linarith; exact (Classical.choose_spec (hρk_ex k)).1
  have hρ2_le : ∀ k, ρ_2 k ≤ 1 / 2 := fun k => by
    dsimp only [ρ_2]; split_ifs; linarith; exact (Classical.choose_spec (hρk_ex k)).2.1
  let H_2 : RegularUpper3Half5D W_hi M_mid M₁ κ := shrinkUpperHalf_5d H_1 S_shr2 ρ_2 hρ2_pos hρ2_le
  -- Step 4: Shrink `{a}` on `H_2` to `H_3` so `H_3.hiTube a` sits inside `att_a` radius `ρ_a`!
  let ρ_a_shr : ℝ := min (1 / 2) (ρ_a / (2 * cT a))
  have hρashr_pos : 0 < ρ_a_shr := lt_min (by norm_num) (div_pos hρa_pos (by linarith [hcT_pos a ha_S]))
  have hρashr_le : ρ_a_shr ≤ 1 / 2 := min_le_left _ _
  let H_3 : RegularUpper3Half5D W_hi M_mid M₁ κ :=
    shrinkUpperHalf_5d H_2 {a} (fun _ => ρ_a_shr) (fun _ => hρashr_pos) (fun _ => hρashr_le)
  let λ_a : ℝ := (2 * ρ_a_shr * cT a) / ρ_a
  have hλa_pos : 0 < λ_a := div_pos (by nlinarith [hρashr_pos, hcT_pos a ha_S]) hρa_pos
  have hλa_le1 : λ_a ≤ 1 := by
    dsimp only [λ_a]; rw [div_le_one hρa_pos]
    have h1 : ρ_a_shr ≤ ρ_a / (2 * cT a) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * cT a by linarith [hcT_pos a ha_S])
    rw [div_mul_cancel₀ _ (by linarith [hcT_pos a ha_S])] at h2; linarith
  let att_a' : AnnularCInfFramedSphere M_mid ∅ := att_a'_raw.shiftFrameStep2 0 λ_a hλa_pos (by simp; exact hλa_le1)
  have hatt_a'_inj : Function.Injective att_a'.framing := fun p₁ p₂ hEq => by
    have h1 := hatt_a'_inj_raw hEq
    have hθ : p₁.1 = p₂.1 := congrArg Prod.fst h1
    have hv : λ_a • p₁.2.1 = λ_a • p₂.2.1 := by
      have := congrArg (fun z : SphereS2 × ClosedD2 => z.2.1) h1; simpa using this
    exact Prod.ext hθ (Subtype.ext (smul_right_injective (Euc 2) hλa_pos.ne' hv))
  have hatt_a'_reg : att_a'.IsRegular := hatt_a'_reg_raw.shiftFrame_zero_isRegularStep2 λ_a hλa_pos (by simp; exact hλa_le1)
  have hatt_a'_core : att_a'.core = att_a'_raw.core := att_a'_raw.shiftFrame_zero_coreStep2 λ_a hλa_pos (by simp; exact hλa_le1)
  -- Exact tube formulas on `H_3`:
  have hH3_tube_a : ∀ (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
      H_3.hiTube a (θ, w) = att_a.framing (θ, ⟨(ρ_a_shr * cT a) • w.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hρashr_pos (hcT_pos a ha_S))]
        nlinarith [mem_closedBall_zero_iff.mp w.2, hρashr_le, hcT_le a ha_S])⟩) := fun θ w => by
    have ha_not2 : a ∉ S_shr2 := fun h => by rcases h with rfl | hK; exact hab rfl; exact ha_other hK
    rw [shrinkUpperHalf_5d_hiTube_mem H_2 {a} _ _ _ (Set.mem_singleton a),
        shrinkUpperHalf_5d_hiTube_not_mem H_1 S_shr2 _ _ _ ha_not2]
    change H.hiTube a (φ_fn a θ, _) = _
    have hφa : φ_fn a = Homeomorph.refl _ := if_neg hab
    rw [hφa]; dsimp only [Homeomorph.refl_apply]; rw [hatt_tube a ha_S]
    congr 1; exact Prod.ext rfl (Subtype.ext (by rw [smul_smul]; congr 1; ring))
  have hH3_tube_b : ∀ (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
      H_3.hiTube b (θ, w) = att_b2.framing (θ, ⟨cT_b2' • w.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcT'_pos]
        nlinarith [mem_closedBall_zero_iff.mp w.2, hcT'4])⟩) := fun θ w => by
    rw [shrinkUpperHalf_5d_hiTube_not_mem H_2 {a} _ _ _ hab.symm,
        shrinkUpperHalf_5d_hiTube_mem H_1 S_shr2 _ _ _ (Set.mem_insert b _)]
    change H.hiTube b (φ_fn b θ, _) = _
    have hφb : φ_fn b = φ_b.toHomeo := if_pos rfl
    have hρb : ρ_2 b = 2 * cT_b2' := if_pos rfl
    rw [hφb, hatt_tube b hb_S]
    change att_b.framing (φ_b.toHomeo θ, ⟨cT b • (ρ_2 b • w.1), _⟩) =
      att_b.framing (φ_b.toHomeo θ, ⟨0 + (2 * cT b) • (cT_b2' • w.1), _⟩)
    congr 1; exact Prod.ext rfl (Subtype.ext (by rw [hρb, zero_add, smul_smul, smul_smul]; congr 1; ring))
  have hH3_tube_other : ∀ k (hk : k ∈ K_other) (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
      H_3.hiTube k (θ, w) = (att k (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk))).framing
        (θ, ⟨(ρ_2 k * cT k) • w.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (hρ2_pos k) (hcT_pos k _))]
          nlinarith [mem_closedBall_zero_iff.mp w.2, hρ2_le k, hcT_le k (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk))])⟩) :=
    fun k hk θ w => by
      have hka : k ≠ a := fun h => ha_other (h ▸ hk)
      have hkb : k ≠ b := fun h => hb_other (h ▸ hk)
      rw [shrinkUpperHalf_5d_hiTube_not_mem H_2 {a} _ _ _ hka,
          shrinkUpperHalf_5d_hiTube_mem H_1 S_shr2 _ _ _ (Set.mem_insert_of_mem b hk)]
      change H.hiTube k (φ_fn k θ, _) = _
      have hφk : φ_fn k = Homeomorph.refl _ := if_neg hkb
      rw [hφk]; dsimp only [Homeomorph.refl_apply]; rw [hatt_tube k _]
      congr 1; exact Prod.ext rfl (Subtype.ext (by rw [smul_smul]; congr 1; ring))
  have hH3_tube_inact : ∀ k : κ, k ∉ S_blk → H_3.hiTube k = H.hiTube k := fun k hk => by
    have hka : k ≠ a := fun h => hk (h ▸ ha_S)
    have hkb : k ≠ b := fun h => hk (h ▸ hb_S)
    have hk_not2 : k ∉ S_shr2 := fun h => by
      rcases h with rfl | hK; exact hkb rfl; exact hk (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hK))
    funext q
    rw [shrinkUpperHalf_5d_hiTube_not_mem H_2 {a} _ _ _ hka,
        shrinkUpperHalf_5d_hiTube_not_mem H_1 S_shr2 _ _ _ hk_not2]
    change H.hiTube k (φ_fn k q.1, q.2) = H.hiTube k q
    have hφk : φ_fn k = Homeomorph.refl _ := if_neg hkb
    rw [hφk]; rfl
  have hH3_C_sub_tube : ∀ k : κ, H_3.hi.C k ⊆ Set.range (H_3.hiTube k) := fun k p hp => by
    let q := (H_3.hi.attach3 k).symm ⟨p, hp⟩
    have hqEq : (H_3.hi.attach3 k q).1 = p := congrArg Subtype.val ((H_3.hi.attach3 k).apply_symm_apply ⟨p, hp⟩)
    rw [H_3.hiAtt_eq_hiTube k q] at hqEq; exact ⟨_, hqEq⟩
  -- Define `T_new` for `slideUpperHalf_5d`!
  let T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid := fun k q =>
    if k = a then att_a'.framing (q.1, ⟨(1 / 2 : ℝ) • q.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; nlinarith [mem_closedBall_zero_iff.mp q.2.2])⟩)
    else H_3.hiTube k q
  have hT_cont : ∀ k, Continuous (T_new k) := fun k => by
    dsimp only [T_new]; split_ifs
    · exact att_a'.framing.continuous.comp (continuous_fst.prodMk
        ((continuous_const.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _))
    · exact H_3.continuous_hiTube k
  have hT_inj : ∀ k, Function.Injective (T_new k) := fun k p₁ p₂ hEq => by
    dsimp only [T_new] at hEq; split_ifs at hEq
    · have h1 := hatt_a'_inj hEq
      have hv : (1 / 2 : ℝ) • p₁.2.1 = (1 / 2 : ℝ) • p₂.2.1 := congrArg (fun z : SphereS2 × ClosedD2 => z.2.1) h1
      exact Prod.ext (congrArg Prod.fst h1) (Subtype.ext (smul_right_injective (Euc 2) (by norm_num) hv))
    · exact H_3.injective_hiTube k hEq
  have hT_range_a_sub : Set.range (T_new a) ⊆ Set.range att_a'_raw.framing := by
    rintro _ ⟨q, rfl⟩; dsimp only [T_new]; rw [if_pos rfl]
    exact att_a'_raw.shiftFrame_range_subsetStep2 0 λ_a hλa_pos (by simp; exact hλa_le1) ⟨_, rfl⟩
  have hH3_tube_disj_avoid : ∀ k : κ, k ≠ a → Disjoint K_avoid (Set.range (H_3.hiTube k)) := fun k hka => by
    by_cases hkb : k = b
    · subst hkb
      have hsub : Set.range (H_3.hiTube k) ⊆ att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * cT_b2'}) := by
        rintro _ ⟨⟨θ, w⟩, rfl⟩; rw [hH3_tube_b]
        refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
        change ‖cT_b2' • w.1‖ ≤ 2 * cT_b2'
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcT'_pos]; nlinarith [mem_closedBall_zero_iff.mp w.2]
      exact (Set.disjoint_union_left.mpr ⟨hK12_disj_btube, hatt_a'_btube.symm⟩).mono_right hsub
    · by_cases hkO : k ∈ K_other
      · have hsub : Set.range (H_3.hiTube k) ⊆
            (att k (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hkO))).framing ''
              (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * ρ_2 k * cT k}) := by
          rintro _ ⟨⟨θ, w⟩, rfl⟩; rw [hH3_tube_other k hkO]
          refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
          change ‖(ρ_2 k * cT k) • w.1‖ ≤ 2 * ρ_2 k * cT k
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (hρ2_pos k) (hcT_pos k _))]
          nlinarith [mem_closedBall_zero_iff.mp w.2]
        have hρ_eq : ρ_2 k = Classical.choose (hρk_ex k) := if_neg hkb
        rw [hρ_eq] at hsub
        exact ((Classical.choose_spec (hρk_ex k)).2.2 hkO).mono_right hsub
      · have hk_notS : k ∉ S_blk := fun h => by
          rcases Finset.mem_insert.mp h with rfl | h1
          · exact hka rfl
          · rcases Finset.mem_insert.mp h1 with rfl | h2; exact hkb rfl; exact hkO h2
        rw [hH3_tube_inact k hk_notS]
        exact (hU_disj k hk_notS).mono_left (Set.union_subset hK12_U hatt_a'_U)
  have hT_disj : Pairwise (Disjoint on fun k => Set.range (T_new k)) := fun k₁ k₂ hne => by
    by_cases h1 : k₁ = a
    · subst h1
      have h2 : k₂ ≠ k₁ := hne.symm
      have hT2 : T_new k₂ = H_3.hiTube k₂ := by funext q; dsimp only [T_new]; rw [if_neg h2]
      rw [hT2]
      exact (hH3_tube_disj_avoid k₂ h2).mono_left (hT_range_a_sub.trans Set.subset_union_right)
    · by_cases h2 : k₂ = a
      · subst h2
        have hT1 : T_new k₁ = H_3.hiTube k₁ := by funext q; dsimp only [T_new]; rw [if_neg h1]
        rw [hT1]
        exact (hH3_tube_disj_avoid k₁ h1).symm.mono_right (hT_range_a_sub.trans Set.subset_union_right)
      · have hT1 : T_new k₁ = H_3.hiTube k₁ := by funext q; dsimp only [T_new]; rw [if_neg h1]
        have hT2 : T_new k₂ = H_3.hiTube k₂ := by funext q; dsimp only [T_new]; rw [if_neg h2]
        rw [hT1, hT2]; exact H_3.disjoint_hiTube hne
  have hT_lf : LocallyFinite (fun k => Set.range (T_new k)) := fun m => by
    obtain ⟨U, hU_nhds, hU_fin⟩ := H_3.locallyFinite_hiTube m
    refine ⟨U, hU_nhds, (hU_fin.insert a).subset fun k hk => ?_⟩
    by_cases hka : k = a
    · exact Set.mem_insert_iff.mpr (Or.inl hka)
    · refine Set.mem_insert_iff.mpr (Or.inr ?_)
      have hTk : T_new k = H_3.hiTube k := by funext q; dsimp only [T_new]; rw [if_neg hka]
      rwa [hTk] at hk
  have hT_inact : ∀ k, k ∉ ({a} : Set κ) → T_new k = H_3.hiTube k := fun k hk => by
    funext q; dsimp only [T_new]; rw [if_neg hk]
  -- Step 5: Lift `Ψ_12` & `Φ_3` to `UpperHalfPeeledSlice H_3 {a}` and compose `Ψ_tot = Ψ_12_sl.trans Ψ_3`!
  have hK12_disj_C3 : Disjoint K_12 (⋃ k ∈ ({a} : Set κ)ᶜ, H_3.hi.C k) := by
    rw [Set.disjoint_iUnion_right]; intro k; rw [Set.disjoint_iUnion_right]; intro hk
    exact (hH3_tube_disj_avoid k hk).mono Set.subset_union_left (hH3_C_sub_tube k)
  let Ψ_12_sl : GlobalIsotopy (UpperHalfPeeledSlice H_3 {a}) :=
    liftIsotopyToPeeledSlice H_3 {a} Ψ_12.toGlobal K_12 hK12_cpt hΨ12_fix hK12_disj_C3
  have hDisj_C3_b : ∀ k : κ, k ∉ ({a} : Set κ) → k ≠ b → Disjoint (Set.range att_b2.framing) (H_3.hi.C k) :=
    fun k hka hkb => by
      rw [hb2_range]
      have hsub : Set.range (H_3.hiTube k) ⊆ Set.range (H.hiTube k) := by
        by_cases hkO : k ∈ K_other
        · rintro _ ⟨⟨θ, w⟩, rfl⟩; rw [hH3_tube_other k hkO]
          refine ⟨(θ, ⟨ρ_2 k • w.1, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hρ2_pos k)]
            nlinarith [mem_closedBall_zero_iff.mp w.2, hρ2_le k]⟩), ?_⟩
          rw [hatt_tube k _]; congr 1; exact Prod.ext rfl (Subtype.ext (by rw [smul_smul]; congr 1; ring))
        · have hk_notS : k ∉ S_blk := fun h => by
            rcases Finset.mem_insert.mp h with rfl | h1
            · exact hka rfl
            · rcases Finset.mem_insert.mp h1 with rfl | h2; exact hkb rfl; exact hkO h2
          rw [hH3_tube_inact k hk_notS]
      exact (H.disjoint_hiTube hkb.symm).mono_right ((hH3_C_sub_tube k).trans hsub)
  let φ_belt : beltEucDom → UpperHalfPeeledSlice H_3 {a} :=
    (extendedBeltChartUpperHalfPeeled H_3 {a} hab.symm att_b2 hb2_inj hcT'_pos hcT'4 hH3_tube_b hDisj_C3_b) ∘
      beltEucToBallSphere
  have hφ_belt_emb : Topology.IsOpenEmbedding φ_belt :=
    (isOpenEmbedding_extendedBeltChartUpperHalfPeeled H_3 {a} hab.symm att_b2 hb2_inj hb2_reg
      hcT'_pos hcT'4 hH3_tube_b hDisj_C3_b).comp isOpenEmbedding_beltEucToBallSphere
  let Ψ_3 : GlobalIsotopy (UpperHalfPeeledSlice H_3 {a}) :=
    extendIsotopyOfOpenEmbEuc4 isOpen_beltEucDom Subset.rfl φ_belt hφ_belt_emb Φ_3.toAmbient
  let Ψ_tot : GlobalIsotopy (UpperHalfPeeledSlice H_3 {a}) := Ψ_12_sl.trans Ψ_3
  have hΨtot_one : ∀ z : UpperHalfPeeledSlice H_3 {a},
      Ψ_tot.homeo 1 z = Ψ_3.homeo 1 (Ψ_12_sl.homeo 1 z) := fun z => by
    unfold Ψ_tot GlobalIsotopy.trans GlobalIsotopy.homeo; dsimp only
    rw [if_neg (by change ¬((1 : ℝ) ≤ 1 / 2); norm_num)]
    have h1 : (⟨2 * (1 : ℝ) - 1, by norm_num, by norm_num⟩ : unitInterval) = 1 := Subtype.ext (by norm_num)
    rw [h1]
  have hφ_belt_ann : ∀ (x : Euc4) (hx : x ∈ beltAnnDom),
      let Y : Euc 3 := WithLp.toLp 2 ![x 0, x 1, x 2]
      (φ_belt ⟨x, ⟨hx.2.1, hx.2.2⟩⟩).1 =
        H_3.hi.botEmb (att_b2.extMap (‖Y‖⁻¹ • Y, (2 * cT_b2' * ‖Y‖) • WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)])) :=
    fun x hx => by
      dsimp only [φ_belt, Function.comp_apply]
      have hhalf : (1 / 2 : ℝ) < ‖(beltEucToBallSphere ⟨x, ⟨hx.2.1, hx.2.2⟩⟩).1.1‖ := by
        have hsq : ‖(WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring
        nlinarith [norm_nonneg (WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3), hx.1]
      rw [extendedBeltChartUpperHalfPeeled_gt_half H_3 {a} hab.symm att_b2 hb2_inj hcT'_pos hcT'4 hH3_tube_b hDisj_C3_b _ hhalf]
      congr 1; exact (att_b2.extMap_eq _ _).symm
  -- Verify `hΦ_tubes` for `Ψ_tot.symm` on `{a}`!
  have hΦ_tubes : ∀ (j : κ) (hj : j ∈ ({a} : Set κ)) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      ∃ hmem : H_3.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H_3 {a},
        (Ψ_tot.symm.homeo 1 ⟨H_3.hi.botEmb (T_new j q), hmem⟩).1 = H_3.hi.botEmb (H_3.hiTube j q) := by
    intro j hj q; rw [Set.mem_singleton_iff.mp hj]
    let v_raw : ClosedD2 := ⟨(λ_a / 2) • q.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; nlinarith [mem_closedBall_zero_iff.mp q.2.2, hλa_le1])⟩
    have hT_eq_raw : T_new a q = att_a'_raw.framing (q.1, v_raw) := by
      dsimp only [T_new]; rw [if_pos rfl]
      change att_a'_raw.framing (q.1, ⟨0 + λ_a • ((1 / 2 : ℝ) • q.2.1), _⟩) = _
      congr 1; exact Prod.ext rfl (Subtype.ext (by rw [zero_add, smul_smul]; congr 1; ring))
    have hH3_eq_p0 : H_3.hiTube a q = att_a.framing (q.1, ⟨ρ_a • v_raw.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρa_pos]; nlinarith [mem_closedBall_zero_iff.mp v_raw.2, h2ρa_le1])⟩) := by
      rw [hH3_tube_a]; congr 1; exact Prod.ext rfl (Subtype.ext (by
        dsimp only [v_raw, λ_a]; rw [smul_smul]; congr 1; field_simp [hρa_pos.ne']; ring))
    have hbr := hbridge q.1 v_raw
    set p₀ := att_a.framing (q.1, ⟨ρ_a • v_raw.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρa_pos]; nlinarith [mem_closedBall_zero_iff.mp v_raw.2, h2ρa_le1])⟩)
    set p₂ := Ψ_12.toGlobal.homeo 1 p₀
    have hmem_src : H_3.hi.botEmb (H_3.hiTube a q) ∈ UpperHalfPeeledSlice H_3 {a} :=
      botEmb_hiTube_mem_peeledSlice H_3 {a} rfl q
    have hstep1 : (Ψ_12_sl.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩).1 = H_3.hi.botEmb p₂ := by
      have hnotC : H_3.hiTube a q ∈ (⋃ k ∈ ({a} : Set κ)ᶜ, H_3.hi.C k)ᶜ := fun hmem => by
        rcases mem_iUnion₂.mp hmem with ⟨k, hk, hC⟩
        exact Set.disjoint_left.mp (H_3.disjoint_hiTube (fun h => hk h.symm)) ⟨q, rfl⟩ (hH3_C_sub_tube k hC)
      rw [liftIsotopyToPeeledSlice_apply_bot H_3 {a} Ψ_12.toGlobal K_12 hK12_cpt hΨ12_fix hK12_disj_C3 1 hnotC]
      rw [hH3_eq_p0]
    have hfwd : (Ψ_tot.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩).1 = H_3.hi.botEmb (T_new a q) := by
      rw [hΨtot_one, hT_eq_raw]
      rcases hbr.2 with ⟨hraw_eq, hnot_belt⟩ | ⟨x, hx_ann, hy_ann, hp2_eq, hraw_eq⟩
      · -- Outside support of `Φ_3`: `Ψ_3` fixes `Ψ_12_sl.homeo 1 ...`!
        have hnot_supp : Ψ_12_sl.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩ ∉
            φ_belt '' (Subtype.val ⁻¹' {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 ∧ |x 3| ≤ Real.pi / 4}) := by
          rintro ⟨z, hzK, hzEq⟩
          have hval : (φ_belt z).1 = H_3.hi.botEmb p₂ := (congrArg Subtype.val hzEq).trans hstep1
          by_cases hgt : (1 / 4 : ℝ) < z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2
          · have hz_ann : z.1 ∈ beltAnnDom := ⟨hgt, z.2.1, z.2.2⟩
            have hsub_z : (⟨z.1, ⟨hz_ann.2.1, hz_ann.2.2⟩⟩ : beltEucDom) = z := Subtype.ext rfl
            rw [← hsub_z, hφ_belt_ann z.1 hz_ann] at hval
            exact hnot_belt z.1 hz_ann hzK.1 hzK.2 (injective_botEmb_upperHalf H_3 hval.symm)
          · push Not at hgt
            have hlt1 : ‖(beltEucToBallSphere z).1.1‖ < 1 := by
              have hsq : ‖(WithLp.toLp 2 ![z.1 0, z.1 1, z.1 2] : Euc 3)‖ ^ 2 = z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring
              nlinarith [norm_nonneg (WithLp.toLp 2 ![z.1 0, z.1 1, z.1 2] : Euc 3)]
            have hlt_eq := extendedBeltChartUpperHalfPeeled_lt_one H_3 {a} hab.symm att_b2 hb2_inj hcT'_pos hcT'4
              hH3_tube_b hDisj_C3_b (beltEucToBallSphere z) hlt1
            have hle_half : ‖(beltEucToBallSphere z).1.1‖ ≤ 1 / 2 := by
              have hsq : ‖(WithLp.toLp 2 ![z.1 0, z.1 1, z.1 2] : Euc 3)‖ ^ 2 = z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring
              nlinarith [norm_nonneg (WithLp.toLp 2 ![z.1 0, z.1 1, z.1 2] : Euc 3)]
            -- Inside `‖Y‖ ≤ 1/2`, `beltChartUpperHalfPeeled` at `2 • Y` (`‖2 • Y‖ ≤ 1`) lies in `H_3.hi.H3 b`!
            have hin_H3b : (φ_belt z).1 ∈ H_3.hi.H3 b := by
              dsimp only [φ_belt, Function.comp_apply]; rw [hlt_eq]
              have h2Y : ‖(2 : ℝ) • (beltEucToBallSphere z).1.1‖ ≤ 1 := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
              exact beltChartUpperHalfPeeled_mem_H3_of_le_one H_3 {a} hab.symm _ h2Y _
            rw [hval] at hin_H3b
            obtain ⟨hA, hm⟩ := H_3.hi_inter_bot_H3 b p₂ _ (by
              have hch := (H_3.hi.h3Chart b).symm_apply_apply ⟨H_3.hi.botEmb p₂, hin_H3b⟩
              exact (congrArg Subtype.val hch).symm)
            rw [H_3.hiAtt_eq_hiTube, hH3_tube_b] at hm
            apply hbr.1; rw [hm]
            refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
            change ‖cT_b2' • (modelH3ToDiskCap (H_3.hi_r₀_pos b) _).2.1‖ ≤ cT_b2'
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcT'_pos]
            nlinarith [mem_closedBall_zero_iff.mp (modelH3ToDiskCap (H_3.hi_r₀_pos b) _).2.2]
        have hΨ3_fix : Ψ_3.homeo 1 (Ψ_12_sl.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩) =
            Ψ_12_sl.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩ := by
          unfold Ψ_3
          by_cases hmem_belt : Ψ_12_sl.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩ ∈ Set.range φ_belt
          · rcases hmem_belt with ⟨z, hzEq⟩
            rw [← hzEq, extendIsotopyOfOpenEmbEuc4_apply_chart]
            congr 1; apply Subtype.ext
            have hout_z : (99 / 64 : ℝ) ^ 2 < z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2 ∨ Real.pi / 4 < |z.1 3| := by
              by_contra hall; push Not at hall; exact hnot_supp ⟨z, hall, hzEq⟩
            exact h3_out 1 z.1 hout_z
          · exact extendIsotopyOfOpenEmbEuc4_apply_outside isOpen_beltEucDom Subset.rfl φ_belt hφ_belt_emb Φ_3.toAmbient 1
              fun ⟨z, _, hzEq⟩ => hmem_belt ⟨z, hzEq⟩
        rw [hΨ3_fix, hstep1, hraw_eq]
      · -- Inside `O_belt`: `Ψ_3` maps `φ_belt x ↦ φ_belt (Φ_3.homeo 1 x)`!
        let zx : beltEucDom := ⟨x, ⟨hx_ann.2.1, hx_ann.2.2⟩⟩
        have hstep1_eq : Ψ_12_sl.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩ = φ_belt zx :=
          Subtype.ext (by rw [hstep1, hp2_eq, hφ_belt_ann x hx_ann])
        rw [hstep1_eq]
        dsimp only [Ψ_3]
        rw [extendIsotopyOfOpenEmbEuc4_apply_chart]
        have hzy : (⟨Φ_3.toAmbient.homeo 1 zx.1, _⟩ : beltEucDom) = ⟨Φ_3.toAmbient.homeo 1 x, ⟨hy_ann.2.1, hy_ann.2.2⟩⟩ :=
          Subtype.ext rfl
        rw [hzy, hφ_belt_ann _ hy_ann, hraw_eq]
    refine ⟨hfwd ▸ (Ψ_tot.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩).2, ?_⟩
    have hsub : (⟨H_3.hi.botEmb (T_new a q), hfwd ▸ (Ψ_tot.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩).2⟩ :
        UpperHalfPeeledSlice H_3 {a}) = Ψ_tot.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩ := Subtype.ext hfwd.symm
    rw [hsub]
    change (Ψ_tot.symm.homeo 1 (Ψ_tot.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩)).1 = _
    have hsym_eq : Ψ_tot.symm.homeo 1 = (Ψ_tot.homeo 1).symm := by
      ext z; unfold GlobalIsotopy.symm GlobalIsotopy.homeo; dsimp only; rfl
    rw [hsym_eq, (Ψ_tot.homeo 1).symm_apply_apply]
  -- Step 6: Run `slideUpperHalf_5d` on `H_3` with `{a}` and `Ψ_tot.symm`, then un-reparam `b` back!
  have hs₀0 : 0 < s₀ := by linarith
  let H_4 : RegularUpper3Half5D W_hi M_mid M₁ κ :=
    slideUpperHalf_5d H_3 {a} hs₀0 hs₀_hi T_new hT_cont hT_inj hT_disj hT_lf hT_inact Ψ_tot.symm hΦ_tubes
  let φ_inv : κ → (unitSphere 3 ≃ₜ unitSphere 3) := fun k => if k = b then φ_b.toHomeo.symm else Homeomorph.refl _
  let H' : RegularUpper3Half5D W_hi M_mid M₁ κ := reparamUpperHalf_5d H_4 φ_inv
  -- Assemble `cT'`!
  let cT' : κ → ℝ := fun k =>
    if k = a then 1 / 2
    else if k = b then 2 * cT b * cT_b2'
    else ρ_2 k * cT k
  have hcT' : ∀ k ∈ S_blk, 0 < cT' k ∧ 2 * cT' k ≤ 1 := fun k hk => by
    dsimp only [cT']; split_ifs with h1 h2
    · norm_num
    · subst h2; exact ⟨by nlinarith [hcT_pos k hk, hcT'_pos], by nlinarith [hcT_le k hk, hcT'4]⟩
    · exact ⟨mul_pos (hρ2_pos k) (hcT_pos k hk), by nlinarith [hρ2_le k, hcT_le k hk, hcT_pos k hk]⟩
  -- Helper: `H_2.hi.H3 k` (`k ∈ S_blk`) lies inside `H.hi.H3 k ∪ H.hi.collarHi(U_top H k × [0, 1/2))` (so outside `x₀`)!
  have hH_col_out_step : ∀ (m₁ : M₁),
      (∀ k ∈ S_blk, (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H.hi.H3 k) →
      (∀ m ∈ U_blk, H.hi.botEmb m ≠ (H.hi.collarHiHomeo.symm (m₁, 0)).1) →
      (∀ s : unitInterval, (H'.hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
      (∀ k ∈ S_blk, (H'.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H'.hi.H3 k) := fun m₁ hm_H3 hm_U => by
    have hm_notU1 : ∀ k ∈ S_blk, m₁ ∉ U_top H_1 k := fun k hk hmem => by
      rcases collarZero_mem_of_mem_U_top H_1 k hmem with hH3 | ⟨m, ⟨q, rfl⟩, hmEq⟩
      · exact hm_H3 k hk hH3
      · exact hm_U (H_1.hiTube k q) (by
          change H.hiTube k (φ_fn k q.1, q.2) ∈ U_blk; exact hU_contains k hk ⟨_, rfl⟩) hmEq
    have hcol2 : ∀ s : unitInterval, (H_2.hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1 := fun s =>
      shrinkUpperHalf_5d_collarHi_outside H_1 S_shr2 ρ_2 hρ2_pos hρ2_le m₁ s (Or.inl fun hmem => by
        rcases mem_iUnion₂.mp hmem with ⟨k, hk, hU⟩
        exact hm_notU1 k (by rcases hk with rfl | hO; exact hb_S; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hO)) hU)
    have hnot_H3_2 : ∀ k ∈ S_blk, (H_2.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H_2.hi.H3 k := fun k hk hmem => by
      rw [hcol2 0] at hmem
      by_cases hk2 : k ∈ S_shr2
      · -- `H_2.hi.H3 k ⊆ Set.range (embL5UpperHalf H_1 k (1/2))`!
        have hsub : H_2.hi.H3 k ⊆ Set.range (embL5UpperHalf H_1 k (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)) := by
          intro w hw
          have h1 := (H_2.hi.h3Chart k).symm_apply_apply ⟨w, hw⟩
          have h2 : w = ((H_2.hi.h3Chart k).symm (H_2.hi.h3Chart k ⟨w, hw⟩)).1 := (congrArg Subtype.val h1).symm
          rw [h2]; unfold H_2 shrinkUpperHalf_5d pullbackUpperHalf_5d; dsimp only
          have hmem_K : ((H_1.hi.h3Chart k).symm (H_2.hi.h3Chart k ⟨w, hw⟩)).1 ∈
              Set.range (embL5UpperHalf H_1 k (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)) := by
            let qH := H_2.hi.h3Chart k ⟨w, hw⟩
            let d := modelH3ToDiskCap (H_1.hi_r₀_pos k) qH
            refine ⟨⟨(d.1.1, d.2.1), ⟨by linarith [mem_closedBall_zero_iff.mp d.1.2],
              by linarith [mem_closedBall_zero_iff.mp d.2.2], Or.inl (mem_closedBall_zero_iff.mp d.1.2)⟩⟩, ?_⟩
            rw [embL5UpperHalf_on_H3 H_1 k _ _ _ ⟨mem_closedBall_zero_iff.mp d.1.2, mem_closedBall_zero_iff.mp d.2.2⟩]
            congr 2; exact (modelH3ToDiskCap (H_1.hi_r₀_pos k)).symm_apply_apply qH
          rw [blockPasteHomeo_symm_apply_mem (j := ⟨k, hk2⟩) hmem_K]
          exact ((embL5UpperHalfHomeo H_1 k (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)) _).2
        rcases hsub hmem with ⟨p, hpEq⟩
        by_cases hy1 : 1 ≤ ‖p.1.2‖
        · rw [embL5UpperHalf_on_collar H_1 k _ _ p hy1] at hpEq
          have hpair := H.hi.collarHiHomeo.symm.injective (Subtype.ext hpEq)
          have hny : ‖p.1.2‖ = 1 := by
            have : (1 / 2 : ℝ) * (‖p.1.2‖ - 1) = 0 := congrArg (fun q : M₁ × unitInterval => q.2.1) hpair
            linarith
          have hm_top : m₁ = topSliceUpperHalf H_1 k _ := (congrArg Prod.fst hpair).symm
          by_cases hx1 : ‖p.1.1‖ ≤ 1
          · rw [hm_top, topSliceUpperHalf_le_one H_1 k _ hx1] at hm_H3
            have hcol := H_1.hiBelt3_collar k _
            exact hm_H3 k hk (by change (H_1.hi.collarHiHomeo.symm (H_1.hiBelt3 k _, 0)).1 ∈ H_1.hi.H3 k; rw [hcol]; exact ((H_1.hi.h3Chart k).symm _).2)
          · push Not at hx1
            rw [hm_top, topSliceUpperHalf_ge_one H_1 k _ hx1.le] at hm_U
            have hfl := H_1.hiFlow_collar _
            exact hm_U _ (by change H.hiTube k _ ∈ U_blk; exact hU_contains k hk ⟨_, rfl⟩) hfl.symm
        · push Not at hy1
          have hx1 : ‖p.1.1‖ ≤ 1 := by rcases p.2.2.2 with h | h; exact h; linarith
          rw [embL5UpperHalf_on_H3 H_1 k _ _ p ⟨hx1, hy1.le⟩] at hpEq
          exact hm_H3 k hk (hpEq ▸ ((H_1.hi.h3Chart k).symm _).2)
      · rw [(shrinkUpperHalf_5d_H3_not_mem H_1 S_shr2 ρ_2 hρ2_pos hρ2_le hk2).1] at hmem
        exact hm_H3 k hk hmem
    have hm_notU2_a : m₁ ∉ U_top H_2 a := fun hmem => by
      rcases collarZero_mem_of_mem_U_top H_2 a hmem with hH3 | ⟨m, ⟨q, rfl⟩, hmEq⟩
      · exact hnot_H3_2 a ha_S hH3
      · rw [hcol2 0] at hmEq
        have ha_not2 : a ∉ S_shr2 := fun h => by rcases h with rfl | hK; exact hab rfl; exact ha_other hK
        rw [shrinkUpperHalf_5d_hiTube_not_mem H_1 S_shr2 _ _ _ ha_not2] at hmEq
        have hφa : φ_fn a = Homeomorph.refl _ := if_neg hab
        exact hm_U (H.hiTube a q) (hU_contains a ha_S ⟨q, rfl⟩) (by simpa [H_1, reparamUpperHalf_5d, hφa] using hmEq)
    have hcol3 : ∀ s : unitInterval, (H_3.hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1 := fun s =>
      (shrinkUpperHalf_5d_collarHi_outside H_2 {a} _ _ _ m₁ s (Or.inl fun hmem => by
        rcases mem_iUnion₂.mp hmem with ⟨k, hk, hU⟩; rw [Set.mem_singleton_iff.mp hk] at hU; exact hm_notU2_a hU)).trans (hcol2 s)
    have hnot_H3_3_ne : ∀ k ∈ S_blk, k ≠ a → (H_3.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H_3.hi.H3 k := fun k hk hka hmem => by
      rw [(shrinkUpperHalf_5d_H3_not_mem H_2 {a} _ _ _ hka).1, hcol3 0, ← hcol2 0] at hmem
      exact hnot_H3_2 k hk hmem
    have hm_notU3_a : m₁ ∉ U_top H_3 a := fun hmem => by
      rcases collarZero_mem_of_mem_U_top H_3 a hmem with hH3 | ⟨m, ⟨q, rfl⟩, hmEq⟩
      · -- `H_3.hi.H3 a ⊆ embL5UpperHalf H_2 a`:
        rw [hcol3 0] at hH3
        have hsub : H_3.hi.H3 a ⊆ Set.range (embL5UpperHalf H_2 a (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)) := by
          intro w hw
          have h1 := (H_3.hi.h3Chart a).symm_apply_apply ⟨w, hw⟩
          have h2 : w = ((H_3.hi.h3Chart a).symm (H_3.hi.h3Chart a ⟨w, hw⟩)).1 := (congrArg Subtype.val h1).symm
          rw [h2]; unfold H_3 shrinkUpperHalf_5d pullbackUpperHalf_5d; dsimp only
          have hmem_K : ((H_2.hi.h3Chart a).symm (H_3.hi.h3Chart a ⟨w, hw⟩)).1 ∈
              Set.range (embL5UpperHalf H_2 a (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)) := by
            let qH := H_3.hi.h3Chart a ⟨w, hw⟩
            let d := modelH3ToDiskCap (H_2.hi_r₀_pos a) qH
            refine ⟨⟨(d.1.1, d.2.1), ⟨by linarith [mem_closedBall_zero_iff.mp d.1.2],
              by linarith [mem_closedBall_zero_iff.mp d.2.2], Or.inl (mem_closedBall_zero_iff.mp d.1.2)⟩⟩, ?_⟩
            rw [embL5UpperHalf_on_H3 H_2 a _ _ _ ⟨mem_closedBall_zero_iff.mp d.1.2, mem_closedBall_zero_iff.mp d.2.2⟩]
            congr 2; exact (modelH3ToDiskCap (H_2.hi_r₀_pos a)).symm_apply_apply qH
          rw [blockPasteHomeo_symm_apply_mem (j := ⟨a, Set.mem_singleton a⟩) hmem_K]
          exact ((embL5UpperHalfHomeo H_2 a (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)) _).2
        rcases hsub hH3 with ⟨p, hpEq⟩
        by_cases hy1 : 1 ≤ ‖p.1.2‖
        · rw [embL5UpperHalf_on_collar H_2 a _ _ p hy1] at hpEq
          rw [← hcol2 0] at hpEq
          have hpair := H_2.hi.collarHiHomeo.symm.injective (Subtype.ext hpEq)
          have hm_top : m₁ = topSliceUpperHalf H_2 a _ := (congrArg Prod.fst hpair).symm
          by_cases hx1 : ‖p.1.1‖ ≤ 1
          · rw [hm_top, topSliceUpperHalf_le_one H_2 a _ hx1] at hnot_H3_2
            exact hnot_H3_2 a ha_S (by rw [H_2.hiBelt3_collar a _]; exact ((H_2.hi.h3Chart a).symm _).2)
          · push Not at hx1
            have hfl := H_2.hiFlow_collar _
            rw [← hm_top, hcol2 0] at hfl
            have ha_not2 : a ∉ S_shr2 := fun h => by rcases h with rfl | hK; exact hab rfl; exact ha_other hK
            rw [shrinkUpperHalf_5d_hiTube_not_mem H_1 S_shr2 _ _ _ ha_not2] at hfl
            have hφa : φ_fn a = Homeomorph.refl _ := if_neg hab
            exact hm_U _ (hU_contains a ha_S ⟨_, rfl⟩) (by simpa [H_1, reparamUpperHalf_5d, hφa] using hfl.symm)
        · push Not at hy1
          have hx1 : ‖p.1.1‖ ≤ 1 := by rcases p.2.2.2 with h | h; exact h; linarith
          rw [embL5UpperHalf_on_H3 H_2 a _ _ p ⟨hx1, hy1.le⟩] at hpEq
          exact hnot_H3_2 a ha_S (by rw [hcol2 0, ← hpEq]; exact ((H_2.hi.h3Chart a).symm _).2)
      · rw [hcol3 0, hH3_tube_a] at hmEq
        refine hm_U (att_a.framing (q.1, ⟨(ρ_a_shr * cT a) • q.2.1, _⟩)) ?_ hmEq
        refine hU_contains a ha_S ⟨(q.1, ⟨ρ_a_shr • q.2.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hρashr_pos]
          nlinarith [mem_closedBall_zero_iff.mp q.2.2, hρashr_le]⟩), ?_⟩
        rw [hatt_tube a ha_S]; congr 1; exact Prod.ext rfl (Subtype.ext (by rw [smul_smul]; congr 1; ring))
    have hm_out3 : m₁ ∈ (⋃ j ∈ ({a} : Set κ), U_top H_3 j)ᶜ := fun hmem => by
      rcases mem_iUnion₂.mp hmem with ⟨k, hk, hU⟩; rw [Set.mem_singleton_iff.mp hk] at hU; exact hm_notU3_a hU
    set x₀ : UpperHalfPeeledSlice H_3 {a} :=
      ⟨(H_3.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H_3 {a} hm_out3⟩
    have hΨ12_fix_x0 : ∀ t : unitInterval, Ψ_12_sl.homeo t x₀ = x₀ := fun t =>
      liftIsotopyToPeeledSlice_apply_outside H_3 {a} Ψ_12.toGlobal K_12 hK12_cpt hΨ12_fix hK12_disj_C3 t
        fun ⟨m, hmK, hmEq⟩ => hm_U m (hK12_U hmK) (hmEq.trans (hcol3 0))
    have hΨ3_fix_x0 : ∀ t : unitInterval, Ψ_3.homeo t x₀ = x₀ := fun t =>
      extendIsotopyOfOpenEmbEuc4_apply_outside isOpen_beltEucDom Subset.rfl φ_belt hφ_belt_emb Φ_3.toAmbient t
        fun ⟨z, _, hzEq⟩ => by
          have hval : (φ_belt z).1 = (H_3.hi.collarHiHomeo.symm (m₁, 0)).1 := congrArg Subtype.val hzEq
          by_cases hgt : (1 / 2 : ℝ) < ‖(beltEucToBallSphere z).1.1‖
          · dsimp only [φ_belt, Function.comp_apply] at hval
            rw [extendedBeltChartUpperHalfPeeled_gt_half H_3 {a} hab.symm att_b2 hb2_inj hcT'_pos hcT'4 hH3_tube_b hDisj_C3_b _ hgt] at hval
            exact hm_U _ (hb2_range ▸ hU_contains b hb_S <| ⟨_, rfl⟩) (hval.trans (hcol3 0))
          · push Not at hgt
            have hlt1 : ‖(beltEucToBallSphere z).1.1‖ < 1 := by linarith
            dsimp only [φ_belt, Function.comp_apply] at hval
            rw [extendedBeltChartUpperHalfPeeled_lt_one H_3 {a} hab.symm att_b2 hb2_inj hcT'_pos hcT'4 hH3_tube_b hDisj_C3_b _ hlt1] at hval
            have h2Y : ‖(2 : ℝ) • (beltEucToBallSphere z).1.1‖ ≤ 1 := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
            exact hnot_H3_3_ne b hb_S hab.symm (hval ▸ beltChartUpperHalfPeeled_mem_H3_of_le_one H_3 {a} hab.symm _ h2Y _)
    have hΨtot_symm_fix : ∀ t : unitInterval, Ψ_tot.symm.homeo t x₀ = x₀ := fun t => by
      have hfwd_fix : ∀ s : unitInterval, Ψ_tot.homeo s x₀ = x₀ := fun s => by
        unfold Ψ_tot GlobalIsotopy.trans GlobalIsotopy.homeo; dsimp only; split_ifs
        · exact hΨ12_fix_x0 _
        · rw [hΨ12_fix_x0 1]; exact hΨ3_fix_x0 _
      have hsym_eq : Ψ_tot.symm.homeo t = (Ψ_tot.homeo t).symm := by
        ext z; unfold GlobalIsotopy.symm GlobalIsotopy.homeo; dsimp only; rfl
      rw [hsym_eq]; exact (Ψ_tot.homeo t).injective (by rw [(Ψ_tot.homeo t).apply_symm_apply, hfwd_fix t])
    have hcol4 : ∀ s : unitInterval, (H_4.hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1 := fun s =>
      (slideUpperHalf_5d_collarHi_outside H_3 {a} hs₀0 hs₀_hi T_new hT_cont hT_inj hT_disj hT_lf hT_inact
        Ψ_tot.symm hΦ_tubes hm_out3 hΨtot_symm_fix s).trans (hcol3 s)
    refine ⟨hcol4, fun k hk hmem => ?_⟩
    change (H_4.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ H_4.hi.H3 k at hmem
    by_cases hka : k = a
    · subst hka
      obtain ⟨hB, _, _⟩ := H_4.hi_inter_collar_H3 k m₁ 0 _ (by
        have hch := (H_4.hi.h3Chart k).symm_apply_apply ⟨(H_4.hi.collarHiHomeo.symm (m₁, 0)).1, hmem⟩
        exact (congrArg Subtype.val hch).symm)
      -- `H_4.hi.H3 a` ONLY meets `H_4.hi.collarHiHomeo.symm (m₁, 0)` on `U_top H_3 a`!
      set qH := H_4.hi.h3Chart k ⟨(H_4.hi.collarHiHomeo.symm (m₁, 0)).1, hmem⟩
      have h1 : (H_4.hi.collarHiHomeo.symm (m₁, 0)).1 = ((H_4.hi.h3Chart k).symm qH).1 :=
        (congrArg Subtype.val ((H_4.hi.h3Chart k).symm_apply_apply _)).symm
      rw [hcol4 0, ← hcol3 0] at h1
      -- `qH.1 ∈ ModelBelt3` means `‖(modelH3ToDiskCap qH).2‖ = 1` and `‖(modelH3ToDiskCap qH).1‖ ≤ 1`,
      -- so `((H_4.hi.h3Chart k).symm qH).1 = embL5Slide k pH` lies in `slideCollarHomeo` at `topSliceUpperHalf H_3 k p ∈ U_top H_3 k`!
      let d := modelH3ToDiskCap (H_3.hi_r₀_pos k) qH
      have hd1 : ‖d.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp d.1.2
      have hd2 : ‖d.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp ((modelH3ToDiskCap_mem_ModelBelt3 (H_3.hi_r₀_pos k) qH).mp hB)
      let pH : L5 := ⟨(d.1.1, d.2.1), ⟨by linarith, by linarith, Or.inl hd1⟩⟩
      have hRhs : ((H_4.hi.h3Chart k).symm qH).1 = embL5Slide H_3 {k} hs₀0 hs₀_hi T_new
          (fun j hj q => (hΦ_tubes j hj q).1) Ψ_tot.symm k rfl pH :=
        slideUpperHalf_5d_h3Chart_active H_3 {k} hs₀0 hs₀_hi T_new hT_cont hT_inj hT_disj hT_lf hT_inact
          Ψ_tot.symm hΦ_tubes rfl qH
      rw [hRhs] at h1
      let pj : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2 :=
        (⟨d.1.1, mem_closedBall_zero_iff.mpr (by linarith)⟩, ⟨d.2.1, mem_sphere_zero_iff_norm.mpr hd2⟩)
      have hact := slideCollarHomeo_apply_active H_3 {k} hs₀0 hs₀_hi T_new hT_cont hT_inj hT_disj
        (fun j hj q => (hΦ_tubes j hj q).1) Ψ_tot.symm (fun j hj q => (hΦ_tubes j hj q).2) rfl pj 0 hs₀0.le
      have hp_eq : (⟨(pj.1.1, (1 + (0 : unitInterval).1 / s₀) • pj.2.1), _⟩ : L5) = pH := by
        apply Subtype.ext; apply Prod.ext rfl; change (1 + (0 : ℝ) / s₀) • d.2.1 = d.2.1
        rw [zero_div, add_zero, one_smul]
      rw [hp_eq] at hact
      have hcol_eq : (H_4.hi.collarHiHomeo.symm (m₁, 0)).1 = (H_4.hi.collarHiHomeo.symm (topSliceUpperHalf H_3 k pj, 0)).1 := by
        rw [hcol4 0, ← hcol3 0, h1, ← hact]; rfl
      have hm_eq : m₁ = topSliceUpperHalf H_3 k pj :=
        congrArg Prod.fst (H_4.hi.collarHiHomeo.symm.injective (Subtype.ext hcol_eq))
      exact hm_notU3_a ⟨pj, by change ‖d.1.1‖ < 2; linarith, hm_eq.symm⟩
    · rw [(slideUpperHalf_5d_H3_not_mem H_3 {a} hs₀0 hs₀_hi T_new hT_cont hT_inj hT_disj hT_lf hT_inact
        Ψ_tot.symm hΦ_tubes hka).1, hcol4 0, ← hcol3 0] at hmem
      exact hnot_H3_3_ne k hk hka hmem
  -- Inactive handle charts are unchanged, including their top marking outside the block.
  have hinact : ∀ k : κ, k ∉ S_blk →
      H'.hiTube k = H.hiTube k ∧ H'.hi.H3 k = H.hi.H3 k ∧
      ∀ q : ModelH3, ((H'.hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1 := by
    intro k hk
    have hka : k ≠ a := fun h => hk (h ▸ ha_S)
    have hkb : k ≠ b := fun h => hk (h ▸ hb_S)
    have hk_not2 : k ∉ S_shr2 := fun h => by
      rcases h with rfl | hO; exact hkb rfl; exact hk (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hO))
    have hφ1 : φ_fn k = Homeomorph.refl _ := if_neg hkb
    have hφ4 : φ_inv k = Homeomorph.refl _ := if_neg hkb
    have h1 := reparamUpperHalf_5d_H3_eq H φ_fn k hφ1
    have h2 := shrinkUpperHalf_5d_H3_not_mem H_1 S_shr2 ρ_2 hρ2_pos hρ2_le hk_not2
    have h3 := shrinkUpperHalf_5d_H3_not_mem H_2 {a} _ _ _ hka
    have h4 := slideUpperHalf_5d_H3_not_mem H_3 {a} hs₀0 hs₀_hi T_new hT_cont hT_inj hT_disj hT_lf hT_inact
      Ψ_tot.symm hΦ_tubes hka
    have h5 := reparamUpperHalf_5d_H3_eq H_4 φ_inv k hφ4
    refine ⟨?_, by rw [h5.1, h4.1, h3.1, h2.1, h1.1], fun q => by rw [h5.2, h4.2, h3.2, h2.2, h1.2]⟩
    funext q; change H_4.hiTube k (φ_inv k q.1, q.2) = H.hiTube k q
    rw [hφ4]; dsimp only [Homeomorph.refl_apply]
    rw [slideUpperHalf_5d_hiTube, hT_inact k hka, hH3_tube_inact k hk]
  have hBelt_inact : ∀ k : κ, k ∉ S_blk → H'.hiBelt3 k = H.hiBelt3 k := by
    intro k hk
    funext q
    let m₁ := H.hiBelt3 k q
    have hmem : (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ H.hi.H3 k := by
      change (H.hi.collarHiHomeo.symm (H.hiBelt3 k q, 0)).1 ∈ H.hi.H3 k
      rw [H.hiBelt3_collar]
      exact ((H.hi.h3Chart k).symm _).2
    have hout : ∀ j ∈ S_blk, (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H.hi.H3 j := by
      intro j hj hm
      exact Set.disjoint_left.mp (H.hi.disjoint_H3 (fun h : k = j => hk (h.symm ▸ hj))) hmem hm
    have hbot_out : ∀ m ∈ U_blk, H.hi.botEmb m ≠ (H.hi.collarHiHomeo.symm (m₁, 0)).1 := by
      intro m hm hEq
      rw [show (H.hi.collarHiHomeo.symm (m₁, 0)).1 = ((H.hi.h3Chart k).symm ⟨q.1, q.2.1⟩).1 from
        H.hiBelt3_collar k q] at hEq
      obtain ⟨hA, hAeq⟩ := H.hi_inter_bot_H3 k m _ hEq
      rw [hAeq, H.hiAtt_eq_hiTube] at hm
      exact Set.disjoint_left.mp (hU_disj k hk) hm ⟨_, rfl⟩
    have hcol := (hH_col_out_step m₁ hout hbot_out).1 0
    have hEq : (H'.hi.collarHiHomeo.symm (H'.hiBelt3 k q, 0)).1 =
        (H'.hi.collarHiHomeo.symm (m₁, 0)).1 := by
      rw [H'.hiBelt3_collar, (hinact k hk).2.2, hcol]
      exact (H.hiBelt3_collar k q).symm
    exact congrArg Prod.fst (H'.hi.collarHiHomeo.symm.injective (Subtype.ext hEq))
  refine ⟨H', att_a', cT', hcT', rfl, rfl, hBelt_inact, hinact, ?_, hH_col_out_step,
    hatt_a'_inj, hatt_a'_reg, ?_, ?_, ?_, ?_⟩
  · -- Collar above `s₀` 100% untouched!
    intro m₁ s hs
    have hs12 : (1 / 2 : ℝ) ≤ s.1 := le_trans hs₀_lo hs
    change (H_4.hi.collarHiHomeo.symm (m₁, s)).1 = _
    rw [slideUpperHalf_5d_collarHi_high H_3 {a} hs₀0 hs₀_hi T_new hT_cont hT_inj hT_disj hT_lf hT_inact
      Ψ_tot.symm hΦ_tubes m₁ s hs,
      shrinkUpperHalf_5d_collarHi_outside H_2 {a} _ _ _ m₁ s (Or.inr hs12),
      shrinkUpperHalf_5d_collarHi_outside H_1 S_shr2 ρ_2 hρ2_pos hρ2_le m₁ s (Or.inr hs12)]
    rfl
  · -- All block tubes `H'.hiTube k` (`k ∈ S_blk`) stay inside `U_blk`!
    intro k hk; rintro _ ⟨⟨θ, w⟩, rfl⟩
    change H_4.hiTube k (φ_inv k θ, w) ∈ U_blk
    rw [slideUpperHalf_5d_hiTube]
    by_cases hka : k = a
    · subst hka; exact hatt_a'_U (hT_range_a_sub ⟨(φ_inv k θ, w), rfl⟩)
    · rw [hT_inact k hka]
      by_cases hkb : k = b
      · subst hkb; rw [hH3_tube_b]; exact hb2_range ▸ hU_contains k hk <| ⟨_, rfl⟩
      · have hkO : k ∈ K_other := by
          rcases Finset.mem_insert.mp hk with rfl | h1
          · exact False.elim (hka rfl)
          · rcases Finset.mem_insert.mp h1 with rfl | h2; exact False.elim (hkb rfl); exact h2
        rw [hH3_tube_other k hkO]
        refine hU_contains k hk ⟨(φ_inv k θ, ⟨ρ_2 k • w.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hρ2_pos k)]
          nlinarith [mem_closedBall_zero_iff.mp w.2, hρ2_le k]⟩), ?_⟩
        rw [hatt_tube k hk]; congr 1; exact Prod.ext rfl (Subtype.ext (by rw [smul_smul]; congr 1; ring))
  · -- Tube formula for `a`:
    intro θ w
    change H_4.hiTube a (φ_inv a θ, w) = _
    have hφa : φ_inv a = Homeomorph.refl _ := if_neg hab
    rw [hφa, slideUpperHalf_5d_hiTube]; dsimp only [Homeomorph.refl_apply, T_new, cT']
    rw [if_pos rfl, if_pos rfl]
  · -- Tube formula for `k ∈ insert b K_other`:
    intro k hk θ w
    have hka : k ≠ a := by rcases Finset.mem_insert.mp hk with rfl | hO; exact hab.symm; exact fun h => ha_other (h ▸ hO)
    change H_4.hiTube k (φ_inv k θ, w) = _
    rw [slideUpperHalf_5d_hiTube, hT_inact k hka]
    by_cases hkb : k = b
    · subst hkb
      have hφb : φ_inv k = φ_b.toHomeo.symm := if_pos rfl
      rw [hφb, hH3_tube_b]
      change att_b.framing (φ_b.toHomeo (φ_b.toHomeo.symm θ), ⟨0 + (2 * cT k) • (cT_b2' • w.1), _⟩) = _
      congr 1; apply Prod.ext (φ_b.toHomeo.apply_symm_apply θ); apply Subtype.ext
      dsimp only [cT']; rw [if_neg hka, if_pos rfl, zero_add, smul_smul]; congr 1; ring
    · have hkO : k ∈ K_other := (Finset.mem_insert.mp hk).resolve_left hkb
      have hφk : φ_inv k = Homeomorph.refl _ := if_neg hkb
      rw [hφk]; dsimp only [Homeomorph.refl_apply]; rw [hH3_tube_other k hkO]
      congr 1; apply Prod.ext rfl; apply Subtype.ext
      dsimp only [cT']; rw [if_neg hka, if_neg hkb]
  · -- Exact transversality & algebraic intersection additivity/subtraction!
    intro i
    obtain ⟨hfin_raw, htr_raw, halg_raw_i⟩ := halg_raw i
    have hfin' : {p : SphereS2 × SphereS2 | (T i).core p.1 = att_a'.core p.2}.Finite := by rwa [hatt_a'_core]
    refine ⟨hfin', fun x y hxy => ?_, ?_⟩
    · rw [att_a'_raw.shiftFrame_zero_localCoreMapStep2 _ _ _ y]
      exact htr_raw x y (by rwa [hatt_a'_core] at hxy)
    · have hsame : annularSphereAlgInter orient (T i) att_a' hfin' = annularSphereAlgInter orient (T i) att_a'_raw hfin_raw := by
        unfold annularSphereAlgInter
        let eSet : ↥{p : SphereS2 × SphereS2 | (T i).core p.1 = att_a'.core p.2} ≃
            ↥{p : SphereS2 × SphereS2 | (T i).core p.1 = att_a'_raw.core p.2} := Equiv.setCongr (by rw [hatt_a'_core])
        letI : Fintype ↥{p : SphereS2 × SphereS2 | (T i).core p.1 = att_a'.core p.2} := hfin'.fintype
        letI : Fintype ↥{p : SphereS2 × SphereS2 | (T i).core p.1 = att_a'_raw.core p.2} := hfin_raw.fintype
        rw [← Equiv.sum_comp eSet.symm]
        exact Finset.sum_congr rfl fun p _ => by
          dsimp only [eSet, Equiv.setCongr_symm, Equiv.setCongr_apply]
          rw [att_a'_raw.shiftFrame_zero_localCoreMapStep2]
      rw [hsame, halg_raw_i, (hT_b2_props i).choose_spec.2.2]


end Part4SingleAnnularHandleSlide

end Poincare4DModern.Outer
