import Poincare4DModern.Outer.BKKPR20_Step3_A7_BeltDuals5D
import Poincare4DModern.Outer.BKKPR20_Step3_OuterCollarsAndDualsBuild5D

/-!
# W2-A7 Module 12: Attaching Duals & Full Closure of `Step3FingerMoveProducer_A7`

Closes the W2-A7 Step 3 N4 finger-move geometric-dual producer `Step3FingerMoveProducer_A7`
(`BKKPR20_Step3_A7_Interface5D.lean:59`) together with S3's additive regular-dual chosen-output
certificate (`exists_step3_fingerMoveProducer_regular_A7`):

1. `exists_controlled_loop_filling_compl_belt_and_att_A7`: given a controlled loop filler in
   `M \ Obs_att` and belt duals `S_dual` for pairwise-disjoint embedded belt spheres `belt`
   avoiding `Obs_att`, produces a controlled loop filler in `M \ (Obs_belt ∪ Obs_att)` via
   smoothing, transversality to nearby belt spheres, and meridional capping into `S_dual`.
2. `exists_step3_fingerMoveProducer_regular_A7`: runs Module 11 (`exists_belt_duals_by_finger_moves_A7`)
   to obtain `(A₁, S_dual)`, rescales to handle tubes `A₁' := A₁.rescaleToTubes_A7`, rescales the
   middle-level control map via `exists_rescaled_middleLevel_both_halfComplement_loop_filling_5d`,
   builds parallel pushoffs `S'` of `A₁'.belt` and a `DualCollarSystem_A7` for `(A₁'.att, S')`,
   constructs independent clean Whitney discs `W_T m` in `M_mid \ (Obs_att ∪ Obs_belt)` via
   `exists_framed_whitney_disc_on_collar_int_disj_4d_A7`, executes the Whitney move via
   `exists_dual_spheres_from_clean_whitney_discs_A7` to obtain attaching duals `T_dual`, and
   assembles `G : Step3GeometricDualPackage_A7 A₁'.belt A₁'.att` with full bijective framed
   derivatives everywhere.
3. `step3FingerMoveProducer_A7 : Step3FingerMoveProducer_A7`.
-/

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff InnerProductSpace unitInterval BigOperators
open Set Metric Filter Topology Function
open Poincare4DModern.Core Poincare4DModern.DiffTop

namespace Poincare4DModern.Outer

/-! ## Part 1 — Local Disc-Pasting Helpers & Controlled Loop Filling in `M \ (Belt ∪ Att)` -/

section ComplBeltAndAttLoopFilling

private lemma continuous_of_closed_fin_cover_A7
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {m : ℕ}
    {A_out : Set X} {A_k : Fin m → Set X}
    (hA_out : IsClosed A_out) (hA_k : ∀ k, IsClosed (A_k k))
    (hcov : ∀ x : X, x ∈ A_out ∨ ∃ k : Fin m, x ∈ A_k k)
    {F D : X → Y} {g_k : Fin m → X → Y}
    (hD : Continuous D) (hg_k : ∀ k, ContinuousOn (g_k k) (A_k k))
    (hF_out : ∀ x ∈ A_out, F x = D x)
    (hF_k : ∀ k, ∀ x ∈ A_k k, F x = g_k k x) :
    Continuous F := by
  rw [continuous_iff_isClosed]; intro C hC
  have hpre : F ⁻¹' C = (A_out ∩ D ⁻¹' C) ∪ ⋃ k : Fin m, (A_k k ∩ g_k k ⁻¹' C) := by
    ext x; constructor
    · intro hxC
      rcases hcov x with hxout | ⟨k, hxk⟩
      · exact Or.inl ⟨hxout, by change D x ∈ C; rw [← hF_out x hxout]; exact hxC⟩
      · exact Or.inr (mem_iUnion.mpr ⟨k, hxk, by change g_k k x ∈ C; rw [← hF_k k x hxk]; exact hxC⟩)
    · rintro (⟨hxout, hxC⟩ | hxU)
      · change F x ∈ C; rw [hF_out x hxout]; exact hxC
      · rcases mem_iUnion.mp hxU with ⟨k, hxk, hxC⟩
        change F x ∈ C; rw [hF_k k x hxk]; exact hxC
  rw [hpre]
  exact (hA_out.inter (hC.preimage hD)).union
    (isClosed_iUnion_of_finite fun k => (hg_k k).preimage_isClosed_of_isClosed (hA_k k) hC)

private theorem paste_disc_meridional_caps_A7
    {M : Type*} [TopologicalSpace M]
    (D : C(ClosedD2, M))
    {m : ℕ} (u : Fin m → Euc 2) (ρ : Fin m → ℝ) (hρ : ∀ k, 0 < ρ k)
    (hB_in_open : ∀ k, Metric.closedBall (u k) (ρ k) ⊆ OpenD2)
    (hB_pw : Pairwise (fun k₁ k₂ =>
      Disjoint (Metric.closedBall (u k₁) (ρ k₁)) (Metric.closedBall (u k₂) (ρ k₂))))
    (H : Fin m → C(ClosedD2, M))
    (hH_bdy : ∀ (k : Fin m) (z : BoundaryS1),
      H k (boundaryS1ToD2 z) =
        D ⟨u k + ρ k • (z : Euc 2),
          Metric.ball_subset_closedBall (hB_in_open k (by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_eq_abs, abs_of_pos (hρ k), norm_eq_one_of_boundaryS1, mul_one]))⟩) :
    ∃ D' : C(ClosedD2, M),
      (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) = D (boundaryS1ToD2 z)) ∧
      (∀ x : ClosedD2, (∀ k : Fin m, (x : Euc 2) ∉ Metric.ball (u k) (ρ k)) → D' x = D x) ∧
      (∀ (k : Fin m) (x : ClosedD2), (x : Euc 2) ∈ Metric.closedBall (u k) (ρ k) →
        D' x ∈ Set.range (H k)) := by
  classical
  let A_k : Fin m → Set ClosedD2 := fun k => {x : ClosedD2 | (x : Euc 2) ∈ Metric.closedBall (u k) (ρ k)}
  let A_out : Set ClosedD2 := {x : ClosedD2 | ∀ k : Fin m, (x : Euc 2) ∉ Metric.ball (u k) (ρ k)}
  have hA_k_cl : ∀ k : Fin m, IsClosed (A_k k) := fun k => Metric.isClosed_closedBall.preimage continuous_subtype_val
  have hA_out_cl : IsClosed A_out := by
    have hEq : A_out = (Subtype.val ⁻¹' (⋃ k : Fin m, Metric.ball (u k) (ρ k)))ᶜ := by
      ext x
      simp only [A_out, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion, not_exists]
    rw [hEq]; exact ((isOpen_iUnion fun k => Metric.isOpen_ball).preimage continuous_subtype_val).isClosed_compl
  have hcov : ∀ x : ClosedD2, x ∈ A_out ∨ ∃ k : Fin m, x ∈ A_k k := fun x => by
    by_cases hex : ∃ k : Fin m, x ∈ A_k k
    · exact Or.inr hex
    · left; intro k hbk
      have hcl : (x : Euc 2) ∈ Metric.closedBall (u k) (ρ k) := Metric.ball_subset_closedBall hbk
      exact hex ⟨k, hcl⟩
  let rescalePt (k : Fin m) (x : ClosedD2) : ClosedD2 :=
    ⟨if h : x ∈ A_k k then (ρ k)⁻¹ • ((x : Euc 2) - u k) else 0, by
      by_cases h : x ∈ A_k k
      · rw [dite_eq_left h, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (hρ k), inv_mul_le_iff₀ (hρ k), mul_one]
        exact dist_eq_norm (x : Euc 2) (u k) ▸ Metric.mem_closedBall.mp h
      · rw [dite_eq_right h]; exact mem_closedBall_self zero_le_one⟩
  have hrescale_cont : ∀ k : Fin m, ContinuousOn (rescalePt k) (A_k k) := fun k => by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact ((continuous_subtype_val.sub (continuous_const (y := u k))).const_smul (ρ k)⁻¹).continuousOn.congr fun x hx => by
      change (if h : x ∈ A_k k then (ρ k)⁻¹ • ((x : Euc 2) - u k) else 0) = (ρ k)⁻¹ • ((x : Euc 2) - u k)
      rw [dite_eq_left hx]
  let g_k (k : Fin m) (x : ClosedD2) : M := H k (rescalePt k x)
  have hg_k_cont : ∀ k : Fin m, ContinuousOn (g_k k) (A_k k) := fun k => (H k).continuous.comp_continuousOn (hrescale_cont k)
  let D'fun : ClosedD2 → M := fun x => if h : ∃ k : Fin m, x ∈ A_k k then g_k (Classical.choose h) x else D x
  have hD'_on_Ak : ∀ (k : Fin m) (x : ClosedD2), x ∈ A_k k → D'fun x = g_k k x := fun k x hxk => by
    have hex : ∃ j : Fin m, x ∈ A_k j := ⟨k, hxk⟩
    dsimp only [D'fun]; rw [dite_eq_left hex]
    have hch_eq : Classical.choose hex = k := by
      by_contra hne; exact Set.disjoint_left.mp (hB_pw hne) (Classical.choose_spec hex) hxk
    rw [hch_eq]
  have hD'_on_out : ∀ x ∈ A_out, D'fun x = D x := fun x hx => by
    by_cases hex : ∃ k : Fin m, x ∈ A_k k
    · rcases hex with ⟨k, hxk⟩
      rw [hD'_on_Ak k x hxk]
      have hnot_ball : (x : Euc 2) ∉ Metric.ball (u k) (ρ k) := hx k
      have hdist_le : ‖(x : Euc 2) - u k‖ ≤ ρ k := dist_eq_norm (x : Euc 2) (u k) ▸ Metric.mem_closedBall.mp hxk
      have hdist_ge : ρ k ≤ ‖(x : Euc 2) - u k‖ :=
        not_lt.mp (fun hlt => hnot_ball (Metric.mem_ball.mpr ((dist_eq_norm (x : Euc 2) (u k)).symm ▸ hlt)))
      have hdist_eq : ‖(x : Euc 2) - u k‖ = ρ k := le_antisymm hdist_le hdist_ge
      let z : BoundaryS1 := ⟨(ρ k)⁻¹ • ((x : Euc 2) - u k), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (hρ k), hdist_eq, inv_mul_cancel₀ (hρ k).ne']⟩
      have hres : rescalePt k x = boundaryS1ToD2 z := Subtype.ext (by
        change (if h : x ∈ A_k k then (ρ k)⁻¹ • ((x : Euc 2) - u k) else 0) = (ρ k)⁻¹ • ((x : Euc 2) - u k)
        rw [dite_eq_left hxk])
      have hpt : (⟨u k + ρ k • (z : Euc 2),
          Metric.ball_subset_closedBall (hB_in_open k (by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_eq_abs, abs_of_pos (hρ k), norm_eq_one_of_boundaryS1, mul_one]))⟩ : ClosedD2) = x :=
        Subtype.ext (by
          change u k + ρ k • ((ρ k)⁻¹ • ((x : Euc 2) - u k)) = (x : Euc 2)
          rw [smul_smul, mul_inv_cancel₀ (hρ k).ne', one_smul, add_sub_cancel])
      change H k (rescalePt k x) = D x; rw [hres, hH_bdy k z, hpt]
    · dsimp only [D'fun]; rw [dite_eq_right hex]
  have hD'_cont : Continuous D'fun :=
    continuous_of_closed_fin_cover_A7 hA_out_cl hA_k_cl hcov D.continuous hg_k_cont hD'_on_out hD'_on_Ak
  refine ⟨⟨D'fun, hD'_cont⟩, ?_, ?_, ?_⟩
  · intro z
    exact hD'_on_out (boundaryS1ToD2 z) fun k hbk => by
      have hlt : ‖(z : Euc 2)‖ < 1 := mem_ball_zero_iff.mp (hB_in_open k (Metric.ball_subset_closedBall hbk))
      linarith [norm_eq_one_of_boundaryS1 z]
  · intro x hx; exact hD'_on_out x hx
  · intro k x hxk; change D'fun x ∈ Set.range (H k); rw [hD'_on_Ak k x hxk]; exact ⟨rescalePt k x, rfl⟩

private theorem glue_disc_and_boundary_homotopy_A7
    {M : Type*} [TopologicalSpace M]
    (D_in : C(ClosedD2, M)) (γ : C(BoundaryS1, M))
    (H_hom : C(unitInterval × BoundaryS1, M))
    (hH0 : ∀ z : BoundaryS1, H_hom (0, z) = γ z)
    (hH1 : ∀ z : BoundaryS1, H_hom (1, z) = D_in (boundaryS1ToD2 z)) :
    ∃ D_out : C(ClosedD2, M),
      (∀ z : BoundaryS1, D_out (boundaryS1ToD2 z) = γ z) ∧
      (∀ w : ClosedD2, D_out w ∈ Set.range D_in ∨ D_out w ∈ Set.range H_hom) := by
  let z_ref : BoundaryS1 := ⟨EuclideanSpace.single 0 (1 : ℝ), by rw [mem_sphere_zero_iff_norm]; simp⟩
  let A_in : Set ClosedD2 := {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ 1 / 2}
  let A_out : Set ClosedD2 := {w : ClosedD2 | 1 / 2 ≤ ‖(w : Euc 2)‖}
  let doubleIn : ClosedD2 → ClosedD2 := fun w =>
    ⟨if h : ‖(w : Euc 2)‖ ≤ 1 / 2 then (2 : ℝ) • (w : Euc 2) else 0, by
      by_cases h : ‖(w : Euc 2)‖ ≤ 1 / 2
      · rw [dite_eq_left h, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
      · rw [dite_eq_right h]; exact mem_closedBall_self zero_le_one⟩
  let uDir : ClosedD2 → BoundaryS1 := fun w =>
    ⟨if h : (w : Euc 2) = 0 then z_ref.1 else ‖(w : Euc 2)‖⁻¹ • (w : Euc 2), by
      by_cases h : (w : Euc 2) = 0
      · rw [dite_eq_left h]; exact z_ref.2
      · rw [dite_eq_right h, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (norm_pos_iff.mpr h), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
  let sRad : ClosedD2 → unitInterval := fun w =>
    ⟨max 0 (min 1 (2 - 2 * ‖(w : Euc 2)‖)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let Dfun : ClosedD2 → M := fun w =>
    if ‖(w : Euc 2)‖ ≤ 1 / 2 then D_in (doubleIn w) else H_hom (sRad w, uDir w)
  have h1_cont : ContinuousOn (fun w : ClosedD2 => D_in (doubleIn w)) A_in :=
    D_in.continuous.comp_continuousOn (by
      rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
      exact (continuous_subtype_val.const_smul (2 : ℝ)).continuousOn.congr fun w hw => by
        have h1 : ‖(w : Euc 2)‖ ≤ 1 / 2 := hw
        change (if h : ‖(w : Euc 2)‖ ≤ 1 / 2 then (2 : ℝ) • (w : Euc 2) else 0) = (2 : ℝ) • (w : Euc 2)
        rw [dite_eq_left h1])
  have h2_cont : ContinuousOn (fun w : ClosedD2 => H_hom (sRad w, uDir w)) A_out := by
    have hu_cont : ContinuousOn uDir A_out := by
      rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
      have hne : ∀ w ∈ A_out, (w : Euc 2) ≠ 0 := fun w hw h0 => by
        have h1 : (1 / 2 : ℝ) ≤ ‖(w : Euc 2)‖ := hw; rw [h0, norm_zero] at h1; linarith
      exact ((continuous_subtype_val.norm.continuousOn.inv₀
        fun w hw => norm_ne_zero_iff.mpr (hne w hw)).smul continuous_subtype_val.continuousOn).congr fun w hw => by
          change (if h : (w : Euc 2) = 0 then z_ref.1 else ‖(w : Euc 2)‖⁻¹ • (w : Euc 2)) = ‖(w : Euc 2)‖⁻¹ • (w : Euc 2)
          rw [dite_eq_right (hne w hw)]
    exact H_hom.continuous.comp_continuousOn
      ((Continuous.subtype_mk (continuous_const.max (continuous_const.min
        (continuous_const.sub (continuous_const.mul continuous_subtype_val.norm)))) _).continuousOn.prodMk hu_cont)
  have hseam : ∀ w : ClosedD2, ‖(w : Euc 2)‖ = 1 / 2 → D_in (doubleIn w) = H_hom (sRad w, uDir w) := fun w hw => by
    have hw_ne : (w : Euc 2) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw; norm_num at hw
    have hd_eq : doubleIn w = boundaryS1ToD2 (uDir w) := Subtype.ext (by
      change (if h : ‖(w : Euc 2)‖ ≤ 1 / 2 then (2 : ℝ) • (w : Euc 2) else 0) =
        (if h : (w : Euc 2) = 0 then z_ref.1 else ‖(w : Euc 2)‖⁻¹ • (w : Euc 2))
      rw [dite_eq_left hw.le, dite_eq_right hw_ne, hw]; norm_num)
    have hs1 : sRad w = 1 := Subtype.ext (by change max 0 (min 1 (2 - 2 * ‖(w : Euc 2)‖)) = 1; rw [hw]; norm_num)
    rw [hd_eq, hs1, hH1 (uDir w)]
  have hDfun_cont : Continuous Dfun := by
    have hcov : A_in ∪ A_out = Set.univ := by
      ext w; simp only [A_in, A_out, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_le continuous_subtype_val.norm continuous_const)
      (isClosed_le continuous_const continuous_subtype_val.norm)
    · exact h1_cont.congr fun w hw => by
        have hle : ‖(w : Euc 2)‖ ≤ 1 / 2 := hw
        dsimp only [Dfun]; rw [ite_eq_left hle]
    · exact h2_cont.congr fun w hw => by
        dsimp only [Dfun]
        by_cases hle : ‖(w : Euc 2)‖ ≤ 1 / 2
        · rw [ite_eq_left hle]; exact hseam w (le_antisymm hle hw)
        · rw [ite_eq_right hle]
  refine ⟨⟨Dfun, hDfun_cont⟩, fun z => ?_, fun w => ?_⟩
  · change Dfun (boundaryS1ToD2 z) = γ z
    have hnorm : ‖((boundaryS1ToD2 z : ClosedD2) : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 z
    have hnot : ¬ (‖((boundaryS1ToD2 z : ClosedD2) : Euc 2)‖ ≤ 1 / 2) := by linarith
    dsimp only [Dfun]; rw [ite_eq_right hnot]
    have hs0 : sRad (boundaryS1ToD2 z) = 0 := Subtype.ext (by
      change max 0 (min 1 (2 - 2 * ‖((boundaryS1ToD2 z : ClosedD2) : Euc 2)‖)) = 0; rw [hnorm]; norm_num)
    have hu : uDir (boundaryS1ToD2 z) = z := Subtype.ext (by
      have hne : ((boundaryS1ToD2 z : ClosedD2) : Euc 2) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
      change (if h : ((boundaryS1ToD2 z : ClosedD2) : Euc 2) = 0 then z_ref.1
        else ‖((boundaryS1ToD2 z : ClosedD2) : Euc 2)‖⁻¹ • ((boundaryS1ToD2 z : ClosedD2) : Euc 2)) = z.1
      rw [dite_eq_right hne, hnorm, inv_one, one_smul]; rfl)
    rw [hs0, hu, hH0 z]
  · change Dfun w ∈ Set.range D_in ∨ Dfun w ∈ Set.range H_hom
    dsimp only [Dfun]; split_ifs
    · exact Or.inl ⟨doubleIn w, rfl⟩
    · exact Or.inr ⟨(sRad w, uDir w), rfl⟩

/-- **Controlled Loop Filling in `M \ (Belt ∪ Att)` (`exists_controlled_loop_filling_compl_belt_and_att_A7`)**:
Given a proper-scale control map `r : M → HalfLine` with `δ_tiny := chainControlRadius (const 1) 4`,
a loop filler in `M \ Obs_att`, and geometric duals `S_dual` for pairwise-disjoint embedded belt
spheres `belt` (avoiding `Obs_att`), caps any loop in `M \ (Obs_belt ∪ Obs_att)` inside
`M \ (Obs_belt ∪ Obs_att)` with uniform `r`-deviation `≤ 3`. -/
theorem exists_controlled_loop_filling_compl_belt_and_att_A7
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r)
    {ι κ : Type}
    (belt : ι → AnnularCInfFramedSphere M ∅)
    (att : κ → AnnularCInfFramedSphere M ∅)
    (S_dual : ι → AnnularCInfFramedSphere M ∅)
    (s_S pole_S : ι → SphereS2)
    (hbelt_inj : ∀ i, Function.Injective (belt i).core)
    (hbelt_bij : ∀ i (s : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((belt i).framing (s, v)) ∘ annularSphereLocalFramedMap4D (belt i) s)
        (euc2ProdToEuc4 (sphereLocalCoord4D s, v.1))))
    (hbelt_disj : Pairwise (Disjoint on fun i => Set.range (belt i).core))
    (hbelt_lf : LocallyFinite (fun i => Set.range (belt i).core))
    (hatt_inj : ∀ j, Function.Injective (att j).core)
    (hatt_disj : Pairwise (Disjoint on fun j => Set.range (att j).core))
    (hatt_lf : LocallyFinite (fun j => Set.range (att j).core))
    (hfin_ba : ∀ i j, {q : SphereS2 × SphereS2 | (belt i).core q.1 = (att j).core q.2}.Finite)
    (hS_hit : ∀ i, (belt i).core (s_S i) = (S_dual i).core (pole_S i))
    (hS_hit_out : ∀ i, (belt i).core (s_S i) ∉
      (⋃ i' ∈ ({i' : ι | i' ≠ i} : Set ι), Set.range (belt i').core) ∪
      (⋃ j : κ, Set.range (att j).core))
    (hS_uniq : ∀ i (u : SphereS2),
      (S_dual i).core u ∈ (⋃ i', Set.range (belt i').core) ∪ (⋃ j, Set.range (att j).core) →
        u = pole_S i)
    (hS_trans : ∀ i, IsManifoldTransverseAt 4
      (fun u : Euc 2 => (belt i).extMap (sphereReflectTo (s_S i) (sphereS2HemispherePlus u), 0))
      (fun v : Euc 2 => (S_dual i).extMap (sphereReflectTo (pole_S i) (sphereS2HemispherePlus v), 0))
      0 0)
    (δ_tiny : ControlRadius)
    (hδ_le1 : ∀ t : HalfLine, δ_tiny t ≤ 1)
    (hbelt_small : ∀ i, HasControlDiameter r δ_tiny (Set.range (belt i).framing))
    (hS_small : ∀ i, HasControlDiameter r δ_tiny (Set.range (S_dual i).framing))
    (hfill_att : ∀ γ : C(BoundaryS1, M), (∀ z : BoundaryS1, γ z ∉ ⋃ j, Set.range (att j).core) →
      ∃ G : C(ClosedD2, M),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        (∀ u : ClosedD2, G u ∉ ⋃ j, Set.range (att j).core) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1, dist (r (G u)) (r (γ z)) < δ_tiny (r (G u))) :
    ∀ γ : C(BoundaryS1, M),
      (∀ z : BoundaryS1, γ z ∉ (⋃ i, Set.range (belt i).core) ∪ (⋃ j, Set.range (att j).core)) →
      ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = γ z) ∧
        (∀ u : ClosedD2, D u ∉ (⋃ i, Set.range (belt i).core) ∪ (⋃ j, Set.range (att j).core)) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1, dist (r (D u)) (r (γ z)) ≤ 3 := by
  classical
  let : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let ObsBelt : Set M := ⋃ i, Set.range (belt i).core
  let ObsAtt : Set M := ⋃ j, Set.range (att j).core
  let ObsAll : Set M := ObsBelt ∪ ObsAtt
  have hObsBelt_cl : IsClosed ObsBelt :=
    hbelt_lf.isClosed_iUnion fun i => (isCompact_range (belt i).core.continuous).isClosed
  have hObsAtt_cl : IsClosed ObsAtt :=
    hatt_lf.isClosed_iUnion fun j => (isCompact_range (att j).core.continuous).isClosed
  have hObsAll_cl : IsClosed ObsAll := hObsBelt_cl.union hObsAtt_cl
  -- Pre-build transverse charts & meridians for every belt sphere `i`.
  have hObsOther_cl : ∀ i : ι, IsClosed ((⋃ i' ∈ ({i' : ι | i' ≠ i} : Set ι), Set.range (belt i').core) ∪ ObsAtt) :=
    fun i => by
      have hlf_o : LocallyFinite (fun i' : ι => if i' ≠ i then Set.range (belt i').core else ∅) :=
        hbelt_lf.subset fun i' => by split_ifs <;> [exact Subset.rfl; exact empty_subset _]
      have hEq : (⋃ i' ∈ ({i' : ι | i' ≠ i} : Set ι), Set.range (belt i').core) =
          ⋃ i' : ι, if i' ≠ i then Set.range (belt i').core else ∅ := by
        ext y; simp only [mem_iUnion, mem_ofPred_eq]; constructor
        · rintro ⟨i', hi', hy⟩; exact ⟨i', by rw [ite_eq_left hi']; exact hy⟩
        · rintro ⟨i', hy⟩; by_cases hi' : i' ≠ i
          · rw [ite_eq_left hi'] at hy; exact ⟨i', hi', hy⟩
          · rw [ite_eq_right hi'] at hy; exact False.elim hy
      rw [hEq]
      exact (hlf_o.isClosed_iUnion fun i' => by
        split_ifs; exact (isCompact_range (belt i').core.continuous).isClosed; exact isClosed_empty).union hObsAtt_cl
  have hchart_ex (i : ι) :=
    exists_transverseChart_and_meridian_4d hr δ_tiny (belt i) (S_dual i) (hbelt_inj i)
      (s_S i) (pole_S i) (hS_hit i) (hObsOther_cl i) (hS_hit_out i) (hS_trans i)
  let T_ch (i : ι) := Classical.choose (hchart_ex i)
  let latR (i : ι) := Classical.choose (Classical.choose_spec (hchart_ex i))
  have hlatR (i : ι) : 0 < latR i := Classical.choose (Classical.choose_spec (Classical.choose_spec (hchart_ex i)))
  have hchart_spec (i : ι) := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hchart_ex i)))
  -- Path-to-dual helper on each belt sphere `i`.
  have hpath_to_dual : ∀ (i : ι) (s₀ : SphereS2),
      (belt i).core s₀ ∉ (⋃ i' ∈ ({i' : ι | i' ≠ i} : Set ι), Set.range (belt i').core) ∪ ObsAtt →
      ∃ α : C(unitInterval, SphereS2), α 0 = s₀ ∧ α 1 = s_S i ∧
        ∀ t : unitInterval, (belt i).core (α t) ∉
          (⋃ i' ∈ ({i' : ι | i' ≠ i} : Set ι), Set.range (belt i').core) ∪ ObsAtt := by
    intro i s₀ hs₀
    let sphAll : ι ⊕ κ → SphereS2 → M := Sum.elim (fun a => (belt a).core) (fun b => (att b).core)
    have hEq_other :
        (⋃ j ∈ ({j : ι ⊕ κ | j ≠ Sum.inl i} : Set (ι ⊕ κ)), Set.range (sphAll j)) ∪
          (⋃ k : Empty, Empty.elim k) =
        (⋃ i' ∈ ({i' : ι | i' ≠ i} : Set ι), Set.range (belt i').core) ∪ ObsAtt := by
      ext y; simp only [ObsAtt, sphAll, mem_union, mem_iUnion, mem_ofPred_eq, IsEmpty.exists_iff, or_false]
      constructor
      · rintro ⟨a | b, hab, hy⟩
        · exact Or.inl ⟨a, fun h => hab (congrArg Sum.inl h), hy⟩
        · exact Or.inr ⟨b, hy⟩
      · rintro (⟨a, ha, hy⟩ | ⟨b, hy⟩)
        · exact ⟨Sum.inl a, fun h => ha (Sum.inl.inj h), hy⟩
        · exact ⟨Sum.inr b, Sum.inr_ne_inl, hy⟩
    have hsph_inter : ∀ j₁ j₂ : ι ⊕ κ, j₁ ≠ j₂ → (Set.range (sphAll j₁) ∩ Set.range (sphAll j₂)).Finite := by
      rintro (a₁ | b₁) (a₂ | b₂) hne
      · have hne' : a₁ ≠ a₂ := fun h => hne (congrArg Sum.inl h)
        change (Set.range (belt a₁).core ∩ Set.range (belt a₂).core).Finite
        rw [(hbelt_disj hne').inter_eq]; exact Set.finite_empty
      · refine ((hfin_ba a₁ b₂).image (fun q => (belt a₁).core q.1)).subset ?_
        rintro y ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        exact ⟨(u, v), hu.trans hv.symm, hu⟩
      · refine ((hfin_ba a₂ b₁).image (fun q => (belt a₂).core q.1)).subset ?_
        rintro y ⟨⟨v, hv⟩, ⟨u, hu⟩⟩
        exact ⟨(u, v), hu.trans hv.symm, hu⟩
      · have hne' : b₁ ≠ b₂ := fun h => hne (congrArg Sum.inr h)
        change (Set.range (att b₁).core ∩ Set.range (att b₂).core).Finite
        rw [(hatt_disj hne').inter_eq]; exact Set.finite_empty
    obtain ⟨α, hα0, hα1, hα_av⟩ := exists_path_to_dual_on_sphereS2_4d sphAll
      (fun j => by cases j with | inl a => exact (belt a).core.continuous | inr b => exact (att b).core.continuous)
      (fun j => by cases j with | inl a => exact hbelt_inj a | inr b => exact hatt_inj b)
      (locallyFinite_sum.mpr ⟨hbelt_lf, hatt_lf⟩) hsph_inter
      (Empty.elim : Empty → Set M) (fun k => k.elim) (fun _ => ⟨Set.univ, univ_mem, Set.toFinite _⟩)
      (Sum.inl i) (fun k => k.elim)
      (by rw [hEq_other]; exact hs₀) (by rw [hEq_other]; exact hS_hit_out i)
    exact ⟨α, hα0, hα1, fun t => by rw [← hEq_other]; exact hα_av t⟩
  -- Main loop filling proof.
  intro γ hγ_avoid
  obtain ⟨D₀, hD₀_bdy, hD₀_noAtt, hD₀_near⟩ := hfill_att γ (fun z hmem => hγ_avoid z (Or.inr hmem))
  let W_1hop : Set M := {x : M | ∃ z : BoundaryS1, dist (r x) (r (γ z)) < δ_tiny (r x)}
  have hW1hop_open : IsOpen W_1hop := by
    have hEq : W_1hop = ⋃ z : BoundaryS1, {x : M | dist (r x) (r (γ z)) < δ_tiny (r x)} := by
      ext x; simp [W_1hop]
    rw [hEq]
    exact isOpen_iUnion fun z => isOpen_lt (hr.dist continuous_const) (δ_tiny.continuous_toFun.comp hr)
  obtain ⟨ε_hom, hεhom_pos, hHom_of_close⟩ :=
    exists_close_loop_homotopy_manifold hr (δ := δ_tiny) hObsAll_cl.isOpen_compl γ hγ_avoid
  let retr : Euc 2 → ClosedD2 := fun x =>
    ⟨(1 / max 1 ‖x‖) • x, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
      have hd : 0 < max (1 : ℝ) ‖x‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      rw [abs_of_pos (div_pos zero_lt_one hd), one_div, inv_mul_le_iff₀ hd, mul_one]; exact le_max_right _ _⟩
  have hretr_cont : Continuous retr :=
    ((continuous_const.div (continuous_const.max continuous_norm)
      fun x => (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne').smul continuous_id).subtype_mk _
  have hretr_id : ∀ x (hx : x ∈ Metric.closedBall (0 : Euc 2) 1), retr x = ⟨x, hx⟩ := fun x hx =>
    Subtype.ext (by change (1 / max (1 : ℝ) ‖x‖) • x = x; rw [max_eq_left (mem_closedBall_zero_iff.mp hx), div_one, one_smul])
  let D₀_ext : Euc 2 → M := fun x => D₀ (retr x)
  have hD₀ext_cont : Continuous D₀_ext := D₀.continuous.comp hretr_cont
  have hD₀ext_W : D₀_ext '' Metric.closedBall (0 : Euc 2) 1 ⊆ W_1hop ∩ ObsAttᶜ := by
    rintro _ ⟨x, _, rfl⟩; exact ⟨hD₀_near (retr x), hD₀_noAtt (retr x)⟩
  obtain ⟨ε_bdy, hεbdy_pos, hεbdy⟩ := lebesgue_number_lemma_of_metric (isCompact_range γ.continuous)
    (fun _ : Unit => hObsAll_cl.isOpen_compl)
    (fun _ ⟨z, hz⟩ => mem_iUnion.mpr ⟨(), hz ▸ hγ_avoid z⟩)
  let ε_sm : ℝ := min (ε_hom / 2) (ε_bdy / 2)
  have hεsm_pos : 0 < ε_sm := lt_min (half_pos hεhom_pos) (half_pos hεbdy_pos)
  obtain ⟨D_sm, V, hV_open, hCB_V, _, hDsm_cont, hDsm_sm, _, hDsm_W, hDsm_close⟩ :=
    exists_rel_smooth_approx_manifold (k := 2) (n := 4) hD₀ext_cont (isCompact_closedBall (0 : Euc 2) 1)
      (hW1hop_open.inter hObsAtt_cl.isOpen_compl) hD₀ext_W
      isClosed_empty isOpen_empty Subset.rfl (fun _ h => False.elim h) hεsm_pos
  have hDsm_bdy_dist : ∀ z : BoundaryS1, dist (D_sm z.1) (γ z) < ε_sm := fun z => by
    have hz1 : (z : Euc 2) ∈ Metric.closedBall (0 : Euc 2) 1 :=
      mem_closedBall_zero_iff.mpr (le_of_eq (norm_eq_one_of_boundaryS1 z))
    have heq : D₀_ext z.1 = γ z := by change D₀ (retr z.1) = γ z; rw [hretr_id z.1 hz1]; exact hD₀_bdy z
    rw [← heq]; exact hDsm_close z.1 hz1
  have hDsm_bdy_avoid : ∀ z : BoundaryS1, D_sm z.1 ∈ ObsAllᶜ := fun z => by
    obtain ⟨_, hball⟩ := hεbdy (γ z) ⟨z, rfl⟩
    exact hball (lt_of_lt_of_le (hDsm_bdy_dist z) ((min_le_right _ _).trans (by linarith)))
  obtain ⟨δ_an, hδan_pos, hδan⟩ := lebesgue_number_lemma_of_metric (isCompact_sphere (0 : Euc 2) 1)
    (fun _ : Unit => hObsAll_cl.isOpen_compl.preimage hDsm_cont)
    (fun x hx => mem_iUnion.mpr ⟨(), hDsm_bdy_avoid ⟨x, hx⟩⟩)
  let r_in : ℝ := max (3 / 4) (1 - δ_an / 2)
  have hrin_gt : 1 / 2 < r_in := lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 3 / 4) (le_max_left _ _)
  have hrin_lt1 : r_in < 1 := max_lt (by norm_num) (by linarith)
  let A_ring : Set (Euc 2) := {x : Euc 2 | r_in ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  have hAring_cpt : IsCompact A_ring :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hx => mem_closedBall_zero_iff.mpr hx.2)
  have hDsm_ring : D_sm '' A_ring ⊆ ObsAllᶜ := by
    rintro _ ⟨x, ⟨hxlo, hxhi⟩, rfl⟩
    have hx_ne : x ≠ 0 := fun h0 => by rw [h0, norm_zero] at hxlo; linarith
    let z : Euc 2 := ‖x‖⁻¹ • x
    have hz_sph : z ∈ Metric.sphere (0 : Euc 2) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (norm_pos_iff.mpr hx_ne), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne)]
    obtain ⟨_, hball⟩ := hδan z hz_sph; apply hball
    rw [Metric.mem_ball, dist_eq_norm, show x - z = (1 - ‖x‖⁻¹) • x by dsimp only [z]; module,
      norm_smul, Real.norm_eq_abs]
    have h1le : 1 ≤ ‖x‖⁻¹ := (one_le_inv₀ (norm_pos_iff.mpr hx_ne)).mpr hxhi
    rw [abs_of_nonpos (sub_nonpos.mpr h1le), neg_sub, sub_mul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne), one_mul]
    have h2 : 1 - δ_an / 2 ≤ r_in := le_max_right _ _; linarith
  have hDsm_cpt : IsCompact (D_sm '' Metric.closedBall (0 : Euc 2) 1) :=
    (isCompact_closedBall (0 : Euc 2) 1).image hDsm_cont
  have hlf_open : ∀ m : M, ∃ U : Set M, IsOpen U ∧ m ∈ U ∧
      {i : ι | (Set.range (belt i).core ∩ U).Nonempty}.Finite := fun m => by
    obtain ⟨U₀, hU₀_nhds, hU₀_fin⟩ := hbelt_lf m
    obtain ⟨U, hU_sub, hU_open, hmU⟩ := _root_.mem_nhds_iff.mp hU₀_nhds
    exact ⟨U, hU_open, hmU, hU₀_fin.subset fun i ⟨y, hy1, hy2⟩ => ⟨y, hy1, hU_sub hy2⟩⟩
  choose U_lf hUlf_open hUlf_mem hUlf_fin using hlf_open
  obtain ⟨F_cov, _, hFcov_fin, hFcov_sub⟩ := hDsm_cpt.elim_finite_subcover_image
    (fun m _ => hUlf_open m) (fun m hm => mem_iUnion₂.mpr ⟨m, hm, hUlf_mem m⟩)
  let V_cov : Set M := ⋃ m ∈ F_cov, U_lf m
  have hVcov_open : IsOpen V_cov := isOpen_biUnion fun m _ => hUlf_open m
  have hS_hit_fin : {i : ι | (Set.range (belt i).core ∩ V_cov).Nonempty}.Finite := by
    refine (hFcov_fin.biUnion fun m _ => hUlf_fin m).subset ?_
    rintro i ⟨y, hy1, hy2⟩; rcases mem_iUnion₂.mp hy2 with ⟨m, hmF, hym⟩
    exact mem_iUnion₂.mpr ⟨m, hmF, y, hy1, hym⟩
  let S_hit : Finset ι := hS_hit_fin.toFinset
  let r₁ : ℝ := (2 * r_in + 1) / 3
  let r₂ : ℝ := (r_in + 2) / 3
  have hr1_lt_r2 : r₁ < r₂ := by dsimp only [r₁, r₂]; linarith
  have hr2_lt1 : r₂ < 1 := by dsimp only [r₂]; linarith
  have hV_r2 : Metric.closedBall (0 : Euc 2) r₂ ⊆ V := (Metric.closedBall_subset_closedBall hr2_lt1.le).trans hCB_V
  obtain ⟨ε_open, hεopen_pos, hεopen⟩ := lebesgue_number_lemma_of_metric hDsm_cpt
    (fun _ : Unit => (hW1hop_open.inter hObsAtt_cl.isOpen_compl).inter hVcov_open)
    (fun y hy => mem_iUnion.mpr ⟨(), ⟨by rcases hy with ⟨x, hx, rfl⟩; exact hDsm_W x hx, hFcov_sub hy⟩⟩)
  obtain ⟨ε_ring, hεring_pos, hεring⟩ := lebesgue_number_lemma_of_metric (hAring_cpt.image hDsm_cont)
    (fun _ : Unit => hObsAll_cl.isOpen_compl) (fun y hy => mem_iUnion.mpr ⟨(), hDsm_ring hy⟩)
  let ε_pert : ℝ := min ε_open ε_ring
  have hεpert_pos : 0 < ε_pert := lt_min hεopen_pos hεring_pos
  let nS : ℕ := S_hit.card
  let eS : Fin nS ≃ S_hit := (Fintype.equivFinOfCardEq (Fintype.card_coe S_hit)).symm
  let B : ℕ := 2 * nS
  let surf : Fin B → Euc 2 → M := fun j u =>
    if j.1 % 2 = 0 then (belt (eS ⟨j.1 / 2, by omega⟩).1).extMap (sphereS2HemispherePlus u, (0 : Euc 2))
    else (belt (eS ⟨j.1 / 2, by omega⟩).1).extMap (sphereS2HemisphereMinusOriented u, (0 : Euc 2))
  have hsurf_sm : ∀ j : Fin B, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf j) := fun j => by
    dsimp only [surf]; split_ifs
    · exact (belt _).contMDiffOn_extMap.comp_contMDiff
        (contDiff_sphereS2HemispherePlus.prodMk (contDiff_const (c := (0 : Euc 2)))).contMDiff fun u =>
        mem_annularSphereDomain_of_sphere ⟨_, sphereS2HemispherePlus_mem_sphere u⟩ 0
    · have hminus_sm : ContDiff ℝ ∞ sphereS2HemisphereMinusOriented := by
        unfold sphereS2HemisphereMinusOriented
        refine contDiff_sphereS2HemisphereMinus.comp ?_
        have hpi : ContDiff ℝ ∞ (fun u : Euc 2 => fun i : Fin 2 => ![u 0, -u 1] i) := by
          refine contDiff_pi.mpr fun i => ?_
          fin_cases i
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
      exact (belt _).contMDiffOn_extMap.comp_contMDiff
        (hminus_sm.prodMk (contDiff_const (c := (0 : Euc 2)))).contMDiff fun u =>
        mem_annularSphereDomain_of_sphere ⟨_, sphereS2HemisphereMinusOriented_mem_sphere u⟩ 0
  obtain ⟨D_tr, hDtr_sm, hDtr_fix, hDtr_close, hDtr_trans, _, _⟩ :=
    exists_rel_transverse_smooth_pert_2_4 hr1_lt_r2 hV_open hV_r2 hDsm_sm hsurf_sm Set.finite_empty
      (C := 0) (K_c := Fin.elim0) (curve := Fin.elim0) (fun c => Fin.elim0 c) (fun c => Fin.elim0 c) hεpert_pos
  have hDtr_W : ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, D_tr x ∈ (W_1hop ∩ ObsAttᶜ) ∩ V_cov := fun x hx => by
    obtain ⟨_, hball⟩ := hεopen (D_sm x) ⟨x, hx, rfl⟩
    exact hball (lt_of_lt_of_le (hDtr_close x) (min_le_left _ _))
  have hDtr_ring : ∀ x ∈ A_ring, D_tr x ∈ ObsAllᶜ := fun x hx => by
    obtain ⟨_, hball⟩ := hεring (D_sm x) ⟨x, hx, rfl⟩
    exact hball (lt_of_lt_of_le (hDtr_close x) (min_le_right _ _))
  have hDtr_bdy_eq : ∀ z : BoundaryS1, D_tr z.1 = D_sm z.1 := fun z =>
    hDtr_fix z.1 fun hb => by
      have hlt : ‖(z : Euc 2)‖ < r₂ := by simpa [Metric.mem_ball, dist_zero_right] using hb
      linarith [norm_eq_one_of_boundaryS1 z]
  have hX_sub_r1 : ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, D_tr x ∈ ObsBelt →
      x ∈ Metric.ball (0 : Euc 2) r₁ := fun x hx hhit => by
    rw [Metric.mem_ball, dist_zero_right]; by_contra hge; push Not at hge
    exact hDtr_ring x ⟨by dsimp only [r₁] at hge; linarith, mem_closedBall_zero_iff.mp hx⟩ (Or.inl hhit)
  have hX_fin : {x : Euc 2 | x ∈ Metric.closedBall (0 : Euc 2) 1 ∧ D_tr x ∈ ObsBelt}.Finite := by
    have hsub : {x : Euc 2 | x ∈ Metric.closedBall (0 : Euc 2) 1 ∧ D_tr x ∈ ObsBelt} ⊆
        ⋃ j : Fin B, Prod.fst '' {p : Euc 2 × Euc 2 |
          p.1 ∈ Metric.closedBall (0 : Euc 2) r₁ ∧ p.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧ D_tr p.1 = surf j p.2} := by
      rintro x ⟨hx1, hsph⟩
      have hxr1 : x ∈ Metric.closedBall (0 : Euc 2) r₁ := Metric.ball_subset_closedBall (hX_sub_r1 x hx1 hsph)
      rcases mem_iUnion.mp hsph with ⟨i, s, hsi⟩
      have hi_hit : i ∈ S_hit := hS_hit_fin.mem_toFinset.mpr ⟨D_tr x, ⟨s, hsi⟩, (hDtr_W x hx1).2⟩
      let idx : Fin nS := eS.symm ⟨i, hi_hit⟩
      have hidx_eq : (eS idx).1 = i := congrArg Subtype.val (eS.apply_symm_apply ⟨i, hi_hit⟩)
      have hhem : ∃ u ∈ Metric.closedBall (0 : Euc 2) 1,
          sphereS2HemispherePlus u = s.1 ∨ sphereS2HemisphereMinusOriented u = s.1 := by
        have hsq : s.1 0 ^ 2 + s.1 1 ^ 2 + s.1 2 ^ 2 = 1 := by
          have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp s.2)
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
          simpa [Real.norm_eq_abs, sq_abs] using h
        have hcov := sphereLocalParam4D_apply_coord s
        refine ⟨sphereLocalCoord4D s, ?_, ?_⟩
        · rw [mem_closedBall_zero_iff]
          by_cases hz : 0 ≤ s.1 2
          · have hpos : 0 < 1 + s.1 2 := by linarith
            have hn2 : ‖sphereLocalCoord4D s‖ ^ 2 = (1 - s.1 2) / (1 + s.1 2) := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              simp only [sphereLocalCoord4D, hz, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero,
                Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
              field_simp [hpos.ne']; nlinarith
            have hle1 : ‖sphereLocalCoord4D s‖ ^ 2 ≤ 1 := by rw [hn2, div_le_one hpos]; linarith
            nlinarith [norm_nonneg (sphereLocalCoord4D s)]
          · push Not at hz
            have hpos : 0 < 1 - s.1 2 := by linarith
            have hn2 : ‖sphereLocalCoord4D s‖ ^ 2 = (1 + s.1 2) / (1 - s.1 2) := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              simp only [sphereLocalCoord4D, not_le.mpr hz, ↓reduceIte, WithLp.ofLp_toLp, Matrix.cons_val_zero,
                Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, neg_sq]
              field_simp [hpos.ne']; nlinarith
            have hle1 : ‖sphereLocalCoord4D s‖ ^ 2 ≤ 1 := by rw [hn2, div_le_one hpos]; linarith
            nlinarith [norm_nonneg (sphereLocalCoord4D s)]
        · unfold sphereLocalParam4D at hcov
          split_ifs at hcov
          · exact Or.inl hcov
          · exact Or.inr hcov
      obtain ⟨u, hu1, hpm⟩ := hhem
      rcases hpm with hplus | hminus
      · let j : Fin B := ⟨2 * idx.1, by omega⟩
        refine mem_iUnion.mpr ⟨j, (x, u), ⟨hxr1, hu1, ?_⟩, rfl⟩
        have hmod : j.1 % 2 = 0 := Nat.mul_mod_right 2 idx.1
        have hdiv : (⟨j.1 / 2, by omega⟩ : Fin nS) = idx := Fin.ext (by change 2 * idx.1 / 2 = idx.1; omega)
        dsimp only [surf]; rw [ite_eq_left hmod, hdiv, hidx_eq, hplus, ← hsi]
        exact ((belt i).extMap_eq s ⟨0, mem_closedBall_self zero_le_one⟩).symm
      · let j : Fin B := ⟨2 * idx.1 + 1, by omega⟩
        refine mem_iUnion.mpr ⟨j, (x, u), ⟨hxr1, hu1, ?_⟩, rfl⟩
        have hmod : ¬ (j.1 % 2 = 0) := by change ¬ ((2 * idx.1 + 1) % 2 = 0); omega
        have hdiv : (⟨j.1 / 2, by omega⟩ : Fin nS) = idx := Fin.ext (by change (2 * idx.1 + 1) / 2 = idx.1; omega)
        dsimp only [surf]; rw [ite_eq_right hmod, hdiv, hidx_eq, hminus, ← hsi]
        exact ((belt i).extMap_eq s ⟨0, mem_closedBall_self zero_le_one⟩).symm
    refine (Set.finite_iUnion fun j : Fin B => Set.Finite.image Prod.fst ?_).subset hsub
    exact finite_manifold_transverse_intersections (show 2 + 2 = 4 by omega)
      (isCompact_closedBall (0 : Euc 2) r₁) hV_open
      ((Metric.closedBall_subset_closedBall hr1_lt_r2.le).trans hV_r2) hDtr_sm
      (isCompact_closedBall (0 : Euc 2) 1) isOpen_univ (fun _ _ => mem_univ _) (hsurf_sm j).contMDiffOn
      (hDtr_trans j)
  let Xfin : Finset (Euc 2) := hX_fin.toFinset
  let m : ℕ := Xfin.card
  let eX : Fin m ≃ Xfin := (Fintype.equivFinOfCardEq (Fintype.card_coe Xfin)).symm
  let x_hit : Fin m → Euc 2 := fun k => (eX k).1
  have hx_hit_inj : Function.Injective x_hit := fun k₁ k₂ h => eX.injective (Subtype.ext h)
  have hx_hit_mem : ∀ k : Fin m, x_hit k ∈ Metric.closedBall (0 : Euc 2) 1 ∧ D_tr (x_hit k) ∈ ObsBelt :=
    fun k => hX_fin.mem_toFinset.mp (eX k).2
  have hx_hit_ball : ∀ k : Fin m, x_hit k ∈ Metric.ball (0 : Euc 2) r₁ :=
    fun k => hX_sub_r1 (x_hit k) (hx_hit_mem k).1 (hx_hit_mem k).2
  have hhit_data : ∀ k : Fin m, ∃ (i : ι) (s₀ : SphereS2),
      D_tr (x_hit k) = (belt i).core s₀ ∧
      (belt i).core s₀ ∉ ((⋃ i' ∈ ({i' : ι | i' ≠ i} : Set ι), Set.range (belt i').core) ∪ ObsAtt) := fun k => by
    rcases mem_iUnion.mp (hx_hit_mem k).2 with ⟨i, s₀, hs₀⟩
    refine ⟨i, s₀, hs₀.symm, ?_⟩
    rintro (hother | hatt)
    · rcases mem_iUnion₂.mp hother with ⟨i', hi'ne, s₁, hs₁⟩
      exact Set.disjoint_left.mp (hbelt_disj hi'ne) ⟨s₁, rfl⟩ ⟨s₀, hs₁.symm⟩
    · exact (hDtr_W (x_hit k) (hx_hit_mem k).1).1.2 (hs₀ ▸ hatt)
  choose hit_i hit_s hhit_eq hhit_notOther using hhit_data
  have hnbhd_each : ∀ k : Fin m, ∃ W_k : Set M, IsOpen W_k ∧ D_tr (x_hit k) ∈ W_k ∧
      ∀ γ_loc : C(BoundaryS1, M),
        (∀ z : BoundaryS1, γ_loc z ∈ W_k) → (∀ z : BoundaryS1, γ_loc z ∉ ObsAll) →
        ∃ H : C(ClosedD2, M),
          (∀ z : BoundaryS1, H (boundaryS1ToD2 z) = γ_loc z) ∧
          Set.range H ⊆ Set.range (belt (hit_i k)).framing ∪ (T_ch (hit_i k)).chart.imgBall ∪
            Set.range (S_dual (hit_i k)).core ∧
          Disjoint (Set.range H) ObsAll := fun k => by
    let i := hit_i k
    let Obs_other_i : Set M := (⋃ i' ∈ ({i' : ι | i' ≠ i} : Set ι), Set.range (belt i').core) ∪ ObsAtt
    have hObs_eq : Obs_other_i ∪ Set.range (belt i).core = ObsAll := by
      ext y; simp only [Obs_other_i, ObsAll, ObsBelt, mem_union, mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ((⟨i', _, hi'⟩ | ha) | hi); exact Or.inl ⟨i', hi'⟩; exact Or.inr ha; exact Or.inl ⟨i, hi⟩
      · rintro (⟨i', hi'⟩ | ha)
        · by_cases hii : i' = i; exact Or.inr (hii ▸ hi'); exact Or.inl (Or.inl ⟨i', hii, hi'⟩)
        · exact Or.inl (Or.inr ha)
    obtain ⟨α, hα0, hα1, hα_avoid⟩ := hpath_to_dual i (hit_s k) (hhit_notOther k)
    have hchart_excl_i : (Obs_other_i ∪ Set.range (belt i).core) ∩
        ((T_ch i).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 1) ⊆
        (T_ch i).chart.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 1) := by
      have hcomm : Obs_other_i ∪ Set.range (belt i).core = Set.range (belt i).core ∪ Obs_other_i := Set.union_comm _ _
      rw [hcomm]; exact (hchart_spec i).1
    obtain ⟨W_k, hWk_open, hWk_mem, hWk_cap⟩ :=
      exists_meridional_cap_for_annularSphere_crossing (belt i) (S_dual i) (hbelt_inj i) (hbelt_bij i)
        (hObsOther_cl i) (hit_s k) (s_S i) (pole_S i) (hS_hit i) (T_ch i) hchart_excl_i
        (fun x hx => hS_uniq i x (by change (S_dual i).core x ∈ ObsAll; rw [← hObs_eq]; exact hx))
        (hlatR i) 0 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (hchart_spec i).2 α hα0 hα1 hα_avoid
    refine ⟨W_k, hWk_open, (hhit_eq k).symm ▸ hWk_mem, fun γ_loc hγW hγav => ?_⟩
    obtain ⟨H, hHb, hHran, hHdisj⟩ := hWk_cap γ_loc hγW (fun z hmem => hγav z (hObs_eq ▸ hmem))
    exact ⟨H, hHb, hHran, hObs_eq ▸ hHdisj⟩
  choose W_k hWk_open hWk_mem hWk_cap using hnbhd_each
  let D_tr_disc : C(ClosedD2, M) :=
    ⟨fun w => D_tr w.1, continuousOn_iff_continuous_domRestrict.mp (hDtr_sm.continuousOn.mono hCB_V)⟩
  have hrad_each : ∀ k : Fin m, ∃ ρk : ℝ, 0 < ρk ∧
      Metric.closedBall (x_hit k) ρk ⊆ Metric.ball (0 : Euc 2) r₁ ∧
      (∀ k' : Fin m, k' ≠ k → 2 * ρk < dist (x_hit k) (x_hit k')) ∧
      D_tr '' Metric.closedBall (x_hit k) ρk ⊆ W_k k := fun k => by
    have hDtr_at : ContinuousAt D_tr (x_hit k) :=
      hDtr_sm.continuousOn.continuousAt (hV_open.mem_nhds (hCB_V (hx_hit_mem k).1))
    obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball (x_hit k) (hx_hit_ball k)
    obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := Metric.isOpen_iff.mp (hWk_open k) (D_tr (x_hit k)) (hWk_mem k)
    obtain ⟨ρ₃, hρ₃_pos, hρ₃⟩ := Metric.continuousAt_iff.mp hDtr_at ρ₂ hρ₂_pos
    let S_ne : Finset (Fin m) := Finset.univ.filter (fun k' => k' ≠ k)
    have hsep : ∃ d_sep > 0, ∀ k' : Fin m, k' ≠ k → d_sep ≤ dist (x_hit k) (x_hit k') := by
      by_cases hne : S_ne.Nonempty
      · refine ⟨S_ne.inf' hne (fun k' => dist (x_hit k) (x_hit k')), ?_, fun k' hk' =>
            Finset.inf'_le (fun j => dist (x_hit k) (x_hit j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ k', hk'⟩)⟩
        exact (Finset.lt_inf'_iff hne).mpr fun k' hk' =>
          dist_pos.mpr fun hEq => (Finset.mem_filter.mp hk').2 (hx_hit_inj hEq.symm)
      · exact ⟨1, zero_lt_one, fun k' hk' => False.elim (hne ⟨k', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩⟩)⟩
    obtain ⟨d_sep, hdsep_pos, hdsep⟩ := hsep
    let ρk : ℝ := min (min (ρ₁ / 2) (ρ₃ / 2)) (d_sep / 3)
    have hρk_pos : 0 < ρk := lt_min (lt_min (half_pos hρ₁_pos) (half_pos hρ₃_pos)) (by positivity)
    refine ⟨ρk, hρk_pos, (Metric.closedBall_subset_ball (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _))
        (by linarith))).trans hρ₁,
      fun k' hk' => by have h1 : ρk ≤ d_sep / 3 := min_le_right _ _; have h2 := hdsep k' hk'; linarith, ?_⟩
    rintro _ ⟨y, hy, rfl⟩; apply hρ₂; apply hρ₃
    have h1 : dist y (x_hit k) ≤ ρk := Metric.mem_closedBall.mp hy
    have h2 : ρk ≤ ρ₃ / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith
  choose ρ_k hρk_pos hρk_in hρk_sep hρk_W using hrad_each
  have hB_in_open : ∀ k : Fin m, Metric.closedBall (x_hit k) (ρ_k k) ⊆ OpenD2 := fun k =>
    (hρk_in k).trans (Metric.ball_subset_ball (hr1_lt_r2.trans hr2_lt1).le)
  have hB_pw : Pairwise (fun k₁ k₂ =>
      Disjoint (Metric.closedBall (x_hit k₁) (ρ_k k₁)) (Metric.closedBall (x_hit k₂) (ρ_k k₂))) := fun k₁ k₂ hne => by
    dsimp only; rw [Set.disjoint_left]; intro y hy1 hy2
    have h1 : dist y (x_hit k₁) ≤ ρ_k k₁ := Metric.mem_closedBall.mp hy1
    have h2 : dist y (x_hit k₂) ≤ ρ_k k₂ := Metric.mem_closedBall.mp hy2
    have htri : dist (x_hit k₁) (x_hit k₂) ≤ dist (x_hit k₁) y + dist y (x_hit k₂) := dist_triangle _ _ _
    rw [dist_comm (x_hit k₁) y] at htri
    have hs1 := hρk_sep k₁ k₂ hne.symm; have hs2 := hρk_sep k₂ k₁ hne; rw [dist_comm] at hs2; linarith
  have hcap_each : ∀ k : Fin m, ∃ H : C(ClosedD2, M),
      (∀ z : BoundaryS1, H (boundaryS1ToD2 z) =
        D_tr_disc ⟨x_hit k + ρ_k k • (z : Euc 2),
          Metric.ball_subset_closedBall (hB_in_open k (by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_eq_abs, abs_of_pos (hρk_pos k), norm_eq_one_of_boundaryS1, mul_one]))⟩) ∧
      Set.range H ⊆ Set.range (belt (hit_i k)).framing ∪ (T_ch (hit_i k)).chart.imgBall ∪
        Set.range (S_dual (hit_i k)).core ∧
      Disjoint (Set.range H) ObsAll := fun k => by
    let ptFn : BoundaryS1 → ClosedD2 := fun z =>
      ⟨x_hit k + ρ_k k • (z : Euc 2),
        Metric.ball_subset_closedBall (hB_in_open k (by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos (hρk_pos k), norm_eq_one_of_boundaryS1, mul_one]))⟩
    let γ_loc : C(BoundaryS1, M) :=
      ⟨fun z => D_tr_disc (ptFn z),
        D_tr_disc.continuous.comp (Continuous.subtype_mk
          (continuous_const.add (continuous_subtype_val.const_smul (ρ_k k))) _)⟩
    refine hWk_cap k γ_loc (fun z => hρk_W k ⟨(ptFn z).1, by
        rw [Metric.mem_closedBall, dist_eq_norm]
        change ‖x_hit k + ρ_k k • (z : Euc 2) - x_hit k‖ ≤ ρ_k k
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hρk_pos k),
          norm_eq_one_of_boundaryS1, mul_one], rfl⟩) (fun z hmem => ?_)
    rcases hmem with hsph | hatt
    · have hxmem : (ptFn z).1 ∈ Xfin := hX_fin.mem_toFinset.mpr ⟨(ptFn z).2, hsph⟩
      let k' : Fin m := eX.symm ⟨(ptFn z).1, hxmem⟩
      have hk'_eq : x_hit k' = (ptFn z).1 := congrArg Subtype.val (eX.apply_symm_apply ⟨(ptFn z).1, hxmem⟩)
      by_cases hkk : k' = k
      · rw [hkk] at hk'_eq
        have h0 : ρ_k k • (z : Euc 2) = 0 := by simpa [ptFn] using congrArg (fun v : Euc 2 => v - x_hit k) hk'_eq.symm
        have hnorm : ρ_k k = 0 := by
          have := congrArg norm h0
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρk_pos k), norm_eq_one_of_boundaryS1, mul_one, norm_zero] at this
          exact this
        linarith [hρk_pos k]
      · have h1 : (ptFn z).1 ∈ Metric.closedBall (x_hit k') (ρ_k k') := by
          rw [← hk'_eq]; exact Metric.mem_closedBall_self (hρk_pos k').le
        have h2 : (ptFn z).1 ∈ Metric.closedBall (x_hit k) (ρ_k k) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          change ‖x_hit k + ρ_k k • (z : Euc 2) - x_hit k‖ ≤ ρ_k k
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hρk_pos k),
            norm_eq_one_of_boundaryS1, mul_one]
        exact Set.disjoint_left.mp (hB_pw hkk) h1 h2
    · exact (hDtr_W (ptFn z).1 (ptFn z).2).1.2 hatt
  choose H_k hHk_bdy hHk_ran hHk_disj using hcap_each
  obtain ⟨D_cap, hDcap_bdy, hDcap_out, hDcap_in⟩ :=
    paste_disc_meridional_caps_A7 D_tr_disc x_hit ρ_k hρk_pos hB_in_open hB_pw H_k hHk_bdy
  let γ_tr : C(BoundaryS1, M) := ⟨fun z => D_cap (boundaryS1ToD2 z), D_cap.continuous.comp continuous_boundaryS1ToD2⟩
  have hγtr_close : ∀ z : BoundaryS1, dist (γ_tr z) (γ z) < ε_hom := fun z => by
    change dist (D_cap (boundaryS1ToD2 z)) (γ z) < ε_hom
    rw [hDcap_bdy z]; change dist (D_tr z.1) (γ z) < ε_hom; rw [hDtr_bdy_eq z]
    exact lt_of_lt_of_le (hDsm_bdy_dist z) ((min_le_left _ _).trans (by linarith))
  obtain ⟨H_hom, hH0, hH1, hH_avoid, hH_near⟩ := hHom_of_close γ_tr hγtr_close
  obtain ⟨D_final, hDfin_bdy, hDfin_cases⟩ := glue_disc_and_boundary_homotopy_A7 D_cap γ H_hom hH0 hH1
  have hDcap_avoid : ∀ w : ClosedD2, D_cap w ∉ ObsAll := fun w hmem => by
    by_cases hex : ∃ k : Fin m, (w : Euc 2) ∈ Metric.ball (x_hit k) (ρ_k k)
    · rcases hex with ⟨k, hwk⟩
      exact Set.disjoint_left.mp (hHk_disj k) (hDcap_in k w (Metric.ball_subset_closedBall hwk)) hmem
    · push Not at hex; rw [hDcap_out w hex] at hmem
      rcases hmem with hsph | hatt
      · have hwX : (w : Euc 2) ∈ Xfin := hX_fin.mem_toFinset.mpr ⟨w.2, hsph⟩
        let k : Fin m := eX.symm ⟨(w : Euc 2), hwX⟩
        exact hex k ((congrArg Subtype.val (eX.apply_symm_apply ⟨(w : Euc 2), hwX⟩)) ▸ Metric.mem_ball_self (hρk_pos k))
      · exact (hDtr_W w.1 w.2).1.2 hatt
  have hDfin_avoid : ∀ w : ClosedD2, D_final w ∉ ObsAll := fun w => by
    rcases hDfin_cases w with ⟨u, hu⟩ | ⟨⟨s, z⟩, hsz⟩
    · rw [← hu]; exact hDcap_avoid u
    · rw [← hsz]; exact hH_avoid s z
  have hDfin_near : ∀ w : ClosedD2, ∃ z : BoundaryS1, dist (r (D_final w)) (r (γ z)) ≤ 3 := fun w => by
    rcases hDfin_cases w with ⟨u, hu⟩ | ⟨⟨s, z⟩, hsz⟩
    · rw [← hu]
      by_cases hex : ∃ k : Fin m, (u : Euc 2) ∈ Metric.ball (x_hit k) (ρ_k k)
      · rcases hex with ⟨k, huk⟩
        let y := D_cap u; let i := hit_i k; let q_k := D_tr (x_hit k); let p_dual := (belt i).core (s_S i)
        obtain ⟨z, hz1⟩ := (hDtr_W (x_hit k) (hx_hit_mem k).1).1.1
        have hqk_fr : q_k ∈ Set.range (belt i).framing := by
          rw [show q_k = (belt i).core (hit_s k) from hhit_eq k]
          exact ⟨(hit_s k, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
        have hpd_fr : p_dual ∈ Set.range (belt i).framing := ⟨(s_S i, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
        have hpd_chart : p_dual ∈ (T_ch i).chart.imgBall :=
          (T_ch i).chart.scaledEmbed_subset_imgBall
            (by linarith [(T_ch i).scale_four, (T_ch i).chart.scale_pos])
            ⟨0, mem_closedBall_self zero_le_one, (T_ch i).center_eq⟩
        have hpd_dual : p_dual ∈ Set.range (S_dual i).framing := by
          change (belt i).core (s_S i) ∈ Set.range (S_dual i).framing
          rw [hS_hit i]; exact ⟨(pole_S i, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
        have hqz : dist (r q_k) (r (γ z)) ≤ 1 := hz1.le.trans (hδ_le1 _)
        have hpd_qk : dist (r p_dual) (r q_k) ≤ 1 := (hbelt_small i p_dual hpd_fr q_k hqk_fr).le.trans (hδ_le1 _)
        rcases hHk_ran k (hDcap_in k u (Metric.ball_subset_closedBall huk)) with (hyS | hyC) | hyD
        · have hy_qk : dist (r y) (r q_k) ≤ 1 := (hbelt_small i y hyS q_k hqk_fr).le.trans (hδ_le1 _)
          exact ⟨z, (dist_triangle (r y) (r q_k) (r (γ z))).trans (by linarith)⟩
        · have hy_pd : dist (r y) (r p_dual) ≤ 1 := ((T_ch i).imgBall_small y hyC p_dual hpd_chart).le.trans (hδ_le1 _)
          refine ⟨z, ?_⟩
          have ht1 := dist_triangle (r y) (r p_dual) (r (γ z))
          have ht2 := dist_triangle (r p_dual) (r q_k) (r (γ z))
          linarith
        · have hy_pd : dist (r y) (r p_dual) ≤ 1 :=
            (hS_small i y ((S_dual i).range_core_subset hyD) p_dual hpd_dual).le.trans (hδ_le1 _)
          refine ⟨z, ?_⟩
          have ht1 := dist_triangle (r y) (r p_dual) (r (γ z))
          have ht2 := dist_triangle (r p_dual) (r q_k) (r (γ z))
          linarith
      · push Not at hex; rw [hDcap_out u hex]
        obtain ⟨z, hz⟩ := (hDtr_W u.1 u.2).1.1
        exact ⟨z, hz.le.trans ((hδ_le1 _).trans (by norm_num))⟩
    · rw [← hsz]; obtain ⟨z₀, hz₀⟩ := hH_near s z
      exact ⟨z₀, hz₀.le.trans ((hδ_le1 _).trans (by norm_num))⟩
  exact ⟨D_final, hDfin_bdy, hDfin_avoid, hDfin_near⟩

end ComplBeltAndAttLoopFilling

/-! ## Part 2 — Main Theorem: Regular Dual Producer & Closure of `Step3FingerMoveProducer_A7` -/

section AttDualsMain

private lemma shiftFrame_zero_extMap_zero_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : ‖(0 : Euc 2)‖ + r₀ ≤ 1) (x : Euc 3) :
    (g.shiftFrame 0 r₀ hr₀ hball).extMap (x, 0) = g.extMap (x, 0) := by
  change g.extMap (x, 0 + r₀ • 0) = g.extMap (x, 0)
  simp

private theorem exists_att_pushoff_collar_A7
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ_in : ControlRadius}
    {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ_in}
    {M_mid : Type} [MetricSpace M_mid] [SecondCountableTopology M_mid] [LocallyCompactSpace M_mid]
    [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    (orient : SmoothOrientation4D M_mid)
    (A₁ : BKKPR20Step2Data5D hU Wctrl orient)
    (r_res : M_mid → HalfLine) (hr_cont : Continuous r_res)
    (C_belt_dual : ℝ) (hCbelt_nn : 0 ≤ C_belt_dual)
    (hdist_le1 : ∀ x y : M_mid,
      |(A₁.midBase_A7 x).1 - (A₁.midBase_A7 y).1| ≤ 4 * (A₁.ctrl.K : ℝ) + 2 * C_belt_dual + 1 →
      dist (r_res x) (r_res y) ≤ 1) :
    let A₁' := A₁.rescaleToTubes_A7
    let ObsBelt : Set M_mid := ⋃ i, Set.range (A₁'.belt i).core
    ∃ (S' : A₁'.ι → AnnularCInfFramedSphere M_mid ∅)
      (_CS_T : DualCollarSystem_A7 orient A₁'.perm.symm A₁'.att S' ObsBelt r_res 1),
      (∀ i (u : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((S' i).framing (u, v)) ∘ annularSphereLocalFramedMap4D (S' i) u)
          (euc2ProdToEuc4 (sphereLocalCoord4D u, v.1)))) ∧
      LocallyFinite (fun i => Set.range (S' i).framing) ∧
      (∀ i (q₁ q₂ : SphereS2 × ClosedD2), dist (r_res ((S' i).framing q₁)) (r_res ((S' i).framing q₂)) ≤ 1) ∧
      (∀ i, Disjoint (Set.range (S' i).core) ObsBelt) := by
  classical
  let : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let A₁' := A₁.rescaleToTubes_A7
  have hbelt_frame_inj : ∀ i, Function.Injective (A₁'.belt i).framing := A₁.rescaleToTubes_A7_belt_framing_inj
  have hbelt_frame_disj : Pairwise (Disjoint on fun i => Set.range (A₁'.belt i).framing) :=
    A₁.rescaleToTubes_A7_belt_framing_disj
  have hatt_frame_disj : Pairwise (Disjoint on fun j => Set.range (A₁'.att j).framing) :=
    A₁.rescaleToTubes_A7_att_framing_disj
  have hbelt_frame_lf : LocallyFinite (fun i => Set.range (A₁'.belt i).framing) :=
    (locallyFinite_sum.mp A₁.rescaleToTubes_A7_sph_framing_lf).1
  have hatt_frame_lf : LocallyFinite (fun j => Set.range (A₁'.att j).framing) :=
    (locallyFinite_sum.mp A₁.rescaleToTubes_A7_sph_framing_lf).2
  have hbelt_core_sub : ∀ i, Set.range (A₁'.belt i).core ⊆ Set.range (A₁'.belt i).framing := fun i =>
    (A₁'.belt i).range_core_subset
  have hatt_core_sub : ∀ j, Set.range (A₁'.att j).core ⊆ Set.range (A₁'.att j).framing := fun j =>
    (A₁'.att j).range_core_subset
  have hatt_disj : Pairwise (Disjoint on fun j => Set.range (A₁'.att j).core) :=
    fun _ _ hne => (hatt_frame_disj hne).mono (hatt_core_sub _) (hatt_core_sub _)
  have hbelt_lf : LocallyFinite (fun i => Set.range (A₁'.belt i).core) :=
    hbelt_frame_lf.subset hbelt_core_sub
  have hatt_lf : LocallyFinite (fun j => Set.range (A₁'.att j).core) :=
    hatt_frame_lf.subset hatt_core_sub
  let ObsBelt : Set M_mid := ⋃ i, Set.range (A₁'.belt i).core
  have hObsBelt_cl : IsClosed ObsBelt :=
    hbelt_lf.isClosed_iUnion fun i => (isCompact_range (A₁'.belt i).core.continuous).isClosed
  have hfin_ab : ∀ j i, {p : SphereS2 × SphereS2 | (A₁'.att j).core p.1 = (A₁'.belt i).core p.2}.Finite := fun j i => by
    refine ((A₁'.hfin i j).image Prod.swap).subset ?_
    rintro ⟨u, v⟩ hEq; exact ⟨(v, u), hEq.symm, rfl⟩
  have htrans_ab : ∀ j i (p : SphereS2 × SphereS2), (A₁'.att j).core p.1 = (A₁'.belt i).core p.2 →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (A₁'.att j) p.1)
        (annularSphereLocalCoreMap4D (A₁'.belt i) p.2)
        (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) ≠ 0 := fun j i p hEq => by
    rw [← manifoldTransverseSign4D_swap_s3b orient (by
      rw [annularSphereLocalCoreMap4D, annularSphereLocalCoreMap4D,
        annularLocalCoreMap4D_apply_coord, annularLocalCoreMap4D_apply_coord]; exact hEq)]
    exact A₁'.htrans i j (p.2, p.1) hEq.symm
  have hpush_ex (i : A₁'.ι) :=
    exists_annular_pushoff_persistence_lf_A7 orient (A₁'.belt i) (hbelt_frame_inj i) (A₁'.hbelt_bij i)
      A₁'.att hatt_lf (fun j => hfin_ab j i) (fun j u v hEq => htrans_ab j i (u, v) hEq)
  let v₀ (i : A₁'.ι) : Euc 2 := Classical.choose (hpush_ex i)
  let r₀ (i : A₁'.ι) : ℝ := Classical.choose (Classical.choose_spec (hpush_ex i))
  have hr₀ (i : A₁'.ι) : 0 < r₀ i := Classical.choose (Classical.choose_spec (Classical.choose_spec (hpush_ex i)))
  have hb_half (i : A₁'.ι) : ‖v₀ i‖ + r₀ i ≤ 1 / 2 :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hpush_ex i))))
  have hpush_spec (i : A₁'.ι) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hpush_ex i))))
  let S' (i : A₁'.ι) : AnnularCInfFramedSphere M_mid ∅ :=
    (A₁'.belt i).shiftFrame (v₀ i) (r₀ i) (hr₀ i) ((hb_half i).trans (by norm_num))
  have hS'_frame_sub_half : ∀ i (q : SphereS2 × ClosedD2),
      ∃ v : ClosedD2, ‖v.1‖ ≤ 1 / 2 ∧ (S' i).framing q = (A₁'.belt i).framing (q.1, v) := fun i ⟨θ, w⟩ => by
    refine ⟨⟨v₀ i + r₀ i • w.1, mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr₀ i)]
      have hw : ‖w.1‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
      nlinarith [hb_half i, hr₀ i]))⟩, ?_, rfl⟩
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr₀ i)]
    have hw : ‖w.1‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
    nlinarith [hb_half i, hr₀ i]
  have hS'_frame_sub : ∀ i, Set.range (S' i).framing ⊆ Set.range (A₁'.belt i).framing := fun i => by
    rintro _ ⟨q, rfl⟩; obtain ⟨v, _, hv⟩ := hS'_frame_sub_half i q; exact ⟨(q.1, v), hv.symm⟩
  have hS'_core_sub : ∀ i, Set.range (S' i).core ⊆ Set.range (S' i).framing := fun i => (S' i).range_core_subset
  have hS'_frame_inj : ∀ i, Function.Injective (S' i).framing := fun i => (hpush_spec i).2.1
  have hS'_inj : ∀ i, Function.Injective (S' i).core := fun i u₁ u₂ h =>
    congrArg Prod.fst (hS'_frame_inj i h)
  have hS'_bij : ∀ i (u : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((S' i).framing (u, v)) ∘ annularSphereLocalFramedMap4D (S' i) u)
        (euc2ProdToEuc4 (sphereLocalCoord4D u, v.1))) := fun i => (hpush_spec i).2.2.1
  have hS'_frame_lf : LocallyFinite (fun i => Set.range (S' i).framing) :=
    hbelt_frame_lf.subset hS'_frame_sub
  have hS'_lf : LocallyFinite (fun i => Set.range (S' i).core) :=
    hS'_frame_lf.subset hS'_core_sub
  have hS'_disj : Pairwise (Disjoint on fun i => Set.range (S' i).core) := fun i₁ i₂ hne =>
    (hbelt_frame_disj hne).mono ((hS'_core_sub i₁).trans (hS'_frame_sub i₁))
      ((hS'_core_sub i₂).trans (hS'_frame_sub i₂))
  have hS'_disj_belt : ∀ i, Disjoint (Set.range (S' i).core) ObsBelt := fun i => by
    rw [Set.disjoint_left]; rintro _ ⟨θ, rfl⟩ hz
    rcases mem_iUnion.mp hz with ⟨i', θ', hθ'⟩
    by_cases hii : i' = i
    · subst hii
      exact Set.disjoint_left.mp (hpush_spec i').2.2.2.1 (hS'_core_sub i' ⟨θ, rfl⟩) ⟨θ', hθ'⟩
    · exact Set.disjoint_left.mp (hbelt_frame_disj hii)
        (hbelt_core_sub i' ⟨θ', hθ'⟩) (hS'_frame_sub i (hS'_core_sub i ⟨θ, rfl⟩))
  have hS'_fin : ∀ j i, {p : SphereS2 × SphereS2 | (A₁'.att j).core p.1 = (S' i).core p.2}.Finite :=
    fun j i => ((hpush_spec i).2.2.2.2.2 j).choose
  have hS'_trans : ∀ j i (p : SphereS2 × SphereS2), (A₁'.att j).core p.1 = (S' i).core p.2 →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (A₁'.att j) p.1) (annularSphereLocalCoreMap4D (S' i) p.2)
        (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) ≠ 0 :=
    fun j i p hEq => ((hpush_spec i).2.2.2.2.2 j).choose_spec.1 p.1 p.2 hEq
  have hS'_kronecker : ∀ j i,
      annularAlgInter orient (A₁'.att j) (S' i) (hS'_fin j i) =
        if A₁'.perm.symm j = i then 1 else 0 := fun j i => by
    rw [((hpush_spec i).2.2.2.2.2 j).choose_spec.2,
      annularAlgInter_comm_A7 orient (A₁'.belt i) (A₁'.att j) (A₁'.hfin i j) (hfin_ab j i),
      A₁'.hkronecker i j]
    by_cases h : A₁'.perm i = j
    · rw [ite_eq_left h, ite_eq_left (by rw [← h, Equiv.symm_apply_apply])]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [← h', Equiv.apply_symm_apply]))]
  have hatt_belt_fin : ∀ j, {u : SphereS2 | (A₁'.att j).core u ∈ ObsBelt}.Finite := fun j => by
    have hcpt : IsCompact (Set.range (A₁'.att j).core) := isCompact_range (A₁'.att j).core.continuous
    have hI_fin : {i : A₁'.ι | (Set.range (A₁'.belt i).core ∩ Set.range (A₁'.att j).core).Nonempty}.Finite := by
      have hcov : ∀ m : M_mid, ∃ V ∈ 𝓝 m, {i : A₁'.ι | (Set.range (A₁'.belt i).core ∩ V).Nonempty}.Finite :=
        fun m => hbelt_lf m
      choose V hV_nhd hV_fin using hcov
      obtain ⟨t, _, ht_fin, ht_cov⟩ := hcpt.elim_finite_subcover_image
        (fun _ _ => isOpen_interior) (fun m hm => mem_iUnion₂.mpr ⟨m, hm, mem_interior_iff_mem_nhds.mpr (hV_nhd m)⟩)
      refine (ht_fin.biUnion fun m _ => hV_fin m).subset ?_
      rintro i ⟨y, hy1, hy2⟩
      rcases mem_iUnion₂.mp (ht_cov hy2) with ⟨m, hmt, hmy⟩
      exact mem_iUnion₂.mpr ⟨m, hmt, y, hy1, interior_subset hmy⟩
    refine (hI_fin.biUnion fun i _ => (A₁'.hfin i j).image Prod.snd).subset ?_
    rintro u hu
    rcases mem_iUnion.mp hu with ⟨i, θ, hθ⟩
    exact mem_iUnion₂.mpr ⟨i, ⟨(A₁'.att j).core u, ⟨θ, hθ⟩, ⟨u, rfl⟩⟩, (θ, u), hθ, rfl⟩
  have hatt_diam : ∀ j u₁ u₂, dist (r_res ((A₁'.att j).core u₁)) (r_res ((A₁'.att j).core u₂)) ≤ 1 := fun j u₁ u₂ => by
    have h1 := A₁.rescaleToTubes_A7_att_half_midBase j u₁ ⟨0, mem_closedBall_self zero_le_one⟩ (by simp)
    have h2 := A₁.rescaleToTubes_A7_att_half_midBase j u₂ ⟨0, mem_closedBall_self zero_le_one⟩ (by simp)
    rw [abs_le] at h1 h2
    refine hdist_le1 _ _ ?_
    rw [abs_le]
    change -(4 * (A₁.ctrl.K : ℝ) + 2 * C_belt_dual + 1) ≤
      (A₁.midBase_A7 ((A₁.rescaleToTubes_A7.att j).framing (u₁, ⟨0, mem_closedBall_self zero_le_one⟩))).1 -
      (A₁.midBase_A7 ((A₁.rescaleToTubes_A7.att j).framing (u₂, ⟨0, mem_closedBall_self zero_le_one⟩))).1 ∧
      (A₁.midBase_A7 ((A₁.rescaleToTubes_A7.att j).framing (u₁, ⟨0, mem_closedBall_self zero_le_one⟩))).1 -
      (A₁.midBase_A7 ((A₁.rescaleToTubes_A7.att j).framing (u₂, ⟨0, mem_closedBall_self zero_le_one⟩))).1 ≤
      4 * (A₁.ctrl.K : ℝ) + 2 * C_belt_dual + 1
    have hK_nn : (0 : ℝ) ≤ (A₁.ctrl.K : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hCbelt_nn]
  have hS'_frame_diam : ∀ i (q₁ q₂ : SphereS2 × ClosedD2),
      dist (r_res ((S' i).framing q₁)) (r_res ((S' i).framing q₂)) ≤ 1 := fun i q₁ q₂ => by
    obtain ⟨v₁, hv₁, hEq₁⟩ := hS'_frame_sub_half i q₁
    obtain ⟨v₂, hv₂, hEq₂⟩ := hS'_frame_sub_half i q₂
    have h1 := A₁.rescaleToTubes_A7_belt_half_midBase i q₁.1 v₁ hv₁
    have h2 := A₁.rescaleToTubes_A7_belt_half_midBase i q₂.1 v₂ hv₂
    rw [abs_le] at h1 h2
    rw [hEq₁, hEq₂]
    refine hdist_le1 _ _ ?_
    rw [abs_le]
    change -(4 * (A₁.ctrl.K : ℝ) + 2 * C_belt_dual + 1) ≤ _ ∧ _ ≤ 4 * (A₁.ctrl.K : ℝ) + 2 * C_belt_dual + 1
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hCbelt_nn]
  have hS'_diam : ∀ i v₁ v₂, dist (r_res ((S' i).core v₁)) (r_res ((S' i).core v₂)) ≤ 1 := fun i v₁ v₂ =>
    hS'_frame_diam i (v₁, ⟨0, mem_closedBall_self zero_le_one⟩) (v₂, ⟨0, mem_closedBall_self zero_le_one⟩)
  obtain ⟨CS_T⟩ := exists_dual_collar_system_A7 orient A₁'.perm.symm A₁'.att S'
    A₁'.hatt_inj A₁'.hatt_bij hS'_inj hS'_bij hatt_disj hS'_disj hatt_lf hS'_lf
    hS'_fin hS'_trans hS'_kronecker hObsBelt_cl hS'_disj_belt hatt_belt_fin hr_cont zero_le_one
    hatt_diam hS'_diam
  exact ⟨S', CS_T, hS'_bij, hS'_frame_lf, hS'_frame_diam, hS'_disj_belt⟩

private theorem exists_att_duals_from_collar_A7
    {M_mid : Type} [MetricSpace M_mid] [SecondCountableTopology M_mid] [LocallyCompactSpace M_mid]
    [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    (orient : SmoothOrientation4D M_mid)
    {ι κ : Type} (perm_symm : κ ≃ ι)
    (F_att : κ → AnnularCInfFramedSphere M_mid ∅)
    (G_push : ι → AnnularCInfFramedSphere M_mid ∅)
    (B_belt : ι → AnnularCInfFramedSphere M_mid ∅)
    (hbelt_lf : LocallyFinite (fun i => Set.range (B_belt i).core))
    (hatt_lf : LocallyFinite (fun j => Set.range (F_att j).core))
    (r_res : M_mid → HalfLine) (hr_cont : Continuous r_res) (hr_prop : IsProperMap r_res)
    (CS_T : DualCollarSystem_A7 orient perm_symm F_att G_push
      (⋃ i, Set.range (B_belt i).core) r_res 1)
    (hS'_bij : ∀ i (u : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((G_push i).framing (u, v)) ∘ annularSphereLocalFramedMap4D (G_push i) u)
        (euc2ProdToEuc4 (sphereLocalCoord4D u, v.1))))
    (hS'_frame_lf : LocallyFinite (fun i => Set.range (G_push i).framing))
    (hS'_frame_diam : ∀ i (q₁ q₂ : SphereS2 × ClosedD2),
      dist (r_res ((G_push i).framing q₁)) (r_res ((G_push i).framing q₂)) ≤ 1)
    (hS'_disj_belt : ∀ i, Disjoint (Set.range (G_push i).core) (⋃ i', Set.range (B_belt i').core))
    (hfill_both : ∀ γ : C(BoundaryS1, M_mid),
      (∀ z : BoundaryS1, γ z ∉ (⋃ j, Set.range (F_att j).core) ∪ (⋃ i, Set.range (B_belt i).core)) →
      ∃ F_disc : C(ClosedD2, M_mid),
        (∀ z : BoundaryS1, F_disc (boundaryS1ToD2 z) = γ z) ∧
        (∀ u : ClosedD2, F_disc u ∉ (⋃ j, Set.range (F_att j).core) ∪ (⋃ i, Set.range (B_belt i).core)) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1, dist (r_res (F_disc u)) (r_res (γ z)) ≤ 3) :
    ∃ (T_dual : κ → AnnularCInfFramedSphere M_mid ∅)
      (s_T pole_T : κ → SphereS2),
      (∀ j, (F_att j).core (s_T j) = (T_dual j).core (pole_T j)) ∧
      (∀ j i, (F_att j).core (s_T j) ∉ Set.range (B_belt i).core) ∧
      (∀ j (x : SphereS2),
        (T_dual j).core x ∈ (⋃ j', Set.range (F_att j').core) ∪ (⋃ i', Set.range (B_belt i').core) →
          x = pole_T j) ∧
      (∀ j, IsManifoldTransverseAt 4
        (fun u : Euc 2 => (F_att j).extMap (sphereReflectTo (s_T j) (sphereS2HemispherePlus u), 0))
        (fun v : Euc 2 => (T_dual j).extMap (sphereReflectTo (pole_T j) (sphereS2HemispherePlus v), 0)) 0 0) ∧
      LocallyFinite (fun j => Set.range (T_dual j).framing) ∧
      (∀ j (w : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((T_dual j).framing (w, v)) ∘ annularSphereLocalFramedMap4D (T_dual j) w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) := by
  classical
  let : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let ObsBelt : Set M_mid := ⋃ i, Set.range (B_belt i).core
  let ObsAtt : Set M_mid := ⋃ j, Set.range (F_att j).core
  have hObsBelt_cl : IsClosed ObsBelt :=
    hbelt_lf.isClosed_iUnion fun i => (isCompact_range (B_belt i).core.continuous).isClosed
  have hObsAtt_cl : IsClosed ObsAtt :=
    hatt_lf.isClosed_iUnion fun j => (isCompact_range (F_att j).core.continuous).isClosed
  have h13_pos : (0 : ℝ) < 13 := by norm_num
  have h104_pos : (0 : ℝ) < 8 * 13 := by positivity
  have h832_pos : (0 : ℝ) < 8 * (8 * 13) := by positivity
  let δ_loop : ControlRadius := ControlRadius.const 7 (by norm_num)
  let δ_fill : ControlRadius := ControlRadius.const 13 h13_pos
  let δ_1 : ControlRadius := ControlRadius.const (8 * 13) h104_pos
  let δ_W : ControlRadius := ControlRadius.const (8 * (8 * 13)) h832_pos
  have hδ_loop_le : ∀ t, δ_loop t ≤ δ_fill t := fun _ => by change (7 : ℝ) ≤ 13; norm_num
  have hδ_chain1 : ∀ t, δ_fill t ≤ chainControlRadius δ_1 2 (by omega) t :=
    fun t => constControlRadius_chain_le_A7 h13_pos t
  have hδ_chain2 : ∀ t, δ_1 t ≤ chainControlRadius δ_W 2 (by omega) t :=
    fun t => constControlRadius_chain_le_A7 h104_pos t
  have h1c_both : IsDeltaEtaOneConnected (fun x : {y : M_mid // y ∉ ObsAtt ∪ ObsBelt} => r_res x.1) δ_loop δ_fill :=
    isDeltaEtaOneConnected_of_const_fill_A7 (by norm_num : (0 : ℝ) ≤ 3) (by norm_num) (by norm_num)
      (by norm_num) hfill_both
  have hWT_each : ∀ m : CS_T.χ, ∃ W : FramedWhitneyDiscOnCollar4D r_res δ_W ∅ (CS_T.ρ_c m) (CS_T.Φ_col m),
      Disjoint (W.wCore '' parabLensInt2D) (ObsAtt ∪ ObsBelt) := fun m => by
    have hΦ_small : HasControlDiameter r_res δ_loop
        (CS_T.Φ_col m '' Metric.thickening (CS_T.ρ_c m) parabLensBdry4D) := by
      rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
      have h1 := CS_T.hU_diam m _ (subset_closure (CS_T.hΦ_U m ⟨z₁, hz₁, rfl⟩))
      have h2 := CS_T.hU_diam m _ (subset_closure (CS_T.hΦ_U m ⟨z₂, hz₂, rfl⟩))
      have htri := dist_triangle (r_res (CS_T.Φ_col m z₁))
        (r_res ((F_att (CS_T.pairX m)).core (CS_T.x m true))) (r_res (CS_T.Φ_col m z₂))
      rw [dist_comm (r_res ((F_att (CS_T.pairX m)).core (CS_T.x m true))) (r_res (CS_T.Φ_col m z₂))] at htri
      change dist (r_res (CS_T.Φ_col m z₁)) (r_res (CS_T.Φ_col m z₂)) < 7
      linarith
    have hΦ_int_disj : Disjoint
        (CS_T.Φ_col m '' (parabLensInt4D ∩ Metric.thickening (CS_T.ρ_c m) parabLensBdry4D))
        (ObsAtt ∪ ObsBelt) := by
      rw [Set.disjoint_left]
      rintro _ ⟨z, ⟨hzInt, hzTh⟩, rfl⟩ (hatt | hbelt)
      · rcases mem_iUnion.mp hatt with ⟨j', hj'⟩
        by_cases hjeq : j' = CS_T.pairX m
        · subst hjeq
          exact Set.disjoint_left.mp (CS_T.hΦ_int_disj m) ⟨z, ⟨hzInt, hzTh⟩, rfl⟩ hj'
        · exact Set.disjoint_left.mp (CS_T.hU_disj_otherF m j' hjeq)
            (subset_closure (CS_T.hΦ_U m ⟨z, hzTh, rfl⟩)) hj'
      · exact Set.disjoint_left.mp (CS_T.hU_disj_obs m)
          (subset_closure (CS_T.hΦ_U m ⟨z, hzTh, rfl⟩)) hbelt
    have hΦ_top_disj : Disjoint
        (CS_T.Φ_col m '' {z ∈ Metric.thickening (CS_T.ρ_c m) parabLensBdry4D | |z 1| < 1 / 2 ∧ 0 < z 2})
        (ObsAtt ∪ ObsBelt) := by
      rw [Set.disjoint_left]
      rintro _ ⟨z, ⟨hzTh, hz1, hz2⟩, rfl⟩ (hatt | hbelt)
      · rcases mem_iUnion.mp hatt with ⟨j', hj'⟩
        by_cases hjeq : j' = CS_T.pairX m
        · subst hjeq
          exact Set.disjoint_left.mp (CS_T.hΦ_top_disj m) ⟨z, ⟨hzTh, hz1, hz2⟩, rfl⟩ hj'
        · exact Set.disjoint_left.mp (CS_T.hU_disj_otherF m j' hjeq)
            (subset_closure (CS_T.hΦ_U m ⟨z, hzTh, rfl⟩)) hj'
      · exact Set.disjoint_left.mp (CS_T.hU_disj_obs m)
          (subset_closure (CS_T.hΦ_U m ⟨z, hzTh, rfl⟩)) hbelt
    have hW_ex := exists_framed_whitney_disc_on_collar_int_disj_4d_A7
      (δ_loop := δ_loop) (δ_fill := δ_fill) (δ_1 := δ_1) (δ_W := δ_W)
      hr_cont hδ_loop_le hδ_chain1 hδ_chain2
      (hObsAtt_cl.union hObsBelt_cl) h1c_both (CS_T.hρc_pos m) (CS_T.hρc_lt m)
      (CS_T.hΦ_sm m) (CS_T.hΦ_inj m) (CS_T.hΦ_bij m) hΦ_small hΦ_int_disj hΦ_top_disj
      (B := 0) (surf := Fin.elim0) (fun j => Fin.elim0 j)
      (P_pts := ∅) Set.finite_empty
      (C := 0) (K_c := Fin.elim0) (curve := Fin.elim0) (fun c => Fin.elim0 c) (fun c => Fin.elim0 c)
      (K_band := ∅) isClosed_empty (Set.disjoint_empty _)
    rcases hW_ex with ⟨W, _, _, _, hW_int, _, _, _, _, _⟩
    exact ⟨W, hW_int⟩
  choose W_T hWT_int using hWT_each
  have hWT_disj_belt : ∀ m : CS_T.χ, Disjoint ((W_T m).wCore '' parabLens2D) ObsBelt := fun m => by
    rw [Set.disjoint_left]; rintro _ ⟨p, hpL, rfl⟩ hbelt
    by_cases hpInt : p ∈ parabLensInt2D
    · exact Set.disjoint_left.mp (hWT_int m) ⟨p, hpInt, rfl⟩ (Or.inr hbelt)
    · have hpBdry4 : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ parabLensBdry4D := by
        refine ⟨rfl, rfl, hpL.1, ?_⟩
        by_contra hnot
        push Not at hnot
        have hlt1 : p 0 ^ 2 - 1 < p 1 := lt_of_le_of_ne hpL.2.1 (Ne.symm hnot.1)
        have hlt2 : p 1 < 1 - p 0 ^ 2 := lt_of_le_of_ne hpL.2.2 hnot.2
        exact hpInt ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, hlt1, hlt2⟩
      have heq : (W_T m).wCore p = CS_T.Φ_col m (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
        change (W_T m).Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = _
        rw [(W_T m).eq_topTwist_near_bdry _ (Metric.self_subset_thickening (W_T m).hrtop_pos _ hpBdry4),
          topTwistDiffeo_fixes_parabLensBdry4D (W_T m).m hpBdry4]
      rw [heq] at hbelt
      exact Set.disjoint_left.mp (CS_T.hU_disj_obs m)
        (subset_closure (CS_T.hΦ_U m ⟨_, Metric.self_subset_thickening (CS_T.hρc_pos m) _ hpBdry4, rfl⟩)) hbelt
  have hWT_diam : ∀ m : CS_T.χ, ∀ z ∈ (W_T m).Ψ_W '' Metric.thickening (W_T m).r_W parabLens4D,
      dist (r_res z) (r_res ((F_att (CS_T.pairX m)).core (CS_T.x m true))) ≤ 8 * (8 * 13) + 3 := fun m z hz => by
    have hp1_bdry : (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0] : Euc4) ∈ parabLensBdry4D :=
      ⟨rfl, rfl, by norm_num, Or.inl (by norm_num)⟩
    have hw1_mem : (W_T m).Ψ_W (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) ∈
        (W_T m).Ψ_W '' Metric.thickening (W_T m).r_W parabLens4D :=
      ⟨_, Metric.self_subset_thickening (W_T m).hrW_pos parabLens4D ⟨rfl, rfl, by norm_num, by norm_num, by norm_num⟩, rfl⟩
    have hw1_eq : (W_T m).Ψ_W (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) =
        CS_T.Φ_col m (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) := by
      rw [(W_T m).eq_topTwist_near_bdry _ (Metric.self_subset_thickening (W_T m).hrtop_pos _ hp1_bdry),
        topTwistDiffeo_fixes_parabLensBdry4D (W_T m).m hp1_bdry]
    have h1 : dist (r_res z) (r_res (CS_T.Φ_col m (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]))) < 8 * (8 * 13) := by
      rw [← hw1_eq]; exact (W_T m).small z hz _ hw1_mem
    have h2 : dist (r_res (CS_T.Φ_col m (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0])))
        (r_res ((F_att (CS_T.pairX m)).core (CS_T.x m true))) < 3 := by
      have h := CS_T.hU_diam m _ (subset_closure (CS_T.hΦ_U m ⟨_, Metric.self_subset_thickening (CS_T.hρc_pos m) _ hp1_bdry, rfl⟩))
      linarith
    exact (dist_triangle (r_res z) (r_res (CS_T.Φ_col m (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]))) _).trans (by linarith)
  have hT_ex :=
    exists_dual_spheres_from_clean_whitney_discs_A7 CS_T hS'_bij hS'_frame_lf hatt_lf hr_prop zero_le_one
      hS'_frame_diam hObsBelt_cl hS'_disj_belt CS_T.ρ_c CS_T.hρc_pos (fun _ => le_rfl)
      (fun m => WhitneyDiscCore_A7.ofFramed (W_T m))
      (fun m j => (hWT_int m).mono_right (fun y hy => Or.inl (mem_iUnion.mpr ⟨j, hy⟩)))
      hWT_disj_belt (C_W := 8 * (8 * 13) + 3) (by norm_num) hWT_diam
  rcases hT_ex with ⟨T_dual, hT_hit, hT_uniq, hT_trans, _, hT_lf, hT_bij⟩
  refine ⟨T_dual, CS_T.θ_F, CS_T.θ_G, hT_hit, fun j i hmem => ?_, hT_uniq, hT_trans, hT_lf, hT_bij⟩
  have hEqS' : (F_att j).core (CS_T.θ_F j) = (G_push (perm_symm j)).core (CS_T.θ_G j) := CS_T.hθ_eq j
  exact Set.disjoint_left.mp (hS'_disj_belt (perm_symm j)) ⟨CS_T.θ_G j, hEqS'.symm⟩
    (mem_iUnion.mpr ⟨i, hmem⟩)

/-- **W2-A7 Regular Finger-Move Geometric Dual Producer (`exists_step3_fingerMoveProducer_regular_A7`)**:
Produces updated Step 2 data `A'` together with a full `Step3GeometricDualPackage_A7 A'.belt A'.att`
AND S3's requested additive chosen-output regularity certificate (`Function.Bijective (fderiv ...)`
at every point `(w, v) ∈ S² × D²` of every dual sphere `G.dual i`). -/
theorem exists_step3_fingerMoveProducer_regular_A7
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ_in : ControlRadius} (S : BoundedSpreadPure23Data5D hU D eU δ_in)
    (_pkg : BoundedSpreadCobordismPackage5D S)
    (hδ_small : ∀ t : HalfLine, δ_in t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
        δ_in (S.Wctrl.r (cappedBottom U (L₀ (t, x))))) :
    let M_mid := BKKPR20MiddleLevel5D S
    letI : ChartedSpace Euc4 M_mid :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
      (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
    ∀ (orient : SmoothOrientation4D M_mid), BKKPR20Step2Data5D hU S.Wctrl orient →
    ∃ (A' : BKKPR20Step2Data5D hU S.Wctrl orient)
      (G : Step3GeometricDualPackage_A7 A'.belt A'.att),
      ∀ (i : A'.ι ⊕ A'.κ) (w : SphereS2) (v : ClosedD2),
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 ((G.dual i).framing (w, v)) ∘ annularSphereLocalFramedMap4D (G.dual i) w)
            (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))) := by
  classical
  let M_mid := BKKPR20MiddleLevel5D S
  let : ChartedSpace Euc4 M_mid :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  let : LocallyCompactSpace M_mid := ChartedSpace.locallyCompactSpace Euc4 M_mid
  let : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
  let : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  dsimp only
  intro orient A
  -- Step 1: Run Module 11 (`exists_belt_duals_by_finger_moves_A7`) to obtain `(A₁, S_dual)`.
  obtain ⟨A₁, S_dual, s_S, pole_S, C_belt_dual, hCbelt_nn, hS_hit, hS_hit_out, hS_uniq, hS_trans,
      hS_lf, hS_bij, hS_diam⟩ :=
    exists_belt_duals_by_finger_moves_A7 hδ_small L₀ hL₀_track A
  -- Step 2: Rescale `A₁` to handle tubes so both `belt` and `att` have injective, pairwise-disjoint, LF framings.
  let A₁' := A₁.rescaleToTubes_A7
  have hbelt_core_eq : ∀ i, (A₁'.belt i).core = (A₁.belt i).core := fun i =>
    (A₁.belt i).shiftFrame_zero_core_A7 (by linarith [A₁.hcS_pos i])
      (by rw [norm_zero, zero_add]; linarith [A₁.hcS_le i])
  have hatt_core_eq : ∀ j, (A₁'.att j).core = (A₁.att j).core := fun j =>
    (A₁.att j).shiftFrame_zero_core_A7 (by linarith [A₁.hcT_pos j])
      (by rw [norm_zero, zero_add]; linarith [A₁.hcT_le j])
  have hbelt_frame_disj : Pairwise (Disjoint on fun i => Set.range (A₁'.belt i).framing) :=
    A₁.rescaleToTubes_A7_belt_framing_disj
  have hatt_frame_disj : Pairwise (Disjoint on fun j => Set.range (A₁'.att j).framing) :=
    A₁.rescaleToTubes_A7_att_framing_disj
  have hbelt_frame_lf : LocallyFinite (fun i => Set.range (A₁'.belt i).framing) :=
    (locallyFinite_sum.mp A₁.rescaleToTubes_A7_sph_framing_lf).1
  have hatt_frame_lf : LocallyFinite (fun j => Set.range (A₁'.att j).framing) :=
    (locallyFinite_sum.mp A₁.rescaleToTubes_A7_sph_framing_lf).2
  have hbelt_core_sub : ∀ i, Set.range (A₁'.belt i).core ⊆ Set.range (A₁'.belt i).framing := fun i =>
    (A₁'.belt i).range_core_subset
  have hatt_core_sub : ∀ j, Set.range (A₁'.att j).core ⊆ Set.range (A₁'.att j).framing := fun j =>
    (A₁'.att j).range_core_subset
  have hbelt_disj : Pairwise (Disjoint on fun i => Set.range (A₁'.belt i).core) :=
    fun _ _ hne => (hbelt_frame_disj hne).mono (hbelt_core_sub _) (hbelt_core_sub _)
  have hatt_disj : Pairwise (Disjoint on fun j => Set.range (A₁'.att j).core) :=
    fun _ _ hne => (hatt_frame_disj hne).mono (hatt_core_sub _) (hatt_core_sub _)
  have hbelt_lf : LocallyFinite (fun i => Set.range (A₁'.belt i).core) :=
    hbelt_frame_lf.subset hbelt_core_sub
  have hatt_lf : LocallyFinite (fun j => Set.range (A₁'.att j).core) :=
    hatt_frame_lf.subset hatt_core_sub
  -- Half-radius belt framings (uniform `midBase_A7`-diameter `≤ 4 * K`).
  let belt_half (i : A₁'.ι) : AnnularCInfFramedSphere M_mid ∅ :=
    (A₁'.belt i).shiftFrame 0 (1 / 2) (by norm_num) (by rw [norm_zero, zero_add]; norm_num)
  have hbh_core_eq : ∀ i, (belt_half i).core = (A₁.belt i).core := fun i =>
    ((A₁'.belt i).shiftFrame_zero_core_A7 (by norm_num) (by rw [norm_zero, zero_add]; norm_num)).trans (hbelt_core_eq i)
  have hbh_bij : ∀ i (s : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((belt_half i).framing (s, v)) ∘ annularSphereLocalFramedMap4D (belt_half i) s)
        (euc2ProdToEuc4 (sphereLocalCoord4D s, v.1))) := fun i =>
    (A₁'.belt i).shiftFrame_bijective_fderiv (A₁'.hbelt_bij i) 0 (1 / 2) (by norm_num)
      (by rw [norm_zero, zero_add]; norm_num)
  have hbh_midBase : ∀ i, ∀ z ∈ Set.range (belt_half i).framing,
      |(A₁.midBase_A7 z).1 - ((A₁.eι.symm i).1 : ℝ)| ≤ 2 * (A₁.ctrl.K : ℝ) := by
    rintro i _ ⟨⟨θ, v⟩, rfl⟩
    let v' : ClosedD2 := ⟨0 + (1 / 2 : ℝ) • v.1, by
      rw [zero_add, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2; linarith⟩
    have hv'_norm : ‖v'.1‖ ≤ 1 / 2 := by
      change ‖0 + (1 / 2 : ℝ) • v.1‖ ≤ 1 / 2
      rw [zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2; linarith
    exact A₁.rescaleToTubes_A7_belt_half_midBase i θ v' hv'_norm
  -- Step 3: Rescale middle-level control map via `exists_rescaled_middleLevel_both_halfComplement_loop_filling_5d`.
  let R_re := reindexRegular23Cobordism5D A₁'.R A₁'.eι A₁'.eκ
  let C_extra : ℝ := 4 * (A₁'.ctrl.K : ℝ) + 2 * C_belt_dual + 1
  let δ_one : ControlRadius := ControlRadius.const 1 (by norm_num)
  let δ_tiny : ControlRadius := chainControlRadius δ_one 4 (by omega)
  have hδtiny_le1 : ∀ t : HalfLine, δ_tiny t ≤ 1 := fun t =>
    chainControlRadius_le_self δ_one (by omega) t
  obtain ⟨r_res, hr_cont, hr_tend, _, hfill_att_raw, _, hctrl_pres⟩ :=
    exists_rescaled_middleLevel_both_halfComplement_loop_filling_5d S.Wctrl R_re A₁'.ctrl eU
      hδ_small L₀ hL₀_track C_extra δ_one
  have hr_prop : IsProperMap r_res := isProperMap_iff_tendsto_cocompact.2 ⟨hr_cont, hr_tend⟩
  have hmid_eq_reg : ∀ x : M_mid, regular23UpperMiddleRadius (Wctrl := S.Wctrl) R_re x = (A₁.midBase_A7 x).1 :=
    fun _ => rfl
  have hdist_of_mid : ∀ x y : M_mid, |(A₁.midBase_A7 x).1 - (A₁.midBase_A7 y).1| ≤ C_extra →
      dist (r_res x) (r_res y) < δ_tiny (r_res x) := fun x y hxy =>
    lt_of_lt_of_le (hctrl_pres x y (by rw [hmid_eq_reg, hmid_eq_reg]; exact hxy)).1 (min_le_left _ _)
  have hbh_small : ∀ i, HasControlDiameter r_res δ_tiny (Set.range (belt_half i).framing) := fun i x hx y hy => by
    apply hdist_of_mid
    have h1 := hbh_midBase i x hx
    have h2 := hbh_midBase i y hy
    rw [abs_le] at h1 h2 ⊢
    change -(4 * (A₁.ctrl.K : ℝ) + 2 * C_belt_dual + 1) ≤ _ ∧ _ ≤ 4 * (A₁.ctrl.K : ℝ) + 2 * C_belt_dual + 1
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hCbelt_nn]
  have hS_small : ∀ i, HasControlDiameter r_res δ_tiny (Set.range (S_dual i).framing) := fun i x hx y hy => by
    apply hdist_of_mid
    have h1 := hS_diam i x hx
    have h2 := hS_diam i y hy
    have htri := dist_triangle (A₁.midBase_A7 x) (A₁.midBase_A7 ((A₁.belt i).core (s_S i))) (A₁.midBase_A7 y)
    rw [dist_comm (A₁.midBase_A7 ((A₁.belt i).core (s_S i))) (A₁.midBase_A7 y)] at htri
    rw [Subtype.dist_eq, Real.dist_eq] at htri
    have hK_nn : (0 : ℝ) ≤ (A₁'.ctrl.K : ℝ) := Nat.cast_nonneg _
    dsimp only [C_extra]; linarith
  -- Step 4: Controlled loop filling in `M_mid \ (ObsBelt ∪ ObsAtt)`.
  let ObsBelt : Set M_mid := ⋃ i, Set.range (A₁'.belt i).core
  let ObsAtt : Set M_mid := ⋃ j, Set.range (A₁'.att j).core
  have hfill_att : ∀ γ : C(BoundaryS1, M_mid), (∀ z : BoundaryS1, γ z ∉ ObsAtt) →
      ∃ G : C(ClosedD2, M_mid),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        (∀ u : ClosedD2, G u ∉ ObsAtt) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1, dist (r_res (G u)) (r_res (γ z)) < δ_tiny (r_res (G u)) := by
    intro γ hγ
    have havoid : ∀ (z : BoundaryS1) (j : Σ m, Fin (A₁'.c₃ m)) (θ : unitSphere 3),
        γ z ≠ R_re.hiTube j (θ, ⟨0, by simp⟩) := by
      intro z j θ hEq
      apply hγ z
      refine mem_iUnion.mpr ⟨A₁'.eκ j, θ, ?_⟩
      have h1 : A₁'.R.hiTube (A₁'.eκ j) (θ, ⟨0, by simp⟩) = (A₁'.att (A₁'.eκ j)).core θ := by
        rw [A₁'.hhiTube_eq (A₁'.eκ j) θ ⟨0, by simp⟩]
        change (A₁'.att (A₁'.eκ j)).framing (θ, _) = (A₁'.att (A₁'.eκ j)).framing (θ, _)
        congr 1; exact Prod.ext rfl (Subtype.ext (smul_zero _))
      exact h1.symm.trans hEq.symm
    obtain ⟨G, hG_bdry, hG_avoid, hG_ctrl⟩ := hfill_att_raw γ havoid
    refine ⟨G, hG_bdry, fun u hu => ?_, fun u => ?_⟩
    · rcases mem_iUnion.mp hu with ⟨j, θ, hθ⟩
      have h1 : A₁'.R.hiTube j (θ, ⟨0, by simp⟩) = (A₁'.att j).core θ := by
        rw [A₁'.hhiTube_eq j θ ⟨0, by simp⟩]
        change (A₁'.att j).framing (θ, _) = (A₁'.att j).framing (θ, _)
        congr 1; exact Prod.ext rfl (Subtype.ext (smul_zero _))
      have h2 : G u = R_re.hiTube (A₁'.eκ.symm j) (θ, ⟨0, by simp⟩) := by
        change G u = A₁'.R.hiTube (A₁'.eκ (A₁'.eκ.symm j)) (θ, ⟨0, by simp⟩)
        rw [A₁'.eκ.apply_symm_apply, h1, hθ]
      exact hG_avoid u (A₁'.eκ.symm j) θ h2
    · obtain ⟨z, hz⟩ := hG_ctrl u
      exact ⟨z, lt_of_lt_of_le hz (min_le_left _ _)⟩
  have hfill_both : ∀ γ : C(BoundaryS1, M_mid), (∀ z : BoundaryS1, γ z ∉ ObsAtt ∪ ObsBelt) →
      ∃ F_disc : C(ClosedD2, M_mid),
        (∀ z : BoundaryS1, F_disc (boundaryS1ToD2 z) = γ z) ∧
        (∀ u : ClosedD2, F_disc u ∉ ObsAtt ∪ ObsBelt) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1, dist (r_res (F_disc u)) (r_res (γ z)) ≤ 3 := by
    have h1 := exists_controlled_loop_filling_compl_belt_and_att_A7 hr_cont belt_half A₁'.att S_dual s_S pole_S
      (fun i => by rw [hbh_core_eq i]; exact A₁.hbelt_inj i)
      hbh_bij
      (fun i₁ i₂ hne => by
        change Disjoint (Set.range (belt_half i₁).core) (Set.range (belt_half i₂).core)
        rw [hbh_core_eq i₁, hbh_core_eq i₂, ← hbelt_core_eq i₁, ← hbelt_core_eq i₂]; exact hbelt_disj hne)
      (by
        have hEq : (fun i => Set.range (belt_half i).core) = (fun i => Set.range (A₁'.belt i).core) := by
          funext i; rw [hbh_core_eq i, ← hbelt_core_eq i]
        rw [hEq]; exact hbelt_lf)
      A₁'.hatt_inj hatt_disj hatt_lf
      (fun i j => by
        simpa only [hbh_core_eq i, hatt_core_eq j] using A₁.hfin i j)
      (fun i => by rw [hbh_core_eq i]; exact hS_hit i)
      (fun i => by
        intro hmem
        apply hS_hit_out i
        rw [← hbh_core_eq i]
        rcases hmem with h1 | h2
        · rcases mem_iUnion₂.mp h1 with ⟨i', hi', u, hu⟩
          exact Or.inl (mem_iUnion₂.mpr ⟨i', hi', u, by rw [← hbh_core_eq i']; exact hu⟩)
        · rcases mem_iUnion.mp h2 with ⟨j, u, hu⟩
          exact Or.inr (mem_iUnion.mpr ⟨j, u, by rw [← hatt_core_eq j]; exact hu⟩))
      (fun i u hu => by
        apply hS_uniq i u
        rcases hu with h1 | h2
        · rcases mem_iUnion.mp h1 with ⟨i', v, hv⟩
          exact Or.inl (mem_iUnion.mpr ⟨i', v, by rw [← hbh_core_eq i']; exact hv⟩)
        · rcases mem_iUnion.mp h2 with ⟨j, v, hv⟩
          exact Or.inr (mem_iUnion.mpr ⟨j, v, by rw [← hatt_core_eq j]; exact hv⟩))
      (fun i => by
        have hEq : (fun u : Euc 2 => (belt_half i).extMap (sphereReflectTo (s_S i) (sphereS2HemispherePlus u), 0)) =
            (fun u : Euc 2 => (A₁.belt i).extMap (sphereReflectTo (s_S i) (sphereS2HemispherePlus u), 0)) := by
          funext u
          rw [shiftFrame_zero_extMap_zero_A7 (A₁'.belt i)]
          exact shiftFrame_zero_extMap_zero_A7 (A₁.belt i)
            (by linarith [A₁.hcS_pos i]) (by rw [norm_zero, zero_add]; linarith [A₁.hcS_le i]) _
        rw [hEq]; exact hS_trans i)
      δ_tiny hδtiny_le1 hbh_small hS_small hfill_att
    intro γ hγ
    have hUnion : (⋃ i, Set.range (belt_half i).core) ∪ (⋃ j, Set.range (A₁'.att j).core) = ObsAtt ∪ ObsBelt := by
      ext y; simp only [ObsAtt, ObsBelt, mem_union, mem_iUnion, hbh_core_eq, hbelt_core_eq]; tauto
    obtain ⟨F_disc, hFb, hFa, hFc⟩ := h1 γ (fun z hz => hγ z (hUnion ▸ hz))
    exact ⟨F_disc, hFb, fun u hu => hFa u (hUnion.symm ▸ hu), hFc⟩
  -- Steps 5-7: Build parallel pushoffs `S'`, collar system `CS_T`, clean Whitney discs, and attaching duals `T_dual`.
  obtain ⟨S', CS_T, hS'_bij, hS'_frame_lf, hS'_frame_diam, hS'_disj_belt⟩ :=
    exists_att_pushoff_collar_A7 orient A₁ r_res hr_cont C_belt_dual hCbelt_nn
      (fun x y hxy => (hdist_of_mid x y hxy).le.trans (hδtiny_le1 _))
  obtain ⟨T_dual, s_T, pole_T, hT_hit, hT_hit_out_belt, hT_uniq, hT_trans, hT_lf, hT_bij⟩ :=
    exists_att_duals_from_collar_A7 orient A₁'.perm.symm A₁'.att S' A₁'.belt
      hbelt_lf hatt_lf r_res hr_cont hr_prop CS_T
      hS'_bij hS'_frame_lf hS'_frame_diam hS'_disj_belt hfill_both
  -- Step 8: Assemble `Step3GeometricDualPackage_A7 A₁'.belt A₁'.att` + regular derivative certificate!
  let G : Step3GeometricDualPackage_A7 A₁'.belt A₁'.att :=
    { dual := Sum.elim S_dual T_dual
      s_dual := Sum.elim s_S s_T
      pole := Sum.elim pole_S pole_T
      hit := fun idx => by
        cases idx with
        | inl i =>
          change (A₁'.belt i).core (s_S i) = (S_dual i).core (pole_S i)
          rw [hbelt_core_eq i]; exact hS_hit i
        | inr j => exact hT_hit j
      hit_out_sph := fun idx hmem => by
        cases idx with
        | inl i =>
          change (A₁'.belt i).core (s_S i) ∈ _ at hmem
          rcases mem_iUnion₂.mp hmem with ⟨idx', hne, hhit'⟩
          apply hS_hit_out i
          rw [← hbelt_core_eq i]
          cases idx' with
          | inl i' =>
            have hi'ne : i' ≠ i := fun h => hne (congrArg Sum.inl h)
            exact Or.inl (mem_iUnion₂.mpr ⟨i', hi'ne, by rw [← hbelt_core_eq i']; exact hhit'⟩)
          | inr j' =>
            exact Or.inr (mem_iUnion.mpr ⟨j', by rw [← hatt_core_eq j']; exact hhit'⟩)
        | inr j =>
          change (A₁'.att j).core (s_T j) ∈ _ at hmem
          rcases mem_iUnion₂.mp hmem with ⟨idx', hne, hhit'⟩
          cases idx' with
          | inl i' => exact hT_hit_out_belt j i' hhit'
          | inr j' =>
            have hj'ne : j' ≠ j := fun h => hne (congrArg Sum.inr h)
            exact Set.disjoint_left.mp (hatt_disj hj'ne) hhit' ⟨s_T j, rfl⟩
      unique_hit_sph := fun idx x hx => by
        rcases mem_iUnion.mp hx with ⟨idx', u', hu'⟩
        cases idx with
        | inl i =>
          apply hS_uniq i x
          cases idx' with
          | inl i' => exact Or.inl (mem_iUnion.mpr ⟨i', u', by rw [← hbelt_core_eq i']; exact hu'⟩)
          | inr j' => exact Or.inr (mem_iUnion.mpr ⟨j', u', by rw [← hatt_core_eq j']; exact hu'⟩)
        | inr j =>
          apply hT_uniq j x
          cases idx' with
          | inl i' => exact Or.inr (mem_iUnion.mpr ⟨i', u', hu'⟩)
          | inr j' => exact Or.inl (mem_iUnion.mpr ⟨j', u', hu'⟩)
      transverse := fun idx => by
        cases idx with
        | inl i =>
          change IsManifoldTransverseAt 4
            (fun u : Euc 2 => (A₁'.belt i).extMap (sphereReflectTo (s_S i) (sphereS2HemispherePlus u), 0))
            (fun v : Euc 2 => (S_dual i).extMap (sphereReflectTo (pole_S i) (sphereS2HemispherePlus v), 0)) 0 0
          have hEq : (fun u : Euc 2 => (A₁'.belt i).extMap (sphereReflectTo (s_S i) (sphereS2HemispherePlus u), 0)) =
              (fun u : Euc 2 => (A₁.belt i).extMap (sphereReflectTo (s_S i) (sphereS2HemispherePlus u), 0)) := by
            funext u
            exact shiftFrame_zero_extMap_zero_A7 (A₁.belt i)
              (by linarith [A₁.hcS_pos i]) (by rw [norm_zero, zero_add]; linarith [A₁.hcS_le i]) _
          rw [hEq]; exact hS_trans i
        | inr j => exact hT_trans j
      sph_framing_lf := A₁.rescaleToTubes_A7_sph_framing_lf
      dual_framing_lf := locallyFinite_sum.mpr ⟨hS_lf, hT_lf⟩ }
  refine ⟨A₁', G, fun idx w v => ?_⟩
  cases idx with
  | inl i => exact hS_bij i w v
  | inr j => exact hT_bij j w v

/-- **W2-A7 Closure (`step3FingerMoveProducer_A7`)**:
Unconditionally proves `Poincare4DModern.Outer.Step3FingerMoveProducer_A7`. -/
theorem step3FingerMoveProducer_A7 : Step3FingerMoveProducer_A7 := by
  intro P _ _ _ _ _ _ U hU D eU δ_in S pkg hδ_small L₀ hL₀_track
  let : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  let : IsManifold (𝓘(ℝ, Euc4)) ∞ (BKKPR20MiddleLevel5D S) :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
  dsimp only
  intro orient A
  obtain ⟨A', G, _⟩ := exists_step3_fingerMoveProducer_regular_A7 S pkg hδ_small L₀ hL₀_track orient A
  exact ⟨A', ⟨G⟩⟩

#print axioms exists_controlled_loop_filling_compl_belt_and_att_A7
#print axioms exists_step3_fingerMoveProducer_regular_A7
#print axioms step3FingerMoveProducer_A7

end AttDualsMain

end Poincare4DModern.Outer
