import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A7_BeltDuals5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_OuterCollarsAndDualsBuild5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_FingerMoveDualsPart2_5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Steps345_EndToEndProduct5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Step 3 — Closing `Step3FingerMoveProducer_A7` (Attaching Duals + Regularity Certificate)

Consumes the compiled belt-dual finger-move theorem `exists_belt_duals_by_finger_moves_A7`
(`Outer/BKKPR20_Step3_A7_BeltDuals5D.lean:421`) and builds the complementary attaching-sphere
geometric duals `T_dual` via:
1. Proper radial rescaling `r₂ : M_mid → HalfLine` (`exists_rescaled_middleLevel_both_halfComplement_loop_filling_5d`)
   providing uniform `r₂`-control on `A₁.belt`, `A₁.att`, `S_dual`, and upper half-complement
   loop filling in `M_mid \ A₁.att_all`.
2. Controlled loop filling in the joint complement `M_mid \ (A₁.att_all ∪ A₁.belt_all)` by
   smoothing, transverse perturbation against `A₁.belt`, and meridional capping along `S_dual`.
3. Independent interior-disjoint Whitney discs in `M_mid \ (A₁.att_all ∪ A₁.belt_all)` for a
   `DualCollarSystem_A7` on `(A₁'.att, S')` avoiding `A₁'.belt_all`, fed into
   `exists_dual_spheres_from_clean_whitney_discs_A7` to produce regular attaching duals `T_dual`.

Exports BOTH:
- `exists_step3_fingerMoveProducer_regular_Swarm`: updated `A'` and `G : Step3GeometricDualPackage_A7`
  with full bijective framed derivative on every `G.dual i` (for the Step 3 smooth neck family), and
- `step3FingerMoveProducer_Swarm : Step3FingerMoveProducer_A7`.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal ContinuousMap ContDiff Manifold BigOperators RealInnerProductSpace

namespace Poincare4DModern.Outer

/-! ## Section 1: Continuous Pasting & Boundary-Homotopy Gluing Helpers -/

section PastingHelpers

private lemma continuous_of_closed_fin_cover_swarm
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {m : ℕ}
    {A_out : Set X} {A_k : Fin m → Set X}
    (hA_out : IsClosed A_out) (hA_k : ∀ k, IsClosed (A_k k))
    (hcov : ∀ x : X, x ∈ A_out ∨ ∃ k : Fin m, x ∈ A_k k)
    {f g_out : X → Y} {g_k : Fin m → X → Y}
    (hg_out : Continuous g_out) (hg_k : ∀ k, ContinuousOn (g_k k) (A_k k))
    (hf_out : ∀ x ∈ A_out, f x = g_out x)
    (hf_k : ∀ k, ∀ x ∈ A_k k, f x = g_k k x) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro C hC
  have hEq : f ⁻¹' C = (A_out ∩ g_out ⁻¹' C) ∪ ⋃ k : Fin m, (A_k k ∩ g_k k ⁻¹' C) := by
    ext x
    simp only [mem_preimage, mem_union, mem_inter_iff, mem_iUnion]
    constructor
    · intro hx
      rcases hcov x with hout | ⟨k, hk⟩
      · left; exact ⟨hout, by rwa [← hf_out x hout]⟩
      · right; exact ⟨k, hk, by rwa [← hf_k k x hk]⟩
    · rintro (⟨hout, hgx⟩ | ⟨k, hk, hgx⟩)
      · rwa [hf_out x hout]
      · rwa [hf_k k x hk]
  rw [hEq]
  exact (hA_out.inter (hC.preimage hg_out)).union
    (isClosed_iUnion_of_finite fun k => (hg_k k).preimage_isClosed_of_isClosed (hA_k k) hC)

set_option maxHeartbeats 600000 in
private theorem paste_disc_meridional_caps_swarm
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
    rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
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
    continuous_of_closed_fin_cover_swarm hA_out_cl hA_k_cl hcov D.continuous hg_k_cont hD'_on_out hD'_on_Ak
  refine ⟨⟨D'fun, hD'_cont⟩, ?_, ?_, ?_⟩
  · intro z
    exact hD'_on_out (boundaryS1ToD2 z) fun k hbk => by
      have hlt : ‖(z : Euc 2)‖ < 1 := mem_ball_zero_iff.mp (hB_in_open k (Metric.ball_subset_closedBall hbk))
      linarith [norm_eq_one_of_boundaryS1 z]
  · intro x hx; exact hD'_on_out x hx
  · intro k x hxk; change D'fun x ∈ Set.range (H k); rw [hD'_on_Ak k x hxk]; exact ⟨rescalePt k x, rfl⟩

private theorem glue_disc_and_boundary_homotopy_swarm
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
      rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
      exact (continuous_subtype_val.const_smul (2 : ℝ)).continuousOn.congr fun w hw => by
        have h1 : ‖(w : Euc 2)‖ ≤ 1 / 2 := hw
        change (if h : ‖(w : Euc 2)‖ ≤ 1 / 2 then (2 : ℝ) • (w : Euc 2) else 0) = (2 : ℝ) • (w : Euc 2)
        rw [dite_eq_left h1])
  have h2_cont : ContinuousOn (fun w : ClosedD2 => H_hom (sRad w, uDir w)) A_out := by
    have hs_cont : Continuous sRad :=
      (continuous_const.max (continuous_const.min
        (continuous_const.sub (continuous_const.mul continuous_subtype_val.norm)))).subtype_mk _
    have hu_cont : ContinuousOn uDir A_out := by
      rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
      have hne : ∀ w ∈ A_out, ‖(w : Euc 2)‖ ≠ 0 := fun w hw => by
        have h1 : (1 / 2 : ℝ) ≤ ‖(w : Euc 2)‖ := hw; linarith
      refine ((continuous_subtype_val.norm.continuousOn.inv₀ hne).smul
        continuous_subtype_val.continuousOn).congr fun w hw => ?_
      have hwn : (w : Euc 2) ≠ 0 := norm_ne_zero_iff.mp (hne w hw)
      change (if h : (w : Euc 2) = 0 then z_ref.1 else ‖(w : Euc 2)‖⁻¹ • (w : Euc 2)) = ‖(w : Euc 2)‖⁻¹ • (w : Euc 2)
      rw [dite_eq_right hwn]
    exact H_hom.continuous.comp_continuousOn (hs_cont.continuousOn.prodMk hu_cont)
  have hD_on_in : ∀ w ∈ A_in, Dfun w = D_in (doubleIn w) := fun w hw => by
    have hw' : ‖(w : Euc 2)‖ ≤ 1 / 2 := hw
    dsimp only [Dfun]; rw [ite_eq_left hw']
  have hD_on_out : ∀ w ∈ A_out, Dfun w = H_hom (sRad w, uDir w) := fun w hw => by
    dsimp only [Dfun]
    by_cases hle : ‖(w : Euc 2)‖ ≤ 1 / 2
    · rw [ite_eq_left hle]
      have heq : ‖(w : Euc 2)‖ = 1 / 2 := le_antisymm hle hw
      have hwn : (w : Euc 2) ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hs1 : sRad w = 1 := Subtype.ext (by change max 0 (min 1 (2 - 2 * ‖(w : Euc 2)‖)) = 1; rw [heq]; norm_num)
      have hdbl : doubleIn w = boundaryS1ToD2 (uDir w) := Subtype.ext (by
        change (if h : ‖(w : Euc 2)‖ ≤ 1 / 2 then (2 : ℝ) • (w : Euc 2) else 0) =
          (if h : (w : Euc 2) = 0 then z_ref.1 else ‖(w : Euc 2)‖⁻¹ • (w : Euc 2))
        rw [dite_eq_left hle, dite_eq_right hwn, heq]; norm_num)
      rw [hs1, hH1, hdbl]
    · rw [ite_eq_right hle]
  have hD_cont : Continuous Dfun := by
    rw [continuous_iff_isClosed]; intro C hC
    have hEq : Dfun ⁻¹' C =
        (A_in ∩ (fun w => D_in (doubleIn w)) ⁻¹' C) ∪
        (A_out ∩ (fun w => H_hom (sRad w, uDir w)) ⁻¹' C) := by
      ext w; simp only [mem_preimage, mem_union, mem_inter_iff]; constructor
      · intro hw
        rcases le_total ‖(w : Euc 2)‖ (1 / 2 : ℝ) with h | h
        · left; exact ⟨h, by rwa [← hD_on_in w h]⟩
        · right; exact ⟨h, by rwa [← hD_on_out w h]⟩
      · rintro (⟨h, hc⟩ | ⟨h, hc⟩)
        · rwa [hD_on_in w h]
        · rwa [hD_on_out w h]
    rw [hEq]
    exact (h1_cont.preimage_isClosed_of_isClosed (isClosed_le continuous_subtype_val.norm continuous_const) hC).union
      (h2_cont.preimage_isClosed_of_isClosed (isClosed_le continuous_const continuous_subtype_val.norm) hC)
  refine ⟨⟨Dfun, hD_cont⟩, ?_, ?_⟩
  · intro z
    have hnorm : ‖(boundaryS1ToD2 z : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 z
    have hne : (boundaryS1ToD2 z : Euc 2) ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hgt : ¬ (‖(boundaryS1ToD2 z : Euc 2)‖ ≤ 1 / 2) := by linarith
    change Dfun (boundaryS1ToD2 z) = γ z
    dsimp only [Dfun]; rw [ite_eq_right hgt]
    have hs0 : sRad (boundaryS1ToD2 z) = 0 := Subtype.ext (by
      change max 0 (min 1 (2 - 2 * ‖(boundaryS1ToD2 z : Euc 2)‖)) = 0; rw [hnorm]; norm_num)
    have hu : uDir (boundaryS1ToD2 z) = z := Subtype.ext (by
      change (if h : (boundaryS1ToD2 z : Euc 2) = 0 then z_ref.1 else ‖(boundaryS1ToD2 z : Euc 2)‖⁻¹ • (boundaryS1ToD2 z : Euc 2)) = z.1
      rw [dite_eq_right hne, hnorm, inv_one, one_smul]; rfl)
    rw [hs0, hu, hH0]
  · intro w
    change Dfun w ∈ Set.range D_in ∨ Dfun w ∈ Set.range H_hom
    dsimp only [Dfun]; split_ifs
    · exact Or.inl ⟨doubleIn w, rfl⟩
    · exact Or.inr ⟨(sRad w, uDir w), rfl⟩

end PastingHelpers

/-! ## Section 2: Joint-Complement Controlled Loop Filling (`M_mid \ (att_all ∪ belt_all)`) -/

section JointComplementLoopFilling

set_option maxHeartbeats 1200000 in
/-- Given controlled loop filling in `M \ K_att` and locally finite framed geometric duals
`S_dual` for pairwise-disjoint embedded belt spheres `belt` avoiding `K_att`, produces
controlled loop filling in `M \ (K_att ∪ ⋃ i, range (belt i).core)` with uniform constant
`r₂`-deviation `≤ 4`. -/
theorem exists_controlled_loop_filling_compl_both_Swarm
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r₂ : M → HalfLine} (hr₂ : Continuous r₂)
    {ι κ : Type}
    (belt : ι → AnnularCInfFramedSphere M ∅)
    (att : κ → AnnularCInfFramedSphere M ∅)
    (hbelt_inj : ∀ i, Function.Injective (belt i).core)
    (hbelt_bij : ∀ i (w : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((belt i).framing (w, v)) ∘ annularSphereLocalFramedMap4D (belt i) w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))))
    (hatt_inj : ∀ j, Function.Injective (att j).core)
    (hbelt_disj : Pairwise (Disjoint on fun i => Set.range (belt i).core))
    (hatt_disj : Pairwise (Disjoint on fun j => Set.range (att j).core))
    (hbelt_lf : LocallyFinite (fun i => Set.range (belt i).core))
    (hatt_lf : LocallyFinite (fun j => Set.range (att j).core))
    (hba_fin : ∀ i j, (Set.range (belt i).core ∩ Set.range (att j).core).Finite)
    (S_dual : ι → AnnularCInfFramedSphere M ∅)
    (s_S pole_S : ι → SphereS2)
    (hS_hit : ∀ i, (belt i).core (s_S i) = (S_dual i).core (pole_S i))
    (hS_avoid : ∀ i, (belt i).core (s_S i) ∉
      (⋃ i' ∈ ({i' : ι | i' ≠ i} : Set ι), Set.range (belt i').core) ∪
      (⋃ j : κ, Set.range (att j).core))
    (hS_uniq : ∀ i (u : SphereS2),
      (S_dual i).core u ∈ (⋃ i', Set.range (belt i').core) ∪ (⋃ j, Set.range (att j).core) →
        u = pole_S i)
    (hS_trans : ∀ i, IsManifoldTransverseAt 4
      (fun u : Euc 2 => (belt i).extMap (sphereReflectTo (s_S i) (sphereS2HemispherePlus u), 0))
      (fun v : Euc 2 => (S_dual i).extMap (sphereReflectTo (pole_S i) (sphereS2HemispherePlus v), 0)) 0 0)
    (hbelt_small : ∀ i, HasControlDiameter r₂ (ControlRadius.const 1 (by norm_num))
      (Set.range (belt i).framing))
    (hS_small : ∀ i, HasControlDiameter r₂ (ControlRadius.const 1 (by norm_num))
      (Set.range (S_dual i).framing))
    (hfill_att : ∀ γ : C(BoundaryS1, M),
      (∀ z : BoundaryS1, γ z ∉ ⋃ j : κ, Set.range (att j).core) →
      ∃ G : C(ClosedD2, M),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        (∀ u : ClosedD2, G u ∉ ⋃ j : κ, Set.range (att j).core) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1, dist (r₂ (G u)) (r₂ (γ z)) < 1) :
    ∀ γ : C(BoundaryS1, M),
      (∀ z : BoundaryS1, γ z ∉ (⋃ j : κ, Set.range (att j).core) ∪ (⋃ i : ι, Set.range (belt i).core)) →
      ∃ G : C(ClosedD2, M),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        (∀ u : ClosedD2, G u ∉ (⋃ j : κ, Set.range (att j).core) ∪ (⋃ i : ι, Set.range (belt i).core)) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1, dist (r₂ (G u)) (r₂ (γ z)) ≤ 4 := by
  classical
  let : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let δ1 : ControlRadius := ControlRadius.const 1 (by norm_num)
  let K_att : Set M := ⋃ j : κ, Set.range (att j).core
  let K_belt : Set M := ⋃ i : ι, Set.range (belt i).core
  let K_all : Set M := K_att ∪ K_belt
  have hKatt_cl : IsClosed K_att :=
    hatt_lf.isClosed_iUnion fun j => (isCompact_range (att j).core.continuous).isClosed
  have hKbelt_cl : IsClosed K_belt :=
    hbelt_lf.isClosed_iUnion fun i => (isCompact_range (belt i).core.continuous).isClosed
  have hKall_cl : IsClosed K_all := hKatt_cl.union hKbelt_cl
  let sphAll : ι ⊕ κ → SphereS2 → M := Sum.elim (fun i => (belt i).core) (fun j => (att j).core)
  have hsphAll_cont : ∀ a, Continuous (sphAll a) := fun a => by
    cases a with
    | inl i => exact (belt i).core.continuous
    | inr j => exact (att j).core.continuous
  have hsphAll_inj : ∀ a, Function.Injective (sphAll a) := fun a => by
    cases a with
    | inl i => exact hbelt_inj i
    | inr j => exact hatt_inj j
  have hsphAll_lf : LocallyFinite (fun a => Set.range (sphAll a)) :=
    locallyFinite_sum.mpr ⟨hbelt_lf, hatt_lf⟩
  have hsphAll_inter_fin : ∀ a₁ a₂, a₁ ≠ a₂ → (Set.range (sphAll a₁) ∩ Set.range (sphAll a₂)).Finite := by
    intro a₁ a₂ hne
    cases a₁ with
    | inl i₁ =>
      cases a₂ with
      | inl i₂ =>
        have hi : i₁ ≠ i₂ := fun h => hne (congrArg Sum.inl h)
        change (Set.range (belt i₁).core ∩ Set.range (belt i₂).core).Finite
        rw [Set.disjoint_iff_inter_eq_empty.mp (hbelt_disj hi)]; exact Set.finite_empty
      | inr j₂ => exact hba_fin i₁ j₂
    | inr j₁ =>
      cases a₂ with
      | inl i₂ => rw [Set.inter_comm]; exact hba_fin i₂ j₁
      | inr j₂ =>
        have hj : j₁ ≠ j₂ := fun h => hne (congrArg Sum.inr h)
        change (Set.range (att j₁).core ∩ Set.range (att j₂).core).Finite
        rw [Set.disjoint_iff_inter_eq_empty.mp (hatt_disj hj)]; exact Set.finite_empty
  -- Build a transverse chart `T_i` for each belt sphere `i` once and for all.
  let ObsOther (i : ι) : Set M :=
    (⋃ i' ∈ ({i' : ι | i' ≠ i} : Set ι), Set.range (belt i').core) ∪ K_att
  have hObsOther_cl : ∀ i : ι, IsClosed (ObsOther i) := fun i => by
    have hlf_o : LocallyFinite (fun i' : {i' : ι // i' ≠ i} => Set.range (belt i'.1).core) :=
      hbelt_lf.comp_injective Subtype.val_injective
    have hEq : (⋃ i' ∈ ({i' : ι | i' ≠ i} : Set ι), Set.range (belt i').core) =
        ⋃ i' : {i' : ι // i' ≠ i}, Set.range (belt i'.1).core := by
      ext y; simp
    dsimp only [ObsOther]; rw [hEq]
    exact (hlf_o.isClosed_iUnion fun i' => (isCompact_range (belt i'.1).core.continuous).isClosed).union hKatt_cl
  have hObsOther_union : ∀ i : ι, ObsOther i ∪ Set.range (belt i).core = K_all := fun i => by
    ext y; simp only [ObsOther, K_all, K_belt, K_att, mem_union, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ((⟨i', _, hi'⟩ | ha) | hi)
      · exact Or.inr ⟨i', hi'⟩
      · exact Or.inl ha
      · exact Or.inr ⟨i, hi⟩
    · rintro (ha | ⟨i', hi'⟩)
      · exact Or.inl (Or.inr ha)
      · by_cases h : i' = i
        · exact Or.inr (h ▸ hi')
        · exact Or.inl (Or.inl ⟨i', h, hi'⟩)
  have hObsOther_sum_eq : ∀ i : ι, ObsOther i =
      (⋃ a ∈ ({a : ι ⊕ κ | a ≠ Sum.inl i} : Set (ι ⊕ κ)), Set.range (sphAll a)) ∪
      ⋃ k : Empty, Empty.elim k := fun i => by
    ext y; simp only [ObsOther, K_att, sphAll, mem_union, mem_iUnion, mem_ofPred_eq, IsEmpty.exists_iff, or_false]
    constructor
    · rintro (⟨i', hi', hy⟩ | ⟨j, hy⟩)
      · exact ⟨Sum.inl i', fun h => hi' (Sum.inl.inj h), hy⟩
      · exact ⟨Sum.inr j, Sum.inr_ne_inl, hy⟩
    · rintro ⟨a, ha, hy⟩
      cases a with
      | inl i' => exact Or.inl ⟨i', fun h => ha (congrArg Sum.inl h), hy⟩
      | inr j => exact Or.inr ⟨j, hy⟩
  have hT_ex (i : ι) :=
    exists_transverseChart_and_meridian_4d hr₂ δ1 (belt i) (S_dual i) (hbelt_inj i)
      (s_S i) (pole_S i) (hS_hit i) (hObsOther_cl i) (hS_avoid i) (hS_trans i)
  choose T_ch latR hlatR hT_excl hT_mer using hT_ex
  -- Now fill an arbitrary loop `γ` in `M \ K_all`!
  intro γ hγ_avoid
  obtain ⟨D₀, hD₀_bdy, hD₀_noAtt, hD₀_near⟩ := hfill_att γ (fun z hz => hγ_avoid z (Or.inl hz))
  let W₁ : Set M := {x : M | ∃ z : BoundaryS1, dist (r₂ x) (r₂ (γ z)) < 1} ∩ K_attᶜ
  have hW₁_open : IsOpen W₁ := by
    have hEq : {x : M | ∃ z : BoundaryS1, dist (r₂ x) (r₂ (γ z)) < 1} =
        ⋃ z : BoundaryS1, {x : M | dist (r₂ x) (r₂ (γ z)) < 1} := by ext x; simp
    exact (hEq ▸ isOpen_iUnion fun z => isOpen_lt (hr₂.dist continuous_const) continuous_const).inter
      hKatt_cl.isOpen_compl
  obtain ⟨ε_hom, hεhom_pos, hHom_of_close⟩ :=
    exists_close_loop_homotopy_manifold hr₂ (δ := δ1) hKall_cl.isOpen_compl γ hγ_avoid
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
  have hD₀ext_W : D₀_ext '' Metric.closedBall (0 : Euc 2) 1 ⊆ W₁ := by
    rintro _ ⟨x, _, rfl⟩; exact ⟨hD₀_near (retr x), hD₀_noAtt (retr x)⟩
  obtain ⟨ε_bdy, hεbdy_pos, hεbdy⟩ := lebesgue_number_lemma_of_metric (isCompact_range γ.continuous)
    (fun _ : Unit => hKall_cl.isOpen_compl)
    (fun _ ⟨z, hz⟩ => mem_iUnion.mpr ⟨(), hz ▸ hγ_avoid z⟩)
  let ε_sm : ℝ := min (ε_hom / 2) (ε_bdy / 2)
  have hεsm_pos : 0 < ε_sm := lt_min (half_pos hεhom_pos) (half_pos hεbdy_pos)
  obtain ⟨D_sm, V, hV_open, hCB_V, _, hDsm_cont, hDsm_sm, _, hDsm_W, hDsm_close⟩ :=
    exists_rel_smooth_approx_manifold (k := 2) (n := 4) hD₀ext_cont (isCompact_closedBall (0 : Euc 2) 1)
      hW₁_open hD₀ext_W isClosed_empty isOpen_empty Subset.rfl (fun _ h => False.elim h) hεsm_pos
  have hDsm_bdy_dist : ∀ z : BoundaryS1, dist (D_sm z.1) (γ z) < ε_sm := fun z => by
    have hz1 : (z : Euc 2) ∈ Metric.closedBall (0 : Euc 2) 1 :=
      mem_closedBall_zero_iff.mpr (le_of_eq (norm_eq_one_of_boundaryS1 z))
    have heq : D₀_ext z.1 = γ z := by change D₀ (retr z.1) = γ z; rw [hretr_id z.1 hz1]; exact hD₀_bdy z
    rw [← heq]; exact hDsm_close z.1 hz1
  have hDsm_bdy_avoid : ∀ z : BoundaryS1, D_sm z.1 ∈ K_allᶜ := fun z => by
    obtain ⟨_, hball⟩ := hεbdy (γ z) ⟨z, rfl⟩
    exact hball (lt_of_lt_of_le (hDsm_bdy_dist z) ((min_le_right _ _).trans (by linarith)))
  obtain ⟨δ_an, hδan_pos, hδan⟩ := lebesgue_number_lemma_of_metric (isCompact_sphere (0 : Euc 2) 1)
    (fun _ : Unit => hKall_cl.isOpen_compl.preimage hDsm_cont)
    (fun x hx => mem_iUnion.mpr ⟨(), hDsm_bdy_avoid ⟨x, hx⟩⟩)
  let r_in : ℝ := max (3 / 4) (1 - δ_an / 2)
  have hrin_lt1 : r_in < 1 := max_lt (by norm_num) (by linarith)
  let A_ring : Set (Euc 2) := {x : Euc 2 | r_in ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  have hAring_cpt : IsCompact A_ring :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hx => mem_closedBall_zero_iff.mpr hx.2)
  have hDsm_ring : D_sm '' A_ring ⊆ K_allᶜ := by
    rintro _ ⟨x, ⟨hxlo, hxhi⟩, rfl⟩
    have hx_ne : x ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hxlo; linarith [le_max_left (3 / 4 : ℝ) (1 - δ_an / 2)]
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
  let r₂r : ℝ := (r_in + 2) / 3
  have hr1_lt_r2 : r₁ < r₂r := by dsimp only [r₁, r₂r]; linarith
  have hr2_lt1 : r₂r < 1 := by dsimp only [r₂r]; linarith
  have hV_r2 : Metric.closedBall (0 : Euc 2) r₂r ⊆ V := (Metric.closedBall_subset_closedBall hr2_lt1.le).trans hCB_V
  obtain ⟨ε_open, hεopen_pos, hεopen⟩ := lebesgue_number_lemma_of_metric hDsm_cpt
    (fun _ : Unit => hW₁_open.inter hVcov_open)
    (fun y hy => mem_iUnion.mpr ⟨(), ⟨by rcases hy with ⟨x, hx, rfl⟩; exact hDsm_W x hx, hFcov_sub hy⟩⟩)
  obtain ⟨ε_ring, hεring_pos, hεring⟩ := lebesgue_number_lemma_of_metric (hAring_cpt.image hDsm_cont)
    (fun _ : Unit => hKall_cl.isOpen_compl) (fun y hy => mem_iUnion.mpr ⟨(), hDsm_ring hy⟩)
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
        ⟨fun h0 => by
          dsimp only at h0
          have h1 := mem_sphere_zero_iff_norm.mp (sphereS2HemispherePlus_mem_sphere u)
          rw [h0, norm_zero] at h1; norm_num at h1, trivial⟩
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
        ⟨fun h0 => by
          dsimp only at h0
          unfold sphereS2HemisphereMinusOriented at h0
          have h1 := mem_sphere_zero_iff_norm.mp (sphereS2HemisphereMinus_mem_sphere (WithLp.toLp 2 ![u 0, -u 1]))
          rw [h0, norm_zero] at h1; norm_num at h1, trivial⟩
  obtain ⟨D_tr, hDtr_sm, hDtr_fix, hDtr_close, hDtr_trans, _, _⟩ :=
    exists_rel_transverse_smooth_pert_2_4 hr1_lt_r2 hV_open hV_r2 hDsm_sm hsurf_sm
      (P_pts := ∅) Set.finite_empty
      (C := 0) (K_c := Fin.elim0) (curve := Fin.elim0) (fun c => Fin.elim0 c) (fun c => Fin.elim0 c) hεpert_pos
  have hDtr_W : ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, D_tr x ∈ W₁ ∩ V_cov := fun x hx => by
    obtain ⟨_, hball⟩ := hεopen (D_sm x) ⟨x, hx, rfl⟩
    exact hball (lt_of_lt_of_le (hDtr_close x) (min_le_left _ _))
  have hDtr_ring : ∀ x ∈ A_ring, D_tr x ∈ K_allᶜ := fun x hx => by
    obtain ⟨_, hball⟩ := hεring (D_sm x) ⟨x, hx, rfl⟩
    exact hball (lt_of_lt_of_le (hDtr_close x) (min_le_right _ _))
  have hDtr_bdy_eq : ∀ z : BoundaryS1, D_tr z.1 = D_sm z.1 := fun z =>
    hDtr_fix z.1 fun hb => by
      have hlt : ‖(z : Euc 2)‖ < r₂r := by simpa [Metric.mem_ball, dist_zero_right] using hb
      linarith [norm_eq_one_of_boundaryS1 z]
  have hX_sub_r1 : ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, D_tr x ∈ K_belt →
      x ∈ Metric.ball (0 : Euc 2) r₁ := fun x hx hhit => by
    rw [Metric.mem_ball, dist_zero_right]; by_contra hge; push Not at hge
    exact hDtr_ring x ⟨by dsimp only [r₁] at hge; linarith, mem_closedBall_zero_iff.mp hx⟩ (Or.inr hhit)
  have hX_fin : {x : Euc 2 | x ∈ Metric.closedBall (0 : Euc 2) 1 ∧ D_tr x ∈ K_belt}.Finite := by
    have hsub : {x : Euc 2 | x ∈ Metric.closedBall (0 : Euc 2) 1 ∧ D_tr x ∈ K_belt} ⊆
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
  have hx_hit_mem : ∀ k : Fin m, x_hit k ∈ Metric.closedBall (0 : Euc 2) 1 ∧ D_tr (x_hit k) ∈ K_belt :=
    fun k => hX_fin.mem_toFinset.mp (eX k).2
  have hx_hit_ball : ∀ k : Fin m, x_hit k ∈ Metric.ball (0 : Euc 2) r₁ :=
    fun k => hX_sub_r1 (x_hit k) (hx_hit_mem k).1 (hx_hit_mem k).2
  have hhit_data : ∀ k : Fin m, ∃ (i : ι) (s₀ : SphereS2),
      D_tr (x_hit k) = (belt i).core s₀ ∧ (belt i).core s₀ ∉ ObsOther i := fun k => by
    rcases mem_iUnion.mp (hx_hit_mem k).2 with ⟨i, s₀, hs₀⟩
    refine ⟨i, s₀, hs₀.symm, ?_⟩
    rintro (hother | hatt)
    · rcases mem_iUnion₂.mp hother with ⟨i', hi'i, s₁, hs₁⟩
      exact Set.disjoint_left.mp (hbelt_disj hi'i) ⟨s₁, hs₁⟩ ⟨s₀, rfl⟩
    · exact (hDtr_W (x_hit k) (hx_hit_mem k).1).1.2 (hs₀ ▸ hatt)
  choose hit_i hit_s hhit_eq hhit_notOther using hhit_data
  have hnbhd_each : ∀ k : Fin m, ∃ W_k : Set M, IsOpen W_k ∧ D_tr (x_hit k) ∈ W_k ∧
      ∀ γ_loc : C(BoundaryS1, M),
        (∀ z : BoundaryS1, γ_loc z ∈ W_k) → (∀ z : BoundaryS1, γ_loc z ∉ K_all) →
        ∃ H : C(ClosedD2, M),
          (∀ z : BoundaryS1, H (boundaryS1ToD2 z) = γ_loc z) ∧
          Set.range H ⊆ Set.range (belt (hit_i k)).framing ∪ (T_ch (hit_i k)).chart.imgBall ∪
            Set.range (S_dual (hit_i k)).core ∧
          Disjoint (Set.range H) K_all := fun k => by
    let i := hit_i k
    obtain ⟨α, hα0, hα1, hα_avoid⟩ :=
      exists_path_to_dual_on_sphereS2_4d sphAll hsphAll_cont hsphAll_inj hsphAll_lf hsphAll_inter_fin
        (Empty.elim : Empty → Set M) (fun e => e.elim) (locallyFinite_of_finite _) (Sum.inl i)
        (fun e => e.elim)
        (by rw [← hObsOther_sum_eq i]; exact hhit_notOther k)
        (by rw [← hObsOther_sum_eq i]; exact hS_avoid i)
    have hα_avoid' : ∀ t : unitInterval, (belt i).core (α t) ∉ ObsOther i := fun t => by
      rw [hObsOther_sum_eq i]; exact hα_avoid t
    have hchart_excl' : (ObsOther i ∪ Set.range (belt i).core) ∩
        ((T_ch i).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 1) ⊆
        (T_ch i).chart.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 1) := by
      rw [Set.union_comm]; exact hT_excl i
    have huniq' : ∀ x : SphereS2, (S_dual i).core x ∈ (ObsOther i ∪ Set.range (belt i).core) → x = pole_S i := by
      intro x hx; rw [hObsOther_union i] at hx
      exact hS_uniq i x (by rcases hx with h | h; exact Or.inr h; exact Or.inl h)
    obtain ⟨W_k, hWk_open, hWk_mem, hWk_cap⟩ :=
      exists_meridional_cap_for_annularSphere_crossing (belt i) (S_dual i) (hbelt_inj i) (hbelt_bij i)
        (hObsOther_cl i) (hit_s k) (s_S i) (pole_S i) (hS_hit i) (T_ch i)
        hchart_excl' huniq' (hlatR i) 0 (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num) (hT_mer i) α hα0 hα1 hα_avoid'
    refine ⟨W_k, hWk_open, (hhit_eq k).symm ▸ hWk_mem, fun γ_loc hγW hγav => ?_⟩
    obtain ⟨H, hHb, hHran, hHdisj⟩ := hWk_cap γ_loc hγW (fun z hmem => hγav z (hObsOther_union i ▸ hmem))
    exact ⟨H, hHb, hHran, hObsOther_union i ▸ hHdisj⟩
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
      Disjoint (Set.range H) K_all := fun k => by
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
    rcases hmem with hatt | hbelt
    · exact (hDtr_W (ptFn z).1 (ptFn z).2).1.2 hatt
    · have hxmem : (ptFn z).1 ∈ Xfin := hX_fin.mem_toFinset.mpr ⟨(ptFn z).2, hbelt⟩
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
  choose H_k hHk_bdy hHk_ran hHk_disj using hcap_each
  obtain ⟨D_cap, hDcap_bdy, hDcap_out, hDcap_in⟩ :=
    paste_disc_meridional_caps_swarm D_tr_disc x_hit ρ_k hρk_pos hB_in_open hB_pw H_k hHk_bdy
  let γ_tr : C(BoundaryS1, M) := ⟨fun z => D_cap (boundaryS1ToD2 z), D_cap.continuous.comp continuous_boundaryS1ToD2⟩
  have hγtr_close : ∀ z : BoundaryS1, dist (γ_tr z) (γ z) < ε_hom := fun z => by
    change dist (D_cap (boundaryS1ToD2 z)) (γ z) < ε_hom
    rw [hDcap_bdy z]; change dist (D_tr z.1) (γ z) < ε_hom; rw [hDtr_bdy_eq z]
    exact lt_of_lt_of_le (hDsm_bdy_dist z) ((min_le_left _ _).trans (by linarith))
  obtain ⟨H_hom, hH0, hH1, hH_avoid, hH_near⟩ := hHom_of_close γ_tr hγtr_close
  obtain ⟨D_final, hDfin_bdy, hDfin_cases⟩ := glue_disc_and_boundary_homotopy_swarm D_cap γ H_hom hH0 hH1
  have hDcap_avoid : ∀ w : ClosedD2, D_cap w ∉ K_all := fun w hmem => by
    by_cases hex : ∃ k : Fin m, (w : Euc 2) ∈ Metric.ball (x_hit k) (ρ_k k)
    · rcases hex with ⟨k, hwk⟩
      exact Set.disjoint_left.mp (hHk_disj k) (hDcap_in k w (Metric.ball_subset_closedBall hwk)) hmem
    · push Not at hex; rw [hDcap_out w hex] at hmem
      rcases hmem with hatt | hbelt
      · exact (hDtr_W w.1 w.2).1.2 hatt
      · have hwX : (w : Euc 2) ∈ Xfin := hX_fin.mem_toFinset.mpr ⟨w.2, hbelt⟩
        let k : Fin m := eX.symm ⟨(w : Euc 2), hwX⟩
        exact hex k ((congrArg Subtype.val (eX.apply_symm_apply ⟨(w : Euc 2), hwX⟩)) ▸ Metric.mem_ball_self (hρk_pos k))
  refine ⟨D_final, hDfin_bdy, ?_, ?_⟩
  · intro w
    rcases hDfin_cases w with ⟨u, hu⟩ | ⟨⟨s, z⟩, hsz⟩
    · rw [← hu]; exact hDcap_avoid u
    · rw [← hsz]; exact hH_avoid s z
  · intro w
    rcases hDfin_cases w with ⟨u, hu⟩ | ⟨⟨s, z⟩, hsz⟩
    · rw [← hu]
      by_cases hex : ∃ k : Fin m, (u : Euc 2) ∈ Metric.ball (x_hit k) (ρ_k k)
      · rcases hex with ⟨k, huk⟩
        let y := D_cap u; let i := hit_i k; let q_k := D_tr (x_hit k); let p_dual := (belt i).core (s_S i)
        obtain ⟨z, hz⟩ := (hDtr_W (x_hit k) (hx_hit_mem k).1).1.1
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
        rcases hHk_ran k (hDcap_in k u (Metric.ball_subset_closedBall huk)) with (hyS | hyC) | hyD
        · have h1 : dist (r₂ y) (r₂ q_k) < 1 := hbelt_small i y hyS q_k hqk_fr
          exact ⟨z, (dist_triangle (r₂ y) (r₂ q_k) (r₂ (γ z))).trans (by linarith)⟩
        · have h1 : dist (r₂ y) (r₂ p_dual) < 1 := (T_ch i).imgBall_small y hyC p_dual hpd_chart
          have h2 : dist (r₂ p_dual) (r₂ q_k) < 1 := hbelt_small i p_dual hpd_fr q_k hqk_fr
          exact ⟨z, (dist_triangle (r₂ y) (r₂ p_dual) (r₂ (γ z))).trans
            (by linarith [dist_triangle (r₂ p_dual) (r₂ q_k) (r₂ (γ z))])⟩
        · have h1 : dist (r₂ y) (r₂ p_dual) < 1 := hS_small i y ((S_dual i).range_core_subset hyD) p_dual hpd_dual
          have h2 : dist (r₂ p_dual) (r₂ q_k) < 1 := hbelt_small i p_dual hpd_fr q_k hqk_fr
          exact ⟨z, (dist_triangle (r₂ y) (r₂ p_dual) (r₂ (γ z))).trans
            (by linarith [dist_triangle (r₂ p_dual) (r₂ q_k) (r₂ (γ z))])⟩
      · push Not at hex; rw [hDcap_out u hex]
        obtain ⟨z, hz⟩ := (hDtr_W u.1 u.2).1.1
        exact ⟨z, by change dist (r₂ (D_tr u.1)) (r₂ (γ z)) ≤ 4; linarith⟩
    · rw [← hsz]
      obtain ⟨z₀, hz₀⟩ := hH_near s z
      exact ⟨z₀, by change dist (r₂ (H_hom (s, z))) (r₂ (γ z₀)) < 1 at hz₀; linarith⟩

end JointComplementLoopFilling

/-! ## Section 3: Attaching Duals & Full Regular Finger-Move Producer -/

section AttDualsMaster

set_option maxHeartbeats 1500000 in
/-- **Full Step 3 Regular Geometric-Dual Finger-Move Producer (`exists_step3_fingerMoveProducer_regular_Swarm`)**:
Produces updated Step 2 data `A'` together with a `Step3GeometricDualPackage_A7 A'.belt A'.att`
whose EVERY dual sphere (both belt duals and attaching duals) has bijective framed derivative
everywhere on `S² × D²` (as required by S3's aligned-partner smooth-neck construction). -/
theorem exists_step3_fingerMoveProducer_regular_Swarm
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
    ∀ (orient : SmoothOrientation4D M_mid) (A : BKKPR20Step2Data5D hU S.Wctrl orient),
    ∃ (A' : BKKPR20Step2Data5D hU S.Wctrl orient)
      (G : Step3GeometricDualPackage_A7 A'.belt A'.att),
      ∀ (i : A'.ι ⊕ A'.κ) (w : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((G.dual i).framing (w, v)) ∘ annularSphereLocalFramedMap4D (G.dual i) w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))) := by
  classical
  let M_mid := BKKPR20MiddleLevel5D S
  let : ChartedSpace Euc4 M_mid :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  let : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
  let : LocallyCompactSpace M_mid := ChartedSpace.locallyCompactSpace Euc4 M_mid
  let : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  dsimp only
  intro orient A
  -- Step 1: Obtain updated `A₁` and belt duals `S_dual` from A7 Module 11 (`exists_belt_duals_by_finger_moves_A7`).
  obtain ⟨A₁, S_dual, s_S, pole_S, C_belt_dual, hCb_nn, hS_hit, hS_avoid, hS_uniq, hS_trans,
      hS_lf, hS_bij, hS_diam⟩ :=
    exists_belt_duals_by_finger_moves_A7 hδ_small L₀ hL₀_track A
  -- Step 2: Rescale tubes to `A₁' := A₁.rescaleToTubes_A7` (preserves all cores, `R`, and `midBase_A7`).
  let A₁' := A₁.rescaleToTubes_A7
  have hbelt_core_eq : ∀ i, (A₁'.belt i).core = (A₁.belt i).core := fun i =>
    AnnularCInfFramedSphere.shiftFrame_zero_core_A7 (A₁.belt i)
      (by linarith [A₁.hcS_pos i]) (by rw [norm_zero, zero_add]; linarith [A₁.hcS_le i])
  have hatt_core_eq : ∀ j, (A₁'.att j).core = (A₁.att j).core := fun j =>
    AnnularCInfFramedSphere.shiftFrame_zero_core_A7 (A₁.att j)
      (by linarith [A₁.hcT_pos j]) (by rw [norm_zero, zero_add]; linarith [A₁.hcT_le j])
  have hbelt_ext0_eq : ∀ i (w : Euc 3), (A₁'.belt i).extMap (w, 0) = (A₁.belt i).extMap (w, 0) := fun i w => by
    change (A₁.belt i).extMap (w, 0 + (2 * A₁.cS i) • (0 : Euc 2)) = (A₁.belt i).extMap (w, 0)
    simp
  have hbelt_frame_inj : ∀ i, Function.Injective (A₁'.belt i).framing := A₁.rescaleToTubes_A7_belt_framing_inj
  have hatt_frame_inj : ∀ j, Function.Injective (A₁'.att j).framing := A₁.rescaleToTubes_A7_att_framing_inj
  have hbelt_frame_disj : Pairwise (Disjoint on fun i => Set.range (A₁'.belt i).framing) :=
    A₁.rescaleToTubes_A7_belt_framing_disj
  have hatt_frame_disj : Pairwise (Disjoint on fun j => Set.range (A₁'.att j).framing) :=
    A₁.rescaleToTubes_A7_att_framing_disj
  have hbelt_frame_lf : LocallyFinite (fun i => Set.range (A₁'.belt i).framing) :=
    (locallyFinite_sum.mp A₁.rescaleToTubes_A7_sph_framing_lf).1
  have hatt_frame_lf : LocallyFinite (fun j => Set.range (A₁'.att j).framing) :=
    (locallyFinite_sum.mp A₁.rescaleToTubes_A7_sph_framing_lf).2
  have hbelt_core_sub : ∀ i, Set.range (A₁'.belt i).core ⊆ Set.range (A₁'.belt i).framing := fun i => by
    rintro _ ⟨θ, rfl⟩; exact ⟨(θ, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  have hatt_core_sub : ∀ j, Set.range (A₁'.att j).core ⊆ Set.range (A₁'.att j).framing := fun j => by
    rintro _ ⟨θ, rfl⟩; exact ⟨(θ, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  have hbelt_disj : Pairwise (Disjoint on fun i => Set.range (A₁'.belt i).core) :=
    fun _ _ hne => (hbelt_frame_disj hne).mono (hbelt_core_sub _) (hbelt_core_sub _)
  have hatt_disj : Pairwise (Disjoint on fun j => Set.range (A₁'.att j).core) :=
    fun _ _ hne => (hatt_frame_disj hne).mono (hatt_core_sub _) (hatt_core_sub _)
  have hbelt_lf : LocallyFinite (fun i => Set.range (A₁'.belt i).core) := hbelt_frame_lf.subset hbelt_core_sub
  have hatt_lf : LocallyFinite (fun j => Set.range (A₁'.att j).core) := hatt_frame_lf.subset hatt_core_sub
  -- Half-radius belt framing (uniformly bounded in `midBase_A7`!).
  let beltHalf (i : A₁'.ι) : AnnularCInfFramedSphere M_mid ∅ :=
    (A₁'.belt i).shiftFrame 0 (1 / 2) (by norm_num) (by rw [norm_zero, zero_add]; norm_num)
  have hbeltHalf_core : ∀ i, (beltHalf i).core = (A₁'.belt i).core := fun i =>
    AnnularCInfFramedSphere.shiftFrame_zero_core_A7 (A₁'.belt i) (by norm_num) (by rw [norm_zero, zero_add]; norm_num)
  have hbeltHalf_ext0 : ∀ i (w : Euc 3), (beltHalf i).extMap (w, 0) = (A₁.belt i).extMap (w, 0) := fun i w => by
    change (A₁'.belt i).extMap (w, 0 + (1 / 2 : ℝ) • (0 : Euc 2)) = _
    simp [hbelt_ext0_eq]
  have hbeltHalf_bij : ∀ i (w : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((beltHalf i).framing (w, v)) ∘ annularSphereLocalFramedMap4D (beltHalf i) w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))) := fun i =>
    (A₁'.belt i).shiftFrame_bijective_fderiv (A₁'.hbelt_bij i) 0 (1 / 2) (by norm_num)
      (by rw [norm_zero, zero_add]; norm_num)
  -- Step 3: Build radial rescaling `r₂ : M_mid → HalfLine` via `exists_rescaled_middleLevel_both_halfComplement_loop_filling_5d`.
  let R_re := reindexRegular23Cobordism5D A₁'.R A₁'.eι A₁'.eκ
  let C_extra : ℝ := max (4 * (A₁'.ctrl.K : ℝ)) (2 * C_belt_dual) + 1
  let δ1 : ControlRadius := ControlRadius.const 1 (by norm_num)
  obtain ⟨r₂, hr₂_cont, hr₂_tend, _, hfill_att_raw, _, hr₂_pair⟩ :=
    exists_rescaled_middleLevel_both_halfComplement_loop_filling_5d S.Wctrl R_re A₁'.ctrl eU
      hδ_small L₀ hL₀_track C_extra δ1
  have hr₂_prop : IsProperMap r₂ := isProperMap_iff_tendsto_cocompact.2 ⟨hr₂_cont, hr₂_tend⟩
  have hchain_le_one : ∀ t : HalfLine,
      min (chainControlRadius δ1 4 (by omega) t) (chainControlRadius (step3CollarRadius δ1) 4 (by omega) t) ≤ 1 := fun t =>
    (min_le_left _ _).trans (chainControlRadius_le_self δ1 (by omega) t)
  have hr₂_lt_one_of_mid : ∀ x y : M_mid,
      |(A₁.midBase_A7 x).1 - (A₁.midBase_A7 y).1| ≤ C_extra → dist (r₂ x) (r₂ y) < 1 := fun x y hxy =>
    lt_of_lt_of_le (hr₂_pair x y hxy).1 (hchain_le_one (r₂ x))
  have hbeltHalf_small : ∀ i, HasControlDiameter r₂ δ1 (Set.range (beltHalf i).framing) := fun i => by
    rintro _ ⟨⟨θ₁, v₁⟩, rfl⟩ _ ⟨⟨θ₂, v₂⟩, rfl⟩
    let w₁ : ClosedD2 := ⟨0 + (1 / 2 : ℝ) • v₁.1, by
      rw [mem_closedBall_zero_iff, zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith [mem_closedBall_zero_iff.mp v₁.2]⟩
    let w₂ : ClosedD2 := ⟨0 + (1 / 2 : ℝ) • v₂.1, by
      rw [mem_closedBall_zero_iff, zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith [mem_closedBall_zero_iff.mp v₂.2]⟩
    have hw₁ : ‖w₁.1‖ ≤ 1 / 2 := by
      dsimp only [w₁]; rw [zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith [mem_closedBall_zero_iff.mp v₁.2]
    have hw₂ : ‖w₂.1‖ ≤ 1 / 2 := by
      dsimp only [w₂]; rw [zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith [mem_closedBall_zero_iff.mp v₂.2]
    have hEq₁ : (beltHalf i).framing (θ₁, v₁) = (A₁.rescaleToTubes_A7.belt i).framing (θ₁, w₁) := rfl
    have hEq₂ : (beltHalf i).framing (θ₂, v₂) = (A₁.rescaleToTubes_A7.belt i).framing (θ₂, w₂) := rfl
    have h1 := A₁.rescaleToTubes_A7_belt_half_midBase i θ₁ w₁ hw₁
    have h2 := A₁.rescaleToTubes_A7_belt_half_midBase i θ₂ w₂ hw₂
    rw [abs_le] at h1 h2
    refine hr₂_lt_one_of_mid _ _ ?_
    rw [hEq₁, hEq₂, abs_le]
    have hK : 4 * (A₁.ctrl.K : ℝ) ≤ C_extra := by
      dsimp only [C_extra, A₁', BKKPR20Step2Data5D.rescaleToTubes_A7]; linarith [le_max_left (4 * (A₁.ctrl.K : ℝ)) (2 * C_belt_dual)]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hK]
  have hS_small : ∀ i, HasControlDiameter r₂ δ1 (Set.range (S_dual i).framing) := fun i => by
    rintro x hx y hy
    have h1 : dist (A₁.midBase_A7 x) (A₁.midBase_A7 ((A₁.belt i).core (s_S i))) ≤ C_belt_dual := hS_diam i x hx
    have h2 : dist (A₁.midBase_A7 y) (A₁.midBase_A7 ((A₁.belt i).core (s_S i))) ≤ C_belt_dual := hS_diam i y hy
    have htri := dist_triangle (A₁.midBase_A7 x) (A₁.midBase_A7 ((A₁.belt i).core (s_S i))) (A₁.midBase_A7 y)
    rw [dist_comm (A₁.midBase_A7 ((A₁.belt i).core (s_S i))) (A₁.midBase_A7 y)] at htri
    rw [Subtype.dist_eq, Real.dist_eq] at htri
    refine hr₂_lt_one_of_mid x y (htri.trans ?_)
    have hC : 2 * C_belt_dual ≤ C_extra := by
      dsimp only [C_extra]; linarith [le_max_right (4 * (A₁'.ctrl.K : ℝ)) (2 * C_belt_dual)]
    linarith
  -- Convert `hfill_att_raw` to `hfill_att` against `A₁'.att`.
  have hfill_att : ∀ γ : C(BoundaryS1, M_mid),
      (∀ z : BoundaryS1, γ z ∉ ⋃ j : A₁'.κ, Set.range (A₁'.att j).core) →
      ∃ G : C(ClosedD2, M_mid),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        (∀ u : ClosedD2, G u ∉ ⋃ j : A₁'.κ, Set.range (A₁'.att j).core) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1, dist (r₂ (G u)) (r₂ (γ z)) < 1 := by
    intro γ hγ
    have havoid : ∀ (z : BoundaryS1) (j : Σ n, Fin (A₁'.c₃ n)) (θ : unitSphere 3),
        γ z ≠ R_re.hiTube j (θ, ⟨0, by simp⟩) := fun z j θ hEq => by
      apply hγ z
      refine mem_iUnion.mpr ⟨A₁'.eκ j, θ, ?_⟩
      have h1 : A₁'.R.hiTube (A₁'.eκ j) (θ, ⟨0, by simp⟩) = (A₁'.att (A₁'.eκ j)).core θ := by
        rw [A₁'.hhiTube_eq (A₁'.eκ j) θ ⟨0, by simp⟩]
        change (A₁'.att (A₁'.eκ j)).framing (θ, _) = (A₁'.att (A₁'.eκ j)).framing (θ, _)
        congr 1; exact Prod.ext rfl (Subtype.ext (smul_zero _))
      exact h1.symm.trans hEq.symm
    obtain ⟨G_fill, hG_bdry, hG_avoid, hG_near⟩ := hfill_att_raw γ havoid
    refine ⟨G_fill, hG_bdry, fun u hu => ?_, fun u => ?_⟩
    · rcases mem_iUnion.mp hu with ⟨j, θ, hθ⟩
      have h1 : A₁'.R.hiTube j (θ, ⟨0, by simp⟩) = (A₁'.att j).core θ := by
        rw [A₁'.hhiTube_eq j θ ⟨0, by simp⟩]
        change (A₁'.att j).framing (θ, _) = (A₁'.att j).framing (θ, _)
        congr 1; exact Prod.ext rfl (Subtype.ext (smul_zero _))
      have h2 : G_fill u = R_re.hiTube (A₁'.eκ.symm j) (θ, ⟨0, by simp⟩) := by
        change G_fill u = A₁'.R.hiTube (A₁'.eκ (A₁'.eκ.symm j)) (θ, ⟨0, by simp⟩)
        rw [A₁'.eκ.apply_symm_apply, h1, hθ]
      exact hG_avoid u (A₁'.eκ.symm j) θ h2
    · obtain ⟨z, hz⟩ := hG_near u
      exact ⟨z, lt_of_lt_of_le hz (hchain_le_one (r₂ (G_fill u)))⟩
  -- Step 4: Controlled loop filling in `M_mid \ (A₁'.att_all ∪ A₁'.belt_all)`.
  have hba_fin : ∀ i j, (Set.range (beltHalf i).core ∩ Set.range (A₁'.att j).core).Finite := fun i j => by
    rw [hbeltHalf_core i]
    have hsub : Set.range (A₁'.belt i).core ∩ Set.range (A₁'.att j).core ⊆
        (fun p : SphereS2 × SphereS2 => (A₁'.belt i).core p.1) ''
          {p : SphereS2 × SphereS2 | (A₁'.belt i).core p.1 = (A₁'.att j).core p.2} := by
      rintro m ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩; exact ⟨(u, v), hv.symm, rfl⟩
    exact ((A₁'.hfin i j).image _).subset hsub
  have hfill_both := exists_controlled_loop_filling_compl_both_Swarm hr₂_cont beltHalf A₁'.att
    (fun i => by rw [hbeltHalf_core i]; exact A₁'.hbelt_inj i)
    hbeltHalf_bij A₁'.hatt_inj
    (fun _ _ hne => by simpa only [hbeltHalf_core] using hbelt_disj hne)
    hatt_disj
    (by simpa only [hbeltHalf_core] using hbelt_lf)
    hatt_lf hba_fin S_dual s_S pole_S
    (fun i => by rw [hbeltHalf_core i, hbelt_core_eq i]; exact hS_hit i)
    (fun i => by
      intro hmem; apply hS_avoid i
      rw [hbeltHalf_core i, hbelt_core_eq i] at hmem
      rcases hmem with h1 | h2
      · rcases mem_iUnion₂.mp h1 with ⟨i', hi', hm⟩
        exact Or.inl (mem_iUnion₂.mpr ⟨i', hi', by rwa [hbeltHalf_core i', hbelt_core_eq i'] at hm⟩)
      · rcases mem_iUnion.mp h2 with ⟨j, hm⟩
        exact Or.inr (mem_iUnion.mpr ⟨j, by rwa [hatt_core_eq j] at hm⟩))
    (fun i u hu => by
      apply hS_uniq i u
      rcases hu with h1 | h2
      · rcases mem_iUnion.mp h1 with ⟨i', hm⟩
        exact Or.inl (mem_iUnion.mpr ⟨i', by rwa [hbeltHalf_core i', hbelt_core_eq i'] at hm⟩)
      · rcases mem_iUnion.mp h2 with ⟨j, hm⟩
        exact Or.inr (mem_iUnion.mpr ⟨j, by rwa [hatt_core_eq j] at hm⟩))
    (fun i => by
      have hfun : (fun u : Euc 2 => (beltHalf i).extMap (sphereReflectTo (s_S i) (sphereS2HemispherePlus u), 0)) =
          (fun u : Euc 2 => (A₁.belt i).extMap (sphereReflectTo (s_S i) (sphereS2HemispherePlus u), 0)) :=
        funext fun u => hbeltHalf_ext0 i _
      rw [hfun]; exact hS_trans i)
    hbeltHalf_small hS_small hfill_att
  -- Step 5: Parallel pushoffs `S'` of `A₁'.belt` against `A₁'.att` inside half-radius tubes.
  have hba_fin_rev : ∀ j i, {p : SphereS2 × SphereS2 | (A₁'.att j).core p.1 = (A₁'.belt i).core p.2}.Finite := by
    intro j i
    have hEq : {p : SphereS2 × SphereS2 | (A₁'.att j).core p.1 = (A₁'.belt i).core p.2} =
        Prod.swap '' {p : SphereS2 × SphereS2 | (A₁'.belt i).core p.1 = (A₁'.att j).core p.2} := by
      ext ⟨u, v⟩; constructor
      · intro h; exact ⟨(v, u), h.symm, rfl⟩
      · rintro ⟨⟨a, b⟩, hab, hsw⟩
        have ha : b = u := congrArg Prod.fst hsw
        have hb : a = v := congrArg Prod.snd hsw
        rw [← ha, ← hb]; exact hab.symm
    rw [hEq]; exact (A₁'.hfin i j).image Prod.swap
  have hba_trans_rev : ∀ j i (x y : SphereS2), (A₁'.att j).core x = (A₁'.belt i).core y →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D (A₁'.att j) x)
        (annularLocalCoreMap4D (A₁'.belt i) y) (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0 := by
    intro j i x y hEq
    have hpt : annularSphereLocalCoreMap4D (A₁'.att j) x (sphereLocalCoord4D x) =
        annularSphereLocalCoreMap4D (A₁'.belt i) y (sphereLocalCoord4D y) := by
      rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hEq
    have hsw := manifoldTransverseSign4D_swap orient hpt
    change manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (A₁'.att j) x)
      (annularSphereLocalCoreMap4D (A₁'.belt i) y) (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0
    rw [← hsw]; exact A₁'.htrans i j (y, x) hEq.symm
  have hpush_ex (i : A₁'.ι) :=
    exists_annular_pushoff_persistence_lf_A7 orient (A₁'.belt i) (hbelt_frame_inj i) (A₁'.hbelt_bij i)
      A₁'.att hatt_lf (fun j => hba_fin_rev j i) (fun j x y hEq => hba_trans_rev j i x y hEq)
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
    have hv_le : ‖v₀ i + r₀ i • w.1‖ ≤ 1 / 2 := by
      have hw : ‖w.1‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
      calc ‖v₀ i + r₀ i • w.1‖ ≤ ‖v₀ i‖ + ‖r₀ i • w.1‖ := norm_add_le _ _
        _ = ‖v₀ i‖ + r₀ i * ‖w.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr₀ i)]
        _ ≤ ‖v₀ i‖ + r₀ i * 1 := by nlinarith [hr₀ i, hw]
        _ ≤ 1 / 2 := by linarith [hb_half i]
    exact ⟨⟨v₀ i + r₀ i • w.1, mem_closedBall_zero_iff.mpr (hv_le.trans (by norm_num))⟩, hv_le, rfl⟩
  have hS'_frame_sub : ∀ i, Set.range (S' i).framing ⊆ Set.range (A₁'.belt i).framing := fun i => by
    rintro _ ⟨q, rfl⟩; obtain ⟨v, _, hv⟩ := hS'_frame_sub_half i q; exact ⟨(q.1, v), hv.symm⟩
  have hS'_core_sub : ∀ i, Set.range (S' i).core ⊆ Set.range (S' i).framing := fun i => by
    rintro _ ⟨θ, rfl⟩; exact ⟨(θ, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  have hS'_frame_inj : ∀ i, Function.Injective (S' i).framing := fun i => (hpush_spec i).2.1
  have hS'_inj : ∀ i, Function.Injective (S' i).core := fun i u₁ u₂ h =>
    congrArg Prod.fst (hS'_frame_inj i h)
  have hS'_bij : ∀ i (u : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((S' i).framing (u, v)) ∘ annularSphereLocalFramedMap4D (S' i) u)
        (euc2ProdToEuc4 (sphereLocalCoord4D u, v.1))) := fun i => (hpush_spec i).2.2.1
  have hS'_frame_lf : LocallyFinite (fun i => Set.range (S' i).framing) := hbelt_frame_lf.subset hS'_frame_sub
  have hS'_lf : LocallyFinite (fun i => Set.range (S' i).core) := hS'_frame_lf.subset hS'_core_sub
  have hS'_disj : Pairwise (Disjoint on fun i => Set.range (S' i).core) := fun _ _ hne =>
    (hbelt_frame_disj hne).mono ((hS'_core_sub _).trans (hS'_frame_sub _))
      ((hS'_core_sub _).trans (hS'_frame_sub _))
  have hS'_fin : ∀ j i, {p : SphereS2 × SphereS2 | (A₁'.att j).core p.1 = (S' i).core p.2}.Finite :=
    fun j i => ((hpush_spec i).2.2.2.2.2 j).choose
  have hS'_trans : ∀ j i (p : SphereS2 × SphereS2), (A₁'.att j).core p.1 = (S' i).core p.2 →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (A₁'.att j) p.1) (annularSphereLocalCoreMap4D (S' i) p.2)
        (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) ≠ 0 :=
    fun j i p hEq => ((hpush_spec i).2.2.2.2.2 j).choose_spec.1 p.1 p.2 hEq
  have hS'_kronecker : ∀ j i,
      annularAlgInter orient (A₁'.att j) (S' i) (hS'_fin j i) = if A₁'.perm.symm j = i then 1 else 0 := fun j i => by
    rw [((hpush_spec i).2.2.2.2.2 j).choose_spec.2,
      annularAlgInter_comm_A7 orient (A₁'.belt i) (A₁'.att j) (A₁'.hfin i j) (hba_fin_rev j i),
      A₁'.hkronecker i j]
    by_cases h : A₁'.perm i = j
    · have hs : A₁'.perm.symm j = i := by rw [← h, Equiv.symm_apply_apply]
      rw [if_pos h, if_pos hs]
    · have hs : A₁'.perm.symm j ≠ i := fun heq => h (by rw [← heq, Equiv.apply_symm_apply])
      rw [if_neg h, if_neg hs]
  have hS'_frame_diam : ∀ i (q₁ q₂ : SphereS2 × ClosedD2),
      dist (r₂ ((S' i).framing q₁)) (r₂ ((S' i).framing q₂)) ≤ 1 := fun i q₁ q₂ => by
    obtain ⟨v₁, hv₁, hq₁⟩ := hS'_frame_sub_half i q₁
    obtain ⟨v₂, hv₂, hq₂⟩ := hS'_frame_sub_half i q₂
    have h1 := A₁.rescaleToTubes_A7_belt_half_midBase i q₁.1 v₁ hv₁
    have h2 := A₁.rescaleToTubes_A7_belt_half_midBase i q₂.1 v₂ hv₂
    rw [abs_le] at h1 h2; rw [hq₁, hq₂]
    refine (hr₂_lt_one_of_mid _ _ ?_).le
    rw [abs_le]
    have hK : 4 * (A₁.ctrl.K : ℝ) ≤ C_extra := by
      dsimp only [C_extra, A₁', BKKPR20Step2Data5D.rescaleToTubes_A7]; linarith [le_max_left (4 * (A₁.ctrl.K : ℝ)) (2 * C_belt_dual)]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hK]
  have hS'_diam : ∀ i u₁ u₂, dist (r₂ ((S' i).core u₁)) (r₂ ((S' i).core u₂)) ≤ 1 := fun i u₁ u₂ =>
    hS'_frame_diam i (u₁, ⟨0, mem_closedBall_self zero_le_one⟩) (u₂, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hatt_diam : ∀ j u₁ u₂, dist (r₂ ((A₁'.att j).core u₁)) (r₂ ((A₁'.att j).core u₂)) ≤ 1 := fun j u₁ u₂ => by
    have h1 := A₁.rescaleToTubes_A7_att_half_midBase j u₁ ⟨0, mem_closedBall_self zero_le_one⟩ (by simp)
    have h2 := A₁.rescaleToTubes_A7_att_half_midBase j u₂ ⟨0, mem_closedBall_self zero_le_one⟩ (by simp)
    rw [abs_le] at h1 h2
    refine (hr₂_lt_one_of_mid _ _ ?_).le
    change |(A₁.midBase_A7 ((A₁.rescaleToTubes_A7.att j).framing (u₁, ⟨0, mem_closedBall_self zero_le_one⟩))).1 -
      (A₁.midBase_A7 ((A₁.rescaleToTubes_A7.att j).framing (u₂, ⟨0, mem_closedBall_self zero_le_one⟩))).1| ≤ C_extra
    rw [abs_le]
    have hK : 4 * (A₁.ctrl.K : ℝ) ≤ C_extra := by
      dsimp only [C_extra, A₁', BKKPR20Step2Data5D.rescaleToTubes_A7]; linarith [le_max_left (4 * (A₁.ctrl.K : ℝ)) (2 * C_belt_dual)]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hK]
  let B_all : Set M_mid := ⋃ i, Set.range (A₁'.belt i).core
  let T_all : Set M_mid := ⋃ j, Set.range (A₁'.att j).core
  have hBall_cl : IsClosed B_all := hbelt_lf.isClosed_iUnion fun i => (isCompact_annular_core_A7 _).isClosed
  have hTall_cl : IsClosed T_all := hatt_lf.isClosed_iUnion fun j => (isCompact_annular_core_A7 _).isClosed
  have hS'_disj_Ball : ∀ i, Disjoint (Set.range (S' i).core) B_all := fun i => by
    rw [Set.disjoint_left]; rintro m hmS' hmB
    rcases mem_iUnion.mp hmB with ⟨i', hi'⟩
    by_cases hii : i = i'
    · subst hii; exact Set.disjoint_left.mp (hpush_spec i).2.2.2.1 (hS'_core_sub i hmS') hi'
    · exact Set.disjoint_left.mp (hbelt_frame_disj hii)
        (hS'_frame_sub i (hS'_core_sub i hmS')) (hbelt_core_sub i' hi')
  have hatt_Ball_fin : ∀ j, {u : SphereS2 | (A₁'.att j).core u ∈ B_all}.Finite := fun j => by
    have hK_cpt : IsCompact (Set.range (A₁'.att j).core) := isCompact_annular_core_A7 _
    choose U hU_nhd hU_fin using hbelt_lf
    obtain ⟨s, hs_cov⟩ := hK_cpt.elim_nhds_subcover U (fun m _ => hU_nhd m)
    let I_hit : Set A₁'.ι := ⋃ m ∈ s, {i : A₁'.ι | (Set.range (A₁'.belt i).core ∩ U m).Nonempty}
    have hI_fin : I_hit.Finite := s.finite_toSet.biUnion fun m _ => hU_fin m
    refine (hI_fin.biUnion fun i _ => (hba_fin_rev j i).image Prod.fst).subset ?_
    intro u hu
    rcases mem_iUnion.mp hu with ⟨i, v, hv⟩
    rcases mem_iUnion₂.mp (hs_cov.2 ⟨u, rfl⟩) with ⟨m, hm, hmu⟩
    exact mem_biUnion (mem_biUnion hm ⟨(A₁'.att j).core u, ⟨v, hv⟩, hmu⟩) ⟨(u, v), hv.symm, rfl⟩
  -- Step 6: Build `CS_T : DualCollarSystem_A7` on `(A₁'.att, S')` avoiding `B_all`.
  obtain ⟨CS_T, _⟩ := exists_dual_collar_system_with_avoid_A7 orient A₁'.perm.symm A₁'.att S'
    A₁'.hatt_inj A₁'.hatt_bij hS'_inj hS'_bij hatt_disj hS'_disj hatt_lf hS'_lf
    hS'_fin hS'_trans hS'_kronecker hBall_cl hS'_disj_Ball hatt_Ball_fin hr₂_cont zero_le_one
    hatt_diam hS'_diam
  -- Step 7: Independently construct a clean Whitney disc `W_T m` in `M_mid \ (T_all ∪ B_all)` for each `m : CS_T.χ`!
  let K_both : Set M_mid := T_all ∪ B_all
  have hKboth_cl : IsClosed K_both := hTall_cl.union hBall_cl
  let c_loop : ℝ := 7
  let c_fill : ℝ := 15
  let c_1 : ℝ := 120
  let c_W : ℝ := 960
  let δ_loop : ControlRadius := ControlRadius.const c_loop (by norm_num)
  let δ_fill : ControlRadius := ControlRadius.const c_fill (by norm_num)
  let δ_1 : ControlRadius := ControlRadius.const c_1 (by norm_num)
  let δ_W : ControlRadius := ControlRadius.const c_W (by norm_num)
  have h1c_both : IsDeltaEtaOneConnected (fun x : {y : M_mid // y ∉ K_both} => r₂ x.1) δ_loop δ_fill :=
    isDeltaEtaOneConnected_of_const_fill_A7 (C := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun γ hγ => by
        obtain ⟨G, hG_bdy, hG_av, hG_ctrl⟩ := hfill_both γ (fun z hz => by
          apply hγ z; rcases hz with h | h
          · exact Or.inl h
          · rcases mem_iUnion.mp h with ⟨i, hi⟩
            exact Or.inr (mem_iUnion.mpr ⟨i, by rwa [hbeltHalf_core i] at hi⟩))
        refine ⟨G, hG_bdy, fun u hu => ?_, hG_ctrl⟩
        apply hG_av u
        rcases hu with h | h
        · exact Or.inl h
        · rcases mem_iUnion.mp h with ⟨i, hi⟩
          exact Or.inr (mem_iUnion.mpr ⟨i, by rwa [hbeltHalf_core i]⟩))
  have hWT_ex : ∀ m : CS_T.χ, ∃ W : WhitneyDiscCore_A7 (CS_T.ρ_c m) (CS_T.Φ_col m),
      (∀ j, Disjoint (W.wCore '' parabLensInt2D) (Set.range (A₁'.att j).core)) ∧
      Disjoint (W.wCore '' parabLens2D) B_all ∧
      ∀ z ∈ W.Ψ_W '' Metric.thickening W.r_W parabLens4D,
        dist (r₂ z) (r₂ ((A₁'.att (CS_T.pairX m)).core (CS_T.x m true))) ≤ c_W + 3 := fun m => by
    have hΦ_small : HasControlDiameter r₂ δ_loop (CS_T.Φ_col m '' Metric.thickening (CS_T.ρ_c m) parabLensBdry4D) := by
      rintro x hx y hy
      have h1 := CS_T.hU_diam m x (subset_closure (CS_T.hΦ_U m hx))
      have h2 := CS_T.hU_diam m y (subset_closure (CS_T.hΦ_U m hy))
      have htri := dist_triangle (r₂ x) (r₂ ((A₁'.att (CS_T.pairX m)).core (CS_T.x m true))) (r₂ y)
      rw [dist_comm (r₂ ((A₁'.att (CS_T.pairX m)).core (CS_T.x m true))) (r₂ y)] at htri
      change dist (r₂ x) (r₂ y) < c_loop
      dsimp only [c_loop]; linarith
    have hΦ_int_disj : Disjoint (CS_T.Φ_col m '' (parabLensInt4D ∩ Metric.thickening (CS_T.ρ_c m) parabLensBdry4D)) K_both := by
      rw [Set.disjoint_left]; rintro _ ⟨z, ⟨hzInt, hzTh⟩, rfl⟩ (hT | hB)
      · rcases mem_iUnion.mp hT with ⟨j', hj'⟩
        by_cases hjX : j' = CS_T.pairX m
        · subst hjX; exact Set.disjoint_left.mp (CS_T.hΦ_int_disj m) ⟨z, ⟨hzInt, hzTh⟩, rfl⟩ hj'
        · exact Set.disjoint_left.mp (CS_T.hU_disj_otherF m j' hjX)
            (subset_closure (CS_T.hΦ_U m ⟨z, hzTh, rfl⟩)) hj'
      · exact Set.disjoint_left.mp (CS_T.hU_disj_obs m) (subset_closure (CS_T.hΦ_U m ⟨z, hzTh, rfl⟩)) hB
    have hΦ_top_disj : Disjoint (CS_T.Φ_col m '' {z ∈ Metric.thickening (CS_T.ρ_c m) parabLensBdry4D | |z 1| < 1 / 2 ∧ 0 < z 2}) K_both := by
      rw [Set.disjoint_left]; rintro _ ⟨z, ⟨hzTh, h1, h2⟩, rfl⟩ (hT | hB)
      · rcases mem_iUnion.mp hT with ⟨j', hj'⟩
        by_cases hjX : j' = CS_T.pairX m
        · subst hjX; exact Set.disjoint_left.mp (CS_T.hΦ_top_disj m) ⟨z, ⟨hzTh, h1, h2⟩, rfl⟩ hj'
        · exact Set.disjoint_left.mp (CS_T.hU_disj_otherF m j' hjX)
            (subset_closure (CS_T.hΦ_U m ⟨z, hzTh, rfl⟩)) hj'
      · exact Set.disjoint_left.mp (CS_T.hU_disj_obs m) (subset_closure (CS_T.hΦ_U m ⟨z, hzTh, rfl⟩)) hB
    have hchain1 : ∀ t, δ_fill.toFun t ≤ (chainControlRadius δ_1 2 (by norm_num)).toFun t := fun t => by
      have heq : δ_1 = ControlRadius.const (8 * c_fill) (by norm_num) := by
        dsimp only [δ_1, c_1, c_fill]; congr 1; norm_num
      rw [heq]; exact constControlRadius_chain_le_A7 (by norm_num) t
    have hchain2 : ∀ t, δ_1.toFun t ≤ (chainControlRadius δ_W 2 (by norm_num)).toFun t := fun t => by
      have heq : δ_W = ControlRadius.const (8 * c_1) (by norm_num) := by
        dsimp only [δ_W, c_W, c_1]; congr 1; norm_num
      rw [heq]; exact constControlRadius_chain_le_A7 (by norm_num) t
    obtain ⟨W_m, _, _, _, hWm_disj, _, _, _, _, _⟩ :=
      exists_framed_whitney_disc_on_collar_int_disj_4d_A7 (δ_1 := δ_1) (δ_W := δ_W) hr₂_cont
        (fun _ => by change (7 : ℝ) ≤ 15; norm_num) hchain1 hchain2
        hKboth_cl h1c_both (CS_T.hρc_pos m) (CS_T.hρc_lt m)
        (CS_T.hΦ_sm m) (CS_T.hΦ_inj m) (CS_T.hΦ_bij m)
        hΦ_small hΦ_int_disj hΦ_top_disj
        (B := 0) (surf := Fin.elim0) (fun j => j.elim0)
        (P_pts := ∅) Set.finite_empty
        (C := 0) (K_c := Fin.elim0) (curve := Fin.elim0) (fun c => c.elim0) (fun c => c.elim0)
        (K_band := ∅) isClosed_empty (Set.disjoint_empty _)
    refine ⟨WhitneyDiscCore_A7.ofFramed W_m, ?_, ?_, ?_⟩
    · intro j
      exact hWm_disj.mono_right (fun x hx => Or.inl (mem_iUnion.mpr ⟨j, hx⟩))
    · rw [Set.disjoint_left]; rintro _ ⟨p, hpL, rfl⟩ hB
      by_cases hpInt : p ∈ parabLensInt2D
      · exact Set.disjoint_left.mp hWm_disj ⟨p, hpInt, rfl⟩ (Or.inr hB)
      · have hz_bdry : WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] ∈ parabLensBdry4D := by
          refine ⟨rfl, rfl, hpL.1, ?_⟩
          by_contra hnot; push Not at hnot
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hnot
          have h1 : |p 0| < 1 := by
            rcases lt_or_eq_of_le hpL.1 with hlt | heq
            · exact hlt
            · exfalso
              have hsq : p 0 ^ 2 = 1 := by rw [← sq_abs, heq]; norm_num
              have : p 1 = 0 := by linarith [hpL.2.1, hpL.2.2]
              exact hnot.1 (by linarith)
          exact hpInt ⟨h1, lt_of_le_of_ne hpL.2.1 (Ne.symm hnot.1), lt_of_le_of_ne hpL.2.2 hnot.2⟩
        have hw_eq : W_m.wCore p = CS_T.Φ_col m (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
          change W_m.Ψ_W _ = _
          rw [W_m.eq_topTwist_near_bdry _ (Metric.self_subset_thickening W_m.hrtop_pos _ hz_bdry),
            topTwistDiffeo_fixes_parabLensBdry4D W_m.m hz_bdry]
        change W_m.wCore p ∈ B_all at hB
        rw [hw_eq] at hB
        exact Set.disjoint_left.mp (CS_T.hU_disj_obs m)
          (subset_closure (CS_T.hΦ_U m ⟨_, Metric.self_subset_thickening (CS_T.hρc_pos m) _ hz_bdry, rfl⟩)) hB
    · intro z hz
      have hp1_bdry : (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0] : Euc4) ∈ parabLensBdry4D :=
        ⟨rfl, rfl, by norm_num, Or.inl (by norm_num)⟩
      have hw1_mem : W_m.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) ∈ W_m.Ψ_W '' Metric.thickening W_m.r_W parabLens4D :=
        ⟨_, Metric.self_subset_thickening W_m.hrW_pos parabLens4D ⟨rfl, rfl, by norm_num, by norm_num, by norm_num⟩, rfl⟩
      have hw1_eq : W_m.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) = CS_T.Φ_col m (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) := by
        rw [W_m.eq_topTwist_near_bdry _ (Metric.self_subset_thickening W_m.hrtop_pos _ hp1_bdry),
          topTwistDiffeo_fixes_parabLensBdry4D W_m.m hp1_bdry]
      have h1 : dist (r₂ z) (r₂ (W_m.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]))) < c_W := W_m.small z hz _ hw1_mem
      have h2 : dist (r₂ (W_m.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0])))
          (r₂ ((A₁'.att (CS_T.pairX m)).core (CS_T.x m true))) ≤ 3 := by
        rw [hw1_eq]
        have hd := CS_T.hU_diam m _ (subset_closure (CS_T.hΦ_U m ⟨_, Metric.self_subset_thickening (CS_T.hρc_pos m) _ hp1_bdry, rfl⟩))
        linarith
      linarith [dist_triangle (r₂ z) (r₂ (W_m.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0])))
        (r₂ ((A₁'.att (CS_T.pairX m)).core (CS_T.x m true)))]
  choose W_T hWT_int_F hWT_obs hWT_diam using hWT_ex
  -- Step 8: Execute Whitney moves on `S'` → attaching duals `T_dual`!
  obtain ⟨T_dual, hT_hit, hT_uniq, hT_trans, _, hT_lf, hT_bij⟩ :=
    exists_dual_spheres_from_clean_whitney_discs_A7 CS_T hS'_bij hS'_frame_lf hatt_lf hr₂_prop
      zero_le_one hS'_frame_diam hBall_cl hS'_disj_Ball CS_T.ρ_c CS_T.hρc_pos (fun _ => le_rfl)
      W_T hWT_int_F hWT_obs (C_W := c_W + 3) (by dsimp [c_W]; norm_num) hWT_diam
  -- Step 9: Assemble `G : Step3GeometricDualPackage_A7 A₁'.belt A₁'.att` + full regularity certificate!
  let G : Step3GeometricDualPackage_A7 A₁'.belt A₁'.att :=
    { dual := Sum.elim S_dual T_dual
      s_dual := Sum.elim s_S CS_T.θ_F
      pole := Sum.elim pole_S CS_T.θ_G
      hit := fun a => by
        cases a with
        | inl i =>
          change (A₁'.belt i).core (s_S i) = (S_dual i).core (pole_S i)
          rw [hbelt_core_eq i]; exact hS_hit i
        | inr j => exact hT_hit j
      hit_out_sph := fun a hmem => by
        cases a with
        | inl i =>
          apply hS_avoid i
          rw [← hbelt_core_eq i]
          rcases mem_iUnion₂.mp hmem with ⟨b, hba, hbmem⟩
          cases b with
          | inl i' =>
            exact Or.inl (mem_iUnion₂.mpr ⟨i', fun h => hba (congrArg Sum.inl h),
              by rwa [← hbelt_core_eq i']⟩)
          | inr j => exact Or.inr (mem_iUnion.mpr ⟨j, by rwa [← hatt_core_eq j]⟩)
        | inr j =>
          rcases mem_iUnion₂.mp hmem with ⟨b, hba, hbmem⟩
          cases b with
          | inl i =>
            exact Set.disjoint_left.mp (hS'_disj_Ball (A₁'.perm.symm j))
              ⟨CS_T.θ_G j, (CS_T.hθ_eq j).symm⟩ (mem_iUnion.mpr ⟨i, hbmem⟩)
          | inr j' =>
            have hj' : j' ≠ j := fun h => hba (congrArg Sum.inr h)
            exact Set.disjoint_left.mp (hatt_disj hj') hbmem ⟨CS_T.θ_F j, rfl⟩
      unique_hit_sph := fun a x hx => by
        cases a with
        | inl i =>
          apply hS_uniq i x
          rcases mem_iUnion.mp hx with ⟨b, hb⟩
          cases b with
          | inl i' => exact Or.inl (mem_iUnion.mpr ⟨i', by rwa [← hbelt_core_eq i']⟩)
          | inr j => exact Or.inr (mem_iUnion.mpr ⟨j, by rwa [← hatt_core_eq j]⟩)
        | inr j =>
          apply hT_uniq j x
          rcases mem_iUnion.mp hx with ⟨b, hb⟩
          cases b with
          | inl i => exact Or.inr (mem_iUnion.mpr ⟨i, hb⟩)
          | inr j' => exact Or.inl (mem_iUnion.mpr ⟨j', hb⟩)
      transverse := fun a => by
        cases a with
        | inl i =>
          have hfun : (fun u : Euc 2 => (A₁'.belt i).extMap (sphereReflectTo (s_S i) (sphereS2HemispherePlus u), 0)) =
              (fun u : Euc 2 => (A₁.belt i).extMap (sphereReflectTo (s_S i) (sphereS2HemispherePlus u), 0)) :=
            funext fun u => hbelt_ext0_eq i _
          change IsManifoldTransverseAt 4
            (fun u : Euc 2 => (A₁'.belt i).extMap (sphereReflectTo (s_S i) (sphereS2HemispherePlus u), 0))
            (fun v : Euc 2 => (S_dual i).extMap (sphereReflectTo (pole_S i) (sphereS2HemispherePlus v), 0)) 0 0
          rw [hfun]; exact hS_trans i
        | inr j => exact hT_trans j
      sph_framing_lf := A₁.rescaleToTubes_A7_sph_framing_lf
      dual_framing_lf := locallyFinite_sum.mpr ⟨hS_lf, hT_lf⟩ }
  refine ⟨A₁', G, fun a w v => ?_⟩
  cases a with
  | inl i => exact hS_bij i w v
  | inr j => exact hT_bij j w v

/-- **Closes W2-A7 Target (`Step3FingerMoveProducer_A7`)** directly from
`exists_step3_fingerMoveProducer_regular_Swarm`! -/
theorem step3FingerMoveProducer_Swarm : Step3FingerMoveProducer_A7 := by
  intro P _ _ _ _ _ _ U hU D eU δ_in S pkg hδ L₀ htrack
  let : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  let : IsManifold (𝓘(ℝ, Euc4)) ∞ (BKKPR20MiddleLevel5D S) :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
  dsimp only
  intro orient A
  obtain ⟨A', G, _⟩ := exists_step3_fingerMoveProducer_regular_Swarm S pkg hδ L₀ htrack orient A
  exact ⟨A', ⟨G⟩⟩

end AttDualsMaster

#print axioms exists_controlled_loop_filling_compl_both_Swarm
#print axioms exists_step3_fingerMoveProducer_regular_Swarm
#print axioms step3FingerMoveProducer_Swarm

end Poincare4DModern.Outer
