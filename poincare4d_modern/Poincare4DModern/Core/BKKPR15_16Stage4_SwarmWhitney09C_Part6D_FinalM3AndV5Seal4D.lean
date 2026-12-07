import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09C_Part6C_FinalM2A1Closure4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09C_Part6D1_M3PipedCapsA14D

/-!
# AGY #20 v5 — Frontier #2 Final M3 & Unconditional V5 Seal (`Part6D_FinalM3AndV5Seal4D`)

Closes Amendment **A1** Final M3 (`SwarmV5FinalM3Hyp_A1`) AND literal unconditional
**`Poincare4DModern.Core.P1AWhitneyCompletionHyp_v5_canon`** with ZERO remaining hypotheses,
ZERO `sorry`, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`:

1. **Section 1 (`BasicHelpersA1`)**: Closedness of `bodyObstacle_v4`, `swarmW12FineFillRadius`
   diameter of `fb.U` caps, `sphereLocalCoreMap4D` transversality bridges, hit-set finiteness,
   signed-product flip preservation, and convex segment distance/linearity helpers.
2. **Section 2 (`CapDodgeAndTolerancesA1`)**: Per-cap 2D segment-dodging diffeomorphisms `ψ k b`
   avoiding `bodyObstacle_v4`, `swarmV5FinalUSegSet`, and all `sym ∩ U` pairing segments, plus
   per-sphere global tolerances `(δ_pt, ε_tol)` simultaneously satisfying constant-pushoff stability
   and `swarmV5FinalM3_upgrade_sym_{disc,sym}_fill`.
3. **Section 3 (`PipedCapTransversalityAndBlocksA1`)**: Complete 3-zone (Outer / Tube / Inner)
   hit analysis on `SwarmW09CM3PipedCapsA1`, proving zero Tube hits, strict interiority of all
   Outer and Inner hits, full `cap_transverse`, and `SwarmV5FinalM3Thinned28_A1`.
4. **Section 4 (`Clause6BlockInvolutionAndFillA1`)**: Disjoint-block involution gluing across
   `Option H(k,b) × Option H(k',b')` (`O×O` verbatim from `fb.U`, `I×O` via `upgrade_sym_disc_fill`,
   `O×I` via `swap_whitneySegLoop_disc`, `I×I` via `upgrade_sym_sym_fill`), discharging both
   `SwarmV5FinalM3DistinctPairFill` and `SwarmV5FinalM3SelfPairFill`.
5. **Section 5 (`FinalM3AndV5SealA1`)**:
   - `theorem swarmW09C_finalM3Hyp_A1 : SwarmV5FinalM3Hyp_A1`
   - `theorem swarmW09C_p1aWhitneyCompletionHyp_v5_canon : P1AWhitneyCompletionHyp_v5_canon`
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Basic Closedness, Transversality, Finiteness & Segment Helpers -/

section BasicHelpersA1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

private lemma p6d_isClosed_bodyObstacle_v4 (fb : SwarmV5FinalBase η_fill P A) :
    IsClosed fb.B.S3.pkg.bodyObstacle_v4 := by
  have hHalf : IsCompact outerCollarClosedHalf := isCompact_outerCollarClosedHalf
  have hCol : IsClosed (⋃ m, (fb.B.S3.S.outerCollar m).collarMap '' outerCollarClosedHalf) :=
    (fb.B.S3.S.outerCollar_lf.subset fun _ => Set.image_subset_range _ _).isClosed_iUnion fun m =>
      (hHalf.image (fb.B.S3.S.outerCollar m).isEmbedding.continuous).isClosed
  have hBP : IsClosed (⋃ m, (fb.B.S3.pkg.lift m).model.toThickened.thickening ∪
      Set.range (fb.B.S3.pkg.lift m).punctureCap.disc.framing) :=
    (fb.B.S3.pkg.CC.locally_finite.subset fb.B.S3.pkg.body_and_puncture_subset_imgBall).isClosed_iUnion
      fun m => ((fb.B.S3.pkg.lift m).model.toThickened.isCompact_thickening.union
        (isCompact_range (fb.B.S3.pkg.lift m).punctureCap.disc.framing.continuous)).isClosed
  exact (fb.B.S3.S.isClosed_obstacleW.union hCol).union hBP

private lemma p6d_U_small_fineFill (fb : SwarmV5FinalBase η_fill P A)
    (k : fb.B.S3.S.κ) (b : Bool) :
    HasControlDiameter r (swarmW12FineFillRadius η_fill) (Set.range (swarmW09CUDisc fb k b).framing) := by
  have hsub : Set.range (swarmW09CUDisc fb k b).framing ⊆
      (fb.B.S3.pkg.lift k).model.toThickened.thickening ∪
        Set.range (fb.U.meridianA_tubed k).framing ∪ Set.range (fb.U.meridianB_tubed k).framing := by
    rintro _ ⟨p, rfl⟩; rw [swarmW09CUDisc_framing]; cases b
    · exact Or.inl (Or.inr ⟨p, rfl⟩)
    · exact Or.inr ⟨p, rfl⟩
  exact hasControlDiameter_mono_radius
    (fun t => (chainControlRadius_le_self _ (by omega) t).trans
      (swarmV5FinalA1_stage4Piece_le_fineFill η_fill t))
    ((fb.U_small_fine k).mono hsub)

private lemma p6d_sym_U_local_sign_ne
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (m k : fb.B.S3.S.κ) (b : Bool)
    (u : SphereS2) (x : ClosedD2)
    (hEq : (m2.sym m).sphere.core u = swarmV5FinalUCore fb k b x) :
    manifoldTransverseSign4D P.orient
      (sphereLocalCoreMap4D (m2.sym m).sphere u)
      (discCoreMap4D (swarmW09CUDisc fb k b))
      (sphereLocalCoord4D u) x.1 ≠ 0 := by
  have hEq' : (m2.sym m).sphere.core u = discCoreMap4D (swarmW09CUDisc fb k b) x.1 := by
    rw [discCoreMap4D_eq_core, swarmW09CUDisc_core]; exact hEq
  have htr : IsManifoldTransverseAt 4 (swarmV5SphereCoreAt (m2.sym m).sphere u)
      (discCoreMap4D (swarmW09CUDisc fb k b)) 0 x.1 := by
    rw [swarmW09CUDisc_discCoreMap]; exact m2.sym_transverse_U_caps m k b u x
  exact swarmV5FinalM3_sphere_reflect_to_local_sign_ne P.orient (m2.sym m).sphere u
    (discCoreMap4D (swarmW09CUDisc fb k b)) x.1 hEq' htr

private lemma p6d_U_sym_local_sign_ne
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (m k : fb.B.S3.S.κ) (b : Bool)
    (x : ClosedD2) (u : SphereS2)
    (hEq : swarmV5FinalUCore fb k b x = (m2.sym m).sphere.core u) :
    manifoldTransverseSign4D P.orient
      (discCoreMap4D (swarmW09CUDisc fb k b))
      (sphereLocalCoreMap4D (swarmW09CM3SymObsA1 m2 m) u)
      x.1 (sphereLocalCoord4D u) ≠ 0 := by
  have hloc : discCoreMap4D (swarmW09CUDisc fb k b) x.1 =
      sphereLocalCoreMap4D (m2.sym m).sphere u (sphereLocalCoord4D u) := by
    rw [discCoreMap4D_eq_core, swarmW09CUDisc_core]; unfold sphereLocalCoreMap4D
    rw [sphereLocalParam4D_sphereLocalCoord4D, (m2.sym m).sphere.extMap_eq u ⟨0, mem_closedBall_self zero_le_one⟩]
    exact hEq
  have hdef : sphereLocalCoreMap4D (swarmW09CM3SymObsA1 m2 m) u =
      sphereLocalCoreMap4D (m2.sym m).sphere u := rfl
  rw [hdef, ← manifoldTransverseSign4D_swap P.orient hloc]
  exact p6d_sym_U_local_sign_ne m2 m k b u x hEq.symm

private lemma p6d_sym_sym_local_sign_ne
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l₁ l₂ : fb.B.S3.S.κ) (u₁ u₂ : SphereS2)
    (hne : (l₁, u₁) ≠ (l₂, u₂))
    (hEq : (m2.sym l₁).sphere.core u₁ = (m2.sym l₂).sphere.core u₂) :
    manifoldTransverseSign4D P.orient
      (sphereLocalCoreMap4D (m2.sym l₁).sphere u₁)
      (sphereLocalCoreMap4D (m2.sym l₂).sphere u₂)
      (sphereLocalCoord4D u₁) (sphereLocalCoord4D u₂) ≠ 0 :=
  swarmV5FinalM3_twoSphere_reflect_to_local_sign_ne P.orient
    (m2.sym l₁).sphere (m2.sym l₂).sphere u₁ u₂ hEq
    (m2.sym_transverse_sym l₁ l₂ u₁ u₂ hne)

private lemma p6d_sym_U_hits_finite
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (m k : fb.B.S3.S.κ) (b : Bool) :
    {p : SphereS2 × ClosedD2 | (m2.sym m).sphere.core p.1 = swarmV5FinalUCore fb k b p.2}.Finite := by
  have hfin := (swarmV5FinalM3_disc_sphere_constPushoff_stability P.orient
    (swarmW09CUDisc fb k b) (swarmW09CM3SymObsA1 m2 m)
    (fun x u hEq => by
      rw [swarmW09CUDisc_core] at hEq
      have := (swarmV5FinalM3_A1_sym_hit_U_avoid_pole_and_outer m2 hEq.symm).2
      linarith)
    (fun x u hEq => by
      rw [swarmW09CUDisc_core] at hEq
      exact p6d_U_sym_local_sign_ne m2 m k b x u hEq)
    zero_lt_one).1
  refine (hfin.image Prod.swap).subset fun p hp => ?_
  refine ⟨(p.2, p.1), ?_, rfl⟩
  change (swarmW09CUDisc fb k b).core p.2 = (swarmW09CM3SymObsA1 m2 m).core p.1
  rw [swarmW09CUDisc_core]; exact hp.symm

private lemma p6d_sym_sym_hits_finite
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l₁ l₂ : fb.B.S3.S.κ) :
    {p : SphereS2 × SphereS2 | (l₁, p.1) ≠ (l₂, p.2) ∧
      (m2.sym l₁).sphere.core p.1 = (m2.sym l₂).sphere.core p.2}.Finite := by
  by_cases h : l₁ = l₂
  · subst h
    have hfin := (swarmW10_twoSphere_constPushoff_stability_same P.orient (m2.sym l₁).sphere
      (fun u₁ u₂ hne hEq => p6d_sym_sym_local_sign_ne m2 l₁ l₁ u₁ u₂
        (fun he => hne (Prod.mk.inj he).2) hEq) zero_lt_one).1
    exact hfin.subset fun p hp => ⟨fun h1 => hp.1 (congrArg (Prod.mk l₁) h1), hp.2⟩
  · have hfin := (swarmW10_twoSphere_constPushoff_stability_ne P.orient
      (m2.sym l₁).sphere (m2.sym l₂).sphere
      (fun u₁ u₂ hEq => p6d_sym_sym_local_sign_ne m2 l₁ l₂ u₁ u₂
        (fun he => h (Prod.mk.inj he).1) hEq) zero_lt_one).1
    exact hfin.subset fun p hp => hp.2

private lemma p6d_mul_sign_decide_flip {σ s₁ s₂ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (hflip : decide (0 < s₂) = !decide (0 < s₁)) :
    decide (0 < σ * s₂) = !decide (0 < σ * s₁) := by
  rcases hσ with rfl | rfl
  · simpa using hflip
  · have h1 : decide (0 < (-1 : ℤ) * s₁) = !decide (0 < s₁) := by
      by_cases h : 0 < s₁ <;> simp [h] <;> omega
    have h2 : decide (0 < (-1 : ℤ) * s₂) = !decide (0 < s₂) := by
      by_cases h : 0 < s₂ <;> simp [h] <;> omega
    rw [h1, h2, hflip]

private lemma p6d_seg_dist_le (y₁ y₂ y₁' y₂' : ClosedD2) (t : Set.Icc (0 : ℝ) 1) :
    dist (closedD2SegPath y₁' y₂' t) (closedD2SegPath y₁ y₂ t) ≤
      max (dist y₁' y₁) (dist y₂' y₂) := by
  change ‖((1 - t.1) • y₁'.1 + t.1 • y₂'.1) - ((1 - t.1) • y₁.1 + t.1 • y₂.1)‖ ≤ _
  have hrew : ((1 - t.1) • y₁'.1 + t.1 • y₂'.1) - ((1 - t.1) • y₁.1 + t.1 • y₂.1) =
      (1 - t.1) • (y₁'.1 - y₁.1) + t.1 • (y₂'.1 - y₂.1) := by module
  rw [hrew]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2), Real.norm_of_nonneg t.2.1]
  have h1 : ‖y₁'.1 - y₁.1‖ ≤ max (dist y₁' y₁) (dist y₂' y₂) := by
    rw [← dist_eq_norm]; exact le_max_left _ _
  have h2 : ‖y₂'.1 - y₂.1‖ ≤ max (dist y₁' y₁) (dist y₂' y₂) := by
    rw [← dist_eq_norm]; exact le_max_right _ _
  nlinarith [t.2.1, sub_nonneg.mpr t.2.2]

private lemma p6d_mem_closedBall_seg {c : Euc 2} {ρ : ℝ} {x₁ x₂ : ClosedD2}
    (h1 : ‖x₁.1 - c‖ ≤ ρ) (h2 : ‖x₂.1 - c‖ ≤ ρ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖(closedD2Seg x₁ x₂ t ht0 ht1).1 - c‖ ≤ ρ := by
  change ‖(1 - t) • x₁.1 + t • x₂.1 - c‖ ≤ ρ
  have hrew : (1 - t) • x₁.1 + t • x₂.1 - c = (1 - t) • (x₁.1 - c) + t • (x₂.1 - c) := by module
  rw [hrew]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1), Real.norm_of_nonneg ht0]
  nlinarith [ht0, sub_nonneg.mpr ht1]

private lemma p6d_smul_sub_seg (c_in : ℝ) (c : Euc 2) (x₁ x₂ : ClosedD2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    c_in • ((closedD2Seg x₁ x₂ t ht0 ht1).1 - c) =
      (1 - t) • (c_in • (x₁.1 - c)) + t • (c_in • (x₂.1 - c)) := by
  change c_in • ((1 - t) • x₁.1 + t • x₂.1 - c) = _; module

private lemma p6d_U_near_sym_finite
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (k : fb.B.S3.S.κ) (b : Bool) :
    {m : fb.B.S3.S.κ |
      (Set.range (swarmV5FinalUCore fb k b) ∩ Set.range (m2.sym m).sphere.framing).Nonempty}.Finite :=
  swarmV5FinalM3_locallyFinite_finite_inter_compact (swarmV5FinalM3_A1_sym_lf m2)
    (isCompact_range (swarmV5FinalUCore fb k b).continuous)

private lemma p6d_sym_near_U_finite
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l : fb.B.S3.S.κ) :
    {p : fb.B.S3.S.κ × Bool |
      (Set.range (m2.sym l).sphere.framing ∩ Set.range (swarmV5FinalUCore fb p.1 p.2)).Nonempty}.Finite := by
  have hK : {k : fb.B.S3.S.κ |
      (Set.range (m2.sym l).sphere.framing ∩
        ((fb.B.S3.pkg.lift k).model.toThickened.thickening ∪
          Set.range (fb.U.meridianA_tubed k).framing ∪
          Set.range (fb.U.meridianB_tubed k).framing)).Nonempty}.Finite :=
    swarmV5FinalM3_locallyFinite_finite_inter_compact fb.U.transverse_lf
      (isCompact_range (m2.sym l).sphere.framing.continuous)
  refine (hK.prod (Set.finite_univ : (Set.univ : Set Bool).Finite)).subset ?_
  rintro ⟨k, b⟩ ⟨z, hzS, x, hxU⟩
  refine ⟨⟨z, hzS, ?_⟩, mem_univ b⟩
  cases b
  · exact Or.inl (Or.inr ((fb.U.meridianA_tubed k).range_core_subset ⟨x, hxU⟩))
  · exact Or.inr ((fb.U.meridianB_tubed k).range_core_subset ⟨x, hxU⟩)

private lemma p6d_sym_near_sym_finite
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l : fb.B.S3.S.κ) :
    {l' : fb.B.S3.S.κ |
      (Set.range (m2.sym l).sphere.framing ∩ Set.range (m2.sym l').sphere.framing).Nonempty}.Finite :=
  swarmV5FinalM3_locallyFinite_finite_inter_compact (swarmV5FinalM3_A1_sym_lf m2)
    (isCompact_range (m2.sym l).sphere.framing.continuous)

private lemma p6d_hit_on_U_uniq_x
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {k : fb.B.S3.S.κ} {b : Bool}
    {h₁ h₂ : swarmW09CM3HitsOnUA1 m2 k b} (hx : h₁.1.2.1 = h₂.1.2.1) : h₁ = h₂ := by
  apply Subtype.ext
  have hWW : (m2.W' h₁.1.1).core h₁.1.2.2 = (m2.W' h₂.1.1).core h₂.1.2.2 :=
    h₁.2.symm.trans (hx ▸ h₂.2)
  have hly : (h₁.1.1, h₁.1.2.2) = (h₂.1.1, h₂.1.2.2) := by
    by_contra hne
    exact m2.cap_avoid_W'_dp k b h₁.1.2.1 h₁.1.1 h₂.1.1 h₁.1.2.2 h₂.1.2.2 hne hWW h₁.2
  exact Prod.ext (Prod.mk.inj hly).1 (Prod.ext hx (Prod.mk.inj hly).2)

end BasicHelpersA1

/-! ## Section 2: Per-Cap Segment-Dodging Diffeomorphisms & Global Tolerances -/

section CapDodgeAndTolerancesA1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

/-- Enriched cap-dodging bundle carrying `W_dodge`, `bodyObstacle_v4`/`USegSet` avoidance,
and uniform segment-clearance radius `δ_dodge_U k b > 0`. -/
private structure SwarmW09CM3CapDodgeDataA1
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre) where
  dodge : SwarmW09CM3CapDodgeA1 fb pre m2
  W_dodge : fb.B.S3.S.κ → Bool → Set ClosedD2
  W_dodge_avoid_bodyObs : ∀ k b,
    Disjoint (swarmV5FinalUCore fb k b '' W_dodge k b) fb.B.S3.pkg.bodyObstacle_v4
  W_dodge_avoid_USeg : ∀ k b, Disjoint (W_dodge k b) (swarmV5FinalUSegSet fb k b)
  ψ_fix_outside : ∀ k b (z : ClosedD2), z ∉ W_dodge k b →
    dodge.ψ k b z.1 = z.1 ∧ (dodge.ψ k b).symm z.1 = z.1
  ψ_open_fix_outside : ∀ k b (z : ClosedD2), z ∉ W_dodge k b → dodge.ψ k b =ᶠ[𝓝 z.1] id
  ψ_seg_in_Wd : ∀ k b (z : ClosedD2), dodge.ψ k b z.1 = z.1 ∨
    ∀ s : Set.Icc (0 : ℝ) 1,
      closedD2SegPath z ⟨dodge.ψ k b z.1, dodge.maps_closedD2 k b z⟩ s ∈ W_dodge k b
  ctr_ball_in_Wd : ∀ k b (h : swarmW09CM3HitsOnUA1 m2 k b) (u : Euc 2),
    u ∈ Metric.closedBall ((dodge.ψ k b).symm h.1.2.1.1) (dodge.ρ_cap_max k b h.1.2.1) →
    ∃ z ∈ W_dodge k b, z.1 = u
  δ_dodge_U : fb.B.S3.S.κ → Bool → ℝ
  δ_dodge_U_pos : ∀ k b, 0 < δ_dodge_U k b
  δ_dodge_U_lt_half : ∀ k b m (p : {p : SphereS2 × ClosedD2 |
      (m2.sym m).sphere.core p.1 = swarmV5FinalUCore fb k b p.2}),
    ‖p.1.2.1‖ + δ_dodge_U k b < 1 / 2
  δ_dodge_U_avoid_Wd : ∀ k b m (p : {p : SphereS2 × ClosedD2 |
      (m2.sym m).sphere.core p.1 = swarmV5FinalUCore fb k b p.2}) (y' : ClosedD2),
    dist y' p.1.2 < δ_dodge_U k b → y' ∉ W_dodge k b
  δ_dodge_U_seg_clear : ∀ k b m (p : {p : SphereS2 × ClosedD2 |
      (m2.sym m).sphere.core p.1 = swarmV5FinalUCore fb k b p.2})
      (h : swarmW09CM3HitsOnUA1 m2 k b) (t : Set.Icc (0 : ℝ) 1),
    let inv := Classical.choose (m2.sym_pair_fill_U m k b)
    3 * max (dodge.ρ_cap_max k b h.1.2.1) (δ_dodge_U k b) ≤
      dist ((dodge.ψ k b).symm h.1.2.1.1) (closedD2SegPath p.1.2 (inv p).1.2 t).1

private lemma p6d_exists_cap_dodge_single_A1
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre)
    (k : fb.B.S3.S.κ) (b : Bool) :
    ∃ (ψ : Euc 2 ≃ₜ Euc 2) (ρ_cap_max : ClosedD2 → ℝ) (W_dodge : Set ClosedD2) (δ_U : ℝ),
      (ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ ψ.symm) ∧
      (∀ u : Euc 2, (1 / 2 : ℝ) ≤ ‖u‖ → ψ u = u ∧ ψ.symm u = u) ∧
      (∀ x, 0 < ρ_cap_max x) ∧
      Disjoint (swarmV5FinalUCore fb k b '' W_dodge) fb.B.S3.pkg.bodyObstacle_v4 ∧
      Disjoint W_dodge (swarmV5FinalUSegSet fb k b) ∧
      (∀ z : ClosedD2, z ∉ W_dodge → ψ z.1 = z.1 ∧ ψ.symm z.1 = z.1) ∧
      (∀ z : ClosedD2, z ∉ W_dodge → ψ =ᶠ[𝓝 z.1] id) ∧
      (∀ z : ClosedD2, ψ z.1 = z.1 ∨
        ∀ s : Set.Icc (0 : ℝ) 1, ∃ w ∈ W_dodge, w.1 = (1 - s.1) • z.1 + s.1 • ψ z.1) ∧
      (∀ (h : swarmW09CM3HitsOnUA1 m2 k b) (u : Euc 2),
        u ∈ Metric.closedBall (ψ.symm h.1.2.1.1) (ρ_cap_max h.1.2.1) →
        ∃ z ∈ W_dodge, z.1 = u) ∧
      0 < δ_U ∧
      (∀ m (p : {p : SphereS2 × ClosedD2 | (m2.sym m).sphere.core p.1 = swarmV5FinalUCore fb k b p.2}),
        ‖p.1.2.1‖ + δ_U < 1 / 2) ∧
      (∀ m (p : {p : SphereS2 × ClosedD2 | (m2.sym m).sphere.core p.1 = swarmV5FinalUCore fb k b p.2})
        (y' : ClosedD2), dist y' p.1.2 < δ_U → y' ∉ W_dodge) ∧
      (∀ m (p : {p : SphereS2 × ClosedD2 | (m2.sym m).sphere.core p.1 = swarmV5FinalUCore fb k b p.2})
        (h : swarmW09CM3HitsOnUA1 m2 k b) (t : Set.Icc (0 : ℝ) 1),
        let inv := Classical.choose (m2.sym_pair_fill_U m k b)
        3 * max (ρ_cap_max h.1.2.1) δ_U ≤
          dist (ψ.symm h.1.2.1.1) (closedD2SegPath p.1.2 (inv p).1.2 t).1) := by
  classical
  let H := swarmW09CM3HitsOnUA1 m2 k b
  let _ : Fintype H := (swarmV5FinalM3_A1_hits_on_U_finite m2 k b).fintype
  let mN : ℕ := Fintype.card H
  let eH : Fin mN ≃ H := (Fintype.equivFin H).symm
  let X : Fin mN → Euc 2 := fun i => (eH i).1.2.1.1
  have hX_inj : Function.Injective X := fun i j hij =>
    eH.injective (p6d_hit_on_U_uniq_x (Subtype.ext hij))
  let M_near := {m : fb.B.S3.S.κ |
    (Set.range (swarmV5FinalUCore fb k b) ∩ Set.range (m2.sym m).sphere.framing).Nonempty}
  let _ : Fintype M_near := (p6d_U_near_sym_finite m2 k b).fintype
  let SymHit (m : fb.B.S3.S.κ) := {p : SphereS2 × ClosedD2 |
    (m2.sym m).sphere.core p.1 = swarmV5FinalUCore fb k b p.2}
  let _ (m : fb.B.S3.S.κ) : Fintype (SymHit m) := (p6d_sym_U_hits_finite m2 m k b).fintype
  let P_sym := Σ m : M_near, SymHit m.1
  let eP : Fin (Fintype.card P_sym) ≃ P_sym := (Fintype.equivFin P_sym).symm
  let segs : Fin (Fintype.card P_sym) → Euc 2 × Euc 2 := fun j =>
    let m := (eP j).1.1
    let p := (eP j).2
    let inv := Classical.choose (m2.sym_pair_fill_U m k b)
    (p.1.2.1, (inv p).1.2.1)
  have hUSeg_cl : IsClosed (Subtype.val '' swarmV5FinalUSegSet fb k b) :=
    ((swarmV5FinalM3_isCompact_USegSet fb k b).image continuous_subtype_val).isClosed
  have hObs_cl : IsClosed ((discCoreMap4D (swarmW09CUDisc fb k b)) ⁻¹' fb.B.S3.pkg.bodyObstacle_v4) :=
    (p6d_isClosed_bodyObstacle_v4 fb).preimage
      (((swarmW09CUDisc fb k b).contMDiff_extMap.comp
        (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff).continuous)
  have hr_ex : ∀ i : Fin mN, ∃ ρ : ℝ, 0 < ρ ∧ ‖X i‖ + ρ < 1 / 2 ∧
      (∀ j : Fin mN, j ≠ i → ρ < dist (X i) (X j) / 3) ∧
      Disjoint (Metric.closedBall (X i) ρ) (Subtype.val '' swarmV5FinalUSegSet fb k b) ∧
      Disjoint (Metric.closedBall (X i) ρ)
        ((discCoreMap4D (swarmW09CUDisc fb k b)) ⁻¹' fb.B.S3.pkg.bodyObstacle_v4) ∧
      (∀ q : P_sym, ρ < dist (X i) q.2.1.2.1 / 2) := fun i => by
    have hlt : ‖X i‖ < 1 / 2 :=
      m2.cap_whitney_hit_lt_half k (eH i).1.1 b (eH i).1.2.1 (eH i).1.2.2 (eH i).2
    have hnot_seg : X i ∉ Subtype.val '' swarmV5FinalUSegSet fb k b := by
      rintro ⟨z, hz, hzEq⟩
      have hzeq : z = (eH i).1.2.1 := Subtype.ext hzEq
      exact m2.W'_avoid_U_segs k (eH i).1.1 b z hz
        ⟨(eH i).1.2.2, ((congrArg (swarmV5FinalUCore fb k b) hzeq).trans (eH i).2).symm⟩
    obtain ⟨r_seg, hrseg_pos, hrseg_sub⟩ :=
      Metric.isOpen_iff.mp hUSeg_cl.isOpen_compl (X i) hnot_seg
    have hnot_obs : X i ∉ (discCoreMap4D (swarmW09CUDisc fb k b)) ⁻¹' fb.B.S3.pkg.bodyObstacle_v4 := by
      change discCoreMap4D (swarmW09CUDisc fb k b) (eH i).1.2.1.1 ∉ fb.B.S3.pkg.bodyObstacle_v4
      rw [discCoreMap4D_eq_core, swarmW09CUDisc_core]
      exact swarmV5FinalM3_A1_hit_avoid_bodyObs m2 (eH i).2
    obtain ⟨r_obs, hrobs_pos, hrobs_sub⟩ :=
      Metric.isOpen_iff.mp hObs_cl.isOpen_compl (X i) hnot_obs
    let init := min ((1 / 2 - ‖X i‖) / 2) (min (r_seg / 2) (r_obs / 2))
    have hinit : 0 < init := lt_min (by linarith) (lt_min (half_pos hrseg_pos) (half_pos hrobs_pos))
    obtain ⟨r1, hr1_pos, hr1_le, hr1_all⟩ := swarmV5Seal_finset_fold_min_pos init
      (fun j : {j : Fin mN // j ≠ i} => dist (X i) (X j.1) / 4) hinit
      (fun j => by have := dist_pos.mpr (fun h => j.2 (hX_inj h).symm); linarith)
    obtain ⟨ρ, hρ_pos, hρ_le1, hρ_sym⟩ := swarmV5Seal_finset_fold_min_pos r1
      (fun q : P_sym => dist (X i) q.2.1.2.1 / 3) hr1_pos
      (fun q => by
        have hne : X i ≠ q.2.1.2.1 := fun h =>
          swarmV5FinalM3_A1_cap_avoid_sym_W'_inter m2 k (eH i).1.1 q.1.1 b (eH i).1.2.1
            (eH i).1.2.2 q.2.1.1 (eH i).2 (Subtype.ext h ▸ q.2.2.symm)
        have := dist_pos.mpr hne; linarith)
    have hρ_le : ρ ≤ init := hρ_le1.trans hr1_le
    refine ⟨ρ, hρ_pos, by have := hρ_le.trans (min_le_left _ _); linarith,
      fun j hji => lt_of_le_of_lt (hρ_le1.trans (hr1_all ⟨j, hji⟩)) (by
        have := dist_pos.mpr (fun h => hji (hX_inj h).symm); linarith),
      Set.disjoint_left.mpr fun u hu => hrseg_sub (Metric.mem_ball.mpr (by
        have h1 : dist u (X i) ≤ ρ := Metric.mem_closedBall.mp hu
        have h2 : ρ ≤ r_seg / 2 := hρ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
        linarith)),
      Set.disjoint_left.mpr fun u hu => hrobs_sub (Metric.mem_ball.mpr (by
        have h1 : dist u (X i) ≤ ρ := Metric.mem_closedBall.mp hu
        have h2 : ρ ≤ r_obs / 2 := hρ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
        linarith)),
      fun q => lt_of_le_of_lt (hρ_sym q) (by
        have hne : X i ≠ q.2.1.2.1 := fun h =>
          swarmV5FinalM3_A1_cap_avoid_sym_W'_inter m2 k (eH i).1.1 q.1.1 b (eH i).1.2.1
            (eH i).1.2.2 q.2.1.1 (eH i).2 (Subtype.ext h ▸ q.2.2.symm)
        have := dist_pos.mpr hne; linarith)⟩
  choose r_d hr_pos hr_half hr_sep hr_seg hr_obs hr_sym using hr_ex
  have hr_pw : Pairwise (fun i j => Disjoint (Metric.ball (X i) (r_d i)) (Metric.ball (X j) (r_d j))) := by
    intro i j hij; rw [Set.disjoint_left]; intro u hu1 hu2
    have d1 : dist u (X i) < r_d i := Metric.mem_ball.mp hu1
    have d2 : dist u (X j) < r_d j := Metric.mem_ball.mp hu2
    have h1 := hr_sep i j hij.symm
    have h2 := hr_sep j i hij
    rw [dist_comm (X j) (X i)] at h2
    have htri := dist_triangle (X i) u (X j)
    rw [dist_comm (X i) u] at htri; linarith [dist_nonneg (x := X i) (y := X j)]
  obtain ⟨ψ, hψ_cd, hψinv_cd, hψ_fix, hψ_in, hψ_mv⟩ :=
    swarmV5FinalM3_exists_dodge_diffeo X r_d hr_pos hr_pw segs
  let W_dodge : Set ClosedD2 := {z : ClosedD2 | ∃ i : Fin mN, z.1 ∈ Metric.closedBall (X i) (r_d i)}
  have hWd_cl_Euc : IsClosed (⋃ i : Fin mN, Metric.closedBall (X i) (r_d i)) :=
    isClosed_iUnion_of_finite fun i => Metric.isClosed_closedBall
  have hseg_dist_ex : ∀ i : Fin mN, ∃ d : ℝ, 0 < d ∧
      ∀ (j : Fin (Fintype.card P_sym)) (t : Set.Icc (0 : ℝ) 1),
        let m := (eP j).1.1
        let p := (eP j).2
        let inv := Classical.choose (m2.sym_pair_fill_U m k b)
        d ≤ dist (ψ.symm (X i)) (closedD2SegPath p.1.2 (inv p).1.2 t).1 := fun i => by
    have hone : ∀ j : Fin (Fintype.card P_sym), ∃ d : ℝ, 0 < d ∧
        ∀ t : Set.Icc (0 : ℝ) 1,
          let m := (eP j).1.1
          let p := (eP j).2
          let inv := Classical.choose (m2.sym_pair_fill_U m k b)
          d ≤ dist (ψ.symm (X i)) (closedD2SegPath p.1.2 (inv p).1.2 t).1 := fun j => by
      let m := (eP j).1.1
      let p := (eP j).2
      let inv := Classical.choose (m2.sym_pair_fill_U m k b)
      let S_j : Set (Euc 2) := Set.range (fun t : Set.Icc (0 : ℝ) 1 => (closedD2SegPath p.1.2 (inv p).1.2 t).1)
      have hSj_cl : IsClosed S_j :=
        (isCompact_range (continuous_subtype_val.comp (closedD2SegPath p.1.2 (inv p).1.2).continuous)).isClosed
      have hnot : ψ.symm (X i) ∉ S_j := by
        rintro ⟨t, ht⟩
        exact (hψ_mv i).2 j t.1 ht.symm
      obtain ⟨d, hd_pos, hd_sub⟩ := Metric.isOpen_iff.mp hSj_cl.isOpen_compl (ψ.symm (X i)) hnot
      refine ⟨d, hd_pos, fun t => ?_⟩
      dsimp only
      by_contra hlt; push Not at hlt
      exact hd_sub (Metric.mem_ball.mpr (by rw [dist_comm]; exact hlt)) ⟨t, rfl⟩
    choose dj hdj_pos hdj_spec using hone
    obtain ⟨d, hd_pos, _, hd_all⟩ := swarmV5Seal_finset_fold_min_pos 1 dj zero_lt_one hdj_pos
    exact ⟨d, hd_pos, fun j t => (hd_all j).trans (hdj_spec j t)⟩
  choose d_seg hdseg_pos hdseg_spec using hseg_dist_ex
  let ρ_cap_max : ClosedD2 → ℝ := fun x =>
    if hx : ∃ i : Fin mN, (eH i).1.2.1 = x then
      min (r_d hx.choose / 2) (d_seg hx.choose / 4)
    else 1
  have hρmax_pos : ∀ x, 0 < ρ_cap_max x := fun x => by
    dsimp only [ρ_cap_max]; split_ifs with hx
    · exact lt_min (half_pos (hr_pos hx.choose)) (div_pos (hdseg_pos hx.choose) (by norm_num))
    · exact zero_lt_one
  have hρmax_at : ∀ i : Fin mN, ρ_cap_max (eH i).1.2.1 = min (r_d i / 2) (d_seg i / 4) := fun i => by
    dsimp only [ρ_cap_max]
    split_ifs with hx
    · have heq : hx.choose = i := eH.injective (p6d_hit_on_U_uniq_x hx.choose_spec)
      rw [heq]
    · exact (hx ⟨i, rfl⟩).elim
  -- Pick `δ_U > 0`
  obtain ⟨δ1, hδ1_pos, _, hδ1_all⟩ := swarmV5Seal_finset_fold_min_pos 1
    (fun q : P_sym => (1 / 2 - ‖q.2.1.2.1‖) / 2) zero_lt_one
    (fun q => by have := (swarmV5FinalM3_A1_sym_hit_U_avoid_pole_and_outer m2 q.2.2).2; linarith)
  obtain ⟨δ2, hδ2_pos, hδ2_le1, hδ2_all⟩ := swarmV5Seal_finset_fold_min_pos δ1
    (fun p : P_sym × Fin mN => (dist (X p.2) p.1.2.1.2.1 - r_d p.2) / 2) hδ1_pos
    (fun p => by linarith [hr_sym p.2 p.1, hr_pos p.2])
  obtain ⟨δ_U, hδU_pos, hδU_le2, hδU_all⟩ := swarmV5Seal_finset_fold_min_pos δ2
    (fun i : Fin mN => d_seg i / 4) hδ2_pos
    (fun i => div_pos (hdseg_pos i) (by norm_num))
  have hδU_le1 : δ_U ≤ δ1 := hδU_le2.trans hδ2_le1
  have hmem_Mnear : ∀ m (p : SymHit m), m ∈ M_near := fun m p =>
    ⟨swarmV5FinalUCore fb k b p.1.2, ⟨p.1.2, rfl⟩, (m2.sym m).sphere.range_core_subset ⟨p.1.1, p.2⟩⟩
  refine ⟨ψ, ρ_cap_max, W_dodge, δ_U, ⟨hψ_cd, hψinv_cd⟩, ?_, hρmax_pos, ?_, ?_, ?_, ?_, ?_, ?_,
    hδU_pos, ?_, ?_, ?_⟩
  · intro u hu
    refine hψ_fix u fun i => ?_
    by_contra hlt; push Not at hlt
    have htri : ‖u‖ ≤ ‖X i‖ + ‖u - X i‖ := by simpa using norm_add_le (X i) (u - X i)
    linarith [hr_half i]
  · rw [Set.disjoint_left]; rintro _ ⟨z, ⟨i, hi⟩, rfl⟩ hobs
    have hmem : z.1 ∈ (discCoreMap4D (swarmW09CUDisc fb k b)) ⁻¹' fb.B.S3.pkg.bodyObstacle_v4 := by
      change discCoreMap4D (swarmW09CUDisc fb k b) z.1 ∈ fb.B.S3.pkg.bodyObstacle_v4
      rw [discCoreMap4D_eq_core, swarmW09CUDisc_core]; exact hobs
    exact Set.disjoint_left.mp (hr_obs i) hi hmem
  · rw [Set.disjoint_left]; rintro z ⟨i, hi⟩ hseg
    exact Set.disjoint_left.mp (hr_seg i) hi ⟨z, hseg, rfl⟩
  · intro z hz
    refine hψ_fix z.1 fun i => ?_
    by_contra hlt; push Not at hlt
    exact hz ⟨i, Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt.le)⟩
  · intro z hz
    have hnot : z.1 ∉ ⋃ i : Fin mN, Metric.closedBall (X i) (r_d i) := by
      intro hmem; obtain ⟨i, hi⟩ := mem_iUnion.mp hmem; exact hz ⟨i, hi⟩
    filter_upwards [hWd_cl_Euc.isOpen_compl.mem_nhds hnot] with u hu
    refine (hψ_fix u fun i => ?_).1
    by_contra hlt; push Not at hlt
    exact hu (mem_iUnion.mpr ⟨i, Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt.le)⟩)
  · intro z
    by_cases hall : ∀ i : Fin mN, r_d i ≤ ‖z.1 - X i‖
    · exact Or.inl (hψ_fix z.1 hall).1
    · push Not at hall; obtain ⟨i, hi⟩ := hall
      right; intro s
      have hz_in : z.1 ∈ Metric.ball (X i) (r_d i) := Metric.mem_ball.mpr (by rwa [dist_eq_norm])
      have hψ_in_i : ψ z.1 ∈ Metric.ball (X i) (r_d i) := (hψ_in i z.1 hz_in).1
      have hseg_b : (1 - s.1) • z.1 + s.1 • ψ z.1 ∈ Metric.closedBall (X i) (r_d i) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hrew : (1 - s.1) • z.1 + s.1 • ψ z.1 - X i =
            (1 - s.1) • (z.1 - X i) + s.1 • (ψ z.1 - X i) := by module
        rw [hrew]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr s.2.2), Real.norm_of_nonneg s.2.1]
        have h1 : ‖z.1 - X i‖ ≤ r_d i := by
          have := (Metric.mem_ball.mp hz_in).le; rwa [dist_eq_norm] at this
        have h2 : ‖ψ z.1 - X i‖ ≤ r_d i := by
          have := (Metric.mem_ball.mp hψ_in_i).le; rwa [dist_eq_norm] at this
        nlinarith [s.2.1, sub_nonneg.mpr s.2.2]
      have hmemD2 : (1 - s.1) • z.1 + s.1 • ψ z.1 ∈ ClosedD2 := by
        rw [mem_closedBall_zero_iff]
        have h1 : ‖(1 - s.1) • z.1 + s.1 • ψ z.1 - X i‖ ≤ r_d i := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hseg_b
        have h2 : ‖(1 - s.1) • z.1 + s.1 • ψ z.1‖ ≤ ‖X i‖ + ‖(1 - s.1) • z.1 + s.1 • ψ z.1 - X i‖ := by
          simpa using norm_add_le (X i) ((1 - s.1) • z.1 + s.1 • ψ z.1 - X i)
        linarith [hr_half i]
      exact ⟨⟨(1 - s.1) • z.1 + s.1 • ψ z.1, hmemD2⟩, ⟨i, hseg_b⟩, rfl⟩
  · intro h u hu
    let i := eH.symm h
    have hi_eq : (eH i).1.2.1 = h.1.2.1 := by simp [i]
    have hρ_eq : ρ_cap_max h.1.2.1 = min (r_d i / 2) (d_seg i / 4) := by rw [← hi_eq, hρmax_at i]
    have hu_d : dist u (ψ.symm (X i)) ≤ r_d i / 2 := by
      have h1 : dist u (ψ.symm h.1.2.1.1) ≤ ρ_cap_max h.1.2.1 := Metric.mem_closedBall.mp hu
      have h2 : X i = h.1.2.1.1 := congrArg Subtype.val hi_eq
      rw [h2]; exact h1.trans (hρ_eq ▸ min_le_left _ _)
    have hmv_d : dist (ψ.symm (X i)) (X i) < r_d i / 4 := Metric.mem_ball.mp (hψ_mv i).1
    have hu_ball : u ∈ Metric.closedBall (X i) (r_d i) :=
      Metric.mem_closedBall.mpr (by linarith [dist_triangle u (ψ.symm (X i)) (X i), hr_pos i])
    have hu_D2 : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
      have h1 : ‖u - X i‖ ≤ r_d i := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu_ball
      have h2 : ‖u‖ ≤ ‖X i‖ + ‖u - X i‖ := by simpa using norm_add_le (X i) (u - X i)
      linarith [hr_half i])
    exact ⟨⟨u, hu_D2⟩, ⟨i, hu_ball⟩, rfl⟩
  · intro m p
    let q : P_sym := ⟨⟨m, hmem_Mnear m p⟩, p⟩
    have h1 : δ_U ≤ (1 / 2 - ‖p.1.2.1‖) / 2 := hδU_le1.trans (hδ1_all q)
    have h2 : ‖p.1.2.1‖ < 1 / 2 := (swarmV5FinalM3_A1_sym_hit_U_avoid_pole_and_outer m2 p.2).2
    linarith
  · intro m p y' hy' ⟨i, hi⟩
    let q : P_sym := ⟨⟨m, hmem_Mnear m p⟩, p⟩
    have h1 : δ_U ≤ (dist (X i) p.1.2.1 - r_d i) / 2 := hδU_le2.trans (hδ2_all (q, i))
    have h2 : dist y'.1 (X i) ≤ r_d i := Metric.mem_closedBall.mp hi
    have h3 : dist y'.1 p.1.2.1 < δ_U := by simpa [Subtype.dist_eq] using hy'
    have htri := dist_triangle (X i) y'.1 p.1.2.1
    rw [dist_comm (X i) y'.1] at htri
    linarith [hr_sym i q, hr_pos i]
  · intro m p h t
    let i := eH.symm h
    let q : P_sym := ⟨⟨m, hmem_Mnear m p⟩, p⟩
    let j := eP.symm q
    have hi_eq : (eH i).1.2.1 = h.1.2.1 := by simp [i]
    have hρ_le : ρ_cap_max h.1.2.1 ≤ d_seg i / 4 := by
      rw [← hi_eq, hρmax_at i]; exact min_le_right _ _
    have hδ_le : δ_U ≤ d_seg i / 4 := hδU_all i
    have hseg := hdseg_spec i j t
    dsimp only at hseg
    have hj_eq : eP j = q := eP.apply_symm_apply q
    have hdist_eq : dist (ψ.symm (X i))
        (closedD2SegPath (eP j).2.1.2 (Classical.choose (m2.sym_pair_fill_U (eP j).1.1 k b) (eP j).2).1.2 t).1 =
        dist (ψ.symm h.1.2.1.1)
        (closedD2SegPath p.1.2 (Classical.choose (m2.sym_pair_fill_U m k b) p).1.2 t).1 := by
      have hXeq : X i = h.1.2.1.1 := congrArg Subtype.val hi_eq
      rw [hXeq]
      have hgen : ∀ q' : P_sym, q' = q →
          dist (ψ.symm h.1.2.1.1)
            (closedD2SegPath q'.2.1.2 (Classical.choose (m2.sym_pair_fill_U q'.1.1 k b) q'.2).1.2 t).1 =
          dist (ψ.symm h.1.2.1.1)
            (closedD2SegPath p.1.2 (Classical.choose (m2.sym_pair_fill_U m k b) p).1.2 t).1 := by
        rintro _ rfl; rfl
      exact hgen (eP j) hj_eq
    rw [hdist_eq] at hseg
    have hmax : max (ρ_cap_max h.1.2.1) δ_U ≤ d_seg i / 4 := max_le hρ_le hδ_le
    linarith [hdseg_pos i]

private lemma p6d_exists_cap_dodge_data_A1
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre) :
    Nonempty (SwarmW09CM3CapDodgeDataA1 fb pre m2) := by
  classical
  choose ψ ρ_cap_max W_dodge δ_U hcd hfix hρpos hobs hseg hWd_fix hWd_open hWd_seg
    hctr hδpos hδhalf hδWd hδseg
    using fun k b => p6d_exists_cap_dodge_single_A1 fb pre m2 k b
  let dodge : SwarmW09CM3CapDodgeA1 fb pre m2 :=
    { ψ := ψ, ψ_cd := hcd, ψ_fix_outer := hfix, ρ_cap_max := ρ_cap_max, ρ_cap_max_pos := hρpos }
  exact ⟨{
    dodge := dodge
    W_dodge := W_dodge
    W_dodge_avoid_bodyObs := hobs
    W_dodge_avoid_USeg := hseg
    ψ_fix_outside := hWd_fix
    ψ_open_fix_outside := hWd_open
    ψ_seg_in_Wd := fun k b z => (hWd_seg k b z).imp id fun h s => by
      obtain ⟨w, hw, hwEq⟩ := h s
      have heq : closedD2SegPath z ⟨dodge.ψ k b z.1, dodge.maps_closedD2 k b z⟩ s = w :=
        Subtype.ext hwEq.symm
      rwa [heq]
    ctr_ball_in_Wd := hctr
    δ_dodge_U := δ_U
    δ_dodge_U_pos := hδpos
    δ_dodge_U_lt_half := hδhalf
    δ_dodge_U_avoid_Wd := hδWd
    δ_dodge_U_seg_clear := hδseg
  }⟩

/-- Global per-sphere stability & Clause-6 upgrade tolerances `(δ_pt, ε_tol)` on `SwarmV5FinalM2_A1`. -/
private structure SwarmW09CM3GlobalTolerancesA1
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre)
    (dd : SwarmW09CM3CapDodgeDataA1 fb pre m2) where
  δ_pt : fb.B.S3.S.κ → ℝ
  ε_tol : fb.B.S3.S.κ → ℝ
  δ_pt_pos : ∀ l, 0 < δ_pt l
  ε_tol_pos : ∀ l, 0 < ε_tol l
  pole_clear_U : ∀ l k b (p : {p : SphereS2 × ClosedD2 |
      (m2.sym l).sphere.core p.1 = swarmV5FinalUCore fb k b p.2}),
    4 * δ_pt l ≤ dist p.1.1 symHitPole
  pole_clear_sym_left : ∀ l l' (p : {p : SphereS2 × SphereS2 |
      (l, p.1) ≠ (l', p.2) ∧ (m2.sym l).sphere.core p.1 = (m2.sym l').sphere.core p.2}),
    4 * δ_pt l ≤ dist p.1.1 symHitPole
  pole_clear_sym_right : ∀ l l' (p : {p : SphereS2 × SphereS2 |
      (l, p.1) ≠ (l', p.2) ∧ (m2.sym l).sphere.core p.1 = (m2.sym l').sphere.core p.2}),
    4 * δ_pt l' ≤ dist p.1.2 symHitPole
  δ_le_dodge_U : ∀ l k b,
    (Set.range (m2.sym l).sphere.framing ∩ Set.range (swarmV5FinalUCore fb k b)).Nonempty →
    δ_pt l ≤ dd.δ_dodge_U k b
  stab_U_sym : ∀ l k b (v : ClosedD2), ‖v.1‖ < ε_tol l →
    ∃ e : {p : ClosedD2 × SphereS2 | swarmV5FinalUCore fb k b p.1 = (m2.sym l).sphere.core p.2} ≃
          {q : ClosedD2 × SphereS2 | swarmV5FinalUCore fb k b q.1 = (m2.sym l).sphere.parallelPushoff v q.2},
      (∀ p, dist (e p).1.1 p.1.1 < δ_pt l ∧ dist (e p).1.2 p.1.2 < δ_pt l) ∧
      (∀ p,
        manifoldTransverseSign4D P.orient (discCoreMap4D (swarmW09CUDisc fb k b))
          (fun u => (m2.sym l).sphere.extMap (sphereLocalParam4D (e p).1.2 u, v.1))
          (e p).1.1.1 (sphereLocalCoord4D (e p).1.2) =
        manifoldTransverseSign4D P.orient (discCoreMap4D (swarmW09CUDisc fb k b))
          (sphereLocalCoreMap4D (m2.sym l).sphere p.1.2)
          p.1.1.1 (sphereLocalCoord4D p.1.2))
  stab_sym_ne : ∀ l₁ l₂, l₁ ≠ l₂ → ∀ (v₁ v₂ : ClosedD2), ‖v₁.1‖ < ε_tol l₁ → ‖v₂.1‖ < ε_tol l₂ →
    ∃ e : {p : SphereS2 × SphereS2 | (m2.sym l₁).sphere.core p.1 = (m2.sym l₂).sphere.core p.2} ≃
          {q : SphereS2 × SphereS2 | (m2.sym l₁).sphere.parallelPushoff v₁ q.1 = (m2.sym l₂).sphere.parallelPushoff v₂ q.2},
      (∀ p, dist (e p).1.1 p.1.1 < min (δ_pt l₁) (δ_pt l₂) ∧ dist (e p).1.2 p.1.2 < min (δ_pt l₁) (δ_pt l₂)) ∧
      (∀ p,
        manifoldTransverseSign4D P.orient
          (fun u => (m2.sym l₁).sphere.extMap (sphereLocalParam4D (e p).1.1 u, v₁.1))
          (fun u => (m2.sym l₂).sphere.extMap (sphereLocalParam4D (e p).1.2 u, v₂.1))
          (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
        manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (m2.sym l₁).sphere p.1.1)
          (sphereLocalCoreMap4D (m2.sym l₂).sphere p.1.2)
          (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))
  stab_sym_same_ne : ∀ l (v₁ v₂ : ClosedD2), ‖v₁.1‖ < ε_tol l → ‖v₂.1‖ < ε_tol l → v₁ ≠ v₂ →
    ∃ e : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (m2.sym l).sphere.core p.1 = (m2.sym l).sphere.core p.2} ≃
          {q : SphereS2 × SphereS2 | (m2.sym l).sphere.parallelPushoff v₁ q.1 = (m2.sym l).sphere.parallelPushoff v₂ q.2},
      (∀ p, dist (e p).1.1 p.1.1 < δ_pt l ∧ dist (e p).1.2 p.1.2 < δ_pt l) ∧
      (∀ p,
        manifoldTransverseSign4D P.orient
          (fun u => (m2.sym l).sphere.extMap (sphereLocalParam4D (e p).1.1 u, v₁.1))
          (fun u => (m2.sym l).sphere.extMap (sphereLocalParam4D (e p).1.2 u, v₂.1))
          (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
        manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (m2.sym l).sphere p.1.1)
          (sphereLocalCoreMap4D (m2.sym l).sphere p.1.2)
          (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))
  stab_sym_same_eq : ∀ l (v : ClosedD2), ‖v.1‖ < ε_tol l →
    ∃ e : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (m2.sym l).sphere.core p.1 = (m2.sym l).sphere.core p.2} ≃
          {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (m2.sym l).sphere.parallelPushoff v q.1 = (m2.sym l).sphere.parallelPushoff v q.2},
      (∀ p, dist (e p).1.1 p.1.1 < δ_pt l ∧ dist (e p).1.2 p.1.2 < δ_pt l) ∧
      (∀ p,
        manifoldTransverseSign4D P.orient
          (fun u => (m2.sym l).sphere.extMap (sphereLocalParam4D (e p).1.1 u, v.1))
          (fun u => (m2.sym l).sphere.extMap (sphereLocalParam4D (e p).1.2 u, v.1))
          (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
        manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (m2.sym l).sphere p.1.1)
          (sphereLocalCoreMap4D (m2.sym l).sphere p.1.2)
          (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))
  upgrade_sym_U : ∀ l k b (p : {p : SphereS2 × ClosedD2 |
      (m2.sym l).sphere.core p.1 = swarmV5FinalUCore fb k b p.2}),
    let inv := Classical.choose (m2.sym_pair_fill_U l k b)
    ∀ (v : ClosedD2) (u_g : SphereS2) (flip_b : Bool)
      (f g : C(ClosedD2, M)) (x₁ x₂ y₁' y₂' : ClosedD2) (w₁ w₂ : Euc 2)
      (ψ : C(ClosedD2, ClosedD2)) (hf₁ : f x₁ = g y₁') (hf₂ : f x₂ = g y₂'),
      ‖v.1‖ < ε_tol l → dist u_g symHitPole < δ_pt l →
      dist (swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g w₁)) p.1.1 < δ_pt l →
      dist (swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g w₂)) (inv p).1.1 < δ_pt l →
      dist y₁' p.1.2 < δ_pt l → dist y₂' (inv p).1.2 < δ_pt l →
      ψ y₁' = y₁' → ψ y₂' = y₂' →
      (∀ z : ClosedD2, ψ z = z ∨ ∀ s : Set.Icc (0 : ℝ) 1, closedD2SegPath z (ψ z) s ∈ dd.W_dodge k b) →
      (∀ t : Set.Icc (0 : ℝ) 1, f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
        (m2.sym l).sphere.parallelPushoff v (swarmW12SphereFlipHomeo u_g flip_b
          (swarmW10StereoAtInv u_g ((1 - t.1) • w₁ + t.1 • w₂)))) →
      (∀ t : Set.Icc (0 : ℝ) 1, g (closedD2Seg y₁' y₂' t.1 t.2.1 t.2.2) =
        swarmV5FinalUCore fb k b (ψ (closedD2SegPath y₁' y₂' t))) →
      ∃ D₁ : C(ClosedD2, M),
        (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁' y₂' hf₁ hf₂ z) ∧
        Disjoint (Set.range D₁) fb.B.S3.pkg.bodyObstacle_v4 ∧ HasControlDiameter r η_fill (Set.range D₁)
  upgrade_sym_sym : ∀ l₁ l₂ (p : {p : SphereS2 × SphereS2 |
      (l₁, p.1) ≠ (l₂, p.2) ∧ (m2.sym l₁).sphere.core p.1 = (m2.sym l₂).sphere.core p.2}),
    let inv := Classical.choose (m2.sym_pair_fill_sym l₁ l₂)
    ∀ (v₁ v₂ : ClosedD2) (u_g1 u_g2 : SphereS2) (flip₁ flip₂ : Bool)
      (f g : C(ClosedD2, M)) (x₁ x₂ y₁ y₂ : ClosedD2) (w₁ w₂ z₁ z₂ : Euc 2)
      (hf₁ : f x₁ = g y₁) (hf₂ : f x₂ = g y₂),
      ‖v₁.1‖ < ε_tol l₁ → ‖v₂.1‖ < ε_tol l₂ →
      dist u_g1 symHitPole < δ_pt l₁ → dist u_g2 symHitPole < δ_pt l₂ →
      dist (swarmW12SphereFlipHomeo u_g1 flip₁ (swarmW10StereoAtInv u_g1 w₁)) p.1.1 < δ_pt l₁ →
      dist (swarmW12SphereFlipHomeo u_g1 flip₁ (swarmW10StereoAtInv u_g1 w₂)) (inv p).1.1 < δ_pt l₁ →
      dist (swarmW12SphereFlipHomeo u_g2 flip₂ (swarmW10StereoAtInv u_g2 z₁)) p.1.2 < δ_pt l₂ →
      dist (swarmW12SphereFlipHomeo u_g2 flip₂ (swarmW10StereoAtInv u_g2 z₂)) (inv p).1.2 < δ_pt l₂ →
      (∀ t : Set.Icc (0 : ℝ) 1, f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
        (m2.sym l₁).sphere.parallelPushoff v₁ (swarmW12SphereFlipHomeo u_g1 flip₁
          (swarmW10StereoAtInv u_g1 ((1 - t.1) • w₁ + t.1 • w₂)))) →
      (∀ t : Set.Icc (0 : ℝ) 1, g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2) =
        (m2.sym l₂).sphere.parallelPushoff v₂ (swarmW12SphereFlipHomeo u_g2 flip₂
          (swarmW10StereoAtInv u_g2 ((1 - t.1) • z₁ + t.1 • z₂)))) →
      ∃ D₁ : C(ClosedD2, M),
        (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁ y₂ hf₁ hf₂ z) ∧
        Disjoint (Set.range D₁) fb.B.S3.pkg.bodyObstacle_v4 ∧ HasControlDiameter r η_fill (Set.range D₁)

set_option maxHeartbeats 800000 in
private lemma p6d_exists_global_tolerances_A1
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre)
    (dd : SwarmW09CM3CapDodgeDataA1 fb pre m2) :
    Nonempty (SwarmW09CM3GlobalTolerancesA1 fb pre m2 dd) := by
  classical
  have hObs_cl : IsClosed fb.B.S3.pkg.bodyObstacle_v4 := p6d_isClosed_bodyObstacle_v4 fb
  -- Step 1: Collect upgrade tolerances `(δ_pt, δ_v)` for every `(l, k, b, p)` and `(l₁, l₂, p)`
  have hup_SU : ∀ l k b (p : {p : SphereS2 × ClosedD2 |
      (m2.sym l).sphere.core p.1 = swarmV5FinalUCore fb k b p.2}),
      ∃ (δp δv : ℝ), 0 < δp ∧ 0 < δv ∧
        let inv := Classical.choose (m2.sym_pair_fill_U l k b)
        ∀ (v : ClosedD2) (u_g : SphereS2) (flip_b : Bool)
          (f g : C(ClosedD2, M)) (x₁ x₂ y₁' y₂' : ClosedD2) (w₁ w₂ : Euc 2)
          (ψ : C(ClosedD2, ClosedD2)) (hf₁ : f x₁ = g y₁') (hf₂ : f x₂ = g y₂'),
          ‖v.1‖ < δv → dist u_g symHitPole < δp →
          dist (swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g w₁)) p.1.1 < δp →
          dist (swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g w₂)) (inv p).1.1 < δp →
          dist y₁' p.1.2 < δp → dist y₂' (inv p).1.2 < δp →
          ψ y₁' = y₁' → ψ y₂' = y₂' →
          (∀ z : ClosedD2, ψ z = z ∨ ∀ s : Set.Icc (0 : ℝ) 1, closedD2SegPath z (ψ z) s ∈ dd.W_dodge k b) →
          (∀ t : Set.Icc (0 : ℝ) 1, f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
            (m2.sym l).sphere.parallelPushoff v (swarmW12SphereFlipHomeo u_g flip_b
              (swarmW10StereoAtInv u_g ((1 - t.1) • w₁ + t.1 • w₂)))) →
          (∀ t : Set.Icc (0 : ℝ) 1, g (closedD2Seg y₁' y₂' t.1 t.2.1 t.2.2) =
            swarmV5FinalUCore fb k b (ψ (closedD2SegPath y₁' y₂' t))) →
          ∃ D₁ : C(ClosedD2, M),
            (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁' y₂' hf₁ hf₂ z) ∧
            Disjoint (Set.range D₁) fb.B.S3.pkg.bodyObstacle_v4 ∧ HasControlDiameter r η_fill (Set.range D₁) := by
    intro l k b p
    have hspec := Classical.choose_spec (m2.sym_pair_fill_U l k b)
    obtain ⟨γS, D₀, hγ0, hγ1, hγ_ne, hD₀_bdy, hD₀_av, hD₀_sm⟩ := hspec.2.2.2 p
    have hG_sm : HasControlDiameter r (swarmW12FineFillRadius η_fill)
        (Set.range (swarmW09CM3SymObsA1 m2 l).framing) := m2.sym_small_fineFill l
    have hG_av : Disjoint (Set.range (swarmW09CM3SymObsA1 m2 l).framing) fb.B.S3.pkg.bodyObstacle_v4 :=
      m2.sym_avoid_bodyObs l
    have hWd_av : Disjoint ((swarmW09CUDisc fb k b).core '' dd.W_dodge k b) fb.B.S3.pkg.bodyObstacle_v4 := by
      rw [swarmW09CUDisc_core]; exact dd.W_dodge_avoid_bodyObs k b
    obtain ⟨δp, δv, hδp, hδv, hup⟩ := swarmV5FinalM3_upgrade_sym_disc_fill η_fill P.continuous_r hObs_cl
      (swarmW09CM3SymObsA1 m2 l) (swarmW09CUDisc fb k b) hG_sm (p6d_U_small_fineFill fb k b)
      hG_av (dd.W_dodge k b) hWd_av p.1.1 (Classical.choose (m2.sym_pair_fill_U l k b) p).1.1
      p.1.2 (Classical.choose (m2.sym_pair_fill_U l k b) p).1.2
      (by rw [swarmW09CUDisc_core]; exact p.2)
      (by rw [swarmW09CUDisc_core]; exact (Classical.choose (m2.sym_pair_fill_U l k b) p).2)
      γS hγ0 hγ1 hγ_ne D₀
      (fun z => by rw [hD₀_bdy z, swarmW09CUDisc_core]; rfl) hD₀_av hD₀_sm
    refine ⟨δp, δv, hδp, hδv, fun v u_g flip_b f g x₁ x₂ y₁' y₂' w₁ w₂ ψ hf₁ hf₂ hv hu hp1 hp2 hy1 hy2 hψ1 hψ2 hψc hf hg => ?_⟩
    exact hup v u_g flip_b f g x₁ x₂ y₁' y₂' w₁ w₂ ψ hf₁ hf₂ hv hu hp1 hp2 hy1 hy2 hψ1 hψ2 hψc hf
      (fun t => by rw [swarmW09CUDisc_core]; exact hg t)
  choose δp_SU δv_SU hδp_SU hδv_SU hup_SU_spec using hup_SU
  have hup_SS : ∀ l₁ l₂ (p : {p : SphereS2 × SphereS2 |
      (l₁, p.1) ≠ (l₂, p.2) ∧ (m2.sym l₁).sphere.core p.1 = (m2.sym l₂).sphere.core p.2}),
      ∃ (δp δv : ℝ), 0 < δp ∧ 0 < δv ∧
        let inv := Classical.choose (m2.sym_pair_fill_sym l₁ l₂)
        ∀ (v₁ v₂ : ClosedD2) (u_g1 u_g2 : SphereS2) (flip₁ flip₂ : Bool)
          (f g : C(ClosedD2, M)) (x₁ x₂ y₁ y₂ : ClosedD2) (w₁ w₂ z₁ z₂ : Euc 2)
          (hf₁ : f x₁ = g y₁) (hf₂ : f x₂ = g y₂),
          ‖v₁.1‖ < δv → ‖v₂.1‖ < δv →
          dist u_g1 symHitPole < δp → dist u_g2 symHitPole < δp →
          dist (swarmW12SphereFlipHomeo u_g1 flip₁ (swarmW10StereoAtInv u_g1 w₁)) p.1.1 < δp →
          dist (swarmW12SphereFlipHomeo u_g1 flip₁ (swarmW10StereoAtInv u_g1 w₂)) (inv p).1.1 < δp →
          dist (swarmW12SphereFlipHomeo u_g2 flip₂ (swarmW10StereoAtInv u_g2 z₁)) p.1.2 < δp →
          dist (swarmW12SphereFlipHomeo u_g2 flip₂ (swarmW10StereoAtInv u_g2 z₂)) (inv p).1.2 < δp →
          (∀ t : Set.Icc (0 : ℝ) 1, f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
            (m2.sym l₁).sphere.parallelPushoff v₁ (swarmW12SphereFlipHomeo u_g1 flip₁
              (swarmW10StereoAtInv u_g1 ((1 - t.1) • w₁ + t.1 • w₂)))) →
          (∀ t : Set.Icc (0 : ℝ) 1, g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2) =
            (m2.sym l₂).sphere.parallelPushoff v₂ (swarmW12SphereFlipHomeo u_g2 flip₂
              (swarmW10StereoAtInv u_g2 ((1 - t.1) • z₁ + t.1 • z₂)))) →
          ∃ D₁ : C(ClosedD2, M),
            (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁ y₂ hf₁ hf₂ z) ∧
            Disjoint (Set.range D₁) fb.B.S3.pkg.bodyObstacle_v4 ∧ HasControlDiameter r η_fill (Set.range D₁) := by
    intro l₁ l₂ p
    have hspec := Classical.choose_spec (m2.sym_pair_fill_sym l₁ l₂)
    obtain ⟨γ1, γ2, D₀, hγ10, hγ11, hγ20, hγ21, hγ1_ne, hγ2_ne, hD₀_bdy, hD₀_av, hD₀_sm⟩ := hspec.2.2.2 p
    exact swarmV5FinalM3_upgrade_sym_sym_fill η_fill P.continuous_r hObs_cl
      (m2.sym l₁).sphere (m2.sym l₂).sphere (m2.sym_small_fineFill l₁) (m2.sym_small_fineFill l₂)
      (m2.sym_avoid_bodyObs l₁) (m2.sym_avoid_bodyObs l₂)
      p.1.1 (Classical.choose (m2.sym_pair_fill_sym l₁ l₂) p).1.1
      p.1.2 (Classical.choose (m2.sym_pair_fill_sym l₁ l₂) p).1.2
      p.2.2 (Classical.choose (m2.sym_pair_fill_sym l₁ l₂) p).2.2
      γ1 γ2 hγ10 hγ11 hγ20 hγ21 hγ1_ne hγ2_ne D₀ hD₀_bdy hD₀_av hD₀_sm
  choose δp_SS δv_SS hδp_SS hδv_SS hup_SS_spec using hup_SS
  -- Step 2: Per-sphere `δ_pt l > 0`
  have hδpt_ex : ∀ l : fb.B.S3.S.κ, ∃ δ : ℝ, 0 < δ ∧
      (∀ k b (p : {p : SphereS2 × ClosedD2 | (m2.sym l).sphere.core p.1 = swarmV5FinalUCore fb k b p.2}),
        4 * δ ≤ dist p.1.1 symHitPole ∧ δ ≤ δp_SU l k b p) ∧
      (∀ k b, (Set.range (m2.sym l).sphere.framing ∩ Set.range (swarmV5FinalUCore fb k b)).Nonempty →
        δ ≤ dd.δ_dodge_U k b) ∧
      (∀ l' (p : {p : SphereS2 × SphereS2 | (l, p.1) ≠ (l', p.2) ∧
          (m2.sym l).sphere.core p.1 = (m2.sym l').sphere.core p.2}),
        4 * δ ≤ dist p.1.1 symHitPole ∧ δ ≤ δp_SS l l' p) ∧
      (∀ l' (p : {p : SphereS2 × SphereS2 | (l', p.1) ≠ (l, p.2) ∧
          (m2.sym l').sphere.core p.1 = (m2.sym l).sphere.core p.2}),
        4 * δ ≤ dist p.1.2 symHitPole ∧ δ ≤ δp_SS l' l p) := fun l => by
    let NearU := {p : fb.B.S3.S.κ × Bool |
      (Set.range (m2.sym l).sphere.framing ∩ Set.range (swarmV5FinalUCore fb p.1 p.2)).Nonempty}
    let _ : Fintype NearU := (p6d_sym_near_U_finite m2 l).fintype
    let NearS := {l' : fb.B.S3.S.κ |
      (Set.range (m2.sym l).sphere.framing ∩ Set.range (m2.sym l').sphere.framing).Nonempty}
    let _ : Fintype NearS := (p6d_sym_near_sym_finite m2 l).fintype
    let _ (q : NearU) : Fintype {p : SphereS2 × ClosedD2 |
      (m2.sym l).sphere.core p.1 = swarmV5FinalUCore fb q.1.1 q.1.2 p.2} :=
      (p6d_sym_U_hits_finite m2 l q.1.1 q.1.2).fintype
    let _ (q : NearS) : Fintype {p : SphereS2 × SphereS2 |
      (l, p.1) ≠ (q.1, p.2) ∧ (m2.sym l).sphere.core p.1 = (m2.sym q.1).sphere.core p.2} :=
      (p6d_sym_sym_hits_finite m2 l q.1).fintype
    let _ (q : NearS) : Fintype {p : SphereS2 × SphereS2 |
      (q.1, p.1) ≠ (l, p.2) ∧ (m2.sym q.1).sphere.core p.1 = (m2.sym l).sphere.core p.2} :=
      (p6d_sym_sym_hits_finite m2 q.1 l).fintype
    obtain ⟨d1, hd1_pos, _, hd1_all⟩ := swarmV5Seal_finset_fold_min_pos 1
      (fun q : NearU => dd.δ_dodge_U q.1.1 q.1.2) zero_lt_one (fun q => dd.δ_dodge_U_pos q.1.1 q.1.2)
    obtain ⟨d2, hd2_pos, hd2_le1, hd2_all⟩ := swarmV5Seal_finset_fold_min_pos d1
      (fun qp : Σ q : NearU, {p : SphereS2 × ClosedD2 |
          (m2.sym l).sphere.core p.1 = swarmV5FinalUCore fb q.1.1 q.1.2 p.2} =>
        min (dist qp.2.1.1 symHitPole / 4) (δp_SU l qp.1.1.1 qp.1.1.2 qp.2))
      hd1_pos (fun qp => lt_min
        (div_pos (dist_pos.mpr (swarmV5FinalM3_A1_sym_hit_U_avoid_pole_and_outer m2 qp.2.2).1) (by norm_num))
        (hδp_SU l qp.1.1.1 qp.1.1.2 qp.2))
    obtain ⟨d3, hd3_pos, hd3_le2, hd3_all⟩ := swarmV5Seal_finset_fold_min_pos d2
      (fun qp : Σ q : NearS, {p : SphereS2 × SphereS2 |
          (l, p.1) ≠ (q.1, p.2) ∧ (m2.sym l).sphere.core p.1 = (m2.sym q.1).sphere.core p.2} =>
        min (dist qp.2.1.1 symHitPole / 4) (δp_SS l qp.1.1 qp.2))
      hd2_pos (fun qp => lt_min
        (div_pos (dist_pos.mpr fun h => swarmV5FinalM3_A1_sym_hit_pole_avoid_sym m2
          (h ▸ qp.2.2.1) (h ▸ qp.2.2.2)) (by norm_num))
        (hδp_SS l qp.1.1 qp.2))
    obtain ⟨δ, hδ_pos, hδ_le3, hδ_all⟩ := swarmV5Seal_finset_fold_min_pos d3
      (fun qp : Σ q : NearS, {p : SphereS2 × SphereS2 |
          (q.1, p.1) ≠ (l, p.2) ∧ (m2.sym q.1).sphere.core p.1 = (m2.sym l).sphere.core p.2} =>
        min (dist qp.2.1.2 symHitPole / 4) (δp_SS qp.1.1 l qp.2))
      hd3_pos (fun qp => lt_min
        (div_pos (dist_pos.mpr fun h => swarmV5FinalM3_A1_sym_hit_pole_avoid_sym m2
          (Ne.symm (h ▸ qp.2.2.1)) (h ▸ qp.2.2.2.symm)) (by norm_num))
        (hδp_SS qp.1.1 l qp.2))
    refine ⟨δ, hδ_pos, ?_, ?_, ?_, ?_⟩
    · intro k b p
      have hne : (k, b) ∈ NearU := ⟨(m2.sym l).sphere.core p.1.1,
        (m2.sym l).sphere.range_core_subset ⟨p.1.1, rfl⟩, ⟨p.1.2, p.2.symm⟩⟩
      have h := (hδ_le3.trans hd3_le2).trans (hd2_all ⟨⟨(k, b), hne⟩, p⟩)
      exact ⟨by linarith [h.trans (min_le_left _ _)], h.trans (min_le_right _ _)⟩
    · intro k b hne
      exact ((hδ_le3.trans hd3_le2).trans hd2_le1).trans (hd1_all ⟨(k, b), hne⟩)
    · intro l' p
      have hne : l' ∈ NearS := ⟨(m2.sym l).sphere.core p.1.1,
        (m2.sym l).sphere.range_core_subset ⟨p.1.1, rfl⟩,
        (m2.sym l').sphere.range_core_subset ⟨p.1.2, p.2.2.symm⟩⟩
      have h := hδ_le3.trans (hd3_all ⟨⟨l', hne⟩, p⟩)
      exact ⟨by linarith [h.trans (min_le_left _ _)], h.trans (min_le_right _ _)⟩
    · intro l' p
      have hne : l' ∈ NearS := ⟨(m2.sym l').sphere.core p.1.1,
        (m2.sym l).sphere.range_core_subset ⟨p.1.2, p.2.2.symm⟩,
        (m2.sym l').sphere.range_core_subset ⟨p.1.1, rfl⟩⟩
      have h := hδ_all ⟨⟨l', hne⟩, p⟩
      exact ⟨by linarith [h.trans (min_le_left _ _)], h.trans (min_le_right _ _)⟩
  choose δ_pt hδpt_pos hδpt_U hδpt_dodge hδpt_SL hδpt_SR using hδpt_ex
  -- Step 3: Collect stability radii `ε_U`, `ε_SS_ne`, `ε_SS_same` at `δ_pt`
  have hst_U : ∀ l k b, ∃ ε : ℝ, 0 < ε ∧
      ∀ v : ClosedD2, ‖v.1‖ < ε →
        ∃ e : {p : ClosedD2 × SphereS2 | swarmV5FinalUCore fb k b p.1 = (m2.sym l).sphere.core p.2} ≃
              {q : ClosedD2 × SphereS2 | swarmV5FinalUCore fb k b q.1 = (m2.sym l).sphere.parallelPushoff v q.2},
          (∀ p, dist (e p).1.1 p.1.1 < δ_pt l ∧ dist (e p).1.2 p.1.2 < δ_pt l) ∧
          (∀ p,
            manifoldTransverseSign4D P.orient (discCoreMap4D (swarmW09CUDisc fb k b))
              (fun u => (m2.sym l).sphere.extMap (sphereLocalParam4D (e p).1.2 u, v.1))
              (e p).1.1.1 (sphereLocalCoord4D (e p).1.2) =
            manifoldTransverseSign4D P.orient (discCoreMap4D (swarmW09CUDisc fb k b))
              (sphereLocalCoreMap4D (m2.sym l).sphere p.1.2)
              p.1.1.1 (sphereLocalCoord4D p.1.2)) := fun l k b => by
    obtain ⟨_, ε, hε, _, hspec⟩ := swarmV5FinalM3_disc_sphere_constPushoff_stability P.orient
      (swarmW09CUDisc fb k b) (swarmW09CM3SymObsA1 m2 l)
      (fun x u hEq => by
        rw [swarmW09CUDisc_core] at hEq
        linarith [(swarmV5FinalM3_A1_sym_hit_U_avoid_pole_and_outer m2 hEq.symm).2])
      (fun x u hEq => by
        rw [swarmW09CUDisc_core] at hEq
        exact p6d_U_sym_local_sign_ne m2 l k b x u hEq)
      (hδpt_pos l)
    refine ⟨ε, hε, fun v hv => ?_⟩
    obtain ⟨e, hdist, hsgn⟩ := hspec v hv
    have hcore : (swarmW09CUDisc fb k b).core = swarmV5FinalUCore fb k b := swarmW09CUDisc_core fb k b
    have hiff1 : ∀ x : ClosedD2 × SphereS2,
        (swarmW09CUDisc fb k b).core x.1 = (swarmW09CM3SymObsA1 m2 l).core x.2 ↔
        swarmV5FinalUCore fb k b x.1 = (m2.sym l).sphere.core x.2 := fun x => by
      change (swarmW09CUDisc fb k b).core x.1 = (m2.sym l).sphere.core x.2 ↔ _; rw [hcore]
    have hiff2 : ∀ x : ClosedD2 × SphereS2,
        (swarmW09CUDisc fb k b).core x.1 = (swarmW09CM3SymObsA1 m2 l).parallelPushoff v x.2 ↔
        swarmV5FinalUCore fb k b x.1 = (m2.sym l).sphere.parallelPushoff v x.2 := fun x => by
      change (swarmW09CUDisc fb k b).core x.1 = (m2.sym l).sphere.parallelPushoff v x.2 ↔ _; rw [hcore]
    let e' : {p : ClosedD2 × SphereS2 | swarmV5FinalUCore fb k b p.1 = (m2.sym l).sphere.core p.2} ≃
             {q : ClosedD2 × SphereS2 | swarmV5FinalUCore fb k b q.1 = (m2.sym l).sphere.parallelPushoff v q.2} :=
      { toFun := fun p => ⟨(e ⟨p.1, (hiff1 p.1).mpr p.2⟩).1, (hiff2 _).mp (e ⟨p.1, (hiff1 p.1).mpr p.2⟩).2⟩
        invFun := fun q => ⟨(e.symm ⟨q.1, (hiff2 q.1).mpr q.2⟩).1, (hiff1 _).mp (e.symm ⟨q.1, (hiff2 q.1).mpr q.2⟩).2⟩
        left_inv := fun p => Subtype.ext (by
          dsimp only
          have h1 : (⟨(e ⟨p.1, (hiff1 p.1).mpr p.2⟩).1,
              (hiff2 _).mpr ((hiff2 _).mp (e ⟨p.1, (hiff1 p.1).mpr p.2⟩).2)⟩ :
              {q : ClosedD2 × SphereS2 | (swarmW09CUDisc fb k b).core q.1 = (swarmW09CM3SymObsA1 m2 l).parallelPushoff v q.2}) =
              e ⟨p.1, (hiff1 p.1).mpr p.2⟩ := Subtype.ext rfl
          rw [h1, e.symm_apply_apply])
        right_inv := fun q => Subtype.ext (by
          dsimp only
          have h1 : (⟨(e.symm ⟨q.1, (hiff2 q.1).mpr q.2⟩).1,
              (hiff1 _).mpr ((hiff1 _).mp (e.symm ⟨q.1, (hiff2 q.1).mpr q.2⟩).2)⟩ :
              {p : ClosedD2 × SphereS2 | (swarmW09CUDisc fb k b).core p.1 = (swarmW09CM3SymObsA1 m2 l).core p.2}) =
              e.symm ⟨q.1, (hiff2 q.1).mpr q.2⟩ := Subtype.ext rfl
          rw [h1, e.apply_symm_apply]) }
    exact ⟨e', fun p => hdist ⟨p.1, (hiff1 p.1).mpr p.2⟩,
      fun p => hsgn ⟨p.1, (hiff1 p.1).mpr p.2⟩⟩
  choose ε_U hεU_pos hst_U_spec using hst_U
  have hst_Sne : ∀ l₁ l₂, ∃ ε : ℝ, 0 < ε ∧
      (l₁ ≠ l₂ → ∀ (v₁ v₂ : ClosedD2), ‖v₁.1‖ < ε → ‖v₂.1‖ < ε →
        ∃ e : {p : SphereS2 × SphereS2 | (m2.sym l₁).sphere.core p.1 = (m2.sym l₂).sphere.core p.2} ≃
              {q : SphereS2 × SphereS2 | (m2.sym l₁).sphere.parallelPushoff v₁ q.1 = (m2.sym l₂).sphere.parallelPushoff v₂ q.2},
          (∀ p, dist (e p).1.1 p.1.1 < min (δ_pt l₁) (δ_pt l₂) ∧ dist (e p).1.2 p.1.2 < min (δ_pt l₁) (δ_pt l₂)) ∧
          (∀ p,
            manifoldTransverseSign4D P.orient
              (fun u => (m2.sym l₁).sphere.extMap (sphereLocalParam4D (e p).1.1 u, v₁.1))
              (fun u => (m2.sym l₂).sphere.extMap (sphereLocalParam4D (e p).1.2 u, v₂.1))
              (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
            manifoldTransverseSign4D P.orient
              (sphereLocalCoreMap4D (m2.sym l₁).sphere p.1.1)
              (sphereLocalCoreMap4D (m2.sym l₂).sphere p.1.2)
              (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))) := fun l₁ l₂ => by
    by_cases hne : l₁ = l₂
    · exact ⟨1, zero_lt_one, fun h => (h hne).elim⟩
    · obtain ⟨_, ε, hε, _, hspec⟩ := swarmW10_twoSphere_constPushoff_stability_ne P.orient
        (m2.sym l₁).sphere (m2.sym l₂).sphere
        (fun u₁ u₂ hEq => p6d_sym_sym_local_sign_ne m2 l₁ l₂ u₁ u₂ (fun h => hne (Prod.mk.inj h).1) hEq)
        (lt_min (hδpt_pos l₁) (hδpt_pos l₂))
      exact ⟨ε, hε, fun _ => hspec⟩
  choose ε_Sne hεSne_pos hst_Sne_spec using hst_Sne
  have hst_Ssame : ∀ l, ∃ ε : ℝ, 0 < ε ∧
      (∀ (v₁ v₂ : ClosedD2), ‖v₁.1‖ < ε → ‖v₂.1‖ < ε → v₁ ≠ v₂ →
        ∃ e : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (m2.sym l).sphere.core p.1 = (m2.sym l).sphere.core p.2} ≃
              {q : SphereS2 × SphereS2 | (m2.sym l).sphere.parallelPushoff v₁ q.1 = (m2.sym l).sphere.parallelPushoff v₂ q.2},
          (∀ p, dist (e p).1.1 p.1.1 < δ_pt l ∧ dist (e p).1.2 p.1.2 < δ_pt l) ∧
          (∀ p,
            manifoldTransverseSign4D P.orient
              (fun u => (m2.sym l).sphere.extMap (sphereLocalParam4D (e p).1.1 u, v₁.1))
              (fun u => (m2.sym l).sphere.extMap (sphereLocalParam4D (e p).1.2 u, v₂.1))
              (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
            manifoldTransverseSign4D P.orient
              (sphereLocalCoreMap4D (m2.sym l).sphere p.1.1)
              (sphereLocalCoreMap4D (m2.sym l).sphere p.1.2)
              (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))) ∧
      (∀ (v : ClosedD2), ‖v.1‖ < ε →
        ∃ e : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (m2.sym l).sphere.core p.1 = (m2.sym l).sphere.core p.2} ≃
              {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (m2.sym l).sphere.parallelPushoff v q.1 = (m2.sym l).sphere.parallelPushoff v q.2},
          (∀ p, dist (e p).1.1 p.1.1 < δ_pt l ∧ dist (e p).1.2 p.1.2 < δ_pt l) ∧
          (∀ p,
            manifoldTransverseSign4D P.orient
              (fun u => (m2.sym l).sphere.extMap (sphereLocalParam4D (e p).1.1 u, v.1))
              (fun u => (m2.sym l).sphere.extMap (sphereLocalParam4D (e p).1.2 u, v.1))
              (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
            manifoldTransverseSign4D P.orient
              (sphereLocalCoreMap4D (m2.sym l).sphere p.1.1)
              (sphereLocalCoreMap4D (m2.sym l).sphere p.1.2)
              (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))) := fun l => by
    obtain ⟨_, ε, hε, _, h1, h2⟩ := swarmW10_twoSphere_constPushoff_stability_same P.orient
      (m2.sym l).sphere
      (fun u₁ u₂ hne hEq => p6d_sym_sym_local_sign_ne m2 l l u₁ u₂ (fun h => hne (Prod.mk.inj h).2) hEq)
      (hδpt_pos l)
    exact ⟨ε, hε, h1, h2⟩
  choose ε_Ssame hεSsame_pos hst_Ssame_ne hst_Ssame_eq using hst_Ssame
  -- Step 4: Per-sphere `ε_tol l > 0`
  have hε_ex : ∀ l : fb.B.S3.S.κ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε_Ssame l ∧
      (∀ k b, (Set.range (m2.sym l).sphere.framing ∩ Set.range (swarmV5FinalUCore fb k b)).Nonempty →
        ε ≤ ε_U l k b) ∧
      (∀ k b (p : {p : SphereS2 × ClosedD2 | (m2.sym l).sphere.core p.1 = swarmV5FinalUCore fb k b p.2}),
        ε ≤ δv_SU l k b p) ∧
      (∀ l', (Set.range (m2.sym l).sphere.framing ∩ Set.range (m2.sym l').sphere.framing).Nonempty →
        ε ≤ ε_Sne l l' ∧ ε ≤ ε_Sne l' l) ∧
      (∀ l' (p : {p : SphereS2 × SphereS2 | (l, p.1) ≠ (l', p.2) ∧
          (m2.sym l).sphere.core p.1 = (m2.sym l').sphere.core p.2}), ε ≤ δv_SS l l' p) ∧
      (∀ l' (p : {p : SphereS2 × SphereS2 | (l', p.1) ≠ (l, p.2) ∧
          (m2.sym l').sphere.core p.1 = (m2.sym l).sphere.core p.2}), ε ≤ δv_SS l' l p) := fun l => by
    let NearU := {p : fb.B.S3.S.κ × Bool |
      (Set.range (m2.sym l).sphere.framing ∩ Set.range (swarmV5FinalUCore fb p.1 p.2)).Nonempty}
    let _ : Fintype NearU := (p6d_sym_near_U_finite m2 l).fintype
    let NearS := {l' : fb.B.S3.S.κ |
      (Set.range (m2.sym l).sphere.framing ∩ Set.range (m2.sym l').sphere.framing).Nonempty}
    let _ : Fintype NearS := (p6d_sym_near_sym_finite m2 l).fintype
    let _ (q : NearU) : Fintype {p : SphereS2 × ClosedD2 |
      (m2.sym l).sphere.core p.1 = swarmV5FinalUCore fb q.1.1 q.1.2 p.2} :=
      (p6d_sym_U_hits_finite m2 l q.1.1 q.1.2).fintype
    let _ (q : NearS) : Fintype {p : SphereS2 × SphereS2 |
      (l, p.1) ≠ (q.1, p.2) ∧ (m2.sym l).sphere.core p.1 = (m2.sym q.1).sphere.core p.2} :=
      (p6d_sym_sym_hits_finite m2 l q.1).fintype
    let _ (q : NearS) : Fintype {p : SphereS2 × SphereS2 |
      (q.1, p.1) ≠ (l, p.2) ∧ (m2.sym q.1).sphere.core p.1 = (m2.sym l).sphere.core p.2} :=
      (p6d_sym_sym_hits_finite m2 q.1 l).fintype
    obtain ⟨e1, he1_pos, he1_le, he1_all⟩ := swarmV5Seal_finset_fold_min_pos (ε_Ssame l)
      (fun q : NearU => ε_U l q.1.1 q.1.2) (hεSsame_pos l) (fun q => hεU_pos l q.1.1 q.1.2)
    obtain ⟨e2, he2_pos, he2_le1, he2_all⟩ := swarmV5Seal_finset_fold_min_pos e1
      (fun qp : Σ q : NearU, {p : SphereS2 × ClosedD2 |
          (m2.sym l).sphere.core p.1 = swarmV5FinalUCore fb q.1.1 q.1.2 p.2} =>
        δv_SU l qp.1.1.1 qp.1.1.2 qp.2)
      he1_pos (fun qp => hδv_SU l qp.1.1.1 qp.1.1.2 qp.2)
    obtain ⟨e3, he3_pos, he3_le2, he3_all⟩ := swarmV5Seal_finset_fold_min_pos e2
      (fun q : NearS => min (ε_Sne l q.1) (ε_Sne q.1 l)) he2_pos
      (fun q => lt_min (hεSne_pos l q.1) (hεSne_pos q.1 l))
    obtain ⟨e4, he4_pos, he4_le3, he4_all⟩ := swarmV5Seal_finset_fold_min_pos e3
      (fun qp : Σ q : NearS, {p : SphereS2 × SphereS2 |
          (l, p.1) ≠ (q.1, p.2) ∧ (m2.sym l).sphere.core p.1 = (m2.sym q.1).sphere.core p.2} =>
        δv_SS l qp.1.1 qp.2)
      he3_pos (fun qp => hδv_SS l qp.1.1 qp.2)
    obtain ⟨ε, hε_pos, hε_le4, hε_all⟩ := swarmV5Seal_finset_fold_min_pos e4
      (fun qp : Σ q : NearS, {p : SphereS2 × SphereS2 |
          (q.1, p.1) ≠ (l, p.2) ∧ (m2.sym q.1).sphere.core p.1 = (m2.sym l).sphere.core p.2} =>
        δv_SS qp.1.1 l qp.2)
      he4_pos (fun qp => hδv_SS qp.1.1 l qp.2)
    refine ⟨ε, hε_pos, (((hε_le4.trans he4_le3).trans he3_le2).trans he2_le1).trans he1_le,
      fun k b hne => (((hε_le4.trans he4_le3).trans he3_le2).trans he2_le1).trans (he1_all ⟨(k, b), hne⟩),
      fun k b p => ((hε_le4.trans he4_le3).trans he3_le2).trans (he2_all ⟨⟨(k, b),
        ⟨(m2.sym l).sphere.core p.1.1, (m2.sym l).sphere.range_core_subset ⟨p.1.1, rfl⟩, ⟨p.1.2, p.2.symm⟩⟩⟩, p⟩),
      fun l' hne => ⟨((hε_le4.trans he4_le3).trans (he3_all ⟨l', hne⟩)).trans (min_le_left _ _),
        ((hε_le4.trans he4_le3).trans (he3_all ⟨l', hne⟩)).trans (min_le_right _ _)⟩,
      fun l' p => hε_le4.trans (he4_all ⟨⟨l', ⟨(m2.sym l).sphere.core p.1.1,
        (m2.sym l).sphere.range_core_subset ⟨p.1.1, rfl⟩,
        (m2.sym l').sphere.range_core_subset ⟨p.1.2, p.2.2.symm⟩⟩⟩, p⟩),
      fun l' p => hε_all ⟨⟨l', ⟨(m2.sym l').sphere.core p.1.1,
        (m2.sym l).sphere.range_core_subset ⟨p.1.2, p.2.2.symm⟩,
        (m2.sym l').sphere.range_core_subset ⟨p.1.1, rfl⟩⟩⟩, p⟩⟩
  choose ε_tol hεtol_pos hεtol_same hεtol_U hεtol_vU hεtol_Sne hεtol_vSL hεtol_vSR using hε_ex
  exact ⟨{
    δ_pt := δ_pt, ε_tol := ε_tol, δ_pt_pos := hδpt_pos, ε_tol_pos := hεtol_pos
    pole_clear_U := fun l k b p => (hδpt_U l k b p).1
    pole_clear_sym_left := fun l l' p => (hδpt_SL l l' p).1
    pole_clear_sym_right := fun l l' p => (hδpt_SR l' l p).1
    δ_le_dodge_U := hδpt_dodge
    stab_U_sym := fun l k b v hv => by
      by_cases hne : (Set.range (m2.sym l).sphere.framing ∩ Set.range (swarmV5FinalUCore fb k b)).Nonempty
      · exact hst_U_spec l k b v (lt_of_lt_of_le hv (hεtol_U l k b hne))
      · have hE1 : IsEmpty {p : ClosedD2 × SphereS2 | swarmV5FinalUCore fb k b p.1 = (m2.sym l).sphere.core p.2} :=
          ⟨fun p => hne ⟨(m2.sym l).sphere.core p.1.2,
            (m2.sym l).sphere.range_core_subset ⟨p.1.2, rfl⟩, ⟨p.1.1, p.2⟩⟩⟩
        have hE2 : IsEmpty {q : ClosedD2 × SphereS2 | swarmV5FinalUCore fb k b q.1 = (m2.sym l).sphere.parallelPushoff v q.2} :=
          ⟨fun q => hne ⟨(m2.sym l).sphere.parallelPushoff v q.1.2,
            ⟨(q.1.2, v), rfl⟩, ⟨q.1.1, q.2⟩⟩⟩
        exact ⟨Equiv.equivOfIsEmpty _ _, fun p => (hE1.false p).elim, fun p => (hE1.false p).elim⟩
    stab_sym_ne := fun l₁ l₂ hne v₁ v₂ hv1 hv2 => by
      by_cases hmeet : (Set.range (m2.sym l₁).sphere.framing ∩ Set.range (m2.sym l₂).sphere.framing).Nonempty
      · have hmeet' : (Set.range (m2.sym l₂).sphere.framing ∩ Set.range (m2.sym l₁).sphere.framing).Nonempty :=
          hmeet.mono (fun _ h => ⟨h.2, h.1⟩)
        exact hst_Sne_spec l₁ l₂ hne v₁ v₂
          (lt_of_lt_of_le hv1 (hεtol_Sne l₁ l₂ hmeet).1)
          (lt_of_lt_of_le hv2 (hεtol_Sne l₂ l₁ hmeet').2)
      · have hE1 : IsEmpty {p : SphereS2 × SphereS2 | (m2.sym l₁).sphere.core p.1 = (m2.sym l₂).sphere.core p.2} :=
          ⟨fun p => hmeet ⟨(m2.sym l₁).sphere.core p.1.1,
            (m2.sym l₁).sphere.range_core_subset ⟨p.1.1, rfl⟩,
            (m2.sym l₂).sphere.range_core_subset ⟨p.1.2, p.2.symm⟩⟩⟩
        have hE2 : IsEmpty {q : SphereS2 × SphereS2 |
            (m2.sym l₁).sphere.parallelPushoff v₁ q.1 = (m2.sym l₂).sphere.parallelPushoff v₂ q.2} :=
          ⟨fun q => hmeet ⟨(m2.sym l₁).sphere.parallelPushoff v₁ q.1.1,
            ⟨(q.1.1, v₁), rfl⟩, ⟨(q.1.2, v₂), q.2.symm⟩⟩⟩
        exact ⟨Equiv.equivOfIsEmpty _ _, fun p => (hE1.false p).elim, fun p => (hE1.false p).elim⟩
    stab_sym_same_ne := fun l v₁ v₂ hv1 hv2 hne =>
      hst_Ssame_ne l v₁ v₂ (lt_of_lt_of_le hv1 (hεtol_same l)) (lt_of_lt_of_le hv2 (hεtol_same l)) hne
    stab_sym_same_eq := fun l v hv =>
      hst_Ssame_eq l v (lt_of_lt_of_le hv (hεtol_same l))
    upgrade_sym_U := fun l k b p v u_g flip_b f g x₁ x₂ y₁' y₂' w₁ w₂ ψ hf₁ hf₂
        hv hu hp1 hp2 hy1 hy2 hψ1 hψ2 hψc hf hg =>
      hup_SU_spec l k b p v u_g flip_b f g x₁ x₂ y₁' y₂' w₁ w₂ ψ hf₁ hf₂
        (lt_of_lt_of_le hv (hεtol_vU l k b p))
        (lt_of_lt_of_le hu (hδpt_U l k b p).2)
        (lt_of_lt_of_le hp1 (hδpt_U l k b p).2)
        (lt_of_lt_of_le hp2 (hδpt_U l k b p).2)
        (lt_of_lt_of_le hy1 (hδpt_U l k b p).2)
        (lt_of_lt_of_le hy2 (hδpt_U l k b p).2)
        hψ1 hψ2 hψc hf hg
    upgrade_sym_sym := fun l₁ l₂ p v₁ v₂ u_g1 u_g2 flip₁ flip₂ f g x₁ x₂ y₁ y₂ w₁ w₂ z₁ z₂ hf₁ hf₂
        hv1 hv2 hu1 hu2 hp1 hp2 hq1 hq2 hf hg =>
      hup_SS_spec l₁ l₂ p v₁ v₂ u_g1 u_g2 flip₁ flip₂ f g x₁ x₂ y₁ y₂ w₁ w₂ z₁ z₂ hf₁ hf₂
        (lt_of_lt_of_le hv1 (hεtol_vSL l₁ l₂ p))
        (lt_of_lt_of_le hv2 (hεtol_vSR l₂ l₁ p))
        (lt_of_lt_of_le hu1 (hδpt_SL l₁ l₂ p).2)
        (lt_of_lt_of_le hu2 (hδpt_SR l₂ l₁ p).2)
        (lt_of_lt_of_le hp1 (hδpt_SL l₁ l₂ p).2)
        (lt_of_lt_of_le hp2 (hδpt_SL l₁ l₂ p).2)
        (lt_of_lt_of_le hq1 (hδpt_SR l₂ l₁ p).2)
        (lt_of_lt_of_le hq2 (hδpt_SR l₂ l₁ p).2)
        hf hg
  }⟩

end CapDodgeAndTolerancesA1

/-! ## Section 3: 3-Zone Hit Analysis, Full Cap Transversality & `SwarmV5FinalM3Thinned28_A1` -/

section PipedCapTransversalityAndBlocksA1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

private abbrev p6dCtr
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} (dd : SwarmW09CM3CapDodgeDataA1 fb pre m2)
    (k : fb.B.S3.S.κ) (b : Bool) (h : swarmW09CM3HitsOnUA1 m2 k b) : Euc 2 :=
  (dd.dodge.ψ k b).symm h.1.2.1.1

private def p6dIsOuter
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {dd : SwarmW09CM3CapDodgeDataA1 fb pre m2}
    {tol : SwarmW09CM3GlobalTolerancesA1 fb pre m2 dd}
    {plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 tol.ε_tol tol.δ_pt}
    (pc : SwarmW09CM3PipedCapsA1 fb pre m2 plan dd.dodge tol.δ_pt)
    (k : fb.B.S3.S.κ) (b : Bool) (x : ClosedD2) : Prop :=
  ∀ h : swarmW09CM3HitsOnUA1 m2 k b, pc.ρ_exc k b h ≤ ‖x.1 - p6dCtr dd k b h‖

private def p6dIsTube
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {dd : SwarmW09CM3CapDodgeDataA1 fb pre m2}
    {tol : SwarmW09CM3GlobalTolerancesA1 fb pre m2 dd}
    {plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 tol.ε_tol tol.δ_pt}
    (pc : SwarmW09CM3PipedCapsA1 fb pre m2 plan dd.dodge tol.δ_pt)
    (k : fb.B.S3.S.κ) (b : Bool) (h : swarmW09CM3HitsOnUA1 m2 k b) (x : ClosedD2) : Prop :=
  1 / 2 * pc.ρ_exc k b h ≤ ‖x.1 - p6dCtr dd k b h‖ ∧ ‖x.1 - p6dCtr dd k b h‖ < pc.ρ_exc k b h

private def p6dIsInner
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {dd : SwarmW09CM3CapDodgeDataA1 fb pre m2}
    {tol : SwarmW09CM3GlobalTolerancesA1 fb pre m2 dd}
    {plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 tol.ε_tol tol.δ_pt}
    (pc : SwarmW09CM3PipedCapsA1 fb pre m2 plan dd.dodge tol.δ_pt)
    (k : fb.B.S3.S.κ) (b : Bool) (h : swarmW09CM3HitsOnUA1 m2 k b) (x : ClosedD2) : Prop :=
  ‖x.1 - p6dCtr dd k b h‖ ≤ 1 / 2 * pc.ρ_exc k b h

private def p6dInnerPt
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {dd : SwarmW09CM3CapDodgeDataA1 fb pre m2}
    {tol : SwarmW09CM3GlobalTolerancesA1 fb pre m2 dd}
    {plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 tol.ε_tol tol.δ_pt}
    (pc : SwarmW09CM3PipedCapsA1 fb pre m2 plan dd.dodge tol.δ_pt)
    (k : fb.B.S3.S.κ) (b : Bool) (h : swarmW09CM3HitsOnUA1 m2 k b) (x : ClosedD2) : SphereS2 :=
  swarmW12SphereFlipHomeo (plan.u_g h.1.1 (swarmW09CM3HitUToW'A1 h)) (pc.flip_b k b h)
    (swarmW10StereoAtInv (plan.u_g h.1.1 (swarmW09CM3HitUToW'A1 h))
      (pc.c_in k b h • (x.1 - p6dCtr dd k b h)))

private def p6dInnerInv
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {dd : SwarmW09CM3CapDodgeDataA1 fb pre m2}
    {tol : SwarmW09CM3GlobalTolerancesA1 fb pre m2 dd}
    {plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 tol.ε_tol tol.δ_pt}
    (pc : SwarmW09CM3PipedCapsA1 fb pre m2 plan dd.dodge tol.δ_pt)
    (k : fb.B.S3.S.κ) (b : Bool) (h : swarmW09CM3HitsOnUA1 m2 k b) (u : SphereS2) : Euc 2 :=
  p6dCtr dd k b h + swarmW09CInnerCapInv (plan.u_g h.1.1 (swarmW09CM3HitUToW'A1 h))
    (pc.flip_b k b h) (pc.c_in k b h) u

private lemma p6d_zone_cases
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {dd : SwarmW09CM3CapDodgeDataA1 fb pre m2}
    {tol : SwarmW09CM3GlobalTolerancesA1 fb pre m2 dd}
    {plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 tol.ε_tol tol.δ_pt}
    (pc : SwarmW09CM3PipedCapsA1 fb pre m2 plan dd.dodge tol.δ_pt)
    (k : fb.B.S3.S.κ) (b : Bool) (x : ClosedD2) :
    p6dIsOuter pc k b x ∨ (∃ h, p6dIsTube pc k b h x) ∨ (∃ h, p6dIsInner pc k b h x) := by
  by_cases ho : p6dIsOuter pc k b x
  · exact Or.inl ho
  · unfold p6dIsOuter at ho; push Not at ho; obtain ⟨h, hlt⟩ := ho
    by_cases ht : 1 / 2 * pc.ρ_exc k b h ≤ ‖x.1 - p6dCtr dd k b h‖
    · exact Or.inr (Or.inl ⟨h, ht, hlt⟩)
    · exact Or.inr (Or.inr ⟨h, (not_le.mp ht).le⟩)

private lemma p6d_ball_unique
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {dd : SwarmW09CM3CapDodgeDataA1 fb pre m2}
    {tol : SwarmW09CM3GlobalTolerancesA1 fb pre m2 dd}
    {plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 tol.ε_tol tol.δ_pt}
    (pc : SwarmW09CM3PipedCapsA1 fb pre m2 plan dd.dodge tol.δ_pt)
    {k : fb.B.S3.S.κ} {b : Bool} {h₁ h₂ : swarmW09CM3HitsOnUA1 m2 k b} {x : ClosedD2}
    (h1 : ‖x.1 - p6dCtr dd k b h₁‖ ≤ pc.ρ_exc k b h₁)
    (h2 : ‖x.1 - p6dCtr dd k b h₂‖ ≤ pc.ρ_exc k b h₂) : h₁ = h₂ := by
  by_contra hne
  exact Set.disjoint_left.mp (pc.ρ_exc_pw k b hne)
    (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact h1))
    (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact h2))

private lemma p6d_sigma_ne_of_ne
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre}
    {k₁ k₂ : fb.B.S3.S.κ} {b₁ b₂ : Bool}
    (h₁ : swarmW09CM3HitsOnUA1 m2 k₁ b₁) (h₂ : swarmW09CM3HitsOnUA1 m2 k₂ b₂)
    (hne : (k₁, b₁, h₁.1.1, h₁.1.2) ≠ (k₂, b₂, h₂.1.1, h₂.1.2)) :
    (⟨h₁.1.1, swarmW09CM3HitUToW'A1 h₁⟩ : Σ l, swarmW09CM3HitsOnW'A1 m2 l) ≠
      ⟨h₂.1.1, swarmW09CM3HitUToW'A1 h₂⟩ := fun he => by
  have hl : h₁.1.1 = h₂.1.1 := congrArg Sigma.fst he
  have hgen : ∀ (l₁ l₂ : fb.B.S3.S.κ) (p₁ p₂ : ClosedD2 × ClosedD2)
      (hp₁ : swarmV5FinalUCore fb k₁ b₁ p₁.1 = (m2.W' l₁).core p₁.2)
      (hp₂ : swarmV5FinalUCore fb k₂ b₂ p₂.1 = (m2.W' l₂).core p₂.2),
      (⟨l₁, ⟨((k₁, b₁), p₁), hp₁⟩⟩ : Σ l, swarmW09CM3HitsOnW'A1 m2 l) =
        ⟨l₂, ⟨((k₂, b₂), p₂), hp₂⟩⟩ → (k₁, b₁, l₁, p₁) = (k₂, b₂, l₂, p₂) := by
    rintro l₁ _ p₁ p₂ hp₁ hp₂ heq
    have h1 : l₁ = _ := congrArg Sigma.fst heq
    subst h1
    have hval : ((k₁, b₁), p₁) = ((k₂, b₂), p₂) := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj heq).2)
    have hkb : (k₁, b₁) = (k₂, b₂) := congrArg Prod.fst hval
    have hp : p₁ = p₂ := congrArg Prod.snd hval
    exact Prod.ext (congrArg (fun t => t.1) hkb) (Prod.ext (congrArg (fun t => t.2) hkb) (Prod.ext rfl hp))
  exact hne (hgen h₁.1.1 h₂.1.1 h₁.1.2 h₂.1.2 h₁.2 h₂.2 he)

private lemma p6d_tube_no_hit
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {dd : SwarmW09CM3CapDodgeDataA1 fb pre m2}
    {tol : SwarmW09CM3GlobalTolerancesA1 fb pre m2 dd}
    {plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 tol.ε_tol tol.δ_pt}
    (pc : SwarmW09CM3PipedCapsA1 fb pre m2 plan dd.dodge tol.δ_pt)
    {k k' : fb.B.S3.S.κ} {b b' : Bool} {h : swarmW09CM3HitsOnUA1 m2 k b} {x y : ClosedD2}
    (ht : p6dIsTube pc k b h x) (hne : (k, b, x) ≠ (k', b', y))
    (hEq : (pc.D_cap k b).core x = (pc.D_cap k' b').core y) : False := by
  have hmem : (pc.D_cap k b).core x ∈ pc.imgBall k b h := pc.core_tube_mem k b h x ht.1 ht.2
  rcases p6d_zone_cases pc k' b' y with ho' | ⟨h', ht'⟩ | ⟨h', hi'⟩
  · by_cases hkb : (k, b) = (k', b')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb
      exact pc.core_tube_disj_own_outer k b h x y ht.1 ht.2 ho' hEq
    · rw [pc.core_outer k' b' y ho'] at hEq
      exact Set.disjoint_left.mp (pc.imgBall_avoid_other_U k b h k' b' (Ne.symm hkb))
        hmem ⟨_, hEq.symm⟩
  · by_cases hkb : (k, b) = (k', b')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb
      by_cases hh : h = h'
      · subst hh
        have hxy : x = y := pc.core_tube_inj k b h ht ht' hEq
        exact hne (by subst hxy; rfl)
      · have hsig := p6d_sigma_ne_of_ne h h' fun he => hh (Subtype.ext (Prod.ext
          (congrArg (fun t => t.2.2.1) he) (congrArg (fun t => t.2.2.2) he)))
        exact Set.disjoint_left.mp (plan.V_pw hsig)
          (pc.imgBall_sub_V k b h hmem)
          (pc.imgBall_sub_V k b h' (hEq ▸ pc.core_tube_mem k b h' y ht'.1 ht'.2))
    · have hsig := p6d_sigma_ne_of_ne h h' fun he => hkb (Prod.ext
        (congrArg (fun t => t.1) he) (congrArg (fun t => t.2.1) he))
      exact Set.disjoint_left.mp (plan.V_pw hsig)
        (pc.imgBall_sub_V k b h hmem)
        (pc.imgBall_sub_V k' b' h' (hEq ▸ pc.core_tube_mem k' b' h' y ht'.1 ht'.2))
  · by_cases hkb : (k, b) = (k', b')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb
      by_cases hh : h = h'
      · subst hh
        have hlt_in : ‖y.1 - p6dCtr dd k b h‖ < 1 / 2 * pc.ρ_exc k b h ∨
            ‖y.1 - p6dCtr dd k b h‖ = 1 / 2 * pc.ρ_exc k b h := lt_or_eq_of_le hi'
        rcases hlt_in with hlt | heq_r
        · exact pc.core_tube_disj_own_inner k b h x y ht.1 ht.2 hlt hEq
        · have hy_t : p6dIsTube pc k b h y := ⟨heq_r.ge, by linarith [pc.ρ_exc_pos k b h]⟩
          have hxy : x = y := pc.core_tube_inj k b h ht hy_t hEq
          exact hne (by subst hxy; rfl)
      · rw [pc.core_inner k b h' y hi'] at hEq
        by_cases hl : h'.1.1 = h.1.1
        · have hneW : (⟨h'.1.1, swarmW09CM3HitUToW'A1 h'⟩ : Σ l, swarmW09CM3HitsOnW'A1 m2 l) ≠
              ⟨h.1.1, swarmW09CM3HitUToW'A1 h⟩ :=
            p6d_sigma_ne_of_ne h' h fun he => hh (Subtype.ext (Prod.ext
              (congrArg (fun t => t.2.2.1) he) (congrArg (fun t => t.2.2.2) he))).symm
          have hgen : ∀ (l₁ : fb.B.S3.S.κ) (hW₁ : swarmW09CM3HitsOnW'A1 m2 l₁)
              (hl_eq : l₁ = h.1.1)
              (hsig : (⟨l₁, hW₁⟩ : Σ l, swarmW09CM3HitsOnW'A1 m2 l) ≠ ⟨h.1.1, swarmW09CM3HitUToW'A1 h⟩)
              (u : SphereS2),
              (pc.D_cap k b).core x = (m2.sym l₁).sphere.parallelPushoff (plan.vOff l₁ hW₁) u → False := by
            rintro _ hW₁ rfl hsig u hUeq
            have hne' : hW₁ ≠ swarmW09CM3HitUToW'A1 h := fun he => hsig (by rw [he])
            exact Set.disjoint_left.mp (pc.imgBall_avoid_other_g k b h hW₁ hne') hmem
              ⟨u, by rw [plan.gSphere_core]; exact hUeq.symm⟩
          exact hgen h'.1.1 (swarmW09CM3HitUToW'A1 h') hl hneW _ hEq
        · exact Set.disjoint_left.mp (pc.imgBall_avoid_foreign_sym k b h h'.1.1 hl) hmem
            ⟨(_, _), hEq.symm⟩
    · rw [pc.core_inner k' b' h' y hi'] at hEq
      by_cases hl : h'.1.1 = h.1.1
      · have hneW : (⟨h'.1.1, swarmW09CM3HitUToW'A1 h'⟩ : Σ l, swarmW09CM3HitsOnW'A1 m2 l) ≠
            ⟨h.1.1, swarmW09CM3HitUToW'A1 h⟩ :=
          p6d_sigma_ne_of_ne h' h fun he => hkb (Prod.ext
            (congrArg (fun t => t.1) he) (congrArg (fun t => t.2.1) he)).symm
        have hgen : ∀ (l₁ : fb.B.S3.S.κ) (hW₁ : swarmW09CM3HitsOnW'A1 m2 l₁)
            (hl_eq : l₁ = h.1.1)
            (hsig : (⟨l₁, hW₁⟩ : Σ l, swarmW09CM3HitsOnW'A1 m2 l) ≠ ⟨h.1.1, swarmW09CM3HitUToW'A1 h⟩)
            (u : SphereS2),
            (pc.D_cap k b).core x = (m2.sym l₁).sphere.parallelPushoff (plan.vOff l₁ hW₁) u → False := by
          rintro _ hW₁ rfl hsig u hUeq
          have hne' : hW₁ ≠ swarmW09CM3HitUToW'A1 h := fun he => hsig (by rw [he])
          exact Set.disjoint_left.mp (pc.imgBall_avoid_other_g k b h hW₁ hne') hmem
            ⟨u, by rw [plan.gSphere_core]; exact hUeq.symm⟩
        exact hgen h'.1.1 (swarmW09CM3HitUToW'A1 h') hl hneW _ hEq
      · exact Set.disjoint_left.mp (pc.imgBall_avoid_foreign_sym k b h h'.1.1 hl) hmem
          ⟨(_, _), hEq.symm⟩

private lemma p6d_not_Wd_strict_outer
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {dd : SwarmW09CM3CapDodgeDataA1 fb pre m2}
    {tol : SwarmW09CM3GlobalTolerancesA1 fb pre m2 dd}
    {plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 tol.ε_tol tol.δ_pt}
    (pc : SwarmW09CM3PipedCapsA1 fb pre m2 plan dd.dodge tol.δ_pt)
    {k : fb.B.S3.S.κ} {b : Bool} {x : ClosedD2} (hnot : x ∉ dd.W_dodge k b) :
    (∀ h : swarmW09CM3HitsOnUA1 m2 k b, pc.ρ_exc k b h < ‖x.1 - p6dCtr dd k b h‖) ∧
    dd.dodge.ψ k b x.1 = x.1 ∧
    (pc.D_cap k b).core x = swarmV5FinalUCore fb k b x ∧
    (‖x.1‖ < 1 → discCoreMap4D (pc.D_cap k b) =ᶠ[𝓝 x.1] discCoreMap4D (swarmW09CUDisc fb k b)) := by
  have hgt : ∀ h : swarmW09CM3HitsOnUA1 m2 k b, pc.ρ_exc k b h < ‖x.1 - p6dCtr dd k b h‖ := fun h => by
    by_contra hle; push Not at hle
    have hmem : x.1 ∈ Metric.closedBall (p6dCtr dd k b h) (dd.dodge.ρ_cap_max k b h.1.2.1) :=
      Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hle.trans (pc.ρ_exc_lt_max k b h).le)
    obtain ⟨z, hz, hzEq⟩ := dd.ctr_ball_in_Wd k b h x.1 hmem
    exact hnot (Subtype.ext hzEq ▸ hz)
  have hfix : dd.dodge.ψ k b x.1 = x.1 := (dd.ψ_fix_outside k b x hnot).1
  have hcore : (pc.D_cap k b).core x = swarmV5FinalUCore fb k b x := by
    rw [pc.core_outer k b x (fun h => (hgt h).le)]
    congr 1; exact Subtype.ext hfix
  refine ⟨hgt, hfix, hcore, fun hx1 => ?_⟩
  refine (pc.coreMap_outer_ev k b x hx1 hgt).trans ?_
  filter_upwards [dd.ψ_open_fix_outside k b x hnot] with z hz
  rw [hz]; rfl

private lemma p6d_outer_eq_of_not_Wd
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {dd : SwarmW09CM3CapDodgeDataA1 fb pre m2}
    {k : fb.B.S3.S.κ} {b : Bool} {x : ClosedD2}
    (hψ_not : (⟨dd.dodge.ψ k b x.1, dd.dodge.maps_closedD2 k b x⟩ : ClosedD2) ∉ dd.W_dodge k b) :
    x ∉ dd.W_dodge k b ∧ dd.dodge.ψ k b x.1 = x.1 := by
  have hfix : (dd.dodge.ψ k b).symm (dd.dodge.ψ k b x.1) = dd.dodge.ψ k b x.1 :=
    (dd.ψ_fix_outside k b ⟨dd.dodge.ψ k b x.1, dd.dodge.maps_closedD2 k b x⟩ hψ_not).2
  rw [(dd.dodge.ψ k b).symm_apply_apply] at hfix
  have heq : (⟨dd.dodge.ψ k b x.1, dd.dodge.maps_closedD2 k b x⟩ : ClosedD2) = x :=
    Subtype.ext hfix.symm
  exact ⟨heq ▸ hψ_not, hfix.symm⟩

private lemma p6d_inner_sphere_strict
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {dd : SwarmW09CM3CapDodgeDataA1 fb pre m2}
    {tol : SwarmW09CM3GlobalTolerancesA1 fb pre m2 dd}
    {plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 tol.ε_tol tol.δ_pt}
    (pc : SwarmW09CM3PipedCapsA1 fb pre m2 plan dd.dodge tol.δ_pt)
    {k : fb.B.S3.S.κ} {b : Bool} {h : swarmW09CM3HitsOnUA1 m2 k b} {x : ClosedD2}
    (hi : p6dIsInner pc k b h x) {p₀ : SphereS2}
    (hclose : dist (p6dInnerPt pc k b h x) p₀ < tol.δ_pt h.1.1)
    (hpole : 4 * tol.δ_pt h.1.1 ≤ dist p₀ symHitPole) :
    ‖x.1 - p6dCtr dd k b h‖ < 1 / 2 * pc.ρ_exc k b h := by
  rcases lt_or_eq_of_le hi with hlt | heq
  · exact hlt
  · exfalso
    have hseam : dist (p6dInnerPt pc k b h x) (plan.u_g h.1.1 (swarmW09CM3HitUToW'A1 h)) < tol.δ_pt h.1.1 :=
      swarmW09C_innerCap_seam_dist_lt_gen
        (u₀ := plan.u_g h.1.1 (swarmW09CM3HitUToW'A1 h)) (flip_b := pc.flip_b k b h)
        (pc.c_in_pos k b h) (pc.ρ_exc_pos k b h) (tol.δ_pt_pos h.1.1) (pc.seam_small k b h) heq
    have hug := plan.u_g_close h.1.1 (swarmW09CM3HitUToW'A1 h)
    have htri1 := dist_triangle p₀ (p6dInnerPt pc k b h x) symHitPole
    have htri2 := dist_triangle (p6dInnerPt pc k b h x) (plan.u_g h.1.1 (swarmW09CM3HitUToW'A1 h)) symHitPole
    rw [dist_comm p₀ (p6dInnerPt pc k b h x)] at htri1
    linarith [tol.δ_pt_pos h.1.1]

private lemma p6d_inner_inv_spec
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {dd : SwarmW09CM3CapDodgeDataA1 fb pre m2}
    {tol : SwarmW09CM3GlobalTolerancesA1 fb pre m2 dd}
    {plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 tol.ε_tol tol.δ_pt}
    (pc : SwarmW09CM3PipedCapsA1 fb pre m2 plan dd.dodge tol.δ_pt)
    {k : fb.B.S3.S.κ} {b : Bool} (h : swarmW09CM3HitsOnUA1 m2 k b)
    {u p₀ : SphereS2} (hclose : dist u p₀ < tol.δ_pt h.1.1)
    (hpole : 4 * tol.δ_pt h.1.1 ≤ dist p₀ symHitPole) :
    ∃ x : ClosedD2, x.1 = p6dInnerInv pc k b h u ∧
      ‖x.1 - p6dCtr dd k b h‖ < 1 / 2 * pc.ρ_exc k b h ∧
      p6dInnerPt pc k b h x = u := by
  have hug := plan.u_g_close h.1.1 (swarmW09CM3HitUToW'A1 h)
  have htri1 := dist_triangle p₀ u symHitPole
  have htri2 := dist_triangle u (plan.u_g h.1.1 (swarmW09CM3HitUToW'A1 h)) symHitPole
  rw [dist_comm p₀ u] at htri1
  have hge : tol.δ_pt h.1.1 ≤ dist u (plan.u_g h.1.1 (swarmW09CM3HitUToW'A1 h)) := by
    linarith [tol.δ_pt_pos h.1.1]
  have hne : u ≠ plan.u_g h.1.1 (swarmW09CM3HitUToW'A1 h) := fun he => by
    rw [he, dist_self] at hge; linarith [tol.δ_pt_pos h.1.1]
  have hnorm := swarmW09C_innerCapInv_norm_lt_gen (flip_b := pc.flip_b k b h)
    (pc.c_in_pos k b h) (pc.ρ_exc_pos k b h) (tol.δ_pt_pos h.1.1) (pc.seam_small k b h) hge
  have hsub : p6dInnerInv pc k b h u - p6dCtr dd k b h =
      swarmW09CInnerCapInv (plan.u_g h.1.1 (swarmW09CM3HitUToW'A1 h)) (pc.flip_b k b h)
        (pc.c_in k b h) u := add_sub_cancel_left _ _
  have hmem_half : p6dInnerInv pc k b h u ∈ Metric.ball (0 : Euc 2) (1 / 2) :=
    pc.ρ_exc_in_half k b h (Metric.mem_closedBall.mpr (by
      rw [dist_eq_norm, hsub]; linarith [pc.ρ_exc_pos k b h]))
  have hmemD2 : p6dInnerInv pc k b h u ∈ ClosedD2 :=
    (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) |>.trans Metric.ball_subset_closedBall) hmem_half
  refine ⟨⟨p6dInnerInv pc k b h u, hmemD2⟩, rfl, by rwa [hsub], ?_⟩
  change swarmW12SphereFlipHomeo _ _ (swarmW10StereoAtInv _ (pc.c_in k b h •
    (p6dInnerInv pc k b h u - p6dCtr dd k b h))) = u
  rw [hsub]
  exact swarmW09C_innerCap_right_inv_gen _ _ (pc.c_in_pos k b h) hne

private lemma p6d_inner_pt_inj
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {dd : SwarmW09CM3CapDodgeDataA1 fb pre m2}
    {tol : SwarmW09CM3GlobalTolerancesA1 fb pre m2 dd}
    {plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 tol.ε_tol tol.δ_pt}
    (pc : SwarmW09CM3PipedCapsA1 fb pre m2 plan dd.dodge tol.δ_pt)
    {k : fb.B.S3.S.κ} {b : Bool} (h : swarmW09CM3HitsOnUA1 m2 k b) :
    Function.Injective (p6dInnerPt pc k b h) := fun x₁ x₂ hEq => Subtype.ext <| by
  have h1 := swarmW09C_innerCap_left_inv_gen (plan.u_g h.1.1 (swarmW09CM3HitUToW'A1 h))
    (pc.flip_b k b h) (pc.c_in_pos k b h) (x₁.1 - p6dCtr dd k b h)
  have h2 := swarmW09C_innerCap_left_inv_gen (plan.u_g h.1.1 (swarmW09CM3HitUToW'A1 h))
    (pc.flip_b k b h) (pc.c_in_pos k b h) (x₂.1 - p6dCtr dd k b h)
  have hsub : x₁.1 - p6dCtr dd k b h = x₂.1 - p6dCtr dd k b h := by
    rw [← h1, ← h2]; exact congrArg (swarmW09CInnerCapInv _ _ _) hEq
  exact sub_left_inj.mp hsub

private lemma p6d_vOff_lt_ε
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {dd : SwarmW09CM3CapDodgeDataA1 fb pre m2}
    {tol : SwarmW09CM3GlobalTolerancesA1 fb pre m2 dd}
    (plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 tol.ε_tol tol.δ_pt)
    (l : fb.B.S3.S.κ) (hW : swarmW09CM3HitsOnW'A1 m2 l) :
    ‖(plan.vOff l hW).1‖ < tol.ε_tol l :=
  (plan.vOff_lt l hW).trans_le (min_le_left _ _)

private lemma p6d_cap_transverse_A1
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {dd : SwarmW09CM3CapDodgeDataA1 fb pre m2}
    {tol : SwarmW09CM3GlobalTolerancesA1 fb pre m2 dd}
    {plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 tol.ε_tol tol.δ_pt}
    (pc : SwarmW09CM3PipedCapsA1 fb pre m2 plan dd.dodge tol.δ_pt) :
    ∀ k k' (b b' : Bool) (x y : ClosedD2), (k, b, x) ≠ (k', b', y) →
      IsManifoldTransverseAt 4
        (discCoreMap4D (pc.D_cap k b)) (discCoreMap4D (pc.D_cap k' b')) x.1 y.1 := by
  intro k k' b b' x y hne
  by_cases hEq : (pc.D_cap k b).core x = (pc.D_cap k' b').core y
  · have hEq_map : discCoreMap4D (pc.D_cap k b) x.1 = discCoreMap4D (pc.D_cap k' b') y.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
    rw [← manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_map]
    rcases p6d_zone_cases pc k b x with ho1 | ⟨h1, ht1⟩ | ⟨h1, hi1⟩
    · rcases p6d_zone_cases pc k' b' y with ho2 | ⟨h2, ht2⟩ | ⟨h2, hi2⟩
      · -- Outer × Outer
        rw [pc.core_outer k b x ho1, pc.core_outer k' b' y ho2] at hEq
        let x' : ClosedD2 := ⟨dd.dodge.ψ k b x.1, dd.dodge.maps_closedD2 k b x⟩
        let y' : ClosedD2 := ⟨dd.dodge.ψ k' b' y.1, dd.dodge.maps_closedD2 k' b' y⟩
        have hne' : (k, b, x') ≠ (k', b', y') := fun he => hne (by
          have hk : k = k' := congrArg (fun t => t.1) he; subst hk
          have hb : b = b' := congrArg (fun t => t.2.1) he; subst hb
          have hxy : x' = y' := congrArg (fun t => t.2.2) he
          have hx : x = y := Subtype.ext ((dd.dodge.ψ k b).injective (congrArg Subtype.val hxy))
          subst hx; rfl)
        have hx'_seg : x' ∈ swarmV5FinalUSegSet fb k b := swarmV5FinalM3_U_dp_mem_segSet fb hne' hEq
        have hy'_seg : y' ∈ swarmV5FinalUSegSet fb k' b' := swarmV5FinalM3_U_dp_mem_segSet fb hne'.symm hEq.symm
        obtain ⟨hx_nWd, hx_fix⟩ := p6d_outer_eq_of_not_Wd (Set.disjoint_right.mp (dd.W_dodge_avoid_USeg k b) hx'_seg)
        obtain ⟨hy_nWd, hy_fix⟩ := p6d_outer_eq_of_not_Wd (Set.disjoint_right.mp (dd.W_dodge_avoid_USeg k' b') hy'_seg)
        have hlt := swarmV5FinalM3_U_inter_lt_half fb hne' hEq
        have hx1 : ‖x.1‖ < 1 := by
          have h1 : ‖dd.dodge.ψ k b x.1‖ < 1 / 2 := hlt.1
          rw [hx_fix] at h1; linarith
        have hy1 : ‖y.1‖ < 1 := by
          have h2 : ‖dd.dodge.ψ k' b' y.1‖ < 1 / 2 := hlt.2
          rw [hy_fix] at h2; linarith
        have hev1 := (p6d_not_Wd_strict_outer pc hx_nWd).2.2.2 hx1
        have hev2 := (p6d_not_Wd_strict_outer pc hy_nWd).2.2.2 hy1
        rw [swarmV5FinalM3_sign_congr_nhds P.orient hev1 hev2,
          manifoldTransverseSign4D_ne_zero_iff_transverse P.orient (by
            rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core, swarmW09CUDisc_core, swarmW09CUDisc_core]
            have : x' = x := Subtype.ext hx_fix
            have : y' = y := Subtype.ext hy_fix
            simpa [x', y', hx_fix, hy_fix] using hEq)]
        rw [swarmW09CUDisc_discCoreMap, swarmW09CUDisc_discCoreMap]
        exact fb.U.cap_transverse k k' b b' x y hne
      · exact (p6d_tube_no_hit pc ht2 hne.symm hEq.symm).elim
      · -- Outer × Inner
        let l₂ := h2.1.1
        let hW₂ := swarmW09CM3HitUToW'A1 h2
        rw [pc.core_outer k b x ho1, pc.core_inner k' b' h2 y hi2] at hEq
        let x' : ClosedD2 := ⟨dd.dodge.ψ k b x.1, dd.dodge.maps_closedD2 k b x⟩
        let u₂ : SphereS2 := p6dInnerPt pc k' b' h2 y
        obtain ⟨e, hdist, hsgn⟩ := tol.stab_U_sym l₂ k b (plan.vOff l₂ hW₂) (p6d_vOff_lt_ε plan l₂ hW₂)
        let q : {q : ClosedD2 × SphereS2 | swarmV5FinalUCore fb k b q.1 =
            (m2.sym l₂).sphere.parallelPushoff (plan.vOff l₂ hW₂) q.2} := ⟨(x', u₂), hEq⟩
        let p := e.symm q
        have hpeq : e p = q := e.apply_symm_apply q
        have hmeet : (Set.range (m2.sym l₂).sphere.framing ∩ Set.range (swarmV5FinalUCore fb k b)).Nonempty :=
          ⟨(m2.sym l₂).sphere.core p.1.2, (m2.sym l₂).sphere.range_core_subset ⟨p.1.2, rfl⟩, ⟨p.1.1, p.2⟩⟩
        have hdx : dist x' p.1.1 < dd.δ_dodge_U k b :=
          lt_of_lt_of_le (by simpa [p, hpeq, q] using (hdist p).1) (tol.δ_le_dodge_U l₂ k b hmeet)
        let p_sw : {p : SphereS2 × ClosedD2 | (m2.sym l₂).sphere.core p.1 = swarmV5FinalUCore fb k b p.2} :=
          ⟨(p.1.2, p.1.1), p.2.symm⟩
        obtain ⟨hx_nWd, hx_fix⟩ := p6d_outer_eq_of_not_Wd (dd.δ_dodge_U_avoid_Wd k b l₂ p_sw x' hdx)
        have hx1 : ‖x.1‖ < 1 := by
          have h1 := dd.δ_dodge_U_lt_half k b l₂ p_sw
          have h2 : dist x.1 p.1.1.1 < dd.δ_dodge_U k b := by
            simpa [x', hx_fix, Subtype.dist_eq] using hdx
          have htri : ‖x.1‖ ≤ ‖p.1.1.1‖ + dist x.1 p.1.1.1 := by
            rw [dist_eq_norm]; simpa using norm_add_le p.1.1.1 (x.1 - p.1.1.1)
          linarith
        have hev1 := (p6d_not_Wd_strict_outer pc hx_nWd).2.2.2 hx1
        have hy_lt := p6d_inner_sphere_strict pc hi2
          (by simpa [p, hpeq, q] using (hdist p).2) (tol.pole_clear_U l₂ k b p_sw)
        have hev2 := pc.coreMap_inner_ev k' b' h2 y hy_lt
        obtain ⟨σ₂, hσ₂, hfac₂⟩ := swarmW09C_inner_cap_transverseSign_factor_at
          (M := M) (K := K) P.orient (plan.u_g l₂ hW₂) (pc.flip_b k' b' h2)
        have hEq_swap : discCoreMap4D (pc.D_cap k b) x.1 = discCoreMap4D (pc.D_cap k' b') y.1 := hEq_map
        rw [← manifoldTransverseSign4D_swap P.orient hEq_swap]
        rw [hfac₂ (m2.sym l₂).sphere (plan.vOff l₂ hW₂).1 (p6dCtr dd k' b' h2) (pc.c_in_pos k' b' h2)
          (discCoreMap4D (pc.D_cap k' b')) (discCoreMap4D (pc.D_cap k b)) y.1 x.1 hev2]
        change σ₂ * manifoldTransverseSign4D P.orient
          (fun u => (m2.sym l₂).sphere.extMap (sphereLocalParam4D u₂ u, (plan.vOff l₂ hW₂).1))
          (discCoreMap4D (pc.D_cap k b)) (sphereLocalCoord4D u₂) x.1 ≠ 0
        have hEq_loc : (fun u => (m2.sym l₂).sphere.extMap (sphereLocalParam4D u₂ u, (plan.vOff l₂ hW₂).1))
            (sphereLocalCoord4D u₂) = discCoreMap4D (pc.D_cap k b) x.1 := by
          dsimp only
          rw [sphereLocalParam4D_sphereLocalCoord4D, (m2.sym l₂).sphere.extMap_eq u₂ (plan.vOff l₂ hW₂),
            discCoreMap4D_eq_core, (p6d_not_Wd_strict_outer pc hx_nWd).2.2.1]
          have hx'x : (⟨dd.dodge.ψ k b x.1, dd.dodge.maps_closedD2 k b x⟩ : ClosedD2) = x := Subtype.ext hx_fix
          rw [hx'x] at hEq
          exact hEq.symm
        rw [← manifoldTransverseSign4D_swap P.orient hEq_loc,
          swarmV5FinalM3_sign_congr_nhds P.orient hev1 Filter.EventuallyEq.rfl]
        have hs_eq := hsgn p
        rw [hpeq] at hs_eq
        have hx'eq : x'.1 = x.1 := hx_fix
        dsimp only [q] at hs_eq; rw [hx'eq] at hs_eq
        rw [hs_eq]
        exact mul_ne_zero (by rcases hσ₂ with rfl | rfl <;> decide)
          (p6d_U_sym_local_sign_ne m2 l₂ k b p.1.1 p.1.2 p.2)
    · exact (p6d_tube_no_hit pc ht1 hne hEq).elim
    · rcases p6d_zone_cases pc k' b' y with ho2 | ⟨h2, ht2⟩ | ⟨h2, hi2⟩
      · -- Inner × Outer (symmetric to Outer × Inner)
        let l₁ := h1.1.1
        let hW₁ := swarmW09CM3HitUToW'A1 h1
        rw [pc.core_inner k b h1 x hi1, pc.core_outer k' b' y ho2] at hEq
        let y' : ClosedD2 := ⟨dd.dodge.ψ k' b' y.1, dd.dodge.maps_closedD2 k' b' y⟩
        let u₁ : SphereS2 := p6dInnerPt pc k b h1 x
        obtain ⟨e, hdist, hsgn⟩ := tol.stab_U_sym l₁ k' b' (plan.vOff l₁ hW₁) (p6d_vOff_lt_ε plan l₁ hW₁)
        let q : {q : ClosedD2 × SphereS2 | swarmV5FinalUCore fb k' b' q.1 =
            (m2.sym l₁).sphere.parallelPushoff (plan.vOff l₁ hW₁) q.2} := ⟨(y', u₁), hEq.symm⟩
        let p := e.symm q
        have hpeq : e p = q := e.apply_symm_apply q
        have hmeet : (Set.range (m2.sym l₁).sphere.framing ∩ Set.range (swarmV5FinalUCore fb k' b')).Nonempty :=
          ⟨(m2.sym l₁).sphere.core p.1.2, (m2.sym l₁).sphere.range_core_subset ⟨p.1.2, rfl⟩, ⟨p.1.1, p.2⟩⟩
        have hdy : dist y' p.1.1 < dd.δ_dodge_U k' b' :=
          lt_of_lt_of_le (by simpa [p, hpeq, q] using (hdist p).1) (tol.δ_le_dodge_U l₁ k' b' hmeet)
        let p_sw : {p : SphereS2 × ClosedD2 | (m2.sym l₁).sphere.core p.1 = swarmV5FinalUCore fb k' b' p.2} :=
          ⟨(p.1.2, p.1.1), p.2.symm⟩
        obtain ⟨hy_nWd, hy_fix⟩ := p6d_outer_eq_of_not_Wd (dd.δ_dodge_U_avoid_Wd k' b' l₁ p_sw y' hdy)
        have hy1 : ‖y.1‖ < 1 := by
          have h1' := dd.δ_dodge_U_lt_half k' b' l₁ p_sw
          have h2' : dist y.1 p.1.1.1 < dd.δ_dodge_U k' b' := by
            simpa [y', hy_fix, Subtype.dist_eq] using hdy
          have htri : ‖y.1‖ ≤ ‖p.1.1.1‖ + dist y.1 p.1.1.1 := by
            rw [dist_eq_norm]; simpa using norm_add_le p.1.1.1 (y.1 - p.1.1.1)
          linarith
        have hev2 := (p6d_not_Wd_strict_outer pc hy_nWd).2.2.2 hy1
        have hx_lt := p6d_inner_sphere_strict pc hi1
          (by simpa [p, hpeq, q] using (hdist p).2) (tol.pole_clear_U l₁ k' b' p_sw)
        have hev1 := pc.coreMap_inner_ev k b h1 x hx_lt
        obtain ⟨σ₁, hσ₁, hfac₁⟩ := swarmW09C_inner_cap_transverseSign_factor_at
          (M := M) (K := K) P.orient (plan.u_g l₁ hW₁) (pc.flip_b k b h1)
        rw [hfac₁ (m2.sym l₁).sphere (plan.vOff l₁ hW₁).1 (p6dCtr dd k b h1) (pc.c_in_pos k b h1)
          (discCoreMap4D (pc.D_cap k b)) (discCoreMap4D (pc.D_cap k' b')) x.1 y.1 hev1]
        change σ₁ * manifoldTransverseSign4D P.orient
          (fun u => (m2.sym l₁).sphere.extMap (sphereLocalParam4D u₁ u, (plan.vOff l₁ hW₁).1))
          (discCoreMap4D (pc.D_cap k' b')) (sphereLocalCoord4D u₁) y.1 ≠ 0
        have hEq_loc : (fun u => (m2.sym l₁).sphere.extMap (sphereLocalParam4D u₁ u, (plan.vOff l₁ hW₁).1))
            (sphereLocalCoord4D u₁) = discCoreMap4D (pc.D_cap k' b') y.1 := by
          dsimp only
          rw [sphereLocalParam4D_sphereLocalCoord4D, (m2.sym l₁).sphere.extMap_eq u₁ (plan.vOff l₁ hW₁),
            discCoreMap4D_eq_core, (p6d_not_Wd_strict_outer pc hy_nWd).2.2.1]
          have hy'y : (⟨dd.dodge.ψ k' b' y.1, dd.dodge.maps_closedD2 k' b' y⟩ : ClosedD2) = y := Subtype.ext hy_fix
          rw [hy'y] at hEq
          exact hEq
        rw [← manifoldTransverseSign4D_swap P.orient hEq_loc,
          swarmV5FinalM3_sign_congr_nhds P.orient hev2 Filter.EventuallyEq.rfl]
        have hs_eq := hsgn p
        rw [hpeq] at hs_eq
        have hy'eq : y'.1 = y.1 := hy_fix
        dsimp only [q] at hs_eq; rw [hy'eq] at hs_eq
        rw [hs_eq]
        exact mul_ne_zero (by rcases hσ₁ with rfl | rfl <;> decide)
          (p6d_U_sym_local_sign_ne m2 l₁ k' b' p.1.1 p.1.2 p.2)
      · exact (p6d_tube_no_hit pc ht2 hne.symm hEq.symm).elim
      · -- Inner × Inner
        let l₁ := h1.1.1; let hW₁ := swarmW09CM3HitUToW'A1 h1
        let l₂ := h2.1.1; let hW₂ := swarmW09CM3HitUToW'A1 h2
        rw [pc.core_inner k b h1 x hi1, pc.core_inner k' b' h2 y hi2] at hEq
        let u₁ := p6dInnerPt pc k b h1 x
        let u₂ := p6dInnerPt pc k' b' h2 y
        have h_core : ∃ (p₁ p₂ : SphereS2), (l₁, p₁) ≠ (l₂, p₂) ∧
            (m2.sym l₁).sphere.core p₁ = (m2.sym l₂).sphere.core p₂ ∧
            dist u₁ p₁ < tol.δ_pt l₁ ∧ dist u₂ p₂ < tol.δ_pt l₂ ∧
            manifoldTransverseSign4D P.orient
              (fun u => (m2.sym l₁).sphere.extMap (sphereLocalParam4D u₁ u, (plan.vOff l₁ hW₁).1))
              (fun u => (m2.sym l₂).sphere.extMap (sphereLocalParam4D u₂ u, (plan.vOff l₂ hW₂).1))
              (sphereLocalCoord4D u₁) (sphereLocalCoord4D u₂) =
            manifoldTransverseSign4D P.orient
              (sphereLocalCoreMap4D (m2.sym l₁).sphere p₁)
              (sphereLocalCoreMap4D (m2.sym l₂).sphere p₂)
              (sphereLocalCoord4D p₁) (sphereLocalCoord4D p₂) := by
          by_cases hll : l₁ = l₂
          · have hgen : ∀ (l' : fb.B.S3.S.κ) (hW₂' : swarmW09CM3HitsOnW'A1 m2 l') (hl_eq : l₁ = l')
                (hEq' : (m2.sym l₁).sphere.parallelPushoff (plan.vOff l₁ hW₁) u₁ =
                  (m2.sym l').sphere.parallelPushoff (plan.vOff l' hW₂') u₂)
                (hu_ne : (⟨l₁, hW₁⟩ : Σ l, swarmW09CM3HitsOnW'A1 m2 l) = ⟨l', hW₂'⟩ → u₁ ≠ u₂),
                ∃ (p₁ p₂ : SphereS2), (l₁, p₁) ≠ (l', p₂) ∧
                  (m2.sym l₁).sphere.core p₁ = (m2.sym l').sphere.core p₂ ∧
                  dist u₁ p₁ < tol.δ_pt l₁ ∧ dist u₂ p₂ < tol.δ_pt l' ∧
                  manifoldTransverseSign4D P.orient
                    (fun u => (m2.sym l₁).sphere.extMap (sphereLocalParam4D u₁ u, (plan.vOff l₁ hW₁).1))
                    (fun u => (m2.sym l').sphere.extMap (sphereLocalParam4D u₂ u, (plan.vOff l' hW₂').1))
                    (sphereLocalCoord4D u₁) (sphereLocalCoord4D u₂) =
                  manifoldTransverseSign4D P.orient
                    (sphereLocalCoreMap4D (m2.sym l₁).sphere p₁)
                    (sphereLocalCoreMap4D (m2.sym l').sphere p₂)
                    (sphereLocalCoord4D p₁) (sphereLocalCoord4D p₂) := by
              rintro _ hW₂' rfl hEq' hu_ne
              by_cases hWW : hW₁ = hW₂'
              · subst hWW
                obtain ⟨e, hdist, hsgn⟩ := tol.stab_sym_same_eq l₁ (plan.vOff l₁ hW₁) (p6d_vOff_lt_ε plan l₁ hW₁)
                let q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
                    (m2.sym l₁).sphere.parallelPushoff (plan.vOff l₁ hW₁) q.1 =
                    (m2.sym l₁).sphere.parallelPushoff (plan.vOff l₁ hW₁) q.2} := ⟨(u₁, u₂), hu_ne rfl, hEq'⟩
                let p := e.symm q
                have hpeq : e p = q := e.apply_symm_apply q
                exact ⟨p.1.1, p.1.2, fun he => p.2.1 (Prod.mk.inj he).2, p.2.2,
                  by simpa [p, hpeq, q] using (hdist p).1, by simpa [p, hpeq, q] using (hdist p).2,
                  by simpa [p, hpeq, q] using hsgn p⟩
              · have hv_ne : plan.vOff l₁ hW₁ ≠ plan.vOff l₁ hW₂' := fun he => hWW (plan.vOff_inj l₁ he)
                obtain ⟨e, hdist, hsgn⟩ := tol.stab_sym_same_ne l₁ (plan.vOff l₁ hW₁) (plan.vOff l₁ hW₂')
                  (p6d_vOff_lt_ε plan l₁ hW₁) (p6d_vOff_lt_ε plan l₁ hW₂') hv_ne
                let q : {q : SphereS2 × SphereS2 |
                    (m2.sym l₁).sphere.parallelPushoff (plan.vOff l₁ hW₁) q.1 =
                    (m2.sym l₁).sphere.parallelPushoff (plan.vOff l₁ hW₂') q.2} := ⟨(u₁, u₂), hEq'⟩
                let p := e.symm q
                have hpeq : e p = q := e.apply_symm_apply q
                exact ⟨p.1.1, p.1.2, fun he => p.2.1 (Prod.mk.inj he).2, p.2.2,
                  by simpa [p, hpeq, q] using (hdist p).1, by simpa [p, hpeq, q] using (hdist p).2,
                  by simpa [p, hpeq, q] using hsgn p⟩
            exact hgen l₂ hW₂ hll hEq (fun hsig => by
              have heq_all : (k, b, h1.1.1, h1.1.2) = (k', b', h2.1.1, h2.1.2) := by
                by_contra hne_all; exact p6d_sigma_ne_of_ne h1 h2 hne_all hsig
              have hk : k = k' := congrArg (fun t => t.1) heq_all; subst hk
              have hb : b = b' := congrArg (fun t => t.2.1) heq_all; subst hb
              have hh : h1 = h2 := Subtype.ext (Prod.ext (congrArg (fun t => t.2.2.1) heq_all)
                (congrArg (fun t => t.2.2.2) heq_all))
              subst hh
              exact fun hu => hne (by have := p6d_inner_pt_inj pc h1 hu; subst this; rfl))
          · obtain ⟨e, hdist, hsgn⟩ := tol.stab_sym_ne l₁ l₂ hll (plan.vOff l₁ hW₁) (plan.vOff l₂ hW₂)
              (p6d_vOff_lt_ε plan l₁ hW₁) (p6d_vOff_lt_ε plan l₂ hW₂)
            let q : {q : SphereS2 × SphereS2 |
                (m2.sym l₁).sphere.parallelPushoff (plan.vOff l₁ hW₁) q.1 =
                (m2.sym l₂).sphere.parallelPushoff (plan.vOff l₂ hW₂) q.2} := ⟨(u₁, u₂), hEq⟩
            let p := e.symm q
            have hpeq : e p = q := e.apply_symm_apply q
            exact ⟨p.1.1, p.1.2, fun he => hll (Prod.mk.inj he).1, p.2,
              (by simpa [p, hpeq, q] using (hdist p).1 : dist u₁ p.1.1 < min _ _).trans_le (min_le_left _ _),
              (by simpa [p, hpeq, q] using (hdist p).2 : dist u₂ p.1.2 < min _ _).trans_le (min_le_right _ _),
              by simpa [p, hpeq, q] using hsgn p⟩
        obtain ⟨p₁, p₂, hpne, hpEq, hdu1, hdu2, hsgn_eq⟩ := h_core
        have hx_lt := p6d_inner_sphere_strict pc hi1 hdu1 (tol.pole_clear_sym_left l₁ l₂ ⟨(p₁, p₂), hpne, hpEq⟩)
        have hy_lt := p6d_inner_sphere_strict pc hi2 hdu2 (tol.pole_clear_sym_right l₁ l₂ ⟨(p₁, p₂), hpne, hpEq⟩)
        have hev1 := pc.coreMap_inner_ev k b h1 x hx_lt
        have hev2 := pc.coreMap_inner_ev k' b' h2 y hy_lt
        obtain ⟨σ₁, hσ₁, hfac₁⟩ := swarmW09C_inner_cap_transverseSign_factor_at
          (M := M) (K := K) P.orient (plan.u_g l₁ hW₁) (pc.flip_b k b h1)
        obtain ⟨σ₂, hσ₂, hfac₂⟩ := swarmW09C_inner_cap_transverseSign_factor_at
          (M := M) (K := K) P.orient (plan.u_g l₂ hW₂) (pc.flip_b k' b' h2)
        rw [hfac₁ (m2.sym l₁).sphere (plan.vOff l₁ hW₁).1 (p6dCtr dd k b h1) (pc.c_in_pos k b h1)
          (discCoreMap4D (pc.D_cap k b)) (discCoreMap4D (pc.D_cap k' b')) x.1 y.1 hev1]
        change σ₁ * manifoldTransverseSign4D P.orient
          (fun u => (m2.sym l₁).sphere.extMap (sphereLocalParam4D u₁ u, (plan.vOff l₁ hW₁).1))
          (discCoreMap4D (pc.D_cap k' b')) (sphereLocalCoord4D u₁) y.1 ≠ 0
        have hEq_m1 : (fun u => (m2.sym l₁).sphere.extMap (sphereLocalParam4D u₁ u, (plan.vOff l₁ hW₁).1))
            (sphereLocalCoord4D u₁) = discCoreMap4D (pc.D_cap k' b') y.1 := by
          dsimp only
          rw [sphereLocalParam4D_sphereLocalCoord4D, (m2.sym l₁).sphere.extMap_eq u₁ (plan.vOff l₁ hW₁),
            discCoreMap4D_eq_core, pc.core_inner k' b' h2 y hi2]; exact hEq
        rw [← manifoldTransverseSign4D_swap P.orient hEq_m1,
          hfac₂ (m2.sym l₂).sphere (plan.vOff l₂ hW₂).1 (p6dCtr dd k' b' h2) (pc.c_in_pos k' b' h2)
            (discCoreMap4D (pc.D_cap k' b')) _ y.1 (sphereLocalCoord4D u₁) hev2]
        change σ₁ * (σ₂ * manifoldTransverseSign4D P.orient
          (fun u => (m2.sym l₂).sphere.extMap (sphereLocalParam4D u₂ u, (plan.vOff l₂ hW₂).1))
          (fun u => (m2.sym l₁).sphere.extMap (sphereLocalParam4D u₁ u, (plan.vOff l₁ hW₁).1))
          (sphereLocalCoord4D u₂) (sphereLocalCoord4D u₁)) ≠ 0
        have hEq_m2 : (fun u => (m2.sym l₂).sphere.extMap (sphereLocalParam4D u₂ u, (plan.vOff l₂ hW₂).1))
            (sphereLocalCoord4D u₂) =
            (fun u => (m2.sym l₁).sphere.extMap (sphereLocalParam4D u₁ u, (plan.vOff l₁ hW₁).1))
            (sphereLocalCoord4D u₁) := by
          dsimp only
          rw [sphereLocalParam4D_sphereLocalCoord4D, sphereLocalParam4D_sphereLocalCoord4D,
            (m2.sym l₂).sphere.extMap_eq u₂ (plan.vOff l₂ hW₂), (m2.sym l₁).sphere.extMap_eq u₁ (plan.vOff l₁ hW₁)]
          exact hEq.symm
        rw [← manifoldTransverseSign4D_swap P.orient hEq_m2, hsgn_eq]
        exact mul_ne_zero (by rcases hσ₁ with rfl | rfl <;> decide)
          (mul_ne_zero (by rcases hσ₂ with rfl | rfl <;> decide)
            (p6d_sym_sym_local_sign_ne m2 l₁ l₂ p₁ p₂ hpne hpEq))
  · intro h; exact (hEq (by rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact h)).elim

private def p6d_thinned28_A1
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {dd : SwarmW09CM3CapDodgeDataA1 fb pre m2}
    {tol : SwarmW09CM3GlobalTolerancesA1 fb pre m2 dd}
    {plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 tol.ε_tol tol.δ_pt}
    (pc : SwarmW09CM3PipedCapsA1 fb pre m2 plan dd.dodge tol.δ_pt) :
    SwarmV5FinalM3Thinned28_A1 fb pre m2 where
  D_capA := fun k => pc.D_cap k false
  D_capB := fun k => pc.D_cap k true
  D_capA_bij := fun k => pc.D_cap_bij k false
  D_capB_bij := fun k => pc.D_cap_bij k true
  pipeSet := fun k b => ⋃ h : swarmW09CM3HitsOnUA1 m2 k b, pc.imgBall k b h
  hitIdx := fun k b => {l | ∃ h : swarmW09CM3HitsOnUA1 m2 k b, h.1.1 = l}
  hitIdx_meets := fun k b l ⟨h, hl⟩ => by
    subst hl
    refine ⟨swarmV5FinalUCore fb k b h.1.2.1, ?_, (m2.W' h.1.1).range_core_subset ⟨h.1.2.2, h.2.symm⟩⟩
    cases b
    · exact (fb.U.meridianA_tubed k).range_core_subset ⟨h.1.2.1, rfl⟩
    · exact (fb.U.meridianB_tubed k).range_core_subset ⟨h.1.2.1, rfl⟩
  D_cap_outer_eq := fun k b p hp => by
    have h1 := pc.outer_eq k b p hp
    rw [swarmW09CUDisc_framing] at h1
    cases b <;> exact h1
  D_cap_inner_sub := fun k b p hp => by
    have h1 := pc.inner_sub k b p hp
    rcases h1 with (⟨q, hq, hqEq⟩ | hP) | hS
    · left; left; refine ⟨q, hq, ?_⟩
      rw [swarmW09CUDisc_framing] at hqEq
      cases b <;> exact hqEq
    · exact Or.inl (Or.inr (by cases b <;> exact hP))
    · right; obtain ⟨h, hh⟩ := mem_iUnion.mp hS
      exact mem_iUnion₂.mpr ⟨h.1.1, ⟨h, rfl⟩, by cases b <;> exact hh⟩
  D_cap_inner_core_sub := fun k b x hx => by
    rcases p6d_zone_cases pc k b x with ho | ⟨h, ht⟩ | ⟨h, hi⟩
    · left; left
      have hce : (if b then (pc.D_cap k true).core else (pc.D_cap k false).core) x = (pc.D_cap k b).core x := by
        cases b <;> rfl
      rw [hce, pc.core_outer k b x ho]
      exact ⟨⟨dd.dodge.ψ k b x.1, dd.dodge.maps_closedD2 k b x⟩,
        (dd.dodge.norm_lt_half_iff k b x.1).mpr hx, rfl⟩
    · left; right
      have hce : (if b then (pc.D_cap k true).core else (pc.D_cap k false).core) x = (pc.D_cap k b).core x := by
        cases b <;> rfl
      rw [hce]; exact mem_iUnion.mpr ⟨h, pc.core_tube_mem k b h x ht.1 ht.2⟩
    · right
      have hce : (if b then (pc.D_cap k true).core else (pc.D_cap k false).core) x = (pc.D_cap k b).core x := by
        cases b <;> rfl
      rw [hce, pc.core_inner k b h x hi]
      exact mem_iUnion₂.mpr ⟨h.1.1, ⟨h, rfl⟩, ⟨(_, _), rfl⟩⟩
  pipeSet_sub_W' := fun k b => iUnion_subset fun h =>
    (pc.imgBall_sub_W' k b h).trans (subset_biUnion_of_mem
      (u := fun l => Set.range (m2.W' l).framing)
      (show h.1.1 ∈ {l | ∃ h : swarmW09CM3HitsOnUA1 m2 k b, h.1.1 = l} from ⟨h, rfl⟩))
  pipeSet_avoid_bodyPunc := fun k b m => Set.disjoint_iUnion_left.mpr fun h =>
    pc.imgBall_avoid_bodyPunc k b h m
  pipeSet_avoid_collar := fun k b m => Set.disjoint_iUnion_left.mpr fun h =>
    pc.imgBall_avoid_collar k b h m
  pipeSet_avoid_outer_meridian := fun k b m c => Set.disjoint_iUnion_left.mpr fun h =>
    pc.imgBall_avoid_outer_meridian k b h m c
  cap_whitney_clear := fun k b => by cases b <;> exact pc.whitney_clear k _
  cap_transverse := fun k l b b' x y hne => by
    have h := p6d_cap_transverse_A1 pc k l b b' x y hne
    cases b <;> cases b' <;> exact h

end PipedCapTransversalityAndBlocksA1

/-! ## Section 4: Disjoint-Block Clause-6 Involutions & `η_fill`-Controlled Filling Discs -/

section Clause6BlockInvolutionAndFillA1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

private lemma p6d_inv_of_blocks {X α : Type*} (R : X → X → Prop) (block : X → α)
    (hblock : ∀ a : α, ∃ inv : {x : X // block x = a} → {x : X // block x = a},
      Function.Involutive inv ∧ (∀ x, inv x ≠ x) ∧ ∀ x, R x.1 (inv x).1) :
    ∃ inv : X → X, Function.Involutive inv ∧ (∀ x, inv x ≠ x) ∧ ∀ x, R x (inv x) := by
  classical
  choose invA hinv hne hR using hblock
  refine ⟨fun x => (invA (block x) ⟨x, rfl⟩).1, ?_, ?_, fun x => hR (block x) ⟨x, rfl⟩⟩
  · intro x
    let y := invA (block x) ⟨x, rfl⟩
    have hy : block y.1 = block x := y.2
    have hgen : ∀ (a b : α) (hab : a = b) (p : {z : X // block z = a}),
        (invA a p).1 = (invA b ⟨p.1, p.2.trans hab⟩).1 := by rintro _ _ rfl _; rfl
    change (invA (block y.1) ⟨y.1, rfl⟩).1 = x
    rw [hgen (block y.1) (block x) hy ⟨y.1, rfl⟩]
    have hsub : (⟨y.1, rfl.trans hy⟩ : {z : X // block z = block x}) = y := Subtype.ext rfl
    rw [hsub]
    exact congrArg Subtype.val (hinv (block x) ⟨x, rfl⟩)
  · intro x he
    exact hne (block x) ⟨x, rfl⟩ (Subtype.ext he)

private def p6dCapZone
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {dd : SwarmW09CM3CapDodgeDataA1 fb pre m2}
    {tol : SwarmW09CM3GlobalTolerancesA1 fb pre m2 dd}
    {plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 tol.ε_tol tol.δ_pt}
    (pc : SwarmW09CM3PipedCapsA1 fb pre m2 plan dd.dodge tol.δ_pt)
    (k : fb.B.S3.S.κ) (b : Bool) (x : ClosedD2) :
    Option (swarmW09CM3HitsOnUA1 m2 k b) := by
  classical
  exact if hx : ∃ h, p6dIsInner pc k b h x then some hx.choose else none

private lemma p6dCapZone_eq_some_iff
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {dd : SwarmW09CM3CapDodgeDataA1 fb pre m2}
    {tol : SwarmW09CM3GlobalTolerancesA1 fb pre m2 dd}
    {plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 tol.ε_tol tol.δ_pt}
    (pc : SwarmW09CM3PipedCapsA1 fb pre m2 plan dd.dodge tol.δ_pt)
    {k : fb.B.S3.S.κ} {b : Bool} {x : ClosedD2} {h : swarmW09CM3HitsOnUA1 m2 k b} :
    p6dCapZone pc k b x = some h ↔ p6dIsInner pc k b h x := by
  classical
  unfold p6dCapZone; split_ifs with hx
  · constructor
    · intro he; cases he; exact hx.choose_spec
    · intro hi
      congr 1
      exact p6d_ball_unique pc
        (hx.choose_spec.trans (by linarith [pc.ρ_exc_pos k b hx.choose]))
        (hi.trans (by linarith [pc.ρ_exc_pos k b h]))
  · exact ⟨fun he => (by cases he), fun hi => (hx ⟨h, hi⟩).elim⟩

private lemma p6dCapZone_eq_none_of_outer
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {dd : SwarmW09CM3CapDodgeDataA1 fb pre m2}
    {tol : SwarmW09CM3GlobalTolerancesA1 fb pre m2 dd}
    {plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 tol.ε_tol tol.δ_pt}
    (pc : SwarmW09CM3PipedCapsA1 fb pre m2 plan dd.dodge tol.δ_pt)
    {k : fb.B.S3.S.κ} {b : Bool} {x : ClosedD2} (ho : p6dIsOuter pc k b x) :
    p6dCapZone pc k b x = none := by
  classical
  unfold p6dCapZone; rw [dite_eq_right]
  rintro ⟨h, hi⟩; unfold p6dIsOuter at ho; unfold p6dIsInner at hi
  linarith [ho h, hi, pc.ρ_exc_pos k b h]

private lemma p6d_outer_of_zone_none_hit
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {dd : SwarmW09CM3CapDodgeDataA1 fb pre m2}
    {tol : SwarmW09CM3GlobalTolerancesA1 fb pre m2 dd}
    {plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 tol.ε_tol tol.δ_pt}
    (pc : SwarmW09CM3PipedCapsA1 fb pre m2 plan dd.dodge tol.δ_pt)
    {k k' : fb.B.S3.S.κ} {b b' : Bool} {x y : ClosedD2}
    (hnone : p6dCapZone pc k b x = none) (hne : (k, b, x) ≠ (k', b', y))
    (hEq : (pc.D_cap k b).core x = (pc.D_cap k' b').core y) :
    p6dIsOuter pc k b x := by
  rcases p6d_zone_cases pc k b x with ho | ⟨h, ht⟩ | ⟨h, hi⟩
  · exact ho
  · exact (p6d_tube_no_hit pc ht hne hEq).elim
  · rw [(p6dCapZone_eq_some_iff pc).mpr hi] at hnone; cases hnone

private lemma p6d_block_IO
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {dd : SwarmW09CM3CapDodgeDataA1 fb pre m2}
    {tol : SwarmW09CM3GlobalTolerancesA1 fb pre m2 dd}
    {plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 tol.ε_tol tol.δ_pt}
    (pc : SwarmW09CM3PipedCapsA1 fb pre m2 plan dd.dodge tol.δ_pt)
    (k k' : fb.B.S3.S.κ) (b b' : Bool) (h : swarmW09CM3HitsOnUA1 m2 k b) :
    let f : C(ClosedD2, M) := (pc.D_cap k b).core
    let g : C(ClosedD2, M) := (pc.D_cap k' b').core
    let fMap : Euc 2 → M := discCoreMap4D (pc.D_cap k b)
    let gMap : Euc 2 → M := discCoreMap4D (pc.D_cap k' b')
    let B := {p : ClosedD2 × ClosedD2 | p6dIsInner pc k b h p.1 ∧ p6dIsOuter pc k' b' p.2 ∧ f p.1 = g p.2}
    ∃ inv : B → B, Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient fMap gMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient fMap gMap p.1.1.1 p.1.2.1))) ∧
      (∀ p : B, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f g p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2.2 (inv p).2.2.2 z) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧ HasControlDiameter r η_fill (Set.range D)) := by
  classical
  intro f g fMap gMap B
  let l := h.1.1
  let hW := swarmW09CM3HitUToW'A1 h
  let v := plan.vOff l hW
  let u_g := plan.u_g l hW
  let fl := pc.flip_b k b h
  obtain ⟨e_st, hdist_st, hsgn_st⟩ := tol.stab_U_sym l k' b' v (p6d_vOff_lt_ε plan l hW)
  let S₀ := {p : SphereS2 × ClosedD2 | (m2.sym l).sphere.core p.1 = swarmV5FinalUCore fb k' b' p.2}
  let inv₀ : S₀ → S₀ := Classical.choose (m2.sym_pair_fill_U l k' b')
  have hinv₀_spec := Classical.choose_spec (m2.sym_pair_fill_U l k' b')
  let toU (p : S₀) : {q : ClosedD2 × SphereS2 | swarmV5FinalUCore fb k' b' q.1 = (m2.sym l).sphere.core q.2} :=
    ⟨(p.1.2, p.1.1), p.2.symm⟩
  have hmeet_of_S₀ : ∀ p : S₀,
      (Set.range (m2.sym l).sphere.framing ∩ Set.range (swarmV5FinalUCore fb k' b')).Nonempty := fun p =>
    ⟨(m2.sym l).sphere.core p.1.1, (m2.sym l).sphere.range_core_subset ⟨p.1.1, rfl⟩, ⟨p.1.2, p.2.symm⟩⟩
  have hfwd_ex : ∀ p : S₀, ∃ q : B,
      p6dInnerPt pc k b h q.1.1 = (e_st (toU p)).1.2 ∧
      q.1.2 = (e_st (toU p)).1.1 ∧
      ‖q.1.1.1 - p6dCtr dd k b h‖ < 1 / 2 * pc.ρ_exc k b h ∧
      q.1.2 ∉ dd.W_dodge k' b' ∧ ‖q.1.2.1‖ < 1 := fun p => by
    let qt := e_st (toU p)
    have hd1 : dist qt.1.1 p.1.2 < tol.δ_pt l := (hdist_st (toU p)).1
    have hd2 : dist qt.1.2 p.1.1 < tol.δ_pt l := (hdist_st (toU p)).2
    have hdy : dist qt.1.1 p.1.2 < dd.δ_dodge_U k' b' :=
      lt_of_lt_of_le hd1 (tol.δ_le_dodge_U l k' b' (hmeet_of_S₀ p))
    have hy_nWd : qt.1.1 ∉ dd.W_dodge k' b' := dd.δ_dodge_U_avoid_Wd k' b' l p qt.1.1 hdy
    have hy_st := p6d_not_Wd_strict_outer pc hy_nWd
    have hy1 : ‖qt.1.1.1‖ < 1 := by
      have h1 := dd.δ_dodge_U_lt_half k' b' l p
      have h2 : dist qt.1.1.1 p.1.2.1 < dd.δ_dodge_U k' b' := by simpa [Subtype.dist_eq] using hdy
      have htri : ‖qt.1.1.1‖ ≤ ‖p.1.2.1‖ + dist qt.1.1.1 p.1.2.1 := by
        rw [dist_eq_norm]; simpa using norm_add_le p.1.2.1 (qt.1.1.1 - p.1.2.1)
      linarith
    obtain ⟨x, _, hx_lt, hxu⟩ := p6d_inner_inv_spec pc h hd2 (tol.pole_clear_U l k' b' p)
    have hEq : f x = g qt.1.1 := by
      dsimp only [f, g]; rw [pc.core_inner k b h x hx_lt.le, hy_st.2.2.1]
      change (m2.sym l).sphere.parallelPushoff v (p6dInnerPt pc k b h x) = _
      rw [hxu]; exact qt.2.symm
    exact ⟨⟨(x, qt.1.1), hx_lt.le, fun h' => (hy_st.1 h').le, hEq⟩, hxu, rfl, hx_lt, hy_nWd, hy1⟩
  choose fwd hfwd_u hfwd_y hfwd_lt hfwd_nWd hfwd_y1 using hfwd_ex
  have hfwd_bij : Function.Bijective fwd := by
    constructor
    · intro p₁ p₂ he
      have hu : (e_st (toU p₁)).1.2 = (e_st (toU p₂)).1.2 :=
        (hfwd_u p₁).symm.trans ((congrArg (fun q : B => p6dInnerPt pc k b h q.1.1) he).trans (hfwd_u p₂))
      have hy : (e_st (toU p₁)).1.1 = (e_st (toU p₂)).1.1 :=
        (hfwd_y p₁).symm.trans ((congrArg (fun q : B => q.1.2) he).trans (hfwd_y p₂))
      have htu : toU p₁ = toU p₂ := e_st.injective (Subtype.ext (Prod.ext hy hu))
      exact Subtype.ext (Prod.ext (congrArg (fun t => t.1.2) htu) (congrArg (fun t => t.1.1) htu))
    · intro q
      have hEq := q.2.2.2
      dsimp only [f, g] at hEq
      rw [pc.core_inner k b h q.1.1 q.2.1, pc.core_outer k' b' q.1.2 q.2.2.1] at hEq
      let y' : ClosedD2 := ⟨dd.dodge.ψ k' b' q.1.2.1, dd.dodge.maps_closedD2 k' b' q.1.2⟩
      let u' : SphereS2 := p6dInnerPt pc k b h q.1.1
      let qt : {q : ClosedD2 × SphereS2 | swarmV5FinalUCore fb k' b' q.1 =
          (m2.sym l).sphere.parallelPushoff v q.2} := ⟨(y', u'), hEq.symm⟩
      let pU := e_st.symm qt
      have hpU_eq : e_st pU = qt := e_st.apply_symm_apply qt
      let p : S₀ := ⟨(pU.1.2, pU.1.1), pU.2.symm⟩
      have hdy : dist y' p.1.2 < dd.δ_dodge_U k' b' :=
        lt_of_lt_of_le (by simpa [p, pU, hpU_eq, qt] using (hdist_st pU).1)
          (tol.δ_le_dodge_U l k' b' (hmeet_of_S₀ p))
      obtain ⟨_, hy_fix⟩ := p6d_outer_eq_of_not_Wd (dd.δ_dodge_U_avoid_Wd k' b' l p y' hdy)
      refine ⟨p, Subtype.ext (Prod.ext ?_ ?_)⟩
      · apply p6d_inner_pt_inj pc h
        rw [hfwd_u p]; change (e_st pU).1.2 = u'; rw [hpU_eq]
      · rw [hfwd_y p]; change (e_st pU).1.1 = q.1.2; rw [hpU_eq]
        exact Subtype.ext hy_fix
  let eB : S₀ ≃ B := Equiv.ofBijective fwd hfwd_bij
  have heB_apply : ∀ p, eB p = fwd p := fun _ => rfl
  obtain ⟨σ, hσ, hfac⟩ := swarmW09C_inner_cap_transverseSign_factor_at
    (M := M) (K := K) P.orient u_g fl
  have hsgn_fwd : ∀ p : S₀,
      manifoldTransverseSign4D P.orient fMap gMap (fwd p).1.1.1 (fwd p).1.2.1 =
      σ * manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D (m2.sym l).sphere p.1.1)
        (if b' then discCoreMap4D (fb.U.meridianB_tubed k') else discCoreMap4D (fb.U.meridianA_tubed k'))
        (sphereLocalCoord4D p.1.1) p.1.2.1 := fun p => by
    have hev1 := pc.coreMap_inner_ev k b h (fwd p).1.1 (hfwd_lt p)
    have hev2 := (p6d_not_Wd_strict_outer pc (hfwd_nWd p)).2.2.2 (hfwd_y1 p)
    rw [hfac (m2.sym l).sphere v.1 (p6dCtr dd k b h) (pc.c_in_pos k b h) fMap gMap
      (fwd p).1.1.1 (fwd p).1.2.1 hev1]
    change σ * manifoldTransverseSign4D P.orient
      (fun u => (m2.sym l).sphere.extMap (sphereLocalParam4D (p6dInnerPt pc k b h (fwd p).1.1) u, v.1))
      gMap (sphereLocalCoord4D (p6dInnerPt pc k b h (fwd p).1.1)) (fwd p).1.2.1 = _
    have hEq_loc : (fun u => (m2.sym l).sphere.extMap
        (sphereLocalParam4D (p6dInnerPt pc k b h (fwd p).1.1) u, v.1))
          (sphereLocalCoord4D (p6dInnerPt pc k b h (fwd p).1.1)) =
        gMap (fwd p).1.2.1 := by
      dsimp only [gMap]
      rw [sphereLocalParam4D_sphereLocalCoord4D, (m2.sym l).sphere.extMap_eq _ v, discCoreMap4D_eq_core]
      have := (fwd p).2.2.2; dsimp only [f, g] at this
      rw [pc.core_inner k b h (fwd p).1.1 (fwd p).2.1] at this; exact this
    rw [← manifoldTransverseSign4D_swap P.orient hEq_loc,
      swarmV5FinalM3_sign_congr_nhds P.orient hev2 Filter.EventuallyEq.rfl]
    have hst := hsgn_st (toU p)
    rw [← hfwd_u p, ← hfwd_y p] at hst
    rw [hst]
    have hEq_core : discCoreMap4D (swarmW09CUDisc fb k' b') p.1.2.1 =
        sphereLocalCoreMap4D (m2.sym l).sphere p.1.1 (sphereLocalCoord4D p.1.1) := by
      rw [discCoreMap4D_eq_core, swarmW09CUDisc_core]
      unfold sphereLocalCoreMap4D
      rw [sphereLocalParam4D_sphereLocalCoord4D, (m2.sym l).sphere.extMap_eq _ ⟨0, mem_closedBall_self zero_le_one⟩]
      exact p.2.symm
    rw [← manifoldTransverseSign4D_swap P.orient hEq_core, swarmW09CUDisc_discCoreMap]
  let invB : B → B := fun q => eB (inv₀ (eB.symm q))
  refine ⟨invB, fun q => by dsimp only [invB, inv₀]; rw [eB.symm_apply_apply, hinv₀_spec.1, eB.apply_symm_apply],
    fun q he => hinv₀_spec.2.1 (eB.symm q) (eB.injective (he.trans (eB.apply_symm_apply q).symm)), ?_, ?_⟩
  · intro q
    let p := eB.symm q
    have hq_eq : q = fwd p := (eB.apply_symm_apply q).symm
    have hinv_eq : invB q = fwd (inv₀ p) := rfl
    rw [hinv_eq, hq_eq, hsgn_fwd (inv₀ p), hsgn_fwd p]
    refine p6d_mul_sign_decide_flip hσ ?_ ?_ (hinv₀_spec.2.2.1 p)
    · rw [← swarmW09CUDisc_discCoreMap]; exact p6d_sym_U_local_sign_ne m2 l k' b' p.1.1 p.1.2 p.2
    · rw [← swarmW09CUDisc_discCoreMap]; exact p6d_sym_U_local_sign_ne m2 l k' b' (inv₀ p).1.1 (inv₀ p).1.2 (inv₀ p).2
  · intro q
    let p := eB.symm q
    have hq_eq : q = fwd p := (eB.apply_symm_apply q).symm
    have hinv_eq : invB q = fwd (inv₀ p) := rfl
    let ψ_D2 : C(ClosedD2, ClosedD2) :=
      ⟨fun z => ⟨dd.dodge.ψ k' b' z.1, dd.dodge.maps_closedD2 k' b' z⟩,
       ((dd.dodge.ψ k' b').continuous.comp continuous_subtype_val).subtype_mk _⟩
    let w₁ : Euc 2 := pc.c_in k b h • (q.1.1.1 - p6dCtr dd k b h)
    let w₂ : Euc 2 := pc.c_in k b h • ((invB q).1.1.1 - p6dCtr dd k b h)
    have hdist1 : dist q.1.2 p.1.2 < tol.δ_pt l := by
      rw [hq_eq, hfwd_y p]; exact (hdist_st (toU p)).1
    have hdist2 : dist (invB q).1.2 (inv₀ p).1.2 < tol.δ_pt l := by
      rw [hinv_eq, hfwd_y (inv₀ p)]; exact (hdist_st (toU (inv₀ p))).1
    have hseg_out : ∀ t : Set.Icc (0 : ℝ) 1, p6dIsOuter pc k' b' (closedD2SegPath q.1.2 (invB q).1.2 t) := by
      intro t h'
      have hclr := dd.δ_dodge_U_seg_clear k' b' l p h' t
      have hδle := tol.δ_le_dodge_U l k' b' (hmeet_of_S₀ p)
      have hsdist := p6d_seg_dist_le p.1.2 (inv₀ p).1.2 q.1.2 (invB q).1.2 t
      have hmax : max (dist q.1.2 p.1.2) (dist (invB q).1.2 (inv₀ p).1.2) < dd.δ_dodge_U k' b' :=
        max_lt (lt_of_lt_of_le hdist1 hδle) (lt_of_lt_of_le hdist2 hδle)
      have htri := dist_triangle (p6dCtr dd k' b' h')
        (closedD2SegPath q.1.2 (invB q).1.2 t).1 (closedD2SegPath p.1.2 (inv₀ p).1.2 t).1
      have hρlt := pc.ρ_exc_lt_max k' b' h'
      have h1 : dd.dodge.ρ_cap_max k' b' h'.1.2.1 ≤ max (dd.dodge.ρ_cap_max k' b' h'.1.2.1) (dd.δ_dodge_U k' b') :=
        le_max_left _ _
      have h2 : dd.δ_dodge_U k' b' ≤ max (dd.dodge.ρ_cap_max k' b' h'.1.2.1) (dd.δ_dodge_U k' b') :=
        le_max_right _ _
      have hd_eq : dist (closedD2SegPath q.1.2 (invB q).1.2 t).1 (p6dCtr dd k' b' h') =
          ‖(closedD2SegPath q.1.2 (invB q).1.2 t).1 - p6dCtr dd k' b' h'‖ := dist_eq_norm _ _
      rw [dist_comm (p6dCtr dd k' b' h') (closedD2SegPath q.1.2 (invB q).1.2 t).1, hd_eq] at htri
      have hsdist' : dist (closedD2SegPath q.1.2 (invB q).1.2 t).1 (closedD2SegPath p.1.2 (inv₀ p).1.2 t).1 ≤
          max (dist q.1.2 p.1.2) (dist (invB q).1.2 (inv₀ p).1.2) := by
        simpa [Subtype.dist_eq] using hsdist
      linarith [pc.ρ_exc_pos k' b' h']
    refine tol.upgrade_sym_U l k' b' p v u_g fl f g q.1.1 (invB q).1.1 q.1.2 (invB q).1.2 w₁ w₂ ψ_D2
      q.2.2.2 (invB q).2.2.2 (p6d_vOff_lt_ε plan l hW) (plan.u_g_close l hW)
      (by dsimp only [w₁]; rw [hq_eq]; change dist (p6dInnerPt pc k b h (fwd p).1.1) p.1.1 < tol.δ_pt l
          rw [hfwd_u p]; exact (hdist_st (toU p)).2)
      (by dsimp only [w₂]; rw [hinv_eq]; change dist (p6dInnerPt pc k b h (fwd (inv₀ p)).1.1) (inv₀ p).1.1 < tol.δ_pt l
          rw [hfwd_u (inv₀ p)]; exact (hdist_st (toU (inv₀ p))).2)
      hdist1 hdist2
      (Subtype.ext (dd.ψ_fix_outside k' b' q.1.2 (hq_eq ▸ hfwd_nWd p)).1)
      (Subtype.ext (dd.ψ_fix_outside k' b' (invB q).1.2 (hinv_eq ▸ hfwd_nWd (inv₀ p))).1)
      (fun z => (dd.ψ_seg_in_Wd k' b' z).imp Subtype.ext id)
      (fun t => by
        dsimp only [f]
        have hmem := p6d_mem_closedBall_seg q.2.1 (invB q).2.1 t.2.1 t.2.2
        rw [pc.core_inner k b h _ hmem, p6d_smul_sub_seg])
      (fun t => by
        dsimp only [g]
        exact pc.core_outer k' b' (closedD2SegPath q.1.2 (invB q).1.2 t) (hseg_out t))

private lemma p6d_block_OI
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {dd : SwarmW09CM3CapDodgeDataA1 fb pre m2}
    {tol : SwarmW09CM3GlobalTolerancesA1 fb pre m2 dd}
    {plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 tol.ε_tol tol.δ_pt}
    (pc : SwarmW09CM3PipedCapsA1 fb pre m2 plan dd.dodge tol.δ_pt)
    (k k' : fb.B.S3.S.κ) (b b' : Bool) (h' : swarmW09CM3HitsOnUA1 m2 k' b') :
    let f : C(ClosedD2, M) := (pc.D_cap k b).core
    let g : C(ClosedD2, M) := (pc.D_cap k' b').core
    let fMap : Euc 2 → M := discCoreMap4D (pc.D_cap k b)
    let gMap : Euc 2 → M := discCoreMap4D (pc.D_cap k' b')
    let B := {p : ClosedD2 × ClosedD2 | p6dIsOuter pc k b p.1 ∧ p6dIsInner pc k' b' h' p.2 ∧ f p.1 = g p.2}
    ∃ inv : B → B, Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient fMap gMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient fMap gMap p.1.1.1 p.1.2.1))) ∧
      (∀ p : B, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f g p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2.2 (inv p).2.2.2 z) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧ HasControlDiameter r η_fill (Set.range D)) := by
  intro f g fMap gMap B
  obtain ⟨invS, hinvS, hneS, hsgnS, hfillS⟩ := p6d_block_IO pc k' k b' b h'
  let sw : B ≃ {p : ClosedD2 × ClosedD2 | p6dIsInner pc k' b' h' p.1 ∧ p6dIsOuter pc k b p.2 ∧ g p.1 = f p.2} :=
    { toFun := fun p => ⟨(p.1.2, p.1.1), p.2.2.1, p.2.1, p.2.2.2.symm⟩
      invFun := fun q => ⟨(q.1.2, q.1.1), q.2.2.1, q.2.1, q.2.2.2.symm⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let inv : B → B := fun p => sw.symm (invS (sw p))
  refine ⟨inv, fun p => by simp [inv, hinvS _], fun p he => hneS (sw p) (sw.symm.injective (he.trans rfl)), ?_, ?_⟩
  · intro p
    have hEq1 : fMap p.1.1.1 = gMap p.1.2.1 := by
      dsimp only [fMap, gMap]; rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact p.2.2.2
    have hEq2 : fMap (inv p).1.1.1 = gMap (inv p).1.2.1 := by
      dsimp only [fMap, gMap]; rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact (inv p).2.2.2
    rw [← manifoldTransverseSign4D_swap P.orient hEq2, ← manifoldTransverseSign4D_swap P.orient hEq1]
    exact hsgnS (sw p)
  · intro p
    obtain ⟨D, hDbdy, hDav, hDsm⟩ := hfillS (sw p)
    obtain ⟨D', hD'bdy, hD'sub⟩ := swarmV5FinalM3_swap_whitneySegLoop_disc D hDbdy
    exact ⟨D', hD'bdy, hDav.mono_left hD'sub, hDsm.mono hD'sub⟩

private lemma p6d_block_II_core
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {dd : SwarmW09CM3CapDodgeDataA1 fb pre m2}
    {tol : SwarmW09CM3GlobalTolerancesA1 fb pre m2 dd}
    {plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 tol.ε_tol tol.δ_pt}
    (pc : SwarmW09CM3PipedCapsA1 fb pre m2 plan dd.dodge tol.δ_pt)
    (k k' : fb.B.S3.S.κ) (b b' : Bool)
    (h₁ : swarmW09CM3HitsOnUA1 m2 k b) (h₂ : swarmW09CM3HitsOnUA1 m2 k' b')
    (sameBall : Prop)
    (e_st : {p : SphereS2 × SphereS2 | (h₁.1.1, p.1) ≠ (h₂.1.1, p.2) ∧
        (m2.sym h₁.1.1).sphere.core p.1 = (m2.sym h₂.1.1).sphere.core p.2} ≃
      {q : SphereS2 × SphereS2 | (sameBall → q.1 ≠ q.2) ∧
        (m2.sym h₁.1.1).sphere.parallelPushoff (plan.vOff h₁.1.1 (swarmW09CM3HitUToW'A1 h₁)) q.1 =
        (m2.sym h₂.1.1).sphere.parallelPushoff (plan.vOff h₂.1.1 (swarmW09CM3HitUToW'A1 h₂)) q.2})
    (hdist_st : ∀ p, dist (e_st p).1.1 p.1.1 < tol.δ_pt h₁.1.1 ∧ dist (e_st p).1.2 p.1.2 < tol.δ_pt h₂.1.1)
    (hsgn_st : ∀ p,
      manifoldTransverseSign4D P.orient
        (fun u => (m2.sym h₁.1.1).sphere.extMap (sphereLocalParam4D (e_st p).1.1 u, (plan.vOff h₁.1.1 (swarmW09CM3HitUToW'A1 h₁)).1))
        (fun u => (m2.sym h₂.1.1).sphere.extMap (sphereLocalParam4D (e_st p).1.2 u, (plan.vOff h₂.1.1 (swarmW09CM3HitUToW'A1 h₂)).1))
        (sphereLocalCoord4D (e_st p).1.1) (sphereLocalCoord4D (e_st p).1.2) =
      manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D (m2.sym h₁.1.1).sphere p.1.1)
        (sphereLocalCoreMap4D (m2.sym h₂.1.1).sphere p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))
    (hsame_iff : sameBall → ∀ (x₁ x₂ : ClosedD2), x₁ ≠ x₂ ↔ p6dInnerPt pc k b h₁ x₁ ≠ p6dInnerPt pc k' b' h₂ x₂) :
    let f : C(ClosedD2, M) := (pc.D_cap k b).core
    let g : C(ClosedD2, M) := (pc.D_cap k' b').core
    let fMap : Euc 2 → M := discCoreMap4D (pc.D_cap k b)
    let gMap : Euc 2 → M := discCoreMap4D (pc.D_cap k' b')
    let B := {p : ClosedD2 × ClosedD2 | (sameBall → p.1 ≠ p.2) ∧
      p6dIsInner pc k b h₁ p.1 ∧ p6dIsInner pc k' b' h₂ p.2 ∧ f p.1 = g p.2}
    ∃ inv : B → B, Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient fMap gMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient fMap gMap p.1.1.1 p.1.2.1))) ∧
      (∀ p : B, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f g p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2.2.2 (inv p).2.2.2.2 z) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧ HasControlDiameter r η_fill (Set.range D)) := by
  classical
  intro f g fMap gMap B
  let l₁ := h₁.1.1; let hW₁ := swarmW09CM3HitUToW'A1 h₁; let v₁ := plan.vOff l₁ hW₁
  let l₂ := h₂.1.1; let hW₂ := swarmW09CM3HitUToW'A1 h₂; let v₂ := plan.vOff l₂ hW₂
  let S₀ := {p : SphereS2 × SphereS2 | (l₁, p.1) ≠ (l₂, p.2) ∧
    (m2.sym l₁).sphere.core p.1 = (m2.sym l₂).sphere.core p.2}
  let inv₀ : S₀ → S₀ := Classical.choose (m2.sym_pair_fill_sym l₁ l₂)
  have hinv₀_spec := Classical.choose_spec (m2.sym_pair_fill_sym l₁ l₂)
  have hfwd_ex : ∀ p : S₀, ∃ q : B,
      p6dInnerPt pc k b h₁ q.1.1 = (e_st p).1.1 ∧
      p6dInnerPt pc k' b' h₂ q.1.2 = (e_st p).1.2 ∧
      ‖q.1.1.1 - p6dCtr dd k b h₁‖ < 1 / 2 * pc.ρ_exc k b h₁ ∧
      ‖q.1.2.1 - p6dCtr dd k' b' h₂‖ < 1 / 2 * pc.ρ_exc k' b' h₂ := fun p => by
    obtain ⟨x₁, _, hx1_lt, hx1_u⟩ := p6d_inner_inv_spec pc h₁ (hdist_st p).1 (tol.pole_clear_sym_left l₁ l₂ p)
    obtain ⟨x₂, _, hx2_lt, hx2_u⟩ := p6d_inner_inv_spec pc h₂ (hdist_st p).2 (tol.pole_clear_sym_right l₁ l₂ p)
    have hEq : f x₁ = g x₂ := by
      dsimp only [f, g]; rw [pc.core_inner k b h₁ x₁ hx1_lt.le, pc.core_inner k' b' h₂ x₂ hx2_lt.le]
      change (m2.sym l₁).sphere.parallelPushoff v₁ (p6dInnerPt pc k b h₁ x₁) =
        (m2.sym l₂).sphere.parallelPushoff v₂ (p6dInnerPt pc k' b' h₂ x₂)
      rw [hx1_u, hx2_u]; exact (e_st p).2.2
    refine ⟨⟨(x₁, x₂), fun hs => (hsame_iff hs x₁ x₂).mpr (by rw [hx1_u, hx2_u]; exact (e_st p).2.1 hs),
      hx1_lt.le, hx2_lt.le, hEq⟩, hx1_u, hx2_u, hx1_lt, hx2_lt⟩
  choose fwd hfwd_u1 hfwd_u2 hfwd_lt1 hfwd_lt2 using hfwd_ex
  have hfwd_bij : Function.Bijective fwd := by
    constructor
    · intro p₁ p₂ he
      apply e_st.injective; apply Subtype.ext; apply Prod.ext
      · rw [← hfwd_u1 p₁, ← hfwd_u1 p₂]; exact congrArg (fun q : B => p6dInnerPt pc k b h₁ q.1.1) he
      · rw [← hfwd_u2 p₁, ← hfwd_u2 p₂]; exact congrArg (fun q : B => p6dInnerPt pc k' b' h₂ q.1.2) he
    · intro q
      have hEq := q.2.2.2.2; dsimp only [f, g] at hEq
      rw [pc.core_inner k b h₁ q.1.1 q.2.2.1, pc.core_inner k' b' h₂ q.1.2 q.2.2.2.1] at hEq
      let qt : {q : SphereS2 × SphereS2 | (sameBall → q.1 ≠ q.2) ∧
          (m2.sym l₁).sphere.parallelPushoff v₁ q.1 = (m2.sym l₂).sphere.parallelPushoff v₂ q.2} :=
        ⟨(p6dInnerPt pc k b h₁ q.1.1, p6dInnerPt pc k' b' h₂ q.1.2),
         fun hs => (hsame_iff hs q.1.1 q.1.2).mp (q.2.1 hs), hEq⟩
      let p := e_st.symm qt
      have hp_eq : e_st p = qt := e_st.apply_symm_apply qt
      refine ⟨p, Subtype.ext (Prod.ext ?_ ?_)⟩
      · apply p6d_inner_pt_inj pc h₁; rw [hfwd_u1 p, hp_eq]
      · apply p6d_inner_pt_inj pc h₂; rw [hfwd_u2 p, hp_eq]
  let eB : S₀ ≃ B := Equiv.ofBijective fwd hfwd_bij
  obtain ⟨σ₁, hσ₁, hfac₁⟩ := swarmW09C_inner_cap_transverseSign_factor_at
    (M := M) (K := K) P.orient (plan.u_g l₁ hW₁) (pc.flip_b k b h₁)
  obtain ⟨σ₂, hσ₂, hfac₂⟩ := swarmW09C_inner_cap_transverseSign_factor_at
    (M := M) (K := K) P.orient (plan.u_g l₂ hW₂) (pc.flip_b k' b' h₂)
  have hsgn_fwd : ∀ p : S₀,
      manifoldTransverseSign4D P.orient fMap gMap (fwd p).1.1.1 (fwd p).1.2.1 =
      σ₁ * (σ₂ * manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D (m2.sym l₁).sphere p.1.1)
        (sphereLocalCoreMap4D (m2.sym l₂).sphere p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) := fun p => by
    have hev1 := pc.coreMap_inner_ev k b h₁ (fwd p).1.1 (hfwd_lt1 p)
    have hev2 := pc.coreMap_inner_ev k' b' h₂ (fwd p).1.2 (hfwd_lt2 p)
    rw [hfac₁ (m2.sym l₁).sphere v₁.1 (p6dCtr dd k b h₁) (pc.c_in_pos k b h₁) fMap gMap
      (fwd p).1.1.1 (fwd p).1.2.1 hev1]
    change σ₁ * manifoldTransverseSign4D P.orient
      (fun u => (m2.sym l₁).sphere.extMap (sphereLocalParam4D (p6dInnerPt pc k b h₁ (fwd p).1.1) u, v₁.1))
      gMap (sphereLocalCoord4D (p6dInnerPt pc k b h₁ (fwd p).1.1)) (fwd p).1.2.1 = _
    have hEq1 : (fun u => (m2.sym l₁).sphere.extMap
        (sphereLocalParam4D (p6dInnerPt pc k b h₁ (fwd p).1.1) u, v₁.1))
          (sphereLocalCoord4D (p6dInnerPt pc k b h₁ (fwd p).1.1)) = gMap (fwd p).1.2.1 := by
      dsimp only [gMap]
      rw [sphereLocalParam4D_sphereLocalCoord4D, (m2.sym l₁).sphere.extMap_eq _ v₁, discCoreMap4D_eq_core]
      have := (fwd p).2.2.2.2; dsimp only [f, g] at this
      rw [pc.core_inner k b h₁ (fwd p).1.1 (fwd p).2.2.1] at this; exact this
    rw [← manifoldTransverseSign4D_swap P.orient hEq1,
      hfac₂ (m2.sym l₂).sphere v₂.1 (p6dCtr dd k' b' h₂) (pc.c_in_pos k' b' h₂) gMap _
        (fwd p).1.2.1 (sphereLocalCoord4D (p6dInnerPt pc k b h₁ (fwd p).1.1)) hev2]
    change σ₁ * (σ₂ * manifoldTransverseSign4D P.orient
      (fun u => (m2.sym l₂).sphere.extMap (sphereLocalParam4D (p6dInnerPt pc k' b' h₂ (fwd p).1.2) u, v₂.1))
      (fun u => (m2.sym l₁).sphere.extMap (sphereLocalParam4D (p6dInnerPt pc k b h₁ (fwd p).1.1) u, v₁.1))
      (sphereLocalCoord4D (p6dInnerPt pc k' b' h₂ (fwd p).1.2))
      (sphereLocalCoord4D (p6dInnerPt pc k b h₁ (fwd p).1.1))) = _
    have hEq2 : (fun u => (m2.sym l₂).sphere.extMap
        (sphereLocalParam4D (p6dInnerPt pc k' b' h₂ (fwd p).1.2) u, v₂.1))
          (sphereLocalCoord4D (p6dInnerPt pc k' b' h₂ (fwd p).1.2)) =
      (fun u => (m2.sym l₁).sphere.extMap
        (sphereLocalParam4D (p6dInnerPt pc k b h₁ (fwd p).1.1) u, v₁.1))
          (sphereLocalCoord4D (p6dInnerPt pc k b h₁ (fwd p).1.1)) := by
      dsimp only
      rw [sphereLocalParam4D_sphereLocalCoord4D, sphereLocalParam4D_sphereLocalCoord4D,
        (m2.sym l₂).sphere.extMap_eq _ v₂, (m2.sym l₁).sphere.extMap_eq _ v₁]
      change (m2.sym l₂).sphere.parallelPushoff v₂ (p6dInnerPt pc k' b' h₂ (fwd p).1.2) =
        (m2.sym l₁).sphere.parallelPushoff v₁ (p6dInnerPt pc k b h₁ (fwd p).1.1)
      rw [hfwd_u1 p, hfwd_u2 p]; exact (e_st p).2.2.symm
    rw [← manifoldTransverseSign4D_swap P.orient hEq2]
    have hst := hsgn_st p
    rw [← hfwd_u1 p, ← hfwd_u2 p] at hst
    rw [hst]
  let invB : B → B := fun q => eB (inv₀ (eB.symm q))
  refine ⟨invB, fun q => by dsimp only [invB, inv₀]; rw [eB.symm_apply_apply, hinv₀_spec.1, eB.apply_symm_apply],
    fun q he => hinv₀_spec.2.1 (eB.symm q) (eB.injective (he.trans (eB.apply_symm_apply q).symm)), ?_, ?_⟩
  · intro q
    let p := eB.symm q
    have hq_eq : q = fwd p := (eB.apply_symm_apply q).symm
    have hinv_eq : invB q = fwd (inv₀ p) := rfl
    rw [hinv_eq, hq_eq, hsgn_fwd (inv₀ p), hsgn_fwd p]
    have hs1 : manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D (m2.sym l₁).sphere p.1.1)
        (sphereLocalCoreMap4D (m2.sym l₂).sphere p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) ≠ 0 :=
      p6d_sym_sym_local_sign_ne m2 l₁ l₂ p.1.1 p.1.2 p.2.1 p.2.2
    have hs2 : manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D (m2.sym l₁).sphere (inv₀ p).1.1)
        (sphereLocalCoreMap4D (m2.sym l₂).sphere (inv₀ p).1.2)
        (sphereLocalCoord4D (inv₀ p).1.1) (sphereLocalCoord4D (inv₀ p).1.2) ≠ 0 :=
      p6d_sym_sym_local_sign_ne m2 l₁ l₂ (inv₀ p).1.1 (inv₀ p).1.2 (inv₀ p).2.1 (inv₀ p).2.2
    exact p6d_mul_sign_decide_flip hσ₁
      (mul_ne_zero (by rcases hσ₂ with rfl | rfl <;> decide) hs1)
      (mul_ne_zero (by rcases hσ₂ with rfl | rfl <;> decide) hs2)
      (p6d_mul_sign_decide_flip hσ₂ hs1 hs2 (hinv₀_spec.2.2.1 p))
  · intro q
    let p := eB.symm q
    have hq_eq : q = fwd p := (eB.apply_symm_apply q).symm
    have hinv_eq : invB q = fwd (inv₀ p) := rfl
    let w₁ := pc.c_in k b h₁ • (q.1.1.1 - p6dCtr dd k b h₁)
    let w₂ := pc.c_in k b h₁ • ((invB q).1.1.1 - p6dCtr dd k b h₁)
    let z₁ := pc.c_in k' b' h₂ • (q.1.2.1 - p6dCtr dd k' b' h₂)
    let z₂ := pc.c_in k' b' h₂ • ((invB q).1.2.1 - p6dCtr dd k' b' h₂)
    refine tol.upgrade_sym_sym l₁ l₂ p v₁ v₂ (plan.u_g l₁ hW₁) (plan.u_g l₂ hW₂)
      (pc.flip_b k b h₁) (pc.flip_b k' b' h₂) f g q.1.1 (invB q).1.1 q.1.2 (invB q).1.2 w₁ w₂ z₁ z₂
      q.2.2.2.2 (invB q).2.2.2.2 (p6d_vOff_lt_ε plan l₁ hW₁) (p6d_vOff_lt_ε plan l₂ hW₂)
      (plan.u_g_close l₁ hW₁) (plan.u_g_close l₂ hW₂)
      (by dsimp only [w₁]; rw [hq_eq]; change dist (p6dInnerPt pc k b h₁ (fwd p).1.1) p.1.1 < tol.δ_pt l₁
          rw [hfwd_u1 p]; exact (hdist_st p).1)
      (by dsimp only [w₂]; rw [hinv_eq]; change dist (p6dInnerPt pc k b h₁ (fwd (inv₀ p)).1.1) (inv₀ p).1.1 < tol.δ_pt l₁
          rw [hfwd_u1 (inv₀ p)]; exact (hdist_st (inv₀ p)).1)
      (by dsimp only [z₁]; rw [hq_eq]; change dist (p6dInnerPt pc k' b' h₂ (fwd p).1.2) p.1.2 < tol.δ_pt l₂
          rw [hfwd_u2 p]; exact (hdist_st p).2)
      (by dsimp only [z₂]; rw [hinv_eq]; change dist (p6dInnerPt pc k' b' h₂ (fwd (inv₀ p)).1.2) (inv₀ p).1.2 < tol.δ_pt l₂
          rw [hfwd_u2 (inv₀ p)]; exact (hdist_st (inv₀ p)).2)
      (fun t => by
        dsimp only [f]
        have hmem := p6d_mem_closedBall_seg q.2.2.1 (invB q).2.2.1 t.2.1 t.2.2
        rw [pc.core_inner k b h₁ _ hmem, p6d_smul_sub_seg])
      (fun t => by
        dsimp only [g]
        have hmem := p6d_mem_closedBall_seg q.2.2.2.1 (invB q).2.2.2.1 t.2.1 t.2.2
        rw [pc.core_inner k' b' h₂ _ hmem, p6d_smul_sub_seg])

private lemma p6d_block_II_ne
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {dd : SwarmW09CM3CapDodgeDataA1 fb pre m2}
    {tol : SwarmW09CM3GlobalTolerancesA1 fb pre m2 dd}
    {plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 tol.ε_tol tol.δ_pt}
    (pc : SwarmW09CM3PipedCapsA1 fb pre m2 plan dd.dodge tol.δ_pt)
    (k k' : fb.B.S3.S.κ) (b b' : Bool)
    (h₁ : swarmW09CM3HitsOnUA1 m2 k b) (h₂ : swarmW09CM3HitsOnUA1 m2 k' b')
    (hne_ball : (k, b, h₁.1.1, h₁.1.2) ≠ (k', b', h₂.1.1, h₂.1.2)) :
    let f : C(ClosedD2, M) := (pc.D_cap k b).core
    let g : C(ClosedD2, M) := (pc.D_cap k' b').core
    let fMap : Euc 2 → M := discCoreMap4D (pc.D_cap k b)
    let gMap : Euc 2 → M := discCoreMap4D (pc.D_cap k' b')
    let B := {p : ClosedD2 × ClosedD2 | p6dIsInner pc k b h₁ p.1 ∧ p6dIsInner pc k' b' h₂ p.2 ∧ f p.1 = g p.2}
    ∃ inv : B → B, Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient fMap gMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient fMap gMap p.1.1.1 p.1.2.1))) ∧
      (∀ p : B, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f g p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2.2 (inv p).2.2.2 z) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧ HasControlDiameter r η_fill (Set.range D)) := by
  intro f g fMap gMap B
  have hst_ex : ∃ e_st : {p : SphereS2 × SphereS2 | (h₁.1.1, p.1) ≠ (h₂.1.1, p.2) ∧
        (m2.sym h₁.1.1).sphere.core p.1 = (m2.sym h₂.1.1).sphere.core p.2} ≃
      {q : SphereS2 × SphereS2 | (False → q.1 ≠ q.2) ∧
        (m2.sym h₁.1.1).sphere.parallelPushoff (plan.vOff h₁.1.1 (swarmW09CM3HitUToW'A1 h₁)) q.1 =
        (m2.sym h₂.1.1).sphere.parallelPushoff (plan.vOff h₂.1.1 (swarmW09CM3HitUToW'A1 h₂)) q.2},
      (∀ p, dist (e_st p).1.1 p.1.1 < tol.δ_pt h₁.1.1 ∧ dist (e_st p).1.2 p.1.2 < tol.δ_pt h₂.1.1) ∧
      (∀ p,
        manifoldTransverseSign4D P.orient
          (fun u => (m2.sym h₁.1.1).sphere.extMap (sphereLocalParam4D (e_st p).1.1 u, (plan.vOff h₁.1.1 (swarmW09CM3HitUToW'A1 h₁)).1))
          (fun u => (m2.sym h₂.1.1).sphere.extMap (sphereLocalParam4D (e_st p).1.2 u, (plan.vOff h₂.1.1 (swarmW09CM3HitUToW'A1 h₂)).1))
          (sphereLocalCoord4D (e_st p).1.1) (sphereLocalCoord4D (e_st p).1.2) =
        manifoldTransverseSign4D P.orient
          (sphereLocalCoreMap4D (m2.sym h₁.1.1).sphere p.1.1)
          (sphereLocalCoreMap4D (m2.sym h₂.1.1).sphere p.1.2)
          (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) := by
    by_cases hll : h₁.1.1 = h₂.1.1
    · have hsig := p6d_sigma_ne_of_ne h₁ h₂ hne_ball
      have hgen : ∀ (l' : fb.B.S3.S.κ) (hW₂ : swarmW09CM3HitsOnW'A1 m2 l') (hl_eq : h₁.1.1 = l')
          (hsig' : (⟨h₁.1.1, swarmW09CM3HitUToW'A1 h₁⟩ : Σ l, swarmW09CM3HitsOnW'A1 m2 l) ≠ ⟨l', hW₂⟩),
          ∃ e_st : {p : SphereS2 × SphereS2 | (h₁.1.1, p.1) ≠ (l', p.2) ∧
              (m2.sym h₁.1.1).sphere.core p.1 = (m2.sym l').sphere.core p.2} ≃
            {q : SphereS2 × SphereS2 | (False → q.1 ≠ q.2) ∧
              (m2.sym h₁.1.1).sphere.parallelPushoff (plan.vOff h₁.1.1 (swarmW09CM3HitUToW'A1 h₁)) q.1 =
              (m2.sym l').sphere.parallelPushoff (plan.vOff l' hW₂) q.2},
            (∀ p, dist (e_st p).1.1 p.1.1 < tol.δ_pt h₁.1.1 ∧ dist (e_st p).1.2 p.1.2 < tol.δ_pt l') ∧
            (∀ p,
              manifoldTransverseSign4D P.orient
                (fun u => (m2.sym h₁.1.1).sphere.extMap (sphereLocalParam4D (e_st p).1.1 u, (plan.vOff h₁.1.1 (swarmW09CM3HitUToW'A1 h₁)).1))
                (fun u => (m2.sym l').sphere.extMap (sphereLocalParam4D (e_st p).1.2 u, (plan.vOff l' hW₂).1))
                (sphereLocalCoord4D (e_st p).1.1) (sphereLocalCoord4D (e_st p).1.2) =
              manifoldTransverseSign4D P.orient
                (sphereLocalCoreMap4D (m2.sym h₁.1.1).sphere p.1.1)
                (sphereLocalCoreMap4D (m2.sym l').sphere p.1.2)
                (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) := by
        rintro _ hW₂ rfl hsig'
        have hWne : swarmW09CM3HitUToW'A1 h₁ ≠ hW₂ := fun he => hsig' (by rw [he])
        have hvne : plan.vOff h₁.1.1 (swarmW09CM3HitUToW'A1 h₁) ≠ plan.vOff h₁.1.1 hW₂ :=
          fun he => hWne (plan.vOff_inj h₁.1.1 he)
        obtain ⟨e, hd, hs⟩ := tol.stab_sym_same_ne h₁.1.1 _ _
          (p6d_vOff_lt_ε plan h₁.1.1 _) (p6d_vOff_lt_ε plan h₁.1.1 hW₂) hvne
        let eL : {p : SphereS2 × SphereS2 | (h₁.1.1, p.1) ≠ (h₁.1.1, p.2) ∧
            (m2.sym h₁.1.1).sphere.core p.1 = (m2.sym h₁.1.1).sphere.core p.2} ≃
          {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧
            (m2.sym h₁.1.1).sphere.core p.1 = (m2.sym h₁.1.1).sphere.core p.2} :=
          { toFun := fun p => ⟨p.1, fun h => p.2.1 (congrArg (Prod.mk _) h), p.2.2⟩
            invFun := fun p => ⟨p.1, fun h => p.2.1 (Prod.mk.inj h).2, p.2.2⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        let eR : {q : SphereS2 × SphereS2 |
            (m2.sym h₁.1.1).sphere.parallelPushoff (plan.vOff h₁.1.1 (swarmW09CM3HitUToW'A1 h₁)) q.1 =
            (m2.sym h₁.1.1).sphere.parallelPushoff (plan.vOff h₁.1.1 hW₂) q.2} ≃
          {q : SphereS2 × SphereS2 | (False → q.1 ≠ q.2) ∧
            (m2.sym h₁.1.1).sphere.parallelPushoff (plan.vOff h₁.1.1 (swarmW09CM3HitUToW'A1 h₁)) q.1 =
            (m2.sym h₁.1.1).sphere.parallelPushoff (plan.vOff h₁.1.1 hW₂) q.2} :=
          { toFun := fun q => ⟨q.1, False.elim, q.2⟩
            invFun := fun q => ⟨q.1, q.2.2⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        exact ⟨(eL.trans e).trans eR, fun p => hd (eL p), fun p => hs (eL p)⟩
      exact hgen h₂.1.1 (swarmW09CM3HitUToW'A1 h₂) hll hsig
    · obtain ⟨e, hd, hs⟩ := tol.stab_sym_ne h₁.1.1 h₂.1.1 hll _ _
        (p6d_vOff_lt_ε plan h₁.1.1 _) (p6d_vOff_lt_ε plan h₂.1.1 _)
      let eL : {p : SphereS2 × SphereS2 | (h₁.1.1, p.1) ≠ (h₂.1.1, p.2) ∧
          (m2.sym h₁.1.1).sphere.core p.1 = (m2.sym h₂.1.1).sphere.core p.2} ≃
        {p : SphereS2 × SphereS2 | (m2.sym h₁.1.1).sphere.core p.1 = (m2.sym h₂.1.1).sphere.core p.2} :=
        { toFun := fun p => ⟨p.1, p.2.2⟩
          invFun := fun p => ⟨p.1, fun h => hll (Prod.mk.inj h).1, p.2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      let eR : {q : SphereS2 × SphereS2 |
          (m2.sym h₁.1.1).sphere.parallelPushoff (plan.vOff h₁.1.1 (swarmW09CM3HitUToW'A1 h₁)) q.1 =
          (m2.sym h₂.1.1).sphere.parallelPushoff (plan.vOff h₂.1.1 (swarmW09CM3HitUToW'A1 h₂)) q.2} ≃
        {q : SphereS2 × SphereS2 | (False → q.1 ≠ q.2) ∧
          (m2.sym h₁.1.1).sphere.parallelPushoff (plan.vOff h₁.1.1 (swarmW09CM3HitUToW'A1 h₁)) q.1 =
          (m2.sym h₂.1.1).sphere.parallelPushoff (plan.vOff h₂.1.1 (swarmW09CM3HitUToW'A1 h₂)) q.2} :=
        { toFun := fun q => ⟨q.1, False.elim, q.2⟩
          invFun := fun q => ⟨q.1, q.2.2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact ⟨(eL.trans e).trans eR,
        fun p => ⟨(hd (eL p)).1.trans_le (min_le_left _ _), (hd (eL p)).2.trans_le (min_le_right _ _)⟩,
        fun p => hs (eL p)⟩
  obtain ⟨e_st, hdist_st, hsgn_st⟩ := hst_ex
  obtain ⟨invF, hinvF, hneF, hsgnF, hfillF⟩ := p6d_block_II_core pc k k' b b' h₁ h₂ False e_st hdist_st hsgn_st False.elim
  let eqB : B ≃ {p : ClosedD2 × ClosedD2 | (False → p.1 ≠ p.2) ∧
      p6dIsInner pc k b h₁ p.1 ∧ p6dIsInner pc k' b' h₂ p.2 ∧ f p.1 = g p.2} :=
    { toFun := fun p => ⟨p.1, False.elim, p.2⟩
      invFun := fun p => ⟨p.1, p.2.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  exact ⟨fun p => eqB.symm (invF (eqB p)), fun p => by simp [hinvF _],
    fun p he => hneF (eqB p) (eqB.symm.injective he), fun p => hsgnF (eqB p), fun p => hfillF (eqB p)⟩

private lemma p6d_distinct_pair_fill_A1
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {dd : SwarmW09CM3CapDodgeDataA1 fb pre m2}
    {tol : SwarmW09CM3GlobalTolerancesA1 fb pre m2 dd}
    {plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 tol.ε_tol tol.δ_pt}
    (pc : SwarmW09CM3PipedCapsA1 fb pre m2 plan dd.dodge tol.δ_pt) :
    SwarmV5FinalM3DistinctPairFill fb (fun k => pc.D_cap k false) (fun k => pc.D_cap k true) := by
  intro k k' b b' hkb
  let f : C(ClosedD2, M) := if b then (pc.D_cap k true).core else (pc.D_cap k false).core
  let g : C(ClosedD2, M) := if b' then (pc.D_cap k' true).core else (pc.D_cap k' false).core
  let fMap : Euc 2 → M := if b then discCoreMap4D (pc.D_cap k true) else discCoreMap4D (pc.D_cap k false)
  let gMap : Euc 2 → M := if b' then discCoreMap4D (pc.D_cap k' true) else discCoreMap4D (pc.D_cap k' false)
  have hf_eq : f = (pc.D_cap k b).core := by cases b <;> rfl
  have hg_eq : g = (pc.D_cap k' b').core := by cases b' <;> rfl
  have hfMap_eq : fMap = discCoreMap4D (pc.D_cap k b) := by cases b <;> rfl
  have hgMap_eq : gMap = discCoreMap4D (pc.D_cap k' b') := by cases b' <;> rfl
  let X := {p : ClosedD2 × ClosedD2 | f p.1 = g p.2}
  let R : X → X → Prop := fun p q =>
    decide (0 < manifoldTransverseSign4D P.orient fMap gMap q.1.1.1 q.1.2.1) =
      !(decide (0 < manifoldTransverseSign4D P.orient fMap gMap p.1.1.1 p.1.2.1)) ∧
    ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        whitneySegLoop f g p.1.1 q.1.1 p.1.2 q.1.2 p.2 q.2 z) ∧
      Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧ HasControlDiameter r η_fill (Set.range D)
  have hblk : ∀ a : Option (swarmW09CM3HitsOnUA1 m2 k b) × Option (swarmW09CM3HitsOnUA1 m2 k' b'),
      ∃ inv : {x : X // (p6dCapZone pc k b x.1.1, p6dCapZone pc k' b' x.1.2) = a} →
              {x : X // (p6dCapZone pc k b x.1.1, p6dCapZone pc k' b' x.1.2) = a},
        Function.Involutive inv ∧ (∀ x, inv x ≠ x) ∧ ∀ x, R x.1 (inv x).1 := by
    rintro ⟨a₁, a₂⟩
    cases a₁ with
    | none =>
      cases a₂ with
      | none =>
        -- Outer × Outer: verbatim from `fb.U.distinct_pair_fill`
        let invU := Classical.choose (fb.U.distinct_pair_fill k k' b b' hkb)
        have hinvU_spec := Classical.choose_spec (fb.U.distinct_pair_fill k k' b b' hkb)
        let B := {x : X // (p6dCapZone pc k b x.1.1, p6dCapZone pc k' b' x.1.2) = (none, none)}
        let S_U := {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb k' b' p.2}
        have h_toU : ∀ x : B, x.1.1.1 ∉ dd.W_dodge k b ∧ x.1.1.2 ∉ dd.W_dodge k' b' ∧
            swarmV5FinalUCore fb k b x.1.1.1 = swarmV5FinalUCore fb k' b' x.1.1.2 := fun x => by
          have hne_pt : (k, b, x.1.1.1) ≠ (k', b', x.1.1.2) := fun he =>
            hkb (Prod.ext (congrArg (fun t => t.1) he) (congrArg (fun t => t.2.1) he))
          have hEq : (pc.D_cap k b).core x.1.1.1 = (pc.D_cap k' b').core x.1.1.2 := by
            rw [← hf_eq, ← hg_eq]; exact x.1.2
          have ho1 := p6d_outer_of_zone_none_hit pc (congrArg Prod.fst x.2) hne_pt hEq
          have ho2 := p6d_outer_of_zone_none_hit pc (congrArg Prod.snd x.2) hne_pt.symm hEq.symm
          rw [pc.core_outer k b _ ho1, pc.core_outer k' b' _ ho2] at hEq
          let x1' : ClosedD2 := ⟨dd.dodge.ψ k b x.1.1.1.1, dd.dodge.maps_closedD2 k b x.1.1.1⟩
          let x2' : ClosedD2 := ⟨dd.dodge.ψ k' b' x.1.1.2.1, dd.dodge.maps_closedD2 k' b' x.1.1.2⟩
          have hne' : (k, b, x1') ≠ (k', b', x2') := fun he =>
            hkb (Prod.ext (congrArg (fun t => t.1) he) (congrArg (fun t => t.2.1) he))
          have hs1 := swarmV5FinalM3_U_dp_mem_segSet fb hne' hEq
          have hs2 := swarmV5FinalM3_U_dp_mem_segSet fb hne'.symm hEq.symm
          obtain ⟨hn1, hf1⟩ := p6d_outer_eq_of_not_Wd (Set.disjoint_right.mp (dd.W_dodge_avoid_USeg k b) hs1)
          obtain ⟨hn2, hf2⟩ := p6d_outer_eq_of_not_Wd (Set.disjoint_right.mp (dd.W_dodge_avoid_USeg k' b') hs2)
          exact ⟨hn1, hn2, by simpa [x1', x2', hf1, hf2] using hEq⟩
        have h_fromU : ∀ p : S_U, f p.1.1 = g p.1.2 ∧
            (p6dCapZone pc k b p.1.1, p6dCapZone pc k' b' p.1.2) = (none, none) := fun p => by
          have hne' : (k, b, p.1.1) ≠ (k', b', p.1.2) := fun he =>
            hkb (Prod.ext (congrArg (fun t => t.1) he) (congrArg (fun t => t.2.1) he))
          have hn1 := Set.disjoint_right.mp (dd.W_dodge_avoid_USeg k b) (swarmV5FinalM3_U_dp_mem_segSet fb hne' p.2)
          have hn2 := Set.disjoint_right.mp (dd.W_dodge_avoid_USeg k' b') (swarmV5FinalM3_U_dp_mem_segSet fb hne'.symm p.2.symm)
          have hs1 := p6d_not_Wd_strict_outer pc hn1
          have hs2 := p6d_not_Wd_strict_outer pc hn2
          exact ⟨by rw [hf_eq, hg_eq, hs1.2.2.1, hs2.2.2.1]; exact p.2,
            Prod.ext (p6dCapZone_eq_none_of_outer pc fun h => (hs1.1 h).le)
                     (p6dCapZone_eq_none_of_outer pc fun h => (hs2.1 h).le)⟩
        let eB : B ≃ S_U :=
          { toFun := fun x => ⟨x.1.1, (h_toU x).2.2⟩
            invFun := fun p => ⟨⟨p.1, (h_fromU p).1⟩, (h_fromU p).2⟩
            left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ => Subtype.ext rfl }
        let invB : B → B := fun x => eB.symm (invU (eB x))
        refine ⟨invB, fun x => by dsimp only [invB, invU]; rw [eB.apply_symm_apply, hinvU_spec.1, eB.symm_apply_apply],
          fun x he => hinvU_spec.2.1 (eB x) (eB.symm.injective (he.trans (eB.symm_apply_apply x).symm)), fun x => ?_⟩
        have hlt1 : ‖x.1.1.1.1‖ < 1 / 2 ∧ ‖x.1.1.2.1‖ < 1 / 2 :=
          swarmV5FinalM3_U_inter_lt_half fb (fun he => hkb (Prod.ext (congrArg (fun t => t.1) he) (congrArg (fun t => t.2.1) he))) (eB x).2
        have hlt2 : ‖(invB x).1.1.1.1‖ < 1 / 2 ∧ ‖(invB x).1.1.2.1‖ < 1 / 2 :=
          swarmV5FinalM3_U_inter_lt_half fb (fun he => hkb (Prod.ext (congrArg (fun t => t.1) he) (congrArg (fun t => t.2.1) he))) (eB (invB x)).2
        have hev1x := (p6d_not_Wd_strict_outer pc (h_toU x).1).2.2.2 (by linarith [hlt1.1])
        have hev2x := (p6d_not_Wd_strict_outer pc (h_toU x).2.1).2.2.2 (by linarith [hlt1.2])
        have hev1y := (p6d_not_Wd_strict_outer pc (h_toU (invB x)).1).2.2.2 (by linarith [hlt2.1])
        have hev2y := (p6d_not_Wd_strict_outer pc (h_toU (invB x)).2.1).2.2.2 (by linarith [hlt2.2])
        constructor
        · rw [hfMap_eq, hgMap_eq,
            swarmV5FinalM3_sign_congr_nhds P.orient hev1y hev2y,
            swarmV5FinalM3_sign_congr_nhds P.orient hev1x hev2x,
            swarmW09CUDisc_discCoreMap, swarmW09CUDisc_discCoreMap]
          exact hinvU_spec.2.2.1 (eB x)
        · obtain ⟨D, hDbdy, hDav, hDsm⟩ := hinvU_spec.2.2.2 (eB x)
          refine ⟨D, fun z => ?_, hDav, hDsm⟩
          rw [hDbdy z]
          unfold whitneySegLoop; dsimp only [ContinuousMap.coe_mk]
          have hz0 : 0 ≤ (1 - z.1 0) / 2 := (swarmV5FinalBdyParam z).2.1
          have hz1 : (1 - z.1 0) / 2 ≤ 1 := (swarmV5FinalBdyParam z).2.2
          by_cases hz : 0 ≤ z.1 1
          · simp only [hz, ↓reduceIte]
            have hseg_mem : closedD2Seg x.1.1.1 (invB x).1.1.1 ((1 - z.1 0) / 2) hz0 hz1 ∈ swarmV5FinalUSegSet fb k b := by
              left; left
              refine mem_iUnion.mpr ⟨k', mem_iUnion.mpr ⟨b', mem_iUnion.mpr ⟨hkb,
                mem_iUnion.mpr ⟨eB x, ⟨swarmV5FinalBdyParam z, rfl⟩⟩⟩⟩⟩
            have hnot := Set.disjoint_right.mp (dd.W_dodge_avoid_USeg k b) hseg_mem
            rw [hf_eq, (p6d_not_Wd_strict_outer pc hnot).2.2.1]; rfl
          · simp only [hz, ↓reduceIte]
            have hseg_mem : closedD2Seg x.1.1.2 (invB x).1.1.2 ((1 - z.1 0) / 2) hz0 hz1 ∈ swarmV5FinalUSegSet fb k' b' := by
              left; right
              refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨hkb,
                mem_iUnion.mpr ⟨eB x, ⟨swarmV5FinalBdyParam z, rfl⟩⟩⟩⟩⟩
            have hnot := Set.disjoint_right.mp (dd.W_dodge_avoid_USeg k' b') hseg_mem
            rw [hg_eq, (p6d_not_Wd_strict_outer pc hnot).2.2.1]; rfl
      | some h₂ =>
        obtain ⟨inv₀, hinv₀, hne₀, hsgn₀, hfill₀⟩ := p6d_block_OI pc k k' b b' h₂
        let eqB : {x : X // (p6dCapZone pc k b x.1.1, p6dCapZone pc k' b' x.1.2) = (none, some h₂)} ≃
            {p : ClosedD2 × ClosedD2 | p6dIsOuter pc k b p.1 ∧ p6dIsInner pc k' b' h₂ p.2 ∧
              (pc.D_cap k b).core p.1 = (pc.D_cap k' b').core p.2} :=
          { toFun := fun x =>
              have hEq : (pc.D_cap k b).core x.1.1.1 = (pc.D_cap k' b').core x.1.1.2 := by
                rw [← hf_eq, ← hg_eq]; exact x.1.2
              have hne_pt : (k, b, x.1.1.1) ≠ (k', b', x.1.1.2) := fun he =>
                hkb (Prod.ext (congrArg (fun t => t.1) he) (congrArg (fun t => t.2.1) he))
              ⟨x.1.1, p6d_outer_of_zone_none_hit pc (congrArg Prod.fst x.2) hne_pt hEq,
                (p6dCapZone_eq_some_iff pc).mp (congrArg Prod.snd x.2), hEq⟩
            invFun := fun p =>
              ⟨⟨p.1, by change f p.1.1 = g p.1.2; rw [hf_eq, hg_eq]; exact p.2.2.2⟩,
               Prod.ext (p6dCapZone_eq_none_of_outer pc p.2.1) ((p6dCapZone_eq_some_iff pc).mpr p.2.2.1)⟩
            left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ => Subtype.ext rfl }
        refine ⟨fun x => eqB.symm (inv₀ (eqB x)), fun x => by simp [hinv₀ _],
          fun x he => hne₀ (eqB x) (eqB.symm.injective he), fun x => ?_⟩
        refine ⟨by rw [hfMap_eq, hgMap_eq]; exact hsgn₀ (eqB x), ?_⟩
        obtain ⟨D, hDbdy, hDav, hDsm⟩ := hfill₀ (eqB x)
        exact ⟨D, fun z => by rw [hDbdy z]; cases b <;> cases b' <;> rfl, hDav, hDsm⟩
    | some h₁ =>
      cases a₂ with
      | none =>
        obtain ⟨inv₀, hinv₀, hne₀, hsgn₀, hfill₀⟩ := p6d_block_IO pc k k' b b' h₁
        let eqB : {x : X // (p6dCapZone pc k b x.1.1, p6dCapZone pc k' b' x.1.2) = (some h₁, none)} ≃
            {p : ClosedD2 × ClosedD2 | p6dIsInner pc k b h₁ p.1 ∧ p6dIsOuter pc k' b' p.2 ∧
              (pc.D_cap k b).core p.1 = (pc.D_cap k' b').core p.2} :=
          { toFun := fun x =>
              have hEq : (pc.D_cap k b).core x.1.1.1 = (pc.D_cap k' b').core x.1.1.2 := by
                rw [← hf_eq, ← hg_eq]; exact x.1.2
              have hne_pt : (k, b, x.1.1.1) ≠ (k', b', x.1.1.2) := fun he =>
                hkb (Prod.ext (congrArg (fun t => t.1) he) (congrArg (fun t => t.2.1) he))
              ⟨x.1.1, (p6dCapZone_eq_some_iff pc).mp (congrArg Prod.fst x.2),
                p6d_outer_of_zone_none_hit pc (congrArg Prod.snd x.2) hne_pt.symm hEq.symm, hEq⟩
            invFun := fun p =>
              ⟨⟨p.1, by change f p.1.1 = g p.1.2; rw [hf_eq, hg_eq]; exact p.2.2.2⟩,
               Prod.ext ((p6dCapZone_eq_some_iff pc).mpr p.2.1) (p6dCapZone_eq_none_of_outer pc p.2.2.1)⟩
            left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ => Subtype.ext rfl }
        refine ⟨fun x => eqB.symm (inv₀ (eqB x)), fun x => by simp [hinv₀ _],
          fun x he => hne₀ (eqB x) (eqB.symm.injective he), fun x => ?_⟩
        refine ⟨by rw [hfMap_eq, hgMap_eq]; exact hsgn₀ (eqB x), ?_⟩
        obtain ⟨D, hDbdy, hDav, hDsm⟩ := hfill₀ (eqB x)
        exact ⟨D, fun z => by rw [hDbdy z]; cases b <;> cases b' <;> rfl, hDav, hDsm⟩
      | some h₂ =>
        have hne_ball : (k, b, h₁.1.1, h₁.1.2) ≠ (k', b', h₂.1.1, h₂.1.2) := fun he =>
          hkb (Prod.ext (congrArg (fun t => t.1) he) (congrArg (fun t => t.2.1) he))
        obtain ⟨inv₀, hinv₀, hne₀, hsgn₀, hfill₀⟩ := p6d_block_II_ne pc k k' b b' h₁ h₂ hne_ball
        let eqB : {x : X // (p6dCapZone pc k b x.1.1, p6dCapZone pc k' b' x.1.2) = (some h₁, some h₂)} ≃
            {p : ClosedD2 × ClosedD2 | p6dIsInner pc k b h₁ p.1 ∧ p6dIsInner pc k' b' h₂ p.2 ∧
              (pc.D_cap k b).core p.1 = (pc.D_cap k' b').core p.2} :=
          { toFun := fun x =>
              ⟨x.1.1, (p6dCapZone_eq_some_iff pc).mp (congrArg Prod.fst x.2),
                (p6dCapZone_eq_some_iff pc).mp (congrArg Prod.snd x.2), by rw [← hf_eq, ← hg_eq]; exact x.1.2⟩
            invFun := fun p =>
              ⟨⟨p.1, by change f p.1.1 = g p.1.2; rw [hf_eq, hg_eq]; exact p.2.2.2⟩,
               Prod.ext ((p6dCapZone_eq_some_iff pc).mpr p.2.1) ((p6dCapZone_eq_some_iff pc).mpr p.2.2.1)⟩
            left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ => Subtype.ext rfl }
        refine ⟨fun x => eqB.symm (inv₀ (eqB x)), fun x => by simp [hinv₀ _],
          fun x he => hne₀ (eqB x) (eqB.symm.injective he), fun x => ?_⟩
        refine ⟨by rw [hfMap_eq, hgMap_eq]; exact hsgn₀ (eqB x), ?_⟩
        obtain ⟨D, hDbdy, hDav, hDsm⟩ := hfill₀ (eqB x)
        exact ⟨D, fun z => by rw [hDbdy z]; cases b <;> cases b' <;> rfl, hDav, hDsm⟩
  obtain ⟨inv, hinv, hne, hR⟩ := p6d_inv_of_blocks R
    (fun x : X => (p6dCapZone pc k b x.1.1, p6dCapZone pc k' b' x.1.2)) hblk
  exact ⟨inv, hinv, hne, fun p => (hR p).1, fun p => (hR p).2⟩

private lemma p6d_self_pair_fill_A1
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {dd : SwarmW09CM3CapDodgeDataA1 fb pre m2}
    {tol : SwarmW09CM3GlobalTolerancesA1 fb pre m2 dd}
    {plan : SwarmW09CM3GlobalArcPlanA1 fb pre m2 tol.ε_tol tol.δ_pt}
    (pc : SwarmW09CM3PipedCapsA1 fb pre m2 plan dd.dodge tol.δ_pt) :
    SwarmV5FinalM3SelfPairFill fb (fun k => pc.D_cap k false) (fun k => pc.D_cap k true) := by
  intro k b
  let f : C(ClosedD2, M) := if b then (pc.D_cap k true).core else (pc.D_cap k false).core
  let fMap : Euc 2 → M := if b then discCoreMap4D (pc.D_cap k true) else discCoreMap4D (pc.D_cap k false)
  have hf_eq : f = (pc.D_cap k b).core := by cases b <;> rfl
  have hfMap_eq : fMap = discCoreMap4D (pc.D_cap k b) := by cases b <;> rfl
  let X := {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2}
  let R : X → X → Prop := fun p q =>
    decide (0 < manifoldTransverseSign4D P.orient fMap fMap q.1.1.1 q.1.2.1) =
      !(decide (0 < manifoldTransverseSign4D P.orient fMap fMap p.1.1.1 p.1.2.1)) ∧
    ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        whitneySegLoop f f p.1.1 q.1.1 p.1.2 q.1.2 p.2.2 q.2.2 z) ∧
      Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧ HasControlDiameter r η_fill (Set.range D)
  have hblk : ∀ a : Option (swarmW09CM3HitsOnUA1 m2 k b) × Option (swarmW09CM3HitsOnUA1 m2 k b),
      ∃ inv : {x : X // (p6dCapZone pc k b x.1.1, p6dCapZone pc k b x.1.2) = a} →
              {x : X // (p6dCapZone pc k b x.1.1, p6dCapZone pc k b x.1.2) = a},
        Function.Involutive inv ∧ (∀ x, inv x ≠ x) ∧ ∀ x, R x.1 (inv x).1 := by
    rintro ⟨a₁, a₂⟩
    cases a₁ with
    | none =>
      cases a₂ with
      | none =>
        -- Outer × Outer self: verbatim from `fb.U.self_pair_fill`
        let invU := Classical.choose (fb.U.self_pair_fill k b)
        have hinvU_spec := Classical.choose_spec (fb.U.self_pair_fill k b)
        let B := {x : X // (p6dCapZone pc k b x.1.1, p6dCapZone pc k b x.1.2) = (none, none)}
        let S_U := {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
          swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb k b p.2}
        have h_toU : ∀ x : B, x.1.1.1 ∉ dd.W_dodge k b ∧ x.1.1.2 ∉ dd.W_dodge k b ∧
            swarmV5FinalUCore fb k b x.1.1.1 = swarmV5FinalUCore fb k b x.1.1.2 := fun x => by
          have hne_pt : (k, b, x.1.1.1) ≠ (k, b, x.1.1.2) := fun he =>
            x.1.2.1 (congrArg (fun t => t.2.2) he)
          have hEq : (pc.D_cap k b).core x.1.1.1 = (pc.D_cap k b).core x.1.1.2 := by
            rw [← hf_eq]; exact x.1.2.2
          have ho1 := p6d_outer_of_zone_none_hit pc (congrArg Prod.fst x.2) hne_pt hEq
          have ho2 := p6d_outer_of_zone_none_hit pc (congrArg Prod.snd x.2) hne_pt.symm hEq.symm
          rw [pc.core_outer k b _ ho1, pc.core_outer k b _ ho2] at hEq
          let x1' : ClosedD2 := ⟨dd.dodge.ψ k b x.1.1.1.1, dd.dodge.maps_closedD2 k b x.1.1.1⟩
          let x2' : ClosedD2 := ⟨dd.dodge.ψ k b x.1.1.2.1, dd.dodge.maps_closedD2 k b x.1.1.2⟩
          have hne' : (k, b, x1') ≠ (k, b, x2') := fun he =>
            x.1.2.1 (Subtype.ext ((dd.dodge.ψ k b).injective (congrArg (fun t => t.2.2.1) he)))
          have hs1 := swarmV5FinalM3_U_dp_mem_segSet fb hne' hEq
          have hs2 := swarmV5FinalM3_U_dp_mem_segSet fb hne'.symm hEq.symm
          obtain ⟨hn1, hf1⟩ := p6d_outer_eq_of_not_Wd (Set.disjoint_right.mp (dd.W_dodge_avoid_USeg k b) hs1)
          obtain ⟨hn2, hf2⟩ := p6d_outer_eq_of_not_Wd (Set.disjoint_right.mp (dd.W_dodge_avoid_USeg k b) hs2)
          exact ⟨hn1, hn2, by simpa [x1', x2', hf1, hf2] using hEq⟩
        have h_fromU : ∀ p : S_U, f p.1.1 = f p.1.2 ∧
            (p6dCapZone pc k b p.1.1, p6dCapZone pc k b p.1.2) = (none, none) := fun p => by
          have hne' : (k, b, p.1.1) ≠ (k, b, p.1.2) := fun he => p.2.1 (congrArg (fun t => t.2.2) he)
          have hn1 := Set.disjoint_right.mp (dd.W_dodge_avoid_USeg k b) (swarmV5FinalM3_U_dp_mem_segSet fb hne' p.2.2)
          have hn2 := Set.disjoint_right.mp (dd.W_dodge_avoid_USeg k b) (swarmV5FinalM3_U_dp_mem_segSet fb hne'.symm p.2.2.symm)
          have hs1 := p6d_not_Wd_strict_outer pc hn1
          have hs2 := p6d_not_Wd_strict_outer pc hn2
          exact ⟨by rw [hf_eq, hs1.2.2.1, hs2.2.2.1]; exact p.2.2,
            Prod.ext (p6dCapZone_eq_none_of_outer pc fun h => (hs1.1 h).le)
                     (p6dCapZone_eq_none_of_outer pc fun h => (hs2.1 h).le)⟩
        let eB : B ≃ S_U :=
          { toFun := fun x => ⟨x.1.1, x.1.2.1, (h_toU x).2.2⟩
            invFun := fun p => ⟨⟨p.1, p.2.1, (h_fromU p).1⟩, (h_fromU p).2⟩
            left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ => Subtype.ext rfl }
        let invB : B → B := fun x => eB.symm (invU (eB x))
        refine ⟨invB, fun x => by dsimp only [invB, invU]; rw [eB.apply_symm_apply, hinvU_spec.1, eB.symm_apply_apply],
          fun x he => hinvU_spec.2.1 (eB x) (eB.symm.injective (he.trans (eB.symm_apply_apply x).symm)), fun x => ?_⟩
        have hlt1 : ‖x.1.1.1.1‖ < 1 / 2 ∧ ‖x.1.1.2.1‖ < 1 / 2 :=
          swarmV5FinalM3_U_inter_lt_half fb (fun he => x.1.2.1 (congrArg (fun t => t.2.2) he)) (eB x).2.2
        have hlt2 : ‖(invB x).1.1.1.1‖ < 1 / 2 ∧ ‖(invB x).1.1.2.1‖ < 1 / 2 :=
          swarmV5FinalM3_U_inter_lt_half fb (fun he => (invB x).1.2.1 (congrArg (fun t => t.2.2) he)) (eB (invB x)).2.2
        have hev1x := (p6d_not_Wd_strict_outer pc (h_toU x).1).2.2.2 (by linarith [hlt1.1])
        have hev2x := (p6d_not_Wd_strict_outer pc (h_toU x).2.1).2.2.2 (by linarith [hlt1.2])
        have hev1y := (p6d_not_Wd_strict_outer pc (h_toU (invB x)).1).2.2.2 (by linarith [hlt2.1])
        have hev2y := (p6d_not_Wd_strict_outer pc (h_toU (invB x)).2.1).2.2.2 (by linarith [hlt2.2])
        constructor
        · rw [hfMap_eq,
            swarmV5FinalM3_sign_congr_nhds P.orient hev1y hev2y,
            swarmV5FinalM3_sign_congr_nhds P.orient hev1x hev2x,
            swarmW09CUDisc_discCoreMap]
          exact hinvU_spec.2.2.1 (eB x)
        · obtain ⟨D, hDbdy, hDav, hDsm⟩ := hinvU_spec.2.2.2 (eB x)
          refine ⟨D, fun z => ?_, hDav, hDsm⟩
          rw [hDbdy z]
          unfold whitneySegLoop; dsimp only [ContinuousMap.coe_mk]
          have hz0 : 0 ≤ (1 - z.1 0) / 2 := (swarmV5FinalBdyParam z).2.1
          have hz1 : (1 - z.1 0) / 2 ≤ 1 := (swarmV5FinalBdyParam z).2.2
          by_cases hz : 0 ≤ z.1 1
          · simp only [hz, ↓reduceIte]
            have hseg_mem : closedD2Seg x.1.1.1 (invB x).1.1.1 ((1 - z.1 0) / 2) hz0 hz1 ∈ swarmV5FinalUSegSet fb k b := by
              right; exact mem_iUnion.mpr ⟨eB x, Or.inl ⟨swarmV5FinalBdyParam z, rfl⟩⟩
            have hnot := Set.disjoint_right.mp (dd.W_dodge_avoid_USeg k b) hseg_mem
            rw [hf_eq, (p6d_not_Wd_strict_outer pc hnot).2.2.1]; rfl
          · simp only [hz, ↓reduceIte]
            have hseg_mem : closedD2Seg x.1.1.2 (invB x).1.1.2 ((1 - z.1 0) / 2) hz0 hz1 ∈ swarmV5FinalUSegSet fb k b := by
              right; exact mem_iUnion.mpr ⟨eB x, Or.inr ⟨swarmV5FinalBdyParam z, rfl⟩⟩
            have hnot := Set.disjoint_right.mp (dd.W_dodge_avoid_USeg k b) hseg_mem
            rw [hf_eq, (p6d_not_Wd_strict_outer pc hnot).2.2.1]; rfl
      | some h₂ =>
        obtain ⟨inv₀, hinv₀, hne₀, hsgn₀, hfill₀⟩ := p6d_block_OI pc k k b b h₂
        let eqB : {x : X // (p6dCapZone pc k b x.1.1, p6dCapZone pc k b x.1.2) = (none, some h₂)} ≃
            {p : ClosedD2 × ClosedD2 | p6dIsOuter pc k b p.1 ∧ p6dIsInner pc k b h₂ p.2 ∧
              (pc.D_cap k b).core p.1 = (pc.D_cap k b).core p.2} :=
          { toFun := fun x =>
              have hEq : (pc.D_cap k b).core x.1.1.1 = (pc.D_cap k b).core x.1.1.2 := by
                rw [← hf_eq]; exact x.1.2.2
              have hne_pt : (k, b, x.1.1.1) ≠ (k, b, x.1.1.2) := fun he => x.1.2.1 (congrArg (fun t => t.2.2) he)
              ⟨x.1.1, p6d_outer_of_zone_none_hit pc (congrArg Prod.fst x.2) hne_pt hEq,
                (p6dCapZone_eq_some_iff pc).mp (congrArg Prod.snd x.2), hEq⟩
            invFun := fun p =>
              have hne_xy : p.1.1 ≠ p.1.2 := fun he => by
                have h1 : pc.ρ_exc k b h₂ ≤ ‖p.1.1.1 - p6dCtr dd k b h₂‖ := p.2.1 h₂
                have h2 : ‖p.1.2.1 - p6dCtr dd k b h₂‖ ≤ 1 / 2 * pc.ρ_exc k b h₂ := p.2.2.1
                rw [he] at h1; linarith [pc.ρ_exc_pos k b h₂]
              ⟨⟨p.1, hne_xy, by rw [hf_eq]; exact p.2.2.2⟩,
               Prod.ext (p6dCapZone_eq_none_of_outer pc p.2.1) ((p6dCapZone_eq_some_iff pc).mpr p.2.2.1)⟩
            left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ => Subtype.ext rfl }
        refine ⟨fun x => eqB.symm (inv₀ (eqB x)), fun x => by simp [hinv₀ _],
          fun x he => hne₀ (eqB x) (eqB.symm.injective he), fun x => ?_⟩
        refine ⟨by rw [hfMap_eq]; exact hsgn₀ (eqB x), ?_⟩
        obtain ⟨D, hDbdy, hDav, hDsm⟩ := hfill₀ (eqB x)
        exact ⟨D, fun z => by rw [hDbdy z]; cases b <;> rfl, hDav, hDsm⟩
    | some h₁ =>
      cases a₂ with
      | none =>
        obtain ⟨inv₀, hinv₀, hne₀, hsgn₀, hfill₀⟩ := p6d_block_IO pc k k b b h₁
        let eqB : {x : X // (p6dCapZone pc k b x.1.1, p6dCapZone pc k b x.1.2) = (some h₁, none)} ≃
            {p : ClosedD2 × ClosedD2 | p6dIsInner pc k b h₁ p.1 ∧ p6dIsOuter pc k b p.2 ∧
              (pc.D_cap k b).core p.1 = (pc.D_cap k b).core p.2} :=
          { toFun := fun x =>
              have hEq : (pc.D_cap k b).core x.1.1.1 = (pc.D_cap k b).core x.1.1.2 := by
                rw [← hf_eq]; exact x.1.2.2
              have hne_pt : (k, b, x.1.1.1) ≠ (k, b, x.1.1.2) := fun he => x.1.2.1 (congrArg (fun t => t.2.2) he)
              ⟨x.1.1, (p6dCapZone_eq_some_iff pc).mp (congrArg Prod.fst x.2),
                p6d_outer_of_zone_none_hit pc (congrArg Prod.snd x.2) hne_pt.symm hEq.symm, hEq⟩
            invFun := fun p =>
              have hne_xy : p.1.1 ≠ p.1.2 := fun he => by
                have h1 : ‖p.1.1.1 - p6dCtr dd k b h₁‖ ≤ 1 / 2 * pc.ρ_exc k b h₁ := p.2.1
                have h2 : pc.ρ_exc k b h₁ ≤ ‖p.1.2.1 - p6dCtr dd k b h₁‖ := p.2.2.1 h₁
                rw [he] at h1; linarith [pc.ρ_exc_pos k b h₁]
              ⟨⟨p.1, hne_xy, by rw [hf_eq]; exact p.2.2.2⟩,
               Prod.ext ((p6dCapZone_eq_some_iff pc).mpr p.2.1) (p6dCapZone_eq_none_of_outer pc p.2.2.1)⟩
            left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ => Subtype.ext rfl }
        refine ⟨fun x => eqB.symm (inv₀ (eqB x)), fun x => by simp [hinv₀ _],
          fun x he => hne₀ (eqB x) (eqB.symm.injective he), fun x => ?_⟩
        refine ⟨by rw [hfMap_eq]; exact hsgn₀ (eqB x), ?_⟩
        obtain ⟨D, hDbdy, hDav, hDsm⟩ := hfill₀ (eqB x)
        exact ⟨D, fun z => by rw [hDbdy z]; cases b <;> rfl, hDav, hDsm⟩
      | some h₂ =>
        by_cases hh : h₁ = h₂
        · subst hh
          obtain ⟨e, hd, hs⟩ := tol.stab_sym_same_eq h₁.1.1 (plan.vOff h₁.1.1 (swarmW09CM3HitUToW'A1 h₁))
            (p6d_vOff_lt_ε plan h₁.1.1 _)
          let eL : {p : SphereS2 × SphereS2 | (h₁.1.1, p.1) ≠ (h₁.1.1, p.2) ∧
              (m2.sym h₁.1.1).sphere.core p.1 = (m2.sym h₁.1.1).sphere.core p.2} ≃
            {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧
              (m2.sym h₁.1.1).sphere.core p.1 = (m2.sym h₁.1.1).sphere.core p.2} :=
            { toFun := fun p => ⟨p.1, fun h => p.2.1 (congrArg (Prod.mk _) h), p.2.2⟩
              invFun := fun p => ⟨p.1, fun h => p.2.1 (Prod.mk.inj h).2, p.2.2⟩
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          let eR : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
              (m2.sym h₁.1.1).sphere.parallelPushoff (plan.vOff h₁.1.1 (swarmW09CM3HitUToW'A1 h₁)) q.1 =
              (m2.sym h₁.1.1).sphere.parallelPushoff (plan.vOff h₁.1.1 (swarmW09CM3HitUToW'A1 h₁)) q.2} ≃
            {q : SphereS2 × SphereS2 | (True → q.1 ≠ q.2) ∧
              (m2.sym h₁.1.1).sphere.parallelPushoff (plan.vOff h₁.1.1 (swarmW09CM3HitUToW'A1 h₁)) q.1 =
              (m2.sym h₁.1.1).sphere.parallelPushoff (plan.vOff h₁.1.1 (swarmW09CM3HitUToW'A1 h₁)) q.2} :=
            { toFun := fun q => ⟨q.1, fun _ => q.2.1, q.2.2⟩
              invFun := fun q => ⟨q.1, q.2.1 trivial, q.2.2⟩
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          obtain ⟨inv₀, hinv₀, hne₀, hsgn₀, hfill₀⟩ := p6d_block_II_core pc k k b b h₁ h₁ True
            ((eL.trans e).trans eR) (fun p => hd (eL p)) (fun p => hs (eL p))
            (fun _ x₁ x₂ => ⟨fun hne hu => hne (p6d_inner_pt_inj pc h₁ hu), fun hu hx => hu (hx ▸ rfl)⟩)
          let eqB : {x : X // (p6dCapZone pc k b x.1.1, p6dCapZone pc k b x.1.2) = (some h₁, some h₁)} ≃
              {p : ClosedD2 × ClosedD2 | (True → p.1 ≠ p.2) ∧
                p6dIsInner pc k b h₁ p.1 ∧ p6dIsInner pc k b h₁ p.2 ∧
                (pc.D_cap k b).core p.1 = (pc.D_cap k b).core p.2} :=
            { toFun := fun x =>
                ⟨x.1.1, fun _ => x.1.2.1, (p6dCapZone_eq_some_iff pc).mp (congrArg Prod.fst x.2),
                  (p6dCapZone_eq_some_iff pc).mp (congrArg Prod.snd x.2), by rw [← hf_eq]; exact x.1.2.2⟩
              invFun := fun p =>
                ⟨⟨p.1, p.2.1 trivial, by rw [hf_eq]; exact p.2.2.2.2⟩,
                 Prod.ext ((p6dCapZone_eq_some_iff pc).mpr p.2.2.1) ((p6dCapZone_eq_some_iff pc).mpr p.2.2.2.1)⟩
              left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
              right_inv := fun _ => Subtype.ext rfl }
          refine ⟨fun x => eqB.symm (inv₀ (eqB x)), fun x => by simp [hinv₀ _],
            fun x he => hne₀ (eqB x) (eqB.symm.injective he), fun x => ?_⟩
          refine ⟨by rw [hfMap_eq]; exact hsgn₀ (eqB x), ?_⟩
          obtain ⟨D, hDbdy, hDav, hDsm⟩ := hfill₀ (eqB x)
          exact ⟨D, fun z => by rw [hDbdy z]; cases b <;> rfl, hDav, hDsm⟩
        · have hne_ball : (k, b, h₁.1.1, h₁.1.2) ≠ (k, b, h₂.1.1, h₂.1.2) := fun he =>
            hh (Subtype.ext (Prod.ext (congrArg (fun t => t.2.2.1) he) (congrArg (fun t => t.2.2.2) he)))
          obtain ⟨inv₀, hinv₀, hne₀, hsgn₀, hfill₀⟩ := p6d_block_II_ne pc k k b b h₁ h₂ hne_ball
          let eqB : {x : X // (p6dCapZone pc k b x.1.1, p6dCapZone pc k b x.1.2) = (some h₁, some h₂)} ≃
              {p : ClosedD2 × ClosedD2 | p6dIsInner pc k b h₁ p.1 ∧ p6dIsInner pc k b h₂ p.2 ∧
                (pc.D_cap k b).core p.1 = (pc.D_cap k b).core p.2} :=
            { toFun := fun x =>
                ⟨x.1.1, (p6dCapZone_eq_some_iff pc).mp (congrArg Prod.fst x.2),
                  (p6dCapZone_eq_some_iff pc).mp (congrArg Prod.snd x.2), by rw [← hf_eq]; exact x.1.2.2⟩
              invFun := fun p =>
                have hne_xy : p.1.1 ≠ p.1.2 := fun he => hh (p6d_ball_unique pc
                  (p.2.1.trans (by linarith [pc.ρ_exc_pos k b h₁]))
                  ((he ▸ p.2.2.1).trans (by linarith [pc.ρ_exc_pos k b h₂])))
                ⟨⟨p.1, hne_xy, by rw [hf_eq]; exact p.2.2.2⟩,
                 Prod.ext ((p6dCapZone_eq_some_iff pc).mpr p.2.1) ((p6dCapZone_eq_some_iff pc).mpr p.2.2.1)⟩
              left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
              right_inv := fun _ => Subtype.ext rfl }
          refine ⟨fun x => eqB.symm (inv₀ (eqB x)), fun x => by simp [hinv₀ _],
            fun x he => hne₀ (eqB x) (eqB.symm.injective he), fun x => ?_⟩
          refine ⟨by rw [hfMap_eq]; exact hsgn₀ (eqB x), ?_⟩
          obtain ⟨D, hDbdy, hDav, hDsm⟩ := hfill₀ (eqB x)
          exact ⟨D, fun z => by rw [hDbdy z]; cases b <;> rfl, hDav, hDsm⟩
  obtain ⟨inv, hinv, hne, hR⟩ := p6d_inv_of_blocks R
    (fun x : X => (p6dCapZone pc k b x.1.1, p6dCapZone pc k b x.1.2)) hblk
  exact ⟨inv, hinv, hne, fun p => (hR p).1, fun p => (hR p).2⟩

end Clause6BlockInvolutionAndFillA1

/-! ## Section 5: Final M3 Closure (`SwarmV5FinalM3Hyp_A1`) & Unconditional `P1AWhitneyCompletionHyp_v5_canon` -/

section FinalM3AndV5SealA1

/-- **Flagship Amendment-A1 M3 Closure (`swarmW09C_finalM3Hyp_A1`)**:
For EVERY `(η_fill, P, A, fb, pre, m2 : SwarmV5FinalM2_A1 fb pre)`, unconditionally constructs
a complete 30-field `SwarmV5TubedCapsPackage m2.S3'`. -/
theorem swarmW09C_finalM3Hyp_A1 : SwarmV5FinalM3Hyp_A1 := by
  intro η_fill M _ _ _ _ r K ι P A fb pre m2
  obtain ⟨dd⟩ := p6d_exists_cap_dodge_data_A1 fb pre m2
  obtain ⟨tol⟩ := p6d_exists_global_tolerances_A1 fb pre m2 dd
  obtain ⟨plan⟩ := swarmW09C_exists_global_arc_plan_A1 fb pre m2 tol.ε_tol tol.δ_pt
    tol.ε_tol_pos tol.δ_pt_pos
  obtain ⟨pc⟩ := swarmW09C_exists_piped_caps_A1 fb pre m2 plan dd.dodge tol.δ_pt tol.δ_pt_pos
  exact ⟨swarmV5FinalM3_A1_build_tubedCapsPackage_thinned (p6d_thinned28_A1 pc)
    (p6d_distinct_pair_fill_A1 pc) (p6d_self_pair_fill_A1 pc)⟩

/-- **UNCONDITIONAL FRONTIER #2 CLOSURE (`swarmW09C_p1aWhitneyCompletionHyp_v5_canon`)**:
Proves literal `Poincare4DModern.Core.P1AWhitneyCompletionHyp_v5_canon` with ZERO remaining
hypotheses, ZERO `sorry`, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`,
combining `swarmW09C_exists_base_m1_m2_A1` (`Part6C`) + `swarmW09C_finalM3Hyp_A1` (`Part6D`) +
`swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps`! -/
theorem swarmW09C_p1aWhitneyCompletionHyp_v5_canon :
    P1AWhitneyCompletionHyp_v5_canon := by
  apply swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨fb, pre, ⟨m2⟩⟩ := swarmW09C_exists_base_m1_m2_A1 η_fill P A
  obtain ⟨caps⟩ := swarmW09C_finalM3Hyp_A1 η_fill P A fb pre m2
  exact ⟨m2.S3', fb.B.hcoreF, fun i => by change (fb.B.S3.S.G' i).core = _; rw [fb.B.hG_eq], ⟨caps⟩⟩

end FinalM3AndV5SealA1

#print axioms swarmW09C_finalM3Hyp_A1
#print axioms swarmW09C_p1aWhitneyCompletionHyp_v5_canon

end Poincare4DModern.Core
