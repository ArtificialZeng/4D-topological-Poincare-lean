import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3_04A_FillUpgrade4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3_04B3_TransversalityAnd28of304D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm V5 Final M3 — Part 5A: Segment-Dodging Setup & Upgraded Clause-6 Fills

Given `rep : SwarmV5FinalM2SymFillRepaired fb pre m2`, builds:
1. Per-cap compactly supported 2D segment-dodging diffeomorphisms `ψ k b` (via `03B`) whose
   support balls lie inside `ball 0 (1/2)`, avoid `swarmV5FinalUSegSet fb k b`, avoid all unpushed
   `U(k,b) ∩ sym m` hits, and map under `U(k,b).core` strictly outside `bodyObstacle_v4`, while
   moving every excised hit center `ψ.symm x_h` off every Type-SU pairing segment.
2. Synchronized `SwarmV5FinalM3StabData`, `SwarmV5FinalM3GlobalArcPlan`, and piped caps `caps`
   respecting all `04A` punctured-sphere / segment-dodging fill-upgrade thresholds simultaneously.
3. Direct `fill_SU` and `fill_SS` upgrade functions producing `η_fill`-controlled filling discs
   avoiding `bodyObstacle_v4` for any pushed Type-SU or Type-SS pair.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section DodgeAndTolerances

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

lemma swarmV5FinalM3_isClosed_bodyObs (fb : SwarmV5FinalBase η_fill P A) :
    IsClosed fb.B.S3.pkg.bodyObstacle_v4 :=
  (fb.B.S3.S.isClosed_obstacleW.union
    ((fb.B.S3.S.outerCollar_lf.subset fun _ => Set.image_subset_range _ _).isClosed_iUnion
      fun k => (isCompact_outerCollarClosedHalf.image
        (fb.B.S3.S.outerCollar k).isEmbedding.continuous).isClosed)).union
    ((fb.B.S3.pkg.CC.locally_finite.subset fb.B.S3.pkg.body_and_puncture_subset_imgBall).isClosed_iUnion
      fun k => ((fb.B.S3.pkg.lift k).model.toThickened.isCompact_thickening.union
        (isCompact_range (fb.B.S3.pkg.lift k).punctureCap.disc.framing.continuous)).isClosed)

lemma swarmV5FinalM3_U_small_fineFill
    (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool) :
    HasControlDiameter r (swarmW12FineFillRadius η_fill)
      (Set.range (swarmV5FinalUDisc fb k b).framing) := by
  have hbase : HasControlDiameter r (swarmW12FineFillRadius η_fill)
      ((fb.B.S3.pkg.lift k).model.toThickened.thickening ∪
        Set.range (fb.U.meridianA_tubed k).framing ∪
        Set.range (fb.U.meridianB_tubed k).framing) :=
    hasControlDiameter_mono_radius
      (fun t => (chainControlRadius_le_self _ (by omega) t).trans
        (swarmV5FinalM3_stage4Piece_le_fineFill η_fill t))
      (fb.U_small_fine k)
  refine hbase.mono ?_
  cases b
  · exact Set.subset_union_right.trans Set.subset_union_left
  · exact Set.subset_union_right

lemma swarmV5FinalM3_sign_mul_pm_one {σ s s' : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0) (hs' : s' ≠ 0)
    (hrev : decide (0 < s') = !(decide (0 < s))) :
    decide (0 < σ * s') = !(decide (0 < σ * s)) := by
  rcases hσ with rfl | rfl
  · simpa using hrev
  · by_cases h1 : 0 < s
    · simp only [h1, decide_true, Bool.not_true, decide_eq_false_iff_not, not_lt] at hrev
      have h2 : s' < 0 := lt_of_le_of_ne hrev hs'
      rw [decide_eq_true (show 0 < -1 * s' by omega), decide_eq_false (show ¬ 0 < -1 * s by omega)]; rfl
    · have h1' : s < 0 := lt_of_le_of_ne (not_lt.mp h1) hs
      simp only [h1, decide_false, Bool.not_false, decide_eq_true_eq] at hrev
      rw [decide_eq_false (show ¬ 0 < -1 * s' by omega), decide_eq_true (show 0 < -1 * s by omega)]; rfl

lemma swarmV5FinalM3_closedD2Seg_ball {x₁ x₂ : ClosedD2} {c : Euc 2} {ρ t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h1 : ‖x₁.1 - c‖ < ρ) (h2 : ‖x₂.1 - c‖ < ρ) :
    ‖(closedD2Seg x₁ x₂ t ht0 ht1).1 - c‖ < ρ := by
  have heq : (1 - t) • x₁.1 + t • x₂.1 - c = (1 - t) • (x₁.1 - c) + t • (x₂.1 - c) := by module
  change ‖(1 - t) • x₁.1 + t • x₂.1 - c‖ < ρ
  rw [heq]
  have htri := norm_add_le ((1 - t) • (x₁.1 - c)) (t • (x₂.1 - c))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1), Real.norm_of_nonneg ht0] at htri
  by_cases ht : t = 0
  · subst ht; linarith
  · have : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    nlinarith [sub_nonneg.mpr ht1]

lemma swarmV5FinalM3_closedD2Seg_dist {y₁ y₂ y₁' y₂' : ClosedD2} {δ t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h1 : dist y₁' y₁ < δ) (h2 : dist y₂' y₂ < δ) :
    dist (closedD2Seg y₁' y₂' t ht0 ht1) (closedD2Seg y₁ y₂ t ht0 ht1) < δ := by
  change ‖((1 - t) • y₁'.1 + t • y₂'.1) - ((1 - t) • y₁.1 + t • y₂.1)‖ < δ
  have heq : ((1 - t) • y₁'.1 + t • y₂'.1) - ((1 - t) • y₁.1 + t • y₂.1) =
      (1 - t) • (y₁'.1 - y₁.1) + t • (y₂'.1 - y₂.1) := by module
  rw [heq]
  have htri := norm_add_le ((1 - t) • (y₁'.1 - y₁.1)) (t • (y₂'.1 - y₂.1))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1), Real.norm_of_nonneg ht0] at htri
  have hn1 : ‖y₁'.1 - y₁.1‖ < δ := by simpa [Subtype.dist_eq, dist_eq_norm] using h1
  have hn2 : ‖y₂'.1 - y₂.1‖ < δ := by simpa [Subtype.dist_eq, dist_eq_norm] using h2
  by_cases ht : t = 0
  · subst ht; linarith
  · have : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    nlinarith [sub_nonneg.mpr ht1]

/-- Unpushed Type-SU intersection set `sym m ∩ U(k, b)`. -/
abbrev swarmV5FinalM3SUSet
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (m k : fb.B.S3.S.κ) (b : Bool) :
    Set (SphereS2 × ClosedD2) :=
  {p | (m2.sym m).sphere.core p.1 = swarmV5FinalUCore fb k b p.2}

/-- Unpushed Type-SS off-diagonal intersection set `sym m₁ ∩ sym m₂`. -/
abbrev swarmV5FinalM3SSSet
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (m₁ m₂ : fb.B.S3.S.κ) :
    Set (SphereS2 × SphereS2) :=
  {p | (m₁, p.1) ≠ (m₂, p.2) ∧ (m2.sym m₁).sphere.core p.1 = (m2.sym m₂).sphere.core p.2}

lemma swarmV5FinalM3_SUSet_finite
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (m k : fb.B.S3.S.κ) (b : Bool) :
    (swarmV5FinalM3SUSet m2 m k b).Finite := by
  have h := (swarmV5FinalM3_disc_sphere_constPushoff_stability P.orient
    (swarmV5FinalUDisc fb k b) (swarmV5FinalM3SymObs m2 m)
    (fun x y hEq => by
      rw [swarmV5FinalUDisc_core] at hEq
      linarith [(swarmV5FinalM3_sym_hit_U_avoid_pole_and_outer m2 hEq.symm).2])
    (fun x y hEq => by
      rw [swarmV5FinalUDisc_core] at hEq
      exact swarmV5FinalM3_U_sym_local_sign_ne m2 m k b x y hEq)
    zero_lt_one).1
  refine (h.image Prod.swap).subset fun p hp => ⟨(p.2, p.1), ?_, rfl⟩
  rw [swarmV5FinalUDisc_core]; exact hp.symm

lemma swarmV5FinalM3_SSSet_finite
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (m₁ m₂ : fb.B.S3.S.κ) :
    (swarmV5FinalM3SSSet m2 m₁ m₂).Finite := by
  by_cases h : m₁ = m₂
  · subst h
    have hf := (swarmW10_twoSphere_constPushoff_stability_same P.orient (m2.sym m₁).sphere
      (fun u₁ u₂ hne hEq => swarmV5FinalM3_sym_sym_local_sign_ne m2 m₁ m₁ u₁ u₂
        (fun hp => hne (Prod.mk.inj hp).2) hEq) zero_lt_one).1
    exact hf.subset fun p hp => ⟨fun h12 => hp.1 (by rw [h12]), hp.2⟩
  · have hf := (swarmW10_twoSphere_constPushoff_stability_ne P.orient
      (m2.sym m₁).sphere (m2.sym m₂).sphere
      (fun u₁ u₂ hEq => swarmV5FinalM3_sym_sym_local_sign_ne m2 m₁ m₂ u₁ u₂
        (fun hp => h (Prod.mk.inj hp).1) hEq) zero_lt_one).1
    exact hf.subset fun p hp => hp.2

/-- Complete synchronized piping, dodging, stability, and Clause-6 fill-upgrade package. -/
structure SwarmV5FinalM3Clause6Setup
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2 fb pre)
    (rep : SwarmV5FinalM2SymFillRepaired fb pre m2) where
  invSU : ∀ m k b, swarmV5FinalM3SUSet m2 m k b → swarmV5FinalM3SUSet m2 m k b
  invSU_invol : ∀ m k b, Function.Involutive (invSU m k b)
  invSU_fpfree : ∀ m k b p, invSU m k b p ≠ p
  invSU_sgn : ∀ m k b p,
    decide (0 < manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D (m2.sym m).sphere (invSU m k b p).1.1)
        (discCoreMap4D (swarmV5FinalUDisc fb k b))
        (sphereLocalCoord4D (invSU m k b p).1.1) (invSU m k b p).1.2.1) =
      !(decide (0 < manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D (m2.sym m).sphere p.1.1)
        (discCoreMap4D (swarmV5FinalUDisc fb k b))
        (sphereLocalCoord4D p.1.1) p.1.2.1))
  invSS : ∀ m₁ m₂, swarmV5FinalM3SSSet m2 m₁ m₂ → swarmV5FinalM3SSSet m2 m₁ m₂
  invSS_invol : ∀ m₁ m₂, Function.Involutive (invSS m₁ m₂)
  invSS_fpfree : ∀ m₁ m₂ p, invSS m₁ m₂ p ≠ p
  invSS_sgn : ∀ m₁ m₂ p,
    decide (0 < manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D (m2.sym m₁).sphere (invSS m₁ m₂ p).1.1)
        (sphereLocalCoreMap4D (m2.sym m₂).sphere (invSS m₁ m₂ p).1.2)
        (sphereLocalCoord4D (invSS m₁ m₂ p).1.1) (sphereLocalCoord4D (invSS m₁ m₂ p).1.2)) =
      !(decide (0 < manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D (m2.sym m₁).sphere p.1.1)
        (sphereLocalCoreMap4D (m2.sym m₂).sphere p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)))
  ψ : fb.B.S3.S.κ → Bool → (Euc 2 ≃ₜ Euc 2)
  ψ_cd : ∀ k b, ContDiff ℝ ∞ (ψ k b) ∧ ContDiff ℝ ∞ (ψ k b).symm
  ψ_fix : ∀ k b (u : Euc 2), (1 / 2 : ℝ) ≤ ‖u‖ → ψ k b u = u ∧ (ψ k b).symm u = u
  ψ_fix_USeg_ev : ∀ k b (z : ClosedD2), z ∈ swarmV5FinalUSegSet fb k b →
    ψ k b =ᶠ[𝓝 z.1] id ∧ ψ k b z.1 = z.1 ∧ (ψ k b).symm z.1 = z.1
  sd : SwarmV5FinalM3StabData fb pre m2 ψ ψ_cd ψ_fix
  ψ_fix_SU_ev : ∀ m k b (p : swarmV5FinalM3SUSet m2 m k b) (y' : ClosedD2),
    dist y' p.1.2 < sd.δ_US m k b →
    ψ k b =ᶠ[𝓝 y'.1] id ∧ ψ k b y'.1 = y'.1 ∧ (ψ k b).symm y'.1 = y'.1
  plan : SwarmV5FinalM3GlobalArcPlan fb pre m2 sd.ε_tol sd.δ_pole
  caps : ∀ k b, SwarmV5FinalM3SingleCapData fb pre m2 plan sd.toCapDodge k b
  fill_SU : ∀ (k₀ : fb.B.S3.S.κ) (b₀ : Bool) (h : swarmV5FinalM3HitsOnU m2 k₀ b₀)
      (k : fb.B.S3.S.κ) (b : Bool) (p : swarmV5FinalM3SUSet m2 h.1.1 k b)
      (x₁ x₂ y₁' y₂' : ClosedD2)
      (hf₁ : (caps k₀ b₀).D_cap.core x₁ = (caps k b).D_cap.core y₁')
      (hf₂ : (caps k₀ b₀).D_cap.core x₂ = (caps k b).D_cap.core y₂'),
      ‖x₁.1 - (ψ k₀ b₀).symm h.1.2.1.1‖ < 1 / 2 * (caps k₀ b₀).ρ_exc h →
      ‖x₂.1 - (ψ k₀ b₀).symm h.1.2.1.1‖ < 1 / 2 * (caps k₀ b₀).ρ_exc h →
      dist (swarmW12SphereFlipHomeo (plan.u_g h.1.1 (swarmV5FinalM3HitUToW' h)) ((caps k₀ b₀).flip_b h)
        (swarmW10StereoAtInv (plan.u_g h.1.1 (swarmV5FinalM3HitUToW' h))
          ((caps k₀ b₀).c_cap h • (x₁.1 - (ψ k₀ b₀).symm h.1.2.1.1)))) p.1.1 < sd.δ_US h.1.1 k b →
      dist (swarmW12SphereFlipHomeo (plan.u_g h.1.1 (swarmV5FinalM3HitUToW' h)) ((caps k₀ b₀).flip_b h)
        (swarmW10StereoAtInv (plan.u_g h.1.1 (swarmV5FinalM3HitUToW' h))
          ((caps k₀ b₀).c_cap h • (x₂.1 - (ψ k₀ b₀).symm h.1.2.1.1)))) (invSU h.1.1 k b p).1.1 <
        sd.δ_US h.1.1 k b →
      dist y₁' p.1.2 < sd.δ_US h.1.1 k b →
      dist y₂' (invSU h.1.1 k b p).1.2 < sd.δ_US h.1.1 k b →
      ∃ D₁ : C(ClosedD2, M),
        (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) =
          whitneySegLoop (caps k₀ b₀).D_cap.core (caps k b).D_cap.core x₁ x₂ y₁' y₂' hf₁ hf₂ z) ∧
        Disjoint (Set.range D₁) fb.B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D₁)
  fill_SS : ∀ (k₁ : fb.B.S3.S.κ) (b₁ : Bool) (h₁ : swarmV5FinalM3HitsOnU m2 k₁ b₁)
      (k₂ : fb.B.S3.S.κ) (b₂ : Bool) (h₂ : swarmV5FinalM3HitsOnU m2 k₂ b₂)
      (p : swarmV5FinalM3SSSet m2 h₁.1.1 h₂.1.1)
      (x₁ x₂ y₁ y₂ : ClosedD2)
      (hf₁ : (caps k₁ b₁).D_cap.core x₁ = (caps k₂ b₂).D_cap.core y₁)
      (hf₂ : (caps k₁ b₁).D_cap.core x₂ = (caps k₂ b₂).D_cap.core y₂),
      ‖x₁.1 - (ψ k₁ b₁).symm h₁.1.2.1.1‖ < 1 / 2 * (caps k₁ b₁).ρ_exc h₁ →
      ‖x₂.1 - (ψ k₁ b₁).symm h₁.1.2.1.1‖ < 1 / 2 * (caps k₁ b₁).ρ_exc h₁ →
      ‖y₁.1 - (ψ k₂ b₂).symm h₂.1.2.1.1‖ < 1 / 2 * (caps k₂ b₂).ρ_exc h₂ →
      ‖y₂.1 - (ψ k₂ b₂).symm h₂.1.2.1.1‖ < 1 / 2 * (caps k₂ b₂).ρ_exc h₂ →
      dist (swarmW12SphereFlipHomeo (plan.u_g h₁.1.1 (swarmV5FinalM3HitUToW' h₁)) ((caps k₁ b₁).flip_b h₁)
        (swarmW10StereoAtInv (plan.u_g h₁.1.1 (swarmV5FinalM3HitUToW' h₁))
          ((caps k₁ b₁).c_cap h₁ • (x₁.1 - (ψ k₁ b₁).symm h₁.1.2.1.1)))) p.1.1 < sd.δ_SS h₁.1.1 h₂.1.1 →
      dist (swarmW12SphereFlipHomeo (plan.u_g h₁.1.1 (swarmV5FinalM3HitUToW' h₁)) ((caps k₁ b₁).flip_b h₁)
        (swarmW10StereoAtInv (plan.u_g h₁.1.1 (swarmV5FinalM3HitUToW' h₁))
          ((caps k₁ b₁).c_cap h₁ • (x₂.1 - (ψ k₁ b₁).symm h₁.1.2.1.1)))) (invSS h₁.1.1 h₂.1.1 p).1.1 <
        sd.δ_SS h₁.1.1 h₂.1.1 →
      dist (swarmW12SphereFlipHomeo (plan.u_g h₂.1.1 (swarmV5FinalM3HitUToW' h₂)) ((caps k₂ b₂).flip_b h₂)
        (swarmW10StereoAtInv (plan.u_g h₂.1.1 (swarmV5FinalM3HitUToW' h₂))
          ((caps k₂ b₂).c_cap h₂ • (y₁.1 - (ψ k₂ b₂).symm h₂.1.2.1.1)))) p.1.2 < sd.δ_SS h₁.1.1 h₂.1.1 →
      dist (swarmW12SphereFlipHomeo (plan.u_g h₂.1.1 (swarmV5FinalM3HitUToW' h₂)) ((caps k₂ b₂).flip_b h₂)
        (swarmW10StereoAtInv (plan.u_g h₂.1.1 (swarmV5FinalM3HitUToW' h₂))
          ((caps k₂ b₂).c_cap h₂ • (y₂.1 - (ψ k₂ b₂).symm h₂.1.2.1.1)))) (invSS h₁.1.1 h₂.1.1 p).1.2 <
        sd.δ_SS h₁.1.1 h₂.1.1 →
      ∃ D₁ : C(ClosedD2, M),
        (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) =
          whitneySegLoop (caps k₁ b₁).D_cap.core (caps k₂ b₂).D_cap.core x₁ x₂ y₁ y₂ hf₁ hf₂ z) ∧
        Disjoint (Set.range D₁) fb.B.S3.pkg.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D₁)

set_option maxHeartbeats 1000000 in
/-- Constructs `SwarmV5FinalM3Clause6Setup` from `rep : SwarmV5FinalM2SymFillRepaired fb pre m2`. -/
theorem swarmV5FinalM3_exists_clause6Setup
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2 fb pre)
    (rep : SwarmV5FinalM2SymFillRepaired fb pre m2) :
    Nonempty (SwarmV5FinalM3Clause6Setup fb pre m2 rep) := by
  classical
  have hObs_cl : IsClosed fb.B.S3.pkg.bodyObstacle_v4 := swarmV5FinalM3_isClosed_bodyObs fb
  -- 1. Extract involutions & fine-fill discs from `rep`.
  choose invSU hSU_inv hSU_fp hSU_sgn hSU_fill using rep.sym_pair_fill_U_repaired
  choose invSS hSS_inv hSS_fp hSS_sgn hSS_fill using rep.sym_pair_fill_sym_repaired
  -- 2. Per-cap compactly supported segment-dodging diffeomorphisms `ψ k b`.
  have hψ_ex : ∀ k b, ∃ (ψ : Euc 2 ≃ₜ Euc 2) (W_d : Set ClosedD2) (d_su : ℝ) (d_seg : ClosedD2 → ℝ),
      ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ ψ.symm ∧
      (∀ u : Euc 2, (1 / 2 : ℝ) ≤ ‖u‖ → ψ u = u ∧ ψ.symm u = u) ∧
      Disjoint (swarmV5FinalUCore fb k b '' W_d) fb.B.S3.pkg.bodyObstacle_v4 ∧
      (∀ z : ClosedD2, ψ z.1 = z.1 ∨
        ∀ s : Set.Icc (0 : ℝ) 1, ∃ hz : ψ z.1 ∈ ClosedD2,
          closedD2SegPath z ⟨ψ z.1, hz⟩ s ∈ W_d) ∧
      (∀ z ∈ swarmV5FinalUSegSet fb k b, ψ =ᶠ[𝓝 z.1] id ∧ ψ z.1 = z.1 ∧ ψ.symm z.1 = z.1) ∧
      0 < d_su ∧
      (∀ m (p : swarmV5FinalM3SUSet m2 m k b) (y' : ClosedD2), dist y' p.1.2 < d_su →
        ψ =ᶠ[𝓝 y'.1] id ∧ ψ y'.1 = y'.1 ∧ ψ.symm y'.1 = y'.1) ∧
      (∀ x, 0 < d_seg x) ∧
      (∀ (h : swarmV5FinalM3HitsOnU m2 k b) m (p : swarmV5FinalM3SUSet m2 m k b)
          (t : Set.Icc (0 : ℝ) 1),
        d_seg h.1.2.1 ≤ dist (closedD2SegPath p.1.2 (invSU m k b p).1.2 t).1 (ψ.symm h.1.2.1.1)) := by
    intro k b
    let H := swarmV5FinalM3HitsOnU m2 k b
    let _ : Fintype H := (swarmV5FinalM3_hits_on_U_finite m2 k b).fintype
    let nH := Fintype.card H
    let eH : Fin nH ≃ H := (Fintype.equivFin H).symm
    let X : Fin nH → Euc 2 := fun i => (eH i).1.2.1.1
    have hX_inj : Function.Injective X := fun i j hij => by
      apply eH.injective; apply Subtype.ext
      have hx : (eH i).1.2.1 = (eH j).1.2.1 := Subtype.ext hij
      have hly : ((eH i).1.1, (eH i).1.2.2) = ((eH j).1.1, (eH j).1.2.2) := by
        by_contra hne
        exact m2.cap_avoid_W'_dp k b (eH i).1.2.1 (eH i).1.1 (eH j).1.1
          (eH i).1.2.2 (eH j).1.2.2 hne ((eH i).2.symm.trans (hx ▸ (eH j).2)) (eH i).2
      exact Prod.ext (Prod.mk.inj hly).1 (Prod.ext hx (Prod.mk.inj hly).2)
    let Nsym := {m : fb.B.S3.S.κ | (k, b) ∈ swarmV5FinalM3NearU m2 m}
    let _ : Fintype Nsym := (swarmV5FinalM3_nearSymOfU_finite m2 k b).fintype
    let _ : ∀ m : Nsym, Fintype (swarmV5FinalM3SUSet m2 m.1 k b) :=
      fun m => (swarmV5FinalM3_SUSet_finite m2 m.1 k b).fintype
    let SegIdx := Σ m : Nsym, swarmV5FinalM3SUSet m2 m.1 k b
    let nS := Fintype.card SegIdx
    let eS : Fin nS ≃ SegIdx := (Fintype.equivFin SegIdx).symm
    let segs : Fin nS → Euc 2 × Euc 2 := fun j =>
      ((eS j).2.1.2.1, (invSU (eS j).1.1 k b (eS j).2).1.2.1)
    let Cseg : Set (Euc 2) := Subtype.val '' swarmV5FinalUSegSet fb k b
    have hCseg_cl : IsClosed Cseg :=
      ((swarmV5FinalM3_isCompact_USegSet fb k b).image continuous_subtype_val).isClosed
    have hρ_ex : ∀ i : Fin nH, ∃ r₀ : ℝ, 0 < r₀ ∧
        Metric.closedBall (X i) r₀ ⊆ Metric.ball (0 : Euc 2) (1 / 2) ∧
        (∀ j : Fin nH, j ≠ i → r₀ < dist (X i) (X j) / 3) ∧
        Disjoint (Metric.closedBall (X i) r₀) Cseg ∧
        (∀ z : ClosedD2, z.1 ∈ Metric.ball (X i) r₀ →
          swarmV5FinalUCore fb k b z ∉ fb.B.S3.pkg.bodyObstacle_v4) ∧
        (∀ s : SegIdx, r₀ < dist (X i) s.2.1.2.1 / 2) := fun i => by
      have hXh : ‖X i‖ < 1 / 2 := swarmV5FinalM3_hit_U_lt_half m2 (eH i).2
      have hX_notC : X i ∉ Cseg := by
        rintro ⟨z, hz, hzx⟩
        have hze : z = (eH i).1.2.1 := Subtype.ext hzx
        subst hze
        exact m2.W'_avoid_U_segs k (eH i).1.1 b (eH i).1.2.1 hz ⟨(eH i).1.2.2, (eH i).2.symm⟩
      obtain ⟨r_c, hrc_pos, hrc_sub⟩ := Metric.mem_nhds_iff.mp (hCseg_cl.isOpen_compl.mem_nhds hX_notC)
      have hX_notO : swarmV5FinalUCore fb k b (eH i).1.2.1 ∉ fb.B.S3.pkg.bodyObstacle_v4 :=
        swarmV5FinalM3_hit_avoid_bodyObs m2 (eH i).2
      obtain ⟨r_o, hro_pos, hro_sub⟩ := Metric.mem_nhds_iff.mp
        ((hObs_cl.isOpen_compl.preimage (swarmV5FinalUCore fb k b).continuous).mem_nhds hX_notO)
      let b0 := min ((1 / 2 - ‖X i‖) / 2) (min (r_c / 2) r_o)
      obtain ⟨r1, hr1_pos, hr1_le0, hr1_j⟩ := swarmV5Seal_finset_fold_min_pos b0
        (fun j : {j : Fin nH // j ≠ i} => dist (X i) (X j.1) / 4)
        (lt_min (by linarith) (lt_min (half_pos hrc_pos) hro_pos))
        (fun j => div_pos (dist_pos.mpr fun he => j.2 (hX_inj he).symm) (by norm_num))
      obtain ⟨r2, hr2_pos, hr2_le1, hr2_s⟩ := swarmV5Seal_finset_fold_min_pos r1
        (fun s : SegIdx => dist (X i) s.2.1.2.1 / 3) hr1_pos
        (fun s => div_pos (dist_pos.mpr fun he =>
          swarmV5FinalM3_cap_avoid_sym_W'_inter m2 k (eH i).1.1 s.1.1 b (eH i).1.2.1 (eH i).1.2.2
            s.2.1.1 (eH i).2 ((Subtype.ext he : (eH i).1.2.1 = s.2.1.2) ▸ s.2.2.symm)) (by norm_num))
      have hr2_le0 : r2 ≤ b0 := hr2_le1.trans hr1_le0
      refine ⟨r2, hr2_pos, fun u hu => mem_ball_zero_iff.mpr ?_,
        fun j hj => lt_of_le_of_lt (hr2_le1.trans (hr1_j ⟨j, hj⟩)) (by
          have := dist_pos.mpr fun he => hj (hX_inj he).symm; linarith),
        Set.disjoint_left.mpr fun u hu => hrc_sub (Metric.mem_ball.mpr (lt_of_le_of_lt
          (Metric.mem_closedBall.mp hu) (lt_of_le_of_lt (hr2_le0.trans ((min_le_right _ _).trans (min_le_left _ _)))
            (half_lt_self hrc_pos)))),
        fun z hz => hro_sub (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hz)
          (hr2_le0.trans ((min_le_right _ _).trans (min_le_right _ _))))),
        fun s => lt_of_le_of_lt (hr2_s s) (by
          have := dist_pos.mpr fun he =>
            swarmV5FinalM3_cap_avoid_sym_W'_inter m2 k (eH i).1.1 s.1.1 b (eH i).1.2.1 (eH i).1.2.2
              s.2.1.1 (eH i).2 ((Subtype.ext he : (eH i).1.2.1 = s.2.1.2) ▸ s.2.2.symm)
          linarith)⟩
      have h1 : ‖u - X i‖ ≤ r2 := by rwa [← dist_eq_norm, ← Metric.mem_closedBall]
      have h2 : r2 ≤ (1 / 2 - ‖X i‖) / 2 := hr2_le0.trans (min_le_left _ _)
      have h3 : ‖u‖ ≤ ‖X i‖ + ‖u - X i‖ := by simpa using norm_add_le (X i) (u - X i)
      linarith
    choose ρ hρ_pos hρ_half hρ_sep hρ_seg hρ_obs hρ_su using hρ_ex
    have hρ_pw : Pairwise fun i j => Disjoint (Metric.ball (X i) (ρ i)) (Metric.ball (X j) (ρ j)) := by
      intro i j hij; rw [Set.disjoint_left]; intro u h1 h2
      have d1 := Metric.mem_ball.mp h1; have d2 := Metric.mem_ball.mp h2
      have s1 := hρ_sep i j hij.symm; have s2 := hρ_sep j i hij
      rw [dist_comm (X j)] at s2
      have htri := dist_triangle (X i) u (X j); rw [dist_comm (X i) u] at htri
      linarith [hρ_pos i, hρ_pos j]
    obtain ⟨ψ, hψ_cd, hψ_inv, hψ_out, hψ_in, hψ_av⟩ :=
      swarmV5FinalM3_exists_dodge_diffeo X ρ hρ_pos hρ_pw segs
    let U_fix : Set (Euc 2) := (⋃ i : Fin nH, Metric.closedBall (X i) (ρ i))ᶜ
    have hUfix_open : IsOpen U_fix := (isClosed_iUnion_of_finite fun i => isClosed_closedBall).isOpen_compl
    have hUfix_eq : ∀ u ∈ U_fix, ψ =ᶠ[𝓝 u] id ∧ ψ u = u ∧ ψ.symm u = u := fun u hu => by
      have hge : ∀ w ∈ U_fix, ∀ i : Fin nH, ρ i ≤ ‖w - X i‖ := fun w hw i => by
        by_contra hlt; push Not at hlt
        exact hw (mem_iUnion.mpr ⟨i, Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt.le)⟩)
      exact ⟨Filter.eventually_of_mem (hUfix_open.mem_nhds hu) fun w hw => (hψ_out w (hge w hw)).1,
        hψ_out u (hge u hu)⟩
    have hψ_outer : ∀ u : Euc 2, (1 / 2 : ℝ) ≤ ‖u‖ → ψ u = u ∧ ψ.symm u = u := fun u hu =>
      hψ_out u fun i => by
        by_contra hlt; push Not at hlt
        have hb := mem_ball_zero_iff.mp (hρ_half i (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt.le)))
        linarith
    obtain ⟨d_su, hdsu_pos, _, hdsu_le⟩ := swarmV5Seal_finset_fold_min_pos (1 : ℝ)
      (fun p : Fin nH × SegIdx => dist (X p.1) p.2.2.1.2.1 - ρ p.1) zero_lt_one
      (fun p => by linarith [hρ_su p.1 p.2, hρ_pos p.1])
    have hdseg_ex : ∀ x : ClosedD2, ∃ d : ℝ, 0 < d ∧
        ∀ (h : H), h.1.2.1 = x → ∀ (s : SegIdx) (t : Set.Icc (0 : ℝ) 1),
          d ≤ dist (closedD2SegPath s.2.1.2 (invSU s.1.1 k b s.2).1.2 t).1 (ψ.symm h.1.2.1.1) := fun x => by
      by_cases hh : ∃ h : H, h.1.2.1 = x
      · obtain ⟨h0, rfl⟩ := hh
        let i := eH.symm h0
        have hXi : X i = h0.1.2.1.1 := by dsimp only [X, i]; rw [eH.apply_symm_apply]
        have hpers : ∀ s : SegIdx, ∃ d : ℝ, 0 < d ∧
            ∀ t : Set.Icc (0 : ℝ) 1,
              d ≤ dist (closedD2SegPath s.2.1.2 (invSU s.1.1 k b s.2).1.2 t).1 (ψ.symm h0.1.2.1.1) := fun s => by
          let Kseg : Set (Euc 2) := Set.range fun t : Set.Icc (0 : ℝ) 1 =>
            (closedD2SegPath s.2.1.2 (invSU s.1.1 k b s.2).1.2 t).1
          have hKc : IsClosed Kseg := (isCompact_range (continuous_subtype_val.comp
            (closedD2SegPath _ _).continuous)).isClosed
          have hnot : ψ.symm h0.1.2.1.1 ∉ Kseg := by
            rintro ⟨t, ht⟩
            have hav := (hψ_av i).2 (eS.symm s) t.1
            rw [hXi] at hav
            have hse : segs (eS.symm s) = (s.2.1.2.1, (invSU s.1.1 k b s.2).1.2.1) := by
              dsimp only [segs]; rw [eS.apply_symm_apply]
            rw [hse] at hav; exact hav ht.symm
          obtain ⟨d, hd_pos, hd_sub⟩ := Metric.mem_nhds_iff.mp (hKc.isOpen_compl.mem_nhds hnot)
          exact ⟨d, hd_pos, fun t => by
            by_contra hlt; push Not at hlt
            exact hd_sub (Metric.mem_ball.mpr hlt) ⟨t, rfl⟩⟩
        choose ds hds_pos hds_le using hpers
        obtain ⟨d, hd_pos, _, hd_all⟩ := swarmV5Seal_finset_fold_min_pos (1 : ℝ) ds zero_lt_one hds_pos
        exact ⟨d, hd_pos, fun h hhe s t => by rw [hhe]; exact (hd_all s).trans (hds_le s t)⟩
      · exact ⟨1, zero_lt_one, fun h hhe => (hh ⟨h, hhe⟩).elim⟩
    choose d_seg hdseg_pos hdseg_le using hdseg_ex
    let W_d : Set ClosedD2 := {z | ∃ i : Fin nH, z.1 ∈ Metric.ball (X i) (ρ i)}
    refine ⟨ψ, W_d, d_su, d_seg, hψ_cd, hψ_inv, hψ_outer, ?_, ?_, ?_, hdsu_pos, ?_, hdseg_pos, ?_⟩
    · rw [Set.disjoint_left]; rintro _ ⟨z, ⟨i, hi⟩, rfl⟩; exact hρ_obs i z hi
    · intro z
      by_cases hw : z ∈ W_d
      · right; obtain ⟨i, hi⟩ := hw
        have hψi := (hψ_in i z.1 hi).1
        have hψ_cl : ψ z.1 ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
          linarith [mem_ball_zero_iff.mp (hρ_half i (Metric.ball_subset_closedBall hψi))])
        intro s; refine ⟨hψ_cl, i, ?_⟩
        exact convex_ball (X i) (ρ i) hi hψi (sub_nonneg.mpr s.2.2) s.2.1 (sub_add_cancel _ _)
      · left; exact (hψ_out z.1 fun i => by
          by_contra hlt; push Not at hlt
          exact hw ⟨i, Metric.mem_ball.mpr (by rwa [dist_eq_norm])⟩).1
    · intro z hz
      exact hUfix_eq z.1 fun hm => by
        obtain ⟨i, hi⟩ := mem_iUnion.mp hm
        exact Set.disjoint_left.mp (hρ_seg i) hi ⟨z, hz, rfl⟩
    · intro m p y' hy'
      have hmem : m ∈ Nsym := ⟨(m2.sym m).sphere.core p.1.1,
        (m2.sym m).sphere.range_core_subset ⟨p.1.1, rfl⟩, ⟨p.1.2, p.2.symm⟩⟩
      refine hUfix_eq y'.1 fun hm => ?_
      obtain ⟨i, hi⟩ := mem_iUnion.mp hm
      have hd := lt_of_lt_of_le hy' (hdsu_le (i, ⟨⟨m, hmem⟩, p⟩))
      have htri := dist_triangle (X i) y'.1 p.1.2.1
      rw [dist_comm (X i) y'.1] at htri
      have h1 : dist y'.1 (X i) ≤ ρ i := Metric.mem_closedBall.mp hi
      have h2 : dist y'.1 p.1.2.1 < dist (X i) p.1.2.1 - ρ i := hd
      linarith
    · intro h m p t
      have hmem : m ∈ Nsym := ⟨(m2.sym m).sphere.core p.1.1,
        (m2.sym m).sphere.range_core_subset ⟨p.1.1, rfl⟩, ⟨p.1.2, p.2.symm⟩⟩
      exact hdseg_le h.1.2.1 h rfl ⟨⟨m, hmem⟩, p⟩ t
  choose ψ W_d d_su d_seg hψ_cd hψ_inv hψ_outer hWd_av hψ_case hψ_USeg
    hdsu_pos hψ_SU hdseg_pos hdseg_le using hψ_ex
  -- 3. Collect `04A` upgrade thresholds `(δ_pt, δ_v)` per SU pair and SS pair.
  have hupSU_ex : ∀ m k b (p : swarmV5FinalM3SUSet m2 m k b),
      ∃ (δp δv : ℝ), 0 < δp ∧ 0 < δv ∧
        ∀ (v : ClosedD2) (u_g : SphereS2) (flip_b : Bool)
          (f g : C(ClosedD2, M)) (x₁ x₂ y₁' y₂' : ClosedD2) (w₁ w₂ : Euc 2)
          (ψD : C(ClosedD2, ClosedD2)) (hf₁ : f x₁ = g y₁') (hf₂ : f x₂ = g y₂'),
          ‖v.1‖ < δv → dist u_g symHitPole < δp →
          dist (swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g w₁)) p.1.1 < δp →
          dist (swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g w₂)) (invSU m k b p).1.1 < δp →
          dist y₁' p.1.2 < δp → dist y₂' (invSU m k b p).1.2 < δp →
          ψD y₁' = y₁' → ψD y₂' = y₂' →
          (∀ z : ClosedD2, ψD z = z ∨ ∀ s : Set.Icc (0 : ℝ) 1, closedD2SegPath z (ψD z) s ∈ W_d k b) →
          (∀ t : Set.Icc (0 : ℝ) 1, f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
            (m2.sym m).sphere.parallelPushoff v (swarmW12SphereFlipHomeo u_g flip_b
              (swarmW10StereoAtInv u_g ((1 - t.1) • w₁ + t.1 • w₂)))) →
          (∀ t : Set.Icc (0 : ℝ) 1, g (closedD2Seg y₁' y₂' t.1 t.2.1 t.2.2) =
            swarmV5FinalUCore fb k b (ψD (closedD2SegPath y₁' y₂' t))) →
          ∃ D₁ : C(ClosedD2, M),
            (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁' y₂' hf₁ hf₂ z) ∧
            Disjoint (Set.range D₁) fb.B.S3.pkg.bodyObstacle_v4 ∧
            HasControlDiameter r η_fill (Set.range D₁) := fun m k b p => by
    obtain ⟨γS, D₀, hγ0, hγ1, hγne, hDb, hDav, hDsm⟩ := hSU_fill m k b p
    have h := swarmV5FinalM3_upgrade_sym_disc_fill η_fill P.continuous_r hObs_cl
      (swarmV5FinalM3SymObs m2 m) (swarmV5FinalUDisc fb k b)
      (swarmV5FinalM3_sym_small_fineFill m2 m) (swarmV5FinalM3_U_small_fineFill fb k b)
      (m2.sym_avoid_bodyObs m) (W_d k b) (by rw [swarmV5FinalUDisc_core]; exact hWd_av k b)
      p.1.1 (invSU m k b p).1.1 p.1.2 (invSU m k b p).1.2
      (by rw [swarmV5FinalUDisc_core]; exact p.2)
      (by rw [swarmV5FinalUDisc_core]; exact (invSU m k b p).2)
      γS hγ0 hγ1 hγne D₀
      (fun z => by rw [hDb z, swarmV5FinalUDisc_core]; rfl) hDav hDsm
    cases b <;> exact h
  choose δpSU δvSU hδpSU_pos hδvSU_pos hupSU_spec using hupSU_ex
  have hupSS_ex : ∀ m₁ m₂ (p : swarmV5FinalM3SSSet m2 m₁ m₂),
      ∃ (δp δv : ℝ), 0 < δp ∧ 0 < δv ∧
        ∀ (v₁ v₂ : ClosedD2) (u_g1 u_g2 : SphereS2) (fl₁ fl₂ : Bool)
          (f g : C(ClosedD2, M)) (x₁ x₂ y₁ y₂ : ClosedD2) (w₁ w₂ z₁ z₂ : Euc 2)
          (hf₁ : f x₁ = g y₁) (hf₂ : f x₂ = g y₂),
          ‖v₁.1‖ < δv → ‖v₂.1‖ < δv →
          dist u_g1 symHitPole < δp → dist u_g2 symHitPole < δp →
          dist (swarmW12SphereFlipHomeo u_g1 fl₁ (swarmW10StereoAtInv u_g1 w₁)) p.1.1 < δp →
          dist (swarmW12SphereFlipHomeo u_g1 fl₁ (swarmW10StereoAtInv u_g1 w₂)) (invSS m₁ m₂ p).1.1 < δp →
          dist (swarmW12SphereFlipHomeo u_g2 fl₂ (swarmW10StereoAtInv u_g2 z₁)) p.1.2 < δp →
          dist (swarmW12SphereFlipHomeo u_g2 fl₂ (swarmW10StereoAtInv u_g2 z₂)) (invSS m₁ m₂ p).1.2 < δp →
          (∀ t : Set.Icc (0 : ℝ) 1, f (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
            (m2.sym m₁).sphere.parallelPushoff v₁ (swarmW12SphereFlipHomeo u_g1 fl₁
              (swarmW10StereoAtInv u_g1 ((1 - t.1) • w₁ + t.1 • w₂)))) →
          (∀ t : Set.Icc (0 : ℝ) 1, g (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2) =
            (m2.sym m₂).sphere.parallelPushoff v₂ (swarmW12SphereFlipHomeo u_g2 fl₂
              (swarmW10StereoAtInv u_g2 ((1 - t.1) • z₁ + t.1 • z₂)))) →
          ∃ D₁ : C(ClosedD2, M),
            (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁ y₂ hf₁ hf₂ z) ∧
            Disjoint (Set.range D₁) fb.B.S3.pkg.bodyObstacle_v4 ∧
            HasControlDiameter r η_fill (Set.range D₁) := fun m₁ m₂ p => by
    obtain ⟨γ1, γ2, D₀, h10, h11, h20, h21, h1ne, h2ne, hDb, hDav, hDsm⟩ := hSS_fill m₁ m₂ p
    exact swarmV5FinalM3_upgrade_sym_sym_fill η_fill P.continuous_r hObs_cl
      (m2.sym m₁).sphere (m2.sym m₂).sphere
      (swarmV5FinalM3_sym_small_fineFill m2 m₁) (swarmV5FinalM3_sym_small_fineFill m2 m₂)
      (m2.sym_avoid_bodyObs m₁) (m2.sym_avoid_bodyObs m₂)
      p.1.1 (invSS m₁ m₂ p).1.1 p.1.2 (invSS m₁ m₂ p).1.2 p.2.2 (invSS m₁ m₂ p).2.2
      γ1 γ2 h10 h11 h20 h21 h1ne h2ne D₀ hDb hDav hDsm
  choose δpSS δvSS hδpSS_pos hδvSS_pos hupSS_spec using hupSS_ex
  -- 4. Fold finite mins into `δ_US_req`, `δ_SS_req`, `ε_req`, `δ_pole_req`, `ρ_cap_req`.
  have hUSreq_ex : ∀ m k b, ∃ d : ℝ, 0 < d ∧ d ≤ d_su k b ∧
      (∀ h : swarmV5FinalM3HitsOnU m2 k b, d ≤ d_seg k b h.1.2.1 / 3) ∧
      (∀ p : swarmV5FinalM3SUSet m2 m k b, d ≤ δpSU m k b p) := fun m k b => by
    let _ : Fintype (swarmV5FinalM3HitsOnU m2 k b) := (swarmV5FinalM3_hits_on_U_finite m2 k b).fintype
    let _ : Fintype (swarmV5FinalM3SUSet m2 m k b) := (swarmV5FinalM3_SUSet_finite m2 m k b).fintype
    obtain ⟨d1, hd1_pos, hd1_le0, hd1_h⟩ := swarmV5Seal_finset_fold_min_pos (d_su k b)
      (fun h : swarmV5FinalM3HitsOnU m2 k b => d_seg k b h.1.2.1 / 3)
      (hdsu_pos k b) (fun h => div_pos (hdseg_pos k b h.1.2.1) (by norm_num))
    obtain ⟨d2, hd2_pos, hd2_le1, hd2_p⟩ := swarmV5Seal_finset_fold_min_pos d1
      (δpSU m k b) hd1_pos (hδpSU_pos m k b)
    exact ⟨d2, hd2_pos, hd2_le1.trans hd1_le0, fun h => hd2_le1.trans (hd1_h h), hd2_p⟩
  choose δUS_req hδUSr_pos hδUSr_su hδUSr_seg hδUSr_p using hUSreq_ex
  have hSSreq_ex : ∀ m₁ m₂, ∃ d : ℝ, 0 < d ∧
      ∀ p : swarmV5FinalM3SSSet m2 m₁ m₂, d ≤ δpSS m₁ m₂ p := fun m₁ m₂ => by
    let _ : Fintype (swarmV5FinalM3SSSet m2 m₁ m₂) := (swarmV5FinalM3_SSSet_finite m2 m₁ m₂).fintype
    obtain ⟨d, hd, _, hle⟩ := swarmV5Seal_finset_fold_min_pos (1 : ℝ) (δpSS m₁ m₂)
      zero_lt_one (hδpSS_pos m₁ m₂)
    exact ⟨d, hd, hle⟩
  choose δSS_req hδSSr_pos hδSSr_p using hSSreq_ex
  have hεreq_ex : ∀ m, ∃ e : ℝ, 0 < e ∧
      (∀ k b (p : swarmV5FinalM3SUSet m2 m k b), e ≤ min (δvSU m k b p) (δpSU m k b p)) ∧
      (∀ m' (p : swarmV5FinalM3SSSet m2 m m'), e ≤ min (δvSS m m' p) (δpSS m m' p)) ∧
      (∀ m' (p : swarmV5FinalM3SSSet m2 m' m), e ≤ min (δvSS m' m p) (δpSS m' m p)) := fun m => by
    let _ : Fintype (swarmV5FinalM3NearU m2 m) := (swarmV5FinalM3_nearU_finite m2 m).fintype
    let _ : Fintype (swarmV5FinalM3NearS m2 m) := (swarmV5FinalM3_nearS_finite m2 m).fintype
    let _ : ∀ kb : swarmV5FinalM3NearU m2 m, Fintype (swarmV5FinalM3SUSet m2 m kb.1.1 kb.1.2) :=
      fun kb => (swarmV5FinalM3_SUSet_finite m2 m kb.1.1 kb.1.2).fintype
    let _ : ∀ m' : swarmV5FinalM3NearS m2 m, Fintype (swarmV5FinalM3SSSet m2 m m'.1) :=
      fun m' => (swarmV5FinalM3_SSSet_finite m2 m m'.1).fintype
    let _ : ∀ m' : swarmV5FinalM3NearS m2 m, Fintype (swarmV5FinalM3SSSet m2 m'.1 m) :=
      fun m' => (swarmV5FinalM3_SSSet_finite m2 m'.1 m).fintype
    obtain ⟨e1, he1, _, he1_U⟩ := swarmV5Seal_finset_fold_min_pos (1 : ℝ)
      (fun q : Σ kb : swarmV5FinalM3NearU m2 m, swarmV5FinalM3SUSet m2 m kb.1.1 kb.1.2 =>
        min (δvSU m q.1.1.1 q.1.1.2 q.2) (δpSU m q.1.1.1 q.1.1.2 q.2))
      zero_lt_one (fun q => lt_min (hδvSU_pos _ _ _ _) (hδpSU_pos _ _ _ _))
    obtain ⟨e2, he2, he2_1, he2_S1⟩ := swarmV5Seal_finset_fold_min_pos e1
      (fun q : Σ m' : swarmV5FinalM3NearS m2 m, swarmV5FinalM3SSSet m2 m m'.1 =>
        min (δvSS m q.1.1 q.2) (δpSS m q.1.1 q.2))
      he1 (fun q => lt_min (hδvSS_pos _ _ _) (hδpSS_pos _ _ _))
    obtain ⟨e3, he3, he3_2, he3_S2⟩ := swarmV5Seal_finset_fold_min_pos e2
      (fun q : Σ m' : swarmV5FinalM3NearS m2 m, swarmV5FinalM3SSSet m2 m'.1 m =>
        min (δvSS q.1.1 m q.2) (δpSS q.1.1 m q.2))
      he2 (fun q => lt_min (hδvSS_pos _ _ _) (hδpSS_pos _ _ _))
    refine ⟨e3, he3, fun k b p => ?_, fun m' p => ?_, fun m' p => ?_⟩
    · have hm : (k, b) ∈ swarmV5FinalM3NearU m2 m := ⟨(m2.sym m).sphere.core p.1.1,
        (m2.sym m).sphere.range_core_subset ⟨p.1.1, rfl⟩, ⟨p.1.2, p.2.symm⟩⟩
      exact (he3_2.trans he2_1).trans (he1_U ⟨⟨(k, b), hm⟩, p⟩)
    · have hm : m' ∈ swarmV5FinalM3NearS m2 m := ⟨(m2.sym m).sphere.core p.1.1,
        (m2.sym m).sphere.range_core_subset ⟨p.1.1, rfl⟩,
        (m2.sym m').sphere.range_core_subset ⟨p.1.2, p.2.2.symm⟩⟩
      exact he3_2.trans (he2_S1 ⟨⟨m', hm⟩, p⟩)
    · have hm : m' ∈ swarmV5FinalM3NearS m2 m := ⟨(m2.sym m').sphere.core p.1.1,
        (m2.sym m).sphere.range_core_subset ⟨p.1.2, p.2.2.symm⟩,
        (m2.sym m').sphere.range_core_subset ⟨p.1.1, rfl⟩⟩
      exact he3_S2 ⟨⟨m', hm⟩, p⟩
  choose ε_req hεr_pos hεr_U hεr_S1 hεr_S2 using hεreq_ex
  -- 5. Instantiate `sd`, `plan`, and `caps`.
  obtain ⟨sd, hsd_ε, hsd_δp, hsd_US, hsd_SS, hsd_ρ⟩ :=
    swarmV5FinalM3_exists_stabData fb pre m2 ψ (fun k b => ⟨hψ_cd k b, hψ_inv k b⟩) hψ_outer
      ε_req ε_req hεr_pos hεr_pos δUS_req hδUSr_pos δSS_req hδSSr_pos
      (fun k b x => d_seg k b x / 3) (fun k b x => div_pos (hdseg_pos k b x) (by norm_num))
  obtain ⟨plan⟩ := swarmV5FinalM3_exists_global_arc_plan fb pre m2
    sd.ε_tol sd.δ_pole sd.ε_tol_pos sd.δ_pole_pos
  let caps := swarmV5FinalM3_piped_caps_family fb pre m2 plan sd.toCapDodge
  have hψ_SU' : ∀ m k b (p : swarmV5FinalM3SUSet m2 m k b) (y' : ClosedD2),
      dist y' p.1.2 < sd.δ_US m k b →
      ψ k b =ᶠ[𝓝 y'.1] id ∧ ψ k b y'.1 = y'.1 ∧ (ψ k b).symm y'.1 = y'.1 := fun m k b p y' hy =>
    hψ_SU k b m p y' (lt_of_lt_of_le hy ((hsd_US m k b).trans (hδUSr_su m k b)))
  exact ⟨{
    invSU := invSU, invSU_invol := hSU_inv, invSU_fpfree := hSU_fp
    invSU_sgn := fun m k b p => by rw [swarmV5FinalUDisc_discCoreMap]; exact hSU_sgn m k b p
    invSS := invSS, invSS_invol := hSS_inv, invSS_fpfree := hSS_fp, invSS_sgn := hSS_sgn
    ψ := ψ, ψ_cd := fun k b => ⟨hψ_cd k b, hψ_inv k b⟩, ψ_fix := hψ_outer
    ψ_fix_USeg_ev := hψ_USeg, sd := sd, ψ_fix_SU_ev := hψ_SU', plan := plan, caps := caps
    fill_SU := fun k₀ b₀ h k b p x₁ x₂ y₁' y₂' hf₁ hf₂ hx1 hx2 hu1 hu2 hy1 hy2 => by
      let m := h.1.1
      let hW := swarmV5FinalM3HitUToW' h
      let c₀ := (caps k₀ b₀).c_cap h
      let ctr₀ := (ψ k₀ b₀).symm h.1.2.1.1
      let ψD : C(ClosedD2, ClosedD2) :=
        ⟨fun z => ⟨ψ k b z.1, sd.toCapDodge.maps_closedD2 k b z⟩,
         ((ψ k b).continuous.comp continuous_subtype_val).subtype_mk _⟩
      have hδp_le : sd.δ_US m k b ≤ δpSU m k b p := (hsd_US m k b).trans (hδUSr_p m k b p)
      refine hupSU_spec m k b p (plan.vOff m hW) (plan.u_g m hW) ((caps k₀ b₀).flip_b h)
        (caps k₀ b₀).D_cap.core (caps k b).D_cap.core x₁ x₂ y₁' y₂'
        (c₀ • (x₁.1 - ctr₀)) (c₀ • (x₂.1 - ctr₀)) ψD hf₁ hf₂
        (lt_of_lt_of_le (lt_of_lt_of_le (plan.vOff_lt m hW) (min_le_left _ _))
          ((hsd_ε m).trans ((hεr_U m k b p).trans (min_le_left _ _))))
        (lt_of_lt_of_le (plan.u_g_close m hW)
          ((hsd_δp m).trans ((hεr_U m k b p).trans (min_le_right _ _))))
        (lt_of_lt_of_le hu1 hδp_le) (lt_of_lt_of_le hu2 hδp_le)
        (lt_of_lt_of_le hy1 hδp_le) (lt_of_lt_of_le hy2 hδp_le)
        (Subtype.ext (hψ_SU' m k b p y₁' hy1).2.1)
        (Subtype.ext (hψ_SU' m k b (invSU m k b p) y₂' hy2).2.1)
        (fun z => by
          rcases hψ_case k b z with hfix | hw
          · exact Or.inl (Subtype.ext hfix)
          · right; intro s; obtain ⟨_, hmem⟩ := hw s; exact hmem)
        (fun t => by
          rw [(caps k₀ b₀).core_inner h _ (swarmV5FinalM3_closedD2Seg_ball t.2.1 t.2.2 hx1 hx2).le]
          congr 3; change c₀ • ((1 - t.1) • x₁.1 + t.1 • x₂.1 - ctr₀) = _; module)
        (fun t => by
          refine (caps k b).core_outer _ fun h' => ?_
          have hfar := hdseg_le k b h' m p t
          have hcl := swarmV5FinalM3_closedD2Seg_dist t.2.1 t.2.2
            (lt_of_lt_of_le hy1 ((hsd_US m k b).trans (hδUSr_seg m k b h')))
            (lt_of_lt_of_le hy2 ((hsd_US m k b).trans (hδUSr_seg m k b h')))
          have hρ : (caps k b).ρ_exc h' < d_seg k b h'.1.2.1 / 3 :=
            ((caps k b).ρ_lt_max h').trans_le (hsd_ρ k b h'.1.2.1)
          have htri := dist_triangle (closedD2SegPath p.1.2 (invSU m k b p).1.2 t).1
            (closedD2Seg y₁' y₂' t.1 t.2.1 t.2.2).1 ((ψ k b).symm h'.1.2.1.1)
          change (caps k b).ρ_exc h' ≤ ‖(closedD2Seg y₁' y₂' t.1 t.2.1 t.2.2).1 - (ψ k b).symm h'.1.2.1.1‖
          rw [← dist_eq_norm]
          have hcl' : dist (closedD2SegPath p.1.2 (invSU m k b p).1.2 t).1
              (closedD2Seg y₁' y₂' t.1 t.2.1 t.2.2).1 < d_seg k b h'.1.2.1 / 3 := by
            rw [dist_comm]; exact hcl
          linarith [hdseg_pos k b h'.1.2.1])
    fill_SS := fun k₁ b₁ h₁ k₂ b₂ h₂ p x₁ x₂ y₁ y₂ hf₁ hf₂ hx1 hx2 hy1 hy2 hu1 hu2 hw1 hw2 => by
      let m₁ := h₁.1.1; let m₂ := h₂.1.1
      let hW₁ := swarmV5FinalM3HitUToW' h₁; let hW₂ := swarmV5FinalM3HitUToW' h₂
      let c₁ := (caps k₁ b₁).c_cap h₁; let c₂ := (caps k₂ b₂).c_cap h₂
      let ctr₁ := (ψ k₁ b₁).symm h₁.1.2.1.1; let ctr₂ := (ψ k₂ b₂).symm h₂.1.2.1.1
      have hδp_le : sd.δ_SS m₁ m₂ ≤ δpSS m₁ m₂ p := (hsd_SS m₁ m₂).trans (hδSSr_p m₁ m₂ p)
      refine hupSS_spec m₁ m₂ p (plan.vOff m₁ hW₁) (plan.vOff m₂ hW₂)
        (plan.u_g m₁ hW₁) (plan.u_g m₂ hW₂) ((caps k₁ b₁).flip_b h₁) ((caps k₂ b₂).flip_b h₂)
        (caps k₁ b₁).D_cap.core (caps k₂ b₂).D_cap.core x₁ x₂ y₁ y₂
        (c₁ • (x₁.1 - ctr₁)) (c₁ • (x₂.1 - ctr₁)) (c₂ • (y₁.1 - ctr₂)) (c₂ • (y₂.1 - ctr₂)) hf₁ hf₂
        (lt_of_lt_of_le (lt_of_lt_of_le (plan.vOff_lt m₁ hW₁) (min_le_left _ _))
          ((hsd_ε m₁).trans ((hεr_S1 m₁ m₂ p).trans (min_le_left _ _))))
        (lt_of_lt_of_le (lt_of_lt_of_le (plan.vOff_lt m₂ hW₂) (min_le_left _ _))
          ((hsd_ε m₂).trans ((hεr_S2 m₂ m₁ p).trans (min_le_left _ _))))
        (lt_of_lt_of_le (plan.u_g_close m₁ hW₁)
          ((hsd_δp m₁).trans ((hεr_S1 m₁ m₂ p).trans (min_le_right _ _))))
        (lt_of_lt_of_le (plan.u_g_close m₂ hW₂)
          ((hsd_δp m₂).trans ((hεr_S2 m₂ m₁ p).trans (min_le_right _ _))))
        (lt_of_lt_of_le hu1 hδp_le) (lt_of_lt_of_le hu2 hδp_le)
        (lt_of_lt_of_le hw1 hδp_le) (lt_of_lt_of_le hw2 hδp_le)
        (fun t => by
          rw [(caps k₁ b₁).core_inner h₁ _ (swarmV5FinalM3_closedD2Seg_ball t.2.1 t.2.2 hx1 hx2).le]
          congr 3; change c₁ • ((1 - t.1) • x₁.1 + t.1 • x₂.1 - ctr₁) = _; module)
        (fun t => by
          rw [(caps k₂ b₂).core_inner h₂ _ (swarmV5FinalM3_closedD2Seg_ball t.2.1 t.2.2 hy1 hy2).le]
          congr 3; change c₂ • ((1 - t.1) • y₁.1 + t.1 • y₂.1 - ctr₂) = _; module)
  }⟩

end DodgeAndTolerances

end Poincare4DModern.Core
