import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3Fill_01_PipedHitPartitionA14D

/-!
# AGY #73 — Frontier #2 Witness-Form M3.4 Part 02A: A1 Hit Finiteness & Per-Cap 2D Segment Dodging (`SwarmV5FinalM3Fill_02A_SegmentDodgeA14D`)

Provides the A1 closedness, fine-scale radius, local-chart transversality, hit-finiteness, and
per-cap 2D segment-dodging diffeomorphism (`swarmV5FinalM3Fill_exists_cap_dodge_A1`) foundations
for `SwarmV5FinalM3Fill_02_ParallelCopyStabilityA14D`.

All declarations depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

/-! ## Section 1: Closedness of `bodyObstacle_v4`, Fine-Scale Bounds & Hit Finiteness -/

section A1BasicStabilityHelpers

/-- Unified `CInfFramedDisc` over `K` for `fb.U.meridian{A,B}_tubed k`. -/
def swarmV5FinalM3FillUDiscK
    (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool) :
    CInfFramedDisc (preparedWeakenBoundary
      (if b then
        (fb.B.S3.pkg.lift k).model.toThickened.basisB
          ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm)
       else
        (fb.B.S3.pkg.lift k).model.toThickened.basisA
          ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle fb.B.S3.S)) := by
  cases b
  · exact fb.U.meridianA_tubed k
  · exact fb.U.meridianB_tubed k

lemma swarmV5FinalM3FillUDiscK_core (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool) :
    (swarmV5FinalM3FillUDiscK fb k b).core = swarmV5FinalUCore fb k b := by
  cases b <;> rfl

lemma swarmV5FinalM3FillUDiscK_map (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool) :
    discCoreMap4D (swarmV5FinalM3FillUDiscK fb k b) = swarmV5FinalM3FillUMap fb k b := by
  cases b <;> rfl

lemma swarmV5FinalM3Fill_U_small_fineFill
    (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool) :
    HasControlDiameter r (swarmW12FineFillRadius η_fill)
      (Set.range (swarmV5FinalM3FillUDiscK fb k b).framing) := by
  have hsub : Set.range (swarmV5FinalM3FillUDiscK fb k b).framing ⊆
      (fb.B.S3.pkg.lift k).model.toThickened.thickening ∪
        Set.range (fb.U.meridianA_tubed k).framing ∪ Set.range (fb.U.meridianB_tubed k).framing := by
    cases b
    · exact Set.subset_union_right.trans Set.subset_union_left
    · exact Set.subset_union_right
  exact hasControlDiameter_mono_radius
    (fun t => (chainControlRadius_le_self _ (by omega) t).trans
      (swarmV5FinalA1_stage4Piece_le_fineFill η_fill t))
    ((fb.U_small_fine k).mono hsub)

lemma swarmV5FinalM3Fill_isClosed_bodyObs
    (fb : SwarmV5FinalBase η_fill P A) :
    IsClosed fb.B.S3.pkg.bodyObstacle_v4 := by
  have hF_cl : IsClosed (stage3WhitneyObstacle P fb.B.S3.S.F') :=
    P.isClosed_K_union_bdy.union
      ((fb.B.hF_lf.subset fun i => (fb.B.S3.S.F' i).range_core_subset).isClosed_iUnion fun i =>
        (isCompact_range (fb.B.S3.S.F' i).core.continuous).isClosed)
  have _ : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have hhalf_cpt : IsCompact outerCollarClosedHalf :=
    (isClosed_le continuous_const
      ((continuous_subtype_val.comp continuous_fst).comp continuous_subtype_val).norm).isCompact
  have hCol_cl : IsClosed
      (⋃ m : fb.B.S3.S.κ, (fb.B.S3.S.outerCollar m).collarMap '' outerCollarClosedHalf) :=
    (fb.B.S3.S.outerCollar_lf.subset fun m => Set.image_subset_range _ _).isClosed_iUnion
      fun m => (hhalf_cpt.image (fb.B.S3.S.outerCollar m).isEmbedding.continuous).isClosed
  have hBP_cl : IsClosed (⋃ m : fb.B.S3.S.κ,
      (fb.B.S3.pkg.lift m).model.toThickened.thickening ∪
        Set.range (fb.B.S3.pkg.lift m).punctureCap.disc.framing) :=
    (fb.B.S3.pkg.CC.locally_finite.subset fb.B.S3.pkg.body_and_puncture_subset_imgBall).isClosed_iUnion
      fun m => ((fb.B.S3.pkg.lift m).model.toThickened.isCompact_thickening.union
        (isCompact_range (fb.B.S3.pkg.lift m).punctureCap.disc.framing.continuous)).isClosed
  exact (hF_cl.union hCol_cl).union hBP_cl

lemma swarmV5FinalM3Fill_sym_U_local_sign_ne
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l k : fb.B.S3.S.κ) (b : Bool)
    (u : SphereS2) (x : ClosedD2)
    (hEq : (m2.sym l).sphere.core u = swarmV5FinalUCore fb k b x) :
    manifoldTransverseSign4D P.orient
      (sphereLocalCoreMap4D (m2.sym l).sphere u) (swarmV5FinalM3FillUMap fb k b)
      (sphereLocalCoord4D u) x.1 ≠ 0 := by
  have hdx : (m2.sym l).sphere.core u = swarmV5FinalM3FillUMap fb k b x.1 := by
    rw [← swarmV5FinalM3FillUDiscK_map, discCoreMap4D_eq_core, swarmV5FinalM3FillUDiscK_core]
    exact hEq
  exact swarmV5FinalM3_sphere_reflect_to_local_sign_ne P.orient (m2.sym l).sphere u
    (swarmV5FinalM3FillUMap fb k b) x.1 hdx (m2.sym_transverse_U_caps l k b u x)

lemma swarmV5FinalM3Fill_U_sym_local_sign_ne
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l k : fb.B.S3.S.κ) (b : Bool)
    (x : ClosedD2) (u : SphereS2)
    (hEq : swarmV5FinalUCore fb k b x = (m2.sym l).sphere.core u) :
    manifoldTransverseSign4D P.orient
      (discCoreMap4D (swarmV5FinalM3FillUDiscK fb k b))
      (sphereLocalCoreMap4D (m2.sym l).sphere u) x.1 (sphereLocalCoord4D u) ≠ 0 := by
  have hlu : sphereLocalCoreMap4D (m2.sym l).sphere u (sphereLocalCoord4D u) =
      discCoreMap4D (swarmV5FinalM3FillUDiscK fb k b) x.1 := by
    unfold sphereLocalCoreMap4D
    rw [sphereLocalParam4D_sphereLocalCoord4D u,
      (m2.sym l).sphere.extMap_eq u ⟨0, mem_closedBall_self zero_le_one⟩,
      discCoreMap4D_eq_core, swarmV5FinalM3FillUDiscK_core]
    exact hEq.symm
  rw [manifoldTransverseSign4D_swap P.orient hlu, swarmV5FinalM3FillUDiscK_map]
  exact swarmV5FinalM3Fill_sym_U_local_sign_ne m2 l k b u x hEq.symm

lemma swarmV5FinalM3Fill_sym_sym_local_sign_ne
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l₁ l₂ : fb.B.S3.S.κ) (u₁ u₂ : SphereS2)
    (hne : (l₁, u₁) ≠ (l₂, u₂))
    (hEq : (m2.sym l₁).sphere.core u₁ = (m2.sym l₂).sphere.core u₂) :
    manifoldTransverseSign4D P.orient
      (sphereLocalCoreMap4D (m2.sym l₁).sphere u₁)
      (sphereLocalCoreMap4D (m2.sym l₂).sphere u₂)
      (sphereLocalCoord4D u₁) (sphereLocalCoord4D u₂) ≠ 0 :=
  swarmV5FinalM3_twoSphere_reflect_to_local_sign_ne P.orient (m2.sym l₁).sphere (m2.sym l₂).sphere
    u₁ u₂ hEq (m2.sym_transverse_sym l₁ l₂ u₁ u₂ hne)

def swarmV5FinalM3FillNearU
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l : fb.B.S3.S.κ) : Set (fb.B.S3.S.κ × Bool) :=
  {kb | (Set.range (m2.sym l).sphere.framing ∩ Set.range (swarmV5FinalUCore fb kb.1 kb.2)).Nonempty}

def swarmV5FinalM3FillNearS
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l : fb.B.S3.S.κ) : Set fb.B.S3.S.κ :=
  {l' | (Set.range (m2.sym l).sphere.framing ∩ Set.range (m2.sym l').sphere.framing).Nonempty}

lemma swarmV5FinalM3Fill_nearU_finite
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l : fb.B.S3.S.κ) :
    (swarmV5FinalM3FillNearU m2 l).Finite := by
  have hk := swarmV5FinalM3_locallyFinite_finite_inter_compact fb.U.transverse_lf
    (isCompact_range (m2.sym l).sphere.framing.continuous)
  refine (hk.prod (Set.finite_univ : (Set.univ : Set Bool).Finite)).subset ?_
  rintro ⟨k, b⟩ ⟨q, hqS, x, hqU⟩
  refine ⟨⟨q, hqS, ?_⟩, trivial⟩
  cases b
  · exact Or.inl (Or.inr ((fb.U.meridianA_tubed k).range_core_subset ⟨x, hqU⟩))
  · exact Or.inr ((fb.U.meridianB_tubed k).range_core_subset ⟨x, hqU⟩)

lemma swarmV5FinalM3Fill_nearS_finite
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l : fb.B.S3.S.κ) :
    (swarmV5FinalM3FillNearS m2 l).Finite :=
  swarmV5FinalM3_locallyFinite_finite_inter_compact (swarmV5FinalM3_A1_sym_lf m2)
    (isCompact_range (m2.sym l).sphere.framing.continuous)

lemma swarmV5FinalM3Fill_nearSymOfU_finite
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (k : fb.B.S3.S.κ) (b : Bool) :
    {l : fb.B.S3.S.κ | (k, b) ∈ swarmV5FinalM3FillNearU m2 l}.Finite :=
  (swarmV5FinalM3_locallyFinite_finite_inter_compact (swarmV5FinalM3_A1_sym_lf m2)
    (isCompact_range (swarmV5FinalUCore fb k b).continuous)).subset fun _ ⟨q, hqS, hqU⟩ =>
      ⟨q, hqU, hqS⟩

/-- Unpushed `sym(l) ∩ U(k, b)` hit set. -/
abbrev SwarmV5FinalM3SU0
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l k : fb.B.S3.S.κ) (b : Bool) :
    Set (SphereS2 × ClosedD2) :=
  {p | (m2.sym l).sphere.core p.1 = swarmV5FinalUCore fb k b p.2}

/-- Constant-offset pushed `sym(l)_v ∩ U(k, b)` hit set. -/
abbrev SwarmV5FinalM3SUv
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l k : fb.B.S3.S.κ) (b : Bool) (v : ClosedD2) :
    Set (SphereS2 × ClosedD2) :=
  {q | (m2.sym l).sphere.parallelPushoff v q.1 = swarmV5FinalUCore fb k b q.2}

/-- Unpushed off-diagonal `sym(l₁) ∩ sym(l₂)` hit set. -/
abbrev SwarmV5FinalM3SS0
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l₁ l₂ : fb.B.S3.S.κ) :
    Set (SphereS2 × SphereS2) :=
  {p | (l₁, p.1) ≠ (l₂, p.2) ∧ (m2.sym l₁).sphere.core p.1 = (m2.sym l₂).sphere.core p.2}

/-- Constant-offset pushed off-diagonal `sym(l₁)_{v₁} ∩ sym(l₂)_{v₂}` hit set. -/
abbrev SwarmV5FinalM3SSv
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l₁ l₂ : fb.B.S3.S.κ) (v₁ v₂ : ClosedD2) :
    Set (SphereS2 × SphereS2) :=
  {q | (l₁, v₁, q.1) ≠ (l₂, v₂, q.2) ∧
    (m2.sym l₁).sphere.parallelPushoff v₁ q.1 = (m2.sym l₂).sphere.parallelPushoff v₂ q.2}

lemma swarmV5FinalM3Fill_SU0_finite
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l k : fb.B.S3.S.κ) (b : Bool) :
    (SwarmV5FinalM3SU0 m2 l k b).Finite := by
  have hf := (swarmV5FinalM3_disc_sphere_constPushoff_stability P.orient
    (swarmV5FinalM3FillUDiscK fb k b) (m2.sym l).sphere
    (fun x u h => by
      rw [swarmV5FinalM3FillUDiscK_core] at h
      linarith [(swarmV5FinalM3_A1_sym_hit_U_avoid_pole_and_outer m2 h.symm).2])
    (fun x u h => by
      rw [swarmV5FinalM3FillUDiscK_core] at h
      exact swarmV5FinalM3Fill_U_sym_local_sign_ne m2 l k b x u h)
    zero_lt_one).1
  refine (hf.image Prod.swap).subset ?_
  rintro ⟨u, x⟩ h
  refine ⟨(x, u), ?_, rfl⟩
  change (swarmV5FinalM3FillUDiscK fb k b).core x = (m2.sym l).sphere.core u
  rw [swarmV5FinalM3FillUDiscK_core]; exact h.symm

lemma swarmV5FinalM3Fill_SS0_finite
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l₁ l₂ : fb.B.S3.S.κ) :
    (SwarmV5FinalM3SS0 m2 l₁ l₂).Finite := by
  by_cases hll : l₁ = l₂
  · subst hll
    exact (swarmW10_twoSphere_constPushoff_stability_same P.orient (m2.sym l₁).sphere
      (fun u₁ u₂ hne => swarmV5FinalM3Fill_sym_sym_local_sign_ne m2 l₁ l₁ u₁ u₂
        (fun h => hne (congrArg Prod.snd h)))
      zero_lt_one).1.subset fun p hp => ⟨fun h => hp.1 (by rw [h]), hp.2⟩
  · exact (swarmW10_twoSphere_constPushoff_stability_ne P.orient (m2.sym l₁).sphere (m2.sym l₂).sphere
      (fun u₁ u₂ => swarmV5FinalM3Fill_sym_sym_local_sign_ne m2 l₁ l₂ u₁ u₂
        (fun h => hll (congrArg Prod.fst h)))
      zero_lt_one).1.subset fun p hp => hp.2

end A1BasicStabilityHelpers

/-! ## Section 2: Per-Cap 2D Segment-Dodging Construction on Amendment A1 -/

section PerCapSegmentDodgingA1

/-- Output of the per-cap 2D segment-dodging diffeomorphism for cap `(k, b)`. -/
structure SwarmV5FinalM3FillCapDodge_A1
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre)
    (invU0 : ∀ l k b, SwarmV5FinalM3SU0 m2 l k b → SwarmV5FinalM3SU0 m2 l k b)
    (k : fb.B.S3.S.κ) (b : Bool) where
  ψ : Euc 2 ≃ₜ Euc 2
  ψ_cd : ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ ψ.symm
  ψ_fix_outer : ∀ u : Euc 2, (1 / 2 : ℝ) ≤ ‖u‖ → ψ u = u ∧ ψ.symm u = u
  W_dodge : Set ClosedD2
  W_dodge_avoid_obs : Disjoint (swarmV5FinalUCore fb k b '' W_dodge) fb.B.S3.pkg.bodyObstacle_v4
  ψ_chord_case : ∀ z : ClosedD2,
    swarmV5FinalM3FillDiffeoOnD2 ψ ψ_fix_outer z = z ∨
      ∀ s : Set.Icc (0 : ℝ) 1,
        closedD2SegPath z (swarmV5FinalM3FillDiffeoOnD2 ψ ψ_fix_outer z) s ∈ W_dodge
  ρ_cap_max : ClosedD2 → ℝ
  ρ_cap_max_pos : ∀ x, 0 < ρ_cap_max x
  δ_end : ℝ
  δ_end_pos : 0 < δ_end
  d_seg : ℝ
  d_seg_pos : 0 < d_seg
  UU_fix_ev : ∀ z ∈ swarmV5FinalUSegSet fb k b,
    ψ =ᶠ[𝓝 z.1] id ∧ ψ z.1 = z.1 ∧ ψ.symm z.1 = z.1 ∧
      ∀ h : swarmV5FinalM3FillHitsOnU_A1 m2 k b, ρ_cap_max h.1.2.1 ≤ ‖z.1 - ψ.symm h.1.2.1.1‖
  US_end_fix_ev : ∀ l (p : SwarmV5FinalM3SU0 m2 l k b) (y : ClosedD2),
    dist y p.1.2 < δ_end →
    ‖y.1‖ < 1 / 2 ∧ ψ =ᶠ[𝓝 y.1] id ∧ ψ y.1 = y.1 ∧ ψ.symm y.1 = y.1 ∧
      ∀ h : swarmV5FinalM3FillHitsOnU_A1 m2 k b, ρ_cap_max h.1.2.1 ≤ ‖y.1 - ψ.symm h.1.2.1.1‖
  US_seg_clear : ∀ l (p : SwarmV5FinalM3SU0 m2 l k b) (y₁' y₂' : ClosedD2),
    dist y₁' p.1.2 < d_seg / 4 → dist y₂' (invU0 l k b p).1.2 < d_seg / 4 →
    ∀ (t : Set.Icc (0 : ℝ) 1) (h : swarmV5FinalM3FillHitsOnU_A1 m2 k b),
      ρ_cap_max h.1.2.1 ≤ ‖(closedD2SegPath y₁' y₂' t).1 - ψ.symm h.1.2.1.1‖

set_option maxHeartbeats 600000 in
/-- Construct the 2D segment-dodging diffeomorphism `ψ` and avoidance margins for a single cap
`(k, b)` against all unpushed `sym(l) ∩ U(k, b)` pairing segments and `swarmV5FinalUSegSet`. -/
theorem swarmV5FinalM3Fill_exists_cap_dodge_A1
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre)
    (invU0 : ∀ l k b, SwarmV5FinalM3SU0 m2 l k b → SwarmV5FinalM3SU0 m2 l k b)
    (k : fb.B.S3.S.κ) (b : Bool) :
    Nonempty (SwarmV5FinalM3FillCapDodge_A1 fb pre m2 invU0 k b) := by
  classical
  let H := swarmV5FinalM3FillHitsOnU_A1 m2 k b
  let _ : Fintype H := (swarmV5FinalM3_A1_hits_on_U_finite m2 k b).fintype
  let m : ℕ := Fintype.card H
  let eH : Fin m ≃ H := (Fintype.equivFin H).symm
  let X : Fin m → Euc 2 := fun i => (eH i).1.2.1.1
  have hX_lt_half : ∀ i, ‖X i‖ < 1 / 2 := fun i => m2.cap_whitney_hit_lt_half _ _ _ _ _ (eH i).2
  have hX_inj : Function.Injective X := fun i j hij => by
    apply eH.injective; apply Subtype.ext
    have hx : (eH i).1.2.1 = (eH j).1.2.1 := Subtype.ext hij
    have hly : ((eH i).1.1, (eH i).1.2.2) = ((eH j).1.1, (eH j).1.2.2) := by
      by_contra hne
      exact m2.cap_avoid_W'_dp k b (eH i).1.2.1 (eH i).1.1 (eH j).1.1
        (eH i).1.2.2 (eH j).1.2.2 hne ((eH i).2.symm.trans (hx ▸ (eH j).2)) (eH i).2
    exact Prod.ext (Prod.mk.inj hly).1 (Prod.ext hx (Prod.mk.inj hly).2)
  let Lset := {l : fb.B.S3.S.κ | (k, b) ∈ swarmV5FinalM3FillNearU m2 l}
  let _ : Fintype Lset := (swarmV5FinalM3Fill_nearSymOfU_finite m2 k b).fintype
  let _ : ∀ l : Lset, Fintype (SwarmV5FinalM3SU0 m2 l.1 k b) := fun l =>
    (swarmV5FinalM3Fill_SU0_finite m2 l.1 k b).fintype
  let AllP := Σ l : Lset, SwarmV5FinalM3SU0 m2 l.1 k b
  let N : ℕ := Fintype.card AllP
  let eP : Fin N ≃ AllP := (Fintype.equivFin AllP).symm
  have hmemL : ∀ l (p : SwarmV5FinalM3SU0 m2 l k b), l ∈ Lset := fun l p =>
    ⟨(m2.sym l).sphere.core p.1.1, (m2.sym l).sphere.range_core_subset ⟨p.1.1, rfl⟩,
      ⟨p.1.2, p.2.symm⟩⟩
  let segs : Fin N → Euc 2 × Euc 2 := fun j =>
    let q := eP j; (q.2.1.2.1, (invU0 q.1.1 k b q.2).1.2.1)
  let U_seg_euc : Set (Euc 2) := Subtype.val '' swarmV5FinalUSegSet fb k b
  have hUseg_cl : IsClosed U_seg_euc :=
    ((swarmV5FinalM3_isCompact_USegSet fb k b).image continuous_subtype_val).isClosed
  have hObs_cl : IsClosed fb.B.S3.pkg.bodyObstacle_v4 := swarmV5FinalM3Fill_isClosed_bodyObs fb
  have hUobs_open : IsOpen (swarmV5FinalUCore fb k b ⁻¹' fb.B.S3.pkg.bodyObstacle_v4ᶜ) :=
    hObs_cl.isOpen_compl.preimage (swarmV5FinalUCore fb k b).continuous
  have hρ_ex : ∀ i : Fin m, ∃ ρ : ℝ, 0 < ρ ∧
      Metric.closedBall (X i) ρ ⊆ Metric.ball (0 : Euc 2) (1 / 2) ∧
      Disjoint (Metric.closedBall (X i) ρ) U_seg_euc ∧
      (∀ z : ClosedD2, z.1 ∈ Metric.closedBall (X i) ρ →
        swarmV5FinalUCore fb k b z ∉ fb.B.S3.pkg.bodyObstacle_v4) ∧
      (∀ j : Fin m, j ≠ i → ρ < dist (X i) (X j) / 3) ∧
      (∀ q : AllP, ρ < dist (X i) q.2.1.2.1 / 2) := fun i => by
    have hnot_seg : X i ∉ U_seg_euc := by
      rintro ⟨z, hz, hzx⟩
      exact m2.W'_avoid_U_segs k (eH i).1.1 b (eH i).1.2.1
        ((Subtype.ext hzx : z = (eH i).1.2.1) ▸ hz) ⟨(eH i).1.2.2, (eH i).2.symm⟩
    obtain ⟨r_seg, hr_seg_pos, hr_seg_sub⟩ :=
      Metric.isOpen_iff.mp hUseg_cl.isOpen_compl (X i) hnot_seg
    obtain ⟨r_obs, hr_obs_pos, hr_obs_sub⟩ :=
      Metric.isOpen_iff.mp hUobs_open (eH i).1.2.1
        (swarmV5FinalM3_A1_hit_avoid_bodyObs m2 (eH i).2)
    let r0 : ℝ := min ((1 / 2 - ‖X i‖) / 2) (min (r_seg / 2) (r_obs / 2))
    have hr0_pos : 0 < r0 :=
      lt_min (by linarith [hX_lt_half i]) (lt_min (half_pos hr_seg_pos) (half_pos hr_obs_pos))
    let f_m : Fin m → ℝ := fun j => if j = i then r0 else dist (X i) (X j) / 4
    let r1 := Finset.univ.fold min r0 f_m
    have hr1 := swarmV5FinalM3Fill_finset_fold_min_pos Finset.univ r0 f_m hr0_pos fun j _ => by
      dsimp only [f_m]; split_ifs with h
      · exact hr0_pos
      · exact div_pos (dist_pos.mpr fun he => h (hX_inj he).symm) (by norm_num)
    let f_p : AllP → ℝ := fun q => dist (X i) q.2.1.2.1 / 3
    let r2 := Finset.univ.fold min r1 f_p
    have hr2 := swarmV5FinalM3Fill_finset_fold_min_pos Finset.univ r1 f_p hr1.1 fun q _ =>
      div_pos (dist_pos.mpr fun he =>
        swarmV5FinalM3_A1_cap_avoid_sym_W'_inter m2 k (eH i).1.1 q.1.1 b (eH i).1.2.1
          (eH i).1.2.2 q.2.1.1 (eH i).2
          ((congrArg (swarmV5FinalUCore fb k b) (Subtype.ext he)).trans q.2.2.symm))
        (by norm_num)
    have hr2_le0 : r2 ≤ r0 := hr2.2.1.trans hr1.2.1
    refine ⟨r2, hr2.1, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu; rw [mem_ball_zero_iff]
      have hd : ‖u - X i‖ ≤ r2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
      have htri : ‖u‖ ≤ ‖X i‖ + ‖u - X i‖ := by simpa using norm_add_le (X i) (u - X i)
      linarith [hr2_le0.trans (min_le_left _ _), hX_lt_half i]
    · rw [Set.disjoint_left]; intro u hu
      exact hr_seg_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hu)
        (lt_of_le_of_lt (hr2_le0.trans ((min_le_right _ _).trans (min_le_left _ _)))
          (half_lt_self hr_seg_pos))))
    · intro z hz
      exact hr_obs_sub (Metric.mem_ball.mpr (lt_of_le_of_lt
        (show dist z (eH i).1.2.1 ≤ r2 from Metric.mem_closedBall.mp hz)
        (lt_of_le_of_lt (hr2_le0.trans ((min_le_right _ _).trans (min_le_right _ _)))
          (half_lt_self hr_obs_pos))))
    · intro j hji
      have hle : r2 ≤ f_m j := hr2.2.1.trans (hr1.2.2 j (Finset.mem_univ j))
      simp only [f_m, hji, ↓reduceIte] at hle
      have hpos : 0 < dist (X i) (X j) := dist_pos.mpr fun he => hji (hX_inj he).symm
      linarith
    · intro q
      have hle : r2 ≤ dist (X i) q.2.1.2.1 / 3 := hr2.2.2 q (Finset.mem_univ q)
      have hpos : 0 < dist (X i) q.2.1.2.1 := dist_pos.mpr fun he =>
        swarmV5FinalM3_A1_cap_avoid_sym_W'_inter m2 k (eH i).1.1 q.1.1 b (eH i).1.2.1
          (eH i).1.2.2 q.2.1.1 (eH i).2
          ((congrArg (swarmV5FinalUCore fb k b) (Subtype.ext he)).trans q.2.2.symm)
      linarith
  choose ρ_d hρd_pos hρd_half hρd_seg hρd_obs hρd_pw_lt hρd_end_lt using hρ_ex
  have hρd_pw : Pairwise fun i j => Disjoint (Metric.ball (X i) (ρ_d i)) (Metric.ball (X j) (ρ_d j)) := by
    intro i j hij; rw [Set.disjoint_left]; intro u hi hj
    have d1 : dist u (X i) < ρ_d i := Metric.mem_ball.mp hi
    have d2 : dist u (X j) < ρ_d j := Metric.mem_ball.mp hj
    have s1 : ρ_d i < dist (X i) (X j) / 3 := hρd_pw_lt i j hij.symm
    have s2 : ρ_d j < dist (X i) (X j) / 3 := by
      rw [dist_comm]; exact hρd_pw_lt j i hij
    have htri : dist (X i) (X j) ≤ dist u (X i) + dist u (X j) := by
      rw [dist_comm u (X i)]; exact dist_triangle (X i) u (X j)
    linarith [hρd_pos i, hρd_pos j]
  obtain ⟨ψ, hψ_cd, hψinv_cd, hψ_out, hψ_in, hψ_ctr⟩ :=
    swarmV5FinalM3_exists_dodge_diffeo X ρ_d hρd_pos hρd_pw segs
  have hψ_fix_outer : ∀ u : Euc 2, (1 / 2 : ℝ) ≤ ‖u‖ → ψ u = u ∧ ψ.symm u = u := fun u hu =>
    hψ_out u fun i => by
      by_contra hlt; push Not at hlt
      have hb := hρd_half i (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt.le))
      rw [mem_ball_zero_iff] at hb; linarith
  let O_fix : Set (Euc 2) := (⋃ i : Fin m, Metric.closedBall (X i) (ρ_d i))ᶜ
  have hOfix_open : IsOpen O_fix :=
    (isClosed_iUnion_of_finite fun i => Metric.isClosed_closedBall).isOpen_compl
  have hOfix_id : ∀ u ∈ O_fix, ψ =ᶠ[𝓝 u] id ∧ ψ u = u ∧ ψ.symm u = u := fun u hu => by
    have hall : ∀ v ∈ O_fix, ψ v = v ∧ ψ.symm v = v := fun v hv => hψ_out v fun i => by
      by_contra hlt; push Not at hlt
      exact hv (Set.mem_iUnion.mpr ⟨i, Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt.le)⟩)
    exact ⟨Filter.eventually_of_mem (hOfix_open.mem_nhds hu) fun v hv => (hall v hv).1, hall u hu⟩
  let segSet : AllP → Set (Euc 2) := fun q =>
    Set.range fun t : Set.Icc (0 : ℝ) 1 => (closedD2SegPath q.2.1.2 (invU0 q.1.1 k b q.2).1.2 t).1
  have hseg_cl : ∀ q : AllP, IsClosed (segSet q) := fun q =>
    (isCompact_range (continuous_subtype_val.comp (closedD2SegPath _ _).continuous)).isClosed
  have hseg_ne : ∀ q : AllP, (segSet q).Nonempty := fun q =>
    ⟨_, ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, rfl⟩⟩
  have hd_seg_pt : ∀ ip : Fin m × AllP, 0 < Metric.infDist (ψ.symm (X ip.1)) (segSet ip.2) := by
    rintro ⟨i, q⟩
    refine ((hseg_cl q).notMem_iff_infDist_pos (hseg_ne q)).mp ?_
    rintro ⟨t, ht⟩
    have hav := (hψ_ctr i).2 (eP.symm q) t.1
    dsimp only [segs] at hav
    rw [eP.apply_symm_apply] at hav
    exact hav (by simpa [closedD2SegPath, closedD2Seg] using ht.symm)
  let d_seg : ℝ := Finset.univ.fold min 1 fun ip : Fin m × AllP =>
    Metric.infDist (ψ.symm (X ip.1)) (segSet ip.2)
  have hd_seg := swarmV5FinalM3Fill_finset_fold_min_pos Finset.univ 1 _ zero_lt_one
    fun ip _ => hd_seg_pt ip
  let δ_e1 : ℝ := Finset.univ.fold min 1 fun q : AllP => (1 / 2 - ‖q.2.1.2.1‖) / 2
  have hδe1 := swarmV5FinalM3Fill_finset_fold_min_pos Finset.univ 1
    (fun q : AllP => (1 / 2 - ‖q.2.1.2.1‖) / 2) zero_lt_one fun q _ => by
    linarith [(swarmV5FinalM3_A1_sym_hit_U_avoid_pole_and_outer m2 q.2.2).2]
  let δ_end : ℝ := Finset.univ.fold min δ_e1 fun ip : Fin m × AllP =>
    (dist (X ip.1) ip.2.2.1.2.1 - ρ_d ip.1) / 2
  have hδend := swarmV5FinalM3Fill_finset_fold_min_pos Finset.univ δ_e1
    (fun ip : Fin m × AllP => (dist (X ip.1) ip.2.2.1.2.1 - ρ_d ip.1) / 2) hδe1.1 fun ip _ => by
    have := hρd_end_lt ip.1 ip.2; linarith [hρd_pos ip.1]
  let ρ_cap_max : ClosedD2 → ℝ := fun x =>
    if h : ∃ i : Fin m, X i = x.1 then min (ρ_d h.choose / 2) (d_seg / 2) else 1
  have hρcap_pos : ∀ x, 0 < ρ_cap_max x := fun x => by
    dsimp only [ρ_cap_max]; split_ifs with h
    · exact lt_min (half_pos (hρd_pos h.choose)) (half_pos hd_seg.1)
    · exact zero_lt_one
  have hρcap_at : ∀ i : Fin m, ρ_cap_max (eH i).1.2.1 = min (ρ_d i / 2) (d_seg / 2) := fun i => by
    have hex : ∃ j : Fin m, X j = (eH i).1.2.1.1 := ⟨i, rfl⟩
    simp only [ρ_cap_max, hex, ↓reduceDIte]
    rw [hX_inj hex.choose_spec]
  have hOfix_far : ∀ u ∈ O_fix, ∀ h : H, ρ_cap_max h.1.2.1 ≤ ‖u - ψ.symm h.1.2.1.1‖ := fun u hu h => by
    set i := eH.symm h
    have heq : (eH i).1.2.1 = h.1.2.1 := by simp [i]
    rw [← heq, hρcap_at i]
    change min (ρ_d i / 2) (d_seg / 2) ≤ ‖u - ψ.symm (X i)‖
    have hout : ρ_d i < ‖u - X i‖ := by
      by_contra hle; push Not at hle
      exact hu (Set.mem_iUnion.mpr ⟨i, Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hle)⟩)
    have hctr : ‖ψ.symm (X i) - X i‖ < ρ_d i / 4 := by
      simpa [Metric.mem_ball, dist_eq_norm] using (hψ_ctr i).1
    have htri : ‖u - X i‖ ≤ ‖u - ψ.symm (X i)‖ + ‖ψ.symm (X i) - X i‖ := by
      have : u - X i = (u - ψ.symm (X i)) + (ψ.symm (X i) - X i) := by module
      rw [this]; exact norm_add_le _ _
    exact (min_le_left _ _).trans (by linarith [hρd_pos i])
  let W_dodge : Set ClosedD2 := ⋃ i : Fin m, {z : ClosedD2 | z.1 ∈ Metric.closedBall (X i) (ρ_d i)}
  refine ⟨{
    ψ := ψ, ψ_cd := ⟨hψ_cd, hψinv_cd⟩, ψ_fix_outer := hψ_fix_outer,
    W_dodge := W_dodge,
    W_dodge_avoid_obs := Set.disjoint_left.mpr (by
      rintro _ ⟨z, hz, rfl⟩ hobs
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      exact hρd_obs i z hi hobs),
    ψ_chord_case := fun z => by
      by_cases hall : ∀ i : Fin m, ρ_d i ≤ ‖z.1 - X i‖
      · left; exact Subtype.ext (hψ_out z.1 hall).1
      · right; push Not at hall; obtain ⟨i, hi⟩ := hall
        have hz_in : z.1 ∈ Metric.ball (X i) (ρ_d i) := by rwa [Metric.mem_ball, dist_eq_norm]
        have hψz_in : ψ z.1 ∈ Metric.ball (X i) (ρ_d i) := (hψ_in i z.1 hz_in).1
        intro s
        refine Set.mem_iUnion.mpr ⟨i, Metric.ball_subset_closedBall ?_⟩
        exact (convex_ball (X i) (ρ_d i)) hz_in hψz_in (sub_nonneg.mpr s.2.2) s.2.1 (sub_add_cancel _ _)
    ρ_cap_max := ρ_cap_max, ρ_cap_max_pos := hρcap_pos,
    δ_end := δ_end, δ_end_pos := hδend.1,
    d_seg := d_seg, d_seg_pos := hd_seg.1,
    UU_fix_ev := fun z hz => by
      have hO : z.1 ∈ O_fix := by
        intro hm; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm
        exact Set.disjoint_left.mp (hρd_seg i) hi ⟨z, hz, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hOfix_id z.1 hO
      exact ⟨h1, h2, h3, hOfix_far z.1 hO⟩,
    US_end_fix_ev := fun l p y hy => by
      let q : AllP := ⟨⟨l, hmemL l p⟩, p⟩
      have hlt_h : ‖y.1‖ < 1 / 2 := by
        have h1 : δ_end ≤ (1 / 2 - ‖p.1.2.1‖) / 2 :=
          hδend.2.1.trans (hδe1.2.2 q (Finset.mem_univ q))
        have h2 : ‖y.1 - p.1.2.1‖ < δ_end := by simpa [Subtype.dist_eq, dist_eq_norm] using hy
        have h3 : ‖y.1‖ ≤ ‖p.1.2.1‖ + ‖y.1 - p.1.2.1‖ := by
          simpa using norm_add_le p.1.2.1 (y.1 - p.1.2.1)
        linarith [(swarmV5FinalM3_A1_sym_hit_U_avoid_pole_and_outer m2 p.2).2]
      have hO : y.1 ∈ O_fix := by
        intro hm; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm
        have hdy : dist y.1 (X i) ≤ ρ_d i := Metric.mem_closedBall.mp hi
        have h1 : δ_end ≤ (dist (X i) p.1.2.1 - ρ_d i) / 2 :=
          hδend.2.2 (i, q) (Finset.mem_univ _)
        have htri := dist_triangle (X i) y.1 p.1.2.1
        rw [dist_comm (X i) y.1] at htri
        have hhy : dist y.1 p.1.2.1 < δ_end := hy
        have := hρd_end_lt i q
        linarith [hρd_pos i]
      obtain ⟨h1, h2, h3⟩ := hOfix_id y.1 hO
      exact ⟨hlt_h, h1, h2, h3, hOfix_far y.1 hO⟩,
    US_seg_clear := fun l p y₁' y₂' hy₁ hy₂ t h => by
      let q : AllP := ⟨⟨l, hmemL l p⟩, p⟩
      set i := eH.symm h
      have heq : (eH i).1.2.1 = h.1.2.1 := by simp [i]
      rw [← heq, hρcap_at i]
      change min (ρ_d i / 2) (d_seg / 2) ≤ ‖(closedD2SegPath y₁' y₂' t).1 - ψ.symm (X i)‖
      rw [← dist_eq_norm]
      have hds : d_seg ≤ dist (ψ.symm (X i))
          (closedD2SegPath p.1.2 (invU0 l k b p).1.2 t).1 :=
        (hd_seg.2.2 (i, q) (Finset.mem_univ _)).trans
          (Metric.infDist_le_dist_of_mem ⟨t, rfl⟩)
      have hmove : dist (closedD2SegPath y₁' y₂' t).1
          (closedD2SegPath p.1.2 (invU0 l k b p).1.2 t).1 < d_seg / 4 := by
        change ‖((1 - t.1) • y₁'.1 + t.1 • y₂'.1) -
            ((1 - t.1) • p.1.2.1 + t.1 • (invU0 l k b p).1.2.1)‖ < d_seg / 4
        have hrw : ((1 - t.1) • y₁'.1 + t.1 • y₂'.1) -
            ((1 - t.1) • p.1.2.1 + t.1 • (invU0 l k b p).1.2.1) =
            (1 - t.1) • (y₁'.1 - p.1.2.1) + t.1 • (y₂'.1 - (invU0 l k b p).1.2.1) := by module
        rw [hrw]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
          Real.norm_of_nonneg t.2.1]
        have h1 : ‖y₁'.1 - p.1.2.1‖ < d_seg / 4 := by simpa [Subtype.dist_eq, dist_eq_norm] using hy₁
        have h2 : ‖y₂'.1 - (invU0 l k b p).1.2.1‖ < d_seg / 4 := by
          simpa [Subtype.dist_eq, dist_eq_norm] using hy₂
        by_cases ht0 : t.1 = 0
        · rw [ht0]; linarith
        · have : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
          nlinarith [sub_nonneg.mpr t.2.2]
      have htri : dist (ψ.symm (X i)) (closedD2SegPath p.1.2 (invU0 l k b p).1.2 t).1 ≤
          dist (closedD2SegPath y₁' y₂' t).1 (ψ.symm (X i)) +
            dist (closedD2SegPath y₁' y₂' t).1 (closedD2SegPath p.1.2 (invU0 l k b p).1.2 t).1 := by
        rw [dist_comm (closedD2SegPath y₁' y₂' t).1 (ψ.symm (X i))]
        exact dist_triangle _ _ _
      exact (min_le_right _ _).trans (by linarith [hd_seg.1]) }⟩

end PerCapSegmentDodgingA1

#print axioms swarmV5FinalM3Fill_isClosed_bodyObs
#print axioms swarmV5FinalM3Fill_exists_cap_dodge_A1

end Poincare4DModern.Core
