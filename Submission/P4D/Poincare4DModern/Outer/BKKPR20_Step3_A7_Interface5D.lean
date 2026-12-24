import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_PreparedGeometryResidual5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# W2-A7 Interface: Step 3 Finger-Move Geometric Dual Producer (`Step3FingerMoveProducer_A7`)

This module isolates the N4 / finger-move geometric-dual component of
`Step3PreparedProducerResidual5D` (BKKPR Ch. 20 Step 3, pp. 285–287; Freedman–Quinn §7.7):
- `Step3GeometricDualPackage_A7`: locally finite framed immersed geometric duals for the
  combined belt and attaching 2-spheres `(A'.belt, A'.att)`, with locally finite sphere and
  dual framings;
- `Step3FingerMoveProducer_A7`: the exact A7 acceptance Prop producing updated Step 2 data
  `A' : BKKPR20Step2Data5D hU S.Wctrl orient` together with a `Step3GeometricDualPackage_A7`;
- `Step3OuterCollarAvoidingDuals_A7` and `step3_prepared_producer_of_a7`: clean compiled
  reduction showing that `Step3PreparedProducerResidual5D` follows immediately from
  `Step3FingerMoveProducer_A7` together with S3's remaining components (thick Whitney outer
  collars avoiding the dual cores, and the prepared neck witness).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContinuousMap ContDiff Manifold BigOperators

/-- Framed immersed geometric duals for the belt and attaching 2-spheres of a Step 2 package,
with locally finite sphere and dual framings. -/
structure Step3GeometricDualPackage_A7
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ι κ : Type}
    (belt : ι → AnnularCInfFramedSphere M ∅)
    (att : κ → AnnularCInfFramedSphere M ∅) where
  dual : ι ⊕ κ → AnnularCInfFramedSphere M ∅
  s_dual : ι ⊕ κ → SphereS2
  pole : ι ⊕ κ → SphereS2
  hit : ∀ i, (SmoothOuterCollarSystem.sph belt att i).core (s_dual i) = (dual i).core (pole i)
  hit_out_sph : ∀ i, (SmoothOuterCollarSystem.sph belt att i).core (s_dual i) ∉
    ⋃ j ∈ ({j : ι ⊕ κ | j ≠ i} : Set (ι ⊕ κ)),
      Set.range (SmoothOuterCollarSystem.sph belt att j).core
  unique_hit_sph : ∀ (i : ι ⊕ κ) (x : SphereS2),
    (dual i).core x ∈ (⋃ j, Set.range (SmoothOuterCollarSystem.sph belt att j).core) →
      x = pole i
  transverse : ∀ i : ι ⊕ κ, IsManifoldTransverseAt 4
    (fun u : Euc 2 => (SmoothOuterCollarSystem.sph belt att i).extMap
      (sphereReflectTo (s_dual i) (sphereS2HemispherePlus u), 0))
    (fun v : Euc 2 => (dual i).extMap
      (sphereReflectTo (pole i) (sphereS2HemispherePlus v), 0)) 0 0
  sph_framing_lf : LocallyFinite (fun i => Set.range (SmoothOuterCollarSystem.sph belt att i).framing)
  dual_framing_lf : LocallyFinite (fun i => Set.range (dual i).framing)

/-- **W2-A7 Target (`Step3FingerMoveProducer_A7`)**:
Given Step 2 data `A` on the regular middle level `M_mid`, produces updated Step 2 data `A'`
(via global, locally finite, controlled finger moves) together with a locally finite family of
framed immersed geometric duals `Step3GeometricDualPackage_A7 A'.belt A'.att`. -/
def Step3FingerMoveProducer_A7 : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ_in : ControlRadius} (S : BoundedSpreadPure23Data5D hU D eU δ_in)
    (_pkg : BoundedSpreadCobordismPackage5D S)
    (_hδ_small : ∀ t : HalfLine, δ_in t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (_hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
        δ_in (S.Wctrl.r (cappedBottom U (L₀ (t, x))))),
    let M_mid := BKKPR20MiddleLevel5D S
    letI : ChartedSpace Euc4 M_mid :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
      (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
    ∀ (orient : SmoothOrientation4D M_mid) (A : BKKPR20Step2Data5D hU S.Wctrl orient),
    ∃ A' : BKKPR20Step2Data5D hU S.Wctrl orient,
      Nonempty (Step3GeometricDualPackage_A7 A'.belt A'.att)

/-- Remaining collar component over a given `Step3GeometricDualPackage_A7`:
thick Whitney outer collars covering all excess intersections for a prescribed diagonal `p`,
carried by locally finite compact sets and disjoint in closure from all dual cores. -/
structure Step3OuterCollarAvoidingDuals_A7
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ι κ : Type}
    {belt : ι → AnnularCInfFramedSphere M ∅}
    {att : κ → AnnularCInfFramedSphere M ∅}
    (perm : ι ≃ κ) (p : ι → M)
    (G : Step3GeometricDualPackage_A7 belt att) where
  χ : Type
  pairX : χ → ι
  pairY : χ → κ
  C : SmoothOuterCollarSystem (fun _ : M => (0 : HalfLine))
    (ControlRadius.const 1 (by norm_num)) ι κ χ belt att perm p pairX pairY
  K_coll : χ → Set M
  K_coll_compact : ∀ k, IsCompact (K_coll k)
  K_coll_lf : LocallyFinite K_coll
  coll_sub_K : ∀ k, C.φ k '' whitneyModelOuterThickOpen ⊆ K_coll k
  coll_disj_dual : ∀ k i,
    Disjoint (closure (C.φ k '' whitneyModelOuterThickOpen)) (Set.range (G.dual i).core)

lemma Step3GeometricDualPackage_A7.isCompact_sph_framing
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ι κ : Type}
    {belt : ι → AnnularCInfFramedSphere M ∅}
    {att : κ → AnnularCInfFramedSphere M ∅}
    (_G : Step3GeometricDualPackage_A7 belt att) (i : ι ⊕ κ) :
    IsCompact (Set.range (SmoothOuterCollarSystem.sph belt att i).framing) := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact isCompact_range (SmoothOuterCollarSystem.sph belt att i).framing.continuous

lemma Step3GeometricDualPackage_A7.isCompact_dual_framing
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ι κ : Type}
    {belt : ι → AnnularCInfFramedSphere M ∅}
    {att : κ → AnnularCInfFramedSphere M ∅}
    (G : Step3GeometricDualPackage_A7 belt att) (i : ι ⊕ κ) :
    IsCompact (Set.range (G.dual i).framing) := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact isCompact_range (G.dual i).framing.continuous

lemma Step3GeometricDualPackage_A7.dual_core_lf
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ι κ : Type}
    {belt : ι → AnnularCInfFramedSphere M ∅}
    {att : κ → AnnularCInfFramedSphere M ∅}
    (G : Step3GeometricDualPackage_A7 belt att) :
    LocallyFinite (fun i => Set.range (G.dual i).core) :=
  G.dual_framing_lf.subset fun i _ ⟨θ, hθ⟩ =>
    ⟨(θ, ⟨0, mem_closedBall_self zero_le_one⟩), hθ⟩

lemma Step3GeometricDualPackage_A7.isClosed_iUnion_dual_core
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ι κ : Type}
    {belt : ι → AnnularCInfFramedSphere M ∅}
    {att : κ → AnnularCInfFramedSphere M ∅}
    (G : Step3GeometricDualPackage_A7 belt att) :
    IsClosed (⋃ i, Set.range (G.dual i).core) := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact G.dual_core_lf.isClosed_iUnion fun i => (isCompact_range (G.dual i).core.continuous).isClosed

/-- Combining a `Step3GeometricDualPackage_A7` with thick Whitney collars avoiding the dual cores
immediately produces `Step3LocallyFiniteGeometry5D`. -/
def Step3GeometricDualPackage_A7.toLocallyFiniteGeometry
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ι κ : Type}
    {belt : ι → AnnularCInfFramedSphere M ∅}
    {att : κ → AnnularCInfFramedSphere M ∅}
    {perm : ι ≃ κ} {p : ι → M}
    (G : Step3GeometricDualPackage_A7 belt att)
    (Col : Step3OuterCollarAvoidingDuals_A7 perm p G) :
    Step3LocallyFiniteGeometry5D belt att perm p Col.pairX Col.pairY where
  J :=
    { C := Col.C
      dual := G.dual
      s_dual := G.s_dual
      pole := G.pole
      hit := G.hit
      hit_out := fun i hi => by
        rcases hi with hs | hc
        · exact G.hit_out_sph i hs
        · rcases mem_iUnion.mp hc with ⟨k, hk⟩
          exact Set.disjoint_left.mp (Col.coll_disj_dual k i) hk
            ⟨G.pole i, (G.hit i).symm⟩
      unique_hit := fun i x hx => by
        rcases hx with hs | hc
        · exact G.unique_hit_sph i x hs
        · rcases mem_iUnion.mp hc with ⟨k, hk⟩
          exact False.elim (Set.disjoint_left.mp (Col.coll_disj_dual k i)
            (subset_closure hk) ⟨x, rfl⟩)
      transverse := G.transverse
      B := 0
      collar_spread := fun _ _ _ _ _ => by simp
      sphere_spread := fun _ _ _ _ _ => by simp
      dual_spread := fun _ _ _ _ _ => by simp }
  τ := Col.χ ⊕ ((ι ⊕ κ) ⊕ (ι ⊕ κ))
  K := Sum.elim Col.K_coll (Sum.elim
    (fun i => Set.range (SmoothOuterCollarSystem.sph belt att i).framing)
    (fun i => Set.range (G.dual i).framing))
  compact := fun t => by
    cases t with
    | inl k => exact Col.K_coll_compact k
    | inr t =>
      cases t with
      | inl i => exact G.isCompact_sph_framing i
      | inr i => exact G.isCompact_dual_framing i
  lf := locallyFinite_sum.mpr ⟨Col.K_coll_lf, locallyFinite_sum.mpr ⟨G.sph_framing_lf, G.dual_framing_lf⟩⟩
  coll := Sum.inl
  sph := fun i => Sum.inr (Sum.inl i)
  dual := fun i => Sum.inr (Sum.inr i)
  coll_sub := Col.coll_sub_K
  sph_sub := fun _ => Subset.rfl
  dual_sub := fun _ => Subset.rfl

/-- `Step3PreparedProducerResidual5D` follows immediately from `Step3FingerMoveProducer_A7`
together with thick outer collars avoiding the duals and prepared neck witnesses on the
resulting chosen scale geometry. -/
theorem step3_prepared_producer_of_a7
    (hA7 : Step3FingerMoveProducer_A7)
    (hRest :
      ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
        [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
        {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
        {δ_in : ControlRadius} (S : BoundedSpreadPure23Data5D hU D eU δ_in),
        let M_mid := BKKPR20MiddleLevel5D S
        letI : ChartedSpace Euc4 M_mid :=
          regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
        letI : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
          (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
        ∀ (orient : SmoothOrientation4D M_mid) (A' : BKKPR20Step2Data5D hU S.Wctrl orient)
          (G : Step3GeometricDualPackage_A7 A'.belt A'.att)
          (θ_S θ_T : A'.ι → SphereS2) (p : A'.ι → M_mid),
          (∀ i, (A'.belt i).core (θ_S i) = p i) →
          (∀ i, (A'.att (A'.perm i)).core (θ_T i) = p i) →
          (∀ i, manifoldTransverseSign4D orient
            (annularSphereLocalCoreMap4D (A'.belt i) (θ_S i))
            (annularSphereLocalCoreMap4D (A'.att (A'.perm i)) (θ_T i))
            (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i)) = 1) →
          ∃ Col : Step3OuterCollarAvoidingDuals_A7 A'.perm p G,
            ∀ δ_det : ControlRadius,
              let X := step3ChosenScaleGeometry A' (G.toLocallyFiniteGeometry Col)
                (isSmoothStablyParallelizable4D_regularLevel_cappedCylinder
                  S.F_self_smooth_int S.regular_level_five_halves) δ_det
              Nonempty (Step3PreparedNeckWitness5D orient X.C X.S_big)) :
    Step3PreparedProducerResidual5D := by
  intro P _ _ _ _ _ _ U hU D eU δ_in S pkg hδ L₀ htrack
  let : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  let : IsManifold (𝓘(ℝ, Euc4)) ∞ (BKKPR20MiddleLevel5D S) :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
  dsimp only
  intro orient A
  obtain ⟨A', ⟨G⟩⟩ := hA7 S pkg hδ L₀ htrack orient A
  refine ⟨A', ?_⟩
  intro θ_S θ_T p hpS hpT hdiag
  obtain ⟨Col, hNeck⟩ := hRest S orient A' G θ_S θ_T p hpS hpT hdiag
  exact ⟨Col.χ, Col.pairX, Col.pairY, G.toLocallyFiniteGeometry Col, hNeck⟩

#print axioms Step3GeometricDualPackage_A7.toLocallyFiniteGeometry
#print axioms step3_prepared_producer_of_a7

end Poincare4DModern.Outer
