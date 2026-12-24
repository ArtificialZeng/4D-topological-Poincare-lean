import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CassonReduction4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4GropeReduction4D
import Submission.P4D.Poincare4DModern.Core.TwoScaleProp16InterfaceV2_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Refined Stage 4 handover: the actual selected collar in the Stage 3
producer satisfies inner clearance. The old universal tubing residual
quantified over every OG, without that necessary condition. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

private def minControlRadius4D (r₁ r₂ : ControlRadius) : ControlRadius where
  toFun t := min (r₁ t) (r₂ t)
  continuous_toFun := r₁.continuous_toFun.min r₂.continuous_toFun
  pos t := lt_min (r₁.pos t) (r₂.pos t)

private def trivialCapSelfIntersectionFine
    {M : Type} [MetricSpace M] {r : M → HalfLine} {η_fill : ControlRadius}
    (f : C(ClosedD2, M)) (hinj : Function.Injective f) (A : Set M) :
    SignedDiscSelfIntersectionTrivial4D r η_fill A f :=
  let h := signedDiscSelfIntersectionTrivial_of_injective (r := r) (δ := η_fill) (K := A) hinj
  { points := h.points
    eq_offdiag_coincidence := h.eq_offdiag_coincidence
    finite := h.finite
    sign := h.sign
    pairInvolution := h.pairInvolution
    involutive := h.involutive
    no_fixed := h.no_fixed
    opposite_sign := h.opposite_sign
    controlled_whitney := h.controlled_whitney }

private lemma cInfFramedDisc_outerCollar_seam_nonempty
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K K_int : Set M} {b_int : FramedDiskBoundary M K_int} {b_full : FramedDiskBoundary M K}
    (W : CInfFramedDisc b_int) (C : OuterWhitneyCollar4D b_int b_full) :
    (Set.range W.framing ∩ Set.range C.collarMap).Nonempty := by
  let p₀ : attachingRegion :=
    ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
  refine ⟨b_int.map p₀, ⟨p₀.1, W.agrees_boundary p₀⟩, ⟨_, C.seam_eq p₀⟩⟩

set_option maxHeartbeats 1200000 in
/-- The fine-scale output chosen by the Stage 3 producer also has inner collar clearance. -/
theorem exists_twoScale_prop16_1_output_fine_inner_of_stage3
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_3 δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (S : Stage3CleanDualOutput P δ_3)
    (hscale : ∀ t : HalfLine, δ_3 t ≤ δ_out t)
    (hscale_fine : ∀ t : HalfLine,
      δ_3 t ≤ chainControlRadius
        (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega)) 3 (by omega) t)
    (pushTubes : S.Stage3FramingPushoutTubes)
    (hcharts : S.OuterCollarMatchesTwistedModel)
    (collarTubes : ∀ k, (S.outerCollar k).ClosedHalfTube)
    (hTpw : Pairwise (Disjoint on fun k => Set.range (collarTubes k).map))
    (hTlf : LocallyFinite (fun k => Set.range (collarTubes k).map))
    (hCenter : ∀ k (p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64)), p.2.1 = 0 →
      (collarTubes k).map p ∈ stage3WhitneyObstacle P S.F')
    (hRay : ∀ k (p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64)) (a : ℝ) (_ha : 1 ≤ a)
      (hp : Outer.q3Gauge (a • p.2.1) < 1 + 1 / 64),
      (collarTubes k).map p ∉ stage3WhitneyObstacle P S.F' →
      (collarTubes k).map (p.1, ⟨a • p.2.1, hp⟩) ∉ stage3WhitneyObstacle P S.F')
    (hTsmall : ∀ k, HasControlDiameter r (chainControlRadius η_fill 3 (by omega))
      (Set.range (collarTubes k).map))
    (hpipe : ∀ t, δ_3 t ≤ chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega) t)
    (hgeom : ∀ t, δ_geom t ≤
      chainControlRadius (chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega))
        2 (by omega) t)
    (hloop : ∀ t, δ_out t ≤
      chainControlRadius (chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega))
        2 (by omega) t)
    (q : S.κ → M)
    (hq : ∀ k, q k ∈ Set.range (S.whitney k).core)
    (hq_clean : ∀ k l, k ≠ l → q k ∉ Set.range (S.whitney l).core) :
    ∃ OG : TwoScaleProp16_1Output P δ_out η_fill,
      (∀ k : OG.κ,
        HasControlDiameter r (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
          (Set.range (OG.whitney k).framing ∪ Set.range (OG.outerCollar k).collarMap)) ∧
      (∀ k : OG.κ,
        HasControlDiameter r (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
          (OG.transverseCapSurf k).carrier) ∧
      (∀ k : OG.κ, Disjoint ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) OG.obstacleW) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  let δ_fine : ControlRadius := chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega)
  let δ_surf : ControlRadius := minControlRadius4D δ_out δ_fine
  have hq_avoid (k : S.κ) : q k ∉ stage3WhitneyObstacle P S.F' :=
    Set.disjoint_left.mp (S.whitney k).disjoint_K ((S.whitney k).range_core_subset (hq k))
  have hq_lf : LocallyFinite (fun k => ({q k} : Set M)) :=
    S.whitney_lf.subset fun k => Set.singleton_subset_iff.mpr ((S.whitney k).range_core_subset (hq k))
  have hq_pw : Pairwise (Disjoint on fun k => ({q k} : Set M)) := fun i j hij =>
    Set.disjoint_singleton.mpr fun eq => hq_clean i j hij (eq ▸ hq j)
  obtain ⟨N, _, hqN, _, hN_pw, hN_lf, _⟩ :=
    exists_disjoint_controlled_compact_nbhds (r := r) (ε := δ_surf)
      P.continuous_r P.proper_r S.isClosed_obstacleW
      (fun _ => isCompact_singleton) (fun k => Set.disjoint_singleton_left.mpr (hq_avoid k))
      hq_pw hq_lf
      (fun k x hx y hy => by
        rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy, dist_self]
        exact (chainControlRadius δ_surf 3 (by omega)).pos (r (q k)))
  have hOther_closed (k : S.κ) :
      IsClosed (⋃ l : {l : S.κ // l ≠ k}, Set.range (S.whitney l.1).core) :=
    ((S.whitney_lf.comp_injective Subtype.val_injective).subset
      fun l => (S.whitney l.1).range_core_subset).isClosed_iUnion
        fun l => (isCompact_range (S.whitney l.1).core.continuous).isClosed
  let U (k : S.κ) := interior (N k) \ ⋃ l : {l : S.κ // l ≠ k}, Set.range (S.whitney l.1).core
  have hqU (k : S.κ) : q k ∈ U k := by
    refine ⟨hqN k (Set.mem_singleton _), ?_⟩
    rintro h
    obtain ⟨⟨l, hl⟩, hmem⟩ := Set.mem_iUnion.mp h
    exact hq_clean k l hl.symm hmem
  have hclifford (k : S.κ) :=
    exists_shifted_genus1_clifford_cappedSurface_at_point P.continuous_r δ_surf
      S.isClosed_obstacleW (isOpen_interior.sdiff (hOther_closed k)) (hqU k) (hq_avoid k)
  choose bSigma T hgenus hhit hTU hsmall hinjA hinjB hdisjAB using hclifford
  have hTN (k : S.κ) : (T k).carrier ⊆ N k :=
    (hTU k).trans (Set.sdiff_subset.trans interior_subset)
  have hbody (k : S.κ) : (T k).body.thickening ⊆ (T k).carrier :=
    Set.subset_union_left.trans Set.subset_union_left
  have hcap (k : S.κ) (j : Fin (T k).body.genus ⊕ Fin (T k).body.genus) :
      Set.range ⇑(Sum.elim (fun a => ((T k).capA a).core)
        (fun a => ((T k).capB a).core) j) ⊆ N k := by
    refine Set.Subset.trans ?_ (hTN k)
    rcases j with j | j
    · exact ((T k).capA j).range_core_subset.trans
        ((Set.subset_iUnion (fun a => Set.range ((T k).capA a).framing) j).trans
          (Set.subset_union_right.trans Set.subset_union_left))
    · exact ((T k).capB j).range_core_subset.trans
        ((Set.subset_iUnion (fun a => Set.range ((T k).capB a).framing) j).trans
          (Set.subset_union_right))
  let OG : TwoScaleProp16_1Output P δ_out η_fill :=
    { disc' := S.F'
      disc'_small := fun i => hasControlDiameter_mono_radius hscale (S.F'_small i)
      disc'_lf := S.FG'_lf.subset fun _ => Set.subset_union_left
      framing_open_on_interior := S.framing_open_on_interior
      dual' := S.G'
      dual'_small := fun i => hasControlDiameter_mono_radius hscale (S.G'_small i)
      geom_dual_diag := S.geom_dual_diag
      geom_dual_diag_unique := S.geom_dual_diag_unique
      geom_dual_off_diag := S.geom_dual_off_diag
      κ := S.κ
      b_W := S.b_W
      b_W_pw := S.b_W_pw
      whitney := S.whitney
      whitney_small := fun k => hasControlDiameter_mono_radius hscale (S.whitney_small k)
      whitney_lf := S.whitney_lf
      whitney_bij_fderiv := S.whitney_bij_fderiv
      whitney_dp_open := S.whitney_dp_open
      whitney_finite_dp := S.whitney_finite_dp
      b_Sigma := bSigma
      transverseCapSurf := T
      transverse_pos_genus := fun k => (hgenus k).ge
      transverseCapSurf_small := fun k =>
        hasControlDiameter_mono_radius (fun t => min_le_left (δ_out t) (δ_fine t)) (hsmall k)
      transverseCapSurf_lf := hN_lf.subset hTN
      transverseBody_pw := fun i j hij => (hN_pw hij).mono
        ((hbody i).trans (hTN i)) ((hbody j).trans (hTN j))
      transverse_hit := fun k => ⟨q k, hhit k, hq k⟩
      transverse_off_diag := fun k l hkl =>
        Set.disjoint_left.mpr fun x hx hy =>
          (hTU k (hbody k ((T k).body.coreSurface_subset hx))).2
            (Set.mem_iUnion.mpr ⟨⟨l, hkl.symm⟩, hy⟩)
      caps_alg_trivial_distinct := fun k l j j' hne => by
        by_cases hkl : k = l
        · subst l
          have hj : j ≠ j' := fun eq => hne (congrArg (Sigma.mk k) eq)
          have hfin (a b : Fin (T k).body.genus) : a = b := by
            apply Fin.ext
            have ha := a.isLt
            have hb := b.isLt
            have hg := hgenus k
            omega
          rcases j with a | a <;> rcases j' with b | b
          · exact (hj (congrArg Sum.inl (hfin a b))).elim
          · exact ⟨signedDeltaAlgebraicallyTrivial_of_disjoint (hdisjAB k a b)⟩
          · exact ⟨signedDeltaAlgebraicallyTrivial_of_disjoint (hdisjAB k b a).symm⟩
          · exact (hj (congrArg Sum.inr (hfin a b))).elim
        · exact ⟨signedDeltaAlgebraicallyTrivial_of_disjoint
            ((hN_pw hkl).mono (hcap k j) (hcap l j'))⟩
      caps_self_trivial := fun k j => by
        rcases j with a | a
        · exact ⟨trivialCapSelfIntersectionFine _ (hinjA k a) _⟩
        · exact ⟨trivialCapSelfIntersectionFine _ (hinjB k a) _⟩
      b_W_K := S.b_W_K
      outerCollar := S.outerCollar
      outerCollar_small := fun k => hasControlDiameter_mono_radius hscale (S.outerCollar_small k)
      outerCollar_lf := S.outerCollar_lf
      outerCollar_pw := S.outerCollar_pw
      outerCollar_avoid_bdy := S.outerCollar_avoid_bdy
      one_connected_compl_eta :=
        S.one_connected_compl_eta_of_P collarTubes hTpw hTlf hCenter hRay hTsmall hpipe hgeom hloop
      collar_extension_of_flat_interior := fun ε hle W _ =>
        S.collar_extension_of_flat_interior_of_twisted_model pushTubes hcharts ε
          (fun t => (hscale t).trans (hle t)) W }
  have hinner (k : OG.κ) :
      Disjoint ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) OG.obstacleW := by
    change Disjoint ((S.outerCollar k).collarMap '' outerCollarInnerOpen) (stage3WhitneyObstacle P S.F')
    apply Disjoint.union_right
    · apply Disjoint.union_right
      · exact (S.outerCollar k).disjoint_K.mono_left (Set.image_subset_range _ _)
      · exact Set.disjoint_iUnion_right.mpr (fun i =>
          (S.outerCollar_avoid_bdy k i).mono_left (Set.image_subset_range _ _))
    · refine Set.disjoint_iUnion_right.mpr fun i => ?_
      refine ((pushTubes.avoids_inner_half i k).symm.mono_right (S.F' i).range_core_subset).mono_left ?_
      apply Set.image_mono
      intro p hp
      exact hp.2.1.le
  refine ⟨OG, fun k => ?_, fun k =>
    hasControlDiameter_mono_radius (fun t => min_le_right (δ_out t) (δ_fine t)) (hsmall k), hinner⟩
  have hstar :
      HasControlDiameter r δ_fine
        (Set.range (S.whitney k).framing ∪ ⋃ _ : Unit, Set.range (S.outerCollar k).collarMap) :=
    hasControlDiameter_star_union
      (hasControlDiameter_mono_radius hscale_fine (S.whitney_small k))
      (fun _ => hasControlDiameter_mono_radius hscale_fine (S.outerCollar_small k))
      (fun _ => cInfFramedDisc_outerCollar_seam_nonempty (S.whitney k) (S.outerCollar k))
  simpa only [Set.iUnion_const] using hstar

/-- At the rebased radii a certified Stage 3 family yields the controlled
Proposition 16.1 output and the two finer diameter bounds needed by Stage 4. -/
theorem exists_p1aFineProp16Output_inner_of_stage3
    (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι}
    (S : Stage3CleanDualOutput P (p1aFineStage3Radius η_fill))
    (C : Stage3FineScaleProp16Certificate S η_fill) :
    ∃ OG : TwoScaleProp16_1Output P (p1aRebasedOuterRadius η_fill) η_fill,
      (∀ k : OG.κ, HasControlDiameter r
        (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 (by omega))
        (Set.range (OG.whitney k).framing ∪ Set.range (OG.outerCollar k).collarMap)) ∧
      (∀ k : OG.κ, HasControlDiameter r
        (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 (by omega))
        (OG.transverseCapSurf k).carrier) ∧
      (∀ k : OG.κ, Disjoint ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) OG.obstacleW) := by
  exact exists_twoScale_prop16_1_output_fine_inner_of_stage3 S
    (p1aFineStage3Radius_le_outer η_fill) (fun _ => le_rfl)
    C.pushTubes C.charts C.collarTubes C.tubesPairwise C.tubesLocallyFinite
    C.center C.ray C.tubesSmall
    (p1aFineStage3Radius_le_pipe η_fill) (p1aGeometricRadius_le_outer η_fill)
    (fun _ => le_rfl) C.q C.q_core C.q_clean

/-- General position and simultaneous Stage 2 tubing are discharged. Only the
global Stage 3 completion remains to obtain a fine-scale Proposition 16.1
output. -/
theorem exists_p1aFineProp16Output_inner
    (hStage3 : P1AStage3CompletionHyp) (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι) :
    ∃ OG : TwoScaleProp16_1Output P (p1aRebasedOuterRadius η_fill) η_fill,
      (∀ k : OG.κ, HasControlDiameter r
        (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 (by omega))
        (Set.range (OG.whitney k).framing ∪ Set.range (OG.outerCollar k).collarMap)) ∧
      (∀ k : OG.κ, HasControlDiameter r
        (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 (by omega))
        (OG.transverseCapSurf k).carrier) ∧
      (∀ k : OG.κ, Disjoint ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) OG.obstacleW) := by
  obtain ⟨S1⟩ := stage1_generic_position_det_input P P.orient.chartSign_locallyConstant
  obtain ⟨S2⟩ := stage2_tube_disc_intersections_into_duals
    (δ_3 := p1aBalancedRadius η_fill) (fun _ => le_rfl) P S1
  obtain ⟨S, ⟨C⟩⟩ := hStage3 η_fill P S2
  exact exists_p1aFineProp16Output_inner_of_stage3 η_fill S C

/-- The proposed weaker residual: demand tubing only for outputs with the
necessary clearance certified by the actual producer. This does not itself
construct the tubing. -/
def P1AStage4TubingAttachments_inner : Prop :=
  ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill),
    (∀ k : OG.κ, HasControlDiameter r
      (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
      (Set.range (OG.whitney k).framing ∪ Set.range (OG.outerCollar k).collarMap)) →
    (∀ k : OG.κ, HasControlDiameter r
      (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
      (OG.transverseCapSurf k).carrier) →
    (∀ k : OG.κ, Disjoint ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) OG.obstacleW) →
    ∃ (T : ∀ k : OG.κ, Stage1PuncturedTubing (OG.b_W k)
        ((OG.outerCollar k).collarMap '' outerCollarInnerOpen))
      (A : ∀ k : OG.κ, Stage2BasisAttachments (T k).stage),
      Nonempty (Prop16_2GropePieceControl OG T A)


/-- The original tubing residual would force inner clearance on every fine OG. -/
theorem p1a_tubing_requires_inner_clearance
    (h : P1AStage4TubingAttachments)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill)
    (hFineW : ∀ k : OG.κ, HasControlDiameter r
      (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
      (Set.range (OG.whitney k).framing ∪ Set.range (OG.outerCollar k).collarMap))
    (hFineCap : ∀ k : OG.κ, HasControlDiameter r
      (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
      (OG.transverseCapSurf k).carrier) :
    ∀ k : OG.κ, Disjoint ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) OG.obstacleW := by
  obtain ⟨T, A, ⟨hPieces⟩⟩ := h OG hFineW hFineCap
  intro k
  exact (T k).stage.toThickened.disjoint_K.mono_left
    ((T k).protected_subset_openPuncturedBase.trans
      ((T k).stage.puncturedBaseInterior_subset_intSet.trans (T k).stage.toThickened.intSet_subset))

/-- The original universal residual implies the proposed restricted one. -/
theorem p1a_tubing_inner_of_original
    (h : P1AStage4TubingAttachments) : P1AStage4TubingAttachments_inner := by
  intro M _ _ _ _ r δ_geom δ_out η_fill K ι P OG hW hC _
  exact h OG hW hC

/-- Re-prove the exact adopted V2 consumer with the restricted tubing residual. -/
theorem p1a_reduction_inner_clearance
    (hCasson : P1ACassonIterationHyp) (hWhitney : P1AWhitneyCompletionHyp)
    (hTubing : P1AStage4TubingAttachments_inner) : hP1A_v2 := by
  intro η_fill
  refine ⟨p1aGeometricRadius η_fill, ?_⟩
  intro M _ _ _ _ r K ι P
  obtain ⟨OG, hFineW, hFineCap, hInner⟩ := exists_p1aFineProp16Output_inner
    (p1aStage3Completion_of_casson_and_whitney hCasson hWhitney) η_fill P
  obtain ⟨T, A, ⟨hPieces⟩⟩ := hTubing OG hFineW hFineCap hInner
  obtain ⟨N₀, G_W, hClauses⟩ := assemble_twoScale_prop16_2_gropes_noSphere OG T A hPieces
  exact ⟨OG, N₀, G_W, hClauses⟩

#print axioms p1a_tubing_requires_inner_clearance
#print axioms exists_twoScale_prop16_1_output_fine_inner_of_stage3
#print axioms exists_p1aFineProp16Output_inner
#print axioms p1a_reduction_inner_clearance

end Poincare4DModern.Core
