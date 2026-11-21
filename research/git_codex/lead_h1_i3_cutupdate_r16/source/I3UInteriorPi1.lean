import I3UGlueTrace
import I3CExchangeMoves
import I5XThreeDiskAdjunction
import I5XTwoDiskAdjunction

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The map on the entire tails for attaching is surjective on loop classes,
not just the map from the old frontier into the local trace. -/
theorem interior_attach_tail_pi1_surj {B X : Set (W U)} {N : NeatFrontier U X}
    (M : InteriorExchange B N) (r : M.Result) (hm : M.mode = .attach) :
    I5X.pi1Surj X r.tail (by simpa only [hm,Nested] using r.nested) := by
  obtain ⟨mode,⟨k,hk₁,hk₂,p,f,hf,hi,hRank,hStr,hb,hd,hTr,hFace⟩,hk,hp,O,hO,hD,hB⟩ := M
  dsimp at hm hk hp
  subst mode
  subst k
  subst p
  have hX := neat_isClosed N
  have hXY : X ⊆ r.tail := r.nested
  have hS := glue_trace_set_retract hX r.closed hXY (by
    simpa only [trace,iUnion_const,HandleSiteR2.disk,coreDom] using r.retract_core)
  have hBound : f '' sphere 0 1 ⊆ X := hb.trans hX.frontier_subset
  have hBall : ball (0 : Disk 2) 1 ⊆ closedBall 0 1 \ sphere 0 1 := by
    intro z hz
    exact ⟨ball_subset_closedBall hz,fun h =>
      (mem_ball_zero_iff.mp hz).ne (mem_sphere_zero_iff_norm.mp h)⟩
  have hInt : f '' ball 0 1 ⊆ Xᶜ := (image_mono hBall).trans hd
  have hAttach := (I5X.twoDiskAdjunctionTarget_holds X hX f hf.continuous hi hBound hInt).1
  exact I5X.pi1Surj_comp_iso _ _ hAttach (I5X.pi1Iso_of_setRetract hS)

/-- For subtraction the entire old tail retracts onto the new tail with
the three-dimensional cocore adjoined. -/
theorem interior_subtract_tail_pi1_iso {B X : Set (W U)} {N : NeatFrontier U X}
    (M : InteriorExchange B N) (r : M.Result) (hm : M.mode = .subtract) :
    Pi1Iso r.tail X (by simpa only [hm,Nested] using r.nested) := by
  obtain ⟨mode,⟨k,hk₁,hk₂,p,f,hf,hi,hRank,hStr,hb,hd,hTr,hFace⟩,hk,hp,O,hO,hD,hB⟩ := M
  dsimp at hm hk hp
  subst mode
  subst k
  subst p
  let Z := r.cocore 0
  have hYX : r.tail ⊆ X := r.nested
  have hS : I5X.SetRetract X (r.tail ∪ Z.map '' closedBall 0 1) :=
    glue_trace_set_retract r.closed (neat_isClosed N) hYX (by
      have hOne : (⋃ i, (r.cocore i).set) = Z.set := by
        ext x
        simp [Z]
      have hr := r.retract_cocore
      rw [hOne] at hr
      exact hr)
  have hBound : Z.map '' sphere 0 1 ⊆ r.tail := by
    have hIn : (sphere (0 : CD 2) 1 ∩ closedBall 0 1) = sphere 0 1 :=
      inter_eq_left.mpr sphere_subset_closedBall
    have h := Z.boundary
    change Z.map '' (sphere 0 1 ∩ closedBall 0 1) ⊆ _ at h
    exact (hIn ▸ h).trans r.closed.frontier_subset
  have hInt : Z.map '' ball 0 1 ⊆ r.tailᶜ := by
    have h := Z.inside
    change Z.map '' (ball 0 1 ∩ closedBall 0 1) ⊆ (X \ interior r.tail) \ frontier r.tail at h
    rw [inter_eq_left.mpr ball_subset_closedBall] at h
    intro x hx hxY
    have hz := h hx
    exact hz.2 ⟨subset_closure hxY,hz.1.2⟩
  have hAdjoin := I5X.threeDiskAdjunctionTarget_holds r.tail r.closed Z.map Z.continuous Z.injOn hBound hInt
  exact I5X.pi1Iso_comp _ _ hAdjoin (I5X.pi1Iso_of_setRetract hS)

end Poincare4D.H1.Handle.I3U
