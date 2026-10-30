import SameGBoundaryTubeChartCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap
open Set Function Metric Topology Bundle
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalResidualNormalTubes ActualOriginalSameCapBoundaryFrame
open ActualMarkedComparisonPhysicalRoom ActualOriginalMarkedBoundaryIsolation
open ActualOriginalMarkedBoundaryPlacement ActualMarkedBoundaryRefinement

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Both genuine source-base control and full target control, retaining SAME S/R. -/
theorem sameGMarkedOverlapRoom (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (hfree : G.jets.free.H=G.H)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (R : MarkedBoundaryRefinement cap g C c β a S)
    (U : Set X) (hU : IsOpen U) (hcircle : cap '' sphere (0:ℂ) 1 ⊆ U)
    (T : SubcoreTube (sameGDiskFamily cap P G) (sphere (0:ℂ) 1) U)
    (e : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (hs : e.source=T.base ×ˢ ball (0:ℂ) T.radius)
    (he : (e : (ℂ × ℂ) → X)=G.H) :
    ∃ W : PlacedMarkedBoundary cap g C c β a S R U,
      markedBoundaryAnnulus W.placed.child.delta ⊆ T.base ∧
      MapsTo (markedBoundaryPhysical c β)
        (markedBoundaryAnnulus W.placed.child.delta ×ˢ ball (0:ℂ) W.placed.child.radius) e.target := by
  have hTarget : cap '' sphere (0:ℂ) 1 ⊆ e.target := by
    rintro q ⟨z,hz,rfl⟩
    have hzero : G.H (z,0)=cap z := by
      rw [←hfree]
      exact T.zero z (T.source_contains hz)
    rw [←hzero,←he]
    apply e.toOpenPartialHomeomorph.map_source
    change (z,(0:ℂ))∈e.source
    rw [hs]
    exact ⟨T.source_contains hz,mem_ball_self T.radius_pos⟩
  obtain ⟨M⟩ := markedBoundaryPlacementTarget_holds X cap g C c β a S R
    (U∩e.target) (hU.inter e.open_target) (fun q hq => ⟨hcircle hq,hTarget hq⟩)
  obtain ⟨ε,hε,hBase⟩ := (isCompact_sphere (0:ℂ) 1).exists_thickening_subset_open
    T.base_open T.source_contains
  let δ := min (M.placed.child.delta/4) (ε/2)
  let r := M.placed.child.radius/2
  have hδ : 0<δ := lt_min (by linarith [M.placed.child.delta_pos]) (half_pos hε)
  have hδOld : δ<M.placed.child.delta/2 := by
    have := min_le_left (M.placed.child.delta/4) (ε/2)
    dsimp [δ];linarith [M.placed.child.delta_pos]
  have hδε : δ≤ε := (min_le_right _ _).trans (by linarith)
  have hr : 0<r := half_pos M.placed.child.radius_pos
  have hrOld : r<M.placed.child.radius := half_lt_self M.placed.child.radius_pos
  have hδa : δ<a := by linarith [M.placed.child.delta_lt,M.placed.child.delta_pos]
  have hSub : markedBoundaryAnnulus δ ×ˢ ball (0:ℂ) r ⊆
      markedBoundaryAnnulus M.placed.child.delta ×ˢ ball (0:ℂ) M.placed.child.radius := by
    intro p hp
    exact ⟨thickening_mono (by linarith [M.placed.child.delta_pos]) _ hp.1,
      ball_subset_ball hrOld.le hp.2⟩
  let N := restrictMarkedBoundarySolidTorus cap c β a M.placed.child δ r hδ hδa hr hSub
  let Rnew : MarkedBoundaryRefinement cap g C c β a S := {
    child := N
    delta_lt := by change δ<S.delta/2; linarith [M.placed.delta_lt,M.placed.child.delta_pos]
    radius_lt := by change r<S.radius; exact hrOld.trans M.placed.radius_lt
    whole_product_clear := fun p hp => M.placed.whole_product_clear p (@hSub p hp)
    whole_cap_recognition := fun p hp x hx => M.placed.whole_cap_recognition p (@hSub p hp) x hx
    closed_clear := by
      apply Set.disjoint_left.mpr
      rintro q ⟨p,rfl⟩ hq
      exact M.placed.whole_product_clear ((p.1:ℂ),(p.2:ℂ))
        (@hSub ((p.1:ℂ),(p.2:ℂ)) (closed_parameters_mem_room hδ hr p)) hq }
  let W : PlacedMarkedBoundary cap g C c β a S R U := {
    placed := Rnew
    delta_lt := by change δ<R.child.delta/2;linarith [M.delta_lt,M.placed.child.delta_pos]
    radius_lt := by change r<R.child.radius;exact hrOld.trans M.radius_lt
    product_in_open := fun p hp => (M.product_in_open (@hSub p hp)).1
    closed_in_open := by
      rintro q ⟨p,rfl⟩
      exact (M.product_in_open
        (@hSub ((p.1:ℂ),(p.2:ℂ)) (closed_parameters_mem_room hδ hr p))).1 }
  refine ⟨W,?_,?_⟩
  · intro z hz
    exact hBase (thickening_mono hδε _ hz)
  · intro p hp
    exact (M.product_in_open (@hSub p hp)).2

end Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap
#print axioms Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap.sameGMarkedOverlapRoom
