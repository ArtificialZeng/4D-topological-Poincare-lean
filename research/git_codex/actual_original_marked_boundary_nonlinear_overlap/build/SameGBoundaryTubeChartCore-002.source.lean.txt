import SameGMarkedOverlapTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap
open Set Function Metric Topology Bundle
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalResidualNormalTubes ActualOriginalSameCapBoundaryFrame
open ActualMarkedComparisonPhysicalRoom ActualOriginalMarkedBoundaryIsolation
open ActualOriginalMarkedBoundaryPlacement

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- Circle injection is supplied by the SAME actual full marked collar. -/
theorem marked_cap_circle_injective (cap : ℂ → X)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a) : InjOn cap (sphere (0:ℂ) 1) := by
  intro z hz y hy heq
  have hzA : z∈markedBoundaryAnnulus S.delta :=
    mem_thickening_iff.mpr ⟨z,hz,by simpa using S.delta_pos⟩
  have hyA : y∈markedBoundaryAnnulus S.delta :=
    mem_thickening_iff.mpr ⟨y,hy,by simpa using S.delta_pos⟩
  have hpz : (z,(0:ℂ))∈markedBoundaryAnnulus S.delta ×ˢ ball (0:ℂ) S.radius :=
    ⟨hzA,mem_ball_self S.radius_pos⟩
  have hpy : (y,(0:ℂ))∈markedBoundaryAnnulus S.delta ×ˢ ball (0:ℂ) S.radius :=
    ⟨hyA,mem_ball_self S.radius_pos⟩
  have hp : (⟨(z,0),hpz⟩ : markedBoundaryAnnulus S.delta ×ˢ ball (0:ℂ) S.radius)=⟨(y,0),hpy⟩ :=
    S.open_embedding.injective ((S.zero z hzA).trans (heq.trans (S.zero y hyA).symm))
  exact congrArg (fun p => p.val.1) hp

/-- A genuine smooth inverse chart on the SAME supplied normalized G family. -/
theorem sameGBoundaryChart (cap : ℂ → X)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (hfree : G.jets.free.H=G.H)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (U : Set X) (hU : IsOpen U) (hcircle : cap '' sphere (0:ℂ) 1 ⊆ U) :
    ∃ T : SubcoreTube (sameGDiskFamily cap P G) (sphere (0:ℂ) 1) U,
      ∃ e : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞,
        e.source=T.base ×ˢ ball (0:ℂ) T.radius ∧
        e.target=G.H '' (T.base ×ˢ ball (0:ℂ) T.radius) ∧
        (e : (ℂ × ℂ) → X)=G.H := by
  obtain ⟨T⟩ := sameFamilySubcoreTubeTarget_holds X cap disk (sameGDiskFamily cap P G)
    (sphere (0:ℂ) 1) (isCompact_sphere (0:ℂ) 1) sphere_subset_closedBall
    (marked_cap_circle_injective cap c β a S) U hU hcircle
  have hLocal : IsLocalDiffeomorphOn ICoord JFour ∞
      (sameGDiskFamily cap P G).H (T.base ×ˢ ball (0:ℂ) T.radius) := by
    change IsLocalDiffeomorphOn 𝓘(ℝ,ℂ × ℂ) JFour ∞
      (sameGDiskFamily cap P G).H (T.base ×ˢ ball (0:ℂ) T.radius)
    rw (occs := .pos [1]) [←chartedSpaceSelf_prod]
    rw (occs := .pos [1]) [modelWithCornersSelf_prod]
    exact T.local_diffeomorph
  have hInj : InjOn (sameGDiskFamily cap P G).H (T.base ×ˢ ball (0:ℂ) T.radius) := by
    intro p hp q hq heq
    have h : (⟨p,hp⟩ : T.base ×ˢ ball (0:ℂ) T.radius)=⟨q,hq⟩ := T.open_embedding.injective heq
    exact congrArg Subtype.val h
  obtain ⟨e,hs,ht,he⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_partialDiffeomorph_of_injOn
      (T.base_open.prod isOpen_ball) hLocal hInj
  have hMap : (sameGDiskFamily cap P G).H=G.H := hfree
  exact ⟨T,e,hs,by rw [ht,hMap],he.trans hMap⟩

end Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap
#print axioms Poincare4D.ActualOriginalMarkedBoundaryNonlinearOverlap.sameGBoundaryChart
