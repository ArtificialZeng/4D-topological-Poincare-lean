import SameGAnnularJetTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGAnnularJetRoom
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualAnnularNormalJetIsotopy

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}
  (Dov : SameGMarkedOverlap cap g C P G c β a S R U)

theorem actual_xi_smooth : ContDiffOn ℝ ∞ Dov.coordinates
    (markedBoundaryAnnulus Dov.placed.placed.child.delta ×ˢ
      ball (0:ℂ) Dov.placed.placed.child.radius) :=
  Dov.coordinates.contMDiffOn.contDiffOn.mono Dov.coordinates_source

theorem actual_xi_native_invertible (z : ℂ)
    (hz : z∈markedBoundaryAnnulus Dov.placed.placed.child.delta) :
    (fderiv ℝ Dov.coordinates (z,0)).IsInvertible := by
  have hp := Dov.coordinates_source
    (show (z,(0:ℂ))∈markedBoundaryAnnulus Dov.placed.placed.child.delta ×ˢ
      ball (0:ℂ) Dov.placed.placed.child.radius from
      ⟨hz,mem_ball_self Dov.placed.placed.child.radius_pos⟩)
  have hi := (PartialDiffeomorph.isLocalDiffeomorphAt ICoord ICoord ∞ Dov.coordinates hp).isInvertible_mfderiv (by simp)
  have heq : (show (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) from
      mfderiv ICoord ICoord Dov.coordinates (z,0))=fderiv ℝ Dov.coordinates (z,0) := by
    rw [mfderiv_eq_fderiv]
    rfl
  exact (congrArg (fun L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) => L.IsInvertible) heq).mp hi

theorem actual_circle_in_base : sphere (0:ℂ) 1⊆
    markedBoundaryAnnulus Dov.placed.placed.child.delta := by
  intro z hz
  exact mem_thickening_iff.mpr ⟨z,hz,by simpa using Dov.placed.placed.child.delta_pos⟩

/-- All successful family/room hypotheses are supplied from the SAME real Xi.
Only the separately frozen generic theorem is temporarily explicit. -/
theorem sameGAnnularJetRoom_of_annular (hGeneric : annularNormalJetTarget) :
    sameGAnnularJetRoomTarget := by
  intro X _ _ _ _ cap g C P G hfree c β a S R U Dov
  obtain ⟨J⟩ := hGeneric Dov.coordinates
    (markedBoundaryAnnulus Dov.placed.placed.child.delta)
    Dov.placed.placed.child.radius (sphere (0:ℂ) 1)
    (Dov.tube.base ×ˢ ball (0:ℂ) Dov.tube.radius)
    isOpen_thickening Dov.placed.placed.child.radius_pos
    (actual_xi_smooth Dov) Dov.zero (actual_xi_native_invertible Dov)
    (isCompact_sphere (0:ℂ) 1) (actual_circle_in_base Dov)
    (Dov.tube.base_open.prod isOpen_ball)
    (by rintro _ ⟨z,hz,rfl⟩;exact ⟨Dov.tube.source_contains hz,mem_ball_self Dov.tube.radius_pos⟩)
  refine ⟨{
    jet := J
    physical_joint_smooth := ?_
    physical_open_embedding := ?_
    physical_in_U := ?_
    physical_zero := ?_
    physical_initial := ?_
    physical_terminal := ?_
  }⟩
  · have hcoord : ContMDiffOn 𝓘(ℝ,ℝ × (ℂ × ℂ)) ICoord ∞
        (annularJetFamily Dov.coordinates)
        (J.room.time ×ˢ (J.room.base ×ˢ ball (0:ℂ) J.room.radius)) :=
      J.room.joint_smooth.contMDiffOn
    have hsource : MapsTo (annularJetFamily Dov.coordinates)
        (J.room.time ×ˢ (J.room.base ×ˢ ball (0:ℂ) J.room.radius)) Dov.chart.source := by
      intro q hq
      rw [Dov.chart_source]
      exact J.room.image_in q.1 hq.1 hq.2
    have hh := Dov.chart.contMDiffOn.comp hcoord hsource
    simpa only [Dov.chart_map,Function.comp_def] using hh
  · intro t ht
    let F : (J.room.base ×ˢ ball (0:ℂ) J.room.radius) →
        (Dov.tube.base ×ˢ ball (0:ℂ) Dov.tube.radius) := fun p =>
      ⟨annularJetFamily Dov.coordinates (t,p.val),J.room.image_in t ht p.property⟩
    have hF : IsOpenEmbedding F := IsOpenEmbedding.of_comp F
      (Dov.tube.base_open.prod isOpen_ball).isOpenEmbedding_subtypeVal (J.room.open_embedding t ht)
    have hh := Dov.tube.open_embedding.comp hF
    change IsOpenEmbedding (fun p : J.room.base ×ˢ ball (0:ℂ) J.room.radius =>
      G.jets.free.H (annularJetFamily Dov.coordinates (t,p.val))) at hh
    rw [hfree] at hh
    exact hh
  · intro t ht p hp
    have hh := Dov.tube.image_in (J.room.image_in t ht hp)
    change G.jets.free.H (annularJetFamily Dov.coordinates (t,p))∈U at hh
    rw [hfree] at hh
    exact hh
  · intro t ht z hz
    rw [J.room.zero t ht z hz]
    have hzTube := (J.room.image_in t ht
      (show (z,(0:ℂ))∈J.room.base ×ˢ ball (0:ℂ) J.room.radius from
        ⟨hz,mem_ball_self J.room.radius_pos⟩)).1
    change (annularJetFamily Dov.coordinates (t,(z,0))).1∈Dov.tube.base at hzTube
    rw [J.room.zero t ht z hz] at hzTube
    have hh := Dov.tube.zero z hzTube
    change G.jets.free.H (z,0)=cap z at hh
    rw [hfree] at hh
    exact hh
  · intro p _
    rw [J.initial]
  · intro p hp
    rw [J.terminal]
    exact Dov.physical p ⟨J.room.base_old hp.1,
      ball_subset_ball J.room.radius_lt.le hp.2⟩

end Poincare4D.ActualSameGAnnularJetRoom
#print axioms Poincare4D.ActualSameGAnnularJetRoom.sameGAnnularJetRoom_of_annular
