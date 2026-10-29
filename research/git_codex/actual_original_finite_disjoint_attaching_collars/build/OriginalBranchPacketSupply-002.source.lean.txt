import OriginalFiniteCollarTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteCollars
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalJointPlumbing ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct
open ActualOriginalFootCell ActualOriginalAttachingCollar
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

theorem selected_packet_from_actual_ready
    {f g d : ℂ → X} {A B S R : Set ℂ} {U : Set X} {x y center : ℂ} {q : X}
    {F : FullDiskNormalFamily d S} {T : SubcoreTube F R U} {side : Bool}
    (P : IsolatedMixedPlumbing f g A B x y q)
    (hA : Nonempty (AnnularOverlap F T P.plumbing.normalForm.chart P.neighborhood center
      P.plumbing.radius P.plumbing.normalForm.radius side))
    (hN : ∀ A : AnnularOverlap F T P.plumbing.normalForm.chart P.neighborhood center
      P.plumbing.radius P.plumbing.normalForm.radius side,ActualNormalReady A)
    (hF : ∀ A : AnnularOverlap F T P.plumbing.normalForm.chart P.neighborhood center
      P.plumbing.radius P.plumbing.normalForm.radius side,ActualFootReady A)
    (hP : ∀ A : AnnularOverlap F T P.plumbing.normalForm.chart P.neighborhood center
      P.plumbing.radius P.plumbing.normalForm.radius side,ActualProductReady A)
    (hC : ∀ A : AnnularOverlap F T P.plumbing.normalForm.chart P.neighborhood center
      P.plumbing.radius P.plumbing.normalForm.radius side,ActualCellReady P A)
    (hL : ∀ A : AnnularOverlap F T P.plumbing.normalForm.chart P.neighborhood center
      P.plumbing.radius P.plumbing.normalForm.radius side,ActualCollarReady P A) :
    Nonempty (SelectedBranchPacket P F T center side) := by
  obtain ⟨ann⟩ := hA
  obtain ⟨n,hn⟩ := hN ann
  obtain ⟨foot,⟨loop⟩⟩ := hF ann n hn
  obtain ⟨k⟩ := hP ann n hn foot loop
  obtain ⟨⟨c⟩,⟨o⟩⟩ := hC ann n hn foot loop k
  obtain ⟨l⟩ := hL ann n hn foot loop k c o
  exact ⟨{
    annular := ann
    normal := n
    native := hn
    foot := foot
    loop := loop
    product := k
    cell := c
    overlap := o
    collar := l }⟩

/-- Actual old existence data are used, not a vacuous universal. EVERY selected
original dependent branch is retained, including both actual self source domains. -/
theorem actual_original_branch_packets
    {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
    (D : ResidualTubePair cap g S C J)
    (hA : AllAnnularOverlaps D) (hN : AllOriginalNormalTransitions D)
    (hF : AllOriginalFootLoops D) (hP : AllOriginalFootProducts D)
    (hC : AllOriginalFootCells D) (hL : AllOriginalAttachingCollars D) :
    Nonempty (∀ i : BranchIndex cap g S C,BranchPacket D i) := by
  classical
  have hEach : ∀ i : BranchIndex cap g S C,Nonempty (BranchPacket D i) := by
    rintro ⟨(p|q|q),b⟩ <;> cases b
    · exact selected_packet_from_actual_ready (J.mixed.localData p)
        (hA.1 p).1 (hN.1 p).1 (hF.1 p).1 (hP.1 p).1 (hC.1 p).1 (hL.1 p).1
    · exact selected_packet_from_actual_ready (J.mixed.localData p)
        (hA.1 p).2 (hN.1 p).2 (hF.1 p).2 (hP.1 p).2 (hC.1 p).2 (hL.1 p).2
    · exact selected_packet_from_actual_ready (J.capSelf.localData q).localData
        (hA.2.1 q).1 (hN.2.1 q).1 (hF.2.1 q).1 (hP.2.1 q).1 (hC.2.1 q).1 (hL.2.1 q).1
    · exact selected_packet_from_actual_ready (J.capSelf.localData q).localData
        (hA.2.1 q).2 (hN.2.1 q).2 (hF.2.1 q).2 (hP.2.1 q).2 (hC.2.1 q).2 (hL.2.1 q).2
    · exact selected_packet_from_actual_ready (J.opposingSelf.localData q).localData
        (hA.2.2 q).1 (hN.2.2 q).1 (hF.2.2 q).1 (hP.2.2 q).1 (hC.2.2 q).1 (hL.2.2 q).1
    · exact selected_packet_from_actual_ready (J.opposingSelf.localData q).localData
        (hA.2.2 q).2 (hN.2.2 q).2 (hF.2.2 q).2 (hP.2.2 q).2 (hC.2.2 q).2 (hL.2.2 q).2
  exact ⟨fun i => Classical.choice (hEach i)⟩

end Poincare4D.ActualOriginalFiniteCollars
#print axioms Poincare4D.ActualOriginalFiniteCollars.actual_original_branch_packets
