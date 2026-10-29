import LeftRightAnnularOverlapCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalResidualPlumbingOverlap
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion
open ActualOriginalFiniteMixedPlumbing ActualOriginalFiniteSelfPlumbing
open ActualOriginalJointPlumbing ActualOriginalJointResidual ActualOriginalJointWholeSource
open ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes

/-- Every original source-circle containment is supplied by the actual whole
residual/cell boundary equality. SAME D/J/model for every original branch. -/
theorem actual_all_annular_overlaps {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C)
    (D : ResidualTubePair cap g S C J) (hSource : ResidualSourceBoundary J) : AllAnnularOverlaps D := by
  have hCapSrc (i : JointIndex cap g S C) : allCapBoundary J i⊆capResidual J := by
    intro z hz
    have hpre : z∈capResidual J∩cap ⁻¹' jointCells J.mixed J.capSelf J.opposingSelf i := by
      rw [(hSource i).1]
      exact hz
    exact hpre.1
  have hGSrc (i : JointIndex cap g S C) : allOpposingBoundary J i⊆opposingResidual J := by
    intro z hz
    have hpre : z∈opposingResidual J∩g ⁻¹' jointCells J.mixed J.capSelf J.opposingSelf i := by
      rw [(hSource i).2]
      exact hz
    exact hpre.1
  refine ⟨?_,?_,?_⟩
  · intro p
    constructor
    · apply leftAnnularOverlapTarget_holds X _ _ _ _ _ _ _ (J.mixed.localData p)
        S D.capFamily (capResidual J) D.capAmbient D.capTube
      exact hCapSrc (Sum.inl p)
    · apply rightAnnularOverlapTarget_holds X _ _ _ _ _ _ _ (J.mixed.localData p)
        C D.opposingFamily (opposingResidual J) D.opposingAmbient D.opposingTube
      exact hGSrc (Sum.inl p)
  · intro q
    constructor
    · apply leftAnnularOverlapTarget_holds X _ _ _ _ _ _ _ (J.capSelf.localData q).localData
        S D.capFamily (capResidual J) D.capAmbient D.capTube
      intro z hz
      exact hCapSrc (Sum.inr (Sum.inl q)) (Or.inl hz)
    · apply rightAnnularOverlapTarget_holds X _ _ _ _ _ _ _ (J.capSelf.localData q).localData
        S D.capFamily (capResidual J) D.capAmbient D.capTube
      intro z hz
      exact hCapSrc (Sum.inr (Sum.inl q)) (Or.inr hz)
  · intro q
    constructor
    · apply leftAnnularOverlapTarget_holds X _ _ _ _ _ _ _ (J.opposingSelf.localData q).localData
        C D.opposingFamily (opposingResidual J) D.opposingAmbient D.opposingTube
      intro z hz
      exact hGSrc (Sum.inr (Sum.inr q)) (Or.inl hz)
    · apply rightAnnularOverlapTarget_holds X _ _ _ _ _ _ _ (J.opposingSelf.localData q).localData
        C D.opposingFamily (opposingResidual J) D.opposingAmbient D.opposingTube
      intro z hz
      exact hGSrc (Sum.inr (Sum.inr q)) (Or.inr hz)

end Poincare4D.ActualOriginalResidualPlumbingOverlap
#print axioms Poincare4D.ActualOriginalResidualPlumbingOverlap.actual_all_annular_overlaps
