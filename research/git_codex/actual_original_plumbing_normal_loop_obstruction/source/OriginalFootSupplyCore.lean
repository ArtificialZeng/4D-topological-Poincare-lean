import OriginalFootNormalTarget
import FootLoopNativeCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalPlumbingNormalLoop
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing ActualOriginalFiniteSelfPlumbing
open ActualOriginalJointPlumbing ActualOriginalJointResidual
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition

/-- The old selected A/D are retained for ANY full-foot certificate with SAME
underlying coordinate function. No success input enters the original terminal. -/
theorem full_foot_ready {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {d : ℂ → X} {S R : Set ℂ} {U : Set X}
    {F : FullDiskNormalFamily d S} {T : SubcoreTube F R U}
    {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
    {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}
    (A : AnnularOverlap F T e N center r coordRadius right)
    (E : FullFootNormalData F e N center r coordRadius right) : ActualFootReady A := by
  intro D hD
  exact ⟨E,footLoopCertificateTarget_holds X d S R U F T e N center r coordRadius right A D hD E⟩

/-- ENTIRE old source feet, not only circles, are inside actual original sources.
Source-wide chart axes supply branch injection; SAME full families retain jets. -/
theorem all_original_foot_loops {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
    (D : ResidualTubePair cap g S C J) : AllOriginalFootLoops D := by
  refine ⟨?_,?_,?_⟩
  · intro p
    constructor
    · obtain ⟨E⟩ := fullFootNormalTarget_holds X _ _ _ _ _ _ _ (J.mixed.localData p)
        S false D.capFamily (fun _ hz => interior_subset (J.cap_feet_interior (Sum.inl p) hz))
      intro A
      exact full_foot_ready A E
    · obtain ⟨E⟩ := fullFootNormalTarget_holds X _ _ _ _ _ _ _ (J.mixed.localData p)
        C true D.opposingFamily (fun _ hz => interior_subset (J.opposing_feet_interior (Sum.inl p) hz))
      intro A
      exact full_foot_ready A E
  · intro q
    constructor
    · obtain ⟨E⟩ := fullFootNormalTarget_holds X _ _ _ _ _ _ _ (J.capSelf.localData q).localData
        S false D.capFamily (fun _ hz => interior_subset (J.cap_feet_interior (Sum.inr q) (Or.inl hz)))
      intro A
      exact full_foot_ready A E
    · obtain ⟨E⟩ := fullFootNormalTarget_holds X _ _ _ _ _ _ _ (J.capSelf.localData q).localData
        S true D.capFamily (fun _ hz => interior_subset (J.cap_feet_interior (Sum.inr q) (Or.inr hz)))
      intro A
      exact full_foot_ready A E
  · intro q
    constructor
    · obtain ⟨E⟩ := fullFootNormalTarget_holds X _ _ _ _ _ _ _ (J.opposingSelf.localData q).localData
        C false D.opposingFamily (fun _ hz => interior_subset (J.opposing_feet_interior (Sum.inr q) (Or.inl hz)))
      intro A
      exact full_foot_ready A E
    · obtain ⟨E⟩ := fullFootNormalTarget_holds X _ _ _ _ _ _ _ (J.opposingSelf.localData q).localData
        C true D.opposingFamily (fun _ hz => interior_subset (J.opposing_feet_interior (Sum.inr q) (Or.inr hz)))
      intro A
      exact full_foot_ready A E

end Poincare4D.ActualOriginalPlumbingNormalLoop
