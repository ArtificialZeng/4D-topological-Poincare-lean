import NativeRoundPositionCore
import OriginalExitMain
import RoundExitRegularityRaw

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualNativeRoundPositionProducer
open ActualRoundMixedTransport ActualNativeStartData ActualOriginalRoundStartAssembly
open ActualNativeExitData ActualRoundExitRegularity ActualRoundExitGerm
open ManifoldArcRealization.FiniteFamilyDiskClearing
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualImmersionSelfPairs SameRichCollarGenericDisk
open ActualCollarImmersionBridge NormalTubeParallelTransversality
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The unchanged original sphere has empty multiple-point exceptional set.
Its whole-source uniqueness follows from the actual normal-slice embedding. -/
theorem originalSphereMap_normal
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {r : ℝ} (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O) (a : NormalBall r) :
    ∃ A : Set (CellBoundary 3), A.Finite ∧
      (∀ x ∉ A, ∀ y, originalSphereMap O T a y = originalSphereMap O T a x → y = x) ∧
      ∀ x ∈ A, CoreNormalImmersionAtlas.DifferentialNormalComplement.DoubleDifferentialData
        (originalSphereMap O T a) (originalSphereMap O T a x) := by
  refine ⟨∅, finite_empty, ?_, ?_⟩
  · intro x _ y h
    exact (normalSlice_closedEmbedding O T a).injective h
  · intro x hx
    exact False.elim hx

/-- Same original inputs, same prepared beta and alpha, actual StartData at all
interior hits, and the genuine original lower ExitData give Position on JFour.
No successful Position or endpoint data is supplied as a premise. -/
theorem nativeRoundPreparedPositionTarget_holds : nativeRoundPreparedPositionTarget := by
  intro X _ _ _ _ r s O T Q S a b A gammaL gammaR E W F N B hrich f g hf hg harc
  obtain ⟨V, Bnew, hV, hfront, hVK, hVKnew, hEq, hrep, hpos, hleft, hright,
    α, hc, hs, he, ha, hδ, hefin, hδs, hregular, hhits, havoid, hstarts⟩ :=
    originalRoundStartDataTarget_holds
      X r s O T Q S a b A gammaL gammaR E W F N B hrich f g hf hg harc
  have halpha := (ha (-Complex.I) (sphere_subset_closedBall lower_exit_sphere)
    lower_exit_not_corner).1
  obtain ⟨dexit, _, _, _⟩ := actual_original_round_exit_data Bnew hrich α hs he halpha
    univ isOpen_univ (mem_univ _)
  obtain ⟨hq, hqe, _, _⟩ := actual_fixed_round_exit_regularity
    X r s O T Q S a b A W.collar F N Bnew α hs he (fun z hz hcorner => (ha z hz hcorner).1)
  have hposition : Position (I:=sphereComplexModel) (J:=JFour) (originalSphereMap O T a)
      (roundDiskMap Bnew.beta α) (roundExceptionSet (roundDiskMap Bnew.beta α)) (-Complex.I) := by
    refine { smooth := originalSphereMap_smooth O T a
             immersion := originalSphereMap_immersion O T a
             proper := originalSphereMap_proper O T a
             normal := originalSphereMap_normal O T a
             finite_hits := hhits
             interior := ?_
             exit := ⟨dexit⟩ }
    intro z hz
    refine ⟨havoid z hz.1 hz.2, ?_⟩
    obtain ⟨x, hx⟩ := hz.2
    obtain ⟨d, _⟩ := hstarts z hz.1 x hx
    exact ⟨d⟩
  exact ⟨V, Bnew, hV, hfront, hVK, hVKnew, hEq, hrep, hpos, hleft, hright,
    α, hc, hs, he, ha, hδ, hefin, hδs, hregular, hhits, havoid, hposition, hq, hqe⟩

end Poincare4D.ActualNativeRoundPositionProducer
#print axioms Poincare4D.ActualNativeRoundPositionProducer.nativeRoundPreparedPositionTarget_holds
