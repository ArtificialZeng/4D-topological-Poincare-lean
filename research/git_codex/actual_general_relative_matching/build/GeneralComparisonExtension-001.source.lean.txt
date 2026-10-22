import GeneralRelativeMatchingTarget
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGeneralRelativeMatching
open ActualRelativeNormalCoordinates
open ActualNativeTwistFitting ActualPrescribedFramingConsumerSpec
open ActualSmoothNormalTrivialization ActualSmoothNormalQuotientBundle
open ActualWholeBoundaryInteger ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming ActualWhitneyCircle
open ActualWholeWhitneyBoundarySection ActualImmersionNormalFrame ActualNormalQuotientBundle
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open SameRichCollarGenericDisk ActualLowerWhitneyRepresentative CanonicalSphereArcNormal
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualNativeTwistRoom
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ→CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set (ℝ×ℝ)}
  {B : ProtectedGenericDisk W.collar F N}



open ActualRelativeNormalMatching
theorem general_comparison_extension
    (τ ε : ℝ) (heps : 0<ε)
    (hsource : ∀ q∈ClosedBoundaryTwistPatch.rectangle,
      ActualGlobalBoundaryTwistInsertion.sourceMap τ ε q∈complexLens)
    (U0 : Set ℂ) (g : ℂ→NormalMatrix)
    (hg : ContMDiffOn IPlane 𝓘(ℝ,NormalMatrix) ∞ g U0)
    (hAU : unchangedSource τ ε⊆U0) (hInv : ∀ z∈U0,Bijective (g z)) :
    ∃ f : ℂ→NormalMatrix,ContinuousOn f complexLens ∧
      EqOn f g (unchangedSource τ ε) ∧ ∀ z∈complexLens,Bijective (f z) := by
  obtain ⟨R,hR,hfix⟩ := ActualLensSourceComplementRetraction.lensComplementRetractionTarget_holds τ ε heps hsource
  let r : complexLens→ℂ := fun z=>(R z).val.val
  have hr : Continuous r := continuous_subtype_val.comp (continuous_subtype_val.comp hR)
  have hmem : ∀ z : complexLens,r z∈U0 := by
    intro z
    exact hAU ⟨(R z).val.property,(R z).property⟩
  have hgr : Continuous (fun z : complexLens=>g (r z)) :=
    hg.continuousOn.comp_continuous hr hmem
  let f : ℂ→NormalMatrix := fun z=>if hz : z∈complexLens then g (r ⟨z,hz⟩) else 0
  refine ⟨f,?_,?_,?_⟩
  · apply continuousOn_iff_continuous_restrict.mpr
    convert hgr using 1
    funext z
    simp [f,z.property]
  · intro z hz
    have hh := congrArg (fun p : ActualLensSourceComplementRetraction.OriginalComplement τ ε=>p.val.val)
      (hfix ⟨⟨z,hz.1⟩,hz.2⟩)
    dsimp only [f]
    rw [dite_eq_left hz.1]
    change g (r ⟨z,hz.1⟩)=g z
    exact congrArg g hh
  · intro z hz
    have hh := hInv (r ⟨z,hz⟩) (hmem ⟨z,hz⟩)
    simpa [f,hz] using hh

end Poincare4D.ActualGeneralRelativeMatching
