import OriginalNormalCollapseMain
import OriginalSphereIdentificationConsumer

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalNormalTubeCollapse
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport
open FramedSphereTransport TransverseSphereIntersections NormalTubeParallelTransversality
open ManifoldRelativeImmersion
open CleanSphereArcs ActualWhitneyCircle WholeWhitneyCollar ActualMatchedWhitneyCollar
open OpenEqOnWhitneyCollar ActualEndpointIntersectionCoefficients
open ActualSphereCoorientationIndex CanonicalSphereArcNormal ActualEndpointWhitneyDeterminants
open ActualNativeOrientationNextSpec ActualOriginalSphereIdentification
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace


open ActualWhitneyMeetingEndpointSignComparison ActualTransverseSphereCornerChart


/-- Actual original Morse-band sphere maps, one target fixed before ALL original parallel values,
with complete physical incidence and real finite-chart derivative identities. No signed count/degree is assigned. -/
theorem actual_original_band_collapse_consumer :
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (a b : ℝ)
    (R : RegularBand U g a b) (c₂ c₃ : ℝ)
    (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g)
    (h₂ : c₂+(handleRadius D₂)^2/2 ∈ Icc a b)
    (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
    (h₃ : c₃-handleHeight D₃ ∈ Icc a b)
    (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t∈Icc a b),
    let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
    let _ := bandLevelChartedSpace R hg (c₃-handleHeight D₃) h₃
    let _ := bandLevelChartedSpace R hg t ht
    let _ : IsManifold JFour ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
      (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
    let _O := transportedTubeOpen (B.maps _ h₂ t ht) (beltTubeOpen U g D₂)
    let _T := bandBeltTube D₂ h₂ B t ht
    let Q := transportedTubeOpen (B.maps _ h₃ t ht) (attachingTubeOpen U g D₃)
    let S := bandAttachingTube D₃ h₃ B t ht
    let z₃ : NormalBall (handleRadius D₃) := ⟨0,by simpa using beltNormalRadius_pos D₃⟩
    ∃ e : OnePoint (NormalBall (handleRadius D₃)) ≃ₜ CleanSphereArcs.SphereTwo,
      ∀ v : NormalBall (handleRadius D₂),
      let f := originalParallelBeltFamily D₂ h₂ B t ht v
      let k := originalAttachingFamily D₃ h₃ B t ht
      ∃ G : C(CleanSphereArcs.SphereTwo,CleanSphereArcs.SphereTwo),
        (∀ z,G z=e (normalTubeCollapse Q S (f z))) ∧
        G ⁻¹' {e (z₃ : OnePoint (NormalBall (handleRadius D₃)))}={z | f z∈range k} ∧
        range f ∩ range k=f '' (G ⁻¹' {e (z₃ : OnePoint (NormalBall (handleRadius D₃)))}) ∧
        ∀ z,f z∈Q →
          (normalCollapseRead Q S z₃ ∘ f)=ᶠ[𝓝 z](ambientNormal Q S ∘ f) ∧
          mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) (normalCollapseRead Q S z₃ ∘ f) z=
            mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) (ambientNormal Q S ∘ f) z := by
  intro P _ _ _ _ U g hg a b R c₂ c₃ D₂ h₂ D₃ h₃ B t ht
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg (c₃-handleHeight D₃) h₃
  let _ := bandLevelChartedSpace R hg t ht
  let _ : IsManifold JFour ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
    (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
  let _O := transportedTubeOpen (B.maps _ h₂ t ht) (beltTubeOpen U g D₂)
  let _T := bandBeltTube D₂ h₂ B t ht
  let Q := transportedTubeOpen (B.maps _ h₃ t ht) (attachingTubeOpen U g D₃)
  let S := bandAttachingTube D₃ h₃ B t ht
  let z₃ : NormalBall (handleRadius D₃) := ⟨0,by simpa using beltNormalRadius_pos D₃⟩
  obtain ⟨e,he⟩ := original_collapsed_sphere_consumer Q S z₃
  refine ⟨e,?_⟩
  intro v
  let f := originalParallelBeltFamily D₂ h₂ B t ht v
  let k := originalAttachingFamily D₃ h₃ B t ht
  obtain ⟨F,G,hF,hG,hfibre,hphysical⟩ := he f
  have hk : range k=range (bandAttachingSphere D₃ h₃ B t ht) := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨cellBoundary3Sphere.symm z,rfl⟩
    · rintro ⟨u,rfl⟩
      refine ⟨cellBoundary3Sphere u,?_⟩
      change bandAttachingSphere D₃ h₃ B t ht (cellBoundary3Sphere.symm (cellBoundary3Sphere u))=_
      rw [cellBoundary3Sphere.symm_apply_apply]
  have hrange : range (sliceMap Q S z₃)=range k := by
    rw [metric_original_slice_range]
    have hz : normalSlice Q S z₃=bandAttachingSphere D₃ h₃ B t ht := by
      change tubeZeroSphere (beltNormalRadius_pos D₃) Q S=_
      exact bandAttachingTube_zero_section D₃ h₃ B t ht
    rw [hz]
    exact hk.symm
  refine ⟨G,?_,?_,?_,?_⟩
  · intro z
    rw [hG,hF]
  · simpa only [hrange] using hfibre
  · simpa only [hrange] using hphysical
  · intro z hz
    have hlocal : (normalCollapseRead Q S z₃ ∘ f)=ᶠ[𝓝 z](ambientNormal Q S ∘ f) :=
      (normalCollapseRead_germ Q S z₃ (f z) hz).comp_tendsto (f.continuous.continuousAt (x:=z))
    exact ⟨hlocal,hlocal.mfderiv_eq⟩

end Poincare4D.ActualOriginalNormalTubeCollapse
#print axioms Poincare4D.ActualOriginalNormalTubeCollapse.actual_original_band_collapse_consumer
