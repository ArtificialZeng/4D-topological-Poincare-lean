import OpenNormalFrameTransport
import ActualMovedBeltCriticalCrossing
import CanonicalComplementDiffeomorph

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualMovedBeltCriticalFraming
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport OriginalSmoothSphereTubes
open FramedSphereTransport ActualTubeParallelAmbientIsotopy ActualCommonLevelNext
open OpenSubsetNormalFrames

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {a b c₂ cQ : ℝ}
  {R : RegularBand U g a b}
  (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g)
  (h₂ : c₂+(handleRadius D₂)^2/2∈Icc a b)
  (Dq : MorseChart 5 2 two_le_five cQ fiveModel g)
  (hq : cQ-handleHeight Dq∈Icc a b)
  (B : SmoothTransportFamily U g hg a b R)

/-- Smoothness of the literal prior-band belt after its SAME actual ambient
endpoint. No parallel-slice replacement or smallness certificate is used. -/
theorem movedBeltAtNext_smooth (a' : NormalBall (handleRadius D₂)) :
    let _ := bandLevelChartedSpace R hg (cQ-handleHeight Dq) hq
    ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (movedBeltAtNext D₂ h₂ Dq hq B a') := by
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg (cQ-handleHeight Dq) hq
  exact (actualBandAmbientBeltDiffeomorph D₂ h₂ B _ hq a' 1).contMDiff.comp
    (bandBeltSphere_smooth D₂ h₂ B _ hq)

theorem movedBeltAtNext_closedEmbedding (a' : NormalBall (handleRadius D₂)) :
    IsClosedEmbedding (movedBeltAtNext D₂ h₂ Dq hq B a') := by
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg (cQ-handleHeight Dq) hq
  exact (actualBandAmbientBeltDiffeomorph D₂ h₂ B _ hq a' 1).toHomeomorph.isClosedEmbedding.comp
    (bandBeltSphere_closedEmbedding D₂ h₂ B _ hq)

/-- The actual old normal quotient frame is pushed through the SAME smooth
ambient endpoint with true tangent-bundle continuity; no target frame input. -/
def movedBeltAtNext_frame (a' : NormalBall (handleRadius D₂)) :
    let _ := bandLevelChartedSpace R hg (cQ-handleHeight Dq) hq
    let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g (cQ-handleHeight Dq)) :=
      actualFullLevel_isManifold U g hg _ (bandInteriorRegular R _ hq)
        (bandBottomRegular R _ hq) (bandTopRegular R _ hq)
    ContinuousNormalFrame (movedBeltAtNext D₂ h₂ Dq hq B a') := by
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg (cQ-handleHeight Dq) hq
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g (cQ-handleHeight Dq)) :=
    actualFullLevel_isManifold U g hg _ (bandInteriorRegular R _ hq)
      (bandBottomRegular R _ hq) (bandTopRegular R _ hq)
  exact transportContinuousNormalFrame
    (actualBandAmbientBeltDiffeomorph D₂ h₂ B _ hq a' 1)
    (bandBeltSphere D₂ h₂ B _ hq)
    (bandBeltSphere_smooth D₂ h₂ B _ hq) (bandBeltFrame D₂ h₂ B _ hq)

section OpenImage
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace (EuclideanHalfSpace 4) X] [ChartedSpace (EuclideanHalfSpace 4) Y]
  [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡∂ 4) ∞ Y] [T2Space Y]

/-- A sphere lying in an actual open diffeomorphism domain has a smooth,
closed embedded WHOLE-target image and an actual target normal quotient frame. -/
theorem framed_sphere_image_between_opens (O : Opens X) (V : Opens Y)
    (E : O ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ V)
    (e : CellBoundary 3→X) (he : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e)
    (hinj : Injective e) (hsource : ∀u,e u∈O) (C : ContinuousNormalFrame e) :
    let e' : CellBoundary 3→Y := fun u=>(E ⟨e u,hsource u⟩).val
    ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e' ∧ IsClosedEmbedding e' ∧
      Nonempty (ContinuousNormalFrame e') := by
  let eO : CellBoundary 3→O := fun u=>⟨e u,hsource u⟩
  have heO : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ eO :=
    (ContMDiff.subtypeVal_comp_iff O eO).mp he
  have hs : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞
      (fun u : CellBoundary 3=>(E (eO u)).val) :=
    (contMDiff_subtype_val (I:=𝓡∂ 4) (U:=V)).comp (E.contMDiff.comp heO)
  have hi : Injective (fun u : CellBoundary 3=>(E (eO u)).val) := by
    intro u v huv
    apply hinj
    have hE : E (eO u)=E (eO v) := Subtype.ext huv
    exact congrArg Subtype.val (E.injective hE)
  let u₀ : CellBoundary 3 := ⟨EuclideanSpace.single 0 1,by simp⟩
  exact ⟨hs,hs.continuous.isClosedEmbedding hi,
    ⟨transportFrameBetweenOpens O V (eO u₀) (E (eO u₀)) E e he hsource C⟩⟩
end OpenImage

end Poincare4D.ActualMovedBeltCriticalFraming
