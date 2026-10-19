import ActualBandBeltTube
import ActualBandAttachingTube

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.FramedSphereTransport
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport
open OriginalSmoothSphereTubes CountableMorseSupplier

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {a b : ℝ} {R : RegularBand U g a b}
  (B : SmoothTransportFamily U g hg a b R)

/-- All actual transported belt geometry uses the SAME band diffeomorphism,
the same old source sphere and the same original normal coordinates. -/
def HasBandBeltFramedTransport {c : ℝ} (D : MorseChart 5 2 two_le_five c fiveModel g)
    (hs : c+(handleRadius D)^2/2∈Icc a b) (t : ℝ) (ht : t∈Icc a b) : Prop :=
  let _ := bandLevelChartedSpace R hg (c+(handleRadius D)^2/2) hs
  let _ := bandLevelChartedSpace R hg t ht
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
    (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
  ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (bandBeltSphere D hs B t ht) ∧
  IsClosedEmbedding (bandBeltSphere D hs B t ht) ∧
  Nonempty (ContinuousNormalFrame (bandBeltSphere D hs B t ht)) ∧
  Nonempty (NormalSphereProduct (handleRadius D) ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯
    transportedTubeOpen (B.maps _ hs t ht) (beltTubeOpen U g D)) ∧
  tubeZeroSphere (beltNormalRadius_pos D)
    (transportedTubeOpen (B.maps _ hs t ht) (beltTubeOpen U g D)) (bandBeltTube D hs B t ht)=
      bandBeltSphere D hs B t ht

/-- Exact index-three original attaching-sphere counterpart. -/
def HasBandAttachingFramedTransport {c : ℝ} (D : MorseChart 5 3 three_le_five c fiveModel g)
    (hs : c-handleHeight D∈Icc a b) (t : ℝ) (ht : t∈Icc a b) : Prop :=
  let _ := bandLevelChartedSpace R hg (c-handleHeight D) hs
  let _ := bandLevelChartedSpace R hg t ht
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
    (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
  ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (bandAttachingSphere D hs B t ht) ∧
  IsClosedEmbedding (bandAttachingSphere D hs B t ht) ∧
  Nonempty (ContinuousNormalFrame (bandAttachingSphere D hs B t ht)) ∧
  Nonempty (NormalSphereProduct (handleRadius D) ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯
    transportedTubeOpen (B.maps _ hs t ht) (attachingTubeOpen U g D)) ∧
  tubeZeroSphere (beltNormalRadius_pos D)
    (transportedTubeOpen (B.maps _ hs t ht) (attachingTubeOpen U g D)) (bandAttachingTube D hs B t ht)=
      bandAttachingSphere D hs B t ht

variable [T2Space P]

theorem has_band_belt_framed_transport {c : ℝ}
    (D : MorseChart 5 2 two_le_five c fiveModel g)
    (hs : c+(handleRadius D)^2/2∈Icc a b) (t : ℝ) (ht : t∈Icc a b) :
    HasBandBeltFramedTransport B D hs t ht := by
  let _ := bandLevelChartedSpace R hg (c+(handleRadius D)^2/2) hs
  let _ := bandLevelChartedSpace R hg t ht
  let _ : IsManifold (𝓡∂ 4) ∞ (BeltLevel D) := actualFullLevel_isManifold U g hg _
    (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs)
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
    (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
  exact ⟨bandBeltSphere_smooth D hs B t ht,bandBeltSphere_closedEmbedding D hs B t ht,
    ⟨bandBeltFrame D hs B t ht⟩,⟨bandBeltTube D hs B t ht⟩,bandBeltTube_zero_section D hs B t ht⟩

theorem has_band_attaching_framed_transport {c : ℝ}
    (D : MorseChart 5 3 three_le_five c fiveModel g)
    (hs : c-handleHeight D∈Icc a b) (t : ℝ) (ht : t∈Icc a b) :
    HasBandAttachingFramedTransport B D hs t ht := by
  let _ := bandLevelChartedSpace R hg (c-handleHeight D) hs
  let _ := bandLevelChartedSpace R hg t ht
  let _ : IsManifold (𝓡∂ 4) ∞ (AttachingLevel D) := actualFullLevel_isManifold U g hg _
    (bandInteriorRegular R _ hs) (bandBottomRegular R _ hs) (bandTopRegular R _ hs)
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
    (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
  exact ⟨bandAttachingSphere_smooth D hs B t ht,bandAttachingSphere_closedEmbedding D hs B t ht,
    ⟨bandAttachingFrame D hs B t ht⟩,⟨bandAttachingTube D hs B t ht⟩,
    bandAttachingTube_zero_section D hs B t ht⟩

/-- Original-g terminal internally supplies the SAME actual smooth dynamics
for all original index-two/index-three spheres and whole normal tubes.
No desired target frame, rank, flow, or transported tube is an input. -/
theorem exists_actual_framed_band_transport
    (hsub : ∀c : ℝ,IsCompact {x : CappedCylinder (U:Set P) | g x≤c}) :
    ∃B : SmoothTransportFamily U g hg a b R,
      (∀c (D : MorseChart 5 2 two_le_five c fiveModel g)
        (hs : c+(handleRadius D)^2/2∈Icc a b) t (ht : t∈Icc a b),
          HasBandBeltFramedTransport B D hs t ht) ∧
      (∀c (D : MorseChart 5 3 three_le_five c fiveModel g)
        (hs : c-handleHeight D∈Icc a b) t (ht : t∈Icc a b),
          HasBandAttachingFramedTransport B D hs t ht) := by
  obtain ⟨B⟩ := exists_actual_smooth_level_transport (R:=R) (hg:=hg) hsub
  exact ⟨B,fun _ => has_band_belt_framed_transport B,
    fun _ => has_band_attaching_framed_transport B⟩

/-- Original Morse-record interface; all transport dynamics and both kinds
of actual framed spheres are constructed, not supplied by the caller. -/
theorem exists_original_morse_framed_band_transport {f₀ : P→ℝ} {f₁ : U→ℝ}
    (A : OriginalMorseData U g f₀ f₁)
    (hreg : ∀x,g x∈Icc a b→¬IsCriticalPointAt nativeModel g x)
    (hBreg : ∀x,f₀ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg : ∀x,f₁ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    let R := originalRegularBand A hreg hBreg hTreg
    ∃B : SmoothTransportFamily U g A.smooth a b R,
      (∀c (D : MorseChart 5 2 two_le_five c fiveModel g)
        (hs : c+(handleRadius D)^2/2∈Icc a b) t (ht : t∈Icc a b),
          HasBandBeltFramedTransport B D hs t ht) ∧
      (∀c (D : MorseChart 5 3 three_le_five c fiveModel g)
        (hs : c-handleHeight D∈Icc a b) t (ht : t∈Icc a b),
          HasBandAttachingFramedTransport B D hs t ht) :=
  exists_actual_framed_band_transport A.sublevels

end Poincare4D.FramedSphereTransport
