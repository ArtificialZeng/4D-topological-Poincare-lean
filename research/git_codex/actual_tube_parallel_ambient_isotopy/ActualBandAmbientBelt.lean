import AmbientTransverseParallelSlices

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualTubeParallelAmbientIsotopy
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport OriginalSmoothSphereTubes
open FramedSphereTransport TransverseSphereIntersections NormalTubeParallelTransversality

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {a b : ℝ}
  {R : RegularBand U g a b} {c₂ c₃ : ℝ}
  (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g)
  (h₂ : c₂+(handleRadius D₂)^2/2∈Icc a b)
  (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
  (h₃ : c₃-handleHeight D₃∈Icc a b)
  (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t∈Icc a b)

/-- A genuine ambient diffeomorphism of the SAME original full level,
using the actual D₂ tube and the SAME produced smooth regular-band maps. -/
def actualBandAmbientBeltDiffeomorph (a' : NormalBall (handleRadius D₂)) (τ : ℝ) :
    let _ := bandLevelChartedSpace R hg t ht
    FullLevel U g t ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ FullLevel U g t := by
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg t ht
  exact actualTubeAmbientDiffeomorph
    (transportedTubeOpen (B.maps _ h₂ t ht) (beltTubeOpen U g D₂))
    (bandBeltTube D₂ h₂ B t ht) (beltNormalRadius_pos D₂) a'.val τ

/-- The actual original full-level isotopy is jointly smooth, including
across the edge of the original transported normal tube. -/
theorem actualBandAmbientBelt_joint_smooth (a' : NormalBall (handleRadius D₂)) :
    let _ := bandLevelChartedSpace R hg t ht
    ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) (𝓡∂ 4) ∞
      (fun p : FullLevel U g t×ℝ=>actualBandAmbientBeltDiffeomorph D₂ h₂ B t ht a' p.2 p.1) := by
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg t ht
  exact actualTubeAmbientDiffeomorph_joint_smooth
    (transportedTubeOpen (B.maps _ h₂ t ht) (beltTubeOpen U g D₂))
    (bandBeltTube D₂ h₂ B t ht) (beltNormalRadius_pos D₂) a'.val

/-- The actual ambient endpoint takes the ENTIRE old transported belt sphere
to the proved NEW parallel sphere; these maps are not silently identified. -/
theorem actualBandAmbientBelt_endpoint (a' : NormalBall (handleRadius D₂))
    (ha' : ‖a'.val‖<handleRadius D₂/4) (u : CellBoundary 3) :
    let _ := bandLevelChartedSpace R hg t ht
    actualBandAmbientBeltDiffeomorph D₂ h₂ B t ht a' 1 (bandBeltSphere D₂ h₂ B t ht u)=
      actualBandParallelBeltSphere D₂ h₂ B t ht a' u := by
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg t ht
  have hzero := congrFun (bandBeltTube_zero_section D₂ h₂ B t ht) u
  rw [←hzero]
  exact actualTubeAmbientDiffeomorph_one_zero
    (transportedTubeOpen (B.maps _ h₂ t ht) (beltTubeOpen U g D₂))
    (bandBeltTube D₂ h₂ B t ht) (beltNormalRadius_pos D₂) a' ha' u

/-- Original-D/B ambient realization plus genuine transverse finite meetings.
No desired ambient map, transversality, rank or regular normal value is input. -/
theorem exists_actual_band_ambient_transverse_belt {ε : ℝ} (hε : 0<ε) :
    let _ := bandLevelChartedSpace R hg t ht
    let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
      (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
    ∃a' : NormalBall (handleRadius D₂),‖a'.val‖<ε ∧ ‖a'.val‖<handleRadius D₂/4 ∧
      (∀u,actualBandAmbientBeltDiffeomorph D₂ h₂ B t ht a' 1 (bandBeltSphere D₂ h₂ B t ht u)=
        actualBandParallelBeltSphere D₂ h₂ B t ht a' u) ∧
      (∀u v (h : actualBandParallelBeltSphere D₂ h₂ B t ht a' u=bandAttachingSphere D₃ h₃ B t ht v),
        MeetTransverseAt (actualBandParallelBeltSphere D₂ h₂ B t ht a')
          (bandAttachingSphere D₃ h₃ B t ht) u v h) ∧
      {q : CellBoundary 3×CellBoundary 3 |
        actualBandParallelBeltSphere D₂ h₂ B t ht a' q.1=bandAttachingSphere D₃ h₃ B t ht q.2}.Finite ∧
      (range (actualBandParallelBeltSphere D₂ h₂ B t ht a')∩range (bandAttachingSphere D₃ h₃ B t ht)).Finite := by
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  let _ := bandLevelChartedSpace R hg t ht
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
    (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
  obtain ⟨a',ha',htrans,hparam,hpoints⟩ := exists_actual_band_transverse_belt_slice
    D₂ h₂ D₃ h₃ B t ht (lt_min hε (by linarith [beltNormalRadius_pos D₂] : 0<handleRadius D₂/4))
  have har := ha'.trans_le (min_le_right ε (handleRadius D₂/4))
  exact ⟨a',ha'.trans_le (min_le_left ε (handleRadius D₂/4)),har,
    actualBandAmbientBelt_endpoint D₂ h₂ B t ht a' har,htrans,hparam,hpoints⟩

end Poincare4D.ActualTubeParallelAmbientIsotopy
