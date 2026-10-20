import CurveAvoidingParallelBelt
import ActualBandAmbientEnds

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.CurveAvoidingParallelBelt
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres ProperJointHandles
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport
open FramedSphereTransport NormalTubeParallelTransversality ActualTubeParallelAmbientIsotopy
  OriginalSmoothSphereTubes

variable {P Y:Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  [TopologicalSpace Y] [ChartedSpace ℝ Y] [IsManifold 𝓘(ℝ,ℝ) ∞ Y] [CompactSpace Y]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U:Opens P} {g:CappedCylinder (U:Set P)→ℝ}
  {hg:ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {a b:ℝ} {R:RegularBand U g a b}
  {f₀:P→ℝ} {f₁:U→ℝ} {l u:ℝ} {N:Set (CappedCylinder (U:Set P))}
  {ι:Type} [Fintype ι]

/-- Actual original JointFamily/index-two belt consumer. ONE real small
parallel displacement avoids every given SAME-level original smooth curve,
is the exact ambient endpoint on EVERY old belt point, and the SAME real
ambient family fixes BOTH original physical ends pointwise. All tube-interior
geometry is supplied internally from actual F, not an input fixing certificate.
This does not produce the curves or transport across a critical level. -/
theorem exists_actual_joint_curve_avoiding_belt
    (F:JointFamily U g f₀ f₁ l u N)
    (p:{x:CappedCylinder (U:Set P)|g x∈Icc l u∧IsCriticalPointAt nativeModel g x})
    (hindex:F.interior.k p=2)
    (hs:g p.val+(handleRadius (indexTwoChart (F.interior.D p) hindex))^2/2∈Icc a b)
    (B:SmoothTransportFamily U g hg a b R) (t:ℝ) (ht:t∈Icc a b)
    {ε:ℝ} (hε:0<ε):
    let _:=bandLevelChartedSpace R hg t ht
    ∀(f:ι→Y→FullLevel U g t)
      (_hf:∀j,ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ (f j)),
      ∃a':NormalBall (handleRadius (indexTwoChart (F.interior.D p) hindex)),
        ‖a'.val‖<ε ∧ ‖a'.val‖<handleRadius (indexTwoChart (F.interior.D p) hindex)/4 ∧
        (∀v,actualBandAmbientBeltDiffeomorph (indexTwoChart (F.interior.D p) hindex) hs B t ht a' 1
          (bandBeltSphere (indexTwoChart (F.interior.D p) hindex) hs B t ht v)=
          actualBandParallelBeltSphere (indexTwoChart (F.interior.D p) hindex) hs B t ht a' v) ∧
        (∀j,Disjoint (range (fun v=>actualBandAmbientBeltDiffeomorph
          (indexTwoChart (F.interior.D p) hindex) hs B t ht a' 1
          (bandBeltSphere (indexTwoChart (F.interior.D p) hindex) hs B t ht v))) (range (f j))) ∧
        (∀τ x,x.val∈range (bottom (U:Set P))∪range (top (U:Set P))→
          actualBandAmbientBeltDiffeomorph (indexTwoChart (F.interior.D p) hindex) hs B t ht a' τ x=x) ∧
        ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) (𝓡∂ 4) ∞
          (fun z:FullLevel U g t×ℝ=>actualBandAmbientBeltDiffeomorph
            (indexTwoChart (F.interior.D p) hindex) hs B t ht a' z.2 z.1) := by
  let _:=bandLevelChartedSpace R hg t ht
  dsimp only
  intro f hf
  let D:=indexTwoChart (F.interior.D p) hindex
  let _:=bandLevelChartedSpace R hg (g p.val+(handleRadius D)^2/2) hs
  obtain ⟨a',ha',har,havoid⟩:=exists_small_curve_avoiding_parallel_belt
    (transportedTubeOpen (B.maps _ hs t ht) (beltTubeOpen U g D))
    (bandBeltTube D hs B t ht) (beltNormalRadius_pos D) f hf hε
  have hpoint:=actualBandAmbientBelt_endpoint D hs B t ht a' har
  refine ⟨a',ha',har,hpoint,?_,?_,actualBandAmbientBelt_joint_smooth D hs B t ht a'⟩
  · intro j
    have heq:(fun v=>actualBandAmbientBeltDiffeomorph D hs B t ht a' 1
        (bandBeltSphere D hs B t ht v))=actualBandParallelBeltSphere D hs B t ht a':=funext hpoint
    rw [heq]
    exact havoid j
  · intro τ x hx
    exact actualJointBandAmbientBelt_fixes_ends B t ht F p hindex hs a' τ x hx

end Poincare4D.CurveAvoidingParallelBelt
