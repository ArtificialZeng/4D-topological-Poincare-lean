import OriginalTwoCapUnitNativeTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalTwoCapUnitNative
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalC3TransverseAssembly ActualThirdCoreTrack
open ActualOriginalImmersionCapPair ActualPhaseLiftCompression
open ActualTruncatedThirdCoreIncidence (betaPt)
open ActualIncomingJointCollar ActualRoundedCompressionProfiles
open ActualCompressionCapPairing ActualTwoCapCompressionSphere

def selectedTwoCapUnitNativeLiteral : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ (g : ℂ → ieSet T (T.children 1 w).1) (_hg : Continuous g)
      (ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w)),
      let v := (T.children 1 w).1
      let j := (T.children 1 w).2
      let c := ieMarkedChart T v hT j
      let neg := T.sign 1 v j
      let β := betaPt neg
      OriginalSingleTorusIncidence c (crossingAngles neg).1 β
        (fun y : OriginalExpandedDisk T w=>g (y:ℂ))
        (originalDiskGluing T w (originalHit T w)) →
      NativeSheetTransverse 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,E2)
        (originalTorusPatch c (crossingAngles neg).1 β)
        (diskChartedC3 T w (fun y : OriginalExpandedDisk T w=>g (y:ℂ)) ψ)
        0 nativeCrossing →
      (
          letI := lChartedSpace (ieFamily T (T.children 1 w).1)
          letI := lIsManifold (ieFamily T (T.children 1 w).1)
          let v := (T.children 1 w).1
          let j := (T.children 1 w).2
          let c := ieMarkedChart T v hT j
          let β := betaPt (T.sign 1 v j)
          let y0 : OriginalExpandedDisk T w := originalDiskGluing T w (originalHit T w)
          ∃ σ : ℝ,0<σ ∧
            ∀ (ε δ a b : ℝ) (_hε : 0<ε)
              (_hεR : ε<TorusNeighborhood.collarWidth/2) (_hεσ : ε<σ) (_hsmall : ε<1/4)
              (_hδ : 0<δ) (_hδπ : δ<Real.pi/4)
              (_hP : fixedProfileFacts ε δ a b)
              (_hleft : phaseClock δ b (-a)<2*δ)
              (_hright : 2*Real.pi-2*δ<phaseClock δ b a)
              (dl du : ℂ → ieSet T v)
              (_hdl : ContMDiff IPlane JFour ∞ dl) (_hdu : ContMDiff IPlane JFour ∞ du)
              (_hrl : ∀ z∈closedBall (0:ℂ) 1,Injective (mfderiv IPlane JFour dl z))
              (_hru : ∀ z∈closedBall (0:ℂ) 1,Injective (mfderiv IPlane JFour du z))
              (_hcl : ∀ z : ℂ,|‖z‖-1|<ε → dl z=c (z,(β:ℂ)))
              (_hcu : ∀ z : ℂ,|‖z‖-1|<ε → du z=c (z,(β:ℂ))),
              let S := twoCapCompressionMap c dl du ε β (phaseClock δ b) (radialProfile a b)
              ContMDiff SphereModel JFour ∞ S ∧
              (∀ p : CellBoundary 3,Injective (mfderiv SphereModel JFour S p)) ∧
              (∀ q : CellBoundary 3,|CompressionSphere.sh q|≤a →
                S q=c ((CompressionSphere.cylDir q:ℂ),(β:ℂ)*phase (phaseClock δ b (CompressionSphere.sh q)))) ∧
              ∃ p : CellBoundary 3,|CompressionSphere.sh p|<a ∧
                p∉lowerCore ε∪upperCore ε ∧ S p=g (y0:ℂ) ∧
                (∀ (q : CellBoundary 3) (y : OriginalExpandedDisk T w),
                  (S q=g (y:ℂ) ∧ q∉lowerCore ε∪upperCore ε ↔ q=p ∧ y=y0)) ∧
                NativeSheetTransverse SphereModel 𝓘(ℝ,E2) S
                  (diskChartedC3 T w (fun y : OriginalExpandedDisk T w=>g (y:ℂ)) ψ)
                  p nativeCrossing
      )

def originalTwoCapUnitNativeFromWitnessLiteral : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ (F g : ℂ → ieSet T (T.children 1 w).1),
      OriginalImmersionWitness T hT w F g →
      OriginalImmersionWitness T hT w F g ∧
      let v := (T.children 1 w).1
      let j := (T.children 1 w).2
      let c := ieMarkedChart T v hT j
      let neg := T.sign 1 v j
      let β := betaPt neg
      ∃ ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w),
        (1/8,7/36)∈ψ.source ∧
        ψ (1/8,7/36)=originalDiskGluing T w (originalHit T w) ∧
        (∀ x∈ψ.source,0<x.1 ∧ x.1<1/4 ∧ 1/8<x.2 ∧ x.2<1/4 ∧
          (ψ x:ℂ)=originalSourceCollar (T.kinkCount 2 w) neg x) ∧
        0<sourcePlaneDet
          (fderiv ℝ (fun x=>(ψ x:ℂ)) (1/8,7/36) (1,0))
          (fderiv ℝ (fun x=>(ψ x:ℂ)) (1/8,7/36) (0,1)) ∧
        (diskChartedC3 T w (fun y : OriginalExpandedDisk T w=>g (y:ℂ)) ψ
          =ᶠ[𝓝 nativeCrossing] nativeTrack c neg) ∧
        MDifferentiableAt 𝓘(ℝ,E2) JFour
          (diskChartedC3 T w (fun y : OriginalExpandedDisk T w=>g (y:ℂ)) ψ) nativeCrossing ∧
        NativeSheetTransverse 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,E2)
          (originalTorusPatch c (crossingAngles neg).1 β)
          (diskChartedC3 T w (fun y : OriginalExpandedDisk T w=>g (y:ℂ)) ψ)
          0 nativeCrossing ∧
        OriginalSingleTorusIncidence c (crossingAngles neg).1 β
          (fun y : OriginalExpandedDisk T w=>g (y:ℂ))
          (originalDiskGluing T w (originalHit T w)) ∧
        (
          letI := lChartedSpace (ieFamily T (T.children 1 w).1)
          letI := lIsManifold (ieFamily T (T.children 1 w).1)
          let v := (T.children 1 w).1
          let j := (T.children 1 w).2
          let c := ieMarkedChart T v hT j
          let β := betaPt (T.sign 1 v j)
          let y0 : OriginalExpandedDisk T w := originalDiskGluing T w (originalHit T w)
          ∃ σ : ℝ,0<σ ∧
            ∀ (ε δ a b : ℝ) (_hε : 0<ε)
              (_hεR : ε<TorusNeighborhood.collarWidth/2) (_hεσ : ε<σ) (_hsmall : ε<1/4)
              (_hδ : 0<δ) (_hδπ : δ<Real.pi/4)
              (_hP : fixedProfileFacts ε δ a b)
              (_hleft : phaseClock δ b (-a)<2*δ)
              (_hright : 2*Real.pi-2*δ<phaseClock δ b a)
              (dl du : ℂ → ieSet T v)
              (_hdl : ContMDiff IPlane JFour ∞ dl) (_hdu : ContMDiff IPlane JFour ∞ du)
              (_hrl : ∀ z∈closedBall (0:ℂ) 1,Injective (mfderiv IPlane JFour dl z))
              (_hru : ∀ z∈closedBall (0:ℂ) 1,Injective (mfderiv IPlane JFour du z))
              (_hcl : ∀ z : ℂ,|‖z‖-1|<ε → dl z=c (z,(β:ℂ)))
              (_hcu : ∀ z : ℂ,|‖z‖-1|<ε → du z=c (z,(β:ℂ))),
              let S := twoCapCompressionMap c dl du ε β (phaseClock δ b) (radialProfile a b)
              ContMDiff SphereModel JFour ∞ S ∧
              (∀ p : CellBoundary 3,Injective (mfderiv SphereModel JFour S p)) ∧
              (∀ q : CellBoundary 3,|CompressionSphere.sh q|≤a →
                S q=c ((CompressionSphere.cylDir q:ℂ),(β:ℂ)*phase (phaseClock δ b (CompressionSphere.sh q)))) ∧
              ∃ p : CellBoundary 3,|CompressionSphere.sh p|<a ∧
                p∉lowerCore ε∪upperCore ε ∧ S p=g (y0:ℂ) ∧
                (∀ (q : CellBoundary 3) (y : OriginalExpandedDisk T w),
                  (S q=g (y:ℂ) ∧ q∉lowerCore ε∪upperCore ε ↔ q=p ∧ y=y0)) ∧
                NativeSheetTransverse SphereModel 𝓘(ℝ,E2) S
                  (diskChartedC3 T w (fun y : OriginalExpandedDisk T w=>g (y:ℂ)) ψ)
                  p nativeCrossing
      )

theorem selectedTwoCapUnitNative_full_expansion :
    selectedTwoCapUnitNativeTarget ↔ selectedTwoCapUnitNativeLiteral := Iff.rfl

theorem originalTwoCapUnitNative_full_expansion :
    originalTwoCapUnitNativeFromWitnessTarget ↔ originalTwoCapUnitNativeFromWitnessLiteral := Iff.rfl

end Poincare4D.ActualOriginalTwoCapUnitNative
#print axioms Poincare4D.ActualOriginalTwoCapUnitNative.selectedTwoCapUnitNative_full_expansion
#print axioms Poincare4D.ActualOriginalTwoCapUnitNative.originalTwoCapUnitNative_full_expansion
