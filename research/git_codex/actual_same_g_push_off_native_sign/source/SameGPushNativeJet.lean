import GlobalPlumbingTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGPushOffNativeSign
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling

abbrev unitDisk : Set ℂ := closedBall (0:ℂ) 1

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {P : IsolatedDoublePointPacket cap unitDisk}

/-- Literal actual jet selected from the SAME supplied G-free jets. -/
def actualFreeJet (G : CompatiblePlumbingData cap unitDisk P) (z : ℂ) (hz : z∈unitDisk) :
    {E : (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (cap z) //
      E.toContinuousLinearMap = mfderiv (IPlane.prod IPlane) JFour G.jets.free.H (z,0) ∧
      ∀ v : ℂ, E (v,0)=mfderiv IPlane JFour cap z v} := by
  have h : ∃ E : (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (cap z),
      E.toContinuousLinearMap = mfderiv (IPlane.prod IPlane) JFour G.jets.free.H (z,0) ∧
      ∀ v : ℂ, E (v,0)=mfderiv IPlane JFour cap z v := by
    obtain ⟨_b,_hb,E,hE,horizontal,_vertical⟩ :=
      G.jets.free.jets z (G.jets.free.source_sub hz)
    exact ⟨E,hE.symm,horizontal⟩
  exact ⟨Classical.choose h,Classical.choose_spec h⟩

end Poincare4D.ActualSameGPushOffNativeSign
#print axioms Poincare4D.ActualSameGPushOffNativeSign.actualFreeJet
