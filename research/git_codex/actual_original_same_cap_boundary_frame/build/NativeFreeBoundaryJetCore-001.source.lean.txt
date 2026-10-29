import NativeFreeBoundaryJetTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalSameCapBoundaryFrame
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling

/-- Actual full native jets from the SAME G, using the exact supplied equality
of its free and realized maps; no inverse/splitting success is assumed. -/
theorem nativeFreeBoundaryJetTarget_holds : nativeFreeBoundaryJetTarget := by
  intro X _ _ _ _ cap P G hfree
  have hEach : ∀ u : Circle,
      ∃ E : (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (cap (u:ℂ)),
        E.toContinuousLinearMap = mfderiv (IPlane.prod IPlane) JFour G.H ((u:ℂ),0) ∧
        ∀ z : ℂ, E (z,0)=mfderiv IPlane JFour cap (u:ℂ) z := by
    intro u
    have hu : (u:ℂ)∈G.jets.free.Omega :=
      G.jets.free.source_sub (sphere_subset_closedBall u.property)
    obtain ⟨_b,_hb,E,hE,horizontal,_vertical⟩ := G.jets.free.jets (u:ℂ) hu
    have hMap := congrArg (fun F : ℂ × ℂ → X =>
      (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv (IPlane.prod IPlane) JFour F ((u:ℂ),0))) hfree
    exact ⟨E,hE.symm.trans hMap,horizontal⟩
  choose E hActual hHorizontal using hEach
  exact ⟨E,hActual,hHorizontal⟩

end Poincare4D.ActualOriginalSameCapBoundaryFrame
#print axioms Poincare4D.ActualOriginalSameCapBoundaryFrame.nativeFreeBoundaryJetTarget_holds
