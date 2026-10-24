import CapSignGerms
import Mathlib.Analysis.Calculus.TangentCone.Real

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open scoped Manifold ContDiff
namespace Poincare4D.ActualCompressionCapSign
open Set Metric Function Filter Topology
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualIncomingImmersedCap
open CoreReembedding.WhitneyGeneralPosition (Ambient)

variable {X:Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold JFour ∞ X]

/-- Agreement on a genuine closed disk determines the full native first jet
also on its edge, because that disk has a full tangent cone span. -/
theorem closed_ball_native_jet (f g:ℂ→X) {r:ℝ} (hr:0<r) (z:ℂ)
    (hz:z∈closedBall (0:ℂ) r) (hf:MDifferentiableAt IPlane JFour f z)
    (hg:MDifferentiableAt IPlane JFour g z)
    (he:∀ w∈closedBall (0:ℂ) r,f w=g w) :
    @Eq (ℂ→L[ℝ]E4) (mfderiv IPlane JFour f z) (mfderiv IPlane JFour g z) := by
  have hint:(interior (closedBall (0:ℂ) r)).Nonempty :=
    ⟨0,interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self hr)⟩
  have hu:UniqueMDiffWithinAt IPlane (closedBall (0:ℂ) r) z :=
    (uniqueDiffOn_convex (convex_closedBall (0:ℂ) r) hint z hz).uniqueMDiffWithinAt
  have hc:=mfderivWithin_congr_of_mem (I:=IPlane) (I':=JFour) he hz
  rw [mfderivWithin_eq_mfderiv hu hf,mfderivWithin_eq_mfderiv hu hg] at hc
  exact hc

/-- The real joint cap has the ORIGINAL filling disk's first jet on the whole
closed deep disk, including the phase bump's support boundary. -/
theorem jointCap_closed_jet
    (c:PartialDiffeomorph ICoord JFour Ambient X ∞)
    {R ε:ℝ} (hR:0<R) (hε:0<ε) (hεR:ε<R) (hsmall:ε<1/4)
    (hsrc:NativeImmersedCap.annulus R⊆c.source) (β:Circle) (d:ℂ→X)
    (hcol:∀ z:ℂ,|‖z‖-1|<ε → d z=c.toPartialEquiv (z,(β:ℂ)))
    (hd:ContMDiff IPlane JFour ∞ d) (t:ℝ) (z:ℂ) (hz:‖z‖≤1-ε/2) :
    @Eq (ℂ→L[ℝ]E4) (mfderiv IPlane JFour (fun w=>jointCap c d ε β (t,w)) z)
      (mfderiv IPlane JFour d z) := by
  have hj:ContMDiff IPlane JFour ∞ (fun w=>jointCap c d ε β (t,w)) :=
    (jointCap_smooth c hR hε hεR hsmall hsrc β d hcol hd).comp
      (contMDiff_const.prodMk contMDiff_id)
  apply closed_ball_native_jet (r:=1-ε/2) _ _ (by linarith) z (by simpa using hz)
    (hj.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))
  intro w hw
  have hn:‖w‖≤1-ε/2 := by simpa using hw
  apply jointCap_fixed c hε β d hcol
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- Transfer the closed-disk jet to the actual sphere through a proved local
cap marking. No first-jet matching assumption is added. -/
theorem marked_joint_cap_jet
    (c:PartialDiffeomorph ICoord JFour Ambient X ∞)
    {R ε:ℝ} (hR:0<R) (hε:0<ε) (hεR:ε<R) (hsmall:ε<1/4)
    (hsrc:NativeImmersedCap.annulus R⊆c.source) (β:Circle) (d:ℂ→X)
    (hcol:∀ z:ℂ,|‖z‖-1|<ε → d z=c.toPartialEquiv (z,(β:ℂ)))
    (hd:ContMDiff IPlane JFour ∞ d) (t:ℝ) (S:CellBoundary 3→X) (p:CellBoundary 3)
    (he:S =ᶠ[𝓝 p] (fun w=>jointCap c d ε β (t,w)) ∘ CompressionSphere.capCoord)
    (hz:‖CompressionSphere.capCoord p‖≤1-ε/2) :
    @Eq (E2→L[ℝ]E4) (mfderiv 𝓘(ℝ,E2) JFour S p)
      ((mfderiv IPlane JFour d (CompressionSphere.capCoord p)).comp
        (mfderiv 𝓘(ℝ,E2) IPlane CompressionSphere.capCoord p)) := by
  have hj:ContMDiff IPlane JFour ∞ (fun w=>jointCap c d ε β (t,w)) :=
    (jointCap_smooth c hR hε hεR hsmall hsrc β d hcol hd).comp
      (contMDiff_const.prodMk contMDiff_id)
  have h0:=cap_germ_derivative S _ hj p he
  have h1:=jointCap_closed_jet c hR hε hεR hsmall hsrc β d hcol hd t _ hz
  exact h0.trans (congrArg (fun L:ℂ→L[ℝ]E4=>
    L.comp (mfderiv 𝓘(ℝ,E2) IPlane CompressionSphere.capCoord p)) h1)

end Poincare4D.ActualCompressionCapSign
