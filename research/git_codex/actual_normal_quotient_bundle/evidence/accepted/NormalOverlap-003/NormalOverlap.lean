import LocalNormalConsumer

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Bundle Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNormalQuotientBundle
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualNormalTransition
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Pointwise type annotation for the supplier's normed-space parameter. This is
exactly the native chart derivative; no continuity of these unbundled E4 coordinates
is assumed or asserted. All continuity below is through the actual tangent bundle. -/
def coordinateSplitting {d : ℂ → X} {x : ℂ} (C : ImmersionChart d x)
    (z : ℂ) (hz : z-x ∈ ball 0 C.radius) :
    (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) := patchSplitting C z hz

/-- The supplier's literal quotient compatibility, specialized to TWO ACTUAL charts
of the SAME native disk derivative at the SAME original source point. -/
theorem patchCoordinates_change {d : ℂ → X} {x y : ℂ}
    (hd : ContMDiff IPlane JFour ∞ d) (C : ImmersionChart d x) (F : ImmersionChart d y)
    (z : ℂ) (hz : z-x ∈ ball 0 C.radius) (hw : z-y ∈ ball 0 F.radius)
    (q : DiskNormalQuotient d z) :
    patchCoordinates hd F z hw q = normalChange (coordinateSplitting C z hz) (coordinateSplitting F z hw)
      (patchCoordinates hd C z hz q) := by
  exact trueNormalQuotientEquiv_change
    (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour d z)
    (coordinateSplitting C z hz) (coordinateSplitting F z hw)
    (patchSplitting_tangent hd C z hz) (patchSplitting_tangent hd F z hw) q

/-- The assembled bundle transition is exactly snd(F^-1(E(0,a))). -/
theorem normalTrivialization_change {d : ℂ → X} {x y : ℂ}
    (hd : ContMDiff IPlane JFour ∞ d) (C : ImmersionChart d x) (F : ImmersionChart d y)
    (S : Set ℂ) (z : S) (hz : (z : ℂ)-x ∈ ball 0 C.radius)
    (hw : (z : ℂ)-y ∈ ball 0 F.radius) (a : ℂ) :
    (normalTrivialization hd C S).coordChangeL ℝ (normalTrivialization hd F S) z a =
      normalChange (coordinateSplitting C z hz) (coordinateSplitting F z hw) a := by
  rw [Trivialization.coordChangeL_apply' _ _ ⟨hz,hw⟩]
  change (if h : (z : ℂ)-y ∈ ball 0 F.radius then patchCoordinates hd F z h
    (if h' : (z : ℂ)-x ∈ ball 0 C.radius then (patchCoordinates hd C z h').symm a else 0)
    else 0)=_
  rw [dite_eq_left hw,dite_eq_left hz]
  have h := patchCoordinates_change hd C F z hz hw ((patchCoordinates hd C z hz).symm a)
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

/-- Actual operator-valued normal changes are continuous on the overlap.
This uses native tangent-map continuity proved in the actual quotient charts. -/
theorem normalChange_continuousOn {d : ℂ → X} {x y : ℂ}
    (hd : ContMDiff IPlane JFour ∞ d) (C : ImmersionChart d x) (F : ImmersionChart d y)
    (S : Set ℂ) :
    ContinuousOn (fun z : S => if h : (z : ℂ)-x ∈ ball 0 C.radius ∧
      (z : ℂ)-y ∈ ball 0 F.radius then
        normalChange (coordinateSplitting C z h.1) (coordinateSplitting F z h.2) else 0)
      (normalPatch C S ∩ normalPatch F S) := by
  apply (linear_coordChange_continuous d S
    (normalTrivialization hd C S) (normalTrivialization hd F S)).congr
  intro z hz
  have h : (z : ℂ)-x ∈ ball 0 C.radius ∧ (z : ℂ)-y ∈ ball 0 F.radius := hz
  dsimp only
  rw [dite_eq_left h]
  apply ContinuousLinearMap.ext
  intro a
  exact (normalTrivialization_change hd C F S z h.1 h.2 a).symm
end Poincare4D.ActualNormalQuotientBundle
#print axioms Poincare4D.ActualNormalQuotientBundle.normalChange_continuousOn
