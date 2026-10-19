import Poincare4D.RegularPushOffCount
import Poincare4D.ComplexNormalIndex
import Poincare4D.CorrectedNormalIndex

/-! Relative invariance of the actual signed intersection count for the
specified bounded, hole-constant normal graphs with finite regular zeros.
This does not assert invariance for arbitrary ambient perturbations or
identify a preferred peripheral framing. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.RegularPushOffInvariance
open Set Metric Topology
open scoped unitInterval
open GlobalSelfPlumbing GlobalPlumbingPushOff RegularNormalPushOff
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
  AddCommGroup.toAddCommMonoid

theorem signedCount_eq_normalIndex (negative : Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane))
    (hfinite : (zeroSet f).Finite) :
    RegularPushOffCount.signedCount negative f w = ComplexNormalIndex.normalIndex 3 f +
      (if negative then -2 else 2) :=
  RegularPushOffCount.signedCount_eq_normal_sum negative f hf hb w hw hh hfinite

theorem signedCount_eq_of_eqOn_sphere (negative : Bool) (f g : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hg : ContinuousOn g (closedBall (0 : Plane) 3))
    (hbf : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius)
    (hbg : ∀ z ∈ closedBall (0 : Plane) 3, ‖g z‖ ≤ normalRadius) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hhf : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane))
    (hhg : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → g z = (w : Plane))
    (hfinitef : (zeroSet f).Finite) (hfiniteg : (zeroSet g).Finite)
    (hboundaryf : ∀ z ∈ sphere (0 : Plane) 3, f z ≠ 0)
    (hboundaryg : ∀ z ∈ sphere (0 : Plane) 3, g z ≠ 0)
    (hdf : ∀ z ∈ zeroSet f, DifferentiableAt ℝ f z)
    (hdg : ∀ z ∈ zeroSet g, DifferentiableAt ℝ g z)
    (hdetf : ∀ z ∈ zeroSet f, (fderiv ℝ f z).toLinearMap.det ≠ 0)
    (hdetg : ∀ z ∈ zeroSet g, (fderiv ℝ g z).toLinearMap.det ≠ 0)
    (hfg : EqOn f g (sphere (0 : Plane) 3)) :
    RegularPushOffCount.signedCount negative f w = RegularPushOffCount.signedCount negative g w := by
  rw [signedCount_eq_normalIndex negative f hf hbf w hw hhf hfinitef,
    signedCount_eq_normalIndex negative g hg hbg w hw hhg hfiniteg]
  exact congrArg (fun n : ℤ => n + (if negative then -2 else 2))
    (ComplexNormalIndex.normalIndex_eq_of_eqOn_sphere (by norm_num)
      hf hg hfinitef hfiniteg hboundaryf hboundaryg hdf hdg hdetf hdetg hfg)

theorem signedCount_eq_of_boundaryHomotopy (negative : Bool) (f g : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hg : ContinuousOn g (closedBall (0 : Plane) 3))
    (hbf : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius)
    (hbg : ∀ z ∈ closedBall (0 : Plane) 3, ‖g z‖ ≤ normalRadius) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hhf : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane))
    (hhg : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → g z = (w : Plane))
    (hfinitef : (zeroSet f).Finite) (hfiniteg : (zeroSet g).Finite)
    (hboundaryf : ∀ z ∈ sphere (0 : Plane) 3, f z ≠ 0)
    (hboundaryg : ∀ z ∈ sphere (0 : Plane) 3, g z ≠ 0)
    (hdf : ∀ z ∈ zeroSet f, DifferentiableAt ℝ f z)
    (hdg : ∀ z ∈ zeroSet g, DifferentiableAt ℝ g z)
    (hdetf : ∀ z ∈ zeroSet f, (fderiv ℝ f z).toLinearMap.det ≠ 0)
    (hdetg : ∀ z ∈ zeroSet g, (fderiv ℝ g z).toLinearMap.det ≠ 0)
    (H : C(I × sphere (0 : Plane) 3, Plane)) (hH : ∀ q, H q ≠ 0)
    (h₀ : ∀ z : sphere (0 : Plane) 3, H (0, z) = f z.val)
    (h₁ : ∀ z : sphere (0 : Plane) 3, H (1, z) = g z.val) :
    RegularPushOffCount.signedCount negative f w = RegularPushOffCount.signedCount negative g w := by
  rw [signedCount_eq_normalIndex negative f hf hbf w hw hhf hfinitef,
    signedCount_eq_normalIndex negative g hg hbg w hw hhg hfiniteg]
  exact congrArg (fun n : ℤ => n + (if negative then -2 else 2))
    (ComplexNormalIndex.normalIndex_eq_of_boundaryHomotopy (by norm_num)
      hf hg hfinitef hfiniteg hboundaryf hboundaryg hdf hdg hdetf hdetg H hH h₀ h₁)

theorem signedCount_eq_zero_of_boundary_eq_actualNormal (negative : Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane))
    (hfinite : (zeroSet f).Finite)
    (hd : ∀ z ∈ zeroSet f, DifferentiableAt ℝ f z)
    (hdet : ∀ z ∈ zeroSet f, (fderiv ℝ f z).toLinearMap.det ≠ 0)
    (hboundary : EqOn f (CorrectedPushOffGerms.actualNormal negative (w : Plane))
      (sphere (0 : Plane) 3)) :
    RegularPushOffCount.signedCount negative f w = 0 := by
  have hbf : ∀ z ∈ sphere (0 : Plane) 3, f z ≠ 0 := by
    intro z hz
    rw [hboundary hz]
    exact CorrectedNormalIndex.boundary_nonzero negative (w : Plane) hw z hz
  have hi : ComplexNormalIndex.normalIndex 3 f =
      ComplexNormalIndex.normalIndex 3 (CorrectedPushOffGerms.actualNormal negative (w : Plane)) :=
    ComplexNormalIndex.normalIndex_eq_of_eqOn_sphere (by norm_num)
      hf (CorrectedNormalIndex.continuous_actualNormal negative (w : Plane)).continuousOn
      hfinite (CorrectedNormalIndex.finite_zeroSet negative (w : Plane) hw)
      hbf (CorrectedNormalIndex.boundary_nonzero negative (w : Plane) hw)
      hd (CorrectedNormalIndex.actualNormal_differentiableAt_zeros negative (w : Plane) hw)
      hdet (CorrectedNormalIndex.det_actualNormal_zeros_ne negative (w : Plane) hw) hboundary
  rw [signedCount_eq_normalIndex negative f hf hb w hw hh hfinite, hi,
    CorrectedNormalIndex.normalIndex_actualNormal negative (w : Plane) hw]
  cases negative <;> norm_num

end Poincare4D.RegularPushOffInvariance
