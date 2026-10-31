import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualParametricRadialShell
open Set Function Metric Topology

/-- Literal nonrotating radial shell maps, including the entire closed disks
and both seams. No smoothness at the normal origin is claimed. -/
structure ParametricRadialShellData (B : Type) [TopologicalSpace B]
    (k : B → Circle → ℝ) (r0 R : ℝ) where
  plane : B → ℂ ≃ₜ ℂ
  joint_forward : Continuous (fun p : B × ℂ => plane p.1 p.2)
  joint_inverse : Continuous (fun p : B × ℂ => (plane p.1).symm p.2)
  zero : ∀ b,plane b 0=0
  inverse_zero : ∀ b,(plane b).symm 0=0
  inner : ∀ (b : B) (u : Circle) (r : ℝ),0≤r → r≤r0 →
    plane b (r • (u:ℂ))=(r*k b u) • (u:ℂ)
  shell : ∀ (b : B) (u : Circle) (r : ℝ),r0≤r → r≤R →
    plane b (r • (u:ℂ))=
      (r0*k b u+(r-r0)/(R-r0)*(R-r0*k b u)) • (u:ℂ)
  fixed_outside : ∀ (b : B) (w : ℂ),R≤‖w‖ → plane b w=w
  inverse_fixed_outside : ∀ (b : B) (w : ℂ),R≤‖w‖ → (plane b).symm w=w
  closedBall_maps : ∀ b,MapsTo (plane b) (closedBall (0:ℂ) R) (closedBall (0:ℂ) R)
  inverse_closedBall_maps : ∀ b,MapsTo (plane b).symm
    (closedBall (0:ℂ) R) (closedBall (0:ℂ) R)
  diagonal : ∀ b,(∀ u,k b u=1) → plane b=Homeomorph.refl ℂ

/-- All inputs are numeric strict room, jointly continuous positive radial
scale and actual uniform bounds. The full plane homeomorphisms are outputs. -/
def parametricRadialShellTarget : Prop :=
  ∀ (B : Type) [TopologicalSpace B] (k : B → Circle → ℝ),
    Continuous (fun p : B × Circle => k p.1 p.2) →
    ∀ (r0 m M R : ℝ),0<r0 → 0<m → m≤M →
      (∀ b u,m≤k b u ∧ k b u≤M) → r0*max 1 M<R →
      Nonempty (ParametricRadialShellData B k r0 R)

end Poincare4D.ActualParametricRadialShell
#print axioms Poincare4D.ActualParametricRadialShell.parametricRadialShellTarget
