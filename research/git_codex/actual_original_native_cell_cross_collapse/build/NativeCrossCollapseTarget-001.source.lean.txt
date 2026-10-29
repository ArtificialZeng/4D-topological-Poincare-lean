import OriginalNativeLinearizationForget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeCellCollapse
open Set Function Metric Topology unitInterval

def crossWeight (a b : ℝ) : ℝ := min 1 (max 0 (2*(a-b)/(max a b)))

def crossRetraction (p : ℂ × ℂ) : ℂ × ℂ :=
  (crossWeight ‖p.1‖ ‖p.2‖ • p.1,crossWeight ‖p.2‖ ‖p.1‖ • p.2)

def crossHomotopy (q : ℝ × (ℂ × ℂ)) : ℂ × ℂ :=
  (1-q.1) • q.2+q.1 • (crossRetraction q.2)

def coreAxes : Set (ℂ × ℂ) := {p | p.2=0 ∨ p.1=0}

/-- Literal model collapse, quantitative native attaching SOURCE-coordinate
preservation and EVERY-time membership. No radius/nonempty/success assumptions. -/
structure NativeCrossCollapse where
  retract_continuous : Continuous crossRetraction
  homotopy_continuous : Continuous crossHomotopy
  retract_axes : ∀ p,crossRetraction p∈coreAxes
  norm_decreases : ∀ p,‖(crossRetraction p).1‖≤‖p.1‖ ∧ ‖(crossRetraction p).2‖≤‖p.2‖
  retract_fixed : ∀ p,p∈coreAxes → crossRetraction p=p
  homotopy_fixed : ∀ (t : ℝ) p,p∈coreAxes → crossHomotopy (t,p)=p
  homotopy_zero : ∀ p,crossHomotopy (0,p)=p
  homotopy_one : ∀ p,crossHomotopy (1,p)=crossRetraction p
  closed_maps : ∀ rho : ℝ,MapsTo crossHomotopy
    (Icc (0:ℝ) 1 ×ˢ ActualDoublePointPlumbing.closedPolydisk rho)
    (ActualDoublePointPlumbing.closedPolydisk rho)
  open_maps : ∀ rho : ℝ,MapsTo crossHomotopy
    (Icc (0:ℝ) 1 ×ˢ ActualOriginalOpenNeighborhood.openPolydisk rho)
    (ActualOriginalOpenNeighborhood.openPolydisk rho)
  left_wedge : ∀ (t : ℝ) (p : ℂ × ℂ),2*‖p.2‖≤‖p.1‖ →
    crossRetraction p=(p.1,0) ∧ crossHomotopy (t,p)=(p.1,(1-t) • p.2)
  right_wedge : ∀ (t : ℝ) (p : ℂ × ℂ),2*‖p.1‖≤‖p.2‖ →
    crossRetraction p=(0,p.2) ∧ crossHomotopy (t,p)=((1-t) • p.1,p.2)

def nativeCrossCollapseTarget : Prop := Nonempty NativeCrossCollapse

end Poincare4D.ActualNativeCellCollapse
#print axioms Poincare4D.ActualNativeCellCollapse.nativeCrossCollapseTarget
