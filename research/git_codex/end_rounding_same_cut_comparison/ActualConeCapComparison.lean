import CapTransport
import ConeGaugeHomeomorph

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped NNReal
namespace Poincare4D.EndRoundingSameCut
open DifferentialGeometry.Topology.Morse
open PositiveConeGauge

variable {n k : ℕ} (hk : k≤n) (c ε R h r D : ℝ)
variable (hε : 0<ε) (hR : 0<R) (hh : 0<h) (hr : 0<r)

def actualRectangularCapHomeomorph :
    (rectangularCap hk ε R h) ≃ₜ (halfEllipsoid hk ε r) :=
  rectangularCapHomeomorph hk ε hε R h r
    (gaugeHomeomorph R h r hR hh hr 1)
    (forward_one_mem_iff R h r hR hh hr)

def actualLowerRectangleHomeomorph : (lowerCone hk c ε) ≃ₜ (lowerCone hk c ε) :=
  lowerDepthHomeomorph (gaugeHomeomorph R h r hR hh hr)
    (continuous_forward R h r hR hh hr) (continuous_backward R h r hR hh hr)
    D hk c ε hε

theorem actualLowerRectangle_deep_fixed (hD : 0<D)
    (z : lowerCone hk c ε) (hz : D≤lowerDepth hk ε z.1) :
    actualLowerRectangleHomeomorph hk c ε R h r D hε hR hh hr z=z :=
  lowerDepthHomeomorph_deep_fixed (gaugeHomeomorph R h r hR hh hr)
    (continuous_forward R h r hR hh hr) (continuous_backward R h r hR hh hr)
    D hk c ε hε (fun w => forward_zero_time R h r w) hD z hz

theorem actualLowerRectangle_end_iff (z : lowerCone hk c ε) :
    (actualLowerRectangleHomeomorph hk c ε R h r D hε hR hh hr z).1.2=0 ↔ z.1.2=0 :=
  lowerDepthHomeomorph_end_iff (gaugeHomeomorph R h r hR hh hr)
    (continuous_forward R h r hR hh hr) (continuous_backward R h r hR hh hr)
    D hk c ε hε (forward_boundary_iff R h r hR hh hr) z

/-- The actual gauge producer, lower collar producer and cap producer have
identical ambient values on the full attaching face. No global comparison
or extension premise remains in this theorem. -/
theorem actual_lower_cap_gluing (u : NegativeUnit k) (w : PositiveCoordinates (n-k)) :
    (actualLowerRectangleHomeomorph hk c ε R h r D hε hR hh hr
      (boundaryLower hk c ε hε u w)).1 =
    (capTransport hk ε hε (gaugeHomeomorph R h r hR hh hr 1)
      (boundaryCap hk ε hε u w)).1 :=
  lower_cap_gluing hk c ε hε (gaugeHomeomorph R h r hR hh hr)
    (continuous_forward R h r hR hh hr) (continuous_backward R h r hR hh hr) D u w

end Poincare4D.EndRoundingSameCut
