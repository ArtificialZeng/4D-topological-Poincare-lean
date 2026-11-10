import HoleTubeStrip

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology Filter
open Poincare4D.BingShrinking.Whitehead

abbrev BodyParams (a b : ℝ) := Real.Angle × (↥(Metric.closedBall (0 : ℂ) 2) × ↥(Icc a b))

def bodyTube {a b : ℝ} (p : BodyParams a b) : TubeDomain :=
  ⟨(p.1, p.2.1.val), by
    have h := mem_closedBall_zero_iff.mp p.2.1.property
    dsimp only
    linarith⟩

def bodyLift (H : ℝ × ℝ → ℝ) {a b : ℝ} (p : BodyParams a b) : Strip :=
  tubeStrip H (bodyTube p) p.2.2.val


end Poincare4D.IdealDesign.HoleParam
