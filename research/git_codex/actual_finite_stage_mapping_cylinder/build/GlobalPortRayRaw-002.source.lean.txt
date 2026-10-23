import GlobalPortRayTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualGlobalPortRay
open Set Metric GlobalSelfPlumbing ActualStageSpineRelativeCollapse
/-- Frozen exact original consumer. This adapter does not supply its input. -/
theorem exactRaw (h : globalPortRayTarget) :
    ∀ (n : ℕ) (sign : Fin n → Bool) (W R : Fin n → ℝ)
      (hscope : ∀ k, univ ×ˢ closedBall (0:Plane) (W k) ⊆ originalOpenCoordinates sign k)
      (hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (hRW : ∀ k, R k < W k),
      Nonempty (ExpandedRayData sign W R hscope hr hRW) := h
end Poincare4D.ActualGlobalPortRay
