import FiniteSupportedCorrections
import ReflectedEuclideanChart
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff Manifold
namespace Poincare4D.ActualOriginalLensRoundRooms
open ActualFiniteRoundRoomTransport
abbrev EucPlane := EuclideanSpace ℝ (Fin 2)
abbrev EucDiff := EucPlane ≃ₘ[ℝ] EucPlane

def pullbackEuclideanDiff (g : EucDiff) : ℂ ≃ₘ[ℝ] ℂ :=
  (euclideanCoordinates.toContinuousLinearEquiv.toDiffeomorph.trans g).trans
    euclideanCoordinates.symm.toContinuousLinearEquiv.toDiffeomorph

theorem pullbackEuclideanDiff_apply (g : EucDiff) (z : ℂ) :
    pullbackEuclideanDiff g z = euclideanCoordinates.symm (g (euclideanCoordinates z)) := rfl

theorem pullbackEuclideanDiff_inv (g : EucDiff) (z : ℂ) :
    (pullbackEuclideanDiff g).symm z = euclideanCoordinates.symm (g.symm (euclideanCoordinates z)) := rfl

/-- Transport the actual compact support and BOTH outside equations through the real
linear isometry. The compact set remains a genuine set, rather than only support germs. -/
def pullbackSupported (g : EucDiff) (K : Set EucPlane) (hK : IsCompact K)
    (q : ℂ) (d : ℝ) (hKV : K ⊆ Metric.ball (euclideanCoordinates q) d)
    (hout : EqOn g id Kᶜ) (hinv : EqOn g.symm id Kᶜ) : Supported (Metric.ball q d) where
  f := pullbackEuclideanDiff g
  carrier := euclideanCoordinates.symm '' K
  compact := hK.image euclideanCoordinates.symm.continuous
  inside := by
    rintro _ ⟨x,hx,rfl⟩
    have h := hKV hx
    rw [Metric.mem_ball, ← euclideanCoordinates.dist_map]
    simpa only [Metric.mem_ball, euclideanCoordinates.apply_symm_apply] using h
  outside := by
    intro z hz
    have he : euclideanCoordinates z ∉ K := fun h => hz ⟨euclideanCoordinates z,h,euclideanCoordinates.symm_apply_apply z⟩
    rw [pullbackEuclideanDiff_apply, hout he]
    exact euclideanCoordinates.symm_apply_apply z
  outside_inv := by
    intro z hz
    have he : euclideanCoordinates z ∉ K := fun h => hz ⟨euclideanCoordinates z,h,euclideanCoordinates.symm_apply_apply z⟩
    rw [pullbackEuclideanDiff_inv, hinv he]
    exact euclideanCoordinates.symm_apply_apply z

/-- The actual entire closed-ball action transports to the literal reflected original
coordinates, with round membership justified by the same isometry. -/
theorem pullback_reflected_closedBall_action (g : EucDiff) (p : ℂ) (R : ℝ)
    (hR : R ≠ 0) (ρ : ℝ)
    (h : ∀ v ∈ Metric.closedBall (0 : EucPlane) ρ,
      g (euclideanStripChart p R hR v) = euclideanReflectedChart (R • stripF p) v) :
    ∀ u : ℂ, ‖u‖ ≤ ρ →
      pullbackEuclideanDiff g (R • stripF (p + u)) = R • stripF p + star u := by
  intro u hu
  have hv : euclideanCoordinates u ∈ Metric.closedBall (0 : EucPlane) ρ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, euclideanCoordinates_norm] using hu
  have he := h (euclideanCoordinates u) hv
  rw [euclideanStripChart_apply, euclideanReflectedChart_apply,
    euclideanCoordinates.symm_apply_apply] at he
  rw [pullbackEuclideanDiff_apply, he, euclideanCoordinates.symm_apply_apply]
end Poincare4D.ActualOriginalLensRoundRooms
