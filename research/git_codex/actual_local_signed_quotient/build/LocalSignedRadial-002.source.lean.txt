import LocalSignedUnscaled

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLocalSignedQuotient
open DifferentialGeometry.Topology

/-- Actual set membership follows from the prescribed image, not a new equivalence input. -/
theorem mapped_mem_iff (ψ : ℂ ≃ₜ ℂ) (s t : Set ℂ) (h : ψ '' s = t) (z : ℂ) :
    ψ z ∈ t ↔ z ∈ s := by
  rw [← h]
  constructor
  · rintro ⟨w,hw,he⟩
    exact (ψ.injective he) ▸ hw
  · intro hz
    exact ⟨z,hz,rfl⟩

def setTransport (ψ : ℂ ≃ₜ ℂ) (s t : Set ℂ) (h : ψ '' s = t) : s ≃ₜ t :=
  ψ.subtype (fun z => (mapped_mem_iff ψ s t h z).symm)

def tubeTransport (ψ : ℂ ≃ₜ ℂ) (a b A B : ℝ)
    (ha : ψ '' closedBall 0 a = closedBall 0 A)
    (hb : ψ '' closedBall 0 b = closedBall 0 B) :
    KinkyPlumbing.closedTube b a ≃ₜ KinkyPlumbing.closedTube B A :=
  (ψ.prodCongr ψ).subtype (fun z => by
    change (‖z.1‖ ≤ a ∧ ‖z.2‖ ≤ b) ↔ (‖ψ z.1‖ ≤ A ∧ ‖ψ z.2‖ ≤ B)
    simpa only [mem_closedBall_zero_iff] using
      and_congr (mapped_mem_iff ψ _ _ ha z.1).symm (mapped_mem_iff ψ _ _ hb z.2).symm)

def sphereTransport (ψ : ℂ ≃ₜ ℂ) (a A : ℝ)
    (ha : ψ '' closedBall 0 a = closedBall 0 A) : sphere (0 : ℂ) a ≃ₜ sphere (0 : ℂ) A :=
  setTransport ψ _ _ (by
    have h := ψ.image_frontier (closedBall (0 : ℂ) a)
    rw [frontier_closedBall',ha,frontier_closedBall'] at h
    exact h)

theorem psi_twist (ψ : ℂ ≃ₜ ℂ)
    (hc : ∀ z : ℂ, ψ (Complex.conjCLE z) = Complex.conjCLE (ψ z))
    (σ : Bool) (z : ℂ) : ψ (KinkyPlumbing.planeTwist σ z) = KinkyPlumbing.planeTwist σ (ψ z) := by
  cases σ
  · rfl
  · exact hc z

theorem psi_swap (ψ : ℂ ≃ₜ ℂ)
    (hc : ∀ z : ℂ, ψ (Complex.conjCLE z) = Complex.conjCLE (ψ z))
    (σ : Bool) (z : ℂ × ℂ) :
    (ψ.prodCongr ψ) (KinkyPlumbing.signedSwap σ z) =
      KinkyPlumbing.signedSwap σ ((ψ.prodCongr ψ) z) := by
  apply Prod.ext
  · exact psi_twist ψ hc σ z.2
  · exact psi_twist ψ hc σ z.1

/-- CP2 uses SAME ψ in both factors and in the trace. -/
def radialPlumbingHomeomorph (ψ : ℂ ≃ₜ ℂ) (a b : ℝ) (hba : b ≤ a)
    (ha : ψ '' closedBall 0 a = closedBall 0 GlobalSelfPlumbing.portRadius)
    (hb : ψ '' closedBall 0 b = closedBall 0 GlobalSelfPlumbing.normalRadius)
    (hc : ∀ z : ℂ, ψ (Complex.conjCLE z) = Complex.conjCLE (ψ z)) (σ : Bool) :
    KinkyPlumbing.ClosedPlumbing σ hba ≃ₜ GlobalSelfPlumbing.LocalPatch σ :=
  adjunctionHomeomorph
    (KinkyPlumbing.closedPortInclusion hba) (KinkyPlumbing.closedPortTransition σ hba)
    (KinkyPlumbing.closedPortInclusion (by norm_num)) (KinkyPlumbing.closedPortTransition σ (by norm_num))
    (tubeTransport ψ b b _ _ hb hb).toEquiv
    (tubeTransport ψ a b _ _ ha hb) (tubeTransport ψ a b _ _ ha hb)
    (fun u => Subtype.ext rfl)
    (fun u => Subtype.ext (psi_swap ψ hc σ u.val))

end Poincare4D.ActualLocalSignedQuotient
