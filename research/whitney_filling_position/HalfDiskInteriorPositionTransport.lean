import HalfDiskClearingInputs
import WhitneyGeneralPosition

/-! Actual interior-position data for the same composed map `g ∘ phi`.
Only the proved inverse on the closed unit disk is used for finite fibres;
the whole-plane parameter map is not assumed injective. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.WhitneyFillingPosition.HalfDiskInteriorPositionTransport
open Set Filter Metric Topology Function
open WhitneyBoundaryConsumer.HalfDiskParameter
open Poincare4D.CoreReembedding.WhitneyGeneralPosition
open scoped ContDiff

/-- Entire interior-hit data transport through the actual half-disk parameter
map, including exceptional-point avoidance and the actual difference derivative.
The external second source parameter is unrestricted throughout. -/
theorem parameterized_interior_position {ι : Type*}
    (g : ℂ → Ambient) (f : ι → ℂ → Ambient)
    (hg : ContDiff ℝ ∞ g) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (E : Set ℂ) (hE : E.Finite) (hEH : E ⊆ closedHalfDisk)
    (havoid : ∀ i z, z ∈ openHalfDisk → ∀ u, g z = f i u → z ∉ E)
    (hfinite : ∀ i, {p : Ambient | p.1 ∈ openHalfDisk ∧ g p.1 = f i p.2}.Finite)
    (htrans : ∀ i p, p.1 ∈ openHalfDisk → g p.1 = f i p.2 →
      Bijective (fderiv ℝ (difference g (f i)) p))
    (hordinary : ∀ i z, z ∈ openHalfDisk → ∀ u, g z = f i u →
      ∀ v, f i v = f i u → v = u) :
    (exceptionalParameters E).Finite ∧
    (∀ i (z : ℂ), ‖z‖ < 1 → ∀ u, (g ∘ phi) z = f i u →
      z ∉ exceptionalParameters E) ∧
    (∀ i, {p : Ambient | ‖p.1‖ < 1 ∧ (g ∘ phi) p.1 = f i p.2}.Finite) ∧
    (∀ i (p : Ambient), ‖p.1‖ < 1 → (g ∘ phi) p.1 = f i p.2 →
      Bijective (fderiv ℝ (difference (g ∘ phi) (f i)) p)) ∧
    (∀ i (z : ℂ), ‖z‖ < 1 → ∀ u, (g ∘ phi) z = f i u →
      ∀ v, f i v = f i u → v = u) := by
  have hcorner (z : ℂ) (hz : ‖z‖ < 1) : z ∉ corners := by
    intro hc
    simp only [corners, mem_insert_iff, mem_singleton_iff] at hc
    rcases hc with rfl | rfl <;> norm_num at hz
  refine ⟨finite_exceptionalParameters hE, ?_, ?_, ?_, ?_⟩
  · intro i z hz u he hbad
    change z ∈ corners ∨ z ∈ psi '' E at hbad
    rcases hbad with hc | ⟨w, hw, hwz⟩
    · exact hcorner z hz hc
    · have hφz : phi z = w := by
        rw [← hwz, phi_psi_of_mem_closedHalfDisk (hEH hw)]
      exact havoid i (phi z) (phi_mem_openHalfDisk (mem_ball_zero_iff.mpr hz)) u he
        (hφz.symm ▸ hw)
  · intro i
    apply ((hfinite i).image (fun p : Ambient => (psi p.1, p.2))).subset
    rintro p ⟨hp, he⟩
    refine ⟨(phi p.1, p.2),
      ⟨phi_mem_openHalfDisk (mem_ball_zero_iff.mpr hp), he⟩, ?_⟩
    exact Prod.ext (psi_phi_of_mem_closedBall (mem_closedBall_zero_iff.mpr hp.le)) rfl
  · intro i p hp he
    have hφ : DifferentiableAt ℝ phi p.1 :=
      (contDiffAt_phi (hcorner p.1 hp)).differentiableAt (by simp)
    have hφinj : Injective (fderiv ℝ phi p.1) :=
      injective_fderiv_phi (mem_closedBall_zero_iff.mpr hp.le) (hcorner p.1 hp)
    have hlift : HasFDerivAt (Prod.map phi (id : ℂ → ℂ))
        ((fderiv ℝ phi p.1).prodMap (ContinuousLinearMap.id ℝ ℂ)) p :=
      hφ.hasFDerivAt.prodMap p (hasFDerivAt_id p.2)
    have hblockinj : Injective
        ((fderiv ℝ phi p.1).prodMap (ContinuousLinearMap.id ℝ ℂ)) := by
      intro x y hxy
      change (fderiv ℝ phi p.1 x.1, x.2) = (fderiv ℝ phi p.1 y.1, y.2) at hxy
      have hfirst : x.1 = y.1 := hφinj (congrArg (fun q : Ambient => q.1) hxy)
      have hsecond := congrArg (fun q : Ambient => q.2) hxy
      exact Prod.ext hfirst hsecond
    have hblock : Bijective
        ((fderiv ℝ phi p.1).prodMap (ContinuousLinearMap.id ℝ ℂ)) :=
      ⟨hblockinj, LinearMap.injective_iff_surjective.mp hblockinj⟩
    have hraw : ContDiff ℝ ∞ (difference g (f i)) :=
      (hg.comp contDiff_fst).sub ((hf i).comp contDiff_snd)
    have hcomp : difference (g ∘ phi) (f i) =
        (difference g (f i)) ∘ Prod.map phi (id : ℂ → ℂ) := rfl
    rw [hcomp, fderiv_comp p (hraw.differentiable (by simp) _) hlift.differentiableAt,
      hlift.fderiv]
    exact (htrans i (phi p.1, p.2)
      (phi_mem_openHalfDisk (mem_ball_zero_iff.mpr hp)) he).comp hblock
  · intro i z hz u he
    exact hordinary i (phi z) (phi_mem_openHalfDisk (mem_ball_zero_iff.mpr hz)) u he

end Poincare4D.WhitneyFillingPosition.HalfDiskInteriorPositionTransport
