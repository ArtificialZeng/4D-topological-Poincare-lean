import HTPCenter
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A compactly supported Euclidean local radial extension.
The finite assembly and the capped-manifold transport required for T2b remain open. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle

section Euclidean
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Extend `d f_x (-x)` near one immersed point to a globally smooth field supported in a
prescribed open neighborhood. All inverses come from htp_exists_euclidean_retraction. -/
theorem htp_exists_local_radial_extension (f : E → F) (hf : ContDiff ℝ ∞ f)
    (a : E) (hi : Injective (fderiv ℝ f a)) (G : Set F) (hG : IsOpen G) (haG : f a ∈ G) :
    ∃ R : F → F, ContDiff ℝ ∞ R ∧ IsCompact (tsupport R) ∧ tsupport R ⊆ G ∧
      ∀ᶠ x in 𝓝 a, R (f x) = fderiv ℝ f x (-x) := by
  obtain ⟨r, O, hO, haO, _hra, hr, hleft⟩ := htp_exists_euclidean_retraction f hf a hi
  let v : F → F := fun y => fderiv ℝ f (r y) (-r y)
  have hv : ContDiffOn ℝ ∞ v O := by
    intro y hy
    have hry : ContDiffAt ℝ ∞ r y := (hr y hy).contDiffAt (hO.mem_nhds hy)
    exact (((contDiff_infty_iff_fderiv.mp hf).2.contDiffAt.comp y hry).clm_apply
      hry.neg).contDiffWithinAt
  obtain ⟨d, hd, hdOG⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hO.inter hG).mem_nhds ⟨haO, haG⟩)
  let b : ContDiffBump (f a) :=
    { rIn := d / 2, rOut := d, rIn_pos := half_pos hd, rIn_lt_rOut := half_lt_self hd }
  have hbOG : tsupport (b : F → ℝ) ⊆ O ∩ G := by rw [b.tsupport_eq]; exact hdOG
  have hbO : tsupport (b : F → ℝ) ⊆ O := hbOG.trans inter_subset_left
  let R : F → F := fun y => b y • v y
  have hR : ContDiff ℝ ∞ R := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport (b : F → ℝ)
    · exact b.contDiffAt.smul ((hv y (hbO hy)).contDiffAt (hO.mem_nhds (hbO hy)))
    · apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (f := (b : F → ℝ))).isOpen_compl.mem_nhds hy] with z hz
      change b z • v z = 0
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  have hsupp : tsupport R ⊆ tsupport (b : F → ℝ) := tsupport_smul_subset_left _ _
  refine ⟨R, hR, b.hasCompactSupport.of_isClosed_subset (isClosed_tsupport R) hsupp,
    hsupp.trans (hbOG.trans inter_subset_right), ?_⟩
  have hb : ∀ᶠ x in 𝓝 a, b (f x) = 1 :=
    hf.continuous.continuousAt.eventually b.eventuallyEq_one
  filter_upwards [hleft, hb] with x hx hbx
  change b (f x) • fderiv ℝ f (r (f x)) (-r (f x)) = _
  rw [hbx, one_smul, hx]
end Euclidean

end Poincare4D.H1.Handle
