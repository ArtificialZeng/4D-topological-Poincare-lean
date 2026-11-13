import HNFAssembly
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle

def HNFfc (k : ℕ) : Disk k →L[ℝ] ℝ :=
  if h : 0 < k then EuclideanSpace.proj ⟨0, h⟩ else 0

@[simp] theorem HNFfc_apply {k : ℕ} (x : Disk k) : HNFfc k x = fc x := by
  unfold HNFfc fc
  split <;> rfl

theorem HNFbox_convex (k : ℕ) :
    Convex ℝ {w : MS k | ‖w.1‖ ≤ 40 ∧ ‖w.2‖ ≤ 40} := by
  convert (convex_closedBall (0 : Disk k) (40 : ℝ)).prod
      (convex_closedBall (0 : Disk (5-k)) (40 : ℝ)) using 1
  ext w
  simp

theorem HNFbox_interior (k : ℕ) (w : MS k) (hx : ‖w.1‖ < 40) (hz : ‖w.2‖ < 40) :
    w ∈ interior {w : MS k | ‖w.1‖ ≤ 40 ∧ ‖w.2‖ ≤ 40} := by
  apply mem_interior_iff_mem_nhds.2
  have hs : IsOpen {w : MS k | ‖w.1‖ < 40 ∧ ‖w.2‖ < 40} := by
    exact (isOpen_lt (continuous_fst.norm) continuous_const).inter
      (isOpen_lt (continuous_snd.norm) continuous_const)
  exact Filter.mem_of_superset (hs.mem_nhds ⟨hx,hz⟩) (fun _ h => ⟨h.1.le,h.2.le⟩)

theorem HNFhalf_unique (k : ℕ) (L : MS k →L[ℝ] ℝ) (w : MS k)
    (hx : ‖w.1‖ < 40) (hz : ‖w.2‖ < 40) (hL : 0 < L w) :
    UniqueMDiffOn 𝓘(ℝ, MS k)
      ({w | 0 ≤ L w} ∩ {w : MS k | ‖w.1‖ ≤ 40 ∧ ‖w.2‖ ≤ 40}) := by
  apply UniqueDiffOn.uniqueMDiffOn
  apply uniqueDiffOn_convex ((convex_halfSpace_ge (show IsLinearMap ℝ (fun w => L w) from ⟨L.map_add, L.map_smul⟩) 0).inter (HNFbox_convex k))
  refine ⟨w, ?_⟩
  rw [interior_inter]
  refine ⟨?_, HNFbox_interior k w hx hz⟩
  apply mem_interior_iff_mem_nhds.2
  exact Filter.mem_of_superset ((isOpen_lt continuous_const L.continuous).mem_nhds hL)
    (fun v h => (show 0 ≤ L v from le_of_lt h))

theorem HNFpositive_vector (k : ℕ) (hk : 0 < k) :
    ∃ x : Disk k, ‖x‖ < 40 ∧ 0 < fc x := by
  let v : Disk k := EuclideanSpace.single ⟨0,hk⟩ 1
  have hv : fc v = 1 := by simp [fc, hk, v]
  let t : ℝ := (1 + ‖v‖)⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨t • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have hh : t * ‖v‖ < 1 := by
      dsimp [t]
      rw [inv_mul_lt_iff₀ (by positivity : 0 < 1 + ‖v‖)]
      linarith
    linarith
  · rw [← HNFfc_apply]
    change 0 < HNFfc k (t • v)
    simp only [map_smul, HNFfc_apply, hv, smul_eq_mul, mul_one]
    exact ht

theorem hnf_domainTarget_holds : hnf_domainTarget := by
  intro p k hk hk2
  cases p with
  | interior =>
    simp only [modelRegion, modelDomain, univ_inter]
    exact (uniqueDiffOn_convex (HNFbox_convex k)
      ⟨0, HNFbox_interior k 0 (by simp) (by simp)⟩).uniqueMDiffOn
  | half s =>
    obtain ⟨z, hz, hp⟩ := HNFpositive_vector (5-k) (by omega)
    simpa [modelRegion, modelDomain] using HNFhalf_unique k ((HNFfc (5-k)).comp (ContinuousLinearMap.snd ℝ (Disk k) (Disk (5-k))))
      (0,z) (by simp) hz (by simpa using hp)
  | mixed s =>
    obtain ⟨x, hx, hp⟩ := HNFpositive_vector k (by omega)
    simpa [modelRegion, modelDomain] using HNFhalf_unique k ((HNFfc k).comp (ContinuousLinearMap.fst ℝ (Disk k) (Disk (5-k))))
      (x,0) hx (by simp) (by simpa using hp)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Domain regularity is supplied here; exactly two analytic predicates remain. -/
theorem handleNormalFormTarget_of_signControl_coordinates (hA : hnf_signControlTarget U)
    (hQ : hnf_coordinatesTarget) : handleNormalFormTarget U :=
  handleNormalFormTarget_of_HNF hA hQ hnf_domainTarget_holds

end Poincare4D.H1.Handle
