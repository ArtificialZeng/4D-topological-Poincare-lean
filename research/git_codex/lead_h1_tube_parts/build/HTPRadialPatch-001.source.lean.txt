import HTPRadial

/-! Compact-core isolation and local weighted radial patches, before finite assembly. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped ContDiff
namespace Poincare4D.H1.Handle

/-- A local parameter neighborhood of an embedded compact set can be isolated by an ambient
open neighborhood. This avoids other parts of the compact core in local radial extensions. -/
theorem htp_isolate_compact_core {D M : Type*} [TopologicalSpace D] [TopologicalSpace M]
    [T2Space M] (f : D → M) (hf : Continuous f) (K : Set D) (hK : IsCompact K)
    (hi : InjOn f K) (a : D) (haK : a ∈ K) (A : Set D) (hA : A ∈ 𝓝 a) :
    ∃ O : Set M, IsOpen O ∧ f a ∈ O ∧ ∀ x ∈ K, f x ∈ O → x ∈ A := by
  obtain ⟨B, hBA, hB, haB⟩ := mem_nhds_iff.mp hA
  have hrem : IsCompact (f '' (K \ B)) := (hK.diff hB).image hf
  refine ⟨(f '' (K \ B))ᶜ, hrem.isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨x, hx, hxa⟩
    have hxa' : x = a := hi hx.1 haK hxa
    exact hx.2 (hxa' ▸ haB)
  · intro x hxK hxO
    by_contra hxA
    exact hxO ⟨x, ⟨hxK, fun hxB => hxA (hBA hxB)⟩, rfl⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A weighted radial patch agrees with its prescribed weighted value on the WHOLE compact
embedded core, not merely near its centre. Such patches can be summed and normalized. -/
theorem htp_exists_weighted_radial_patch (f : E → F) (hf : ContDiff ℝ ∞ f)
    (K : Set E) (hK : IsCompact K) (hinj : InjOn f K) (a : E) (haK : a ∈ K)
    (hi : Injective (fderiv ℝ f a)) (G : Set F) (hG : IsOpen G) (haG : f a ∈ G) :
    ∃ (b : F → ℝ) (R : F → F), ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ R ∧
      IsCompact (tsupport b) ∧ IsCompact (tsupport R) ∧ tsupport b ⊆ G ∧ tsupport R ⊆ G ∧
      (∀ y, 0 ≤ b y) ∧ (∀ᶠ y in 𝓝 (f a), b y = 1) ∧
      ∀ x ∈ K, R (f x) = b (f x) • fderiv ℝ f x (-x) := by
  obtain ⟨R0, hR0, _hc0, _hs0, heq⟩ := htp_exists_local_radial_extension f hf a hi G hG haG
  obtain ⟨O, hO, haO, havoid⟩ := htp_isolate_compact_core f hf.continuous K hK hinj a haK
    {x | R0 (f x) = fderiv ℝ f x (-x)} heq
  obtain ⟨d, hd, hdOG⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hO.inter hG).mem_nhds ⟨haO, haG⟩)
  let b : ContDiffBump (f a) :=
    { rIn := d / 2, rOut := d, rIn_pos := half_pos hd, rIn_lt_rOut := half_lt_self hd }
  have hbOG : tsupport (b : F → ℝ) ⊆ O ∩ G := by rw [b.tsupport_eq]; exact hdOG
  let R : F → F := fun y => b y • R0 y
  have hsupp : tsupport R ⊆ tsupport (b : F → ℝ) := tsupport_smul_subset_left _ _
  refine ⟨b, R, b.contDiff, b.contDiff.smul hR0, b.hasCompactSupport,
    b.hasCompactSupport.of_isClosed_subset (isClosed_tsupport R) hsupp,
    hbOG.trans inter_subset_right, hsupp.trans (hbOG.trans inter_subset_right),
    (fun _ => b.nonneg), b.eventuallyEq_one, ?_⟩
  intro x hx
  by_cases hb : f x ∈ tsupport (b : F → ℝ)
  · change b (f x) • R0 (f x) = _
    rw [havoid x hx (hbOG hb).1]
  · change b (f x) • R0 (f x) = _
    rw [image_eq_zero_of_notMem_tsupport hb, zero_smul, zero_smul]

end Poincare4D.H1.Handle
