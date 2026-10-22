import RelativeSpatialFamilyTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRelativeSpatialFamilyPatch

/-- Finite native bump cutoffs, enlarged first to be one on an actual open
neighborhood of the compact set. No sigma compactness is required. -/
theorem compact_room_cutoff
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [T2Space M]
    (K G : Set M) (hK : IsCompact K) (hG : IsOpen G) (hKG : K ⊆ G) :
    ∃ (O : Set M) (φ : M → ℝ), IsOpen O ∧ K ⊆ O ∧ O ⊆ G ∧
      ContMDiff I 𝓘(ℝ,ℝ) ∞ φ ∧ (∀ z, φ z ∈ Icc 0 1) ∧
      IsCompact (tsupport φ) ∧ tsupport φ ⊆ G ∧ ∀ z ∈ O, φ z = 1 := by
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨O,hO,hKO,hOG,hOc⟩ := exists_open_between_and_isCompact_closure hK hG hKG
  obtain ⟨φ,hφ,hφb,hφone,hφc,hφG⟩ :=
    NativeRelativeCriticalSwap.NativeLocalRateCutoff.exists_compact_cutoff
      I (closure O) G hOc hG hOG
  exact ⟨O,φ,hO,hKO,subset_closure.trans hOG,hφ,hφb,hφc,hφG,
    fun z hz => hφone z (subset_closure hz)⟩

/-- The supported local difference is genuinely smooth after zero extension.
The arbitrary values of the local field outside G impose no regularity input. -/
theorem supported_difference_smooth
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (G : Set M) (hG : IsOpen G)
    (old localV : (z : M) → TangentSpace I z)
    (hold : ContMDiff I I.tangent ∞ (fun z => (⟨z,old z⟩ : TangentBundle I M)))
    (hlocal : ContMDiffOn I I.tangent ∞
      (fun z => (⟨z,localV z⟩ : TangentBundle I M)) G)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ,ℝ) ∞ φ) (hφG : tsupport φ ⊆ G) :
    ContMDiff I I.tangent ∞
      (fun z => (⟨z,old z + φ z • (localV z - old z)⟩ : TangentBundle I M)) := by
  have hdiff := hlocal.sub_section hold.contMDiffOn
  have hs := ContMDiffOn.smul_section_of_tsupport
    (u := G) hφ.contMDiffOn hG hφG hdiff
  exact hold.add_section hs

theorem linear_patch_value
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ) (v w : E) (a : ℝ) :
    L (v + a • (w-v)) = L v + a * (L w-L v) := by
  simp only [map_add,map_smul,map_sub,smul_eq_mul]

theorem normalized_patch_bounds {r a : ℝ} (hr : r ∈ Icc (-1) 0) (ha : a ∈ Icc 0 1) :
    r + a * (-1-r) ∈ Icc (-1) 0 := by
  have hlo := mul_nonneg (sub_nonneg.mpr ha.2) (show 0 ≤ r+1 by linarith [hr.1])
  have hup := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.2) hr.2
  constructor <;> nlinarith only [hlo,hup,ha.1]

end Poincare4D.ActualRelativeSpatialFamilyPatch
