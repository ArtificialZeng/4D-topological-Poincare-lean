import CappedComparisonFamilyField

noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace Function Manifold
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeComparisonTransport

/-- The compact cutoff used by the actual suspension. The native model may
have boundary; the proof uses a smooth partition of unity on that model. -/
theorem exists_native_compact_cutoff
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (K N : Set M) (hK : IsCompact K) (hN : IsOpen N) (hKN : K⊆N) :
    ∃ψ:M→ℝ,ContMDiff I 𝓘(ℝ,ℝ) ∞ ψ ∧ (∀x,ψ x∈Icc 0 1) ∧
      (∀x∈K,ψ x=1) ∧ IsCompact (tsupport ψ) ∧ tsupport ψ⊆N := by
  have _ : LocallyCompactSpace H := I.locallyCompactSpace
  have _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨O,hO,hKO,hON,hOc⟩ := exists_open_between_and_isCompact_closure hK hN hKN
  obtain ⟨ρ,hρsub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I:=I) (s:=K)
    (U:=fun i:Fin 2=>if i=0 then O else Kᶜ) hK.isClosed
    (by intro i; split_ifs
        · exact hO
        · exact hK.isClosed.isOpen_compl)
    (by intro x hx; exact mem_iUnion.mpr ⟨0,by simpa using hKO hx⟩)
  let ψ : M→ℝ := ρ 0
  have hsum (x:M) : (∑ᶠi:Fin 2,ρ i x)=ρ 0 x+ρ 1 x := by
    rw [finsum_eq_sum_of_fintype]
    simp
  have hts : tsupport ψ⊆closure O := (hρsub 0).trans (by simpa using (subset_closure : O⊆closure O))
  refine ⟨ψ,(ρ 0).property,?_,?_,hOc.of_isClosed_subset (isClosed_tsupport ψ) hts,hts.trans hON⟩
  · intro x
    refine ⟨ρ.nonneg 0 x,?_⟩
    have hs := ρ.sum_le_one x
    rw [hsum] at hs
    exact (le_add_of_nonneg_right (ρ.nonneg 1 x)).trans hs
  · intro x hx
    have hz : ρ 1 x=0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      have hh := hρsub 1 h
      have hc : x∈Kᶜ := by simpa using hh
      exact hc hx
    have hs := ρ.sum_eq_one hx
    rw [hsum,hz,add_zero] at hs
    exact hs

/-- The reference temporal cutoff, equal to one on the whole parameter
interval and supported in [-1,2]. -/
def temporalCutoff (s : ℝ) : ℝ :=
  Real.smoothTransition (2-s)*Real.smoothTransition (s+1)

theorem temporalCutoff_smooth : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ temporalCutoff :=
  ((Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))).contMDiff

theorem temporalCutoff_one {s : ℝ} (hs : s∈Icc 0 1) : temporalCutoff s=1 := by
  unfold temporalCutoff
  rw [Real.smoothTransition.one_of_one_le (by linarith [hs.2]),
    Real.smoothTransition.one_of_one_le (by linarith [hs.1]),one_mul]

theorem temporalCutoff_bounds (s : ℝ) : temporalCutoff s∈Icc 0 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩

theorem temporalCutoff_support : tsupport temporalCutoff⊆Icc (-1:ℝ) 2 := by
  apply closure_minimal _ isClosed_Icc
  intro s hs
  have hleft : -1<s := by
    by_contra h
    have hz := Real.smoothTransition.zero_of_nonpos (show s+1≤0 by linarith)
    exact hs (by simp [temporalCutoff,hz])
  have hright : s<2 := by
    by_contra h
    have hz := Real.smoothTransition.zero_of_nonpos (show 2-s≤0 by linarith)
    exact hs (by simp [temporalCutoff,hz])
  exact ⟨hleft.le,hright.le⟩
end Poincare4D.NativeComparisonTransport
