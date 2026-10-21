import NativeLocalRateTarget
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeLocalRateCutoff

/-- Compact finite-bump version of the native cutoff. Unlike the old global
partition supplier, this needs NO SigmaCompactSpace assumption on W. -/
theorem exists_compact_cutoff
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [T2Space M]
    (K N : Set M) (hK : IsCompact K) (hN : IsOpen N) (hKN : K⊆N) :
    ∃ phi : M→ℝ,ContMDiff I 𝓘(ℝ,ℝ) ∞ phi ∧ (∀ x,phi x∈Icc 0 1) ∧
      (∀ x∈K,phi x=1) ∧ IsCompact (tsupport phi) ∧ tsupport phi⊆N := by
  have localBump : ∀ x : K,∃ f : SmoothBumpFunction I (x:M),tsupport f⊆N := by
    intro x
    obtain ⟨f,_,hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I:=I) (x:M)).mem_iff.mp
      (hN.mem_nhds (hKN x.2))
    exact ⟨f,hf⟩
  choose f hf using localBump
  let O : K→Set M := fun z=>interior {x | f z x=1}
  have hcover : K⊆⋃ z : K,O z := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x,hx⟩,?_⟩
    exact mem_interior_iff_mem_nhds.mpr (f ⟨x,hx⟩).eventuallyEq_one
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover O (fun _=>isOpen_interior) hcover
  let phi : M→ℝ := fun x=>1-∏ z∈s, (1-f z x)
  let C : Set M := ⋃ z∈s,tsupport (f z)
  have hC : IsCompact C := s.finite_toSet.isCompact_biUnion fun z _=>(f z).hasCompactSupport
  have hprodAll : ∀ t : Finset K,ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x=>∏ z∈t,(1-f z x)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using (contMDiff_const : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun _ : M=>(1:ℝ)))
    | @insert z t hz ih =>
      have hh := ((contMDiff_const (c:=(1:ℝ))).sub (f z).contMDiff).mul ih
      convert hh using 1
      funext x
      exact Finset.prod_insert hz
  have hprod := hprodAll s
  have hsupp : support phi⊆C := by
    intro x hx
    by_contra hn
    have hz : ∀ z∈s,f z x=0 := by
      intro z hz
      apply image_eq_zero_of_notMem_tsupport
      intro hx
      exact hn (mem_iUnion₂.mpr ⟨z,hz,hx⟩)
    have hone : (∏ z∈s,(1-f z x))=1 := by
      apply Finset.prod_eq_one
      intro z hzs
      rw [hz z hzs,sub_zero]
    exact hx (by dsimp [phi];rw [hone,sub_self])
  have hts : tsupport phi⊆C := closure_minimal hsupp hC.isClosed
  refine ⟨phi,contMDiff_const.sub hprod,?_,?_,hC.of_isClosed_subset (isClosed_tsupport phi) hts,?_⟩
  · intro x
    have h0 : 0≤∏ z∈s,(1-f z x) := Finset.prod_nonneg fun z _=>sub_nonneg.mpr (f z).le_one
    have h1 : (∏ z∈s,(1-f z x))≤1 := Finset.prod_le_one₀ (fun z _=>sub_nonneg.mpr (f z).le_one) (fun z _=>sub_le_self _ (f z).nonneg)
    exact ⟨sub_nonneg.mpr h1,by dsimp [phi];linarith⟩
  · intro x hx
    obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hs hx)
    have hz1 : f z x=1 := by
      have hh : x∈{y : M | f z y=1} := interior_subset hxz
      exact hh
    have hp0 : (∏ z∈s,(1-f z x))=0 := Finset.prod_eq_zero_iff.mpr ⟨z,hz,by rw [hz1,sub_self]⟩
    dsimp [phi]
    rw [hp0,sub_zero]
  · intro x hx
    obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hts hx)
    exact hf z hxz
end Poincare4D.NativeRelativeCriticalSwap.NativeLocalRateCutoff
