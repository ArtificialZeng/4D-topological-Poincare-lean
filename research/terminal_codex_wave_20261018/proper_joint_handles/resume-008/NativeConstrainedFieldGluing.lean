import NativeInteriorFamilyFields

noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace Function Manifold
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeComparisonTransport

/- The native partition argument from frozen CompactRegularSlabField is
extended to the spatial rate and two simultaneous linear constraints.
There is no boundaryless model hypothesis. -/
theorem glue_compact_fields_with_constraints
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (rate : (y:M)→TangentSpace I y→L[ℝ]ℝ)
    (ι : Type*) (height : ι→(y:M)→TangentSpace I y→L[ℝ]ℝ)
    (B : ι→Set M) (K : Set M) (hcompact : IsCompact K)
    (hlocal : ∀x:K,∃O:Set M,x.val∈O ∧ IsOpen O ∧
      ∃W:(y:M)→TangentSpace I y,
        (∀y∈O,rate y (W y)=-1) ∧
        ContMDiffOn I I.tangent ∞ (fun y=>(⟨y,W y⟩ : TangentBundle I M)) O ∧
        ∀i y, y∈O→y∈B i→height i y (W y)=0) :
    ∃V:(y:M)→TangentSpace I y,
      ContMDiff I I.tangent ∞ (fun y=>(⟨y,V y⟩ : TangentBundle I M)) ∧
      IsCompact (tsupport V) ∧
      (∀y∈K,rate y (V y)=-1) ∧
      (∀y,-1≤rate y (V y) ∧
        rate y (V y)≤0) ∧
      ∀i y, y∈B i→height i y (V y)=0 := by
  choose U hUmem hUopen W hWdf hWsec hWheight using hlocal
  have hKclosed : IsClosed K := hcompact.isClosed
  have _ : LocallyCompactSpace H := I.locallyCompactSpace
  have _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  rcases exists_open_between_and_isCompact_closure hcompact isOpen_univ (subset_univ K)
    with ⟨W₀, hW₀open, hKW₀, hW₀cl, hW₀compact⟩
  let U' : K → Set M := fun x => U x ∩ W₀
  have hU'mem : ∀ x : K, x.1 ∈ U' x := fun x => ⟨hUmem x, hKW₀ x.2⟩
  have hU'open : ∀ x : K, IsOpen (U' x) := fun x => (hUopen x).inter hW₀open
  have hcov : K ⊆ ⋃ x : K, U' x := by
    intro y hy
    exact Set.mem_iUnion_of_mem ⟨y, hy⟩ (hU'mem ⟨y, hy⟩)
  rcases SmoothPartitionOfUnity.exists_isSubordinate (I := I) (s := K) (U := U')
    (hs := hKclosed) (ho := hU'open) (hU := hcov) with ⟨ρ, hρsub⟩
  let V : (x : M) → TangentSpace I x := fun y => ∑ᶠ x : K, (ρ x y : ℝ) • (W x y : TangentSpace I y)
  have hdfsum : ∀ y : M,
      rate y (V y) =
        -(∑ᶠ x : K, (ρ x y : ℝ)) := by
    intro y
    let L : TangentSpace I y →L[ℝ] ℝ := rate y
    have hVdef : rate y (V y) = L (V y) := by
      rfl
    rw [hVdef]
    have hfinSupportρ : Function.HasFiniteSupport (fun x : K => ρ x y) := by
      have hlf : LocallyFinite (fun x : K => {z : M | ρ x z ≠ 0}) := ρ.locallyFinite
      have hlfy := hlf y
      rcases hlfy with ⟨N, hN, hfinN⟩
      have hsub : (Function.support fun x : K => ρ x y) ⊆
          {x : K | ((fun x : K => {z : M | ρ x z ≠ 0}) x ∩ N).Nonempty} := by
        intro x hx
        rw [Function.support] at hx
        exact ⟨y, ⟨hx, mem_of_mem_nhds hN⟩⟩
      exact Set.Finite.subset hfinN hsub
    have hfinSupport : Function.HasFiniteSupport (fun x : K => ρ x y • W x y) := by
      exact Set.Finite.subset hfinSupportρ (by intro x hx; exact fun hρ0 => hx (by simp [hρ0]))
    have hlin : L (V y) = ∑ᶠ x : K, L (ρ x y • W x y) := by
      dsimp [V]
      have hmap := (AddMonoidHom.map_finsum (g := (L : TangentSpace I y →+ ℝ)) (hf := hfinSupport))
      simpa using hmap
    rw [hlin]
    have hterm : ∀ x : K, L (ρ x y • W x y) = ρ x y • L (W x y) := by
      intro x
      rw [map_smul]
    have hrew : (∑ᶠ x : K, L (ρ x y • W x y)) = ∑ᶠ x : K, ρ x y • (-1 : ℝ) := by
      apply finsum_congr
      intro x
      rw [hterm x]
      by_cases hyU : y ∈ U' x
      · have hdf := hWdf x y hyU.1
        have hLval : L (W x y) = -1 := by
          exact hdf
        rw [hLval]
      · have hρ0 : ρ x y = 0 := by
          have hts' : y ∉ tsupport (ρ x) := fun h => hyU (hρsub x h)
          have hnot : y ∉ Function.support (ρ x) := fun hs => hts' (subset_closure hs)
          by_contra h
          exact hnot (by simpa [Function.support] using h)
        simp [hρ0]
    rw [hrew]
    have hsum : (∑ᶠ x : K, ρ x y • (-1 : ℝ)) = -(∑ᶠ x : K, (ρ x y : ℝ)) := by
      have hsmul' : (∑ᶠ x : K, ρ x y • (-1 : ℝ)) = (∑ᶠ x : K, ρ x y) • (-1 : ℝ) := by
        exact (finsum_smul' hfinSupportρ (-1 : ℝ)).symm
      rw [hsmul']
      simp
    exact hsum
  refine ⟨V, ?_, ?_, ?_, ?_, ?_⟩
  · have hsummand : ∀ x : K, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun y : M => (⟨y, ρ x y • W x y⟩ : TangentBundle I M)) := by
      intro x
      have hcoerce : (ρ x : M → ℝ) = (ρ x).1 := rfl
      have hρOn : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (ρ x : M → ℝ) (U' x) := by
        have hc' : ContMDiffOn I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) (ρ x : M → ℝ) Set.univ := by
          simpa [hcoerce] using (ρ x).property.contMDiffOn
        exact (hc'.mono (subset_univ _)).of_le le_rfl
      exact (ContMDiffOn.smul_section_of_tsupport (u := U' x) hρOn (hU'open x) (hρsub x)
        ((hWsec x).mono (by intro y hy; exact hy.1)))
    have hfin : LocallyFinite (fun x : K => {y : M | ρ x y • W x y ≠ 0}) := by
      exact ρ.locallyFinite.subset (fun x => by
        intro y hy
        have hρy : ρ x y ≠ 0 := by
          intro hρ0
          apply hy
          simp [hρ0]
        exact hρy)
    simpa [V] using (ContMDiff.finsum_section_of_locallyFinite hfin hsummand)
  · have hmem : ∀ y, y ∈ Function.support V → y ∈ ⋃ x : K, tsupport (ρ x) := by
      intro y hy
      by_contra hnot
      have hy' : V y ≠ 0 := hy
      apply hy'
      have hall : ∀ x : K, (ρ x y : ℝ) • (W x y : TangentSpace I y) = 0 := by
        intro x
        by_contra hx
        apply hnot
        exact Set.mem_iUnion.mpr ⟨x, subset_closure (by
          intro hρ0
          apply hx
          simp [hρ0])⟩
      have hV0 : (∑ᶠ x : K, (ρ x y : ℝ) • (W x y : TangentSpace I y)) = 0 :=
        finsum_eq_zero_of_forall_eq_zero hall
      simpa [V] using hV0
    have hsupp₀ : Function.support V ⊆ W₀ := by
      intro y hy
      rcases Set.mem_iUnion.mp (hmem y hy) with ⟨x, hx⟩
      exact (hρsub x hx).2
    have hts : tsupport V ⊆ closure W₀ := closure_mono hsupp₀
    exact hW₀compact.of_isClosed_subset (isClosed_tsupport V) hts
  · intro y hy
    rw [hdfsum y]
    have hs1 : (∑ᶠ x : K, ρ x y) = 1 := ρ.sum_eq_one hy
    rw [hs1]
  · intro y
    rw [hdfsum y]
    have hnonneg : 0 ≤ ∑ᶠ x : K, (ρ x y : ℝ) := finsum_nonneg (fun x => ρ.nonneg x y)
    have hle1 : (∑ᶠ x : K, (ρ x y : ℝ)) ≤ 1 := ρ.sum_le_one y
    constructor <;> linarith
  · intro i y hy
    let L : TangentSpace I y →L[ℝ] ℝ := height i y
    change L (V y)=0
    have hfinSupportρ : Function.HasFiniteSupport (fun x : K => ρ x y) := by
      have hlf : LocallyFinite (fun x : K => {z : M | ρ x z ≠ 0}) := ρ.locallyFinite
      obtain ⟨N,hN,hfinN⟩ := hlf y
      apply Set.Finite.subset hfinN
      intro x hx
      exact ⟨y,⟨hx,mem_of_mem_nhds hN⟩⟩
    have hfinSupport : Function.HasFiniteSupport (fun x : K => ρ x y • W x y) :=
      Set.Finite.subset hfinSupportρ (by intro x hx; exact fun hρ0 => hx (by simp [hρ0]))
    have hlin : L (V y)=∑ᶠx:K,L (ρ x y • W x y) := by
      exact AddMonoidHom.map_finsum (g:=(L:TangentSpace I y→+ℝ)) (hf:=hfinSupport)
    rw [hlin]
    apply finsum_eq_zero_of_forall_eq_zero
    intro x
    rw [map_smul]
    by_cases hyU : y∈U' x
    · have hL : L (W x y)=0 := hWheight x i y hyU.1 hy
      rw [hL,smul_zero]
    · have hρ0 : ρ x y=0 := by
        by_contra h
        exact hyU (hρsub x (subset_closure h))
      rw [hρ0,zero_smul]

end Poincare4D.NativeComparisonTransport
