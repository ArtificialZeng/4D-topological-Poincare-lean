import DefiningSequence
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Sequences

/-!
# The quantitative content of "defining sequence", from compactness

Freedman 1982, pp. 423–424: the nondegenerate elements of a Whitehead decomposition are "the
components of `⋂ T_i`". `DefiningSequence` records the quantitative consequence actually used by the
shrinking criterion — the `π`-images of the components of `T i` become uniformly small
(`DefiningSequenceData.small`). Here it is derived from compactness: for a nested sequence of closed
sets `T i` of a compact metric space whose component-intersections `⋂ᵢ connectedComponentIn (T i) x`
lie in fibres of `π`, a sequence argument gives `small`. The key point is that in a compact Hausdorff
space "lying in the same connected component" is a *closed* relation (components are intersections of
clopen sets, `connectedComponent_eq_iInter_isClopen`), so limits of pairs of points in common components
of `T i` stay in a common component.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Filter Topology

section Components

variable {X : Type*} [TopologicalSpace X]

/-- In a compact Hausdorff space, "lying in the same connected component" is a closed relation. -/
theorem isClosed_sameComponent [CompactSpace X] [T2Space X] :
    IsClosed {p : X × X | p.2 ∈ connectedComponent p.1} := by
  have heq : {p : X × X | p.2 ∈ connectedComponent p.1} =
      ⋂ Z : {Z : Set X // IsClopen Z}, {p : X × X | p.1 ∈ Z.1 → p.2 ∈ Z.1} := by
    ext ⟨x, x'⟩
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h Z hx
      exact (isPreconnected_connectedComponent.subset_isClopen Z.2 ⟨x, mem_connectedComponent, hx⟩) h
    · intro h
      rw [connectedComponent_eq_iInter_isClopen x, mem_iInter]
      rintro ⟨Z, hZ, hxZ⟩
      exact h ⟨Z, hZ⟩ hxZ
  rw [heq]
  refine isClosed_iInter fun Z => ?_
  have : {p : X × X | p.1 ∈ Z.1 → p.2 ∈ Z.1} = (Prod.fst ⁻¹' Z.1)ᶜ ∪ Prod.snd ⁻¹' Z.1 := by
    ext p; simp [imp_iff_not_or]
  rw [this]
  exact (Z.2.isOpen.preimage continuous_fst).isClosed_compl.union
    (Z.2.isClosed.preimage continuous_snd)

/-- For a closed subset `K` of a compact Hausdorff space, "lying in the same component of `K`" is a
closed relation on `X × X`. -/
theorem isClosed_sameComponentIn [CompactSpace X] [T2Space X] {K : Set X} (hK : IsClosed K) :
    IsClosed {p : X × X | p.1 ∈ K ∧ p.2 ∈ connectedComponentIn K p.1} := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  have hRel : IsClosed {p : K × K | p.2 ∈ connectedComponent p.1} := isClosed_sameComponent
  have himg : {p : X × X | p.1 ∈ K ∧ p.2 ∈ connectedComponentIn K p.1} =
      Prod.map (Subtype.val : K → X) Subtype.val '' {p : K × K | p.2 ∈ connectedComponent p.1} := by
    ext ⟨x, x'⟩
    constructor
    · rintro ⟨hx, hx'⟩
      rw [connectedComponentIn_eq_image hx] at hx'
      obtain ⟨z, hz, hzx⟩ := hx'
      exact ⟨(⟨x, hx⟩, z), hz, Prod.ext rfl hzx⟩
    · rintro ⟨⟨z, z'⟩, hz, hp⟩
      simp only [Prod.map, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨z.2, ?_⟩
      rw [connectedComponentIn_eq_image z.2]
      exact ⟨z', hz, rfl⟩
  rw [himg]
  exact (hRel.isCompact.image (continuous_subtype_val.prodMap continuous_subtype_val)).isClosed

end Components

section Small

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X]

/-- For a nested sequence of closed sets whose component-intersections lie in fibres of `π`, the
`π`-images of the components become uniformly small (Freedman p. 423: "the components of `⋂ T_i`"). -/
theorem small_of_nested {π : X → Y} (hπ : Continuous π) {T : ℕ → Set X}
    (hTc : ∀ i, IsClosed (T i)) (hTa : ∀ i, T (i + 1) ⊆ T i)
    (hfib : ∀ x, ∀ x' ∈ ⋂ i, connectedComponentIn (T i) x, π x' = π x) :
    ∀ ε : ℝ, 0 < ε → ∃ i, ∀ x ∈ T i, ∀ x' ∈ connectedComponentIn (T i) x,
      dist (π x) (π x') < ε := by
  intro ε hε
  by_contra hcon
  push Not at hcon
  choose x hxT x' hx' hdist using hcon
  obtain ⟨a, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := x) (fun n => mem_univ _)
  obtain ⟨a', -, ψ, hψ, hlim'⟩ :=
    isCompact_univ.tendsto_subseq (x := fun n => x' (φ n)) (fun n => mem_univ _)
  have hψat : Tendsto ψ atTop atTop := tendsto_atTop_mono hψ.id_le tendsto_id
  have hlim2 : Tendsto (fun n => x (φ (ψ n))) atTop (𝓝 a) := hlim.comp hψat
  have hTmono : ∀ i j, i ≤ j → T j ⊆ T i := by
    intro i j hij
    induction hij with
    | refl => exact subset_rfl
    | step _ ih => exact (hTa _).trans ih
  have hmem : ∀ i, a' ∈ connectedComponentIn (T i) a := by
    intro i
    have hev : ∀ᶠ n in atTop, (x (φ (ψ n)), x' (φ (ψ n))) ∈
        {p : X × X | p.1 ∈ T i ∧ p.2 ∈ connectedComponentIn (T i) p.1} := by
      filter_upwards [eventually_ge_atTop i] with n hn
      have h1 : n ≤ ψ n := hψ.id_le n
      have h2 : ψ n ≤ φ (ψ n) := hφ.id_le (ψ n)
      have hn' : i ≤ φ (ψ n) := by omega
      exact ⟨hTmono i _ hn' (hxT _), connectedComponentIn_mono _ (hTmono i _ hn') (hx' _)⟩
    exact ((isClosed_sameComponentIn (hTc i)).mem_of_tendsto (hlim2.prodMk_nhds hlim') hev).2
  have hπeq : π a' = π a := hfib a a' (mem_iInter.2 hmem)
  have hd : Tendsto (fun n => dist (π (x (φ (ψ n)))) (π (x' (φ (ψ n))))) atTop
      (𝓝 (dist (π a) (π a'))) :=
    ((hπ.tendsto a).comp hlim2).dist ((hπ.tendsto a').comp hlim')
  have hge : ε ≤ dist (π a) (π a') := ge_of_tendsto hd (Eventually.of_forall fun n => hdist _)
  rw [hπeq, dist_self] at hge
  linarith

/-- `DefiningSequenceData` from a nested closed defining sequence whose component-intersections lie
in fibres, together with the two set-theoretic compatibility conditions. -/
theorem definingSequenceData_of_nested {π : X → Y} (hπ : Continuous π) {T : ℕ → Set X}
    (hTc : ∀ i, IsClosed (T i)) (hTa : ∀ i, T (i + 1) ⊆ T i)
    (hfib : ∀ x, ∀ x' ∈ ⋂ i, connectedComponentIn (T i) x, π x' = π x)
    (hsub : ∀ i, ∀ x ∈ T i, π ⁻¹' {π x} ⊆ connectedComponentIn (T i) x)
    (hsing : ∀ i, ∀ x, x ∉ T i → ∀ x', π x' = π x → x' = x) : DefiningSequenceData π T :=
  ⟨hsub, hsing, small_of_nested hπ hTc hTa hfib⟩

end Small

end Poincare4D.BingShrinking

end
