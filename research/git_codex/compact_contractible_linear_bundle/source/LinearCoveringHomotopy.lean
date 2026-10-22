import LinearStrip

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Bundle Set Function Filter Topology unitInterval
open scoped Classical
namespace Poincare4D.CompactContractibleLinearBundle
variable {B : Type*} [TopologicalSpace B] [CompactSpace B] [T2Space B] [Nonempty B]
  (E : B × I → Type*) [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace ℂ E)]
  [FiberBundle ℂ E] [VectorBundle ℝ ℂ E]

/-- Compactness turns the actual linear strips into a numerable countable list,
with empty padding outside a finite list. -/
theorem finite_linear_strip_cover :
    ∃ (u : ℕ → Set B) (e : ℕ → Trivialization ℂ (π ℂ E)),
      NumerableCover u ∧ (∀ n, (e n).baseSet = u n ×ˢ univ) ∧
      (∀ n, (e n).IsLinear ℝ) := by
  choose u hu huo e he hel using exists_linearTrivialOn_prod_unitInterval E
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover u huo
    (fun b _ => mem_iUnion.mpr ⟨b,mem_of_mem_nhds (hu b)⟩)
  let a : Fin s.card → B := fun k => (s.equivFin.symm k).val
  let b₀ : B := Classical.arbitrary B
  let U : ℕ → Set B := fun n => if h : n < s.card then u (a ⟨n,h⟩) else ∅
  let C : ℕ → Trivialization ℂ (π ℂ E) := fun n =>
    if h : n < s.card then e (a ⟨n,h⟩) else (e b₀).restrOpen ∅ isOpen_empty
  have hU : ∀ b, ∃ n, U n ∈ 𝓝 b := by
    intro b
    obtain ⟨c,hc⟩ := mem_iUnion.mp (hs (mem_univ b))
    obtain ⟨hcs,hbc⟩ := mem_iUnion.mp hc
    let k := s.equivFin ⟨c,hcs⟩
    refine ⟨k.val,?_⟩
    have ha : a k = c := by simp [a,k]
    simpa [U,k.isLt,ha] using (huo c).mem_nhds hbc
  refine ⟨U,C,NumerableCover.of_paracompactSpace hU,?_,?_⟩
  · intro n
    by_cases h : n < s.card
    · simp [C,U,h,he]
    · simp [C,U,h,Trivialization.restrOpen]
  · intro n
    by_cases h : n < s.card
    · simpa [C,h] using hel (a ⟨n,h⟩)
    · letI := hel b₀
      simpa [C,h] using linear_restr E (e b₀) ∅ isOpen_empty

/-- The existing covering-homotopy core preserves actual real linearity. -/
theorem linear_covering_homotopy :
    ∃ e : E ≃ₜᶠ[ℂ, ℂ] (ContinuousMap.prodMap (.id B) (.const I 1)) *ᵖ E,
      ∀ x, IsLinearMap ℝ (e x) := by
  obtain ⟨u,e,hu,he,hl⟩ := finite_linear_strip_cover E
  letI : ∀ n, (e n).IsLinear ℝ := hl
  apply coveringHomotopyLemma_of_prop ℂ E
    (fun _ _ f => IsLinearMap ℝ f) (fun _ _ _ g g' hg hg' => ((hg'.mk' g').comp (hg.mk' g)).isLinear) hu e he
  intro n m x hx x' hx'
  convert (((e m).linearEquivAt ℝ x' hx').symm.toLinearMap.comp
    ((e n).linearEquivAt ℝ x hx).toLinearMap).isLinear using 1
  rfl

end Poincare4D.CompactContractibleLinearBundle
