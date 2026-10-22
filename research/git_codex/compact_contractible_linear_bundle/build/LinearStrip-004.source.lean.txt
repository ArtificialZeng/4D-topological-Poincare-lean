/-
The interval gluing construction in this file adapts
ClassifyingBundles/IsTrivialOn.lean, Copyright (c) 2026 Ben Eltschig,
released under the Apache 2.0 license as described in that source's LICENSE.
The extension retains real fibre linearity at every gluing step.
The original supplier is preserved unchanged.
-/
import LinearBundleTarget
import ClassifyingBundles.NumerableBundle

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Bundle Set Function Filter Topology unitInterval
open scoped Classical
namespace Poincare4D.CompactContractibleLinearBundle
variable {B : Type*} [TopologicalSpace B] (E : B → Type*)
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace ℂ E)]

/-- A local trivialization with its linearity retained explicitly. -/
def LinearTrivialOn (u : Set B) : Prop :=
  ∃ e : Trivialization ℂ (π ℂ E), e.baseSet = u ∧ e.IsLinear ℝ

lemma linear_restr (e : Trivialization ℂ (π ℂ E)) [e.IsLinear ℝ]
    (u : Set B) (hu : IsOpen u) : (e.restrOpen u hu).IsLinear ℝ := by
  constructor
  intro b hb
  exact e.linear ℝ hb.1

lemma linear_union (e e' : Trivialization ℂ (π ℂ E))
    [e.IsLinear ℝ] [e'.IsLinear ℝ]
    (h : (π ℂ E ⁻¹' (e.baseSet ∩ e'.baseSet)).EqOn e e') :
    (e.union e' h).IsLinear ℝ := by
  constructor
  intro b hb
  by_cases he : b ∈ e.baseSet
  · convert e.linear ℝ he using 1
    ext v
    change (e.source.piecewise e e' ⟨b,v⟩).2 = _
    simp [Set.piecewise, Trivialization.source_eq, he]
  · have he' : b ∈ e'.baseSet := hb.resolve_left he
    convert e'.linear ℝ he' using 1
    ext v
    change (e.source.piecewise e e' ⟨b,v⟩).2 = _
    simp [Set.piecewise, Trivialization.source_eq, he]

lemma LinearTrivialOn.restrict {u v : Set B} (h : LinearTrivialOn E u)
    (hv : IsOpen v) (hvu : v ⊆ u) : LinearTrivialOn E v := by
  obtain ⟨e,he,hl⟩ := h
  letI := hl
  exact ⟨e.restrOpen v hv, by simp [Trivialization.restrOpen,he,inter_eq_right.mpr hvu],
    linear_restr E e v hv⟩



lemma linearTrivialOn_prod_unitInterval (E : B × I → Type*) [TopologicalSpace (TotalSpace ℂ E)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, TopologicalSpace (E b)] [IsFiberBundle ℂ E] {u : Set B} (hu : IsOpen u)
    (hu' : ∀ t, ∃ w ∈ 𝓝 t, IsOpen w ∧ LinearTrivialOn E (u ×ˢ w)) :
    LinearTrivialOn E (u ×ˢ Set.univ) := by
  /- Using induction, we can reduce this to proving that certain sets `v₁ v₂ : Set I` for which
  which `u ×ˢ v₁` / `u ×ˢ v₂` is trivial can be glued. -/
  refine (unitInterval.induction' (fun t ↦ ?_) ?_
    (motive := fun v ↦ IsOpen v ∧ LinearTrivialOn E (u ×ˢ v))).2
  · obtain ⟨v,hv,hvo,hvl⟩ := hu' t
    exact ⟨v,hv,hvo,hvl⟩
  · intro t t' ht v₁ hv₁' ⟨hv₁, h₁⟩ v₂ hv₂' ⟨hv₂, h₂⟩
    replace hv₁' := subset_of_mem_nhdsSet hv₁'; replace hv₂' := subset_of_mem_nhdsSet hv₂'
    refine ⟨Set.Iio t' ∪ v₂, (isOpen_Iio.union hv₂).mem_nhdsSet.2 (by grind),
      isOpen_Iio.union hv₂, ?_⟩
    obtain ⟨e₁,he₁,hl₁⟩ := h₁
    obtain ⟨e₂,he₂,hl₂⟩ := h₂
    letI := hl₁
    letI := hl₂
    -- It suffices to modify `e₂` so it agrees with `e₁` on `u ×ˢ (Set.Iio t' ∩ v₂)`.
    suffices h : ∃ e₂' : Trivialization ℂ (π ℂ E), e₂'.baseSet = u ×ˢ v₂ ∧ e₂'.IsLinear ℝ ∧
        ((π ℂ E) ⁻¹' u ×ˢ (Set.Iio t' ∩ v₂)).EqOn e₁ e₂' by
      obtain ⟨e₂', he₂', hl₂', h⟩ := h
      letI := hl₂'
      letI := linear_restr E e₁ (u ×ˢ Set.Iio t') (hu.prod isOpen_Iio)
      have := e₁.restrOpen (u ×ˢ Set.Iio t') (hu.prod isOpen_Iio)
      refine ⟨(e₁.restrOpen (u ×ˢ Set.Iio t') (hu.prod isOpen_Iio)).union e₂' fun x hx ↦ ?_, ?_, ?_⟩
      · refine h ?_
        simp only [Trivialization.restrOpen, he₁, he₂'] at hx ⊢
        grind
      · simp [Trivialization.restrOpen, he₁, he₂', ← Set.prod_inter,
          Set.inter_eq_right.2 <| Set.Iio_subset_Iic_self.trans hv₁']
      · exact linear_union E _ _ _
    let e₂' : Trivialization ℂ (π ℂ E) := {
      toFun x := Prod.map id (e₂.coordChange e₁ (x.1.1, t' ⊓ x.1.2)) (e₂ x)
      invFun x := e₂.invFun <| Prod.map id (e₁.coordChange e₂ (x.1.1, t' ⊓ x.1.2)) x
      source := e₂.source
      target := e₂.target
      map_source' x hx := by simpa [e₂.source_eq, e₂.target_eq, e₂.coe_fst hx] using hx
      map_target' x hx := e₂.map_target <| by simpa [e₂.target_eq] using hx
      left_inv' x hx := by
        simp (disch := grind [e₂.source_eq]) [Prod.map, e₂.coordChange_coordChange]
      right_inv' x hx := by
        simp (disch := grind [e₂.target_eq]) [Prod.map, e₁.coordChange_coordChange]
      open_source := e₂.open_source
      open_target := e₂.open_target
      continuousOn_toFun := by
        refine .congr (.comp ?_ e₂.continuousOn e₂.mapsTo
            (g := fun x ↦ Prod.map id (e₂.coordChange e₁ (x.1.1, min t' x.1.2)) x))
          fun x hx ↦ by simp [hx]
        exact .prodMk (by fun_prop) <| e₂.continuousOn_coordChange _ (by fun_prop) (by fun_prop)
          fun x hx ↦ by grind [e₂.target_eq]
      continuousOn_invFun := by
        refine e₂.continuousOn_invFun.comp ?_ fun x hx ↦ by grind [e₂.target_eq]
        exact .prodMk (by fun_prop) <| e₁.continuousOn_coordChange _ (by fun_prop) (by fun_prop)
          fun x hx ↦ by grind [e₂.target_eq]
      baseSet := e₂.baseSet
      open_baseSet := e₂.open_baseSet
      source_eq := e₂.source_eq
      target_eq := e₂.target_eq
      proj_toFun x hx := by simp [hx] }
    refine ⟨e₂', he₂, ?_, fun x hx ↦ ?_⟩
    · constructor
      intro b hb
      have hbc : (b.1, t' ⊓ b.2) ∈ e₂.baseSet ∩ e₁.baseSet := by
        simp only [he₂,he₁] at hb ⊢
        constructor <;> grind
      convert ((e₂.coordChangeL ℝ e₁ (b.1,t' ⊓ b.2)).toLinearMap.comp
        (e₂.linearEquivAt ℝ b hb).toLinearMap).isLinear using 1
      ext v
      exact (e₂.coordChangeL_apply' e₁ hbc _).symm
    · simp [e₂', Prod.ext_iff, show x ∈ e₁.source by grind [e₁.source_eq],
      show x ∈ e₂.source by grind [e₂.source_eq], show x.1.2 ≤ t' by grind,
      show x.proj ∈ e₂.baseSet by grind]




/-- Linear local product strips, from the genuine vector-bundle atlas alone. -/
lemma exists_linearTrivialOn_prod_unitInterval (E : B × I → Type*)
    [TopologicalSpace (TotalSpace ℂ E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle ℂ E] [VectorBundle ℝ ℂ E] (b : B) :
    ∃ u ∈ 𝓝 b, IsOpen u ∧ LinearTrivialOn E (u ×ˢ univ) := by
  suffices h : ∃ u ∈ 𝓝 b, IsOpen u ∧ ∀ t ∈ (univ : Set I),
      ∃ w ∈ 𝓝 t, IsOpen w ∧ LinearTrivialOn E (u ×ˢ w) by
    obtain ⟨u,hu,huo,huw⟩ := h
    exact ⟨u,hu,huo,linearTrivialOn_prod_unitInterval E huo (fun t => huw t trivial)⟩
  refine unitInterval.induction' (fun t => ?_) ?_
    (motive := fun v => ∃ u ∈ 𝓝 b, IsOpen u ∧ ∀ t ∈ v,
      ∃ w ∈ 𝓝 t, IsOpen w ∧ LinearTrivialOn E (u ×ˢ w))
  · let e := trivializationAt ℂ E (b,t)
    have he : (b,t) ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt ℂ E (b,t)
    obtain ⟨u,v,hu,hbu,hv,htv,huv⟩ := mem_nhds_prod_iff'.1 (e.open_baseSet.mem_nhds he)
    refine ⟨v,hv.mem_nhds htv,u,hu.mem_nhds hbu,hu,fun t' ht' => ?_⟩
    refine ⟨v,hv.mem_nhds ht',hv,e.restrOpen (u ×ˢ v) (hu.prod hv),?_,?_⟩
    · simp [Trivialization.restrOpen,inter_eq_right.mpr huv]
    · exact linear_restr E e _ _
  · intro t t' ht v₁ hv₁ ⟨u₁,hu₁,hu₁',h₁⟩ v₂ hv₂ ⟨u₂,hu₂,hu₂',h₂⟩
    refine ⟨v₁ ∪ v₂,nhdsSet_mono (by grind) (union_mem_nhdsSet hv₁ hv₂),
      u₁ ∩ u₂,Filter.inter_mem hu₁ hu₂,hu₁'.inter hu₂',?_⟩
    intro s hs
    rcases hs with hs | hs
    · obtain ⟨w,hw,hwo,hwl⟩ := h₁ s hs
      exact ⟨w,hw,hwo,hwl.restrict _ ((hu₁'.inter hu₂').prod hwo)
        (Set.prod_mono inter_subset_left subset_rfl)⟩
    · obtain ⟨w,hw,hwo,hwl⟩ := h₂ s hs
      exact ⟨w,hw,hwo,hwl.restrict _ ((hu₁'.inter hu₂').prod hwo)
        (Set.prod_mono inter_subset_right subset_rfl)⟩

end Poincare4D.CompactContractibleLinearBundle
