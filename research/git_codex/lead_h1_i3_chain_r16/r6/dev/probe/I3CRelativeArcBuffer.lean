import I3CRelativeArcAtlas

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C

/-- A compact piece already avoiding a closed obstacle remains clear
under any motion in a suitable open neighborhood of the diagonal. -/
theorem compact_clear_diagonal {M : Type} [TopologicalSpace M] [T2Space M]
    {C B : Set M} (hC : IsCompact C) (hB : IsClosed B) (hDisj : Disjoint C B) :
    ∃ O : Set (M × M), IsOpen O ∧ (∀ x, (x,x) ∈ O) ∧
      ∀ x y, x ∈ C → (x,y) ∈ O → y ∉ B := by
  refine ⟨(Cᶜ ×ˢ univ) ∪ (univ ×ˢ Bᶜ),
    (hC.isClosed.isOpen_compl.prod isOpen_univ).union (isOpen_univ.prod hB.isOpen_compl),
    ?_,?_⟩
  · intro x
    by_cases hx : x ∈ C
    · exact Or.inr ⟨mem_univ _,fun hb => disjoint_left.mp hDisj hx hb⟩
    · exact Or.inl ⟨hx, mem_univ _⟩
  · rintro x y hx (h | h)
    · exact (h.1 hx).elim
    · exact h.2

variable {n : ℕ} {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (Fin (n+1) → ℝ) H} [IsManifold I ∞ M]
  [I.Boundaryless] {f : M → ℝ} {c : ℝ}

/-- If the original fixed tips avoid the obstacles, the finite chart induction
makes the whole sampled arc avoid them. The compact buffer prevents a new
intersection in the overlap of the active and fixed regions. -/
theorem avoid_compact_periodic_arc_rel_tips (hn : 2 < n)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hreg : ∀ x, f x = c → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    (hp : Periodic γ 1) (hl : ∀ t, f (γ t) = c)
    {S A : Set ℝ} (hS : IsCompact S) (hA : IsOpen A)
    (hAp : ∀ t, t ∈ A ↔ t + 1 ∈ A)
    {k : ℕ} (others : Fin k → ℝ → M) (T : Fin k → Set ℝ)
    (hT : ∀ j, IsCompact (T j))
    (hOthers : ∀ j, ContMDiffOn 𝓘(ℝ) I ∞ (others j) (T j))
    (hFixed : ∀ t ∈ S, t ∉ A → ∀ j, γ t ∉ others j '' T j)
    {O : Set (M × M)} (hO : IsOpen O) (hDiag : ∀ x, (x,x) ∈ O) :
    ∃ g : ℝ → M, ContMDiff 𝓘(ℝ) I ∞ g ∧ Periodic g 1 ∧
      (∀ t, f (g t) = c ∧ (γ t,g t) ∈ O) ∧
      EqOn g γ Aᶜ ∧ ∀ j, Disjoint (g '' S) (others j '' T j) := by
  let B := ⋃ j, others j '' T j
  have hB : IsCompact B := isCompact_iUnion fun j => (hT j).image_of_continuousOn (hOthers j).continuousOn
  let K := S ∩ γ ⁻¹' B
  have hK : IsClosed K := hS.isClosed.inter (hB.isClosed.preimage hγ.continuous)
  have hKA : K ⊆ A := by
    rintro t ⟨ht,hb⟩
    by_contra hnA
    obtain ⟨j,hj⟩ := mem_iUnion.mp hb
    exact hFixed t ht hnA j hj
  obtain ⟨V,hV,hKV,hVA⟩ := normal_exists_closure_subset hK hA hKA
  let C := γ '' (S ∩ Vᶜ)
  have hC : IsCompact C := (hS.inter_right hV.isClosed_compl).image hγ.continuous
  have hCB : Disjoint C B := by
    rw [disjoint_left]
    rintro _ ⟨t,ht,rfl⟩ hb
    exact ht.2 (hKV ⟨ht.1,hb⟩)
  obtain ⟨D,hD,hDD,hClear⟩ := compact_clear_diagonal hC hB.isClosed hCB
  obtain ⟨g,hg,hp',hnear,hFix,hAvoid⟩ :=
    avoid_compact_periodic_level_region hn hf hreg hγ hp hl (hS.inter_right isClosed_closure)
      hA (fun _ ht => hVA ht.2) hAp others T hT hOthers (hO.inter hD)
      (fun x => ⟨hDiag x,hDD x⟩)
  refine ⟨g,hg,hp',fun t => ⟨(hnear t).1,(hnear t).2.1⟩,hFix,?_⟩
  intro j
  rw [disjoint_left]
  rintro _ ⟨t,ht,rfl⟩ hb
  by_cases hv : t ∈ V
  · exact disjoint_left.mp (hAvoid j) ⟨t,⟨ht,subset_closure hv⟩,rfl⟩ hb
  · exact hClear (γ t) (g t) ⟨t,⟨ht,hv⟩,rfl⟩ (hnear t).2.2 (mem_iUnion.mpr ⟨j,hb⟩)

end Poincare4D.H1.Handle.I3C
