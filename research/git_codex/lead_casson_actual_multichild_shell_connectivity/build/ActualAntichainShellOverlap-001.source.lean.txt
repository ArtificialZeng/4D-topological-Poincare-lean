import ActualFiniteAntichainShell

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Function
open FiniteBranchingPlumbingTower (LevelTree)
open ActualDepthDesign (continuous_stdPath)

variable (T : LevelTree) (root : ShellVertex T) (leaves : Finset (ShellVertex T))
    (a : ShellVertex T)

theorem actualAntichainShell_inter_multiChildShell
    (ha : a ∈ leaves)
    (hdesc : ∀ w ∈ leaves, shellStrictDescendant T root w)
    (hanti : ∀ w ∈ leaves, ∀ z ∈ leaves, w ≠ z → ¬ shellStrictDescendant T w z) :
    actualAntichainShell T root leaves ∩ multiChildShell T a.1 a.2 =
      frontier (shellVertexTube T a) := by
  have hClosed : IsClosed (shellVertexTube T a) :=
    (isCompact_range (continuous_stdPath T a.1 a.2)).isClosed
  rw [frontier,hClosed.closure_eq]
  ext x
  constructor
  · rintro ⟨hp,hs⟩
    exact ⟨hs.1,fun hn => hp.2 (mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨ha,hn⟩⟩)⟩
  · intro hx
    refine ⟨⟨interior_subset (shellStrictDescendant_tubeInterior T (hdesc a ha) hx.1),?_⟩,⟨hx.1,?_⟩⟩
    · intro h
      obtain ⟨b,hb⟩ := mem_iUnion.mp h
      obtain ⟨hbJ,hbX⟩ := mem_iUnion.mp hb
      by_cases hEq : a = b
      · subst b
        exact hx.2 hbX
      · exact disjoint_left.mp
          (shellVertexTube_disjoint_of_incomparable T hEq (hanti a ha b hbJ hEq)
            (hanti b hbJ a ha (Ne.symm hEq))) hx.1 (interior_subset hbX)
    · intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact hx.2 (portChildTube_subset_parent T a.1 a.2 j (interior_subset hj))

/-- Expanding just this actual frontier tube glues in the exposed shell of
its immediate children. Every other original hole is retained. -/
theorem actualAntichainShell_union_multiChildShell
    (ha : a ∈ leaves)
    (hdesc : ∀ w ∈ leaves, shellStrictDescendant T root w)
    (hanti : ∀ w ∈ leaves, ∀ z ∈ leaves, w ≠ z → ¬ shellStrictDescendant T w z) :
    actualAntichainShell T root leaves ∪ multiChildShell T a.1 a.2 =
      shellVertexTube T root \
        ((⋃ b ∈ leaves, ⋃ _ : b ≠ a, interior (shellVertexTube T b)) ∪
          ⋃ j, interior (portChildTube T a.1 a.2 j)) := by
  classical
  ext x
  constructor
  · rintro (hp | hs)
    · refine ⟨hp.1,?_⟩
      rintro (hb | hj)
      · obtain ⟨b,hb⟩ := mem_iUnion.mp hb
        obtain ⟨hbJ,hs⟩ := mem_iUnion.mp hb
        obtain ⟨_,hbX⟩ := mem_iUnion.mp hs
        exact hp.2 (mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨hbJ,hbX⟩⟩)
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hj
        exact hp.2 (mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨ha,
          portChildTube_subset_parent T a.1 a.2 j (interior_subset hj)⟩⟩)
    · refine ⟨interior_subset (shellStrictDescendant_tubeInterior T (hdesc a ha) hs.1),?_⟩
      rintro (hb | hj)
      · obtain ⟨b,hb⟩ := mem_iUnion.mp hb
        obtain ⟨hbin,hcut⟩ := mem_iUnion.mp hb
        obtain ⟨hne,hbX⟩ := mem_iUnion.mp hcut
        exact disjoint_left.mp
          (shellVertexTube_disjoint_of_incomparable T hne.symm (hanti a ha b hbin hne.symm)
            (hanti b hbin a ha hne)) hs.1 (interior_subset hbX)
      · exact hs.2 hj
  · intro hx
    by_cases hxa : x ∈ interior (shellVertexTube T a)
    · exact Or.inr ⟨interior_subset hxa,fun h => hx.2 (Or.inr h)⟩
    · refine Or.inl ⟨hx.1,?_⟩
      intro h
      obtain ⟨b,hb⟩ := mem_iUnion.mp h
      obtain ⟨hbJ,hbX⟩ := mem_iUnion.mp hb
      by_cases he : b = a
      · exact hxa (he ▸ hbX)
      · exact hx.2 (Or.inl (mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨hbJ,mem_iUnion.mpr ⟨he,hbX⟩⟩⟩))

end Poincare4D.ActualFrontier
