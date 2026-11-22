import H3OriginalSheetPairRaw

noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
open DifferentialGeometry.Topology
open Poincare4D.Section10Skeleton (W Sphere2)

namespace Poincare4D.H3.OriginalSheetPair

variable {P : Type} [TopologicalSpace P] [T2Space P]
  {U : Opens P}
  {S : Set (W U)} {κ ι : Type} {d : κ → C(Sphere2, S)} {a : ι → C(Sphere2, S)}
  {σ : SignedSheets d a}

private theorem intervalCircle_eq_iff (s t : unitInterval) :
    ((s : ℝ) : loopCircle) = ((t : ℝ) : loopCircle) ↔
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have hsI (hs : s ≠ 1) : (s : ℝ) ∈ Ico 0 (0 + 1) :=
    ⟨s.2.1, by simpa using lt_of_le_of_ne s.2.2 (fun h => hs (Subtype.ext h))⟩
  have htI (ht : t ≠ 1) : (t : ℝ) ∈ Ico 0 (0 + 1) :=
    ⟨t.2.1, by simpa using lt_of_le_of_ne t.2.2 (fun h => ht (Subtype.ext h))⟩
  have hperiod : (((1 : unitInterval) : ℝ) : loopCircle) = 0 :=
    AddCircle.coe_period (1 : ℝ)
  constructor
  · intro h
    by_cases hs : s = 1 <;> by_cases ht : t = 1
    · exact Or.inl (hs.trans ht.symm)
    · have ht0 : t = 0 := Subtype.ext
        ((AddCircle.coe_eq_zero_iff_of_mem_Ico (by simpa using htI ht)).mp
          (h.symm.trans (hs ▸ hperiod)))
      exact Or.inr (Or.inr ⟨hs, ht0⟩)
    · have hs0 : s = 0 := Subtype.ext
        ((AddCircle.coe_eq_zero_iff_of_mem_Ico (by simpa using hsI hs)).mp
          (h.trans (ht ▸ hperiod)))
      exact Or.inr (Or.inl ⟨hs0, ht⟩)
    · exact Or.inl (Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (hsI hs) (htI ht)).mp h))
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact hperiod.symm
    · exact hperiod

theorem physicalCircle_holds (p : SheetPair σ)
    (hd : IsEmbedding (d p.k)) (ha : IsEmbedding (a p.j)) :
    CircleCertificate p := by
  have hp : Injective (descendingPath p) := hd.injective.comp p.d_embedded.injective
  have hq : Injective (ascendingPath p) := ha.injective.comp p.a_embedded.injective
  have hmeet : range (descendingPath p) ∩ range (ascendingPath p) ⊆
      {d p.k p.first.x, d p.k p.second.x} := by
    rintro z ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    by_cases hs0 : s = 0
    · rw [hs0, (descendingPath p).source] at hs
      exact hs ▸ mem_insert _ _
    by_cases hs1 : s = 1
    · rw [hs1, (descendingPath p).target] at hs
      exact hs ▸ mem_insert_of_mem _ (mem_singleton _)
    exact (p.d_clean s
      (lt_of_le_of_ne s.property.1 (fun h => hs0 (Subtype.ext h.symm)))
      (lt_of_le_of_ne s.property.2 (fun h => hs1 (Subtype.ext h)))
      p.j (p.aArc t) (hs.trans ht.symm)).elim
  have hinj : Injective (physicalCircle p) := pathToCircle_trans_injective hp hq hmeet
  have hread (t : unitInterval) :
      physicalCircle p ((t : ℝ) : loopCircle) = physicalLoop p t :=
    pathToCircle_coe (physicalLoop p) t
  refine ⟨(physicalCircle p).continuous.isClosedEmbedding hinj, hread, ?_, ?_, ?_⟩
  · intro t
    unfold physicalLoop
    rw [Path.trans_apply, dite_eq_left (by dsimp; linarith [t.property.2])]
    apply congrArg (descendingPath p)
    apply Subtype.ext
    dsimp
    ring
  · intro t
    by_cases ht : t = 0
    · subst t
      unfold physicalLoop
      rw [Path.trans_apply, dite_eq_left (by norm_num)]
      have hmid : (⟨2 * ((((0 : unitInterval) : ℝ) + 1) / 2), by norm_num⟩ : unitInterval) = 1 :=
        Subtype.ext (by norm_num)
      rw [hmid]
      exact (descendingPath p).target.trans (ascendingPath p).source.symm
    · have ht0 : 0 < (t : ℝ) :=
        lt_of_le_of_ne t.property.1 (fun h => ht (Subtype.ext h.symm))
      unfold physicalLoop
      rw [Path.trans_apply, dite_eq_right (by dsimp; linarith)]
      apply congrArg (ascendingPath p)
      apply Subtype.ext
      dsimp
      ring
  · intro s t
    rw [← hread s, ← hread t]
    exact hinj.eq_iff.trans (intervalCircle_eq_iff s t)

end Poincare4D.H3.OriginalSheetPair
