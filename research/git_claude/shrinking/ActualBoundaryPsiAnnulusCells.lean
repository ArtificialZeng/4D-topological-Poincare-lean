import ActualBoundaryPsiOutsideCells

/-!
# E2.7g: the two-cut cell decomposition of a planar Jordan annulus (generic)

Same task (CL-ACTUAL-BOUNDARY-PSI). This is the argument of receipt 69 in abstract form. It is reused on the torus side
of the source chart.

**Setting.**
* The outer Jordan curve is `Ou ∪ Od`, cut at `a, b`.
* The inner curve is `Iu ∪ Id`, cut at `c, d`.
* There are two cuts: `K1` from `a` to `c`, and `K2` from `d` to `b`.
* `P = K1 ∪ Iu ∪ K2` is a crosscut of the outer curve.
* `Id` is a crosscut of `Od ∪ P`, cut there at `c, d` into `A1 = K1 ∪ Od ∪ K2` and `Iu`.

**`annulus_cells`.** Assume the two crosscut conditions, and that the cuts avoid `inside (Iu ∪ Id)`. Then
`(Ou ∪ Od) ∪ inside (Ou ∪ Od)`, minus `inside (Iu ∪ Id)`, is `closure (inside (Ou ∪ P)) ∪ closure (inside (A1 ∪ Id))`.
The two closed cells meet exactly in `K1 ∪ K2`. Every Jordan curve involved comes from
`PlanarJordan.isJordanCurve_cut_arc_union`.

Not claimed: any concrete instance, any map, E2.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.OutsideCells

open Set Metric Topology
open DifferentialGeometry.Topology

theorem annulus_cells {Ou Od Iu Id K1 K2 : Set E2} {a b c d : E2}
    (hOut : Schoenflies.IsJordanCurve (Ou ∪ Od))
    (hP : Schoenflies.IsArcBetween (K1 ∪ Iu ∪ K2) a b)
    (hcut1 : Schoenflies.IsCutPair (Ou ∪ Od) a b Ou Od)
    (hPC1 : (K1 ∪ Iu ∪ K2) \ {a, b} ⊆ Schoenflies.inside (Ou ∪ Od))
    (hId : Schoenflies.IsArcBetween Id c d)
    (hcut2 : Schoenflies.IsCutPair (Od ∪ (K1 ∪ Iu ∪ K2)) c d (K1 ∪ Od ∪ K2) Iu)
    (hPC2 : Id \ {c, d} ⊆ Schoenflies.inside (Od ∪ (K1 ∪ Iu ∪ K2)))
    (hc : c ∈ K1) (hd : d ∈ K2)
    (hK : ∀ z ∈ K1 ∪ K2, z ∉ Schoenflies.inside (Iu ∪ Id)) :
    ((Ou ∪ Od) ∪ Schoenflies.inside (Ou ∪ Od)) \ Schoenflies.inside (Iu ∪ Id) =
        closure (Schoenflies.inside (Ou ∪ (K1 ∪ Iu ∪ K2))) ∪
          closure (Schoenflies.inside ((K1 ∪ Od ∪ K2) ∪ Id)) ∧
      closure (Schoenflies.inside (Ou ∪ (K1 ∪ Iu ∪ K2))) ∩
          closure (Schoenflies.inside ((K1 ∪ Od ∪ K2) ∪ Id)) = K1 ∪ K2 := by
  set P := K1 ∪ Iu ∪ K2 with hPdef
  set A1 := K1 ∪ Od ∪ K2 with hA1def
  obtain ⟨hu1, hi1⟩ := PlanarJordan.closed_crosscut_regions hOut hP hcut1 hPC1
  have hL2 : Schoenflies.IsJordanCurve (Od ∪ P) := PlanarJordan.isJordanCurve_cut_arc_union hP hcut1.symm hPC1
  have hLu : Schoenflies.IsJordanCurve (Ou ∪ P) := PlanarJordan.isJordanCurve_cut_arc_union hP hcut1 hPC1
  have hLd : Schoenflies.IsJordanCurve (A1 ∪ Id) := PlanarJordan.isJordanCurve_cut_arc_union hId hcut2 hPC2
  have hIn : Schoenflies.IsJordanCurve (Iu ∪ Id) :=
    PlanarJordan.isJordanCurve_cut_arc_union hId hcut2.symm hPC2
  obtain ⟨hu2, hi2⟩ := PlanarJordan.closed_crosscut_regions hL2 hId hcut2 hPC2
  have hcl2 : closure (Schoenflies.inside (Od ∪ P)) = (Od ∪ P) ∪ Schoenflies.inside (Od ∪ P) := by
    rw [closure_inside_eq hL2, union_comm]
  have hclIn : closure (Schoenflies.inside (Iu ∪ Id)) = Schoenflies.inside (Iu ∪ Id) ∪ (Iu ∪ Id) :=
    closure_inside_eq hIn
  have hPLu : P ⊆ closure (Schoenflies.inside (Ou ∪ P)) := subset_union_right.trans (subset_closure_inside hLu)
  have hIdLd : Id ⊆ closure (Schoenflies.inside (A1 ∪ Id)) := subset_union_right.trans (subset_closure_inside hLd)
  have hA1Ld : A1 ⊆ closure (Schoenflies.inside (A1 ∪ Id)) := subset_union_left.trans (subset_closure_inside hLd)
  have hIuP : Iu ⊆ P := fun z hz => Or.inl (Or.inr hz)
  have hK1P : K1 ⊆ P := fun z hz => Or.inl (Or.inl hz)
  have hK2P : K2 ⊆ P := fun z hz => Or.inr hz
  have hK1A : K1 ⊆ A1 := fun z hz => Or.inl (Or.inl hz)
  have hK2A : K2 ⊆ A1 := fun z hz => Or.inr hz
  -- the inside of the inner curve lies in the closed second-step region
  have hInL2 : closure (Schoenflies.inside (Iu ∪ Id)) ⊆ closure (Schoenflies.inside (Od ∪ P)) := by
    rw [hcl2, ← hu2]; exact subset_union_right
  have hnotIn : ∀ z ∈ Iu ∪ Id, z ∉ Schoenflies.inside (Iu ∪ Id) := fun z hz hin => hin.1 hz
  refine ⟨?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨hz, hnot⟩
      rw [← hu1] at hz
      rcases hz with hz | hz
      · exact Or.inl hz
      · rw [hcl2, ← hu2] at hz
        rcases hz with hz | hz
        · exact Or.inr hz
        · rw [hclIn] at hz
          rcases hz with hz | (hz | hz)
          · exact absurd hz hnot
          · exact Or.inl (hPLu (hIuP hz))
          · exact Or.inr (hIdLd hz)
    · rintro (hz | hz)
      · refine ⟨hu1 ▸ Or.inl hz, fun hin => ?_⟩
        have h3 : z ∈ P := hi1 ▸ ⟨hz, hInL2 (subset_closure hin)⟩
        rcases h3 with (h | h) | h
        · exact hK z (Or.inl h) hin
        · exact hnotIn z (Or.inl h) hin
        · exact hK z (Or.inr h) hin
      · have h2 : z ∈ closure (Schoenflies.inside (Od ∪ P)) := by rw [hcl2, ← hu2]; exact Or.inl hz
        refine ⟨hu1 ▸ Or.inr h2, fun hin => ?_⟩
        have h3 : z ∈ Id := hi2 ▸ ⟨hz, subset_closure hin⟩
        exact hnotIn z (Or.inr h3) hin
  · -- the arc `Id` meets the second-step curve only at its ends
    have hmeet : Id ∩ (Od ∪ P) = {c, d} :=
      PlanarJordan.arc_inter_curve_eq_pair hId (hcut2.fst_subset hcut2.fst.left_mem)
        (hcut2.fst_subset hcut2.fst.right_mem) hPC2
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      have h2' : z ∈ closure (Schoenflies.inside (Od ∪ P)) := by rw [hcl2, ← hu2]; exact Or.inl h2
      have h3 : z ∈ P := hi1 ▸ ⟨h1, h2'⟩
      rcases h3 with (h | h) | h
      · exact Or.inl h
      · have h4 : z ∈ Id := hi2 ▸ ⟨h2, subset_closure_inside hIn (Or.inl h)⟩
        have h5 : z ∈ ({c, d} : Set E2) := hmeet ▸ ⟨h4, Or.inr (hIuP h)⟩
        rcases h5 with rfl | rfl
        · exact Or.inl hc
        · exact Or.inr hd
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨hPLu (hK1P h), hA1Ld (hK1A h)⟩
      · exact ⟨hPLu (hK2P h), hA1Ld (hK2A h)⟩

end Poincare4D.ActualBoundaryPsi.OutsideCells
