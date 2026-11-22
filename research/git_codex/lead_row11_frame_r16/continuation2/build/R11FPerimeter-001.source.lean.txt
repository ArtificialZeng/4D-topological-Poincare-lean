import R11FEdgeGerm
import R11FXKept

noncomputable section

namespace Poincare4D.R11F

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
open OriginalCountableMorseDecomposition Section10Skeleton H3

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  (C : CanonicalReturns seed) (i : ℕ) (j : C.BIndex i)

abbrev BLevel := C.h3.toR3.T.N (i+1) 7

/-- Four kinds of patches cover the literal outer loop. The corners read both
reference sheets. Each edge patch flattens its full selected sheet and misses
the entire opposite family. -/
inductive BPerimeterPatch where
  | first (g : ReferenceCornerGerm (BLevel C i) (range (C.bD i j)) (range (C.bA i j))
      (C.bFirst i j) false)
  | second (g : ReferenceCornerGerm (BLevel C i) (range (C.bD i j)) (range (C.bA i j))
      (C.bSecond i j) true)
  | descending (t : unitInterval) (h₀ : 0 < t.val) (h₁ : t.val < 1)
      (g : SingleSheetGerm (BLevel C i) (range (C.bD i j)) ((C.bRead i j).loop (firstHalf t)))
      (off : Disjoint g.chart.target (⋃ k, range ((C.bSystem i).a k)))
  | ascending (t : unitInterval) (h₀ : 0 < t.val) (h₁ : t.val < 1)
      (g : SingleSheetGerm (BLevel C i) (range (C.bA i j)) ((C.bRead i j).loop (secondHalf t)))
      (off : Disjoint g.chart.target (⋃ k, range ((C.bSystem i).d k)))

def BPerimeterPatch.target : BPerimeterPatch C i j → Set (BLevel C i)
  | .first g => g.chart.target
  | .second g => g.chart.target
  | .descending _ _ _ g _ => g.chart.target
  | .ascending _ _ _ g _ => g.chart.target

theorem BPerimeterPatch.target_open (p : BPerimeterPatch C i j) : IsOpen (p.target C i j) := by
  cases p <;> exact OpenPartialHomeomorph.open_target _

private theorem b_first_at_d_start :
    (C.bRead i j).loop (firstHalf 0) = C.bFirst i j := by
  let p := C.bPair i j
  rw [show (C.bRead i j).loop (firstHalf 0) = C.bD i j (p.dArc 0) from
    (C.h3.toR3.d.base.minus_attachment i j).d_half 0,p.d_start]

private theorem b_second_at_d_end :
    (C.bRead i j).loop (firstHalf 1) = C.bSecond i j := by
  let p := C.bPair i j
  rw [show (C.bRead i j).loop (firstHalf 1) = C.bD i j (p.dArc 1) from
    (C.h3.toR3.d.base.minus_attachment i j).d_half 1,p.d_end]

private theorem b_second_at_a_start :
    (C.bRead i j).loop (secondHalf 0) = C.bSecond i j := by
  let p := C.bPair i j
  have h : (C.bRead i j).loop (secondHalf 0) = C.bA i j (p.aArc 0) := by
    have he : secondHalf 0 = ⟨((0 : unitInterval).val+1)/2,by norm_num⟩ :=
      Subtype.ext (by norm_num [secondHalf])
    rw [he]
    exact (C.h3.toR3.d.base.minus_attachment i j).a_half 0
  rw [h,p.a_start]
  exact p.second.equal.symm

private theorem b_first_at_a_end :
    (C.bRead i j).loop (secondHalf 1) = C.bFirst i j := by
  let p := C.bPair i j
  have h : (C.bRead i j).loop (secondHalf 1) = C.bA i j (p.aArc 1) :=
    (C.h3.toR3.d.base.minus_attachment i j).a_half 1
  rw [h,p.a_end]
  exact p.first.equal.symm

theorem canonicalB_outer_germ_cover :
    range (C.bRead i j).loop ⊆ ⋃ p : BPerimeterPatch C i j, p.target C i j := by
  obtain ⟨⟨g₀⟩,⟨g₁⟩⟩ := canonicalB_reference_corners C i j
  have h₀ : C.bFirst i j ∈ g₀.chart.target := by
    have h := g₀.chart.map_source g₀.source
    rw [g₀.center] at h
    exact h
  have h₁ : C.bSecond i j ∈ g₁.chart.target := by
    have h := g₁.chart.map_source g₁.source
    rw [g₁.center] at h
    exact h
  rintro _ ⟨t,rfl⟩
  apply mem_iUnion.mpr
  rcases unitInterval_halves t with ⟨u,rfl⟩ | ⟨u,rfl⟩
  · rcases arc_parameter_cases u with rfl | rfl | ⟨hu₀,hu₁⟩
    · rw [b_first_at_d_start]
      exact ⟨.first g₀,h₀⟩
    · rw [b_second_at_d_end]
      exact ⟨.second g₁,h₁⟩
    · obtain ⟨G,off⟩ := canonicalB_descending_edge_germ C i j u hu₀ hu₁
      have ht : (C.bRead i j).loop (firstHalf u) ∈ G.chart.target := by
        have hx := G.chart.map_source G.source
        rw [G.center] at hx
        exact hx
      exact ⟨.descending u hu₀ hu₁ G off,ht⟩
  · rcases arc_parameter_cases u with rfl | rfl | ⟨hu₀,hu₁⟩
    · rw [b_second_at_a_start]
      exact ⟨.second g₁,h₁⟩
    · rw [b_first_at_a_end]
      exact ⟨.first g₀,h₀⟩
    · obtain ⟨G,off⟩ := canonicalB_ascending_edge_germ C i j u hu₀ hu₁
      have ht : (C.bRead i j).loop (secondHalf u) ∈ G.chart.target := by
        have hx := G.chart.map_source G.source
        rw [G.center] at hx
        exact hx
      exact ⟨.ascending u hu₀ hu₁ G off,ht⟩

theorem canonicalB_outer_finite_germ_cover :
    ∃ f : Finset (BPerimeterPatch C i j), range (C.bRead i j).loop ⊆
      ⋃ p ∈ f, p.target C i j :=
  (isCompact_range (C.bRead i j).loop.continuous).elim_finite_subcover
    (fun p : BPerimeterPatch C i j => p.target C i j)
    (BPerimeterPatch.target_open C i j) (canonicalB_outer_germ_cover C i j)

end Poincare4D.R11F
