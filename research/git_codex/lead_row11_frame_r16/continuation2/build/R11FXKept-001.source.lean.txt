import R11FBoundaryRead
import R11FMarkedFit

noncomputable section

namespace Poincare4D.R11F

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
open OriginalCountableMorseDecomposition Section10Skeleton H2R5PortBridge H3

theorem unitInterval_halves (t : unitInterval) :
    (∃ u, firstHalf u = t) ∨ ∃ u, secondHalf u = t := by
  by_cases h : t.val ≤ 1/2
  · let u : unitInterval := ⟨2*t.val,by constructor <;> linarith [t.property.1]⟩
    exact Or.inl ⟨u,Subtype.ext (by change (2*t.val)/2 = t.val; ring)⟩
  · let u : unitInterval := ⟨2*t.val-1,by constructor <;> linarith [t.property.2]⟩
    exact Or.inr ⟨u,Subtype.ext (by change (1+(2*t.val-1))/2 = t.val; ring)⟩

theorem arc_parameter_cases (t : unitInterval) :
    t = 0 ∨ t = 1 ∨ (0 < t.val ∧ t.val < 1) := by
  if h₀ : 0 < t.val then
    if h₁ : t.val < 1 then exact Or.inr (Or.inr ⟨h₀,h₁⟩)
    else exact Or.inr (Or.inl (Subtype.ext (le_antisymm t.property.2 (le_of_not_gt h₁))))
  else exact Or.inl (Subtype.ext (le_antisymm (le_of_not_gt h₀) t.property.1))

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  (C : CanonicalReturns seed)

abbrev canonicalXKept (i : ℕ) (j : C.XIndex i) :=
  let p := C.xPair i j
  C.h3.toR3.N.descending i p.k (C.h3.toR3.C.standard i p.k).d

/-- The original kept point on a matched X column misses the entire original
excess loop, including the interiors of both arcs. -/
theorem canonicalX_kept_off_loop (i : ℕ) (j : C.XIndex i)
    (h : (C.xPair i j).a = C.h3.toR3.N.matching i (C.xPair i j).k) :
    canonicalXKept C i j ∉ range (C.xRead i j).loop := by
  let p := C.xPair i j
  let N := C.h3.toR3.N
  let z := canonicalXKept C i j
  let att := C.h3.toR3.X.attachment i j
  obtain ⟨hn₀,hn₁⟩ := canonicalX_pair_disjoint_kept C i j h
  have hA : ∃ a₀ : (C.h3.toR3.T.Xsystem i).domain p.a, ascending C.h3.toR3.T i p.a a₀ = z := by
    rw [show p.a = C.h3.toR3.N.matching i p.k from h]
    exact ⟨(C.h3.toR3.C.standard i p.k).ap,(C.h3.toR3.C.standard i p.k).equal.symm⟩
  rintro ⟨t,ht⟩
  rcases unitInterval_halves t with ⟨u,rfl⟩ | ⟨u,rfl⟩
  · change att.loop (firstHalf u) = z at ht
    have hd : N.descending i p.k (p.dArc u) = z := (att.d_half u).symm.trans ht
    rcases arc_parameter_cases u with rfl | rfl | ⟨hu₀,hu₁⟩
    · rw [p.d_start] at hd
      exact hn₀ hd
    · rw [p.d_end] at hd
      exact hn₁ hd
    · obtain ⟨a₀,ha₀⟩ := hA
      exact p.d_clean u hu₀ hu₁ p.a a₀ (hd.trans ha₀.symm)
  · change att.loop (secondHalf u) = z at ht
    have he : secondHalf u = ⟨(u.val+1)/2,by constructor <;> linarith [u.property.1,u.property.2]⟩ :=
      Subtype.ext (by change (1+u.val)/2 = _; rw [add_comm 1 u.val])
    rw [he,att.a_half] at ht
    rcases arc_parameter_cases u with rfl | rfl | ⟨hu₀,hu₁⟩
    · rw [p.a_start] at ht
      exact hn₁ (p.second.equal.trans ht)
    · rw [p.a_end] at ht
      exact hn₀ (p.first.equal.trans ht)
    · exact p.a_clean u hu₀ hu₁ p.k (C.h3.toR3.C.standard i p.k).d ht

theorem canonicalX_kept_off_glued_disk (i : ℕ) (j : C.XIndex i)
    (h : (C.xPair i j).a = C.h3.toR3.N.matching i (C.xPair i j).k) :
    canonicalXKept C i j ∉ range (canonicalXGlue C i j).glue := by
  let p := C.xPair i j
  let z := canonicalXKept C i j
  intro hz
  have hs : z ∈ C.xSheets i := Or.inl (mem_iUnion.mpr
    ⟨p.k,mem_range_self (C.h3.toR3.C.standard i p.k).d⟩)
  have hboth : z ∈ range (canonicalXGlue C i j).glue ∩ C.xSheets i := ⟨hz,hs⟩
  rw [(canonicalX_glued_read C i j).2] at hboth
  exact canonicalX_kept_off_loop C i j h hboth

end Poincare4D.R11F
