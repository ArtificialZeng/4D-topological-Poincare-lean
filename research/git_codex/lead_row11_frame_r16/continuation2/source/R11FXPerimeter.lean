import R11FXTubes
import R11FXKept

noncomputable section

namespace Poincare4D.R11F

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
open OriginalCountableMorseDecomposition Section10Skeleton H2R5PortBridge H3

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  (C : CanonicalReturns seed) (i : ℕ) (j : C.XIndex i)

private abbrev XLevel := C.h3.toR3.T.M2 i
private abbrev allD : Set (XLevel C i) := ⋃ k, range (C.h3.toR3.N.descending i k)
private abbrev honestA : Set (XLevel C i) :=
  ⋃ a : Fin (C.blueprint.core.raw.Xhandles i).two, range (ascending C.h3.toR3.T i (Sum.inl a))

private theorem openARead (t : unitInterval) :
    (C.xRead i j).loop (secondHalf t) = C.xA i j ((C.xPair i j).aArc t) := by
  have h : secondHalf t = ⟨(t.val+1)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩ :=
    Subtype.ext (by change (1+t.val)/2 = _; rw [add_comm 1 t.val])
  rw [h]
  exact (C.h3.toR3.X.attachment i j).a_half t

theorem canonicalX_descending_clean_germ (t : unitInterval) (h₀ : 0 < t.val) (h₁ : t.val < 1) :
    ∃ G : SingleSheetGerm _ (range (C.xD i j)) ((C.xRead i j).loop (firstHalf t)),
      Disjoint G.chart.target (honestA C i) := by
  obtain ⟨G⟩ := canonicalX_descending_edge_germ C i j t
  have hs : IsClosed (honestA C i) := by
    apply isClosed_iUnion_of_finite
    intro a
    letI : CompactSpace ((C.h3.toR3.T.Xsystem i).domain (Sum.inl a)) :=
      inferInstanceAs (CompactSpace Sphere2)
    exact (isCompact_range (ascending C.h3.toR3.T i (Sum.inl a)).continuous).isClosed
  have hp : (C.xRead i j).loop (firstHalf t) ∈ (honestA C i)ᶜ := by
    intro h
    change (C.xRead i j).loop (firstHalf t) ∈ honestA C i at h
    rw [show (C.xRead i j).loop (firstHalf t) = C.xD i j ((C.xPair i j).dArc t) from
      (C.h3.toR3.X.attachment i j).d_half t] at h
    obtain ⟨a,⟨z,hz⟩⟩ := mem_iUnion.mp h
    exact (C.xPair i j).d_clean t h₀ h₁ (Sum.inl a) z hz.symm
  let L := G.restrictRoom _ hs.isOpen_compl hp
  exact ⟨L.val,disjoint_compl_left.mono_left L.property⟩

theorem canonicalX_ascending_clean_germ (t : unitInterval) (h₀ : 0 < t.val) (h₁ : t.val < 1)
    (g : Nonempty (SingleSheetGerm _ (range (C.xA i j)) ((C.xRead i j).loop (secondHalf t)))) :
    ∃ G : SingleSheetGerm _ (range (C.xA i j)) ((C.xRead i j).loop (secondHalf t)),
      Disjoint G.chart.target (allD C i) := by
  obtain ⟨G⟩ := g
  have hs : IsClosed (allD C i) := isClosed_iUnion_of_finite fun k =>
    (isCompact_range (C.h3.toR3.N.descending i k).continuous).isClosed
  have hp : (C.xRead i j).loop (secondHalf t) ∈ (allD C i)ᶜ := by
    intro h
    change (C.xRead i j).loop (secondHalf t) ∈ allD C i at h
    rw [openARead C i j t] at h
    obtain ⟨k,⟨z,hz⟩⟩ := mem_iUnion.mp h
    exact (C.xPair i j).a_clean t h₀ h₁ k z hz.symm
  let L := G.restrictRoom _ hs.isOpen_compl hp
  exact ⟨L.val,disjoint_compl_left.mono_left L.property⟩

theorem canonicalX_honest_ascending_germ
    (a : Fin (C.blueprint.core.raw.Xhandles i).two) (ha : (C.xPair i j).a = Sum.inl a)
    (t : unitInterval) :
    Nonempty (SingleSheetGerm _ (range (C.xA i j)) ((C.xRead i j).loop (secondHalf t))) := by
  rw [openARead C i j t]
  let p := C.xPair i j
  have h (x : (C.h3.toR3.T.Xsystem i).domain p.a) :
      Nonempty (SingleSheetGerm _ (range (ascending C.h3.toR3.T i p.a))
        (ascending C.h3.toR3.T i p.a x)) := by
    generalize p.a = b at ha x ⊢
    subst b
    exact ⟨(canonicalX_open_honest C i a).singleSheetGerm x⟩
  exact h (p.aArc t)

inductive XPerimeterPatch where
  | first (g : ReferenceCornerGerm (XLevel C i) (range (C.xD i j)) (range (C.xA i j))
      (C.xFirst i j) false)
  | second (g : ReferenceCornerGerm (XLevel C i) (range (C.xD i j)) (range (C.xA i j))
      (C.xSecond i j) true)
  | descending (t : unitInterval) (h₀ : 0 < t.val) (h₁ : t.val < 1)
      (g : SingleSheetGerm (XLevel C i) (range (C.xD i j)) ((C.xRead i j).loop (firstHalf t)))
      (off : Disjoint g.chart.target (honestA C i))
  | ascending (t : unitInterval) (h₀ : 0 < t.val) (h₁ : t.val < 1)
      (g : SingleSheetGerm (XLevel C i) (range (C.xA i j)) ((C.xRead i j).loop (secondHalf t)))
      (off : Disjoint g.chart.target (allD C i))

def XPerimeterPatch.target : XPerimeterPatch C i j → Set (XLevel C i)
  | .first g => g.chart.target
  | .second g => g.chart.target
  | .descending _ _ _ g _ => g.chart.target
  | .ascending _ _ _ g _ => g.chart.target

private theorem xLoopFirst (t : unitInterval) :
    (C.xRead i j).loop (firstHalf t) = C.xD i j ((C.xPair i j).dArc t) :=
  (C.h3.toR3.X.attachment i j).d_half t

/-- Patch the actual X perimeter as a finite cover with both physical
endpoints. Only an open-arc germ on the selected ascender is extra. -/
theorem canonicalX_outer_finite_germ_cover
    (asc : ∀ t : unitInterval, 0 < t.val → t.val < 1 →
      Nonempty (SingleSheetGerm _ (range (C.xA i j)) ((C.xRead i j).loop (secondHalf t)))) :
    ∃ f : Finset (XPerimeterPatch C i j), range (C.xRead i j).loop ⊆ ⋃ p ∈ f, p.target C i j := by
  apply (isCompact_range (C.xRead i j).loop.continuous).elim_finite_subcover
    (fun p : XPerimeterPatch C i j => p.target C i j)
  · intro p
    cases p <;> exact OpenPartialHomeomorph.open_target _
  obtain ⟨⟨g₀⟩,⟨g₁⟩⟩ := canonicalX_reference_corners C i j
  have h₀ : C.xFirst i j ∈ g₀.chart.target := by
    have h := g₀.chart.map_source g₀.source
    rwa [g₀.center] at h
  have h₁ : C.xSecond i j ∈ g₁.chart.target := by
    have h := g₁.chart.map_source g₁.source
    rwa [g₁.center] at h
  let p := C.xPair i j
  rintro _ ⟨t,rfl⟩
  apply mem_iUnion.mpr
  rcases unitInterval_halves t with ⟨u,rfl⟩ | ⟨u,rfl⟩
  · rcases arc_parameter_cases u with rfl | rfl | ⟨hu₀,hu₁⟩
    · rw [xLoopFirst, p.d_start]
      exact ⟨.first g₀,h₀⟩
    · rw [xLoopFirst, p.d_end]
      exact ⟨.second g₁,h₁⟩
    · obtain ⟨G,off⟩ := canonicalX_descending_clean_germ C i j u hu₀ hu₁
      exact ⟨.descending u hu₀ hu₁ G off,G.center ▸ G.chart.map_source G.source⟩
  · rcases arc_parameter_cases u with rfl | rfl | ⟨hu₀,hu₁⟩
    · rw [openARead, p.a_start, ← p.second.equal]
      exact ⟨.second g₁,h₁⟩
    · rw [openARead, p.a_end, ← p.first.equal]
      exact ⟨.first g₀,h₀⟩
    · obtain ⟨G,off⟩ := canonicalX_ascending_clean_germ C i j u hu₀ hu₁ (asc u hu₀ hu₁)
      exact ⟨.ascending u hu₀ hu₁ G off,G.center ▸ G.chart.map_source G.source⟩

theorem canonicalX_honest_outer_finite_germ_cover
    (a : Fin (C.blueprint.core.raw.Xhandles i).two) (ha : (C.xPair i j).a = Sum.inl a) :
    ∃ f : Finset (XPerimeterPatch C i j), range (C.xRead i j).loop ⊆ ⋃ p ∈ f, p.target C i j :=
  canonicalX_outer_finite_germ_cover C i j (fun t _ _ => canonicalX_honest_ascending_germ C i j a ha t)

end Poincare4D.R11F
