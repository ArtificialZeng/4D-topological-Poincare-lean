import R11FXPerimeter

noncomputable section

namespace Poincare4D.R11F

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval Topology
open OriginalCountableMorseDecomposition Section10Skeleton H2R5PortBridge H3
open Section10SkeletonR2 (PlaneR2)

section Local

variable {S : Type} [TopologicalSpace S] {D A : Set S} {p : S}

/-- Any selected ascending-sheet point in an endpoint chart has the
one-sheet germ of the full selected carrier. -/
def EndpointRead.ascendingGermAt (E : EndpointRead S D A p)
    (x : S) (hx : x ∈ E.chart.source) (hA : x ∈ A) : SingleSheetGerm S A x := by
  let shift := (Homeomorph.addRight (E.chart x)).toOpenPartialHomeomorph
  let e := shift.trans E.chart.symm
  have hsecond : (E.chart x).2 = 0 := (E.sheets x hx).1.mp hA
  refine ⟨e,?_,?_,?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨mem_univ _,?_⟩
    change (0 : PlaneR2 × PlaneR2) + E.chart x ∈ E.chart.target
    rw [zero_add]
    exact E.chart.map_source hx
  · change E.chart.symm ((0 : PlaneR2 × PlaneR2) + E.chart x) = x
    rw [zero_add,E.chart.left_inv hx]
  · intro y hy
    rw [OpenPartialHomeomorph.trans_source] at hy
    let v := y + E.chart x
    have htarget : v ∈ E.chart.target := hy.2
    change E.chart.symm v ∈ A ↔ y.2 = 0
    rw [(E.sheets _ (E.chart.map_target htarget)).1,E.chart.right_inv htarget]
    change y.2 + (E.chart x).2 = 0 ↔ _
    rw [hsecond,add_zero]

end Local

section Actual

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  (C : CanonicalReturns seed) (i : ℕ) (j : C.XIndex i)

private abbrev xAscArc : C(unitInterval,C.h3.toR3.T.M2 i) :=
  (C.xA i j).comp (C.xPair i j).aArc

private theorem xAscArc_zero : xAscArc C i j 0 = C.xSecond i j := by
  change C.xA i j ((C.xPair i j).aArc 0) = C.xSecond i j
  rw [(C.xPair i j).a_start]
  exact (C.xPair i j).second.equal.symm

private theorem xAscArc_one : xAscArc C i j 1 = C.xFirst i j := by
  change C.xA i j ((C.xPair i j).aArc 1) = C.xFirst i j
  rw [(C.xPair i j).a_end]
  exact (C.xPair i j).first.equal.symm

private theorem read_x_asc (t : unitInterval) :
    xAscArc C i j t = (C.xRead i j).loop (secondHalf t) := by
  have h : secondHalf t = ⟨(t.val+1)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩ :=
    Subtype.ext (by change (1+t.val)/2 = _; rw [add_comm 1 t.val])
  rw [h]
  exact ((C.h3.toR3.X.attachment i j).a_half t).symm

abbrev XAscendingGermAt (t : unitInterval) :=
  Nonempty (SingleSheetGerm _ (range (C.xA i j)) ((C.xRead i j).loop (secondHalf t)))

private theorem x_germ_at_endpoint_domain {p : C.h3.toR3.T.M2 i}
    (E : EndpointRead _ (range (C.xD i j)) (range (C.xA i j)) p)
    (t : unitInterval) (ht : xAscArc C i j t ∈ E.chart.source) : XAscendingGermAt C i j t := by
  have hA : xAscArc C i j t ∈ range (C.xA i j) := mem_range_self ((C.xPair i j).aArc t)
  change Nonempty (SingleSheetGerm _ (range (C.xA i j)) ((C.xRead i j).loop (secondHalf t)))
  rw [← read_x_asc C i j t]
  exact ⟨E.ascendingGermAt _ ht hA⟩

/-- Each actual excess endpoint supplies germs over an entire interval
neighborhood of the original ascending arc, including on K columns. -/
theorem canonicalX_ascending_germs_near_both_ends :
    (∀ᶠ t in 𝓝 (0 : unitInterval), XAscendingGermAt C i j t) ∧
    (∀ᶠ t in 𝓝 (1 : unitInterval), XAscendingGermAt C i j t) := by
  obtain ⟨⟨E₀⟩,⟨E₁⟩⟩ := canonicalX_endpoint_reads C i j
  have hz : (0 : unitInterval) ∈ (xAscArc C i j) ⁻¹' E₁.chart.source := by
    change xAscArc C i j 0 ∈ E₁.chart.source
    rw [xAscArc_zero]
    exact E₁.source
  have ho : (1 : unitInterval) ∈ (xAscArc C i j) ⁻¹' E₀.chart.source := by
    change xAscArc C i j 1 ∈ E₀.chart.source
    rw [xAscArc_one]
    exact E₀.source
  exact ⟨Filter.mem_of_superset ((E₁.chart.open_source.preimage
    (xAscArc C i j).continuous).mem_nhds hz) (fun t ht => x_germ_at_endpoint_domain C i j E₁ t ht),
    Filter.mem_of_superset ((E₀.chart.open_source.preimage
    (xAscArc C i j).continuous).mem_nhds ho) (fun t ht => x_germ_at_endpoint_domain C i j E₀ t ht)⟩

/-- The extra coverage only needs to supply germs away from the two
endpoint-chart domains. No smoothness or K regularity is inferred there. -/
def XMiddleAscendingGerms : Prop :=
  ∃ (E₀ : EndpointRead _ (range (C.xD i j)) (range (C.xA i j)) (C.xFirst i j))
    (E₁ : EndpointRead _ (range (C.xD i j)) (range (C.xA i j)) (C.xSecond i j)),
    ∀ t : unitInterval, 0 < t.val → t.val < 1 →
      xAscArc C i j t ∉ E₀.chart.source → xAscArc C i j t ∉ E₁.chart.source →
      XAscendingGermAt C i j t

theorem canonicalX_open_germs_iff_middle :
    (∀ t : unitInterval, 0 < t.val → t.val < 1 → XAscendingGermAt C i j t) ↔
      XMiddleAscendingGerms C i j := by
  constructor
  · intro h
    obtain ⟨⟨E₀⟩,⟨E₁⟩⟩ := canonicalX_endpoint_reads C i j
    exact ⟨E₀,E₁,fun t h₀ h₁ _ _ => h t h₀ h₁⟩
  · rintro ⟨E₀,E₁,h⟩ t h₀ h₁
    by_cases hE₀ : xAscArc C i j t ∈ E₀.chart.source
    · exact x_germ_at_endpoint_domain C i j E₀ t hE₀
    by_cases hE₁ : xAscArc C i j t ∈ E₁.chart.source
    · exact x_germ_at_endpoint_domain C i j E₁ t hE₁
    exact h t h₀ h₁ hE₀ hE₁

theorem canonicalX_honest_middle_germs
    (a : Fin (C.blueprint.core.raw.Xhandles i).two) (ha : (C.xPair i j).a = Sum.inl a) :
    XMiddleAscendingGerms C i j :=
  (canonicalX_open_germs_iff_middle C i j).mp
    (fun t _ _ => canonicalX_honest_ascending_germ C i j a ha t)

theorem canonicalX_full_perimeter_of_middle (h : XMiddleAscendingGerms C i j) :
    ∃ f : Finset (XPerimeterPatch C i j), range (C.xRead i j).loop ⊆ ⋃ p ∈ f, p.target C i j :=
  canonicalX_outer_finite_germ_cover C i j ((canonicalX_open_germs_iff_middle C i j).mpr h)

end Actual
end Poincare4D.R11F
