import H2FFrame
import DifferentialGeometry.Topology.Manifold.Attachment.AdjunctionSeparation

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open H1.Handle H1.Handle.H1F
open B2S
open DifferentialGeometry.Topology Manifold.Attachment

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Both actual sides meet every positive improved frontier. The outside
resident is supplied by anchoring. Noncompactness gives a tail resident and
improvement 2 then supplies a tail resident on either side. -/
theorem positive_frontier_meets_side (O : AnchoredOutput seed) (s : Side)
    {n : ℕ} (hn : 0 < n) : (frontier (O.ends.raw.tail n) ∩ sideSet U s).Nonempty := by
  let R := anchoredOriginalRealization seed
  have hw : ¬ IsCompact (univ : Set (W U)) := by
    intro hc
    have hu : IsCompact (univ : Set U) := by
      simpa using R.top_proper.isCompact_preimage hc
    obtain ⟨e⟩ := R.cap_euclidean
    have he := hu.image e.continuous
    rw [image_univ, e.surjective.range_eq] at he
    exact NoncompactSpace.noncompact_univ he
  have hT : (O.ends.raw.tail n).Nonempty := by
    by_contra hempty
    have he : O.ends.raw.tail n = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun x hx => hempty ⟨x,hx⟩)
    have hc := O.ends.raw.compact_complement n
    rw [he, compl_empty, closure_univ] at hc
    exact hw hc
  obtain ⟨y,hy⟩ := hT
  have hinside : (O.ends.raw.tail n ∩ sideSet U s).Nonempty := by
    cases s with
    | bottom =>
      obtain ⟨x,_⟩ := (O.ends.raw.bottom_components n hn).1 ⟨y,hy⟩
      exact ⟨x.val.val, x.val.property, x.property⟩
    | top =>
      obtain ⟨x,_⟩ := (O.ends.raw.top_components n hn).1 ⟨y,hy⟩
      exact ⟨x.val.val, x.val.property, x.property⟩
  obtain ⟨u,hbot,htop⟩ := anchoredOriginalRealization_zero_contains_side_points seed
  have hout : ¬ sideSet U s ⊆ O.ends.raw.tail n := by
    intro h
    have hK : R.original_exhaustion 0 ⊆ (O.ends.raw.tail n)ᶜ :=
      R.original_exhaustion_inside 0 |>.trans
        (interior_subset.trans (O.provenance.exhaustion_disjoint hn (Nat.zero_le _)))
    cases s with
    | bottom => exact hK hbot (h (mem_range_self u.val))
    | top => exact hK htop (h (mem_range_self u))
  obtain ⟨x,hx⟩ := hinside
  obtain ⟨z,hz,hfr⟩ := componentsMeetFrontier_of_side R s (O.ends.raw.closed n) hout x hx
  exact ⟨z,hfr,(connectedComponentIn_subset _ _ hz).2⟩

/-- The frozen inclusions identify one raw corner as both horizontal marks.
B1's pi-one clauses play no role in this obstruction. -/
theorem no_literal_slab_inclusions_of_neat_marks {O : AnchoredOutput seed} {w : Windows O}
    {L : Layout w} (I : SlabInclusions L) (i : ℕ)
    (hn : 0 < w.first i) (hlt : w.first i < w.middle i)
    (hfaces : Disjoint (L.Yplus i).lower (L.Yplus i).upper) : False := by
  let s := if w.first i % 2 = 1 then Side.bottom else Side.top
  have hside : sideSet U s = w.upperEnd i := by
    unfold s Windows.upperEnd
    split <;> simp_all [sideSet, bottomFace, topFace]
  obtain ⟨x,hfr,hs⟩ := positive_frontier_meets_side O s hn
  have hnot : x ∉ interior (O.ends.raw.tail (w.middle i)) := by
    intro hx
    have hsub : O.ends.raw.tail (w.middle i) ⊆ interior (O.ends.raw.tail (w.first i)) :=
      (tail_antitone (O := O) hlt).trans (O.ends.raw.nested _)
    exact hfr.2 (hsub (interior_subset hx))
  have hy : x ∈ w.Y i := ⟨(O.ends.raw.closed _).frontier_subset hfr, hnot⟩
  exact Set.disjoint_left.mp hfaces (I.lower i (Or.inr hfr))
    (I.upper i (Or.inl ⟨hy, hside ▸ hs⟩))

/-- R1 FrameData at any forward positive window already contradicts its
own marked opening. -/
theorem old_frame_impossible_at_positive_window {O : AnchoredOutput seed}
    (F : FrameData O) (i : ℕ) (hn : 0 < F.windows.first i)
    (hlt : F.windows.first i < F.windows.middle i) : False :=
  no_literal_slab_inclusions_of_neat_marks F.inclusions i hn hlt
    (F.Ynative i).core.opening.faces_disjoint

theorem not_old_h2LeavesAt (O : AnchoredOutput seed) : ¬ H2LeavesAt O := by
  rintro ⟨F,h,_⟩
  exact old_frame_impossible_at_positive_window F 1
    (Nat.zero_lt_of_lt (e1_first_strict h.e1Selection (show 0 < 1 from by decide)))
    (h.e1Selection.2.2.1 1).1

section Layer
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
  {FA : TriadContractR3.Faces A} {FB : TriadContractR3.Faces B} {k n : ℕ}

/-- A cell meets the old layer only at its attaching foot. -/
theorem layer_cell_intersects_old_only_at_foot (D : TriadContractR3.Layer FA FB k n)
    {q : Fin n × CompactTriadInterface.Handle k} {a : A}
    (h : D.cells q = D.inclusion a) : ∃ f, D.attach f = a := by
  have he := D.quotient.injective ((D.cell_eq q).trans (h.trans (D.old_eq a).symm))
  have hinj : Injective (fun q : Fin n × CompactTriadInterface.Foot k => (q.1,q.2.val)) := by
    intro x y hxy
    exact Prod.ext
      (congrArg (fun z : Fin n × CompactTriadInterface.Handle k => z.1) hxy)
      (Subtype.ext (congrArg (fun z : Fin n × CompactTriadInterface.Handle k => z.2) hxy))
  obtain ⟨f,_,hf⟩ := (adjunctionCell_eq_lower_iff _ _ hinj q a).mp he
  exact ⟨f,hf⟩
end Layer

theorem canonical_two_cells_off_side (C : CanonicalPresentationR5 U)
    (j : Fin C.triad.filtration.two) (q : CompactTriadInterface.Handle 2) :
    C.triad.filtration.threeLayer.inclusion (C.triad.filtration.twoLayer.cells (j,q))
      ∉ C.triad.sides.side := by
  intro h
  rw [C.triad.sides.three_side] at h
  obtain ⟨a,ha,he⟩ := h
  have hb : C.triad.filtration.twoLayer.cells (j,q) ∈ C.triad.sides.middleSide :=
    C.triad.filtration.threeLayer.inclusion_embedding.injective he ▸ ha
  rw [C.triad.sides.two_side] at hb
  obtain ⟨b,hb,he'⟩ := hb
  obtain ⟨f,hf⟩ := layer_cell_intersects_old_only_at_foot _ he'.symm
  exact C.triad.sides.two_attach_interior f (hf.symm ▸ hb)

theorem canonical_three_cells_off_side (C : CanonicalPresentationR5 U)
    (j : Fin C.triad.filtration.three) (q : CompactTriadInterface.Handle 3) :
    C.triad.filtration.threeLayer.cells (j,q) ∉ C.triad.sides.side := by
  intro h
  rw [C.triad.sides.three_side] at h
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨f,hf⟩ := layer_cell_intersects_old_only_at_foot _ he.symm
  exact C.triad.sides.three_attach_interior f (hf.symm ▸ ha)

private theorem fixed_off_side {Z : RelTriad U} {C : CanonicalPresentationR5 U}
    (e : CollarSlabEquivalence C Z) {a : C.spaces.X}
    (ha : a ∈ C.handleSupport) (hn : a ∉ C.triad.sides.side) : C.final a ∉ Z.side := by
  intro h
  rw [e.side_eq] at h
  obtain ⟨b,hb,he⟩ := h
  have eq := (e.push_embedding 1).injective (he.trans (e.push_fixed 1 a ha).symm)
  exact hn (eq ▸ hb)

theorem core_traces_disjoint_side {Z : RelTriad U} (C : CoreData Z) :
    (∀ j, Disjoint (C.canonical.twoTrace j) Z.side) ∧
    (∀ k, Disjoint (C.canonical.threeTrace k) Z.side) := by
  constructor
  · intro j
    apply Set.disjoint_left.mpr
    rintro _ ⟨q,rfl⟩
    exact fixed_off_side C.opening
      (Or.inl (mem_iUnion.mpr ⟨j,mem_range_self q⟩))
      (canonical_two_cells_off_side C.canonical j q)
  · intro k
    apply Set.disjoint_left.mpr
    rintro _ ⟨q,rfl⟩
    exact fixed_off_side C.opening
      (Or.inr (mem_iUnion.mpr ⟨k,mem_range_self q⟩))
      (canonical_three_cells_off_side C.canonical k q)

/-- The R1 literal difference of two sublevels puts a point of the fixed
side in the alleged handle. B3b alone is inconsistent at a critical point
of index 2 or 3; adding old B3a cannot repair it. -/
theorem not_old_b3b_of_critical {Z : RelTriad U} {A : RoundedInput Z}
    {S : MorseState A.boundaryData} {M : MorsePresentation S}
    (p : Crit S) (hp : Index S p = 2 ∨ Index S p = 3) : ¬ B3bTarget M := by
  intro h
  let J := M.cut p
  obtain ⟨x,hx⟩ := A.side_nonempty
  let r : unitInterval := ⟨(J.below + J.above) / 2, by
    rcases J.levels with ⟨hl,hlp,hpa,ha⟩
    constructor <;> linarith⟩
  let y : Z.side := Z.side_chart.symm ((Z.side_chart ⟨x,hx⟩).1,r)
  have hsf : S.f y = (J.below + J.above) / 2 := by
    have hc : y.val ∈ A.boundaryData.N := A.boundaryData.faces_in (by
      rw [Z.boundary_eq]
      exact Or.inl (Or.inr y.property))
    rw [S.fixed hc, A.boundaryData.side y]
    exact congrArg (fun z : Z.edge × unitInterval => (z.2 : ℝ))
      (Z.side_chart.apply_symm_apply _)
  have hcell : y.val ∈ range J.cell := by
    have hwhole : y.val ∈ Z.carrier ∩ S.f ⁻¹' Iic J.above := by
      refine ⟨Z.side_in y.property,?_⟩
      change S.f y ≤ J.above
      rw [hsf]
      rcases J.levels with ⟨_,hlo,hhi,_⟩
      linarith
    rw [J.carrier_eq] at hwhole
    rcases hwhole with hb | hc
    · rw [J.before_eq] at hb
      have hn : S.f y ≤ J.below := hb.2
      rw [hsf] at hn
      rcases J.levels with ⟨_,hlo,hhi,_⟩
      linarith
    · exact hc
  rcases hp with hp | hp
  · obtain ⟨j,he,_⟩ := (h.2 p).1 hp
    exact Set.disjoint_left.mp ((core_traces_disjoint_side M.core).1 j)
      (he.symm ▸ hcell) y.property
  · obtain ⟨j,he,_⟩ := (h.2 p).2 hp
    exact Set.disjoint_left.mp ((core_traces_disjoint_side M.core).2 j)
      (he.symm ▸ hcell) y.property

end Poincare4D.H2F
