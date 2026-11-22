import H2KMarkRidgeRead

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def markPatchSupport (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole) : Set (W U) :=
  if hn : 0 < cutIndex O i j.2 then (chosenBox O i j hn).chartMotion.cylinderSupport else ∅

theorem markPatchSupport_compact (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole) :
    IsCompact (markPatchSupport O i j) := by
  unfold markPatchSupport
  split
  · exact (chosenBox O i j ‹_›).chartMotion.cylinderSupport_compact
  · exact isCompact_empty

def markSupport (O : AnchoredOutput seed) (i : ℕ) : Set (W U) :=
  ⋃ j ∈ (ridgeLabels.toFinset : Finset (Bool × CutRole)), markPatchSupport O i j

theorem markSupport_compact (O : AnchoredOutput seed) (i : ℕ) : IsCompact (markSupport O i) := by
  classical
  unfold markSupport
  generalize ridgeLabels.toFinset = F
  induction F using Finset.induction_on with
  | empty => simpa using (isCompact_empty : IsCompact (∅ : Set (W U)))
  | insert j F hj hF =>
    rw [Finset.set_biUnion_insert]
    exact (markPatchSupport_compact O i j).union hF

theorem markSupport_boxes (O : AnchoredOutput seed) (i : ℕ) {x : W U}
    (hx : x ∈ markSupport O i) :
    ∃ j : Bool × CutRole, ∃ hn : 0 < cutIndex O i j.2, x ∈ (chosenBox O i j hn).localBox.region := by
  obtain ⟨j,hj⟩ := mem_iUnion.1 hx
  obtain ⟨_,h⟩ := mem_iUnion.1 hj
  unfold markPatchSupport at h
  split at h
  · exact ⟨j,‹_›,(chosenBox O i j ‹_›).chartMotion.cylinderSupport_in h⟩
  · exact h.elim

theorem markMotion_fixed_of_not_support (O : AnchoredOutput seed) (i : ℕ) (t : unitInterval)
    {x : W U} (hx : x ∉ markSupport O i) : (rawMotionAt O i).move (t,x) = x := by
  apply RawMotion.compose_fixed
  intro M hM
  obtain ⟨j,hj,rfl⟩ := List.mem_map.1 hM
  have hjx : x ∉ markPatchSupport O i j := fun h =>
    hx (mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨List.mem_toFinset.2 hj,h⟩⟩)
  by_cases hn : 0 < cutIndex O i j.2
  · rw [rawPatch_of_positive O i j hn]
    apply (chosenBox O i j hn).chartMotion.paste_off_support
    simpa only [markPatchSupport,dite_eq_left hn] using hjx
  · simp [rawPatch,hn,RawMotion.identity]

theorem markMotion_image_germ (O : AnchoredOutput seed) (i : ℕ) (S : Set (W U))
    {x : W U} (hx : x ∉ markSupport O i) :
    ∀ᶠ y in 𝓝 x, y ∈ (rawMotionAt O i).finish '' S ↔ y ∈ S := by
  filter_upwards [(markSupport_compact O i).isClosed.isOpen_compl.mem_nhds hx] with y hy
  have he : (rawMotionAt O i).finish y = y := markMotion_fixed_of_not_support O i 1 hy
  constructor
  · rintro ⟨z,hz,hzy⟩
    exact (show z = y from (rawMotionAt O i).injective 1 (hzy.trans he.symm)) ▸ hz
  · exact fun h => ⟨y,h,he⟩

end Poincare4D.H2K
