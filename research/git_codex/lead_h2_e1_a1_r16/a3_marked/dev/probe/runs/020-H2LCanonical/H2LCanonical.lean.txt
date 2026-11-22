import H2LActualBands

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2L
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F A2X A2XFit NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

abbrev canonicalWindows (O : AnchoredOutput seed) : Windows O := e1aWindows O

theorem canonical_selection (O : AnchoredOutput seed) : E1SelectionR2 (canonicalWindows O) :=
  e1a_selection_holds O

abbrev canonicalFit (O : AnchoredOutput seed) (i : ℕ) := fittedAt (canonical_selection O) i

private theorem depth_pos {O : AnchoredOutput seed} (i : ℕ) :
    (0 : ℝ) < ((canonicalFit O i).depth : ℝ) :=
  (canonicalFit O i).depth_pos

def canonicalY (O : AnchoredOutput seed) (i : ℕ) : RelTriad U :=
  let h := (canonical_selection O).1.2.2.1 i
  let D := canonicalFit O i
  markExposedCarrier (D.Yplus h.2.1.le).compact D.yToward_compact (depth_pos i) (Y_exposed D h.2.1.le)

def canonicalQ (O : AnchoredOutput seed) (i : ℕ) : RelTriad U :=
  let h := (canonical_selection O).1.2.2.1 i
  let D := canonicalFit O i
  markExposedCarrier (D.Qplus h.1.le).compact (D.qAway_compact.union D.qToward_compact)
    (depth_pos i) (Q_exposed D h.1.le)

def canonicalZ (O : AnchoredOutput seed) (i : ℕ) : RelTriad U :=
  let D := canonicalFit O i
  markExposedCarrier D.Z.compact ((D.yToward_compact.union D.qAway_compact).union D.qToward_compact)
    (depth_pos i) (Z_exposed D)

/-- The three opened carriers, their intrinsic marks, slabs and push are
fixed by H1. Only the B/X slots, owned by later producers, are parameters. -/
def canonicalLayout (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    Layout (canonicalWindows O) where
  Yplus := canonicalY O
  Qplus := canonicalQ O
  Z := canonicalZ O
  B := B
  X := X

def canonicalSlabs (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    SlabLayout (canonicalLayout O B X) :=
  actualSlabLayout (canonical_selection O) (canonicalLayout O B X)

def canonicalPush (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) :
    SlabPushR2 (canonicalSlabs O B X) i :=
  actualSlabPush (canonical_selection O) (canonicalLayout O B X) i

theorem canonicalSlabs_collar (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    (canonicalSlabs O B X).collar = boundaryCollar U := rfl

theorem canonical_carriers (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ) :
    ((canonicalLayout O B X).Yplus i).carrier = ((a2Layout (canonical_selection O)).Yplus i).carrier ∧
    ((canonicalLayout O B X).Qplus i).carrier = ((a2Layout (canonical_selection O)).Qplus i).carrier ∧
    ((canonicalLayout O B X).Z i).carrier = ((a2Layout (canonical_selection O)).Z i).carrier :=
  ⟨rfl,rfl,rfl⟩

theorem canonical_intrinsic (O : AnchoredOutput seed) (i : ℕ) :
    (canonicalY O i).boundary = intrinsicBoundary (canonicalY O i).carrier ∧
    (canonicalQ O i).boundary = intrinsicBoundary (canonicalQ O i).carrier ∧
    (canonicalZ O i).boundary = intrinsicBoundary (canonicalZ O i).carrier :=
  ⟨rfl,rfl,rfl⟩

theorem canonical_no_interior_seam {Z : RelTriad U}
    (h : Z.boundary = intrinsicBoundary Z.carrier) :
    ∀ x ∈ Z.lower ∪ Z.upper, nativeModel.IsInteriorPoint x → x ∉ interior Z.carrier := by
  intro x hx hi
  apply intrinsicBoundary_no_interior_seam _ hi
  rw [← h,Z.boundary_eq]
  exact hx.elim (fun hx => Or.inl (Or.inl hx)) Or.inr

theorem canonical_sides_nonempty (O : AnchoredOutput seed) (i : ℕ) :
    (canonicalY O i).side.Nonempty ∧ (canonicalQ O i).side.Nonempty ∧
      (canonicalZ O i).side.Nonempty := by
  let D := canonicalFit O i
  have hm := Nat.zero_lt_of_lt ((canonical_selection O).1.2.2.1 i).1
  let hfm := ((canonical_selection O).1.2.2.1 i).1.le
  let hmf := ((canonical_selection O).1.2.2.1 i).2.1.le
  refine ⟨markExposedCarrier_side_nonempty (D.Yplus hmf).compact D.yToward_compact (depth_pos i)
      (Y_exposed D hmf) ?_,
    markExposedCarrier_side_nonempty (D.Qplus hfm).compact (D.qAway_compact.union D.qToward_compact)
      (depth_pos i) (Q_exposed D hfm) ?_,
    markExposedCarrier_side_nonempty D.Z.compact ((D.yToward_compact.union D.qAway_compact).union
      D.qToward_compact) (depth_pos i) (Z_exposed D) ?_⟩
  · exact upperPatch_frontier D hm D.yToward_compact D.yToward_interior D.yToward_side
      (subset_union_left.trans subset_union_left)
  · exact upperPatch_frontier D hm (D.qAway_compact.union D.qToward_compact)
      (D.qAway_interior.mono (interior_mono subset_union_left))
      (union_subset D.qAway_side D.qToward_side)
      (union_subset (subset_union_right.trans subset_union_left) subset_union_right)
  · exact upperPatch_frontier D hm
      ((D.yToward_compact.union D.qAway_compact).union D.qToward_compact)
      (D.yToward_interior.mono (interior_mono (subset_union_left.trans subset_union_left)))
      (union_subset (union_subset D.yToward_side D.qAway_side) D.qToward_side) subset_rfl

end Poincare4D.H2L
