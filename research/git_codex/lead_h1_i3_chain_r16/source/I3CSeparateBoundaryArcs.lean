import I3CBoundaryImages

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I3Middle I3UpperSide I3AttachingCircle
open I3A (interiorStratum_disjoint_side)
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
variable {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {A : Presentation X}

def AnchoredCollarBatch.lowerArc (F : AnchoredCollarBatch R m b N A) (i : Fin A.count) :
    Set (W U) := range (fun t : unitInterval => (F.raw i).E.improved.lower t)

def AnchoredCollarBatch.upperArc (F : AnchoredCollarBatch R m b N A) (i : Fin A.count) :
    Set (W U) := range (fun t : unitInterval => (F.admitted i).upper.upper t)

theorem AnchoredCollarBatch.boundary_eq_arc_union
    (F : AnchoredCollarBatch R m b N A) (i : Fin A.count) :
    (F.admitted i).diskTwo.seed '' sphere 0 1 = F.lowerArc i ∪ F.upperArc i := by
  rw [(F.admitted i).boundary_image_eq_lower_union_upper,longitudePath_range,longitudePath_range]
  rfl

/-- Cross-stratum collisions are excluded by separation of the upper arcs:
every lower point off its two feet is in the native interior, and each foot
lies on its own upper arc. -/
theorem AnchoredCollarBatch.disjoint_boundaries_iff_separate_arcs
    (F : AnchoredCollarBatch R m b N A) : F.disjointBoundaries ↔
      Pairwise (fun i j => Disjoint (F.lowerArc i) (F.lowerArc j)) ∧
      Pairwise (fun i j => Disjoint (F.upperArc i) (F.upperArc j)) := by
  constructor
  · intro h
    constructor
    · intro i j hij
      have hh := h hij
      change Disjoint ((F.admitted i).diskTwo.seed '' sphere 0 1)
        ((F.admitted j).diskTwo.seed '' sphere 0 1) at hh
      rw [F.boundary_eq_arc_union i,F.boundary_eq_arc_union j] at hh
      exact hh.mono subset_union_left subset_union_left
    · intro i j hij
      have hh := h hij
      change Disjoint ((F.admitted i).diskTwo.seed '' sphere 0 1)
        ((F.admitted j).diskTwo.seed '' sphere 0 1) at hh
      rw [F.boundary_eq_arc_union i,F.boundary_eq_arc_union j] at hh
      exact hh.mono subset_union_right subset_union_right
  · rintro ⟨hL,hU⟩
    have hCross {i j : Fin A.count} (h : i ≠ j) :
        Disjoint (F.lowerArc i) (F.upperArc j) := by
      rw [disjoint_left]
      rintro _ ⟨t,rfl⟩ hJ
      have hOther : (F.raw i).E.improved.lower t ∈ sideSet U (A.mark j).side := by
        obtain ⟨w,hw⟩ := hJ
        change (F.admitted j).upper.upper w = (F.raw i).E.improved.lower t at hw
        rw [← hw]
        exact ((F.admitted j).upper.upper_side_band w).1
      by_cases ht₀ : t = 0
      · subst t
        apply disjoint_left.mp (hU h) _ hJ
        exact ⟨0,((F.admitted i).upper.upper.source).trans
          ((F.raw i).E.improved.lower.source).symm⟩
      by_cases ht₁ : t = 1
      · subst t
        apply disjoint_left.mp (hU h) _ hJ
        exact ⟨1,((F.admitted i).upper.upper.target).trans
          ((F.raw i).E.improved.lower.target).symm⟩
      exact disjoint_left.mp (interiorStratum_disjoint_side (A.mark j).side)
        ((F.raw i).E.improved.lower_nonendpoint_interior t ht₀ ht₁) hOther
    intro i j hij
    rw [F.boundary_eq_arc_union i,F.boundary_eq_arc_union j,
      disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨hL hij,hCross hij⟩,⟨(hCross hij.symm).symm,hU hij⟩⟩

end Poincare4D.H1.Handle.I3C
