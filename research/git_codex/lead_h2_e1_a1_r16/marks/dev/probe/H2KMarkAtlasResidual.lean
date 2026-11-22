import H2KMarkSlabComponents

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Atlas assembly uses the chart transitions from A1. The chosen corner
locus here only records the chart origin normals and is discarded. -/
def markCorneredPieceOfCharts {S : Set (W U)} (h : ∀ x : S, HasMarkChart x) :
    CorneredPiece S := by
  classical
  let C (x : S) : Set (W U) := Classical.choose (h x)
  let D (x : S) : ShellLocalChart (C x) x := Classical.choice (Classical.choose_spec (h x))
  let K : Set (W U) := {y | ∃ x : S, x.val = y ∧ x.val ∈ C x}
  have hK (x : S) : x.val ∈ C x ↔ x.val ∈ K := by
    constructor
    · exact fun h => ⟨x,rfl,h⟩
    · rintro ⟨z,hz,hzx⟩
      have he : z = x := Subtype.ext hz
      exact he ▸ hzx
  let A (x : S) : ShellLocalChart K x :=
    ⟨(D x).chart,(D x).center,(D x).domain,(D x).forward,(D x).forward_smooth,
      (D x).source_in,(D x).forward_eq,(D x).inverse_smooth,(D x).corner.trans (hK x)⟩
  exact ⟨shellChartedSpace A,shellIsManifold A,shellInclusionSmooth A,shellInclusionTangent A⟩

theorem joint_y_piece_of_slab_wall_charts (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ)
    (hy : ∀ x : ((jointLayout O B X).Yplus i).carrier,
      MarkSlabWallPoint O i .yAway x.val ∨ MarkSlabWallPoint O i .yToward x.val → HasMarkChart x) :
    Nonempty (CorneredPiece ((jointLayout O B X).Yplus i).carrier) :=
  ⟨markCorneredPieceOfCharts (fun x => (joint_y_chart_or_slab_wall O B X i x).elim id (hy x))⟩

theorem joint_q_piece_of_slab_wall_charts (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ)
    (hq : ∀ x : ((jointLayout O B X).Qplus i).carrier,
      MarkSlabWallPoint O i .qAway x.val ∨ MarkSlabWallPoint O i .qToward x.val → HasMarkChart x) :
    Nonempty (CorneredPiece ((jointLayout O B X).Qplus i).carrier) :=
  ⟨markCorneredPieceOfCharts (fun x => (joint_q_chart_or_slab_wall O B X i x).elim id (hq x))⟩

end Poincare4D.H2K
