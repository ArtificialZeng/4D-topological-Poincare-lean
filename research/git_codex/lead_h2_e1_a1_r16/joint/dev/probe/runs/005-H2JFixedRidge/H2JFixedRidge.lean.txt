import H2JStatements
import H2LSharedActual
import H2LChamferPush

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L A2X NativeComparisonTransport

/-- The proposed inward diagonal necessarily moves the meeting point
of its two zero loci. This conclusion is independent of the chart. -/
theorem diagonal_moves_vertex {ε : ℝ} (hε : 0 < ε) :
    diagonalChamferPush ε (1,((0:ℝ),(0:ℝ))) = (ε/2,ε/2) := by
  have hc : cornerOffset ε 0 = ε/2 := by
    simp [cornerOffset,chamferRadicand,Real.smoothTransition.one,Real.sqrt_sq_eq_abs,abs_of_pos hε]
  have hd : diagonalDisplacement ε (0,0) = ε/2 := by
    simp [diagonalDisplacement,hc,max_eq_right (show 0 ≤ ε/2 by positivity)]
  simp [diagonalChamferPush,hd]

theorem fixed_vertex_incompatible {A : Type} {x : A} {F : A → A} {d : A → ℝ × ℝ}
    {ε : ℝ} (hε : 0 < ε) (hfix : F x = x) (hx : d x = (0,0)) :
    d (F x) ≠ diagonalChamferPush ε (1,d x) := by
  rw [hfix,hx,diagonal_moves_vertex hε]
  intro h
  have hfst : (0:ℝ) = ε/2 := congrArg Prod.fst h
  linarith

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- All fitted fields allow adding a base point to yAway, on its own side.
The time-one push itself is unchanged by this enlargement. -/
def fitWithAwayPoint {O : AnchoredOutput seed} {w : Windows O} {i : ℕ} (D : FittedPatches w i)
    (a : P ⊕ U) (ha : a ∈ endBases U (lowerSide w i)) : FittedPatches w i :=
  { D with
    yAway := insert a D.yAway
    yAway_compact := D.yAway_compact.insert a
    yAway_resident := by
      obtain ⟨u,hu,h⟩ := D.yAway_resident
      exact ⟨u,interior_mono (subset_insert ..) hu,h⟩
    yAway_extends := by
      intro hi
      obtain ⟨u,hu,h⟩ := D.yAway_extends hi
      exact ⟨u,mem_insert_of_mem _ hu,h⟩
    yAway_side := insert_subset ha D.yAway_side }

/-- There is an actual fit at index zero, with all frozen fit fields,
whose pushed shared ridge meets a pointwise fixed slab. This rules out
inferring the needed clearance from those fields alone. -/
theorem fitted_interface_allows_shared_collision (O : AnchoredOutput seed) :
    let w := canonicalWindows O
    ∃ (D : FittedPatches w 0) (p : P),
      bottom (U : Set P) p ∈ frontier (tail w (w.middle 0)) ∧
      let x := (boundaryCollar U).map (Sum.inl p,D.depth)
      x ∈ D.Yslabs.away.carrier ∧
      x ∈ range (D.Yimage ((canonical_selection O).1.2.2.1 0).2.1.le) ∧
      x ∈ range (D.Qimage ((canonical_selection O).1.2.2.1 0).1.le) := by
  let w := canonicalWindows O
  let h := canonical_selection O
  have hfm := (h.1.2.2.1 0).1
  have hmf := (h.1.2.2.1 0).2.1
  have hn := Nat.zero_lt_of_lt hfm
  obtain ⟨x,hx,hb⟩ := positive_frontier_meets_side O .bottom hn
  obtain ⟨p,rfl⟩ := (show x ∈ range (bottom (U : Set P)) from hb)
  have hside : lowerSide w 0 = .bottom := by rw [lowerSide,first_zero_of_e1R2 h]; decide
  let m : P ⊕ U := Sum.inl p
  have hm : m ∈ endBases U (lowerSide w 0) := by
    rw [hside]
    exact ⟨p,rfl⟩
  let D := fitWithAwayPoint (canonicalFit O 0) m hm
  have hmid : bottom (U : Set P) p ∈ tail w (w.middle 0) :=
    (O.ends.raw.closed _).frontier_subset hx
  have hY : foot U m ∈ w.Y 0 := by
    rw [show foot U m = bottom (U : Set P) p from (boundaryCollar U).base_bottom p]
    exact ⟨interior_subset (e1a_nested_interior O hfm hmid),hx.2⟩
  have hQ : foot U m ∈ w.Q 0 := by
    rw [show foot U m = bottom (U : Set P) p from (boundaryCollar U).base_bottom p]
    exact ⟨hmid,fun hh => hx.2 (e1a_nested_interior O hmf (interior_subset hh))⟩
  refine ⟨D,p,hx,?_,?_,?_⟩
  · exact ⟨(m,D.depth),⟨mem_insert _ _,D.depth_pos.le,le_rfl⟩,rfl⟩
  · refine ⟨⟨foot U m,hY⟩,?_⟩
    exact D.track_at_foot (forward_Y_in_whole 0 hmf.le hY)
  · refine ⟨⟨foot U m,hQ⟩,?_⟩
    exact D.track_at_foot (forward_Q_in_whole 0 hfm.le hQ)

end Poincare4D.H2J
