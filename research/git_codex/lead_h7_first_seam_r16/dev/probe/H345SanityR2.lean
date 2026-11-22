import H345LeavesR2
import H345CompareR2
import H7SLeavesModel
import R11FModelLift

/-! A joint-model test on one anchored H1 output, one checked layout,
one active middle and one literally indexed exchanged family. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H345.R2

open OriginalCountableMorseDecomposition Section10Skeleton Section10H6
open H1.Handle.H1F H2F H2R5 H3 H7S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U} {labels : Diagram106Labels}
  {O : AnchoredOutput seed} {C : H2Read O labels}

theorem certificate_has_no_handles (I : H345CertificateR2 C) :
    IsEmpty (H3.Handle C.blueprint.core) :=
  joint_compare_has_no_handles _ I.compare

/-- The coverage of a B tower supplies a literal raw three-handle via its
two-sheet pair. Its presence already contradicts the revised middle contract. -/
theorem certificate_no_active_b (I : H345CertificateR2 C) (i : ℕ) :
    IsEmpty (Fin (I.h3.toR3.T.Bconstructed i).count) :=
  ⟨fun j => (certificate_has_no_handles I).false
    (hB3 C.blueprint.core i ((I.h3.toR3.a.bsys i).cover.coverage ⟨j, false⟩).1)⟩

structure JointActiveModel (seed : OriginalRealization U) (labels : Diagram106Labels) where
  h1 : H1LeavesR22 seed
  h2 : H2LeavesR2 seed labels
  h345 : H345LeafContractR2 seed labels
  h67 : H67LeafContractR2 seed labels
  output : AnchoredOutput seed
  layout : H2Read output labels
  middle : H345CertificateR2 layout
  active : ∃ i, Nonempty (Fin (middle.h3.toR3.T.Bconstructed i).count)
  chunks : ExchangeFamily middle.live.source
  incidence : ExchangeIncidenceLeaf chunks
  cover : AmbientCoverLeaf chunks
  finite : LocalFinitenessLeaf chunks
  trajectory : ProductTrajectoryLeaf chunks incidence cover finite
  occupied : ∀ i : Fin 3, Nonempty ((chunks i.val).triad.carrier)

theorem jointActiveModel_empty (seed : OriginalRealization U) (labels : Diagram106Labels) :
    IsEmpty (JointActiveModel seed labels) :=
  ⟨fun M => M.active.elim fun i hi => hi.elim (certificate_no_active_b M.middle i).false⟩

/-- The Row 11 active ambient move and the accepted populated H67 model are
positive component tests. The two constructions have separate indices. -/
theorem active_row11_operand : Nonempty R11F.ActiveAmbientModel :=
  R11F.activeAmbientModel_nonempty

theorem populated_h67_operand : H67Leaves H7S.Model.threeChunkSource ∧
    ∀ i < 3, (H7S.exchangedTriads H7S.Model.threeChunkFamily i).carrier.Nonempty :=
  ⟨H7S.Model.h67Leaves_populated_seams.1, H7S.Model.h67Leaves_populated_seams.2.1⟩

section PhaseExample

open ReferenceWhitneyIsotopy
open R11F (Standard)

/-- Actual compactly supported first-half isotopy on a Euclidean model.
Preserving a nonempty smaller closed set does not control a larger one.
The identity Whitney phase can preserve the whole larger set. -/
theorem small_level_does_not_determine_large_level :
    ∃ (M : R11F.ActiveAmbientModel) (S₁ S₇ : Set (Standard × ℝ)),
      S₁.Nonempty ∧ S₁ ⊆ S₇ ∧
      (∀ t, (M.motion t) '' S₁ = S₁) ∧ (M.motion 1) '' S₇ ≠ S₇ := by
  obtain ⟨M⟩ := active_row11_operand
  let p : Standard × ℝ := (whitneyPt 4 (-1), 0)
  let S : Set (Standard × ℝ) := {x | x.2 = 2}
  have hp : M.motion 1 p ≠ p := by
    intro h
    have hm := M.same_level 1 (whitneyPt 4 (-1))
    have hx : M.marked.move.motion 1 (whitneyPt 4 (-1)) = whitneyPt 4 (-1) :=
      congrArg Prod.fst (hm.symm.trans h)
    exact M.marked.removes_both.2 hx
  have hfirst : (M.motion 1 p).1 ≠ p.1 := by
    intro h
    exact hp (Prod.ext h (M.preserves_clock 1 p))
  let r := dist (M.motion 1 p).1 p.1 / 2
  have hd : 0 < dist (M.motion 1 p).1 p.1 := dist_pos.mpr hfirst
  let shell := Metric.closedBall p.1 r ×ˢ ({0} : Set ℝ)
  have hpin : p ∈ shell := ⟨Metric.mem_closedBall.mpr (by
    rw [dist_self]
    exact (half_pos hd).le), mem_singleton 0⟩
  refine ⟨M, S, S ∪ shell, ⟨(p.1,2), rfl⟩, subset_union_left, ?_, ?_⟩
  · intro t
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (M.preserves_clock t y).trans hy
    · intro hx
      let y := (M.motion t).symm x
      have he : M.motion t y = x := (M.motion t).apply_symm_apply x
      refine ⟨y, ?_, he⟩
      exact (M.preserves_clock t y).symm.trans (congrArg Prod.snd he |>.trans hx)
  · intro h
    have hm : M.motion 1 p ∈ S ∪ shell :=
      h ▸ mem_image_of_mem _ (Or.inr hpin)
    rcases hm with hclock | hpoint
    · have hz : (M.motion 1 p).2 = 0 := M.preserves_clock 1 p
      have htwo : (M.motion 1 p).2 = 2 := hclock
      linarith
    · have hle := Metric.mem_closedBall.mp hpoint.1
      change dist (M.motion 1 p).1 p.1 ≤ dist (M.motion 1 p).1 p.1 / 2 at hle
      linarith

end PhaseExample
end Poincare4D.H345.R2
