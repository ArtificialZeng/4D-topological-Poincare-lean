import I3COpenPath
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap

namespace Poincare4D.H1.Handle.I3C

abbrev TwoPlane := EuclideanSpace ℝ (Fin 2)

abbrev ClosedTwoDisk := ↥(closedBall (0 : TwoPlane) 1)
abbrev OpenTwoDisk := ↥(ball (0 : TwoPlane) 1)

/-- A literal closed disk attached along its whole boundary. -/
structure ClosedTwoCell {Z : Type*} [TopologicalSpace Z] (X : Set Z) where
  disk : Set Z
  closed : IsClosed disk
  chart : ClosedTwoDisk ≃ₜ disk
  attaches : ∀ z : ClosedTwoDisk, (chart z).val ∈ X ↔ ‖z.val‖ = 1

namespace ClosedTwoCell

variable {Z : Type*} [TopologicalSpace Z] {X : Set Z} {ι : Type*}

def center (D : ClosedTwoCell X) : Z := (D.chart ⟨0, by simp⟩).val

theorem center_mem (D : ClosedTwoCell X) : D.center ∈ D.disk := (D.chart _).property

theorem center_not_mem (D : ClosedTwoCell X) : D.center ∉ X := by
  intro h
  have hz := (D.attaches ⟨0, by simp⟩).mp h
  simp at hz

abbrev carrier (D : ι → ClosedTwoCell X) : Set Z := X ∪ ⋃ i, (D i).disk

def outer (D : ι → ClosedTwoCell X) : Set (carrier D) :=
  (Subtype.val : carrier D → Z) ⁻¹' (⋃ i, { (D i).center })ᶜ

def inner (D : ι → ClosedTwoCell X) (i : ι) : Set (carrier D) :=
  (Subtype.val : carrier D → Z) ⁻¹' ((D i).disk \ X)

theorem isOpen_outer [Finite ι] (D : ι → ClosedTwoCell X) [T1Space Z] : IsOpen (outer D) :=
  (isClosed_iUnion_of_finite (fun _ => isClosed_singleton)).isOpen_compl.preimage
    continuous_subtype_val

theorem isOpen_inner [Finite ι] (D : ι → ClosedTwoCell X) (hX : IsClosed X)
    (hD : Pairwise (fun i j => Disjoint (D i).disk (D j).disk)) (i : ι) : IsOpen (inner D i) := by
  classical
  let removed : Set Z := X ∪ ⋃ j, if j = i then ∅ else (D j).disk
  have hc : IsClosed removed := hX.union (isClosed_iUnion_of_finite (by
    intro j
    by_cases hj : j = i
    · simp [hj]
    · simpa [hj] using (D j).closed))
  have he : inner D i = Subtype.val ⁻¹' removedᶜ := by
    ext z
    change (z.val ∈ (D i).disk ∧ z.val ∉ X) ↔ z.val ∉ removed
    constructor
    · rintro ⟨hz, hx⟩ (hw | hw)
      · exact hx hw
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hw
        split_ifs at hj with he
        · exact hj
        · exact Set.disjoint_left.mp (hD he) hj hz
    · intro hz
      have hx : z.val ∉ X := fun hw => hz (Or.inl hw)
      obtain ⟨j, hj⟩ := mem_iUnion.mp (z.property.resolve_left hx)
      have he : j = i := by
        by_contra hn
        exact hz (Or.inr (mem_iUnion.mpr ⟨j, by simpa [hn] using hj⟩))
      exact ⟨he ▸ hj, hx⟩
  rw [he]
  exact hc.isOpen_compl.preimage continuous_subtype_val

theorem cover_outer_inner (D : ι → ClosedTwoCell X) :
    outer D ∪ ⋃ i, inner D i = univ := by
  classical
  refine eq_univ_of_forall fun z => ?_
  by_cases hz : z ∈ outer D
  · exact Or.inl hz
  change ¬ z.val ∉ ⋃ i, {(D i).center} at hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp (not_not.mp hz)
  have he : z.val = (D i).center := hi
  have hi' : z ∈ inner D i := by
    change z.val ∈ (D i).disk \ X
    rw [he]
    exact ⟨(D i).center_mem, (D i).center_not_mem⟩
  exact Or.inr (mem_iUnion.mpr ⟨i, hi'⟩)

theorem pairwise_inner (D : ι → ClosedTwoCell X)
    (hD : Pairwise (fun i j => Disjoint (D i).disk (D j).disk)) :
    Pairwise (fun i j => Disjoint (inner D i) (inner D j)) := by
  intro i j hne
  exact Set.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp (hD hne) hx.1 hy.1)

def openToClosed (z : OpenTwoDisk) : ClosedTwoDisk := ⟨z.val, ball_subset_closedBall z.property⟩

theorem openToClosed_continuous : Continuous openToClosed := continuous_subtype_val.subtype_mk _


end ClosedTwoCell
end Poincare4D.H1.Handle.I3C
