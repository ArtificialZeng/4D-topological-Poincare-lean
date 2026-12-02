import ActualOffLimitChartTransport
import ActualCorrectedStageKill

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualOffLimitStage
open Set Topology TopologicalSpace
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices)
open PlacementContractR3 (Stage stageMap)
open CorrectedPresentation
open ActualStableStage (definingData region_eq finitePoint_stageMap)

variable {T : LevelTree} (hT : NoTerminalVertices T)

theorem offLimitWindow_mono : Monotone (fun n => range (offLimitPoint hT n)) := by
  intro n m h y hy
  obtain ⟨x, rfl⟩ := hy
  exact ⟨_, offLimitPoint_stageMap hT h x⟩

theorem iUnion_offLimitWindow : (⋃ n, range (offLimitPoint hT n)) = univ := by
  rw [show (⋃ n, range (offLimitPoint hT n)) =
      Subtype.val ⁻¹' (⋃ n, (definingData T hT).q '' outsideLevel (definingData T hT) n) by
    simp only [offLimitPoint_range, preimage_iUnion], iUnion_q_outsideLevel]
  exact eq_univ_of_forall fun x => x.property

/-- The whole compact set lies in a single original stable finite-stage window. -/
theorem exists_offLimitWindow_of_isCompact {K : Set (offLimit hT)} (hK : IsCompact K) :
    ∃ n, K ⊆ range (offLimitPoint hT n) := by
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun n => range (offLimitPoint hT n))
    (fun n => (offLimitPoint_openEmbedding hT n).isOpen_range) (by rw [iUnion_offLimitWindow]; exact subset_univ _)
  let m := s.sup id
  refine ⟨m, ?_⟩
  intro y hy
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hs hy)
  obtain ⟨hn, hy⟩ := mem_iUnion.mp hn
  exact offLimitWindow_mono hT (Finset.le_sup (f := id) hn) hy

/-- The literal stage map into the same quotient, keeping all finite-stage points. -/
def wholeStageOffLimit (n : ℕ) : C(Stage T n, offLimit hT) :=
  ⟨fun x => ⟨(definingData T hT).finitePoint n x, finitePoint_mem_offLimit hT n x⟩,
    ((definingData T hT).q.continuous.comp
      ((definingData T hT).finiteModel n).continuous.subtype_val).subtype_mk _⟩

theorem wholeStageOffLimit_embedding (n : ℕ) : IsEmbedding (wholeStageOffLimit hT n) :=
  (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
    (actual_finitePoint_embedding _ (region_eq hT) n)

theorem wholeStageOffLimit_stageMap {n m : ℕ} (h : n ≤ m) (x : Stage T n) :
    wholeStageOffLimit hT m (stageMap T h x) = wholeStageOffLimit hT n x :=
  Subtype.ext (finitePoint_stageMap hT h x)

/-- A continuous map of a compact source lifts to one actual finite stage
on its original stable open set, with the same value at every source point. -/
theorem exists_compact_offLimit_lift {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : C(X, offLimit hT)) :
    ∃ (n : ℕ) (g : C(X, offStageDomain hT n n)), ∀ x, offLimitPoint hT n (g x) = f x := by
  obtain ⟨n, hn⟩ := exists_offLimitWindow_of_isCompact hT (isCompact_range f.continuous)
  have h (x : X) : ∃ z, offLimitPoint hT n z = f x := hn (mem_range_self x)
  choose g hg using h
  have hc : Continuous g := by
    apply (offLimitPoint_openEmbedding hT n).isEmbedding.continuous_iff.mpr
    have he : offLimitPoint hT n ∘ g = f := funext hg
    rw [he]
    exact f.continuous
  exact ⟨n, ⟨g, hc⟩, hg⟩

end Poincare4D.ActualOffLimitStage

