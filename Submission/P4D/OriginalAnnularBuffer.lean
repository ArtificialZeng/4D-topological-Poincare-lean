import Submission.P4D.Port436
import Submission.P4D.BufferedManifoldSelection
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Compactness.LocallyCompact

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Poincare4D

namespace DS058OriginalAnnularBuffer

/-- The original annular buffer for the next actual finite batch: with the supplied
original old charts and radii, one new chart's compact coordinate piece has a compact
remainder, and that remainder sits in an open-compact pair inside the admissible
region while still covering everything the previous stages did not already attach. -/
theorem exists_original_annular_buffer
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {ι : Type*} [Finite ι]
    (K : CompactExhaustion M) (n : ℕ)
    (old : ι → OpenPartialHomeomorph Euclidean4 M) (ρ : ι → ℝ)
    (χ : OpenPartialHomeomorph Euclidean4 M) (C₀ : Set Euclidean4) (D : Set M)
    (hsrc : ∀ i, Metric.closedBall (0 : Euclidean4) 1 ⊆ (old i).source)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i < 1 / 2)
    (hC₀ : IsCompact C₀) (hC₀χ : C₀ ⊆ χ.source)
    (hC₀K : χ '' C₀ ⊆ interior (K (n + 3)))
    (hcore : (K (n + 1) \ (⋃ i, old i '' Metric.ball 0 (ρ i))) ⊆ D)
    (hshell : ∀ i, old i '' (Metric.closedBall 0 1 \ Metric.ball 0 (ρ i)) ⊆ D) :
    let H : Set M := ⋃ i, old i '' Metric.ball 0 (ρ i)
    let F : Set M := ⋃ i, old i '' Metric.closedBall 0 (2 * ρ i)
    let O : Set M := ⋃ i, old i '' Metric.ball 0 ((1 + 2 * ρ i) / 2)
    let C : Set Euclidean4 := C₀ \ χ ⁻¹' (interior (K (n + 1)) ∪ O)
    IsCompact C ∧
    ∃ U B : Set Euclidean4,
      IsOpen U ∧ IsCompact B ∧ C ⊆ U ∧ U ⊆ B ∧ B ⊆ χ.source ∧
      χ '' B ⊆ interior (K (n + 3)) \ (K n ∪ F) ∧
      ((χ '' C₀) \ H) ⊆ D ∪ χ '' C := by
  classical
  -- the strict radius inequalities
  have hβ2 : ∀ i, 2 * ρ i < (1 + 2 * ρ i) / 2 := by
    intro i; have := (hρ i).2; linarith
  have hβ1 : ∀ i, (1 + 2 * ρ i) / 2 < 1 := by
    intro i; have := (hρ i).2; linarith
  -- name the four specified sets
  set O : Set M := ⋃ i, old i '' Metric.ball (0 : Euclidean4) ((1 + 2 * ρ i) / 2) with hO
  set F : Set M := ⋃ i, old i '' Metric.closedBall (0 : Euclidean4) (2 * ρ i) with hF
  set H : Set M := ⋃ i, old i '' Metric.ball (0 : Euclidean4) (ρ i) with hH
  set C : Set Euclidean4 := C₀ \ χ ⁻¹' (interior (K (n + 1)) ∪ O) with hC
  -- openness of the old buffer
  have hOopen : IsOpen O := by
    rw [hO]
    apply isOpen_iUnion
    intro i
    apply (old i).isOpen_image_of_subset_source Metric.isOpen_ball
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact hsrc i (by
      rw [Metric.mem_closedBall, dist_zero_right]
      have := hβ1 i
      linarith)
  -- compactness of the doubled carriers and their place in the buffer
  have hFcompact : IsCompact F := by
    rw [hF]
    apply isCompact_iUnion
    intro i
    exact (isCompact_closedBall (0 : Euclidean4) (2 * ρ i)).image_of_continuousOn
      ((old i).continuousOn.mono (by
        intro z hz
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        exact hsrc i (by
          rw [Metric.mem_closedBall, dist_zero_right]
          have := hβ1 i
          linarith)))
  have hFO : F ⊆ O := by
    rw [hF, hO]
    intro y hy
    obtain ⟨i, hy⟩ := Set.mem_iUnion.mp hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact Set.mem_iUnion.mpr ⟨i, ⟨z, by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_ball, dist_zero_right]
      have := hβ2 i
      linarith, rfl⟩⟩
  -- the genuinely open coordinate neighbourhood of the new core
  have hVopen : IsOpen (χ.source ∩ χ ⁻¹' (interior (K (n + 1)) ∪ O)) :=
    ContinuousOn.isOpen_inter_preimage χ.continuousOn χ.open_source
      (isOpen_interior.union hOopen)
  -- the specified remainder is the compact piece minus that open set
  have hCeq : C = C₀ \ (χ.source ∩ χ ⁻¹' (interior (K (n + 1)) ∪ O)) := by
    rw [hC]
    ext x
    constructor
    · rintro ⟨hx, hnx⟩
      exact ⟨hx, fun h => hnx h.2⟩
    · rintro ⟨hx, hnx⟩
      exact ⟨hx, fun h => hnx ⟨hC₀χ hx, h⟩⟩
  have hCcompact : IsCompact C := by
    rw [hCeq]
    refine IsCompact.of_isClosed_subset hC₀ ?_ Set.sdiff_subset
    exact hC₀.isClosed.inter hVopen.isClosed_compl
  refine ⟨hCcompact, ?_⟩
  -- the admissible open coordinate region
  set W : Set Euclidean4 := χ.source ∩ χ ⁻¹' (interior (K (n + 3)) \ (K n ∪ F)) with hW
  have hWopen : IsOpen W := by
    rw [hW]
    apply ContinuousOn.isOpen_inter_preimage χ.continuousOn χ.open_source
    exact isOpen_interior.sdiff ((K.isCompact n).isClosed.union hFcompact.isClosed)
  have hCW : C ⊆ W := by
    intro x hx
    rw [hC] at hx
    obtain ⟨hxC₀, hxnot⟩ := hx
    have hxsrc : x ∈ χ.source := hC₀χ hxC₀
    refine ⟨hxsrc, ?_⟩
    have hnot : χ x ∉ interior (K (n + 1)) ∪ O := fun hmem => hxnot hmem
    refine ⟨hC₀K ⟨x, hxC₀, rfl⟩, ?_⟩
    intro hmem
    rcases hmem with hKn | hFmem
    · exact hnot (Or.inl (CompactExhaustion.subset_interior_succ K n hKn))
    · exact hnot (Or.inr (hFO hFmem))
  obtain ⟨B, hBcompact, hCintB, hBW⟩ := exists_compact_between hCcompact hWopen hCW
  refine ⟨interior B, B, isOpen_interior, hBcompact, hCintB, interior_subset, ?_, ?_, ?_⟩
  · intro x hx
    exact (hBW hx).1
  · rintro y ⟨x, hx, rfl⟩
    exact (hBW hx).2
  · -- coverage of everything the previous stages did not already attach
    rintro y ⟨⟨x, hxC₀, rfl⟩, hyH⟩
    by_cases h1 : χ x ∈ interior (K (n + 1))
    · exact Or.inl (hcore ⟨interior_subset h1, hyH⟩)
    · by_cases h2 : χ x ∈ O
      · obtain ⟨i, hy⟩ := Set.mem_iUnion.mp h2
        obtain ⟨z, hz, hzχ⟩ := hy
        have hz1 : z ∈ Metric.closedBall (0 : Euclidean4) 1 := by
          rw [Metric.mem_ball, dist_zero_right] at hz
          rw [Metric.mem_closedBall, dist_zero_right]
          have := hβ1 i
          linarith
        have hzρ : z ∉ Metric.ball (0 : Euclidean4) (ρ i) := by
          intro hzb
          exact hyH (Set.mem_iUnion.mpr ⟨i, ⟨z, hzb, hzχ⟩⟩)
        exact Or.inl (hshell i ⟨z, ⟨hz1, hzρ⟩, hzχ⟩)
      · refine Or.inr ⟨x, ?_, rfl⟩
        exact ⟨hxC₀, fun h => h.elim h1 h2⟩

#print axioms DS058OriginalAnnularBuffer.exists_original_annular_buffer

end DS058OriginalAnnularBuffer
