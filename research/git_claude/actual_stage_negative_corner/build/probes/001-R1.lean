import StageNegativeCornerTarget
import StageOffSeam
import ActualKinkyCornerCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageNegativeCornerProof
open Set Metric Topology Function GlobalSelfPlumbing DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageRetainedBoundary CoreFramedTubeBridge
open ActualFiniteStageOffSeam

/-- Closure transported through an embedding restricted over an OPEN subset of its range. -/
theorem mem_closure_iff_of_open_patch {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {E : X → Y}
    (hE : IsEmbedding E) {U : Set Y} (hU : IsOpen U) (hsub : U ⊆ range E) {S : Set Y} {A : Set X}
    (hSA : ∀ x, E x ∈ U → (E x ∈ S ↔ x ∈ A)) {x₀ : X} (hx₀ : E x₀ ∈ U) :
    E x₀ ∈ closure S ↔ x₀ ∈ closure A := by
  constructor
  · intro h
    rw [mem_closure_iff]
    intro W hW hxW
    obtain ⟨W',hW',rfl⟩ := hE.isInducing.isOpen_iff.mp hW
    obtain ⟨y,⟨hyW,hyU⟩,hyS⟩ := mem_closure_iff.mp h (W' ∩ U) (hW'.inter hU) ⟨hxW,hx₀⟩
    obtain ⟨x,rfl⟩ := hsub hyU
    exact ⟨x,hyW,(hSA x hyU).mp hyS⟩
  · intro h
    rw [mem_closure_iff]
    intro V hV hxV
    obtain ⟨x,⟨hxV',hxU⟩,hxA⟩ := mem_closure_iff.mp h (E ⁻¹' (V ∩ U))
      ((hV.inter hU).preimage hE.continuous) ⟨hxV,hx₀⟩
    exact ⟨E x,hxV',(hSA x hxU).mpr hxA⟩

variable (T : LevelTree) (N : ℕ)

/-- **The whole root face is off every seam**: no other original block meets the root block's corrected mark,
because an explicit outgoing port never equals a corrected point. -/
theorem rootMark_mem_offSeamSet (v : Vertex T 0) (a : FiniteKinkPorts.OuterTorus (T.kinkCount 0 v)) :
    stageBlock T N 0 (Nat.zero_le N) v (FiniteCorrectedOuterMark.correctedMark (T.sign 0 v) a) ∈
      offSeamSet T N 0 v := by
  intro hx
  obtain ⟨e,he⟩ := mem_iUnion.mp hx
  rcases e with ⟨e,heN⟩
  obtain ⟨w,hne,q,hq⟩ := mem_iUnion.mp he
  change stageBlock T N e (Nat.le_of_lt_succ heN) w q =
    stageBlock T N 0 (Nat.zero_le N) v (FiniteCorrectedOuterMark.correctedMark (T.sign 0 v) a) at hq
  rcases Nat.lt_or_ge e 2 with h2|h2
  · interval_cases e
    · have hwv := same_level T N hq
      subst hwv
      exact hne rfl
    · have hw := adjacent_level T N hq.symm
      subst hw
      have hn := nodeBlock_eq_of_stage T N hq.symm
      obtain ⟨b,hb,-⟩ := (InfiniteCorrected.adjacent_block_equal_iff T 0 w _ q).mp hn
      exact explicit_ne_corrected _ _ _ b a hb.symm
  · exact far_levels T N (by dsimp only; omega) _ q hq.symm

end Poincare4D.ActualStageNegativeCornerProof
