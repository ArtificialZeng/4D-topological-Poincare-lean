import B2CStandaloneTransferR3b
import B2CDualBandR3

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {Z : RelTriad U} {D : BoundaryData Z}

def reverseInputR3b (A : AdmissibleInputR3 D) : AdmissibleInputR3 (reversedBoundaryData D) :=
  (reversedAdmissibleInputR3 A.toPredecessor).toStandalone

variable [T2Space P] {A : AdmissibleInputR3 D}

theorem state_index_le_fiveR3b (S : MorseState D) {x : W U} (hx : x ∈ Crit S) :
    Index S x ≤ 5 := by
  have hi := ActualMorseIndexReversal.morseIndex_neg_add_finrank (S.nondegenerate x hx.1 hx.2)
  have he : morseIndex nativeModel (fun y => -S.f y) x + Index S x = 5 := by
    simpa [nativeModel, Euclidean4, Module.finrank_prod] using hi
  omega

private theorem changes_symm {S T : MorseState D} (h : Changes S T) : Changes T S := by
  obtain ⟨K,hK,hf,hV⟩ := h
  exact ⟨K,hK,fun _ hx => (hf hx).symm,fun x hx => (hV x hx).symm⟩

theorem ordered_reversedR3b {S : MorseState D} (h : Ordered S) :
    Ordered (reversedMorseState S) := by
  intro p hp q hq hlt
  rw [crit_reversedMorseState] at hp hq
  rw [index_reversedMorseState S p hp,index_reversedMorseState S q hq] at hlt
  have hi : Index S q < Index S p := by omega
  change 1 - S.f p < 1 - S.f q
  linarith [h q hq p hp hi]

/-- The same ordering statement transports to the actual reflected collar,
so the dual pipeline needs no independent ordering producer. -/
theorem b2s2R3b_reversed (order : B2S2R3b A) : B2S2R3b (reverseInputR3b A) := by
  intro R
  let S : AdmissibleState A := unreversedAdmissibleStateR3 (A := A.toPredecessor) R
  obtain ⟨T,hST,hO,hC,hI⟩ := order S
  let T' : AdmissibleState (reverseInputR3b A) := reversedAdmissibleStateR3 (A := A.toPredecessor) T
  have he : Changes T'.val R.val := (changes_unreversedMorseState_iff T.val R.val).mpr (changes_symm hST)
  have hc : Crit T'.val = Crit R.val :=
    (crit_reversedMorseState T.val).trans (hC.trans (crit_unreversedMorseState R.val))
  refine ⟨T',changes_symm he,ordered_reversedR3b hO,hc,?_⟩
  intro x hx
  have hxT : x ∈ Crit T.val := crit_reversedMorseState T.val ▸ hx
  have hxR : x ∈ Crit R.val := hc ▸ hx
  change Index (reversedMorseState T.val) x = Index R.val x
  rw [index_reversedMorseState T.val x hxT,hI x hxT]
  change 5 - Index (unreversedMorseState R.val) x = Index R.val x
  rw [index_unreversedMorseState R.val x hxR]
  have hle := state_index_le_fiveR3b R.val hxR
  omega

end Poincare4D.B2S.StandaloneR3b
