import H345LeavesR4

/-! Dependency assembly for the same conditional H9 endpoint. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContDiff Manifold
namespace Poincare4D.H345.R4

open OriginalCountableMorseDecomposition Section10Skeleton TopChainTerminal
open H1.Handle.H1F H2F H3X H7S
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- An H1-produced anchor and one H2/H345 choice on the same anchor. -/
theorem anchoredH56_of_leaves_R4 (seed : OriginalRealization U) (labels : Diagram106Labels)
    (K : H3Family seed labels) (h1 : H1LeavesR22 seed) (h2 : H2LeavesR2 seed labels)
    (h345 : H345LeafContractR4 seed labels K) :
    ∃ O : AnchoredOutput seed, ∃ C : H2Read O labels, H345LeavesR4 C K := by
  obtain ⟨O⟩ := h1Target_of_namedLeavesR22 seed h1
  exact ⟨O, h345 O (h2 O)⟩

def H3Policy (labels : Diagram106Labels) :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace Euclidean4 X]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ X] {V : Opens X}
    (seed : OriginalRealization V), H3Family seed labels

def acceptedH3Policy (labels : Diagram106Labels) : H3Policy labels :=
  fun seed I T => acceptedH3LeafTypes I T

def OwnH345LeavesR4 {labels : Diagram106Labels} (K : H3Policy labels) : Prop :=
  OnOwnRealizations fun seed => H345LeafContractR4 seed labels (K seed)

def OwnH67LeavesR4 {labels : Diagram106Labels} (K : H3Policy labels) : Prop :=
  OnOwnRealizations fun seed => H67LeafContractR4 seed labels (K seed)

end Poincare4D.H345.R4

namespace Poincare4D.H345
open R4 OriginalCountableMorseDecomposition Section10Skeleton TopChainTerminal
open H1.Handle.H1F H2F H7S

universe u

theorem poincare_of_all_named_leaves_R4 (LabelsAdmissible : Diagram106Labels → Prop)
    (labels : Diagram106Labels) (_labels : LabelsAdmissible labels)
    (K : H3Policy labels) (h1 : OwnH1LeavesR22) (h2 : OwnH2LeavesR2 labels)
    (h345 : OwnH345LeavesR4 K) (h67 : OwnH67LeavesR4 K) : H9Target.{u} := by
  have h7 : OwnAnchoredH7 := by
    intro N _ _ _ hN p atlas smooth U seed
    obtain ⟨O, C, I⟩ := anchoredH56_of_leaves_R4 seed labels (K seed)
      (h1 N hN p atlas smooth U seed) (h2 N hN p atlas smooth U seed)
      (h345 N hN p atlas smooth U seed)
    obtain ⟨_C, J, hJ⟩ := h67 N hN p atlas smooth U seed O ⟨C, I⟩
    exact H7S.R3.h7Target_of_sourceLeaves hJ
  intro M _ _ _ hm
  exact terminal_of_ownProduct (ownProduct_of_blockCharts (ownBlockCharts_of_ownH7 h7)) M hm

end Poincare4D.H345
