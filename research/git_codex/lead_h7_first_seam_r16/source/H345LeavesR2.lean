import H345Leaves
import H345H6R2

/-! Master frame R2. The H1 and H2 contracts retain the accepted anchor and
layout checks. The middle and exchange witnesses use the corrected request. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap
namespace Poincare4D.H345

open OriginalCountableMorseDecomposition Section10Skeleton
open H1 H1.Handle.H1F H2F H2R5 H2R5Port H3 H7S
open TopChainTerminal
universe u

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U} {labels : Diagram106Labels} {O : AnchoredOutput seed}

structure H345CertificateR2 (C : H2Read O labels) where
  joint : JointDraft C.blueprint
  checked : JointGeometricChecks joint
  compare : CharacteristicCompareLeaf joint (C.checkedJoint joint checked)
  h3 : PackageR4 C.blueprint (jointOfChecks joint (C.checkedJoint joint checked))
  casson : R2.CassonExtensionLeaf h3.toR3
  h4 : R2.H4Read h3.toR3
  h5 : R2.H5Read h3.toR3 h4

variable {C : H2Read O labels}

def H345CertificateR2.live (I : H345CertificateR2 C) : R2.Action I.h3.toR3 I.h4 :=
  ⟨I.h5, I.casson, (jointOfChecks I.joint (C.checkedJoint I.joint I.checked)).cellular⟩

theorem H345CertificateR2.h3Hypotheses (I : H345CertificateR2 C) : H3.Hypotheses C.blueprint :=
  ⟨C.c3, frame_morseProvenanceR2 C.frame C.checked, I.checked.middle,
    frame_slabConventionR2 C.frame C.checked⟩

def H345LeavesR2 (C : H2Read O labels) : Prop := Nonempty (H345CertificateR2 C)

/-- On one explicit witness of H2, H345, and its live exchange. -/
def H67AtR2 (I : H345CertificateR2 C) : Prop := H67Leaves I.live.source

def H345LeafContractR2 (seed : OriginalRealization U) (labels : Diagram106Labels) : Prop :=
  ∀ O : AnchoredOutput seed, H2LeavesAtR2 O labels →
    ∃ C : H2Read O labels, H345LeavesR2 C

/-- Select a witness of the middle with the live H67 evidence on that same
witness. This permits a joint selection when several layouts pass H2. -/
def H67LeafContractR2 (seed : OriginalRealization U) (labels : Diagram106Labels) : Prop :=
  ∀ O : AnchoredOutput seed, (∃ C : H2Read O labels, H345LeavesR2 C) →
    ∃ (C : H2Read O labels) (I : H345CertificateR2 C), H67AtR2 I

theorem anchoredH56_of_leaves_R2 (seed : OriginalRealization U) (labels : Diagram106Labels)
    (h1 : H1LeavesR22 seed) (h2 : H2LeavesR2 seed labels) (h3 : H345LeafContractR2 seed labels) :
    ∃ O : AnchoredOutput seed, ∃ C : H2Read O labels, H345LeavesR2 C := by
  obtain ⟨O⟩ := h1Target_of_namedLeavesR22 seed h1
  exact ⟨O, h3 O (h2 O)⟩

def OwnH345LeavesR2 (labels : Diagram106Labels) : Prop :=
  OnOwnRealizations fun seed => H345LeafContractR2 seed labels

def OwnH67LeavesR2 (labels : Diagram106Labels) : Prop :=
  OnOwnRealizations fun seed => H67LeafContractR2 seed labels

theorem poincare_of_all_named_leaves_R2 (labels : Diagram106Labels)
    (h1 : OwnH1LeavesR22) (h2 : OwnH2LeavesR2 labels) (h345 : OwnH345LeavesR2 labels)
    (h67 : OwnH67LeavesR2 labels) : H9Target.{u} := by
  have h7 : OwnAnchoredH7 := by
    intro N _ _ _ hN p atlas smooth U seed
    obtain ⟨O, C, I⟩ := anchoredH56_of_leaves_R2 seed labels
      (h1 N hN p atlas smooth U seed) (h2 N hN p atlas smooth U seed) (h345 N hN p atlas smooth U seed)
    obtain ⟨_C, J, hJ⟩ := h67 N hN p atlas smooth U seed O ⟨C, I⟩
    exact R2.h7Target_of_liveLeaves J.live hJ
  intro M _ _ _ hm
  exact terminal_of_ownProduct (ownProduct_of_blockCharts (ownBlockCharts_of_ownH7 h7)) M hm

end Poincare4D.H345
