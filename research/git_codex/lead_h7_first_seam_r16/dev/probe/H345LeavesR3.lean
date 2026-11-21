import H345JointR3
import H345H6R2
import H7SFrameR3

/-! Master frame R3. The master certificate has no COMPARE payload. The
exchange is read in the unchanged H2 physical parity. -/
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

structure H345CertificateR3 (C : H2Read O labels) where
  joint : R3.ExportDraft C.blueprint
  checked : R3.ExportChecks joint
  h3 : PackageR3 C.blueprint joint.flow
  casson : R2.CassonExtensionLeaf h3
  h4 : R2.H4Read h3
  h5 : R2.H5Read h3 h4

variable {C : H2Read O labels}

def H345CertificateR3.live (I : H345CertificateR3 C) : R2.Action I.h3 I.h4 :=
  ⟨I.h5, I.casson, R3.checkedCellular C I.joint I.checked⟩

theorem H345CertificateR3.h3Hypotheses (I : H345CertificateR3 C) : H3.Hypotheses C.blueprint :=
  ⟨C.c3, frame_morseProvenanceR2 C.frame C.checked, I.checked.middle,
    frame_slabConventionR2 C.frame C.checked⟩

def H345LeavesR3 (C : H2Read O labels) : Prop := Nonempty (H345CertificateR3 C)

/-- On one explicit witness of H2, H345, and its live exchange. -/
def H67AtR3 (I : H345CertificateR3 C) : Prop := H7S.R3.H67Leaves I.live.source

def H345LeafContractR3 (seed : OriginalRealization U) (labels : Diagram106Labels) : Prop :=
  ∀ O : AnchoredOutput seed, H2LeavesAtR2 O labels →
    ∃ C : H2Read O labels, H345LeavesR3 C

/-- Select a witness of the middle with the live H67 evidence on that same
witness. This permits a joint selection when several layouts pass H2. -/
def H67LeafContractR3 (seed : OriginalRealization U) (labels : Diagram106Labels) : Prop :=
  ∀ O : AnchoredOutput seed, (∃ C : H2Read O labels, H345LeavesR3 C) →
    ∃ (C : H2Read O labels) (I : H345CertificateR3 C), H67AtR3 I

theorem anchoredH56_of_leaves_R3 (seed : OriginalRealization U) (labels : Diagram106Labels)
    (h1 : H1LeavesR22 seed) (h2 : H2LeavesR2 seed labels) (h3 : H345LeafContractR3 seed labels) :
    ∃ O : AnchoredOutput seed, ∃ C : H2Read O labels, H345LeavesR3 C := by
  obtain ⟨O⟩ := h1Target_of_namedLeavesR22 seed h1
  exact ⟨O, h3 O (h2 O)⟩

def OwnH345LeavesR3 (labels : Diagram106Labels) : Prop :=
  OnOwnRealizations fun seed => H345LeafContractR3 seed labels

def OwnH67LeavesR3 (labels : Diagram106Labels) : Prop :=
  OnOwnRealizations fun seed => H67LeafContractR3 seed labels

/-- `LabelsAdmissible` is the H2 R3 interface parameter. Its unfolding is
owned by H2; the unfinished H2 module is not a dependency of this theorem. -/
theorem poincare_of_all_named_leaves_R3 (LabelsAdmissible : Diagram106Labels → Prop)
    (labels : Diagram106Labels) (_labels : LabelsAdmissible labels)
    (h1 : OwnH1LeavesR22) (h2 : OwnH2LeavesR2 labels) (h345 : OwnH345LeavesR3 labels)
    (h67 : OwnH67LeavesR3 labels) : H9Target.{u} := by
  have h7 : OwnAnchoredH7 := by
    intro N _ _ _ hN p atlas smooth U seed
    obtain ⟨O, C, I⟩ := anchoredH56_of_leaves_R3 seed labels
      (h1 N hN p atlas smooth U seed) (h2 N hN p atlas smooth U seed) (h345 N hN p atlas smooth U seed)
    obtain ⟨_C, J, hJ⟩ := h67 N hN p atlas smooth U seed O ⟨C, I⟩
    exact H7S.R3.h7Target_of_sourceLeaves hJ
  intro M _ _ _ hm
  exact terminal_of_ownProduct (ownProduct_of_blockCharts (ownBlockCharts_of_ownH7 h7)) M hm

end Poincare4D.H345
