import H345SelectedR4
import H345H6R4
import H345CompatibleR4

/-! The anchored H3–H5 and H6–H7 contracts share a selected physical package.
The H3 phase family can strengthen the input types while retaining their reads. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContDiff Manifold
namespace Poincare4D.H345.R4

open OriginalCountableMorseDecomposition Section10Skeleton
open H1.Handle.H1F H2F H2R5 H2R5PortBridge H3 H3X H7S
open Poincare4D.H345.R2 (H4Read CassonExtensionLeaf)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U} {labels : Diagram106Labels} {O : AnchoredOutput seed}

structure H345CertificateR4 (C : H2Read O labels) (K : H3Family seed labels) where
  joint : R3.ExportDraft C.blueprint
  checked : ExportChecks (C := C) joint
  middle : RawMiddle C.blueprint.core
  selected : SelectedPhases (exportInput C joint checked) middle
    (K (exportInput C joint checked) middle)
  casson : CassonExtensionLeaf ((selected.toAccepted (exportInput C joint checked) middle).toR3
    (exportInput C joint checked) middle)
  h4 : H4Read ((selected.toAccepted (exportInput C joint checked) middle).toR3
    (exportInput C joint checked) middle)
  phaseReads : H4BoundaryPhaseReads h4
  framing : H4WhitneyFramingLeaf phaseReads
  motion : H5GeometryLeaf phaseReads

variable {C : H2Read O labels} {K : H3Family seed labels}

def H345CertificateR4.toAccepted (I : H345CertificateR4 C K) :
    PackageAtR5 (exportInput C I.joint I.checked) I.middle :=
  I.selected.toAccepted (exportInput C I.joint I.checked) I.middle

def H345CertificateR4.h3 (I : H345CertificateR4 C K) : PackageR3 C.blueprint I.joint.flow :=
  I.toAccepted.toR3 (exportInput C I.joint I.checked) I.middle

theorem H345CertificateR4.h3_middle (I : H345CertificateR4 C K) : I.h3.T = I.middle := rfl

def H345CertificateR4.compatibleH5 (I : H345CertificateR4 C K) : CompatibleH5 I.phaseReads :=
  (I.motion (phaseExtensions_of_framing I.framing)).some

def H345CertificateR4.h5 (I : H345CertificateR4 C K) : H5Read I.h3 I.h4 :=
  I.compatibleH5.h5.read

def H345CertificateR4.live (I : H345CertificateR4 C K) : Action I.h3 I.h4 :=
  ⟨I.h5, I.casson, (exportInput C I.joint I.checked).cellular⟩

theorem H345CertificateR4.h3Hypotheses (I : H345CertificateR4 C K) : H3.Hypotheses C.blueprint :=
  ⟨C.c3, frame_morseProvenanceR2 C.frame C.checked, I.checked.middle,
    frame_slabConventionR2 C.frame C.checked⟩

def H345LeavesR4 (C : H2Read O labels) (K : H3Family seed labels) : Prop :=
  Nonempty (H345CertificateR4 C K)

def H67AtR4 (I : H345CertificateR4 C K) : Prop := H7S.R3.H67Leaves I.live.source

def H345LeafContractR4 (seed : OriginalRealization U) (labels : Diagram106Labels)
    (K : H3Family seed labels) : Prop :=
  ∀ O : AnchoredOutput seed, H2LeavesAtR2 O labels →
    ∃ C : H2Read O labels, H345LeavesR4 C K

/-- The H67 producer can choose a witness of H345 with the corresponding
live exchange, always within the same anchored output. -/
def H67LeafContractR4 (seed : OriginalRealization U) (labels : Diagram106Labels)
    (K : H3Family seed labels) : Prop :=
  ∀ O : AnchoredOutput seed, (∃ C : H2Read O labels, H345LeavesR4 C K) →
    ∃ (C : H2Read O labels) (I : H345CertificateR4 C K), H67AtR4 I

end Poincare4D.H345.R4
