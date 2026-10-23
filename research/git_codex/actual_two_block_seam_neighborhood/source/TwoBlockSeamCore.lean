import TwoBlockSeamTarget
import ParentPortCollarCore
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTwoBlockSeamNeighborhood
open Set Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold.Attachment
open ActualTwoBlockRelativeCollapse ActualCorrectedChildCollar ActualParentPortCollar
open CoreFramedTubeBridge GlobalSelfPlumbing
variable {n m : ℕ} (sign : Fin n → Bool) (childSign : Fin m → Bool) (k : Fin n)

abbrev childInclusion := adjunctionCell (FiniteCorrectedOuterMark.correctedMark childSign)
  (explicitAttachMap sign (fun _=>m) k)
abbrev parentInclusion := adjunctionLower (i:=FiniteCorrectedOuterMark.correctedMark childSign)
  (explicitAttachMap sign (fun _=>m) k)

theorem childEmbedding : IsClosedEmbedding (childInclusion sign childSign k) :=
  isClosedEmbedding_adjunctionCell _ _
    (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark childSign).injective
    (isClosedEmbedding_explicitAttachMap sign (fun _=>m) k).injective
    (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark childSign).continuous
    (explicitAttachMap sign (fun _=>m) k).continuous

theorem parentEmbedding : IsClosedEmbedding (parentInclusion sign childSign k) :=
  isClosedEmbedding_adjunctionLower _ _
    (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark childSign).injective
    (isClosedEmbedding_explicitAttachMap sign (fun _=>m) k).injective
    (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark childSign).continuous
    (explicitAttachMap sign (fun _=>m) k).continuous

instance twoBlockT2 : T2Space (TwoBlock sign childSign k) :=
  adjunction_t2Space _ _
    (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark childSign).injective
    (isClosedEmbedding_explicitAttachMap sign (fun _=>m) k).injective
    (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark childSign).continuous
    (explicitAttachMap sign (fun _=>m) k).continuous

def childHomeo : FiniteKinkPlumbing.Space childSign ≃ₜ range (childInclusion sign childSign k) :=
  (childEmbedding sign childSign k).isEmbedding.toHomeomorph

def parentHomeo : FiniteKinkPlumbing.Space sign ≃ₜ range (parentInclusion sign childSign k) :=
  (parentEmbedding sign childSign k).isEmbedding.toHomeomorph

def childLeg : C(FiniteKinkPorts.OuterTorus m × I,range (childInclusion sign childSign k)) :=
  (⟨childHomeo sign childSign k,(childHomeo sign childSign k).continuous⟩ : C(_, _)).comp (correctedCollar childSign)
def parentLeg : C(FiniteKinkPorts.OuterTorus m × I,range (parentInclusion sign childSign k)) :=
  (⟨parentHomeo sign childSign k,(parentHomeo sign childSign k).continuous⟩ : C(_, _)).comp (parentCollar sign m k)

theorem legs_zero (a : FiniteKinkPorts.OuterTorus m) :
    (childLeg sign childSign k (a,0):TwoBlock sign childSign k)=
    (parentLeg sign childSign k (a,0):TwoBlock sign childSign k) := by
  change childInclusion sign childSign k (correctedCollar childSign (a,0)) =
    parentInclusion sign childSign k (parentCollar sign m k (a,0))
  rw [correctedCollar_zero,parentCollar_zero]
  exact adjunction_coherence _ _ a

theorem childLeg_injective : Injective (childLeg sign childSign k) :=
  (childHomeo sign childSign k).injective.comp (isClosedEmbedding_correctedCollar childSign).injective

theorem parentLeg_injective : Injective (parentLeg sign childSign k) :=
  (parentHomeo sign childSign k).injective.comp (isClosedEmbedding_parentCollar sign m k).injective

theorem child_cross (p : FiniteKinkPorts.OuterTorus m × I) :
    (childLeg sign childSign k p:TwoBlock sign childSign k) ∈ range (parentInclusion sign childSign k) ↔ p.2=0 := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨a,ha,_⟩ := (adjunctionCell_eq_lower_iff _ _
      (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark childSign).injective _ _).mp hx.symm
    exact (correctedCollar_in_mark_iff childSign p).mp ⟨a,ha⟩
  · intro ht
    obtain ⟨a,t⟩ := p
    dsimp at ht
    subst t
    refine ⟨explicitAttachMap sign (fun _=>m) k a,?_⟩
    change parentInclusion sign childSign k _ = childInclusion sign childSign k (correctedCollar childSign (a,0))
    rw [correctedCollar_zero]
    exact (adjunction_coherence _ _ a).symm

theorem parent_cross (p : FiniteKinkPorts.OuterTorus m × I) :
    (parentLeg sign childSign k p:TwoBlock sign childSign k) ∈ range (childInclusion sign childSign k) ↔ p.2=0 := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨a,_,ha⟩ := (adjunctionCell_eq_lower_iff _ _
      (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark childSign).injective _ _).mp hx
    have he : parentCollar sign m k (a,0)=parentCollar sign m k p := by
      rw [parentCollar_zero]; exact ha
    exact (congrArg Prod.snd ((isClosedEmbedding_parentCollar sign m k).injective he)).symm
  · intro ht
    obtain ⟨a,t⟩ := p
    dsimp at ht
    subst t
    exact ⟨FiniteCorrectedOuterMark.correctedMark childSign a,by
      rw [← correctedCollar_zero childSign a]
      exact legs_zero sign childSign k a⟩

def seamMap : C(SeamDomain m,TwoBlock sign childSign k) :=
  TwoSidedCollarGlue.glue (childLeg sign childSign k) (parentLeg sign childSign k)
    (legs_zero sign childSign k)

theorem isClosedEmbedding_seamMap : IsClosedEmbedding (seamMap sign childSign k) :=
  TwoSidedCollarGlue.isClosedEmbedding_glue _ _ _
    (childLeg_injective sign childSign k) (parentLeg_injective sign childSign k)
    (parent_cross sign childSign k)

#print axioms isClosedEmbedding_seamMap
end Poincare4D.ActualTwoBlockSeamNeighborhood
