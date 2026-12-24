import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_14_GraftWithExtra4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03B1_DualCoreRooms4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Canonical indexing of all replacement stages by positive handles

The dual-outlet involution indexes each negative Stage-5 outlet exactly
once. The rebuilt subtree support admits a direct Stage-3/4/5/6
decomposition, so the local chart equations can be propagated globally.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core
open Set Function Topology
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

abbrev CdxS1PosHandle {T : Tower} (dec : SixLevelTowerDecomp T) :=
  Σ i : dec.r₁.Outlet, {o : (dec.r₂ i).Outlet // dec.isPlus2 o = true}

abbrev CdxS1NegHandle {T : Tower} (dec : SixLevelTowerDecomp T) :=
  Σ i : dec.r₁.Outlet, {o : (dec.r₂ i).Outlet // dec.isPlus2 o = false}

abbrev CdxS1Stage5Tail {T : Tower} (dec : SixLevelTowerDecomp T)
    (i : dec.r₁.Outlet) (o : (dec.r₂ i).Outlet) :=
  Σ (i₃ : (dec.r₃ i o).Outlet) (i₄ : (dec.r₄ i o i₃).Outlet),
    (dec.r₅ i o i₃ i₄).Outlet

def cdxS1_plusMinusOutletEquiv {T : Tower} (dec : SixLevelTowerDecomp T)
    (i : dec.r₁.Outlet) :
    {o : (dec.r₂ i).Outlet // dec.isPlus2 o = true} ≃
      {o : (dec.r₂ i).Outlet // dec.isPlus2 o = false} where
  toFun o := ⟨p1bStep3_dualStage2Outlet dec o.1, by
    have h := o.2
    dsimp only [SixLevelTowerDecomp.isPlus2,p1bStep3_dualStage2Outlet,p1bStep3_swapFactor] at h ⊢
    cases he : o.1.1.2 <;> simp [he] at h ⊢⟩
  invFun o := ⟨p1bStep3_dualStage2Outlet dec o.1, by
    have h := o.2
    dsimp only [SixLevelTowerDecomp.isPlus2,p1bStep3_dualStage2Outlet,p1bStep3_swapFactor] at h ⊢
    cases he : o.1.1.2 <;> simp [he] at h ⊢⟩
  left_inv o := Subtype.ext (p1bStep3_uniDual_dualStage2Outlet_invol dec o.1)
  right_inv o := Subtype.ext (p1bStep3_uniDual_dualStage2Outlet_invol dec o.1)

def cdxS1_plusMinusHandleEquiv {T : Tower} (dec : SixLevelTowerDecomp T) :
    CdxS1PosHandle dec ≃ CdxS1NegHandle dec :=
  Equiv.sigmaCongrRight (cdxS1_plusMinusOutletEquiv dec)

def cdxS1_negStage5TailEquiv {T : Tower} (dec : SixLevelTowerDecomp T) :
    (Σ h : CdxS1NegHandle dec, CdxS1Stage5Tail dec h.1 h.2.1) ≃
      {j : dec.Stage5Idx // dec.isPlus5 j = false} where
  toFun q := ⟨⟨q.1.1,q.1.2.1,q.2.1,q.2.2.1,q.2.2.2⟩,q.1.2.2⟩
  invFun j := ⟨⟨j.1.1,⟨j.1.2.1,j.2⟩⟩,j.1.2.2⟩
  left_inv := by rintro ⟨⟨i,o⟩,q⟩; rfl
  right_inv := by rintro ⟨⟨i,o,q⟩,hq⟩; rfl

def cdxS1_posHandleStage5Equiv {T : Tower} (dec : SixLevelTowerDecomp T) :
    (Σ h : CdxS1PosHandle dec,
      CdxS1Stage5Tail dec h.1 (p1bStep3_dualStage2Outlet dec h.2.1)) ≃
      {j : dec.Stage5Idx // dec.isPlus5 j = false} :=
  (Equiv.sigmaCongr (cdxS1_plusMinusHandleEquiv dec) (fun _ => Equiv.refl _)).trans
    (cdxS1_negStage5TailEquiv dec)

theorem cdxS1_posHandleStage5Equiv_apply {T : Tower} (dec : SixLevelTowerDecomp T)
    (h : CdxS1PosHandle dec)
    (q : CdxS1Stage5Tail dec h.1 (p1bStep3_dualStage2Outlet dec h.2.1)) :
    (cdxS1_posHandleStage5Equiv dec ⟨h,q⟩).1 =
      ⟨h.1,p1bStep3_dualStage2Outlet dec h.2.1,q.1,q.2.1,q.2.2⟩ := rfl

def cdxS1_h2Body5 {T : Tower} (dec : SixLevelTowerDecomp T)
    (i : dec.r₁.Outlet) (o : (dec.r₂ i).Outlet) : Set complexTwoSpace :=
  (dec.r₃ i o).support ∪ (⋃ a, (dec.r₄ i o a).support) ∪
    (⋃ a, ⋃ b, (dec.r₅ i o a b).support)

theorem cdxS1_h2Body5_sub_body5 {T : Tower} (dec : SixLevelTowerDecomp T)
    (i : dec.r₁.Outlet) (o : (dec.r₂ i).Outlet) :
    cdxS1_h2Body5 dec i o ⊆ dec.body5Support := by
  rintro x ((h3 | h4) | h5)
  · exact Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i,o,h3⟩)))
  · obtain ⟨a,ha⟩ := mem_iUnion.mp h4
    exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i,o,mem_iUnion.mpr ⟨a,ha⟩⟩))
  · obtain ⟨a,b,hb⟩ := mem_iUnion₂.mp h5
    exact Or.inr (mem_iUnion₂.mpr ⟨i,o,mem_iUnion₂.mpr ⟨a,b,hb⟩⟩)

theorem cdxS1_rebuilt_h2_support {T : Tower} (dec : SixLevelTowerDecomp T)
    (r₆' : dec.Stage5Idx → TowerStage .partiallyCapped)
    (i : dec.r₁.Outlet) (o : (dec.r₂ i).Outlet) :
    ((p1bStep3_rebuiltDecomp dec r₆').h₂ i o).support =
      cdxS1_h2Body5 dec i o ∪ ⋃ q : CdxS1Stage5Tail dec i o,
        (r₆' ⟨i,o,q.1,q.2.1,q.2.2⟩).support := by
  change (Tower.attach (dec.r₃ i o) _).support = _
  simp only [Tower.support,Tower.singleStage_W,cdxS1_h2Body5]
  ext x
  simp only [mem_union,mem_iUnion]
  constructor
  · rintro (hx | ⟨a, hx | ⟨b, hx | ⟨c,hx⟩⟩⟩)
    · exact Or.inl (Or.inl (Or.inl hx))
    · exact Or.inl (Or.inl (Or.inr ⟨a,hx⟩))
    · exact Or.inl (Or.inr ⟨a,b,hx⟩)
    · exact Or.inr ⟨⟨a,b,c⟩,hx⟩
  · rintro (((hx | ⟨a,hx⟩) | ⟨a,b,hx⟩) | ⟨⟨a,b,c⟩,hx⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨a,Or.inl hx⟩
    · exact Or.inr ⟨a,Or.inr ⟨b,Or.inl hx⟩⟩
    · exact Or.inr ⟨a,Or.inr ⟨b,Or.inr ⟨c,hx⟩⟩⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS1_posHandleStage5Equiv
#print axioms Poincare4DModern.Core.cdxS1_posHandleStage5Equiv_apply
#print axioms Poincare4DModern.Core.cdxS1_h2Body5_sub_body5
#print axioms Poincare4DModern.Core.cdxS1_rebuilt_h2_support
