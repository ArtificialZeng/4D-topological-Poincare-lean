import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_20_KeptBodyClear4D
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core

open Set Function
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private cdxS1_plus_h2_keep from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_02_GraftAndRetag4D

variable {T : Tower}

/-- Model part of the base-rest carrier, without its external collar
and auxiliary L. The two distinguished Stage-2 branches are excluded
except that every child of the positive Stage-3 root remains present. -/
def cdxUltra3A_baseRestModel (dec : SixLevelTowerDecomp T)
    (i : dec.r₁.Outlet) (o : (dec.r₂ i).Outlet) : Set complexTwoSpace :=
  dec.r₁.support ∪
    (⋃ (a : dec.r₁.Outlet) (_ : a ≠ i), (dec.h₁ a).support) ∪
    (⋃ (b : (dec.r₂ i).Outlet) (_ : b ≠ o ∧ b ≠ p1bStep3_dualStage2Outlet dec o),
      (dec.h₂ i b).support) ∪
    (⋃ a : (dec.r₃ i o).Outlet, (dec.h₃ i o a).support)

def cdxUltra3A_keepBodyModel (dec : SixLevelTowerDecomp T) : Set complexTwoSpace :=
  dec.body5Support ∪ ⋃ j : {j : dec.Stage5Idx // dec.isPlus5 j = true}, (dec.stage6 j.1).support

private theorem ultra75_h2_sub (dec : SixLevelTowerDecomp T) (j : dec.Stage5Idx) :
    (dec.stage6 j).support ⊆ (dec.h₂ j.1 j.2.1).support := by
  rcases j with ⟨i,o,a,b,c⟩
  exact ((congrArg Tower.support (dec.eq₆ i o a b c) ▸ Tower.stage _).trans
    (congrArg Tower.support (dec.eq₅ i o a b) ▸ Tower.child_subset _ c)).trans
    ((congrArg Tower.support (dec.eq₄ i o a) ▸ Tower.child_subset _ b).trans
      (congrArg Tower.support (dec.eq₃ i o) ▸ Tower.child_subset _ a))

private theorem ultra75_germ_bdy (dec : SixLevelTowerDecomp T)
    (j : dec.Stage5Idx) :
    (dec.stage5OutletCircle j).support ⊆ cdxS1_h2Body5 dec j.1 j.2.1 := by
  rcases j with ⟨i,o,a,b,c⟩
  exact fun _ hx => Or.inr (mem_iUnion₂.mpr ⟨a,b,(dec.r₅ i o a b).nostrict ((dec.r₅ i o a b).tips c hx)⟩)

/-- Per-branch classification: every rebuilt support point is genuinely
retained from the same old branch, or lies in a new negative Stage-6
interior in exactly that same branch. The seam is retained, not treated
as an arbitrary foreign room point. -/
theorem cdxUltra3A_rebuilt_h2_source_cases
    (dec : SixLevelTowerDecomp T)
    (new : {j : dec.Stage5Idx // dec.isPlus5 j = false} → TowerStage .partiallyCapped)
    (hGerm : ∀ j, SameBoundaryGerm (new j).surface.attachingBoundary.chart (dec.stage5OutletCircle j.1).chart)
    (i : dec.r₁.Outlet) (o : (dec.r₂ i).Outlet)
    (x : complexTwoSpace)
    (hx : x ∈ ((p1bStep3_rebuiltDecomp dec (dec.replaceMinusStage6 new)).h₂ i o).support) :
    (x ∈ (dec.h₂ i o).support ∧ x ∈ cdxUltra3A_keepBodyModel dec) ∨
      ∃ j : {j : dec.Stage5Idx // dec.isPlus5 j = false},
        (⟨j.1.1,j.1.2.1⟩ : Σ a : dec.r₁.Outlet, (dec.r₂ a).Outlet) = ⟨i,o⟩ ∧
        x ∈ (new j).interiorSupport := by
  rw [cdxS1_rebuilt_h2_support] at hx
  have hRet (z : complexTwoSpace) (hz : z ∈ cdxS1_h2Body5 dec i o) :
      z ∈ (dec.h₂ i o).support ∧ z ∈ cdxUltra3A_keepBodyModel dec :=
    ⟨cdxS1_routeBody5_sub_h2 dec i o ((cdxS1_routeBody5_eq dec i o).symm ▸ hz),
      Or.inl (cdxS1_h2Body5_sub_body5 dec i o hz)⟩
  rcases hx with hb | hs
  · exact Or.inl (hRet x hb)
  · obtain ⟨q,hq⟩ := mem_iUnion.mp hs
    let j : dec.Stage5Idx := ⟨i,o,q.1,q.2.1,q.2.2⟩
    by_cases hn : dec.isPlus5 j = false
    · let jm := (⟨j,hn⟩ : {j : dec.Stage5Idx // dec.isPlus5 j = false})
      have he : dec.replaceMinusStage6 new j = new jm := by
        unfold SixLevelTowerDecomp.replaceMinusStage6
        exact dite_eq_left hn
      change x ∈ (dec.replaceMinusStage6 new j).support at hq
      rw [he,(new jm).support_eq_union,(hGerm jm).framedCircle_image_eq] at hq
      rcases hq with hi | hbd
      · exact Or.inr ⟨jm,rfl,hi⟩
      · exact Or.inl (hRet x (ultra75_germ_bdy dec j hbd))
    · have he : dec.replaceMinusStage6 new j = dec.stage6 j := by
        unfold SixLevelTowerDecomp.replaceMinusStage6
        exact dite_eq_right hn
      change x ∈ (dec.replaceMinusStage6 new j).support at hq
      rw [he] at hq
      exact Or.inl ⟨ultra75_h2_sub dec j hq,Or.inr (mem_iUnion.mpr ⟨⟨j,Bool.eq_true_of_not_eq_false hn⟩,hq⟩)⟩

/-- Rebuilt positive children of the Stage-3 root lie in their matching
old children. A terminal graft in a negative sibling cannot appear
in this part of base-rest. -/
theorem cdxUltra3A_rebuilt_positive_h3_sub
    (dec : SixLevelTowerDecomp T)
    (new : {j : dec.Stage5Idx // dec.isPlus5 j = false} → TowerStage .partiallyCapped)
    (i : dec.r₁.Outlet) (o : (dec.r₂ i).Outlet) (hp : dec.isPlus2 o = true)
    (a : (dec.r₃ i o).Outlet) :
    ((p1bStep3_rebuiltDecomp dec (dec.replaceMinusStage6 new)).h₃ i o a).support ⊆
      (dec.h₃ i o a).support := by
  intro x hx
  change x ∈ (Tower.attach (dec.r₄ i o a) fun b =>
    Tower.attach (dec.r₅ i o a b) fun c =>
      Tower.singleStage (dec.replaceMinusStage6 new ⟨i,o,a,b,c⟩)).support at hx
  simp only [Tower.support,Tower.singleStage_W,mem_union,mem_iUnion] at hx
  rcases hx with h4 | ⟨b,h5 | ⟨c,h6⟩⟩
  · exact (congrArg Tower.support (dec.eq₄ i o a) ▸ Tower.stage _) h4
  · exact (congrArg Tower.support (dec.eq₄ i o a) ▸ Tower.child_subset _ b)
      ((congrArg Tower.support (dec.eq₅ i o a b) ▸ Tower.stage _) h5)
  · let j : dec.Stage5Idx := ⟨i,o,a,b,c⟩
    have he : dec.replaceMinusStage6 new j = dec.stage6 j := by
      unfold SixLevelTowerDecomp.replaceMinusStage6
      apply dite_eq_right
      change ¬ dec.isPlus2 o = false
      rw [hp]; decide
    change x ∈ (dec.replaceMinusStage6 new j).support at h6
    rw [he] at h6
    have h5' : x ∈ (dec.h₅ i o a b c).support :=
      (congrArg Tower.support (dec.eq₆ i o a b c) ▸ Tower.stage _) h6
    exact (congrArg Tower.support (dec.eq₄ i o a) ▸ Tower.child_subset _ b)
      ((congrArg Tower.support (dec.eq₅ i o a b) ▸ Tower.child_subset _ c) h5')

set_option maxHeartbeats 1600000 in
/-- Canonical source split before dependent casts through the actual
graft tower: all retained source points remain in old base-rest
and the retained body, while each new point lies in a foreign
negative Stage-6 interior. -/
theorem cdxUltra3A_rebuilt_baseRest_source_cases
    (dec : SixLevelTowerDecomp T) (ha : T.Admissible)
    (new : {j : dec.Stage5Idx // dec.isPlus5 j = false} → TowerStage .partiallyCapped)
    (hGerm : ∀ j, SameBoundaryGerm (new j).surface.attachingBoundary.chart (dec.stage5OutletCircle j.1).chart)
    (i : dec.r₁.Outlet) (o : (dec.r₂ i).Outlet) (hp : dec.isPlus2 o = true)
    (x : complexTwoSpace)
    (hx : x ∈ cdxUltra3A_baseRestModel (p1bStep3_rebuiltDecomp dec (dec.replaceMinusStage6 new)) i o) :
    (x ∈ cdxUltra3A_baseRestModel dec i o ∧ x ∈ cdxUltra3A_keepBodyModel dec) ∨
      ∃ j : {j : dec.Stage5Idx // dec.isPlus5 j = false},
        (⟨j.1.1,j.1.2.1⟩ : Σ a : dec.r₁.Outlet, (dec.r₂ a).Outlet) ≠
          ⟨i,p1bStep3_dualStage2Outlet dec o⟩ ∧
        x ∈ (new j).interiorSupport := by
  let d := p1bStep3_dualStage2Outlet dec o
  let dec' := p1bStep3_rebuiltDecomp dec (dec.replaceMinusStage6 new)
  have hR (a : dec.r₁.Outlet) (b : (dec.r₂ a).Outlet)
      (hNot : (⟨a,b⟩ : Σ a : dec.r₁.Outlet, (dec.r₂ a).Outlet) ≠ ⟨i,d⟩)
      (hin : x ∈ (dec'.h₂ a b).support)
      (hOld : (dec.h₂ a b).support ⊆ cdxUltra3A_baseRestModel dec i o) :
      (x ∈ cdxUltra3A_baseRestModel dec i o ∧ x ∈ cdxUltra3A_keepBodyModel dec) ∨
      ∃ j : {j : dec.Stage5Idx // dec.isPlus5 j = false},
        (⟨j.1.1,j.1.2.1⟩ : Σ a : dec.r₁.Outlet, (dec.r₂ a).Outlet) ≠ ⟨i,d⟩ ∧
        x ∈ (new j).interiorSupport := by
    rcases cdxUltra3A_rebuilt_h2_source_cases dec new hGerm a b x hin with h | ⟨j,hj,hInt⟩
    · exact Or.inl ⟨hOld h.1,h.2⟩
    · exact Or.inr ⟨j,hj ▸ hNot,hInt⟩
  change x ∈ cdxUltra3A_baseRestModel dec' i o at hx
  rcases hx with ((h1 | hrest1) | hrest2) | hrest3
  · exact Or.inl ⟨Or.inl (Or.inl (Or.inl h1)),Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))⟩
  · obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp hrest1
    change x ∈ (Tower.attach (dec.r₂ a) (fun b => dec'.h₂ a b)).support at hx
    rcases hx with h2 | hrest
    · exact Or.inl ⟨Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨a,ha,dec.eq₂ a ▸ Tower.stage _ h2⟩))),
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨a,h2⟩)))))⟩
    · obtain ⟨b,hb⟩ := mem_iUnion.mp hrest
      have hneq : (⟨a,b⟩ : Σ a : dec.r₁.Outlet, (dec.r₂ a).Outlet) ≠ ⟨i,d⟩ :=
        fun h => ha (congrArg Sigma.fst h)
      exact hR a b hneq hb (fun _ hy => Or.inl (Or.inl (Or.inr
        (mem_iUnion₂.mpr ⟨a,ha,(congrArg Tower.support (dec.eq₂ a) ▸ Tower.child_subset _ b) hy⟩))))
  · obtain ⟨b,hb,hx⟩ := mem_iUnion₂.mp hrest2
    have hneq : (⟨i,b⟩ : Σ a : dec.r₁.Outlet, (dec.r₂ a).Outlet) ≠ ⟨i,d⟩ :=
      fun h => hb.2 (eq_of_heq (Sigma.mk.inj h).2)
    exact hR i b hneq hx (fun _ hy => Or.inl (Or.inr (mem_iUnion₂.mpr ⟨b,hb,hy⟩)))
  · obtain ⟨a,ha'⟩ := mem_iUnion.mp hrest3
    have haOld := cdxUltra3A_rebuilt_positive_h3_sub dec new i o hp a ha'
    have h2Old := (congrArg Tower.support (dec.eq₃ i o) ▸ Tower.child_subset _ a) haOld
    exact Or.inl ⟨Or.inr (mem_iUnion.mpr ⟨a,haOld⟩),
      cdxS1_plus_h2_keep dec ha new i o hp h2Old⟩

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxUltra3A_rebuilt_h2_source_cases
#print axioms Poincare4DModern.Core.cdxUltra3A_rebuilt_positive_h3_sub
#print axioms Poincare4DModern.Core.cdxUltra3A_rebuilt_baseRest_source_cases
