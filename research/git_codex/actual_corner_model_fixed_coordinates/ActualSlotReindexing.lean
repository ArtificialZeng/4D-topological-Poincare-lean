import BoundaryActiveCornerParameters
import FreeFaceParameters

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Topology

namespace Poincare4D.ActualCornerModelFixedCoordinates
open NativeArcNormalLift ActualActiveSlotCoordinates ActualFootCornerStraightening
  ActualFootCornerPullback ActualHalfhandleFreeFaceCharts

/-- A genuine reindexing of independent active slots and the untouched slots,
not just an equality of their finite cardinalities. -/
def slotPartition {A S : Type*} (f : A→S) (hf : Injective f) :
    Sum A (SignedSlotCoordinates.Inactive f) ≃ S :=
  Equiv.ofBijective (Sum.elim f Subtype.val) (by
    constructor
    · intro x y hxy
      cases x with
      | inl a =>
        cases y with
        | inl b => exact congrArg Sum.inl (hf hxy)
        | inr b => exact (b.property ⟨a,hxy⟩).elim
      | inr a =>
        cases y with
        | inl b => exact (a.property ⟨b,hxy.symm⟩).elim
        | inr b => exact congrArg Sum.inr (Subtype.ext hxy)
    · intro s
      by_cases hs : s∈range f
      · obtain ⟨a,ha⟩ := hs
        exact ⟨Sum.inl a,ha⟩
      · exact ⟨Sum.inr ⟨s,hs⟩,rfl⟩)

@[simp] theorem slotPartition_inl {A S : Type*} (f : A→S) (hf : Injective f) (a : A) :
    slotPartition f hf (Sum.inl a)=f a := rfl

@[simp] theorem slotPartition_inr {A S : Type*} (f : A→S) (hf : Injective f)
    (j : SignedSlotCoordinates.Inactive f) :
    slotPartition f hf (Sum.inr j)=j.val := rfl

/-- Continuous coordinate permutation induced by the actual partition. -/
def slotPack {A S : Type*} (f : A→S) (hf : Injective f) :
    ((A→ℝ)×(SignedSlotCoordinates.Inactive f→ℝ)) ≃ₜ (S→ℝ) :=
  Homeomorph.sumArrowHomeomorphProdArrow.symm.trans
    (Homeomorph.piCongrLeft (Y:=fun _ : S=>ℝ) (slotPartition f hf))

@[simp] theorem slotPack_active {A S : Type*} (f : A→S) (hf : Injective f)
    (y : (A→ℝ)×(SignedSlotCoordinates.Inactive f→ℝ)) (a : A) :
    slotPack f hf y (f a)=y.1 a := by
  exact Homeomorph.piCongrLeft_apply_apply (Y:=fun _ : S=>ℝ) (slotPartition f hf)
    (Homeomorph.sumArrowHomeomorphProdArrow.symm y) (Sum.inl a)

@[simp] theorem slotPack_inactive {A S : Type*} (f : A→S) (hf : Injective f)
    (y : (A→ℝ)×(SignedSlotCoordinates.Inactive f→ℝ))
    (j : SignedSlotCoordinates.Inactive f) : slotPack f hf y j.val=y.2 j := by
  exact Homeomorph.piCongrLeft_apply_apply (Y:=fun _ : S=>ℝ) (slotPartition f hf)
    (Homeomorph.sumArrowHomeomorphProdArrow.symm y) (Sum.inr j)

abbrev FixedRealModel := ℝ×(Fin 4→ℝ)
abbrev FixedBoundaryModel := (ℝ×(Fin 3→ℝ))×Ici (0:ℝ)

variable (r : ℝ) (hr : 0<r) (z₀ : ArcEndParameters)

/-- Actual five-dimensional corner coordinates, with the existing cut kept
as the first scalar and all four remaining actual slots restored by labels. -/
def cornerToFixed : CornerParameters r z₀ ≃ₜ FixedRealModel :=
  (Homeomorph.prodAssoc ℝ (Active r z₀→ℝ) (InactiveSlots r z₀→ℝ)).trans
    ((Homeomorph.refl ℝ).prodCongr
      (slotPack (activeSlot r z₀) (ActiveFoot.active_slot_injective r hr z₀)))

@[simp] theorem cornerToFixed_cut (p : CornerParameters r z₀) :
    (cornerToFixed r hr z₀ p).1=p.1.1 := rfl

@[simp] theorem cornerToFixed_symm_cut (p : FixedRealModel) :
    ((cornerToFixed r hr z₀).symm p).1.1=p.1 := rfl

@[simp] theorem cornerToFixed_clock (hroof : none∉ActiveFoot.active r z₀)
    (p : CornerParameters r z₀) :
    (cornerToFixed r hr z₀ p).2 3=p.2 (inactiveClock r z₀ hroof) :=
  slotPack_inactive (activeSlot r z₀) (ActiveFoot.active_slot_injective r hr z₀)
    (p.1.2,p.2) (inactiveClock r z₀ hroof)

@[simp] theorem cornerToFixed_symm_clock (hroof : none∉ActiveFoot.active r z₀)
    (p : FixedRealModel) :
    ((cornerToFixed r hr z₀).symm p).2 (inactiveClock r z₀ hroof)=p.2 3 := by
  have h := cornerToFixed_clock r hr z₀ hroof ((cornerToFixed r hr z₀).symm p)
  simpa only [Homeomorph.apply_symm_apply] using h.symm

/-- The physical half-line is preserved as a marked factor. This is a true
homeomorphism of closed-halfspace subtypes, never I=R. -/
def boundaryCornerToFixed (hroof : none∉ActiveFoot.active r z₀) :
    BoundaryCornerParameters r z₀ hroof ≃ₜ FixedBoundaryModel :=
  ((cornerToFixed r hr z₀).subtype (fun p=>by rw [cornerToFixed_clock r hr z₀ hroof])).trans
    boundaryPackHomeomorph.symm

@[simp] theorem boundaryCornerToFixed_cut (hroof : none∉ActiveFoot.active r z₀)
    (p : BoundaryCornerParameters r z₀ hroof) :
    (boundaryCornerToFixed r hr z₀ hroof p).1.1=p.val.1.1 := rfl

@[simp] theorem boundaryCornerToFixed_clock (hroof : none∉ActiveFoot.active r z₀)
    (p : BoundaryCornerParameters r z₀ hroof) :
    ((boundaryCornerToFixed r hr z₀ hroof p).2:ℝ)=p.val.2 (inactiveClock r z₀ hroof) := by
  change (realPackHomeomorph.symm (cornerToFixed r hr z₀ p.val).2).2=_
  rw [realPack_symm_clock,cornerToFixed_clock]

@[simp] theorem boundaryCornerToFixed_symm_cut (hroof : none∉ActiveFoot.active r z₀)
    (p : FixedBoundaryModel) :
    ((boundaryCornerToFixed r hr z₀ hroof).symm p).val.1.1=p.1.1 := by
  have h := boundaryCornerToFixed_cut r hr z₀ hroof
    ((boundaryCornerToFixed r hr z₀ hroof).symm p)
  simpa only [Homeomorph.apply_symm_apply] using h.symm

@[simp] theorem boundaryCornerToFixed_symm_clock (hroof : none∉ActiveFoot.active r z₀)
    (p : FixedBoundaryModel) :
    ((boundaryCornerToFixed r hr z₀ hroof).symm p).val.2 (inactiveClock r z₀ hroof)=(p.2:ℝ) := by
  have h := boundaryCornerToFixed_clock r hr z₀ hroof
    ((boundaryCornerToFixed r hr z₀ hroof).symm p)
  simpa only [Homeomorph.apply_symm_apply] using h.symm

end Poincare4D.ActualCornerModelFixedCoordinates
