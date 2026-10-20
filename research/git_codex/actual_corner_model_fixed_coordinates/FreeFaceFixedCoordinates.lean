import ActualSlotReindexing

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Topology

namespace Poincare4D.ActualCornerModelFixedCoordinates
open NativeArcNormalLift ActualActiveSlotCoordinates ActualFootCornerStraightening
  ActualFootCornerPullback ActualHalfhandleFreeFaceCharts

/-- Swap the old axis with ONE actual independent active normal coordinate.
The other three normal slots, including any distinct clock, remain unchanged. -/
def swapAxis (i : Fin 4) : FixedRealModel ≃ₜ FixedRealModel where
  toFun p := (p.2 i,Function.update p.2 i p.1)
  invFun p := (p.2 i,Function.update p.2 i p.1)
  left_inv p := by
    apply Prod.ext
    · simp
    · funext j
      by_cases hj : j=i <;> simp [hj,Function.update]
  right_inv p := by
    apply Prod.ext
    · simp
    · funext j
      by_cases hj : j=i <;> simp [hj,Function.update]
  continuous_toFun := by
    apply Continuous.prodMk ((continuous_apply i).comp continuous_snd)
    apply continuous_pi
    intro j
    by_cases hj : j=i
    · simpa [hj] using (continuous_fst : Continuous (fun p : FixedRealModel=>p.1))
    · simpa [Function.update,hj,Function.comp_def] using
        ((continuous_apply j).comp (continuous_snd : Continuous (fun p : FixedRealModel=>p.2)))
  continuous_invFun := by
    apply Continuous.prodMk ((continuous_apply i).comp continuous_snd)
    apply continuous_pi
    intro j
    by_cases hj : j=i
    · simpa [hj] using (continuous_fst : Continuous (fun p : FixedRealModel=>p.1))
    · simpa [Function.update,hj,Function.comp_def] using
        ((continuous_apply j).comp (continuous_snd : Continuous (fun p : FixedRealModel=>p.2)))

@[simp] theorem swapAxis_cut (i : Fin 4) (p : FixedRealModel) :
    (swapAxis i p).1=p.2 i := rfl

@[simp] theorem swapAxis_other (i j : Fin 4) (hji : j≠i) (p : FixedRealModel) :
    (swapAxis i p).2 j=p.2 j := by
  change Function.update p.2 i p.1 j=p.2 j
  exact Function.update_of_ne hji p.1 p.2

variable (r : ℝ) (hr : 0<r) (z₀ : ArcEndParameters) (a : Active r z₀)

/-- Reindex the actual chosen active free-face cut into the FIRST fixed
coordinate. No min/max map is rerun, and the old axis moves into its slot. -/
def freeFaceToFixed : FreeFaceParameters r z₀ ≃ₜ FixedRealModel :=
  ((Homeomorph.refl ℝ).prodCongr
    (slotPack (activeSlot r z₀) (ActiveFoot.active_slot_injective r hr z₀))).trans
      (swapAxis (activeSlot r z₀ a))

@[simp] theorem freeFaceToFixed_cut (p : FreeFaceParameters r z₀) :
    (freeFaceToFixed r hr z₀ a p).1=p.2.1 a :=
  slotPack_active (activeSlot r z₀) (ActiveFoot.active_slot_injective r hr z₀) p.2 a

@[simp] theorem freeFaceToFixed_symm_cut (p : FixedRealModel) :
    ((freeFaceToFixed r hr z₀ a).symm p).2.1 a=p.1 := by
  have h := freeFaceToFixed_cut r hr z₀ a ((freeFaceToFixed r hr z₀ a).symm p)
  simpa only [Homeomorph.apply_symm_apply] using h.symm

@[simp] theorem freeFaceToFixed_clock (hroof : none∉ActiveFoot.active r z₀)
    (p : FreeFaceParameters r z₀) :
    (freeFaceToFixed r hr z₀ a p).2 3=p.2.2 (inactiveClock r z₀ hroof) := by
  have hne : (3 : Fin 4)≠activeSlot r z₀ a := by
    intro h
    exact clock_not_in_range r z₀ hroof ⟨a,h.symm⟩
  change (swapAxis (activeSlot r z₀ a)
    (p.1,slotPack (activeSlot r z₀) (ActiveFoot.active_slot_injective r hr z₀) p.2)).2 3=_
  rw [swapAxis_other _ _ hne]
  exact slotPack_inactive _ _ p.2 (inactiveClock r z₀ hroof)

@[simp] theorem freeFaceToFixed_symm_clock (hroof : none∉ActiveFoot.active r z₀)
    (p : FixedRealModel) :
    ((freeFaceToFixed r hr z₀ a).symm p).2.2 (inactiveClock r z₀ hroof)=p.2 3 := by
  have h := freeFaceToFixed_clock r hr z₀ a hroof ((freeFaceToFixed r hr z₀ a).symm p)
  simpa only [Homeomorph.apply_symm_apply] using h.symm

/-- The chosen active free-face cut is distinct from the true inactive
physical clock, so both marked coordinates survive the boundary reindexing. -/
def boundaryFreeFaceToFixed (hroof : none∉ActiveFoot.active r z₀) :
    BoundaryFreeFaceParameters r z₀ hroof ≃ₜ FixedBoundaryModel :=
  ((freeFaceToFixed r hr z₀ a).subtype (fun p=>by rw [freeFaceToFixed_clock r hr z₀ a hroof])).trans
    boundaryPackHomeomorph.symm

@[simp] theorem boundaryFreeFaceToFixed_cut (hroof : none∉ActiveFoot.active r z₀)
    (p : BoundaryFreeFaceParameters r z₀ hroof) :
    (boundaryFreeFaceToFixed r hr z₀ a hroof p).1.1=p.val.2.1 a :=
  freeFaceToFixed_cut r hr z₀ a p.val

@[simp] theorem boundaryFreeFaceToFixed_clock (hroof : none∉ActiveFoot.active r z₀)
    (p : BoundaryFreeFaceParameters r z₀ hroof) :
    ((boundaryFreeFaceToFixed r hr z₀ a hroof p).2:ℝ)=p.val.2.2 (inactiveClock r z₀ hroof) := by
  change (realPackHomeomorph.symm (freeFaceToFixed r hr z₀ a p.val).2).2=_
  rw [realPack_symm_clock,freeFaceToFixed_clock]

@[simp] theorem boundaryFreeFaceToFixed_symm_cut (hroof : none∉ActiveFoot.active r z₀)
    (p : FixedBoundaryModel) :
    ((boundaryFreeFaceToFixed r hr z₀ a hroof).symm p).val.2.1 a=p.1.1 := by
  have h := boundaryFreeFaceToFixed_cut r hr z₀ a hroof
    ((boundaryFreeFaceToFixed r hr z₀ a hroof).symm p)
  simpa only [Homeomorph.apply_symm_apply] using h.symm

@[simp] theorem boundaryFreeFaceToFixed_symm_clock (hroof : none∉ActiveFoot.active r z₀)
    (p : FixedBoundaryModel) :
    ((boundaryFreeFaceToFixed r hr z₀ a hroof).symm p).val.2.2 (inactiveClock r z₀ hroof)=(p.2:ℝ) := by
  have h := boundaryFreeFaceToFixed_clock r hr z₀ a hroof
    ((boundaryFreeFaceToFixed r hr z₀ a hroof).symm p)
  simpa only [Homeomorph.apply_symm_apply] using h.symm

end Poincare4D.ActualCornerModelFixedCoordinates
