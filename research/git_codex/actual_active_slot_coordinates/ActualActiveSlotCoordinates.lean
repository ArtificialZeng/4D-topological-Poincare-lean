import SignedSlotCoordinates
import ActualActiveFootConstraints

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.ActualActiveSlotCoordinates
open ActualFootCornerStraightening NativeArcNormalLift NativeSmoothEndCollar

/-- The original three real normals followed by the real native clock. This is
only a real coordinate homeomorphism, not an identification of the native domain with R4. -/
def realPackHomeomorph : ((Fin 3 → ℝ) × ℝ) ≃ₜ (Fin 4 → ℝ) where
  toFun q := Fin.snoc (α := fun _ : Fin 4 => ℝ) q.1 q.2
  invFun x := (Fin.init x,x (Fin.last 3))
  left_inv q := by
    apply Prod.ext
    · change Fin.init (Fin.snoc (α := fun _ : Fin 4 => ℝ) q.1 q.2) = q.1
      exact Fin.init_snoc (α := fun _ : Fin 4 => ℝ) q.2 q.1
    · change Fin.snoc (α := fun _ : Fin 4 => ℝ) q.1 q.2 (Fin.last 3) = q.2
      exact Fin.snoc_last (α := fun _ : Fin 4 => ℝ) q.2 q.1
  right_inv x := by
    funext j
    change Fin.snoc (α := fun _ : Fin 4 => ℝ) (Fin.init x) (x (Fin.last 3)) j = x j
    refine Fin.lastCases ?_ ?_ j
    · exact Fin.snoc_last (α := fun _ : Fin 4 => ℝ) _ _
    · intro i
      exact Fin.snoc_castSucc (α := fun _ : Fin 4 => ℝ) _ _ i
  continuous_toFun := by
    apply continuous_pi
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simpa only [Fin.snoc_last] using
        (continuous_snd : Continuous (fun q : (Fin 3 → ℝ) × ℝ => q.2))
    · intro i
      simpa only [Fin.snoc_castSucc,Function.comp_def] using
        ((continuous_apply i).comp
          (continuous_fst : Continuous (fun q : (Fin 3 → ℝ) × ℝ => q.1)))
  continuous_invFun := (continuous_pi (fun i => continuous_apply i.castSucc)).prodMk
    (continuous_apply (Fin.last 3))

@[simp] theorem realPack_normal (q : (Fin 3 → ℝ) × ℝ) (i : Fin 3) :
    realPackHomeomorph q i.castSucc = q.1 i := by
  change Fin.snoc (α := fun _ : Fin 4 => ℝ) q.1 q.2 i.castSucc = q.1 i
  exact Fin.snoc_castSucc (α := fun _ : Fin 4 => ℝ) q.2 q.1 i

@[simp] theorem realPack_clock (q : (Fin 3 → ℝ) × ℝ) :
    realPackHomeomorph q 3 = q.2 := by
  change Fin.snoc (α := fun _ : Fin 4 => ℝ) q.1 q.2 (Fin.last 3) = q.2
  exact Fin.snoc_last (α := fun _ : Fin 4 => ℝ) q.2 q.1

/-- Forget only the native clock restriction when reading the four real slots. -/
def parameterSlots (z : ArcEndParameters) : Fin 4 → ℝ :=
  realPackHomeomorph (z.1.2,(z.2:ℝ))

@[simp] theorem parameterSlots_normal (z : ArcEndParameters) (i : Fin 3) :
    parameterSlots z i.castSucc = z.1.2 i := realPack_normal _ i

@[simp] theorem parameterSlots_clock (z : ArcEndParameters) :
    parameterSlots z 3 = (z.2:ℝ) := realPack_clock _

abbrev Active (r : ℝ) (z₀ : ArcEndParameters) :=
  {j : ActiveFoot.Index // j ∈ ActiveFoot.active r z₀}

def activeSlot (r : ℝ) (z₀ : ArcEndParameters) : Active r z₀ → Fin 4 :=
  fun a => ActiveFoot.slot a.1

abbrev InactiveSlots (r : ℝ) (z₀ : ArcEndParameters) :=
  SignedSlotCoordinates.Inactive (activeSlot r z₀)

def constraintSign : ActiveFoot.Index → ℝ
  | none => 1
  | some (_,true) => 1
  | some (_,false) => -1

def constraintOffset (r : ℝ) : ActiveFoot.Index → ℝ
  | none => -(1/2)
  | some _ => -r

theorem constraintSign_sq (j : ActiveFoot.Index) :
    constraintSign j * constraintSign j = 1 := by
  rcases j with _ | ⟨i,b⟩
  · norm_num [constraintSign]
  · cases b <;> norm_num [constraintSign]

/-- The actual active constraints occupy distinct original slots; positivity of
r supplies the injectivity internally. The construction also works for an empty active set. -/
def coordinates (r : ℝ) (hr : 0<r) (z₀ : ArcEndParameters) :
    (Fin 4 → ℝ) ≃ₜ ((Active r z₀ → ℝ) × (InactiveSlots r z₀ → ℝ)) :=
  SignedSlotCoordinates.coordinates (activeSlot r z₀)
    (ActiveFoot.active_slot_injective r hr z₀)
    (fun a => constraintSign a.1) (fun a => constraintOffset r a.1)
    (fun a => constraintSign_sq a.1)

@[simp] theorem coordinates_active (r : ℝ) (hr : 0<r) (z₀ : ArcEndParameters)
    (x : Fin 4 → ℝ) (a : Active r z₀) :
    (coordinates r hr z₀ x).1 a =
      constraintSign a.1 * x (ActiveFoot.slot a.1) + constraintOffset r a.1 := rfl

@[simp] theorem coordinates_inactive (r : ℝ) (hr : 0<r) (z₀ : ArcEndParameters)
    (x : Fin 4 → ℝ) (j : InactiveSlots r z₀) :
    (coordinates r hr z₀ x).2 j = x j.1 := rfl

/-- Every active output is exactly the pre-existing actual affine constraint. -/
theorem coordinates_parameter_active (r : ℝ) (hr : 0<r)
    (z₀ z : ArcEndParameters) (a : Active r z₀) :
    (coordinates r hr z₀ (parameterSlots z)).1 a = ActiveFoot.value r z a.1 := by
  rw [coordinates_active]
  rcases a with ⟨j,hj⟩
  rcases j with _ | ⟨i,b⟩
  · simp [constraintSign,constraintOffset,ActiveFoot.slot,ActiveFoot.value,sub_eq_add_neg]
  · cases b <;>
      simp [constraintSign,constraintOffset,ActiveFoot.slot,ActiveFoot.value,sub_eq_add_neg]

theorem coordinates_affine (r : ℝ) (hr : 0<r) (z₀ : ArcEndParameters)
    (u : ℝ) (x y : Fin 4 → ℝ) :
    coordinates r hr z₀ (u • x + (1-u) • y) =
      u • coordinates r hr z₀ x + (1-u) • coordinates r hr z₀ y :=
  SignedSlotCoordinates.coordinates_affine _ _ _ _ _ u x y

/-- Reconstructing from active/inactive data restores each unused original slot. -/
theorem coordinates_symm_inactive (r : ℝ) (hr : 0<r) (z₀ : ArcEndParameters)
    (y : (Active r z₀ → ℝ) × (InactiveSlots r z₀ → ℝ)) (j : InactiveSlots r z₀) :
    (coordinates r hr z₀).symm y j.1 = y.2 j := by
  have h := coordinates_inactive r hr z₀ ((coordinates r hr z₀).symm y) j
  simpa only [Homeomorph.apply_symm_apply] using h.symm

/-- An inactive roof leaves the actual clock slot among the untouched coordinates. -/
theorem clock_not_in_range (r : ℝ) (z₀ : ArcEndParameters)
    (hroof : none ∉ ActiveFoot.active r z₀) :
    (3 : Fin 4) ∉ Set.range (activeSlot r z₀) := by
  rintro ⟨⟨j,hj⟩,he⟩
  cases j with
  | none => exact hroof hj
  | some p =>
    have hv := congrArg (fun a : Fin 4 => a.val) he
    change p.1.val = 3 at hv
    have hp := p.1.isLt
    omega

def inactiveClock (r : ℝ) (z₀ : ArcEndParameters)
    (hroof : none ∉ ActiveFoot.active r z₀) : InactiveSlots r z₀ :=
  ⟨3,clock_not_in_range r z₀ hroof⟩

@[simp] theorem coordinates_clock (r : ℝ) (hr : 0<r) (z₀ z : ArcEndParameters)
    (hroof : none ∉ ActiveFoot.active r z₀) :
    (coordinates r hr z₀ (parameterSlots z)).2 (inactiveClock r z₀ hroof) = (z.2:ℝ) :=
  parameterSlots_clock z

@[simp] theorem coordinates_symm_clock (r : ℝ) (hr : 0<r) (z₀ : ArcEndParameters)
    (hroof : none ∉ ActiveFoot.active r z₀)
    (y : (Active r z₀ → ℝ) × (InactiveSlots r z₀ → ℝ)) :
    (coordinates r hr z₀).symm y 3 = y.2 (inactiveClock r z₀ hroof) :=
  coordinates_symm_inactive r hr z₀ y (inactiveClock r z₀ hroof)

/-- At every original physical zero-clock foot, the clock is an inactive slot. -/
theorem physical_zero_clock_inactive (r : ℝ) (z₀ : ArcEndParameters) (hz₀ : z₀.2=0) :
    (3 : Fin 4) ∉ Set.range (activeSlot r z₀) :=
  clock_not_in_range r z₀ (ActiveFoot.physical_zero_roof_inactive r z₀ hz₀)

end Poincare4D.ActualActiveSlotCoordinates
