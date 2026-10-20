import FiniteConcaveStraightening

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
open Set Function Topology

namespace Poincare4D.ActualFootCornerStraightening.ActiveFoot
open NativeArcNormalLift NativeSmoothEndCollar

/-- Six signed normal-coordinate inequalities and the one original roof. -/
abbrev Index := Option (Fin 3×Bool)

def value (r : ℝ) (z : ArcEndParameters) : Index→ℝ
  | none => (z.2:ℝ)-1/2
  | some (i,true) => z.1.2 i-r
  | some (i,false) => -z.1.2 i-r

theorem continuous_value (r : ℝ) (j : Index) :
    Continuous (fun z : ArcEndParameters=>value r z j) := by
  rcases j with _ | ⟨i,b⟩
  · exact (continuous_subtype_val.comp continuous_snd).sub continuous_const
  · cases b <;> dsimp only [value] <;> fun_prop

theorem closed_box_iff (r : ℝ) (hr : 0≤r) (z : ArcEndParameters) :
    (‖z.1.2‖≤r ∧ (z.2:ℝ)≤1/2) ↔ ∀ j,value r z j≤0 := by
  constructor
  · rintro ⟨hn,hs⟩ j
    have hnorm : ∀ i,‖z.1.2 i‖≤r := (pi_norm_le_iff_of_nonneg hr).mp hn
    rcases j with _ | ⟨i,b⟩
    · change (z.2:ℝ)-1/2≤0
      linarith
    · have hi := abs_le.mp (by simpa only [Real.norm_eq_abs] using hnorm i)
      cases b <;> dsimp only [value] <;> linarith
  · intro h
    constructor
    · apply (pi_norm_le_iff_of_nonneg hr).mpr
      intro i
      have hp := h (some (i,true))
      have hm := h (some (i,false))
      dsimp only [value] at hp hm
      simpa only [Real.norm_eq_abs] using
        (abs_le.mpr (show -r≤z.1.2 i ∧ z.1.2 i≤r by constructor <;> linarith))
    · have hs := h none
      dsimp only [value] at hs
      linarith

def active (r : ℝ) (z : ArcEndParameters) : Finset Index :=
  Finset.univ.filter (fun j=>value r z j=0)

theorem mem_active_iff (r : ℝ) (z : ArcEndParameters) (j : Index) :
    j∈active r z ↔ value r z j=0 := by
  simp only [active,Finset.mem_filter,Finset.mem_univ,true_and]

/-- Every inactive inequality is strictly satisfied on a genuine ambient OPEN
neighborhood. No closed cube is used as a chart source. -/
def inactiveNeighborhood (r : ℝ) (z₀ : ArcEndParameters) : Set ArcEndParameters :=
  {z | ∀ j,j∉active r z₀ → value r z j<0}

theorem isOpen_inactiveNeighborhood (r : ℝ) (z₀ : ArcEndParameters) :
    IsOpen (inactiveNeighborhood r z₀) := by
  have he : inactiveNeighborhood r z₀ =
      ⋂ j : Index,{z : ArcEndParameters | j∉active r z₀ → value r z j<0} := by
    ext z
    simp only [inactiveNeighborhood,mem_ofPred_eq,mem_iInter]
  rw [he]
  apply isOpen_iInter_of_finite
  intro j
  by_cases h : j∈active r z₀
  · simp only [h,not_true_eq_false,false_implies,ofPred_true,isOpen_univ]
  · simp only [h,not_false_eq_true,true_implies]
    exact isOpen_lt (continuous_value r j) continuous_const

theorem mem_inactiveNeighborhood (r : ℝ) (hr : 0≤r) (z₀ : ArcEndParameters)
    (hbox : ‖z₀.1.2‖≤r ∧ (z₀.2:ℝ)≤1/2) :
    z₀∈inactiveNeighborhood r z₀ := by
  intro j hj
  have hle := (closed_box_iff r hr z₀).mp hbox j
  have hne : value r z₀ j≠0 := fun he=>hj ((mem_active_iff r z₀ j).mpr he)
  exact lt_of_le_of_ne hle hne

theorem local_box_iff_active (r : ℝ) (hr : 0≤r) (z₀ z : ArcEndParameters)
    (hz : z∈inactiveNeighborhood r z₀) :
    (‖z.1.2‖≤r ∧ (z.2:ℝ)≤1/2) ↔
      ∀ j,j∈active r z₀ → value r z j≤0 := by
  rw [closed_box_iff r hr z]
  constructor
  · exact fun h j _=>h j
  · intro h j
    by_cases hj : j∈active r z₀
    · exact h j hj
    · exact (hz j hj).le

/-- Positive original radius prevents two active signs on the same actual
normal coordinate. Thus the active equations have distinct coordinate slots. -/
theorem opposite_not_both_active (r : ℝ) (hr : 0<r) (z : ArcEndParameters)
    (i : Fin 3) :
    ¬(some (i,true)∈active r z ∧ some (i,false)∈active r z) := by
  rintro ⟨hp,hm⟩
  have hp' := (mem_active_iff r z _).mp hp
  have hm' := (mem_active_iff r z _).mp hm
  dsimp only [value] at hp' hm'
  linarith

theorem roof_active_iff (r : ℝ) (z : ArcEndParameters) :
    none∈active r z ↔ (z.2:ℝ)=1/2 := by
  rw [mem_active_iff]
  change (z.2:ℝ)-1/2=0 ↔ (z.2:ℝ)=1/2
  exact sub_eq_zero

theorem active_nonempty_of_normal_or_roof (r : ℝ) (z : ArcEndParameters)
    (h : (∃ i : Fin 3,z.1.2 i=r ∨ z.1.2 i= -r) ∨ (z.2:ℝ)=1/2) :
    (active r z).Nonempty := by
  rcases h with ⟨i,h|h⟩ | h
  · refine ⟨some (i,true),(mem_active_iff r z _).mpr ?_⟩
    change z.1.2 i-r=0
    linarith
  · refine ⟨some (i,false),(mem_active_iff r z _).mpr ?_⟩
    change -z.1.2 i-r=0
    linarith
  · exact ⟨none,(roof_active_iff r z).mpr h⟩

theorem physical_zero_roof_inactive (r : ℝ) (z : ArcEndParameters) (hz : z.2=0) :
    none∉active r z := by
  rw [roof_active_iff,hz]
  norm_num

theorem active_roof_is_native_interior (r : ℝ) (z : ArcEndParameters)
    (h : none∈active r z) : 0<(z.2:ℝ) ∧ (z.2:ℝ)<1 := by
  rw [(roof_active_iff r z).mp h]
  constructor <;> norm_num


/-- The four real slots are exactly the three original normal coordinates and
one roof clock coordinate; no seven-dimensional thickening is introduced. -/
def slot : Index→Fin 4
  | none => 3
  | some (i,_) => i.castSucc

/-- Distinct actual active inequalities use independent physical coordinate
slots. This is produced from the original positive radius, not a new premise. -/
theorem active_slot_injective (r : ℝ) (hr : 0<r) (z : ArcEndParameters) :
    Injective (fun a : {j : Index // j∈active r z} => slot a.1) := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩ h
  apply Subtype.ext
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b =>
      have he := congrArg (fun i : Fin 4=>i.val) h
      change (3:ℕ)=b.1.val at he
      have hi := b.1.isLt
      omega
  | some a =>
    cases b with
    | none =>
      have he := congrArg (fun i : Fin 4=>i.val) h
      change a.1.val=(3:ℕ) at he
      have hi := a.1.isLt
      omega
    | some b =>
      rcases a with ⟨i,si⟩
      rcases b with ⟨j,sj⟩
      have hij : i=j := by
        apply Fin.ext
        exact congrArg (fun k : Fin 4=>k.val) h
      subst j
      cases si <;> cases sj
      · rfl
      · exact False.elim (opposite_not_both_active r hr z i ⟨hb,ha⟩)
      · exact False.elim (opposite_not_both_active r hr z i ⟨ha,hb⟩)
      · rfl

end Poincare4D.ActualFootCornerStraightening.ActiveFoot
