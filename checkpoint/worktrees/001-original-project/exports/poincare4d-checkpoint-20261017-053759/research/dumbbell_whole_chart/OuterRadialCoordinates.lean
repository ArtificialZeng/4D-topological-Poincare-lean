import Poincare4D.DumbbellExteriorGlobalCollar

/-! The actual radial parameters outside the unit ball.  The outer
closed domain never meets the origin. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.DumbbellWholeChart
open Set Metric Topology unitInterval
abbrev E3 := CocoreBall.E3
abbrev S3 := DumbbellExteriorLocalCollar.S3
abbrev ClosedUnitBall := closedBall (0:E3) 1
abbrev UnitSphere := sphere (0:E3) 1

def outerRegion : Set E3 := {x | 1 ≤ ‖x‖}

theorem isClosed_outerRegion : IsClosed outerRegion :=
  isClosed_le continuous_const continuous_norm

theorem norm_pos_outer (x:outerRegion) : 0 < ‖(x:E3)‖ :=
  lt_of_lt_of_le zero_lt_one x.property

def outerDirection (x:outerRegion) : UnitSphere :=
  ⟨‖(x:E3)‖⁻¹ • (x:E3),by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_outer x)),inv_mul_cancel₀ (ne_of_gt (norm_pos_outer x))]⟩

def outerTime (x:outerRegion) : I :=
  ⟨1-‖(x:E3)‖⁻¹,by
    constructor
    · exact sub_nonneg.mpr ((inv_le_one₀ (norm_pos_outer x)).mpr x.property)
    · exact sub_le_self _ (inv_nonneg.mpr (norm_nonneg _))⟩

@[simp] theorem outerDirection_val (x:outerRegion) :
    (outerDirection x:E3)=‖(x:E3)‖⁻¹ • (x:E3) := rfl

@[simp] theorem outerTime_val (x:outerRegion) :
    (outerTime x:ℝ)=1-‖(x:E3)‖⁻¹ := rfl

theorem continuous_outerDirection : Continuous outerDirection := by
  apply Continuous.subtype_mk
  exact ((continuous_norm.comp continuous_subtype_val).inv₀
    (fun x=>ne_of_gt (norm_pos_outer x))).smul continuous_subtype_val

theorem continuous_outerTime : Continuous outerTime := by
  apply Continuous.subtype_mk
  exact continuous_const.sub ((continuous_norm.comp continuous_subtype_val).inv₀
    (fun x=>ne_of_gt (norm_pos_outer x)))

def outerParameters : C(outerRegion,UnitSphere×I) :=
  ⟨fun x=>(outerDirection x,outerTime x),
    continuous_outerDirection.prodMk continuous_outerTime⟩

theorem outerTime_lt_one (x:outerRegion) : (outerTime x:ℝ)<1 :=
  sub_lt_self _ (inv_pos.mpr (norm_pos_outer x))

theorem outerTime_eq_zero_iff (x:outerRegion) : outerTime x=0 ↔ ‖(x:E3)‖=1 := by
  constructor
  · intro h
    have ht:=congrArg Subtype.val h
    change 1-‖(x:E3)‖⁻¹=0 at ht
    have hi:‖(x:E3)‖⁻¹=1 := by linarith
    exact (inv_inj.mp (show ‖(x:E3)‖⁻¹=(1:ℝ)⁻¹ by simpa using hi))
  · intro h
    apply Subtype.ext
    simp [outerTime,h]

theorem outerDirection_eq_self (x:outerRegion) (hx:‖(x:E3)‖=1) :
    (outerDirection x:E3)=(x:E3) := by simp [outerDirection,hx]

theorem recover_outer (x:outerRegion) :
    ‖(x:E3)‖ • (outerDirection x:E3)=(x:E3) := by
  rw [outerDirection_val,smul_smul,mul_inv_cancel₀ (ne_of_gt (norm_pos_outer x)),one_smul]

theorem injective_outerParameters : Function.Injective outerParameters := by
  intro x y h
  have ht:=congrArg (fun p:UnitSphere×I=>(p.2:ℝ)) h
  change 1-‖(x:E3)‖⁻¹=1-‖(y:E3)‖⁻¹ at ht
  have hn:‖(x:E3)‖=‖(y:E3)‖ := inv_inj.mp (by linarith)
  have hd:=congrArg (fun p:UnitSphere×I=>(p.1:E3)) h
  change (outerDirection x:E3)=(outerDirection y:E3) at hd
  apply Subtype.ext
  rw [←recover_outer x,←recover_outer y,hn,hd]

end Poincare4D.DumbbellWholeChart
