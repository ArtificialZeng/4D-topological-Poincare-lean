import Poincare4D.FiniteOuterTorusTwist
import Mathlib.Topology.Covering.FundamentalGroupCircle

/-! Actual polar coordinates on a punctured normal disk. These coordinates
measure rotations relative to the chosen product normal disk; they do not
identify a preferred longitude of an immersed core disk. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.FramingInvariant
open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology
open FiniteOuterTorusTwist

abbrev PuncturedDisk (r:ℝ) := {w:closedBall (0:ℂ) r // (w:ℂ)≠0}

def phase (z:ℂ) (hz:z≠0) : Circle :=
  ⟨z/(‖z‖:ℂ),by
    apply mem_sphere_zero_iff_norm.mpr
    change ‖z/(‖z‖:ℂ)‖=1
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)]
    exact div_self (norm_ne_zero_iff.mpr hz)⟩

theorem phase_coe (z:ℂ) (hz:z≠0) : (phase z hz:ℂ)=z/(‖z‖:ℂ) := rfl

theorem phase_unit_mul (c:Circle) (z:ℂ) (hz:z≠0) :
    phase ((c:ℂ)*z) (mul_ne_zero c.coe_ne_zero hz)=c*phase z hz := by
  apply Subtype.ext
  change ((c:ℂ)*z)/(‖(c:ℂ)*z‖:ℂ)=(c:ℂ)*(z/(‖z‖:ℂ))
  rw [norm_mul,Circle.norm_coe,one_mul,mul_div_assoc]

theorem phase_positive_real (a:ℝ) (ha:0<a) :
    phase (a:ℂ) (Complex.ofReal_ne_zero.mpr ha.ne')=1 := by
  apply Subtype.ext
  change (a:ℂ)/(‖(a:ℂ)‖:ℂ)=1
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  exact div_self (Complex.ofReal_ne_zero.mpr ha.ne')

def normalPhase (r:ℝ) : C(PuncturedDisk r,Circle) where
  toFun w:=phase (w.val:ℂ) w.property
  continuous_toFun:=by
    let v:PuncturedDisk r→ℂ:=fun w=>(w.val:ℂ)
    have hv:Continuous v:=continuous_subtype_val.comp continuous_subtype_val
    apply Continuous.subtype_mk
    exact hv.div (Complex.continuous_ofReal.comp hv.norm)
      (fun w=>Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr w.property))

def polarCoordinates (r:ℝ) : PuncturedDisk r ≃ₜ (Ioc (0:ℝ) r × Circle) where
  toFun w:=(⟨‖(w.val:ℂ)‖,norm_pos_iff.mpr w.property,mem_closedBall_zero_iff.mp w.val.property⟩,
    normalPhase r w)
  invFun p:=⟨⟨(p.1.val:ℂ)*(p.2:ℂ),by
    rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.1.property.1,Circle.norm_coe,mul_one]
    exact p.1.property.2⟩,mul_ne_zero (Complex.ofReal_ne_zero.mpr p.1.property.1.ne') p.2.coe_ne_zero⟩
  left_inv w:=by
    apply Subtype.ext
    apply Subtype.ext
    change (‖(w.val:ℂ)‖:ℂ)*((w.val:ℂ)/(‖(w.val:ℂ)‖:ℂ))=(w.val:ℂ)
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr w.property))
  right_inv p:=by
    apply Prod.ext
    · apply Subtype.ext
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.1.property.1,Circle.norm_coe,mul_one]
    · apply Subtype.ext
      change ((p.1.val:ℂ)*(p.2:ℂ))/(‖(p.1.val:ℂ)*(p.2:ℂ)‖:ℂ)=(p.2:ℂ)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.1.property.1,Circle.norm_coe,mul_one]
      exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr p.1.property.1.ne')
  continuous_toFun:=
    (((continuous_subtype_val.comp continuous_subtype_val).norm).subtype_mk _).prodMk
      (normalPhase r).continuous
  continuous_invFun:=
    (((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _).subtype_mk _

theorem polarCoordinates_norm (r:ℝ) (w:PuncturedDisk r) :
    ((polarCoordinates r w).1:ℝ)=‖(w.val:ℂ)‖ := rfl

theorem polarCoordinates_phase (r:ℝ) (w:PuncturedDisk r) :
    (polarCoordinates r w).2=normalPhase r w := rfl

def normalAngle (r:ℝ) : C(PuncturedDisk r,loopCircle) :=
  (phaseCoordinate.symm:C(Circle,loopCircle)).comp (normalPhase r)

def normalWinding {r:ℝ} {w:PuncturedDisk r} (p:Path w w) : ℤ := by
  let:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
  exact AddCircle.windingNumber
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.map (normalAngle r).continuous)))

def rotatedNormal (r:ℝ) (m:ℤ) (w:PuncturedDisk r) : C(loopCircle,PuncturedDisk r) where
  toFun z:=⟨⟨((phaseCoordinate z)^m:Circle)*(w.val:ℂ),by
    rw [mem_closedBall_zero_iff,norm_mul,Circle.norm_coe,one_mul]
    exact mem_closedBall_zero_iff.mp w.val.property⟩,
    mul_ne_zero (Circle.coe_ne_zero _) w.property⟩
  continuous_toFun:=by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have hrot:Continuous (fun z:loopCircle=>((phaseCoordinate z)^m:Circle)):=
      (continuous_zpow m).comp phaseCoordinate.continuous
    exact ((continuous_subtype_val:Continuous (fun c:Circle=>(c:ℂ))).comp hrot).mul continuous_const

theorem rotatedNormal_coe (r:ℝ) (m:ℤ) (w:PuncturedDisk r) (z:loopCircle) :
    ((rotatedNormal r m w z).val:ℂ)=((phaseCoordinate z)^m:Circle)*(w.val:ℂ) := rfl

theorem normalPhase_rotatedNormal (r:ℝ) (m:ℤ) (w:PuncturedDisk r) (z:loopCircle) :
    normalPhase r (rotatedNormal r m w z)=(phaseCoordinate z)^m*normalPhase r w :=
  phase_unit_mul ((phaseCoordinate z)^m) (w.val:ℂ) w.property

theorem rotatedNormal_zero (r:ℝ) (m:ℤ) (w:PuncturedDisk r) : rotatedNormal r m w 0=w := by
  apply Subtype.ext
  apply Subtype.ext
  simp only [rotatedNormal_coe,phaseCoordinate,AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_zero,one_zpow,Circle.coe_one,one_mul]

def baseCircleLoop : Path (0:loopCircle) 0 := AddCircle.zsmulLoop 1 0 1

theorem baseCircleLoop_apply (t:unitInterval) : baseCircleLoop t=((t:ℝ):loopCircle) := by
  change ((((1:ℤ) • ((t:ℝ)*1)+0:ℝ)):loopCircle)=((t:ℝ):loopCircle)
  simp

def normalRotationLoop (r:ℝ) (m:ℤ) (w:PuncturedDisk r) : Path w w :=
  (baseCircleLoop.map (rotatedNormal r m w).continuous).cast
    (rotatedNormal_zero r m w).symm (rotatedNormal_zero r m w).symm

/-- This is the actual normal component of the proved product twist, not a
new convention assigning an integer to the twist by definition. -/
theorem normalRotationLoop_productTwist (r:ℝ) (hr:0<r) (m:ℤ) (w:PuncturedDisk r) (t:unitInterval) :
    ((normalRotationLoop r m w t).val:ℂ)=
      ((productTwist r hr m (baseCircleLoop t,w.val)).2:ℂ) :=
  (productTwist_normal r hr m (baseCircleLoop t,w.val)).symm

def positivePoint (r a:ℝ) (ha:0<a) (har:a≤r) : PuncturedDisk r :=
  ⟨⟨(a:ℂ),by rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]; exact har⟩,
    Complex.ofReal_ne_zero.mpr ha.ne'⟩

theorem normalPhase_positivePoint (r a:ℝ) (ha:0<a) (har:a≤r) :
    normalPhase r (positivePoint r a ha har)=1 := phase_positive_real a ha

theorem normalAngle_rotatedPositive (r a:ℝ) (ha:0<a) (har:a≤r) (m:ℤ) (z:loopCircle) :
    normalAngle r (rotatedNormal r m (positivePoint r a ha har) z)=m • z := by
  apply phaseCoordinate.injective
  change phaseCoordinate (phaseCoordinate.symm (normalPhase r (rotatedNormal r m (positivePoint r a ha har) z)))=_
  rw [Homeomorph.apply_symm_apply,normalPhase_rotatedNormal,normalPhase_positivePoint,mul_one]
  simpa only [phaseCoordinate,AddCircle.homeomorphCircle_apply] using (AddCircle.toCircle_zsmul z m).symm

/-- The actual normal trajectory of an integer product twist has winding m,
measured in the positive complex normal convention. This does not identify
that convention with an immersed disk's preferred zero longitude. -/
theorem normalWinding_rotation (r a:ℝ) (ha:0<a) (har:a≤r) (m:ℤ) :
    normalWinding (normalRotationLoop r m (positivePoint r a ha har))=m := by
  let:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
  let p:=normalRotationLoop r m (positivePoint r a ha har)
  let f:C(unitInterval,ℝ):=⟨fun t=>(m:ℝ)*(t:ℝ),continuous_const.mul continuous_subtype_val⟩
  have hf:((↑):ℝ→loopCircle) ∘ f=p.map (normalAngle r).continuous := by
    funext t
    change (((m:ℝ)*(t:ℝ):ℝ):loopCircle)=
      normalAngle r (rotatedNormal r m (positivePoint r a ha har) (baseCircleLoop t))
    rw [normalAngle_rotatedPositive,baseCircleLoop_apply]
    rw [←AddCircle.coe_zsmul,zsmul_eq_mul]
  have h:=AddCircle.windingNumber_eq_div (p.map (normalAngle r).continuous) f hf
  have he:(normalWinding p:ℝ)=(m:ℝ):=by
    simpa [normalWinding,f] using h
  exact Int.cast_injective he

/-- Based homotopies of actual punctured-disk loops preserve the integer. -/
theorem normalWinding_homotopic {r:ℝ} {w:PuncturedDisk r} {p q:Path w w}
    (h:p.Homotopic q) : normalWinding p=normalWinding q := by
  let:Fact (0<(1:ℝ)):=⟨zero_lt_one⟩
  have he:=Path.Homotopic.Quotient.eq.mpr (h.map (normalAngle r))
  exact congrArg (fun v=>AddCircle.windingNumber (FundamentalGroup.fromPath v)) he

/-- The same trajectory is the actual finite-child outer-torus twist in
its already fixed angular coordinate, for every number of child kinks. -/
theorem normalRotationLoop_outerTwist (n:ℕ) (m:ℤ)
    (w:PuncturedDisk GlobalSelfPlumbing.normalRadius) (t:unitInterval) :
    ((normalRotationLoop GlobalSelfPlumbing.normalRadius m w t).val:ℂ)=
      ((outerTwist n m ((FiniteOuterCoordinates.circleCoordinate n).symm (baseCircleLoop t),w.val)).2:ℂ) :=
  (outerTwist_normal_parameter n m (baseCircleLoop t) w.val).symm
end Poincare4D.FramingInvariant
