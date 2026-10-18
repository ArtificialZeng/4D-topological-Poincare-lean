import ActualPageStrip
import Poincare4D.PuncturedNormalWinding
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Immediate consumer: the global nonvanishing outside page field, matched
to BOTH whole port circles and the actual closed outside tube strip. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.Round4ActualOutsideCorrection
open Set Metric Topology Function unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing BoundaryPeriodicOutside

abbrev PortCircle := sphere (0:Plane) portRadius
abbrev Strip (d : ℝ) := I × Icc (-d) d

private def leftBase (v : PortCircle) : outsideBase :=
  ⟨1+(v:Plane), by simpa only [GlobalSelfPlumbing.center, Bool.false_eq_true, ite_false] using
    innerPort_mem_outsideBase false v⟩
private def rightBase (v : PortCircle) : outsideBase :=
  ⟨-1+(v:Plane), by simpa only [GlobalSelfPlumbing.center, ite_true] using
    innerPort_mem_outsideBase true v⟩

private def leftReal (negative : Bool) (z : Plane) : ℝ :=
  BoundaryPeriodicLocal.epsilon negative * Complex.arg (z+1)
private def rightReal (negative : Bool) (z : Plane) : ℝ :=
  BoundaryPeriodicLocal.epsilon negative * (Real.pi+Complex.arg (1-z))
private def stripReal (negative : Bool) {d : ℝ} (p : Strip d) : ℝ :=
  BoundaryPeriodicFamily.normalAngle negative p.1 p.2 0 -
    BoundaryPeriodicLocal.phaseConstant negative +
    BoundaryPeriodicLocal.epsilon negative *
      (Complex.arg (gamma p.1 p.2-1)+Complex.arg (gamma p.1 p.2+1))

private theorem arg_direction {d : ℝ} (hdw : d < BoundaryPeriodicFamily.width)
    (u : Icc (-d) d) :
    Complex.arg (portRadius • direction u) = Real.pi/2+(u:ℝ)/2 := by
  have hdg := hdw.trans BoundaryPeriodicFamily.width_lt_local
  have hu : |(u:ℝ)| < 1/8 := by
    exact (abs_le.mpr u.property).trans_lt (by
      norm_num [BoundaryPeriodicLocal.gap,portRadius,normalRadius] at hdg ⊢
      exact hdg)
  have hangle : Real.pi/2+(u:ℝ)/2 ∈ Ioc (-Real.pi) Real.pi := by
    have h := abs_lt.mp hu
    have hp : 2 ≤ Real.pi := by
      have h := Real.sin_le (x:=Real.pi/2) Real.pi_div_two_pos.le
      rw [Real.sin_pi_div_two] at h
      linarith
    constructor <;> linarith
  have he : direction u = Complex.cos ((Real.pi/2+(u:ℝ)/2):ℝ) +
      Complex.sin ((Real.pi/2+(u:ℝ)/2):ℝ)*Complex.I := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp only [direction_re,direction_im,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      Real.cos_add,Real.sin_add,Real.cos_pi_div_two,Real.sin_pi_div_two,
      zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero,sub_zero,zero_sub]
  rw [he, Complex.real_smul]
  exact Complex.arg_mul_cos_add_sin_mul_I (by norm_num : (0:ℝ)<portRadius) hangle

private theorem strip_left {d : ℝ} (hdw : d < BoundaryPeriodicFamily.width)
    (negative : Bool) (u : Icc (-d) d) :
    stripReal negative ((0:I),u) = leftReal negative (gamma 0 u) := by
  have ha : Complex.arg (gamma 0 u-1) = Real.pi/2+(u:ℝ)/2 := by
    rw [gamma_zero, add_sub_cancel_left]
    exact arg_direction hdw u
  dsimp only [stripReal,leftReal]
  simp only [Set.Icc.coe_zero]
  rw [ha]
  cases negative <;>
    dsimp [BoundaryPeriodicFamily.normalAngle, smoothstep,
      BoundaryPeriodicLocal.epsilon,BoundaryPeriodicLocal.phaseConstant] <;> ring

private theorem strip_right {d : ℝ} (hdw : d < BoundaryPeriodicFamily.width)
    (hup : ∀ p : Strip d, 0 < (gamma p.1 p.2).im)
    (negative : Bool) (u : Icc (-d) d) :
    stripReal negative ((1:I),u) = rightReal negative (gamma 1 u) := by
  have ha : Complex.arg (gamma 1 u+1) = Real.pi/2-(u:ℝ)/2 := by
    rw [gamma_one, show -1+portRadius • direction (-(u:ℝ))+1 =
      portRadius • direction (-(u:ℝ)) by abel]
    have hn : -(u:ℝ) ∈ Icc (-d) d := ⟨by linarith [u.property.2], by linarith [u.property.1]⟩
    simpa only [neg_div, sub_eq_add_neg] using arg_direction hdw ⟨-(u:ℝ),hn⟩
  have hb : Real.pi+Complex.arg (1-gamma 1 u) = Complex.arg (gamma 1 u-1) := by
    have h := Complex.arg_neg_eq_arg_sub_pi_of_im_pos
      (x:=gamma 1 u-1) (by simpa using hup ((1:I),u))
    rw [show -(gamma 1 u-1)=1-gamma 1 u by abel] at h
    linarith
  dsimp only [stripReal,rightReal]
  simp only [Set.Icc.coe_one]
  rw [ha,hb]
  cases negative <;>
    dsimp [BoundaryPeriodicFamily.normalAngle, smoothstep,
      BoundaryPeriodicLocal.epsilon,BoundaryPeriodicLocal.phaseConstant] <;> ring

private theorem continuous_left_real (negative : Bool) :
    Continuous (fun v : PortCircle => leftReal negative (leftBase v)) := by
  apply continuous_const.mul
  apply continuous_iff_continuousAt.mpr
  intro v
  apply (Complex.continuousAt_arg ?_).comp
    ((continuous_const.add continuous_subtype_val).add continuous_const).continuousAt
  apply Or.inl
  change 0 < (1+(v:Plane)+1).re
  have h := (Complex.abs_re_le_norm (v:Plane)).trans_eq
    (mem_sphere_zero_iff_norm.mp v.property)
  have hv := (le_abs_self (v:Plane).re).trans h
  have hl := (neg_le_neg h).trans (neg_abs_le (v:Plane).re)
  norm_num [portRadius] at *
  linarith

private theorem continuous_right_real (negative : Bool) :
    Continuous (fun v : PortCircle => rightReal negative (rightBase v)) := by
  apply continuous_const.mul
  apply continuous_const.add
  apply continuous_iff_continuousAt.mpr
  intro v
  apply (Complex.continuousAt_arg ?_).comp
    (continuous_const.sub (continuous_const.add continuous_subtype_val)).continuousAt
  apply Or.inl
  change 0 < (1-(-1+(v:Plane))).re
  have h := (Complex.abs_re_le_norm (v:Plane)).trans_eq
    (mem_sphere_zero_iff_norm.mp v.property)
  have hv := (le_abs_self (v:Plane).re).trans h
  norm_num [portRadius] at *
  linarith

private theorem continuous_strip_real {d : ℝ}
    (hup : ∀ p : Strip d, 0 < (gamma p.1 p.2).im) (negative : Bool) :
    Continuous (stripReal negative : Strip d → ℝ) := by
  have hg : Continuous (fun p : Strip d => gamma p.1 p.2) :=
    continuous_gamma.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have ha : Continuous (fun p : Strip d => Complex.arg (gamma p.1 p.2-1)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (Complex.continuousAt_arg (Or.inr (by simpa using (hup p).ne'))).comp
      (hg.sub continuous_const).continuousAt
  have hb : Continuous (fun p : Strip d => Complex.arg (gamma p.1 p.2+1)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (Complex.continuousAt_arg (Or.inr (by simpa using (hup p).ne'))).comp
      (hg.add continuous_const).continuousAt
  have hn : Continuous (fun p : Strip d =>
      BoundaryPeriodicFamily.normalAngle negative p.1 p.2 0) := by
    unfold BoundaryPeriodicFamily.normalAngle smoothstep
    fun_prop
  exact (hn.sub continuous_const).add (continuous_const.mul (ha.add hb))

private def portDirection (u : ℝ) : PortCircle :=
  ⟨portRadius • direction u, by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤portRadius),
      norm_direction,mul_one]⟩

private theorem left_ne_right (v w : PortCircle) :
    (leftBase v:Plane) ≠ (rightBase w:Plane) := by
  intro he
  have he2 : (2:Plane) = (w:Plane)-(v:Plane) := by
    change 1+(v:Plane) = -1+(w:Plane) at he
    linear_combination he
  have h := norm_sub_le (w:Plane) (v:Plane)
  rw [← he2, mem_sphere_zero_iff_norm.mp w.property,
    mem_sphere_zero_iff_norm.mp v.property] at h
  norm_num [portRadius] at h

private theorem strip_meets_left {d : ℝ}
    (hstrict : ∀ (t : I) (u : Icc (-d) d), (t:ℝ) ∈ Ioo 0 1 →
      gamma t u ∈ BoundaryOutsideFlowbox.baseSet)
    (p : Strip d) (v : PortCircle)
    (he : gamma p.1 p.2 = (leftBase v:Plane)) : p.1 = 0 := by
  by_cases h0 : p.1=0
  · exact h0
  by_cases h1 : p.1=1
  · have he' : gamma 1 p.2 = (leftBase v:Plane) := by simpa only [h1,Set.Icc.coe_one] using he
    exact (left_ne_right v (portDirection (-(p.2:ℝ))))
      (he'.symm.trans (gamma_one p.2)) |>.elim
  have ht0 : (p.1:ℝ) ≠ 0 := fun h => h0 (Subtype.ext h)
  have ht1 : (p.1:ℝ) ≠ 1 := fun h => h1 (Subtype.ext h)
  have ht : (p.1:ℝ) ∈ Ioo 0 1 := by
    exact ⟨lt_of_le_of_ne p.1.property.1 (Ne.symm ht0),
      lt_of_le_of_ne p.1.property.2 ht1⟩
  have h := (hstrict p.1 p.2 ht).2.1
  rw [he,dist_eq_norm] at h
  change portRadius < ‖1+(v:Plane)-1‖ at h
  rw [add_sub_cancel_left,mem_sphere_zero_iff_norm.mp v.property] at h
  exact h.false.elim

private theorem strip_meets_right {d : ℝ}
    (hstrict : ∀ (t : I) (u : Icc (-d) d), (t:ℝ) ∈ Ioo 0 1 →
      gamma t u ∈ BoundaryOutsideFlowbox.baseSet)
    (p : Strip d) (v : PortCircle)
    (he : gamma p.1 p.2 = (rightBase v:Plane)) : p.1 = 1 := by
  by_cases h1 : p.1=1
  · exact h1
  by_cases h0 : p.1=0
  · have he' : gamma 0 p.2 = (rightBase v:Plane) := by simpa only [h0,Set.Icc.coe_zero] using he
    exact (left_ne_right (portDirection p.2) v)
      ((gamma_zero p.2).symm.trans he') |>.elim
  have ht0 : (p.1:ℝ) ≠ 0 := fun h => h0 (Subtype.ext h)
  have ht1 : (p.1:ℝ) ≠ 1 := fun h => h1 (Subtype.ext h)
  have ht : (p.1:ℝ) ∈ Ioo 0 1 := by
    exact ⟨lt_of_le_of_ne p.1.property.1 (Ne.symm ht0),
      lt_of_le_of_ne p.1.property.2 ht1⟩
  have h := (hstrict p.1 p.2 ht).2.2
  rw [he,dist_eq_norm] at h
  change portRadius < ‖-1+(v:Plane)-(-1)‖ at h
  rw [add_sub_cancel_left,mem_sphere_zero_iff_norm.mp v.property] at h
  exact h.false.elim

/- Immediate consumer: `exists_real_correction`. The closed-set data and its
full intersection compatibilities are constructed BEFORE invoking Tietze. -/
private def dataBase {d : ℝ} (hb : ∀ p : Strip d, gamma p.1 p.2 ∈ outsideBase) :
    (PortCircle ⊕ PortCircle) ⊕ Strip d → outsideBase :=
  Sum.elim (Sum.elim leftBase rightBase) (fun p => ⟨gamma p.1 p.2,hb p⟩)

private def dataReal (negative : Bool) (d : ℝ) :
    (PortCircle ⊕ PortCircle) ⊕ Strip d → ℝ :=
  Sum.elim (Sum.elim (fun v => leftReal negative (leftBase v))
    (fun v => rightReal negative (rightBase v))) (stripReal negative)

private theorem continuous_dataBase {d : ℝ}
    (hb : ∀ p : Strip d, gamma p.1 p.2 ∈ outsideBase) : Continuous (dataBase hb) := by
  apply Continuous.sumElim
  · exact Continuous.sumElim ((continuous_const.add continuous_subtype_val).subtype_mk _)
      ((continuous_const.add continuous_subtype_val).subtype_mk _)
  · exact (continuous_gamma.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _

private theorem continuous_dataReal {d : ℝ}
    (hup : ∀ p : Strip d, 0 < (gamma p.1 p.2).im) (negative : Bool) :
    Continuous (dataReal negative d) :=
  Continuous.sumElim (Continuous.sumElim (continuous_left_real negative)
    (continuous_right_real negative)) (continuous_strip_real hup negative)

private theorem data_fibers {d : ℝ} (hdw : d < BoundaryPeriodicFamily.width)
    (hb : ∀ p : Strip d, gamma p.1 p.2 ∈ outsideBase)
    (hi : Injective (fun p : Strip d => gamma p.1 p.2))
    (hup : ∀ p : Strip d, 0 < (gamma p.1 p.2).im)
    (hs : ∀ (t : I) (u : Icc (-d) d), (t:ℝ) ∈ Ioo 0 1 →
      gamma t u ∈ BoundaryOutsideFlowbox.baseSet) (negative : Bool) :
    FactorsThrough (dataReal negative d) (dataBase hb) := by
  intro x y hxy
  have he := congrArg (fun z : outsideBase => (z:Plane)) hxy
  cases x with
  | inl x =>
    cases x with
    | inl v =>
      cases y with
      | inl y =>
        cases y with
        | inl w => exact congrArg (leftReal negative) he
        | inr w => exact (left_ne_right v w he).elim
      | inr p =>
        have ht := strip_meets_left hs p v he.symm
        rcases p with ⟨t,u⟩
        dsimp at ht
        subst t
        change leftReal negative (leftBase v) = stripReal negative ((0:I),u)
        rw [strip_left hdw]
        exact congrArg (leftReal negative) he
    | inr v =>
      cases y with
      | inl y =>
        cases y with
        | inl w => exact (left_ne_right w v he.symm).elim
        | inr w => exact congrArg (rightReal negative) he
      | inr p =>
        have ht := strip_meets_right hs p v he.symm
        rcases p with ⟨t,u⟩
        dsimp at ht
        subst t
        change rightReal negative (rightBase v) = stripReal negative ((1:I),u)
        rw [strip_right hdw hup]
        exact congrArg (rightReal negative) he
  | inr p =>
    cases y with
    | inl y =>
      cases y with
      | inl v =>
        have ht := strip_meets_left hs p v he
        rcases p with ⟨t,u⟩
        dsimp at ht
        subst t
        change stripReal negative ((0:I),u) = leftReal negative (leftBase v)
        rw [strip_left hdw]
        exact congrArg (leftReal negative) he
      | inr v =>
        have ht := strip_meets_right hs p v he
        rcases p with ⟨t,u⟩
        dsimp at ht
        subst t
        change stripReal negative ((1:I),u) = rightReal negative (rightBase v)
        rw [strip_right hdw hup]
        exact congrArg (rightReal negative) he
    | inr q => exact congrArg (stripReal negative) (hi he)

/-- A genuine continuous real correction on the ENTIRE actual pair of pants.
Both complete inner circles and the entire closed strip are matched; the
negative-hole branch and all strip/port intersections were proved above. -/
theorem exists_real_correction {d : ℝ} (hdw : d < BoundaryPeriodicFamily.width)
    (hb : ∀ p : Strip d, gamma p.1 p.2 ∈ outsideBase)
    (hi : IsClosedEmbedding (fun p : Strip d => gamma p.1 p.2))
    (hup : ∀ p : Strip d, 0 < (gamma p.1 p.2).im)
    (hs : ∀ (t : I) (u : Icc (-d) d), (t:ℝ) ∈ Ioo 0 1 →
      gamma t u ∈ BoundaryOutsideFlowbox.baseSet) (negative : Bool) :
    ∃ h : C(outsideBase,ℝ),
      (∀ v : PortCircle, h (leftBase v) = leftReal negative (leftBase v)) ∧
      (∀ v : PortCircle, h (rightBase v) = rightReal negative (rightBase v)) ∧
      (∀ p : Strip d, h ⟨gamma p.1 p.2,hb p⟩ = stripReal negative p) := by
  let K := range (dataBase hb)
  let b : C((PortCircle ⊕ PortCircle) ⊕ Strip d,K) :=
    ⟨fun x => ⟨dataBase hb x,mem_range_self x⟩,
      (continuous_dataBase hb).subtype_mk _⟩
  have hq : IsQuotientMap b := IsQuotientMap.of_surjective_continuous
    (by rintro ⟨z,x,rfl⟩; exact ⟨x,rfl⟩) b.continuous
  let g : C(K,ℝ) := hq.lift ⟨dataReal negative d,continuous_dataReal hup negative⟩
    (fun _ _ he => data_fibers hdw hb hi.injective hup hs negative
      (congrArg Subtype.val he))
  have hK : IsClosed K := (isCompact_range (continuous_dataBase hb)).isClosed
  obtain ⟨h,hh⟩ := g.exists_restrict_eq hK
  have he (x : (PortCircle ⊕ PortCircle) ⊕ Strip d) :
      h (dataBase hb x) = dataReal negative d x := by
    have h₁ := ContinuousMap.congr_fun hh (b x)
    have h₂ := ContinuousMap.congr_fun (hq.lift_comp
      ⟨dataReal negative d,continuous_dataReal hup negative⟩
      (fun _ _ he => data_fibers hdw hb hi.injective hup hs negative
        (congrArg Subtype.val he))) x
    exact h₁.trans h₂
  exact ⟨h,fun v => he (.inl (.inl v)), fun v => he (.inl (.inr v)),
    fun p => he (.inr p)⟩

end Poincare4D.Round4ActualOutsideCorrection
