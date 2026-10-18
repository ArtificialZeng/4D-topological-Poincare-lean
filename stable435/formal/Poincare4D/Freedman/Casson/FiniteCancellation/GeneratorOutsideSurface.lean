import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorSeifertPhase
import Poincare4D.PuncturedNormalWinding

/-! The entire outside pair-of-pants phase, not just a local generator
ribbon. The outer boundary is prescribed simultaneously with both complete
ports and the whole literal ribbon. This is not yet the compressed disk in
the filled boundary. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorOutsideSurface
open Set Metric Topology ContinuousMap
open GlobalSelfPlumbing GlobalPlumbingBoundaryDefs BoundaryPeriodicLocal
open GeneratorSeifertPhase FramingInvariant

abbrev OuterCircle := sphere (0 : Plane) 3

def residual (z : OuterCircle) : Plane := 1 - 1 / (z : Plane)^2

private theorem outer_ne_zero (z : OuterCircle) : (z : Plane) ≠ 0 := by
  have h := mem_sphere_zero_iff_norm.mp z.property
  exact norm_ne_zero_iff.mp (by rw [h]; norm_num)

private theorem residual_slit (z : OuterCircle) : residual z ∈ Complex.slitPlane := by
  have hn : ‖1 / (z : Plane)^2‖ = (1 / 9 : ℝ) := by
    rw [norm_div,norm_one,norm_pow,mem_sphere_zero_iff_norm.mp z.property]
    norm_num
  have hre := (le_abs_self (1 / (z : Plane)^2).re).trans (Complex.abs_re_le_norm _)
  rw [hn] at hre
  apply Or.inl
  change 0 < (1 - 1 / (z : Plane)^2).re
  simp only [Complex.sub_re,Complex.one_re]
  linarith

private theorem continuous_residual : Continuous residual := by
  exact continuous_const.sub (continuous_const.div (continuous_subtype_val.pow 2)
    (fun z => pow_ne_zero 2 (outer_ne_zero z)))

def outerCorrection (negative : Bool) : C(OuterCircle,ℝ) where
  toFun z := -phaseConstant negative + epsilon negative * Complex.arg (residual z)
  continuous_toFun := by
    apply continuous_const.add
    apply continuous_const.mul
    exact continuous_iff_continuousAt.mpr fun z =>
      ContinuousAt.comp (f := residual) (Complex.continuousAt_arg (residual_slit z))
        continuous_residual.continuousAt

private theorem correctionMap_norm_lt_three (x : CorrectionSource) : ‖correctionMap x‖ < 3 := by
  rcases x with p | ⟨b,z⟩
  · exact GeneratorOutsideRibbon.ribbon_norm_lt_three p
  · have hd := mem_sphere.mp z.property
    have ht := norm_add_le ((z : Plane) - center b) (center b)
    rw [sub_add_cancel,norm_center,← dist_eq_norm,hd] at ht
    change ‖(z : Plane)‖ < 3
    exact ht.trans_lt (by norm_num [portRadius])

/-- All boundary phase data are imposed at once. The REAL outer correction
has winding zero and is prescribed pointwise, rather than inferred from an
integer index comparison. -/
theorem exists_marked_real_correction (negative : Bool) : ∃ H : C(Plane,ℝ),
    (∀ p : GeneratorOutsideRibbon.Source,
      H (GeneratorOutsideRibbon.ribbon p) = ribbonCorrection negative p) ∧
    (∀ b (z : sphere (center b) portRadius), H z = portCorrection negative b z) ∧
    (∀ z : OuterCircle, H z = outerCorrection negative z) := by
  obtain ⟨H0,hR,hP⟩ := exists_real_correction negative
  let T := CorrectionSource ⊕ OuterCircle
  let m : C(T,Plane) := ⟨Sum.elim correctionMap Subtype.val,
    correctionMap.continuous.sumElim continuous_subtype_val⟩
  let v : C(T,ℝ) := ⟨Sum.elim (H0.comp correctionMap) (outerCorrection negative),
    (H0.comp correctionMap).continuous.sumElim (outerCorrection negative).continuous⟩
  have hf : ∀ x y : T, m x = m y → v x = v y := by
    intro x y h
    rcases x with x | x <;> rcases y with y | y
    · exact congrArg H0 h
    · have hn := correctionMap_norm_lt_three x
      change correctionMap x = (y : Plane) at h
      rw [h,mem_sphere_zero_iff_norm.mp y.property] at hn
      exact (lt_irrefl 3 hn).elim
    · have hn := correctionMap_norm_lt_three y
      change (x : Plane) = correctionMap y at h
      rw [← h,mem_sphere_zero_iff_norm.mp x.property] at hn
      exact (lt_irrefl 3 hn).elim
    · exact congrArg (outerCorrection negative) (Subtype.ext h)
  let S : Set Plane := range m
  have hS : IsClosed S := isCompact_range m.continuous |>.isClosed
  let q : T → S := fun x => ⟨m x,mem_range_self x⟩
  have hc : Continuous q := m.continuous.subtype_mk _
  have hs : Function.Surjective q := by
    rintro ⟨z,x,rfl⟩
    exact ⟨x,rfl⟩
  have hq : IsQuotientMap q := hc.isClosedMap.isQuotientMap hc hs
  let g : S → ℝ := fun z => v (hs z).choose
  have hg : ∀ x, g (q x) = v x := by
    intro x
    exact hf _ _ (congrArg Subtype.val ((hs (q x)).choose_spec))
  have hgc : Continuous g := hq.continuous_iff.mpr (by
    have he : g ∘ q = v := funext hg
    rw [he]
    exact v.continuous)
  obtain ⟨H,hH⟩ := (⟨g,hgc⟩ : C(S,ℝ)).exists_restrict_eq hS
  have hval : ∀ x : T, H (m x) = v x := by
    intro x
    exact (congrArg (fun f : C(S,ℝ) => f (q x)) hH).trans (hg x)
  refine ⟨H,?_,?_,?_⟩
  · intro p
    exact (hval (Sum.inl (Sum.inl p))).trans (hR p)
  · intro b z
    exact (hval (Sum.inl (Sum.inr ⟨b,z⟩))).trans (hP b z)
  · intro z
    exact hval (Sum.inr z)

private theorem phase_eq_exp_arg (z : Plane) (hz : z ≠ 0) :
    phase z hz = Circle.exp (Complex.arg z) := by
  apply Subtype.ext
  change z / (‖z‖ : Plane) = Complex.exp (Complex.arg z * Complex.I)
  apply (div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))).mpr
  simpa only [mul_comm] using (Complex.norm_mul_exp_arg_mul_I z).symm

private theorem phase_mul (z w : Plane) (hz : z ≠ 0) (hw : w ≠ 0) :
    phase (z*w) (mul_ne_zero hz hw) = phase z hz * phase w hw := by
  apply Subtype.ext
  change (z*w)/(‖z*w‖:Plane)=(z/(‖z‖:Plane))*(w/(‖w‖:Plane))
  rw [norm_mul,Complex.ofReal_mul]
  exact (div_mul_div_comm z (‖z‖:Plane) w (‖w‖:Plane)).symm

private theorem outside_factor_ne (z : outsideBase) (b : Bool) : (z : Plane) - center b ≠ 0 := by
  intro he
  have hz : (z : Plane) ∈ ball (center b) portRadius := by
    rw [sub_eq_zero.mp he]
    exact mem_ball_self (by norm_num : 0 < portRadius)
  cases b
  · exact z.property.2 (Or.inl hz)
  · exact z.property.2 (Or.inr hz)

def factorPhase (b : Bool) : C(outsideBase,Circle) where
  toFun z := phase ((z : Plane)-center b) (outside_factor_ne z b)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.sub continuous_const).div
      (Complex.continuous_ofReal.comp ((continuous_subtype_val.sub continuous_const).norm))
      (fun z => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (outside_factor_ne z b)))

def realCorrection (negative : Bool) : C(Plane,ℝ) := (exists_marked_real_correction negative).choose

theorem realCorrection_ribbon (negative : Bool) (p : GeneratorOutsideRibbon.Source) :
    realCorrection negative (GeneratorOutsideRibbon.ribbon p) = ribbonCorrection negative p :=
  (exists_marked_real_correction negative).choose_spec.1 p

theorem realCorrection_port (negative b : Bool) (z : sphere (center b) portRadius) :
    realCorrection negative z = portCorrection negative b z :=
  (exists_marked_real_correction negative).choose_spec.2.1 b z

theorem realCorrection_outer (negative : Bool) (z : OuterCircle) :
    realCorrection negative z = outerCorrection negative z :=
  (exists_marked_real_correction negative).choose_spec.2.2 z

/-- This phase is defined continuously on every point of the ACTUAL
outside pair of pants. -/
def surfacePhase (negative : Bool) : C(outsideBase,Circle) where
  toFun z := Circle.exp (realCorrection negative z + phaseConstant negative) *
    (if negative then factorPhase false z * factorPhase true z
      else (factorPhase false z * factorPhase true z)⁻¹)
  continuous_toFun := by
    cases negative
    · change Continuous (fun z : outsideBase =>
        Circle.exp (realCorrection false z + phaseConstant false) *
          (factorPhase false z * factorPhase true z)⁻¹)
      exact (Circle.exp.continuous.comp
        (((realCorrection false).continuous.comp continuous_subtype_val).add continuous_const)).mul
        (((factorPhase false).continuous.mul (factorPhase true).continuous).inv)
    · change Continuous (fun z : outsideBase =>
        Circle.exp (realCorrection true z + phaseConstant true) *
          (factorPhase false z * factorPhase true z))
      exact (Circle.exp.continuous.comp
        (((realCorrection true).continuous.comp continuous_subtype_val).add continuous_const)).mul
        ((factorPhase false).continuous.mul (factorPhase true).continuous)

private theorem surfacePhase_angle (negative : Bool) (z : outsideBase) :
    surfacePhase negative z = Circle.exp (realCorrection negative z + phaseConstant negative -
      epsilon negative * (Complex.arg ((z:Plane)-1)+Complex.arg ((z:Plane)+1))) := by
  have hm := phase_eq_exp_arg ((z:Plane)-center false) (outside_factor_ne z false)
  have hp := phase_eq_exp_arg ((z:Plane)-center true) (outside_factor_ne z true)
  change factorPhase false z = _ at hm
  change factorPhase true z = _ at hp
  simp only [GlobalSelfPlumbing.center, Bool.false_eq_true,ite_false,ite_true,sub_neg_eq_add] at hm hp
  change Circle.exp (realCorrection negative z + phaseConstant negative) *
    (if negative then factorPhase false z * factorPhase true z
      else (factorPhase false z * factorPhase true z)⁻¹) = _
  rw [hm,hp]
  cases negative
  · simp only [Bool.false_eq_true,ite_false,epsilon,one_mul]
    rw [← Circle.exp_add,← Circle.exp_neg,← Circle.exp_add]
    congr 1
  · simp only [ite_true,epsilon,neg_one_mul,sub_neg_eq_add]
    rw [← Circle.exp_add,← Circle.exp_add]

/-- Complete equality on the literal transverse ribbon, including both
closed port faces. -/
theorem surfacePhase_ribbon (negative : Bool) (p : GeneratorOutsideRibbon.Source)
    (hz : GeneratorOutsideRibbon.ribbon p ∈ outsideBase) :
    surfacePhase negative ⟨GeneratorOutsideRibbon.ribbon p,hz⟩ =
      Circle.exp (BoundaryPeriodicFamily.normalAngle negative p.1 p.2 0) := by
  rw [surfacePhase_angle,realCorrection_ribbon]
  congr 1
  dsimp [ribbonCorrection]
  ring


def outerBase (z : OuterCircle) : outsideBase :=
  (outerMarkOutside (z,GlobalPlumbingCore.normalZero)).1

private theorem phase_product_outer (z : OuterCircle) :
    factorPhase false (outerBase z) * factorPhase true (outerBase z) =
      (phase (z : Plane) (outer_ne_zero z))^2 * Circle.exp (Complex.arg (residual z)) := by
  have hf : (z : Plane)-1 ≠ 0 := by
    simpa [outerBase,outerMarkOutside,GlobalSelfPlumbing.center] using outside_factor_ne (outerBase z) false
  have hg : (z : Plane)+1 ≠ 0 := by
    simpa [outerBase,outerMarkOutside,GlobalSelfPlumbing.center,sub_neg_eq_add] using outside_factor_ne (outerBase z) true
  have hq := Complex.slitPlane_ne_zero (residual_slit z)
  have hp : (z : Plane)^2 ≠ 0 := pow_ne_zero 2 (outer_ne_zero z)
  have he : ((z : Plane)-1)*((z : Plane)+1) = (z : Plane)^2 * residual z := by
    dsimp [residual]
    field_simp [outer_ne_zero z]
    ring
  simp only [factorPhase,ContinuousMap.coe_mk,GlobalSelfPlumbing.center,
    Bool.false_eq_true,ite_false,ite_true,sub_neg_eq_add]
  change phase ((z : Plane)-1) hf * phase ((z : Plane)+1) hg = _
  rw [← phase_mul _ _ hf hg]
  have hephase : phase (((z : Plane)-1)*((z : Plane)+1)) (mul_ne_zero hf hg) =
      phase ((z : Plane)^2 * residual z) (mul_ne_zero hp hq) := by
    congr 1
  rw [hephase,phase_mul _ _ hp hq,phase_eq_exp_arg (residual z)]
  have hsquare : phase ((z : Plane)^2) hp = (phase (z : Plane) (outer_ne_zero z))^2 := by
    simpa only [pow_two] using phase_mul (z : Plane) (z : Plane) (outer_ne_zero z) (outer_ne_zero z)
  rw [hsquare]

/-- The normal direction on every original outer-boundary point is exactly
power -2 epsilon, not merely a freely homotopic loop. -/
theorem surfacePhase_outer (negative : Bool) (z : OuterCircle) :
    surfacePhase negative (outerBase z) =
      (phase (z : Plane) (outer_ne_zero z)) ^ (if negative then (2 : ℤ) else -2) := by
  have he : realCorrection negative z + phaseConstant negative =
      epsilon negative * Complex.arg (residual z) := by
    rw [realCorrection_outer]
    change -phaseConstant negative + epsilon negative * Complex.arg (residual z) +
      phaseConstant negative = _
    ring
  change Circle.exp (realCorrection negative z + phaseConstant negative) *
    (if negative then factorPhase false (outerBase z) * factorPhase true (outerBase z)
      else (factorPhase false (outerBase z) * factorPhase true (outerBase z))⁻¹) = _
  rw [he,phase_product_outer]
  cases negative
  · simp only [Bool.false_eq_true,ite_false,epsilon,one_mul,zpow_neg,zpow_ofNat]
    simp [mul_inv_rev,mul_comm,mul_left_comm]
  · simp only [ite_true,epsilon,neg_one_mul,Circle.exp_neg,zpow_ofNat]
    simp [mul_comm,mul_assoc]

def ribbonParameter (u : closedBall (0 : ℝ) GeneratorOutsideRibbon.radius) :
    BoundaryPeriodicFamily.Transverse :=
  (⟨u,by
    have hu := mem_closedBall_zero_iff.mp u.property
    rw [Real.norm_eq_abs] at hu
    exact abs_lt.mp (hu.trans_lt GeneratorOutsideRibbon.radius_lt_width)⟩,0)

def ribbonBase (p : GeneratorOutsideRibbon.Source) : outsideBase :=
  (BoundaryPeriodicFamily.outsidePoint false p.1 (ribbonParameter p.2)).1

/-- A genuine graph in the literal plumbing boundary, defined on every
point of the complete outside pair of pants. -/
def outsideSurface (negative : Bool) : C(outsideBase,BoundarySpace negative) where
  toFun z := ⟨outsideInclusion negative (z,⟨normalRadius • (surfacePhase negative z : Plane),by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ normalRadius),
      Circle.norm_coe,mul_one]⟩),by
    rw [outsideInclusion_mem_iff]
    intro h
    have hn : ‖normalRadius • (surfacePhase negative z : Plane)‖ = normalRadius := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ normalRadius),Circle.norm_coe,mul_one]
    have hlt := h.2
    change ‖normalRadius • (surfacePhase negative z : Plane)‖ < normalRadius at hlt
    rw [hn] at hlt
    exact (lt_irrefl normalRadius) hlt⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (isClosedEmbedding_outsideInclusion negative).continuous.comp
    have hc : Continuous (fun z : outsideBase => normalRadius • (surfacePhase negative z : Plane)) :=
      (show Continuous (fun z : outsideBase => (surfacePhase negative z : Plane)) from
        continuous_subtype_val.comp (surfacePhase negative).continuous).const_smul (normalRadius : ℝ)
    exact continuous_id.prodMk (hc.subtype_mk _)

theorem isClosedEmbedding_outsideSurface (negative : Bool) :
    IsClosedEmbedding (outsideSurface negative) := by
  apply (outsideSurface negative).continuous.isClosedEmbedding
  intro z w h
  have he := (isClosedEmbedding_outsideInclusion negative).injective (congrArg Subtype.val h)
  exact congrArg Prod.fst he

/-- The graph contains the whole prescribed actual outside ribbon, with
its actual time and complete closed real transverse parameter unchanged. -/
theorem outsideSurface_ribbon (negative : Bool) (p : GeneratorOutsideRibbon.Source) :
    outsideSurface negative (ribbonBase p) =
      BoundaryPeriodicFamily.outsideFamily negative (p.1,ribbonParameter p.2) := by
  apply Subtype.ext
  apply congrArg (outsideInclusion negative)
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change normalRadius • (surfacePhase negative (ribbonBase p) : Plane) =
      normalRadius • (Circle.exp (BoundaryPeriodicFamily.normalAngle negative p.1 p.2 0) : Plane)
    apply congrArg (fun c : Circle => normalRadius • (c : Plane))
    exact surfacePhase_ribbon negative p (ribbonBase p).property


def portBase (b : Bool) (z : sphere (center b) portRadius) : outsideBase :=
  ⟨z,by
    have hz : (z : Plane)-center b ∈ sphere (0 : Plane) portRadius := by
      simpa only [mem_sphere_zero_iff_norm,← dist_eq_norm] using mem_sphere.mp z.property
    have h := innerPort_mem_outsideBase b ⟨(z : Plane)-center b,hz⟩
    simpa only [add_sub_cancel] using h⟩

private theorem exp_pi_arg (z : Plane) (hz : z ≠ 0) :
    Circle.exp (Real.pi + Complex.arg z) = phase (-z) (neg_ne_zero.mpr hz) := by
  apply Subtype.ext
  rw [Circle.coe_exp,Complex.ofReal_add,add_mul,Complex.exp_add,Complex.exp_pi_mul_I]
  change -1 * Complex.exp (Complex.arg z * Complex.I) = (-z)/(‖-z‖:Plane)
  rw [norm_neg,neg_div,neg_one_mul]
  exact congrArg Neg.neg (congrArg Subtype.val (phase_eq_exp_arg z hz)).symm

private theorem circle_cancel_inverse (a b c : Circle) : a*c*(a*b)⁻¹ = c*b⁻¹ := by
  rw [mul_inv_rev]
  calc
    a*c*(b⁻¹*a⁻¹) = c*(a*a⁻¹)*b⁻¹ := by ac_rfl
    _ = c*b⁻¹ := by simp

private theorem circle_cancel_direct (a b c : Circle) : a⁻¹*c*(a*b) = c*b := by
  calc
    a⁻¹*c*(a*b) = c*(a⁻¹*a)*b := by ac_rfl
    _ = c*b := by simp

/-- On each WHOLE hole circle the outside graph has exactly the Hopf
annulus phase, including the second sheet's signed interchange. -/
theorem surfacePhase_port (negative b : Bool) (z : sphere (center b) portRadius) :
    surfacePhase negative (portBase b z) = Circle.exp (phaseConstant negative) *
      (if negative then phase ((z : Plane)-center b) (outside_factor_ne (portBase b z) b)
        else (phase ((z : Plane)-center b) (outside_factor_ne (portBase b z) b))⁻¹) := by
  have hf := phase_eq_exp_arg ((z:Plane)-center false) (outside_factor_ne (portBase b z) false)
  have hg := phase_eq_exp_arg ((z:Plane)-center true) (outside_factor_ne (portBase b z) true)
  change factorPhase false (portBase b z) = _ at hf
  change factorPhase true (portBase b z) = _ at hg
  change Circle.exp (realCorrection negative z + phaseConstant negative) *
    (if negative then factorPhase false (portBase b z) * factorPhase true (portBase b z)
      else (factorPhase false (portBase b z) * factorPhase true (portBase b z))⁻¹) = _
  rw [realCorrection_port]
  cases b
  · have ha : factorPhase true (portBase false z) = Circle.exp (Complex.arg ((z:Plane)+1)) := by
      simpa [GlobalSelfPlumbing.center,sub_neg_eq_add] using hg
    change Circle.exp (epsilon negative * Complex.arg ((z:Plane)+1) + phaseConstant negative) *
      (if negative then factorPhase false (portBase false z) * factorPhase true (portBase false z)
        else (factorPhase false (portBase false z) * factorPhase true (portBase false z))⁻¹) = _
    rw [ha]
    change _ = Circle.exp (phaseConstant negative) *
      (if negative then factorPhase false (portBase false z) else (factorPhase false (portBase false z))⁻¹)
    cases negative
    · simp only [epsilon,one_mul,Bool.false_eq_true,ite_false,Circle.exp_add]
      rw [mul_comm (factorPhase false (portBase false z)) (Circle.exp (Complex.arg ((z:Plane)+1)))]
      exact circle_cancel_inverse _ _ _
    · simp only [epsilon,neg_one_mul,ite_true,Circle.exp_add,Circle.exp_neg]
      rw [mul_comm (factorPhase false (portBase false z)) (Circle.exp (Complex.arg ((z:Plane)+1)))]
      exact circle_cancel_direct _ _ _
  · have hn : (1 : Plane)-(z:Plane) ≠ 0 := by
      intro he
      have hf0 := outside_factor_ne (portBase true z) false
      apply hf0
      change (z:Plane)-1=0
      exact (neg_eq_zero.mp (by simpa only [neg_sub] using he))
    have ha : Circle.exp (Real.pi+Complex.arg (1-(z:Plane))) = factorPhase false (portBase true z) := by
      simpa [factorPhase,portBase,GlobalSelfPlumbing.center,neg_sub] using exp_pi_arg (1-(z:Plane)) hn
    change Circle.exp (epsilon negative * (Real.pi+Complex.arg (1-(z:Plane))) + phaseConstant negative) *
      (if negative then factorPhase false (portBase true z) * factorPhase true (portBase true z)
        else (factorPhase false (portBase true z) * factorPhase true (portBase true z))⁻¹) = _
    change _ = Circle.exp (phaseConstant negative) *
      (if negative then factorPhase true (portBase true z) else (factorPhase true (portBase true z))⁻¹)
    cases negative
    · simp only [epsilon,one_mul,Bool.false_eq_true,ite_false]
      rw [Circle.exp_add (Real.pi+Complex.arg (1-(z:Plane))) (phaseConstant false),ha]
      exact circle_cancel_inverse _ _ _
    · simp only [epsilon,neg_one_mul,ite_true]
      rw [Circle.exp_add (-(Real.pi+Complex.arg (1-(z:Plane)))) (phaseConstant true),Circle.exp_neg,ha]
      exact circle_cancel_direct _ _ _

def outerNormal (negative : Bool) (z : OuterCircle) : closedBall (0 : Plane) normalRadius :=
  ⟨normalRadius • ((phase (z : Plane) (outer_ne_zero z)) ^
      (if negative then (2 : ℤ) else -2) : Circle),by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ normalRadius),
      Circle.norm_coe,mul_one]⟩

/-- Equality on the complete original outer circle with its prescribed
normal direction, in the SAME original plumbing space. -/
theorem outsideSurface_outer (negative : Bool) (z : OuterCircle) :
    (outsideSurface negative (outerBase z) : Space negative) = outerMark negative (z,outerNormal negative z) := by
  apply congrArg (outsideInclusion negative)
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact congrArg (fun c : Circle => normalRadius • (c : Plane)) (surfacePhase_outer negative z)

end Poincare4D.CoreFramedTubeBridge.GeneratorOutsideSurface
