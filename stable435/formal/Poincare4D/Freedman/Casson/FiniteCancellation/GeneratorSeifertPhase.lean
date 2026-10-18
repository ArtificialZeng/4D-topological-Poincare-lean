import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorOutsideRibbon
import Mathlib.Topology.TietzeExtension
import DifferentialGeometry.Topology.ClosedCover

/-! Actual phase data for extending the literal generator ribbon across the
outside pair of pants. This source is developed toward the marked Seifert
surface; no unknot or Kirby-framing conclusion is asserted here. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorSeifertPhase
open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing
open BoundaryPeriodicLocal BoundaryPeriodicOutside

private theorem small_angle_bounds {u : ℝ} (hu : |u| < gap) :
    -Real.pi < Real.pi/2+u/2 ∧ Real.pi/2+u/2 ≤ Real.pi := by
  have ha := abs_lt.mp hu
  have hπ := Real.two_le_pi
  norm_num [gap,portRadius,normalRadius] at ha
  constructor <;> linarith

private theorem exp_pi_half : (Circle.exp (Real.pi/2) : Plane) = Complex.I := by
  simpa only [BoundaryPhaseCoordinates.phaseWindow_zero] using
    BoundaryPhaseCoordinates.phaseWindow_pi_div_two_zero

theorem gamma_zero_arg {u : ℝ} (hu : |u| < gap) :
    Complex.arg (gamma 0 u - 1) = Real.pi/2+u/2 := by
  have he : gamma 0 u - 1 = portRadius • (Circle.exp (Real.pi/2+u/2) : Plane) := by
    rw [gamma_zero,add_sub_cancel_left,Circle.exp_add,Circle.coe_mul,exp_pi_half]
    rfl
  rw [he,Complex.real_smul,Complex.arg_real_mul _ (by norm_num : (0 : ℝ) < portRadius)]
  exact Circle.arg_exp (small_angle_bounds hu).1 (small_angle_bounds hu).2

theorem gamma_one_arg {u : ℝ} (hu : |u| < gap) :
    Complex.arg (gamma 1 u + 1) = Real.pi/2-u/2 := by
  have hn : |-u| < gap := by simpa only [abs_neg] using hu
  have he : gamma 1 u + 1 = portRadius • (Circle.exp (Real.pi/2+(-u)/2) : Plane) := by
    rw [gamma_one,show (-1 : Plane) + portRadius • direction (-u) + 1 =
      portRadius • direction (-u) by abel,Circle.exp_add,Circle.coe_mul,exp_pi_half]
    rfl
  rw [he,Complex.real_smul,Complex.arg_real_mul _ (by norm_num : (0 : ℝ) < portRadius)]
  simpa only [neg_div,sub_eq_add_neg] using
    Circle.arg_exp (small_angle_bounds hn).1 (small_angle_bounds hn).2

/-- A genuine continuous real lift of the required correction on the
entire embedded planar ribbon. -/
def ribbonCorrection (negative : Bool) : C(GeneratorOutsideRibbon.Source,ℝ) where
  toFun p := BoundaryPeriodicFamily.normalAngle negative p.1 p.2 0 - phaseConstant negative +
    epsilon negative * (Complex.arg (GeneratorOutsideRibbon.ribbon p - 1) + Complex.arg (GeneratorOutsideRibbon.ribbon p + 1))
  continuous_toFun := by
    have hm : Continuous (fun p : GeneratorOutsideRibbon.Source => Complex.arg (GeneratorOutsideRibbon.ribbon p - 1)) :=
      continuous_iff_continuousAt.mpr (fun p =>
        (Complex.continuousAt_arg (Or.inr (by
          simpa using (GeneratorOutsideRibbon.ribbon_upper p).ne'))).comp
          ((GeneratorOutsideRibbon.ribbon.continuous.sub continuous_const).continuousAt))
    have hp : Continuous (fun p : GeneratorOutsideRibbon.Source => Complex.arg (GeneratorOutsideRibbon.ribbon p + 1)) :=
      continuous_iff_continuousAt.mpr (fun p =>
        (Complex.continuousAt_arg (Or.inr (by
          simpa using (GeneratorOutsideRibbon.ribbon_upper p).ne'))).comp
          ((GeneratorOutsideRibbon.ribbon.continuous.add continuous_const).continuousAt))
    have hn : Continuous (fun p : GeneratorOutsideRibbon.Source =>
        BoundaryPeriodicFamily.normalAngle negative p.1 p.2 0) := by
      unfold BoundaryPeriodicFamily.normalAngle smoothstep
      fun_prop
    exact (hn.sub continuous_const).add (continuous_const.mul (hm.add hp))

/-- The correction needed on the complete positive plumbing port. -/
def positivePortCorrection (negative : Bool) (z : Plane) : ℝ :=
  epsilon negative * Complex.arg (z + 1)

/-- The other port requires a real lift differing by precisely pi. This
constant is read from the actual negative real factor, not chosen modulo pi. -/
def negativePortCorrection (negative : Bool) (z : Plane) : ℝ :=
  epsilon negative * (Real.pi + Complex.arg (1 - z))

private theorem ribbon_abs_u (u : closedBall (0 : ℝ) GeneratorOutsideRibbon.radius) : |(u : ℝ)| < gap := by
  have hu := mem_closedBall_zero_iff.mp u.property
  rw [Real.norm_eq_abs] at hu
  exact hu.trans_lt (GeneratorOutsideRibbon.radius_lt_width.trans BoundaryPeriodicFamily.width_lt_local)

theorem ribbonCorrection_zero (negative : Bool) (u : closedBall (0 : ℝ) GeneratorOutsideRibbon.radius) :
    ribbonCorrection negative (0,u) = positivePortCorrection negative (GeneratorOutsideRibbon.ribbon (0,u)) := by
  change BoundaryPeriodicFamily.normalAngle negative 0 u 0 - phaseConstant negative +
    epsilon negative * (Complex.arg (gamma 0 u - 1) + Complex.arg (gamma 0 u + 1)) = _
  rw [gamma_zero_arg (ribbon_abs_u u)]
  cases negative <;>
    simp [BoundaryPeriodicFamily.normalAngle,smoothstep,epsilon,phaseConstant,positivePortCorrection,
      GeneratorOutsideRibbon.ribbon] <;> ring

theorem ribbonCorrection_one (negative : Bool) (u : closedBall (0 : ℝ) GeneratorOutsideRibbon.radius) :
    ribbonCorrection negative (1,u) = negativePortCorrection negative (GeneratorOutsideRibbon.ribbon (1,u)) := by
  have hi : 0 < (gamma 1 (u : ℝ) - 1).im := by
    simpa [GeneratorOutsideRibbon.ribbon] using GeneratorOutsideRibbon.ribbon_upper (1,u)
  have ha : Complex.arg (gamma 1 (u : ℝ) - 1) =
      Real.pi + Complex.arg (1 - gamma 1 (u : ℝ)) := by
    have h := Complex.arg_neg_eq_arg_sub_pi_of_im_pos hi
    rw [neg_sub] at h
    linarith
  change BoundaryPeriodicFamily.normalAngle negative 1 u 0 - phaseConstant negative +
    epsilon negative * (Complex.arg (gamma 1 u - 1) + Complex.arg (gamma 1 u + 1)) = _
  rw [ha,gamma_one_arg (ribbon_abs_u u)]
  cases negative <;>
    simp [BoundaryPeriodicFamily.normalAngle,smoothstep,epsilon,phaseConstant,negativePortCorrection,
      GeneratorOutsideRibbon.ribbon] <;> ring


private theorem port_arg_slit (b : Bool) (z : sphere (GlobalSelfPlumbing.center b) portRadius) :
    (if b then (1 : Plane) - z else (z : Plane) + 1) ∈ Complex.slitPlane := by
  cases b
  · have hn : ‖(z : Plane) - 1‖ = portRadius := by
      simpa [GlobalSelfPlumbing.center,dist_eq_norm] using mem_sphere.mp z.property
    have h := (neg_le_abs (((z : Plane) - 1).re)).trans (Complex.abs_re_le_norm _)
    rw [hn] at h
    apply Or.inl
    norm_num [Complex.sub_re,Complex.add_re,portRadius] at h ⊢
    linarith
  · have hn : ‖(z : Plane) + 1‖ = portRadius := by
      simpa [GlobalSelfPlumbing.center,dist_eq_norm,sub_neg_eq_add] using mem_sphere.mp z.property
    have h := (le_abs_self (((z : Plane) + 1).re)).trans (Complex.abs_re_le_norm _)
    rw [hn] at h
    apply Or.inl
    norm_num [Complex.sub_re,Complex.add_re,portRadius] at h ⊢
    linarith

def portCorrection (negative b : Bool) : C(sphere (GlobalSelfPlumbing.center b) portRadius,ℝ) where
  toFun z := if b then negativePortCorrection negative z else positivePortCorrection negative z
  continuous_toFun := by
    cases b
    · change Continuous (fun z : sphere (GlobalSelfPlumbing.center false) portRadius =>
        epsilon negative * Complex.arg ((z : Plane) + 1))
      apply continuous_const.mul
      have hf : Continuous (fun z : sphere (GlobalSelfPlumbing.center false) portRadius =>
          (z : Plane) + 1) := continuous_subtype_val.add continuous_const
      exact continuous_iff_continuousAt.mpr fun z =>
        ContinuousAt.comp (f := fun z : sphere (GlobalSelfPlumbing.center false) portRadius =>
          (z : Plane) + 1)
          (Complex.continuousAt_arg (show (z : Plane) + 1 ∈ Complex.slitPlane by
            simpa using port_arg_slit false z))
          (hf.continuousAt (x := z))
    · change Continuous (fun z : sphere (GlobalSelfPlumbing.center true) portRadius =>
        epsilon negative * (Real.pi + Complex.arg (1 - (z : Plane))))
      apply continuous_const.mul
      apply continuous_const.add
      have hf : Continuous (fun z : sphere (GlobalSelfPlumbing.center true) portRadius =>
          1 - (z : Plane)) := continuous_const.sub continuous_subtype_val
      exact continuous_iff_continuousAt.mpr fun z =>
        ContinuousAt.comp (f := fun z : sphere (GlobalSelfPlumbing.center true) portRadius =>
          1 - (z : Plane))
          (Complex.continuousAt_arg (show 1 - (z : Plane) ∈ Complex.slitPlane by
            simpa using port_arg_slit true z))
          (hf.continuousAt (x := z))

private theorem ribbon_start_distance (u : closedBall (0 : ℝ) GeneratorOutsideRibbon.radius) :
    dist (GeneratorOutsideRibbon.ribbon (0,u)) (GlobalSelfPlumbing.center false) = portRadius := by
  rw [show GlobalSelfPlumbing.center false = (1 : Plane) by rfl,dist_eq_norm]
  change ‖gamma 0 (u : ℝ) - 1‖ = _
  rw [gamma_zero,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ portRadius),
    norm_direction,mul_one]

private theorem ribbon_end_distance (u : closedBall (0 : ℝ) GeneratorOutsideRibbon.radius) :
    dist (GeneratorOutsideRibbon.ribbon (1,u)) (GlobalSelfPlumbing.center true) = portRadius := by
  rw [show GlobalSelfPlumbing.center true = (-1 : Plane) by rfl,dist_eq_norm,sub_neg_eq_add]
  change ‖gamma 1 (u : ℝ) + 1‖ = _
  rw [gamma_one,show (-1 : Plane) + portRadius • direction (-(u : ℝ)) + 1 =
    portRadius • direction (-(u : ℝ)) by abel,norm_smul,
    Real.norm_of_nonneg (by norm_num : 0 ≤ portRadius),norm_direction,mul_one]

private theorem centers_distance : dist (GlobalSelfPlumbing.center false) (GlobalSelfPlumbing.center true) = 2 := by
  norm_num [GlobalSelfPlumbing.center,dist_eq_norm]

theorem ribbon_meets_port_time (p : GeneratorOutsideRibbon.Source) (b : Bool)
    (hp : dist (GeneratorOutsideRibbon.ribbon p) (GlobalSelfPlumbing.center b) = portRadius) :
    p.1 = if b then 1 else 0 := by
  by_cases h0 : p.1 = 0
  · cases b
    · exact h0
    · have h := dist_triangle (GlobalSelfPlumbing.center false)
        (GeneratorOutsideRibbon.ribbon p) (GlobalSelfPlumbing.center true)
      have hp0 : p = (0,p.2) := Prod.ext h0 rfl
      have hr0 : dist (GeneratorOutsideRibbon.ribbon p) (GlobalSelfPlumbing.center false) = portRadius := by
        rw [hp0]
        exact ribbon_start_distance p.2
      rw [centers_distance,dist_comm (GlobalSelfPlumbing.center false),hr0,hp] at h
      norm_num [portRadius] at h
  by_cases h1 : p.1 = 1
  · cases b
    · have h := dist_triangle (GlobalSelfPlumbing.center false)
        (GeneratorOutsideRibbon.ribbon p) (GlobalSelfPlumbing.center true)
      have hp1 : p = (1,p.2) := Prod.ext h1 rfl
      have hr1 : dist (GeneratorOutsideRibbon.ribbon p) (GlobalSelfPlumbing.center true) = portRadius := by
        rw [hp1]
        exact ribbon_end_distance p.2
      rw [centers_distance,dist_comm (GlobalSelfPlumbing.center false),hp,hr1] at h
      norm_num [portRadius] at h
    · exact h1
  · have ht : (p.1 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne p.1.property.1 ?_,lt_of_le_of_ne p.1.property.2 ?_⟩
      · exact fun he => h0 (Subtype.ext he.symm)
      · exact fun he => h1 (Subtype.ext he)
    have hu : |(p.2 : ℝ)| < BoundaryPeriodicFamily.outsideWidth :=
      (by
        have h := mem_closedBall_zero_iff.mp p.2.property
        rw [Real.norm_eq_abs] at h
        exact h.trans_lt (GeneratorOutsideRibbon.radius_lt_width.trans BoundaryPeriodicFamily.width_lt_outside))
    have hb := BoundaryPeriodicOutside.exists_uniform_strip_strict.choose_spec.2.2
      (p.1 : ℝ) ht (p.2 : ℝ) hu
    cases b
    · have hlt := hb.2.1
      change portRadius < dist (GeneratorOutsideRibbon.ribbon p) (GlobalSelfPlumbing.center false) at hlt
      rw [hp] at hlt
      exact False.elim ((lt_irrefl portRadius) hlt)
    · have hlt := hb.2.2
      change portRadius < dist (GeneratorOutsideRibbon.ribbon p) (GlobalSelfPlumbing.center true) at hlt
      rw [hp] at hlt
      exact False.elim ((lt_irrefl portRadius) hlt)

abbrev CorrectionSource := GeneratorOutsideRibbon.Source ⊕
  (Σ b : Bool,sphere (GlobalSelfPlumbing.center b) portRadius)

def correctionMap : C(CorrectionSource,Plane) :=
  ⟨Sum.elim GeneratorOutsideRibbon.ribbon (fun z => (z.2 : Plane)),
    GeneratorOutsideRibbon.ribbon.continuous.sumElim
      (continuous_sigma (fun _ => continuous_subtype_val))⟩

def correctionValue (negative : Bool) : C(CorrectionSource,ℝ) :=
  ⟨Sum.elim (ribbonCorrection negative) (fun z => portCorrection negative z.1 z.2),
    (ribbonCorrection negative).continuous.sumElim
      (continuous_sigma (fun b => (portCorrection negative b).continuous))⟩

private theorem correction_cross (negative : Bool) (p : GeneratorOutsideRibbon.Source)
    (b : Bool) (z : sphere (GlobalSelfPlumbing.center b) portRadius)
    (he : GeneratorOutsideRibbon.ribbon p = z) :
    ribbonCorrection negative p = portCorrection negative b z := by
  have hp : dist (GeneratorOutsideRibbon.ribbon p) (GlobalSelfPlumbing.center b) = portRadius :=
    he ▸ mem_sphere.mp z.property
  have ht := ribbon_meets_port_time p b hp
  cases b
  · have h : p = (0,p.2) := Prod.ext ht rfl
    rw [h,ribbonCorrection_zero]
    change positivePortCorrection negative (GeneratorOutsideRibbon.ribbon (0,p.2)) =
      positivePortCorrection negative z
    exact congrArg (positivePortCorrection negative) (by simpa only [← h] using he)
  · have h : p = (1,p.2) := Prod.ext ht rfl
    rw [h,ribbonCorrection_one]
    change negativePortCorrection negative (GeneratorOutsideRibbon.ribbon (1,p.2)) =
      negativePortCorrection negative z
    exact congrArg (negativePortCorrection negative) (by simpa only [← h] using he)

private theorem correction_fiber (negative : Bool) (x y : CorrectionSource)
    (h : correctionMap x = correctionMap y) : correctionValue negative x = correctionValue negative y := by
  cases x with
  | inl p =>
    cases y with
    | inl q =>
      exact congrArg (ribbonCorrection negative)
        (GeneratorOutsideRibbon.isClosedEmbedding_ribbon.injective h)
    | inr q => exact correction_cross negative p q.1 q.2 h
  | inr p =>
    cases y with
    | inl q => exact (correction_cross negative q p.1 p.2 h.symm).symm
    | inr q =>
      by_cases hb : p.1 = q.1
      · rcases p with ⟨b,p⟩
        rcases q with ⟨c,q⟩
        dsimp at hb
        subst c
        exact congrArg (portCorrection negative b) (Subtype.ext h)
      · have htri := dist_triangle (GlobalSelfPlumbing.center p.1) (p.2 : Plane)
          (GlobalSelfPlumbing.center q.1)
        have hp := mem_sphere.mp p.2.property
        have hq := mem_sphere.mp q.2.property
        change (p.2 : Plane) = (q.2 : Plane) at h
        have hpr : dist (GlobalSelfPlumbing.center p.1) (p.2 : Plane) = portRadius :=
          (dist_comm _ _).trans hp
        rw [hpr,h,hq] at htri
        cases p with | mk b p =>
          cases q with | mk c q =>
            cases b <;> cases c
            all_goals first
              | exact (hb rfl).elim
              | (norm_num [GlobalSelfPlumbing.center,dist_eq_norm,portRadius] at htri)

/-- The prescribed REAL correction extends simultaneously across the whole
actual outside disk. Its compatibility at both complete ribbon-port faces
has been derived from the literal tube angles. -/
theorem exists_real_correction (negative : Bool) : ∃ H : C(Plane,ℝ),
    (∀ p : GeneratorOutsideRibbon.Source, H (GeneratorOutsideRibbon.ribbon p) = ribbonCorrection negative p) ∧
    (∀ b (z : sphere (GlobalSelfPlumbing.center b) portRadius), H z = portCorrection negative b z) := by
  let S : Set Plane := range correctionMap
  have hS : IsClosed S := isCompact_range correctionMap.continuous |>.isClosed
  let e : CorrectionSource → S := fun x => ⟨correctionMap x,mem_range_self x⟩
  have he : Continuous e := correctionMap.continuous.subtype_mk _
  have hs : Function.Surjective e := by
    rintro ⟨z,x,rfl⟩
    exact ⟨x,rfl⟩
  have hq : IsQuotientMap e := he.isClosedMap.isQuotientMap he hs
  let g : S → ℝ := fun z => correctionValue negative (hs z).choose
  have hg : ∀ x, g (e x) = correctionValue negative x := by
    intro x
    apply correction_fiber negative
    exact congrArg Subtype.val ((hs (e x)).choose_spec)
  have hgc : Continuous g := hq.continuous_iff.mpr (by
    have hcomp : g ∘ e = correctionValue negative := funext hg
    rw [hcomp]
    exact (correctionValue negative).continuous)
  obtain ⟨H,hH⟩ := (⟨g,hgc⟩ : C(S,ℝ)).exists_restrict_eq hS
  refine ⟨H,?_,?_⟩
  · intro p
    have hHp := congrArg (fun f : C(S,ℝ) => f (e (Sum.inl p))) hH
    exact hHp.trans (hg (Sum.inl p))
  · intro b z
    have hHz := congrArg (fun f : C(S,ℝ) => f (e (Sum.inr ⟨b,z⟩))) hH
    exact hHz.trans (hg (Sum.inr ⟨b,z⟩))

end Poincare4D.CoreFramedTubeBridge.GeneratorSeifertPhase
