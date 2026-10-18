import ActualOutsideCorrection

/-! Immediate consumer: gluing the global actual parent page and pulling it
back through the supported tube shrink. No page embedding is assumed. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.Round4ActualOutsidePage
open Set Metric Topology Function unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open BoundaryPeriodicOutside Round4ActualOutsideCorrection

private theorem hole_nonzero (z : outsideBase) (b : Bool) :
    (z:Plane)-GlobalSelfPlumbing.center b ≠ 0 := by
  intro he
  have h := ParentHalfOutsideCollar.outsideBase_dist_center z b
  rw [dist_eq_norm,he,norm_zero] at h
  norm_num [portRadius] at h

private def phases (z : outsideBase) : Circle :=
  FramingInvariant.phase ((z:Plane)-1) (by simpa [GlobalSelfPlumbing.center] using hole_nonzero z false) *
  FramingInvariant.phase ((z:Plane)+1) (by simpa [GlobalSelfPlumbing.center] using hole_nonzero z true)

private theorem continuous_phases : Continuous phases := by
  have h (b : Bool) : Continuous (fun z : outsideBase =>
      FramingInvariant.phase ((z:Plane)-GlobalSelfPlumbing.center b) (hole_nonzero z b)) := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.sub continuous_const).div
      (Complex.continuous_ofReal.comp (continuous_subtype_val.sub continuous_const).norm)
      (fun z => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hole_nonzero z b)))
  exact ((h false).mul (h true)).congr (fun z => by
    apply Subtype.ext
    simp [phases,FramingInvariant.phase_coe,GlobalSelfPlumbing.center])


private def unitPower (negative : Bool) (a : Circle) : Circle := if negative then a else a⁻¹

/- Immediate consumers: `field_strip` and `field_inner`.
The background is the product of the TWO genuinely nonzero hole phases. -/
def field (negative : Bool) (h : C(outsideBase,ℝ)) : C(outsideBase,Circle) :=
  ⟨fun z => Circle.exp (BoundaryPeriodicLocal.phaseConstant negative+h z) *
      unitPower negative (phases z), by
    apply Continuous.mul
    · exact Circle.exp.continuous.comp (continuous_const.add h.continuous)
    · cases negative
      · exact continuous_phases.inv
      · exact continuous_phases⟩

private theorem exp_arg_phase (z : Plane) (hz : z≠0) :
    Circle.exp (Complex.arg z) = FramingInvariant.phase z hz := by
  apply Subtype.ext
  rw [Circle.coe_exp,FramingInvariant.phase_coe,
    eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)),mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

private theorem negative_phase (z : Plane) (hz : z≠0) :
    FramingInvariant.phase (-z) (neg_ne_zero.mpr hz) =
      Circle.exp (Real.pi+Complex.arg z) := by
  rw [Circle.exp_add,exp_arg_phase z hz]
  apply Subtype.ext
  change (-z)/(‖-z‖:ℂ) = (Circle.exp Real.pi:ℂ)*(z/(‖z‖:ℂ))
  rw [norm_neg,Circle.coe_exp,Complex.exp_pi_mul_I]
  ring

private theorem cancel_phase (negative : Bool) (θ : ℝ) (a : Circle) :
    Circle.exp (BoundaryPeriodicLocal.phaseConstant negative+
      BoundaryPeriodicLocal.epsilon negative*θ) *
      unitPower negative (a*Circle.exp θ) =
    Circle.exp (BoundaryPeriodicLocal.phaseConstant negative)*unitPower negative a := by
  cases negative
  · simp only [BoundaryPeriodicLocal.epsilon,BoundaryPeriodicLocal.phaseConstant,unitPower,
      Bool.false_eq_true,ite_false,one_mul,Circle.exp_add]
    group
  · simp only [BoundaryPeriodicLocal.epsilon,BoundaryPeriodicLocal.phaseConstant,unitPower,
      ite_true,neg_one_mul,zero_add,Circle.exp_neg,Circle.exp_zero,one_mul]
    simp [mul_comm,mul_assoc]

private theorem field_exponential (negative : Bool) (h : C(outsideBase,ℝ)) (z : outsideBase) :
    field negative h z = Circle.exp (BoundaryPeriodicLocal.phaseConstant negative+h z-
      BoundaryPeriodicLocal.epsilon negative *
        (Complex.arg ((z:Plane)-1)+Complex.arg ((z:Plane)+1))) := by
  have he : phases z = Circle.exp (Complex.arg ((z:Plane)-1)+Complex.arg ((z:Plane)+1)) := by
    rw [Circle.exp_add]
    exact congrArg₂ (fun a b : Circle => a*b) (exp_arg_phase _ _).symm
      (exp_arg_phase _ _).symm
  change Circle.exp (_+h z)*unitPower negative (phases z) = _
  rw [he]
  cases negative
  · simp only [unitPower,Bool.false_eq_true,ite_false,BoundaryPeriodicLocal.epsilon,one_mul,
      Circle.exp_sub,div_eq_mul_inv]
  · simp only [unitPower,ite_true,BoundaryPeriodicLocal.epsilon,neg_one_mul,sub_neg_eq_add,
      Circle.exp_add]

/-- The whole closed outside real-diameter strip, not only its core, is
contained in the constructed unit-normal phase graph with the original phase. -/
theorem field_strip {d : ℝ} (negative : Bool) (h : C(outsideBase,ℝ))
    (hb : ∀ p : Strip d, gamma p.1 p.2 ∈ outsideBase)
    (hh : ∀ p : Strip d, h ⟨gamma p.1 p.2,hb p⟩ =
      BoundaryPeriodicFamily.normalAngle negative p.1 p.2 0 -
        BoundaryPeriodicLocal.phaseConstant negative + BoundaryPeriodicLocal.epsilon negative *
          (Complex.arg (gamma p.1 p.2-1)+Complex.arg (gamma p.1 p.2+1))) (p : Strip d) :
    field negative h ⟨gamma p.1 p.2,hb p⟩ =
      Circle.exp (BoundaryPeriodicFamily.normalAngle negative p.1 p.2 0) := by
  rw [field_exponential,hh]
  congr 1
  ring

/-- Both entire inner circles have the same prescribed local-page slope.
The negative hole uses pi+arg(1-z), with no principal-argument jump assumed away. -/
theorem field_inner (negative : Bool) (h : C(outsideBase,ℝ))
    (hl : ∀ v : PortCircle, h ⟨1+(v:Plane),by
      simpa [GlobalSelfPlumbing.center] using innerPort_mem_outsideBase false v⟩ =
        BoundaryPeriodicLocal.epsilon negative*Complex.arg (2+(v:Plane)))
    (hr : ∀ v : PortCircle, h ⟨-1+(v:Plane),by
      simpa [GlobalSelfPlumbing.center] using innerPort_mem_outsideBase true v⟩ =
        BoundaryPeriodicLocal.epsilon negative*(Real.pi+Complex.arg (2-(v:Plane))))
    (b : Bool) (v : PortCircle) :
    field negative h ⟨GlobalSelfPlumbing.center b+(v:Plane),innerPort_mem_outsideBase b v⟩ =
      Circle.exp (BoundaryPeriodicLocal.phaseConstant negative) * unitPower negative
        (FramingInvariant.phase v (by
          exact norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp v.property]; norm_num))) := by
  have hn : (v:Plane) ≠ 0 := norm_ne_zero_iff.mp (by
    rw [mem_sphere_zero_iff_norm.mp v.property]; norm_num)
  cases b
  · let z : outsideBase := ⟨1+(v:Plane),by
      simpa [GlobalSelfPlumbing.center] using innerPort_mem_outsideBase false v⟩
    have hp : phases z = FramingInvariant.phase v hn * Circle.exp (Complex.arg (2+(v:Plane))) := by
      change FramingInvariant.phase (1+(v:Plane)-1) _ *
        FramingInvariant.phase (1+(v:Plane)+1) _ = _
      simp only [add_sub_cancel_left,show 1+(v:Plane)+1=2+(v:Plane) by ring]
      rw [exp_arg_phase]
    change field negative h z = _
    change Circle.exp (_+h z)*unitPower negative (phases z) = _
    rw [hl v,hp]
    exact cancel_phase negative _ _
  · let z : outsideBase := ⟨-1+(v:Plane),by
      simpa [GlobalSelfPlumbing.center] using innerPort_mem_outsideBase true v⟩
    have hp : phases z = FramingInvariant.phase v hn *
        Circle.exp (Real.pi+Complex.arg (2-(v:Plane))) := by
      change FramingInvariant.phase (-1+(v:Plane)-1) _ *
        FramingInvariant.phase (-1+(v:Plane)+1) _ = _
      simp only [show -1+(v:Plane)+1=(v:Plane) by ring,
        show -1+(v:Plane)-1= -(2-(v:Plane)) by ring]
      have ho : (2:Plane)-(v:Plane) ≠ 0 := by
        intro he
        have hnz := hole_nonzero z false
        apply hnz
        change -1+(v:Plane)-1=0
        linear_combination -he
      rw [negative_phase _ ho]
      exact mul_comm _ _
    change field negative h z = _
    change Circle.exp (_+h z)*unitPower negative (phases z) = _
    rw [hr v,hp]
    exact cancel_phase negative _ _

/- Immediate consumer: the outside piece of the actual global parent page.
This graph is in the PHYSICAL boundary of the existing plumbing quotient. -/
def outsideGraph (negative : Bool) (f : C(outsideBase,Circle)) :
    C(outsideBase,BoundarySpace negative) :=
  ⟨fun z => ⟨outsideInclusion negative (z,⟨normalRadius • (f z:Plane),by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤normalRadius),
        Circle.norm_coe,mul_one]⟩), by
      rw [outsideInclusion_mem_iff]
      intro h
      have he : ‖normalRadius • (f z:Plane)‖ = normalRadius := by
        rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤normalRadius),Circle.norm_coe,mul_one]
      exact (not_lt_of_ge he.ge) h.2⟩,
    (((isClosedEmbedding_outsideInclusion negative).continuous).comp
      (continuous_id.prodMk (((continuous_const : Continuous (fun _ : outsideBase => (normalRadius:ℝ))).smul
        (continuous_subtype_val.comp f.continuous)).subtype_mk _))).subtype_mk _⟩

theorem outsideGraph_isClosedEmbedding (negative : Bool) (f : C(outsideBase,Circle)) :
    IsClosedEmbedding (outsideGraph negative f) := by
  apply (outsideGraph negative f).continuous.isClosedEmbedding
  intro z w he
  exact congrArg Prod.fst ((isClosedEmbedding_outsideInclusion negative).injective
    (congrArg Subtype.val he))

/-- The global actual embedded outside page piece is now constructed from
the actual planar inverse charts and compatible real extension data. There
is no nonvanishing-field or page-existence assumption. The local page, outer
radial annulus, whole parent-page embedding and compression are subsequent. -/
theorem exists_actual_outside_page (negative : Bool) {r : ℝ} (hr : 0 < r) :
    ∃ (d : ℝ) (f : C(outsideBase,Circle)), 0 < d ∧ d < r ∧
      d < BoundaryPeriodicFamily.width ∧
      IsClosedEmbedding (outsideGraph negative f) ∧
      (∀ (b : Bool) (v : PortCircle),
        f ⟨GlobalSelfPlumbing.center b+(v:Plane),innerPort_mem_outsideBase b v⟩ =
          Circle.exp (BoundaryPeriodicLocal.phaseConstant negative) *
            unitPower negative (FramingInvariant.phase v (by
              exact norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp v.property]; norm_num)))) ∧
      (∀ p : Strip d, ∃ hz : gamma p.1 p.2 ∈ outsideBase,
        f ⟨gamma p.1 p.2,hz⟩ =
          Circle.exp (BoundaryPeriodicFamily.normalAngle negative p.1 p.2 0)) := by
  obtain ⟨d,hd,hdr,hdw,hi,hb,hs⟩ := Round4ActualPageStrip.exists_narrow_strip hr
  obtain ⟨h,hl,hright,hstrip⟩ := exists_real_correction hdw (fun p => (hb p).1)
    hi (fun p => (hb p).2.2) hs negative
  refine ⟨d,field negative h,hd,hdr,hdw,outsideGraph_isClosedEmbedding _ _,?_,?_⟩
  · apply field_inner negative h
    · intro v
      have he := hl v
      change h ⟨1+(v:Plane),_⟩ = BoundaryPeriodicLocal.epsilon negative *
        Complex.arg (1+(v:Plane)+1) at he
      simpa only [show 1+(v:Plane)+1=2+(v:Plane) by ring] using he
    · intro v
      have he := hright v
      change h ⟨-1+(v:Plane),_⟩ = BoundaryPeriodicLocal.epsilon negative *
        (Real.pi+Complex.arg (1-(-1+(v:Plane)))) at he
      simpa only [show 1-(-1+(v:Plane))=2-(v:Plane) by ring] using he
  · intro p
    exact ⟨(hb p).1,field_strip negative h (fun p => (hb p).1) hstrip p⟩

end Poincare4D.Round4ActualOutsidePage
