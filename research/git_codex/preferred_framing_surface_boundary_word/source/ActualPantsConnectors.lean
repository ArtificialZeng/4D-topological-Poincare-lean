import ActualSeifertBoundaryWord

/-! Explicit marked connector paths in the original radius-three planar
pair of pants and their images in the actual quotient source surface. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.PreferredFramingSurfaceBoundaryWord
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CoreFramedTubeBridge GeneratorSeifertSurface ActualCorrectedLongitudeAbelianNull

private theorem outside_of_bounds (z : Plane) (hn : ‖z‖≤3)
    (h₀ : portRadius≤‖z-1‖) (h₁ : portRadius≤‖z+1‖) : z∈outsideBase := by
  refine ⟨mem_closedBall_zero_iff.mpr hn,?_⟩
  rintro (h|h)
  · exact not_lt_of_ge h₀ (by simpa only [dist_eq_norm] using mem_ball.mp h)
  · exact not_lt_of_ge h₁ (by simpa only [dist_eq_norm,sub_neg_eq_add] using mem_ball.mp h)

private theorem norm_rect (x y : ℝ) :
    ‖(x : Plane)+(y : Plane)*Complex.I‖≤|x|+|y| := by
  have h := norm_add_le (x : Plane) ((y : Plane)*Complex.I)
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one] using h

theorem real_segment_mem (x : ℝ) (hx : 5/4≤x ∧ x≤3) : (x : Plane)∈outsideBase := by
  have hx0 : 0≤x := by linarith
  apply outside_of_bounds
  · simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx0] using hx.2
  · have h := Complex.re_le_norm ((x : Plane)-1)
    norm_num only [Complex.sub_re,Complex.ofReal_re,Complex.one_re] at h
    norm_num only [portRadius]
    linarith
  · have h := Complex.re_le_norm ((x : Plane)+1)
    norm_num only [Complex.add_re,Complex.ofReal_re,Complex.one_re] at h
    norm_num only [portRadius]
    linarith

theorem upper_segment_mem (x : ℝ) (hx : -2≤x ∧ x≤2) : (x : Plane)+Complex.I∈outsideBase := by
  apply outside_of_bounds
  · have ha : |x|≤2 := abs_le.mpr hx
    have h := norm_rect x 1
    norm_num at h
    linarith
  · have h := Complex.im_le_norm ((x : Plane)+Complex.I-1)
    norm_num only [Complex.sub_im,Complex.add_im,Complex.ofReal_im,Complex.I_im,
      Complex.one_im,zero_add,sub_zero] at h
    norm_num only [portRadius]
    linarith
  · have h := Complex.im_le_norm ((x : Plane)+Complex.I+1)
    norm_num only [Complex.add_im,Complex.ofReal_im,Complex.I_im,Complex.one_im,
      zero_add,add_zero] at h
    norm_num only [portRadius]
    linarith

theorem right_segment_mem (y : ℝ) (hy : 0≤y ∧ y≤1) :
    (2 : Plane)+(y : Plane)*Complex.I∈outsideBase := by
  apply outside_of_bounds
  · have h := norm_rect 2 y
    norm_num at h
    rw [abs_of_nonneg hy.1] at h
    linarith
  · have h := Complex.re_le_norm ((2 : Plane)+(y : Plane)*Complex.I-1)
    norm_num at h
    norm_num only [portRadius]
    linarith
  · have h := Complex.re_le_norm ((2 : Plane)+(y : Plane)*Complex.I+1)
    norm_num at h
    norm_num only [portRadius]
    linarith

def otherPortReal (s : Bool) : ℝ := if s then -3/4 else -5/4

theorem otherPortReal_bounds (s : Bool) : -2≤otherPortReal s ∧ otherPortReal s≤2 := by
  cases s <;> norm_num [otherPortReal]

theorem otherPort_segment_mem (s : Bool) (y : ℝ) (hy : 0≤y ∧ y≤1) :
    (otherPortReal s : Plane)+(y : Plane)*Complex.I∈outsideBase := by
  apply outside_of_bounds
  · have h := norm_rect (otherPortReal s) y
    rw [abs_of_nonneg hy.1] at h
    cases s <;> norm_num [otherPortReal] at h ⊢ <;> linarith
  · have h := Complex.abs_re_le_norm ((otherPortReal s : Plane)+(y : Plane)*Complex.I-1)
    cases s <;> norm_num [otherPortReal] at h ⊢ <;> linarith
  · have h := Complex.abs_re_le_norm ((otherPortReal s : Plane)+(y : Plane)*Complex.I+1)
    cases s <;> norm_num [otherPortReal] at h ⊢ <;> linarith

theorem sourcePortBase_true_hopf (s : Bool) :
    (sourcePortBase true (hopfPhase s) : Plane) = (otherPortReal s : Plane) := by
  cases s <;> norm_num [sourcePortBase,GeneratorOutsideSurface.portBase,
    sourcePortCircle,portCoordinate,GlobalSelfPlumbing.center,portRadius,hopfPhase,
    BoundaryPeriodicLocal.phaseConstant,Circle.coe_exp,Complex.exp_pi_mul_I,otherPortReal]

def pantsBase : outsideBase := ⟨3,real_segment_mem 3 (by norm_num)⟩
def rightBase : outsideBase := ⟨2,real_segment_mem 2 (by norm_num)⟩
def rightUpper : outsideBase := ⟨2+Complex.I,upper_segment_mem 2 (by norm_num)⟩
def portUpper (s : Bool) : outsideBase :=
  ⟨(otherPortReal s : Plane)+Complex.I,upper_segment_mem _ (otherPortReal_bounds s)⟩

private def pathInPants {x y : outsideBase} (f : unitInterval→Plane) (hf : Continuous f)
    (hm : ∀ t, f t∈outsideBase) (h₀ : f 0=(x : Plane)) (h₁ : f 1=(y : Plane)) : Path x y where
  toFun t := ⟨f t,hm t⟩
  continuous_toFun := hf.subtype_mk _
  source' := Subtype.ext h₀
  target' := Subtype.ext h₁

/-- Direct connector 3 → 5/4, ending on the ACTUAL false-port phase 1. -/
def pantsLeftConnector : Path pantsBase (sourcePortBase false 1) :=
  pathInPants (fun t => (((1-(t : ℝ))*3+(t : ℝ)*(5/4) : ℝ) : Plane)) (by fun_prop)
    (fun t => real_segment_mem _ (by
      constructor <;> linarith [t.property.1,t.property.2]))
    (by norm_num [pantsBase])
    (by norm_num [sourcePortBase,GeneratorOutsideSurface.portBase,sourcePortCircle,
      portCoordinate,GlobalSelfPlumbing.center,portRadius])

def pantsRootToRight : Path pantsBase rightBase :=
  pathInPants (fun t => ((3-(t : ℝ) : ℝ) : Plane)) (by fun_prop)
    (fun t => real_segment_mem _ (by
      constructor <;> linarith [t.property.1,t.property.2]))
    (by norm_num [pantsBase]) (by norm_num [rightBase])

def pantsRightUp : Path rightBase rightUpper :=
  pathInPants (fun t => (2 : Plane)+((t : ℝ) : Plane)*Complex.I) (by fun_prop)
    (fun t => right_segment_mem _ t.property)
    (by norm_num [rightBase]) (by norm_num [rightUpper])

def pantsAcross (s : Bool) : Path rightUpper (portUpper s) :=
  pathInPants
    (fun t => (((1-(t : ℝ))*2+(t : ℝ)*otherPortReal s : ℝ) : Plane)+Complex.I) (by fun_prop)
    (fun t => upper_segment_mem _ (by
      cases s <;> simp only [otherPortReal,Bool.false_eq_true,ite_true,ite_false] <;>
        constructor <;> linarith [t.property.1,t.property.2]))
    (by norm_num [rightUpper]) (by norm_num [portUpper])

def pantsOtherDown (s : Bool) : Path (portUpper s) (sourcePortBase true (hopfPhase s)) :=
  pathInPants (fun t => (otherPortReal s : Plane)+((1-(t : ℝ) : ℝ) : Plane)*Complex.I)
    (by fun_prop)
    (fun t => otherPort_segment_mem s _ (by
      constructor <;> linarith [t.property.1,t.property.2]))
    (by norm_num [portUpper])
    (by
      change (otherPortReal s : Plane)+((1-1 : ℝ) : Plane)*Complex.I = _
      norm_num
      exact (sourcePortBase_true_hopf s).symm)

/-- The WHOLE explicit four-segment connector in the actual original pants. -/
def pantsRightConnector (s : Bool) : Path pantsBase (sourcePortBase true (hopfPhase s)) :=
  pantsRootToRight.trans (pantsRightUp.trans ((pantsAcross s).trans (pantsOtherDown s)))

theorem outsideGraph_pantsBase (s : Bool) : outsideGraph s pantsBase = sourceBoundaryCircle s 0 := by
  rw [←outsideGraph_outer]
  apply congrArg (outsideGraph s)
  apply Subtype.ext
  change (3 : Plane) = (BoundaryTubeMarking.circleCoordinate.symm 0 : Plane)
  change (3 : Plane) = (BoundaryTubeMarking.circleCoordinate.symm ((0 : ℝ) : loopCircle) : Plane)
  rw [BoundaryTubeMarking.circleCoordinate_symm_coe_real 0]
  norm_num

/-- Both pointed connector paths start at the ORIGINAL frozen outer basepoint. -/
def leftConnector (s : Bool) : Path (sourceBoundaryCircle s 0) (portCircleMap s false 1) :=
  (pantsLeftConnector.map (outsideGraph s).continuous).cast (outsideGraph_pantsBase s).symm rfl

def rightConnector (s : Bool) :
    Path (sourceBoundaryCircle s 0) (portCircleMap s true (hopfPhase s)) :=
  ((pantsRightConnector s).map (outsideGraph s).continuous).cast (outsideGraph_pantsBase s).symm rfl

end Poincare4D.PreferredFramingSurfaceBoundaryWord
