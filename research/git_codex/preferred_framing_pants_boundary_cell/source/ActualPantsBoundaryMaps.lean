import PinnedRoundPants

/-! Actual coordinate map from the reference compact circular pants into
the original outside base, retaining every whole boundary parametrization. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.PreferredFramingPantsBoundaryCell
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CoreFramedTubeBridge GeneratorSeifertSurface ActualCorrectedLongitudeAbelianNull
open PreferredFramingSurfaceBoundaryWord ReferencePants

def scaledPants : C(ClosedPants,outsideBase) where
  toFun z := ⟨(2/3 : ℝ) • (z : Plane),by
    have hz := (mem_planarModel_three z).mp z.property
    have hn : ‖(2/3 : ℝ) • (z : Plane)‖≤2 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2/3)]
      nlinarith [hz.1]
    refine ⟨mem_closedBall_zero_iff.mpr (hn.trans (by norm_num)),?_⟩
    have hdist (c : ℝ) :
        ‖(2/3 : ℝ) • (z : Plane)-((2/3*c : ℝ) : Plane)‖ =
          (2/3 : ℝ)*‖(z : Plane)-(c : Plane)‖ := by
      rw [show (2/3 : ℝ) • (z : Plane)-((2/3*c : ℝ) : Plane) =
        (2/3 : ℝ) • ((z : Plane)-(c : Plane)) by
          simp only [Complex.real_smul,Complex.ofReal_mul]; ring,
        norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2/3)]
    rintro (h|h)
    · have hd := mem_ball.mp h
      rw [dist_eq_norm] at hd
      have h₀ := hdist (3/2)
      norm_num only [show (2/3 : ℝ)*(3/2)=1 by norm_num,Complex.ofReal_one] at h₀
      rw [h₀] at hd
      norm_num only [portRadius] at hd
      nlinarith [hz.2.1]
    · have hd := mem_ball.mp h
      rw [dist_eq_norm] at hd
      have h₁ := hdist (-(3/2))
      norm_num only [show (2/3 : ℝ)*(-(3/2)) = -1 by norm_num,
        Complex.ofReal_neg,Complex.ofReal_one] at h₁
      rw [h₁] at hd
      norm_num only [portRadius] at hd
      have hzminus : (1/2 : ℝ)≤‖(z : Plane)-(-((3/2 : ℝ) : Plane))‖ := by
        simpa only [Complex.ofReal_neg] using hz.2.2
      nlinarith [hzminus]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.const_smul (2/3 : ℝ)

theorem scaledPants_outer (z : Circle) :
    (scaledPants (closedPantsCircle 0 z) : Plane) = (2 : ℝ) • (z : Plane) := by
  change (2/3 : ℝ) • planarCircleMap 3 0 z = _
  norm_num [planarCircleMap,planarCenter,planarRadius,Complex.real_smul]
  ring

def holeIndex (b : Bool) : Fin 3 := if b then 2 else 1

/-- The reference HOLES ARE CLOCKWISE: the complete actual inverse phase is retained. -/
theorem scaledPants_hole (b : Bool) (z : Circle) :
    (scaledPants (closedPantsCircle (holeIndex b) z) : Plane) =
      center b+(1/3 : ℝ) • ((z⁻¹ : Circle) : Plane) := by
  change (2/3 : ℝ) • planarCircleMap 3 (holeIndex b) z = _
  rw [Circle.coe_inv_eq_conj]
  cases b <;> norm_num [holeIndex,planarCircleMap,planarCenter,planarRadius,
    GlobalSelfPlumbing.center,Complex.real_smul] <;> ring

def scaledSurface (s : Bool) : C(ClosedPants,surfaceSet s) :=
  (outsideGraph s).comp scaledPants

theorem outerRim_mem (r : ℝ) (hr : 2≤r ∧ r≤3) (z : Circle) :
    r • (z : Plane)∈outsideBase := by
  have hn : ‖r • (z : Plane)‖=r := by
    rw [norm_smul,Real.norm_of_nonneg (by linarith),Circle.norm_coe,mul_one]
  refine ⟨mem_closedBall_zero_iff.mpr (by rw [hn]; exact hr.2),?_⟩
  rintro (h|h)
  · have hlow := norm_sub_norm_le (r • (z : Plane)) (1 : Plane)
    rw [hn,norm_one] at hlow
    have hu := mem_ball.mp h
    rw [dist_eq_norm] at hu
    norm_num only [portRadius] at hu
    linarith
  · have hlow := norm_sub_norm_le (r • (z : Plane)) (-1 : Plane)
    rw [hn,norm_neg,norm_one] at hlow
    have hu := mem_ball.mp h
    rw [dist_eq_norm] at hu
    norm_num only [portRadius] at hu
    linarith

theorem portRim_mem (b : Bool) (r : ℝ) (hr : 1/4≤r ∧ r≤1/3) (z : Circle) :
    center b+r • (z : Plane)∈outsideBase := by
  have hr0 : 0≤r := by linarith
  have hn : ‖r • (z : Plane)‖=r := by
    rw [norm_smul,Real.norm_of_nonneg hr0,Circle.norm_coe,mul_one]
  refine ⟨mem_closedBall_zero_iff.mpr ?_,?_⟩
  · have ht := norm_add_le (center b) (r • (z : Plane))
    rw [norm_center,hn] at ht
    linarith
  · have hdist (c : Bool) : portRadius≤dist (center b+r • (z : Plane)) (center c) := by
      by_cases hc : c=b
      · subst c
        rw [dist_eq_norm,add_sub_cancel_left,hn]
        norm_num only [portRadius]
        exact hr.1
      · have ht := dist_triangle (center b) (center b+r • (z : Plane)) (center c)
        have hc' : b≠c := Ne.symm hc
        rw [dist_center_of_ne hc',dist_eq_norm,show center b-(center b+r • (z : Plane)) =
          -(r • (z : Plane)) by abel,norm_neg,hn] at ht
        norm_num only [portRadius]
        linarith
    rintro (h|h)
    · exact not_lt_of_ge (hdist false) (by simpa [GlobalSelfPlumbing.center] using mem_ball.mp h)
    · exact not_lt_of_ge (hdist true) (by simpa [GlobalSelfPlumbing.center] using mem_ball.mp h)

def outerBaseCircle : C(Circle,outsideBase) :=
  ⟨fun z => ⟨(3 : ℝ) • (z : Plane),outerRim_mem 3 (by norm_num) z⟩,
    (continuous_subtype_val.const_smul (3 : ℝ)).subtype_mk _⟩

def outerSourceCircle (s : Bool) : C(Circle,surfaceSet s) :=
  (outsideGraph s).comp outerBaseCircle

def outerRadialHomotopy (s : Bool) :
    ((scaledSurface s).comp (closedPantsCircle 0)).Homotopy (outerSourceCircle s) where
  toFun p := outsideGraph s ⟨(2+(p.1 : ℝ)) • (p.2 : Plane),
    outerRim_mem _ (by constructor <;> linarith [p.1.property.1,p.1.property.2]) p.2⟩
  continuous_toFun := (outsideGraph s).continuous.comp
    (((continuous_const.add (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  map_zero_left z := by
    apply congrArg (outsideGraph s)
    apply Subtype.ext
    norm_num
    simpa only [Complex.real_smul,Complex.ofReal_ofNat] using (scaledPants_outer z).symm
  map_one_left z := by
    apply congrArg (outsideGraph s)
    apply Subtype.ext
    norm_num [outerBaseCircle]

def clockwisePortCircle (s b : Bool) : C(Circle,surfaceSet s) :=
  (portCircleMap s b).comp ⟨fun z => z⁻¹,continuous_inv⟩

def holeRadialHomotopy (s b : Bool) :
    ((scaledSurface s).comp (closedPantsCircle (holeIndex b))).Homotopy
      (clockwisePortCircle s b) where
  toFun p := outsideGraph s ⟨center b+((1/3 : ℝ)-(p.1 : ℝ)/12) • ((p.2⁻¹ : Circle) : Plane),
    portRim_mem b _ (by constructor <;> linarith [p.1.property.1,p.1.property.2]) (p.2⁻¹)⟩
  continuous_toFun := by
    apply (outsideGraph s).continuous.comp
    apply Continuous.subtype_mk
    change Continuous (fun p : unitInterval×Circle =>
      center b+((1/3 : ℝ)-(p.1 : ℝ)/12) • ((p.2⁻¹ : Circle) : Plane))
    fun_prop
  map_zero_left z := by
    apply congrArg (outsideGraph s)
    apply Subtype.ext
    norm_num
    simpa only [Complex.real_smul,Circle.coe_inv,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_ofNat] using (scaledPants_hole b z).symm
  map_one_left z := by
    apply congrArg (outsideGraph s)
    apply Subtype.ext
    change center b+((1/3 : ℝ)-1/12) • ((z⁻¹ : Circle) : Plane) =
      center b+portRadius • ((z⁻¹ : Circle) : Plane)
    norm_num [portRadius]

theorem outerSourceCircle_original (s : Bool) (θ : loopCircle) :
    outerSourceCircle s (AddCircle.homeomorphCircle one_ne_zero θ) =
      sourceBoundaryCircle s θ := by
  rw [←outsideGraph_outer]
  apply congrArg (outsideGraph s)
  apply Subtype.ext
  exact (BoundaryTubeMarking.circleCoordinate_symm_coe θ).symm

end Poincare4D.PreferredFramingPantsBoundaryCell
