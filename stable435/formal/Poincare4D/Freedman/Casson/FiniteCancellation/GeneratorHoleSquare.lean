import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorOutsideCutQuad
import DifferentialGeometry.Topology.PlanarJordan.Regions

/-! Entire original hole disks, with the true short attaching arc matched
pointwise to one full square face. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorHoleSquare
open Set Metric Topology
open DifferentialGeometry.Topology
open GeneratorCapSquare GeneratorMarkedQuadrilateral
abbrev E2 := Schoenflies.Plane

/-- A prescribed proper boundary arc is retained with its WHOLE original
parameter. The complementary arc is derived from the actual circle. -/
theorem exists_arc_square (f : C(unitInterval,E2)) (hf : Function.Injective f)
    (hfs : range f⊆sphere (0:E2) 1) :
    ∃e : closedBall (0:E2) 1≃ₜ(unitInterval×unitInterval),
      ∀t : unitInterval,e ⟨f t,sphere_subset_closedBall (hfs (mem_range_self t))⟩=(t,1) := by
  have hJ : Schoenflies.IsJordanCurve (sphere (0:E2) 1) := by
    simpa using PlanarJordan.isJordanCurve_image_sphere (Homeomorph.refl E2) 0 (by norm_num : (0:ℝ)<1)
  have hne : f 0≠f 1 := fun he=>zero_ne_one (hf he)
  obtain ⟨A,B,hcut⟩ := Schoenflies.exists_isCutPair hJ (hfs (mem_range_self 0)) (hfs (mem_range_self 1)) hne
  have hfa := GeneratorLocalCutBoundary.isArcBetween_range f hf
  have hc : ∃B : Set E2,Schoenflies.IsCutPair (sphere (0:E2) 1) (f 0) (f 1) (range f) B := by
    rcases PlanarJordan.eq_or_eq_of_isArcBetween_subset_isCutPair hcut hfa hfs with ha|hb
    · exact ⟨B,ha ▸ hcut⟩
    · exact ⟨A,hb ▸ hcut.symm⟩
  obtain ⟨B,hB⟩ := hc
  have hu := GeneratorLocalCutBoundary.isArcBetween_range (semicircle true) (injective_semicircle true)
  have hl := GeneratorLocalCutBoundary.isArcBetween_range (semicircle false) (injective_semicircle false)
  rw [semicircle_zero,semicircle_one] at hl
  let M := parameterArcHomeo f (semicircle true) hf (injective_semicircle true)
  obtain ⟨N⟩ := Schoenflies.exists_arcHomeo hB.snd hl
  have hmeet : ∀z∈range f,z∈B→z=f 0∨z=f 1 := by
    intro z hz hz'
    have hm : z∈({f 0,f 1}:Set E2) := hB.inter_eq ▸ ⟨hz,hz'⟩
    exact hm
  obtain ⟨F,hF,hFother⟩ := PlanarJordan.exists_homeomorph_extending_two_arcs hfa hB.snd hu hl
    hmeet semicircles_meet M N
  have hFt (t : unitInterval) : F (f t)=semicircle true t :=
    (hF (mem_range_self t)).trans (parameterArcHomeo_apply _ _ _ _ t)
  have hFc : F '' sphere (0:E2) 1=sphere (0:E2) 1 := by
    have hFB : F '' B=range (semicircle false) := hFother.image_eq.trans N.image_eq
    calc
      F '' sphere (0:E2) 1=F '' (range f∪B) := congrArg (fun S:Set E2=>F '' S) hB.union_eq.symm
      _=range (semicircle true)∪range (semicircle false) := by
        rw [image_union,hF.image_eq.trans M.image_eq,hFB]
      _=sphere (0:E2) 1 := semicircle_range_union
  have hFd : F '' closedBall (0:E2) 1=closedBall (0:E2) 1 := by
    have he := PlanarJordan.image_closedBall_eq_of_image_sphere_eq F (Homeomorph.refl E2)
      0 0 (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1) (by simpa using hFc)
    simpa using he
  let ed : closedBall (0:E2) 1≃ₜclosedBall (0:E2) 1 :=
    (F.image _).trans (Homeomorph.setCongr hFd)
  let e := ed.trans (diskCoordinates.symm.trans capSquare)
  refine ⟨e,?_⟩
  intro t
  have ht : ed ⟨f t,sphere_subset_closedBall (hfs (mem_range_self t))⟩=diskCoordinates (capUpper t) :=
    Subtype.ext ((hFt t).trans (diskCoordinates_capUpper t).symm)
  change capSquare (diskCoordinates.symm (ed _))=(t,1)
  rw [ht,diskCoordinates.symm_apply_apply,capSquare_upper]



open GlobalSelfPlumbing BoundaryPeriodicOutside
variable {r : ℝ}

def normalCoordinates (hr0 : 0<r) : closedBall (0:ℝ) r≃ₜunitInterval where
  toFun u := ⟨((u:ℝ)+r)/(2*r),by
    have hu : |(u:ℝ)|≤r := by simpa only [Real.norm_eq_abs] using mem_closedBall_zero_iff.mp u.property
    constructor
    · exact div_nonneg (by linarith [(abs_le.mp hu).1]) (by positivity)
    · apply (div_le_one (by positivity : 0<2*r)).mpr
      linarith [(abs_le.mp hu).2]⟩
  invFun t := ⟨r*(2*(t:ℝ)-1),mem_closedBall_zero_iff.mpr (by
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> nlinarith [t.property.1,t.property.2])⟩
  left_inv u := by apply Subtype.ext; change r*(2*(((u:ℝ)+r)/(2*r))-1)=(u:ℝ); field_simp; ring
  right_inv t := by apply Subtype.ext; change (r*(2*(t:ℝ)-1)+r)/(2*r)=(t:ℝ); field_simp; ring
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; fun_prop

def shortAngle (b : Bool) (r : ℝ) (t : unitInterval) : ℝ :=
  if b then -(r*(2*(t:ℝ)-1))/2 else (r*(2*(t:ℝ)-1))/2

def shortArc (b : Bool) (r : ℝ) : C(unitInterval,E2) :=
  ⟨fun t=>Complex.orthonormalBasisOneI.repr (Complex.I*(Circle.exp (shortAngle b r t):ℂ)),by
    apply Complex.orthonormalBasisOneI.repr.continuous.comp
    apply continuous_const.mul
    apply continuous_subtype_val.comp
    apply Circle.exp.continuous.comp
    cases b
    · change Continuous (fun t : unitInterval=>r*(2*(t:ℝ)-1)/2)
      fun_prop
    · change Continuous (fun t : unitInterval=> -(r*(2*(t:ℝ)-1))/2)
      fun_prop⟩

theorem shortAngle_mem (hr0 : 0<r) (b : Bool) (t : unitInterval) : shortAngle b r t∈Icc (-r/2) (r/2) := by
  have ht0 := t.property.1
  have ht1 := t.property.2
  cases b <;> simp only [shortAngle,Bool.false_eq_true,↓reduceIte] <;> constructor <;> nlinarith

theorem injective_shortArc (hr0 : 0<r) (hrpi : r<Real.pi) (b : Bool) : Function.Injective (shortArc b r) := by
  intro t u he
  have hm := mul_left_cancel₀ Complex.I_ne_zero (Complex.orthonormalBasisOneI.repr.injective he)
  have hc : Circle.exp (shortAngle b r t)=Circle.exp (shortAngle b r u) := Subtype.ext hm
  have ha := Circle.exp_injOn_Icc (a:= -r/2) (b:=r/2) (by linarith [Real.pi_pos])
    (shortAngle_mem hr0 b t) (shortAngle_mem hr0 b u) hc
  apply Subtype.ext
  cases b <;> simp only [shortAngle,Bool.false_eq_true,↓reduceIte] at ha <;> nlinarith

theorem shortArc_mem_sphere (b : Bool) (r : ℝ) (t : unitInterval) : shortArc b r t∈sphere (0:E2) 1 := by
  rw [mem_sphere_zero_iff_norm]
  change ‖Complex.orthonormalBasisOneI.repr (Complex.I*(Circle.exp _:ℂ))‖=1
  rw [Complex.orthonormalBasisOneI.repr.norm_map,norm_mul,Complex.norm_I,Circle.norm_coe,mul_one]

def holeArc (b : Bool) (r : ℝ) (t : unitInterval) : GeneratorRadiusChange.HandleDisk :=
  ⟨Complex.I*(Circle.exp (shortAngle b r t):ℂ),mem_closedBall_zero_iff.mpr (by
    rw [norm_mul,Complex.norm_I,Circle.norm_coe,mul_one])⟩

def arcSquare (hr0 : 0<r) (hrpi : r<Real.pi) (b : Bool) : closedBall (0:E2) 1≃ₜ(unitInterval×unitInterval) :=
  (exists_arc_square (shortArc b r) (injective_shortArc hr0 hrpi b)
    (by rintro x ⟨t,rfl⟩; exact shortArc_mem_sphere b r t)).choose

def holeSquare (hr0 : 0<r) (hrpi : r<Real.pi) (b : Bool) :
    GeneratorRadiusChange.HandleDisk≃ₜ(unitInterval×unitInterval) :=
  diskCoordinates.trans ((arcSquare hr0 hrpi b).trans (Homeomorph.prodComm _ _))

/-- The real transverse parameter of the ORIGINAL ribbon end is retained. -/
theorem holeSquare_arc (hr0 : 0<r) (hrpi : r<Real.pi) (b : Bool) (t : unitInterval) :
    holeSquare hr0 hrpi b (holeArc b r t)=(1,t) := by
  have he := (exists_arc_square (shortArc b r) (injective_shortArc hr0 hrpi b)
    (by rintro x ⟨t,rfl⟩; exact shortArc_mem_sphere b r t)).choose_spec t
  change (arcSquare hr0 hrpi b (diskCoordinates (holeArc b r t))).swap=(1,t)
  rw [show diskCoordinates (holeArc b r t)=⟨shortArc b r t,sphere_subset_closedBall (shortArc_mem_sphere b r t)⟩ from rfl]
  rw [show arcSquare hr0 hrpi b ⟨shortArc b r t,_⟩=(t,1) from he]
  rfl

theorem holeSquare_face_iff (hr0 : 0<r) (hrpi : r<Real.pi) (b : Bool) (p : GeneratorRadiusChange.HandleDisk) :
    (holeSquare hr0 hrpi b p).1=1↔∃t : unitInterval,p=holeArc b r t := by
  constructor
  · intro hp
    refine ⟨(holeSquare hr0 hrpi b p).2,?_⟩
    apply (holeSquare hr0 hrpi b).injective
    rw [holeSquare_arc]
    exact Prod.ext hp rfl
  · rintro ⟨t,rfl⟩
    rw [holeSquare_arc]
end Poincare4D.CoreFramedTubeBridge.GeneratorHoleSquare
