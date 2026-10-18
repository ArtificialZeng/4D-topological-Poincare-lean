import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorCentralBoundaryCurve

/-! The four fully marked arcs are the ENTIRE boundary of the central
actual disk; they are not a smaller interior Jordan curve. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorCentralBoundaryRecognition
open Set Metric Topology
open DifferentialGeometry.Topology
open GeneratorCentralCompression GeneratorCentralBoundaryCurve GeneratorCompressionOutside
open GeneratorAnnulusCut GeneratorCapSquare GeneratorLocalCutSquare GeneratorLocalCutBoundary
variable {r : ℝ}

private theorem diskCoordinates_lowerCap (t : unitInterval) :
    (diskCoordinates (lowerCap t):Schoenflies.Plane)=semicircle false t := by
  change Complex.orthonormalBasisOneI.repr (Circle.exp (-Real.pi*(t:ℝ)):ℂ)=
    Complex.orthonormalBasisOneI.repr (Circle.exp ((-1)*Real.pi*(t:ℝ)):ℂ)
  congr 3
  ring

private theorem lowerCap_eq_upper (t u : unitInterval) (he : lowerCap t=capUpper u) : u=0∨u=1 := by
  have hh : semicircle true u=semicircle false t := by
    rw [←diskCoordinates_capUpper,←diskCoordinates_lowerCap]
    exact congrArg (fun d : GeneratorRadiusChange.HandleDisk=>(diskCoordinates d:Schoenflies.Plane)) he.symm
  rcases semicircles_meet (semicircle true u) (mem_range_self u) ⟨t,hh.symm⟩ with h|h
  · exact Or.inl (injective_semicircle true h)
  · exact Or.inr (injective_semicircle true h)

private theorem lowerCap_middle_bottom (t : unitInterval)
    (h0 : 0<((capSquare (lowerCap t)).1:ℝ))
    (h1 : ((capSquare (lowerCap t)).1:ℝ)<1) : (capSquare (lowerCap t)).2=0 := by
  let u := (capSquare (lowerCap t)).1
  let v := (capSquare (lowerCap t)).2
  by_contra hv
  have hv0 : 0<(v:ℝ) := lt_of_le_of_ne v.property.1 (fun he=>hv (Subtype.ext he.symm))
  by_cases hv1 : v=1
  · obtain ⟨a,ha⟩ := (capSquare_top_iff (lowerCap t)).mp hv1
    have hu : u=a := by
      have he := congrArg (fun d : GeneratorRadiusChange.HandleDisk=>(capSquare d).1) ha
      rw [capSquare_upper] at he
      exact he
    rcases lowerCap_eq_upper t a ha with ha|ha
    · have hh := congrArg Subtype.val (hu.trans ha)
      change ((capSquare (lowerCap t)).1:ℝ)=0 at hh
      linarith
    · have hh := congrArg Subtype.val (hu.trans ha)
      change ((capSquare (lowerCap t)).1:ℝ)=1 at hh
      linarith
  · have hvlt : (v:ℝ)<1 := lt_of_le_of_ne v.property.2 (fun he=>hv1 (Subtype.ext he))
    have hn := GeneratorOutsideKeptRegion.norm_lt_one_of_square_interior capSquare (lowerCap t) ⟨h0,h1,hv0,hvlt⟩
    rw [show ‖(lowerCap t:GlobalSelfPlumbing.Plane)‖=1 from Circle.norm_coe _] at hn
    exact (lt_irrefl 1) hn

theorem point_mem_modelCurve (p : unitInterval×unitInterval)
    (hp : p.1=0∨p.1=1∨p.2=0∨p.2=1) :
    point (p.1:ℝ) (p.2:ℝ)∈Schoenflies.modelCurve := by
  rw [Schoenflies.modelCurve_eq_sides]
  rcases hp with hp|hp|hp|hp
  · have he : point (p.1:ℝ) (p.2:ℝ)∈Schoenflies.sideRight := by
      rw [hp,←range_faceLeft]
      exact mem_range_self p.2
    simp only [mem_union]
    tauto
  · have he : point (p.1:ℝ) (p.2:ℝ)∈Schoenflies.sideLeft := by
      rw [hp,←range_faceRight]
      exact ⟨unitInterval.symm p.2,by simp [faceRight,unitInterval.coe_symm_eq]⟩
    simp only [mem_union]
    tauto
  · have he : point (p.1:ℝ) (p.2:ℝ)∈Schoenflies.sideBottom := by
      rw [hp,←range_faceBottom]
      exact ⟨unitInterval.symm p.1,by simp [faceBottom,unitInterval.coe_symm_eq]⟩
    simp only [mem_union]
    tauto
  · have he : point (p.1:ℝ) (p.2:ℝ)∈Schoenflies.sideTop := by
      rw [hp,←range_faceTop]
      exact mem_range_self p.1
    simp only [mem_union]
    tauto

theorem centralPlane_value (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (p : Central negative hr0 hr) :
    centralPlane negative hr0 hr hstrip p=point ((centralSquare negative hr0 hr hstrip p).1:ℝ)
      ((centralSquare negative hr0 hr hstrip p).2:ℝ) := rfl

theorem lowerCap_mem_modelCurve (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (b : Bool) (t : unitInterval) :
    centralPlane negative hr0 hr hstrip (adjunctionLower (i:=localAttach negative hr0 hr)
      GeneratorCentralCompression.capAttach (b,lowerCap t))∈Schoenflies.modelCurve := by
  rw [centralPlane_value]
  apply point_mem_modelCurve
  let u := (capSquare (lowerCap t)).1
  let v := (capSquare (lowerCap t)).2
  by_cases hu0 : u=0
  · exact Or.inr (Or.inr (Or.inl hu0))
  by_cases hu1 : u=1
  · exact Or.inr (Or.inr (Or.inr hu1))
  have hv : v=0 := lowerCap_middle_bottom t
    (lt_of_le_of_ne u.property.1 (fun he=>hu0 (Subtype.ext he.symm)))
    (lt_of_le_of_ne u.property.2 (fun he=>hu1 (Subtype.ext he)))
  have hheight : ((centralSquare negative hr0 hr hstrip
      (adjunctionLower (i:=localAttach negative hr0 hr) GeneratorCentralCompression.capAttach (b,lowerCap t))).1:ℝ)=
      (if b then 3-(v:ℝ) else (v:ℝ))/3 := rfl
  cases b
  · left
    apply Subtype.ext
    change _=(0:ℝ)
    rw [hheight,hv]
    norm_num
  · right; left
    apply Subtype.ext
    change _=(1:ℝ)
    rw [hheight,hv]
    norm_num

theorem localPort_mem_modelCurve (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (b : Bool) (t : unitInterval) :
    centralPlane negative hr0 hr hstrip (adjunctionCell (localAttach negative hr0 hr)
      GeneratorCentralCompression.capAttach (localPortLong negative hr0 hr hstrip b t))∈Schoenflies.modelCurve := by
  rw [centralPlane_value]
  apply point_mem_modelCurve
  have hv : (centralSquare negative hr0 hr hstrip (adjunctionCell (localAttach negative hr0 hr)
      GeneratorCentralCompression.capAttach (localPortLong negative hr0 hr hstrip b t))).2=(if b then 1 else 0) := by
    change (localSquare negative hr0 hr hstrip (localPortLong negative hr0 hr hstrip b t)).2=_
    rw [localSquare_port]
  cases b
  · exact Or.inr (Or.inr (Or.inl hv))
  · exact Or.inr (Or.inr (Or.inr hv))

def centralContour (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) : Set Schoenflies.Plane :=
  (centralQuad negative hr0 hrpi hr hstrip).loop '' Icc (0:ℝ) 1

theorem centralContour_eq_modelCurve (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    centralContour negative hr0 hrpi hr hstrip=Schoenflies.modelCurve := by
  apply PlanarJordan.eq_of_isJordanCurve_of_subset
    (show Schoenflies.IsJordanCurve (centralContour negative hr0 hrpi hr hstrip) from
      ⟨_,(centralQuad negative hr0 hrpi hr hstrip).isLoop,rfl⟩) Schoenflies.isJordanCurve_modelCurve
  rw [centralContour,GeneratorMarkedQuadrilateral.Quad.loop_image]
  rintro x ((⟨t,rfl⟩|⟨t,rfl⟩)|(⟨t,rfl⟩|⟨t,rfl⟩))
  · exact lowerCap_mem_modelCurve negative hr0 hr hstrip false t
  · exact localPort_mem_modelCurve negative hr0 hr hstrip true (unitInterval.symm t)
  · exact lowerCap_mem_modelCurve negative hr0 hr hstrip true (unitInterval.symm t)
  · exact localPort_mem_modelCurve negative hr0 hr hstrip false t
end Poincare4D.CoreFramedTubeBridge.GeneratorCentralBoundaryRecognition
