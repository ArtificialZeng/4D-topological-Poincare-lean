import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorMarkedQuadrilateral

/-! The complete ACTUAL local remainder is a square with its two original
seams on opposite faces, and all four boundary parameters retained. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorLocalCutSquare
open Set Metric Topology
open DifferentialGeometry.Topology
open GeneratorAnnulusCut GeneratorLocalCutBoundary GeneratorLocalCutDisk
open GeneratorMarkedQuadrilateral
variable {r : ℝ}

def reverse (f : C(unitInterval,E2)) : C(unitInterval,E2) :=
  ⟨fun t=>f (unitInterval.symm t),f.continuous.comp unitInterval.continuous_symm⟩

private theorem symm_eq_zero (t : unitInterval) : unitInterval.symm t=0↔t=1 := by
  rw [←unitInterval.symm_one,unitInterval.symm_inj]
private theorem symm_eq_one (t : unitInterval) : unitInterval.symm t=1↔t=0 := by
  rw [←unitInterval.symm_zero,unitInterval.symm_inj]

def actualQuad (negative : Bool) (hr0 : 0<r) (hr : r<ExplicitProtectedTube.radius negative)
    (hstrip : r≤GeneratorOutsideRibbon.radius) : Quad where
  f := seamCurve negative hr0 hr false
  g := reverse (portCurve negative hr0 hr hstrip true)
  h := reverse (seamCurve negative hr0 hr true)
  k := portCurve negative hr0 hr hstrip false
  fi := (isClosedEmbedding_planeMap negative hr0 hr).injective.comp
    (isClosedEmbedding_localSeam negative hr0 hr false).injective
  gi := ((isClosedEmbedding_planeMap negative hr0 hr).injective.comp
    (fun _ _ he=>(isClosedEmbedding_portLong negative hr0 hr true).injective (congrArg Subtype.val he))).comp
      unitInterval.symm_bijective.injective
  hi := ((isClosedEmbedding_planeMap negative hr0 hr).injective.comp
    (isClosedEmbedding_localSeam negative hr0 hr true).injective).comp unitInterval.symm_bijective.injective
  ki := (isClosedEmbedding_planeMap negative hr0 hr).injective.comp
    (fun _ _ he=>(isClosedEmbedding_portLong negative hr0 hr false).injective (congrArg Subtype.val he))
  fg := by
    intro t u
    change seamCurve negative hr0 hr false t=portCurve negative hr0 hr hstrip true (unitInterval.symm u)↔_
    rw [seamCurve_eq_portCurve_iff]
    simp only [endTime,Bool.false_eq_true,↓reduceIte,symm_eq_one]
  gh := by
    intro t u
    change portCurve negative hr0 hr hstrip true (unitInterval.symm t)=seamCurve negative hr0 hr true (unitInterval.symm u)↔_
    rw [eq_comm,seamCurve_eq_portCurve_iff]
    simp only [endTime,↓reduceIte,symm_eq_one,symm_eq_zero]
    tauto
  hk := by
    intro t u
    change seamCurve negative hr0 hr true (unitInterval.symm t)=portCurve negative hr0 hr hstrip false u↔_
    rw [seamCurve_eq_portCurve_iff]
    simp only [endTime,Bool.false_eq_true,↓reduceIte,symm_eq_zero]
  kf := by
    intro t u
    rw [eq_comm,seamCurve_eq_portCurve_iff]
    simp only [endTime,Bool.false_eq_true,↓reduceIte]
    tauto
  fh := fun t u=>seamCurves_disjoint negative hr0 hr t (unitInterval.symm u)
  gk := fun t u he=>portCurves_disjoint negative hr0 hr hstrip u (unitInterval.symm t) he.symm

def point (x y : ℝ) : E2 := Schoenflies.Plane.mk (1-2*x) (2*y-1)
@[simp] theorem point_zero (x y : ℝ) : point x y 0=1-2*x := rfl
@[simp] theorem point_one (x y : ℝ) : point x y 1=2*y-1 := rfl

def faceLeft : C(unitInterval,E2) := ⟨fun t=>point 0 t,by unfold point; fun_prop⟩
def faceTop : C(unitInterval,E2) := ⟨fun t=>point t 1,by unfold point; fun_prop⟩
def faceRight : C(unitInterval,E2) := ⟨fun t=>point 1 (1-(t:ℝ)),by unfold point; fun_prop⟩
def faceBottom : C(unitInterval,E2) := ⟨fun t=>point (1-(t:ℝ)) 0,by unfold point; fun_prop⟩

private theorem point_eq {x y a b : ℝ} (he : point x y=point a b) : x=a∧y=b := by
  have h0 := congrArg (fun z:E2=>z 0) he
  have h1 := congrArg (fun z:E2=>z 1) he
  simp only [point_zero,point_one] at h0 h1
  constructor <;> linarith

def squareQuad : Quad where
  f := faceLeft
  g := faceTop
  h := faceRight
  k := faceBottom
  fi := by
    intro t u he
    have h := (point_eq he).2
    exact Subtype.ext h
  gi := by
    intro t u he
    have h := (point_eq he).1
    exact Subtype.ext h
  hi := by
    intro t u he
    have h := (point_eq he).2
    apply Subtype.ext
    change 1-(t:ℝ)=1-(u:ℝ) at h
    linarith
  ki := by
    intro t u he
    have h := (point_eq he).1
    apply Subtype.ext
    change 1-(t:ℝ)=1-(u:ℝ) at h
    linarith
  fg := by
    intro t u
    constructor
    · intro he
      have hp := point_eq he
      exact ⟨Subtype.ext (hp.2),Subtype.ext (hp.1).symm⟩
    · rintro ⟨rfl,rfl⟩; simp [faceLeft,faceTop,point]
  gh := by
    intro t u
    constructor
    · intro he
      have hp := point_eq he
      have h := hp.2
      refine ⟨Subtype.ext (hp.1),Subtype.ext ?_⟩
      change 1=1-(u:ℝ) at h
      change (u:ℝ)=0
      linarith
    · rintro ⟨rfl,rfl⟩; simp [faceTop,faceRight,point]
  hk := by
    intro t u
    constructor
    · intro he
      have hp := point_eq he
      have h0 := hp.1
      have h1 := hp.2
      constructor <;> apply Subtype.ext
      · change 1-(t:ℝ)=0 at h1; change (t:ℝ)=1; linarith
      · change 1=1-(u:ℝ) at h0; change (u:ℝ)=0; linarith
    · rintro ⟨rfl,rfl⟩; simp [faceRight,faceBottom,point]
  kf := by
    intro t u
    constructor
    · intro he
      have hp := point_eq he
      have h0 := hp.1
      refine ⟨Subtype.ext ?_,Subtype.ext (hp.2).symm⟩
      change 1-(t:ℝ)=0 at h0
      change (t:ℝ)=1
      linarith
    · rintro ⟨rfl,rfl⟩; simp [faceBottom,faceLeft,point]
  fh := by
    intro t u he
    have h0 := (point_eq he).1
    norm_num at h0
  gk := by
    intro t u he
    have h1 := (point_eq he).2
    norm_num at h1

/-- One ambient map matches every original seam/port parameter. -/
theorem exists_marked_plane_homeomorph (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    ∃F : E2≃ₜE2,
      (∀t : unitInterval,F (seamCurve negative hr0 hr false t)=point 0 t)∧
      (∀t : unitInterval,F (seamCurve negative hr0 hr true t)=point 1 t)∧
      (∀t : unitInterval,F (portCurve negative hr0 hr hstrip false t)=point (1-(t:ℝ)) 0)∧
      (∀t : unitInterval,F (portCurve negative hr0 hr hstrip true t)=point (1-(t:ℝ)) 1) := by
  obtain ⟨F,hf,hg,hh,hk⟩ := (actualQuad negative hr0 hr hstrip).exists_ambient squareQuad
  refine ⟨F,hf,?_,hk,?_⟩
  · intro t
    have he := hh (unitInterval.symm t)
    change F (seamCurve negative hr0 hr true (unitInterval.symm (unitInterval.symm t)))=
      point 1 (1-(unitInterval.symm t:ℝ)) at he
    simpa only [unitInterval.symm_symm,unitInterval.coe_symm_eq,sub_sub_cancel] using he
  · intro t
    have he := hg (unitInterval.symm t)
    change F (portCurve negative hr0 hr hstrip true (unitInterval.symm (unitInterval.symm t)))=
      point (unitInterval.symm t) 1 at he
    simpa only [unitInterval.symm_symm,unitInterval.coe_symm_eq] using he



theorem range_faceLeft : range faceLeft=Schoenflies.sideRight := by
  ext x
  rw [Schoenflies.mem_sideRight]
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨by norm_num [faceLeft,point],?_⟩
    change |2*(t:ℝ)-1|≤1
    exact abs_le.mpr ⟨by linarith [t.property.1],by linarith [t.property.2]⟩
  · rintro ⟨hx0,hx1⟩
    let t : unitInterval := ⟨(x 1+1)/2,by constructor <;> linarith [(abs_le.mp hx1).1,(abs_le.mp hx1).2]⟩
    refine ⟨t,?_⟩
    ext i; fin_cases i
    · change 1-2*0=x 0; linarith
    · change 2*((x 1+1)/2)-1=x 1; ring

theorem range_faceTop : range faceTop=Schoenflies.sideTop := by
  have he : faceTop=GeneratorCapSquare.topFace := by
    ext t i
    fin_cases i <;> norm_num [faceTop,point,GeneratorCapSquare.topFace]
  rw [he,GeneratorCapSquare.range_topFace]

theorem range_faceRight : range faceRight=Schoenflies.sideLeft := by
  ext x
  rw [Schoenflies.mem_sideLeft]
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨by norm_num [faceRight,point],?_⟩
    change |2*(1-(t:ℝ))-1|≤1
    exact abs_le.mpr ⟨by linarith [t.property.2],by linarith [t.property.1]⟩
  · rintro ⟨hx0,hx1⟩
    let t : unitInterval := ⟨(1-x 1)/2,by constructor <;> linarith [(abs_le.mp hx1).1,(abs_le.mp hx1).2]⟩
    refine ⟨t,?_⟩
    ext i; fin_cases i
    · change 1-2*1=x 0; linarith
    · change 2*(1-(1-x 1)/2)-1=x 1; ring

theorem range_faceBottom : range faceBottom=Schoenflies.sideBottom := by
  ext x
  rw [Schoenflies.mem_sideBottom]
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨by norm_num [faceBottom,point],?_⟩
    change |1-2*(1-(t:ℝ))|≤1
    exact abs_le.mpr ⟨by linarith [t.property.1],by linarith [t.property.2]⟩
  · rintro ⟨hx1,hx0⟩
    let t : unitInterval := ⟨(x 0+1)/2,by constructor <;> linarith [(abs_le.mp hx0).1,(abs_le.mp hx0).2]⟩
    refine ⟨t,?_⟩
    ext i; fin_cases i
    · change 1-2*(1-(x 0+1)/2)=x 0; ring
    · change 2*0-1=x 1; linarith

def markedPlane (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) : E2≃ₜE2 :=
  (exists_marked_plane_homeomorph negative hr0 hr hstrip).choose

theorem markedPlane_seam (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (b : Bool) (t : unitInterval) :
    markedPlane negative hr0 hr hstrip (seamCurve negative hr0 hr b t)=point (if b then 1 else 0) t := by
  cases b
  · exact (exists_marked_plane_homeomorph negative hr0 hr hstrip).choose_spec.1 t
  · exact (exists_marked_plane_homeomorph negative hr0 hr hstrip).choose_spec.2.1 t

theorem markedPlane_port (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (b : Bool) (t : unitInterval) :
    markedPlane negative hr0 hr hstrip (portCurve negative hr0 hr hstrip b t)=point (1-(t:ℝ)) (if b then 1 else 0) := by
  cases b
  · exact (exists_marked_plane_homeomorph negative hr0 hr hstrip).choose_spec.2.2.1 t
  · exact (exists_marked_plane_homeomorph negative hr0 hr hstrip).choose_spec.2.2.2 t

theorem markedPlane_boundary (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    markedPlane negative hr0 hr hstrip '' boundaryCurveSet negative hr0 hr hstrip=Schoenflies.modelCurve := by
  let F := markedPlane negative hr0 hr hstrip
  have hs (b : Bool) : F '' range (seamCurve negative hr0 hr b)=range (fun t : unitInterval=>point (if b then 1 else 0) t) := by
    rw [←range_comp]
    exact congrArg range (funext (markedPlane_seam negative hr0 hr hstrip b))
  have hp (b : Bool) : F '' range (portCurve negative hr0 hr hstrip b)=range (fun t : unitInterval=>point (1-(t:ℝ)) (if b then 1 else 0)) := by
    rw [←range_comp]
    exact congrArg range (funext (markedPlane_port negative hr0 hr hstrip b))
  have hrrev : range (fun t : unitInterval=>point 1 t)=range faceRight := by
    rw [show faceRight=reverse ⟨fun t=>point 1 t,by unfold point; fun_prop⟩ from rfl]
    change range (fun t : unitInterval=>point 1 t)=range ((fun t : unitInterval=>point 1 t)∘unitInterval.symm)
    rw [range_comp,unitInterval.symm_bijective.surjective.range_eq,image_univ]
  have htrev : range (fun t : unitInterval=>point (1-(t:ℝ)) 1)=range faceTop := by
    change range ((fun t : unitInterval=>point t 1)∘unitInterval.symm)=range faceTop
    rw [range_comp,unitInterval.symm_bijective.surjective.range_eq,image_univ]
    rfl
  change F '' _=_
  rw [boundaryCurveSet,image_union,image_union,image_union,hs,hp,hs,hp]
  simp only [Bool.false_eq_true,↓reduceIte]
  change range faceLeft ∪ ((range faceBottom ∪ range (fun t : unitInterval=>point 1 t))∪range (fun t : unitInterval=>point (1-(t:ℝ)) 1))=_
  rw [hrrev,htrev,range_faceLeft,range_faceRight,range_faceTop,range_faceBottom,Schoenflies.modelCurve_eq_sides]
  ext x; simp only [mem_union]; tauto

theorem markedPlane_region (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    markedPlane negative hr0 hr hstrip '' range (planeMap negative hr0 hr)=Schoenflies.Plane.closedSquare 0 1 := by
  let F := (planeStraightening negative hr0 hr hstrip).trans (markedPlane negative hr0 hr hstrip)
  have hb : F '' sphere (0:E2) 1=Schoenflies.modelCurve := by
    change (markedPlane negative hr0 hr hstrip∘planeStraightening negative hr0 hr hstrip) '' _=_
    rw [image_comp (markedPlane negative hr0 hr hstrip) (planeStraightening negative hr0 hr hstrip),planeStraightening_sphere,markedPlane_boundary]
  have hc := PlanarJordan.image_closedBall_eq_closure_inside_image_sphere F 0 (by norm_num : (0:ℝ)<1)
  rw [hb,closure_eq_self_union_frontier,(Schoenflies.jordan_curve_theorem Schoenflies.isJordanCurve_modelCurve).frontier_inside,
    union_comm,Schoenflies.modelCurve_union_inside] at hc
  change (markedPlane negative hr0 hr hstrip∘planeStraightening negative hr0 hr hstrip) '' _=_ at hc
  rw [image_comp (markedPlane negative hr0 hr hstrip) (planeStraightening negative hr0 hr hstrip),planeStraightening_closedBall] at hc
  exact hc

/-- Entire actual local piece, with BOTH original generator seams kept pointwise. -/
def localSquare (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    LocalKept negative hr ≃ₜ (unitInterval×unitInterval) :=
  (isClosedEmbedding_planeMap negative hr0 hr).isEmbedding.toHomeomorph.trans
    (((markedPlane negative hr0 hr hstrip).image _).trans
      ((Homeomorph.setCongr (markedPlane_region negative hr0 hr hstrip)).trans GeneratorCapSquare.squareCoordinates))

theorem localSquare_seam (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (b : Bool) (t : unitInterval) :
    localSquare negative hr0 hr hstrip (localSeam negative hr0 hr b t)=((if b then 1 else 0),t) := by
  have h := markedPlane_seam negative hr0 hr hstrip b t
  apply Prod.ext <;> apply Subtype.ext
  · change (1-(markedPlane negative hr0 hr hstrip (planeMap negative hr0 hr (localSeam negative hr0 hr b t))) 0)/2= _
    change (1-(markedPlane negative hr0 hr hstrip (seamCurve negative hr0 hr b t)) 0)/2=_
    rw [h,point_zero]
    cases b <;> norm_num
  · change ((markedPlane negative hr0 hr hstrip (planeMap negative hr0 hr (localSeam negative hr0 hr b t))) 1+1)/2= _
    change ((markedPlane negative hr0 hr hstrip (seamCurve negative hr0 hr b t)) 1+1)/2=_
    rw [h,point_one]
    ring

theorem localSquare_port (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (b : Bool) (t : unitInterval) :
    localSquare negative hr0 hr hstrip (localPortLong negative hr0 hr hstrip b t)=(unitInterval.symm t,(if b then 1 else 0)) := by
  have h := markedPlane_port negative hr0 hr hstrip b t
  apply Prod.ext <;> apply Subtype.ext
  · change (1-(markedPlane negative hr0 hr hstrip (portCurve negative hr0 hr hstrip b t)) 0)/2=(unitInterval.symm t:ℝ)
    rw [h,point_zero,unitInterval.coe_symm_eq]
    ring
  · change ((markedPlane negative hr0 hr hstrip (portCurve negative hr0 hr hstrip b t)) 1+1)/2= _
    rw [h,point_one]
    cases b <;> norm_num
end Poincare4D.CoreFramedTubeBridge.GeneratorLocalCutSquare
