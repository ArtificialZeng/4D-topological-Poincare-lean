import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorLocalCutDisk

/-! A full marked two-disk parametrisation used for the two ACTUAL child
caps: the prescribed upper semicircle is matched pointwise to a square face.
The construction extends a genuine boundary homeomorphism in the plane. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorCapSquare
open Set Metric Topology
open DifferentialGeometry.Topology
open GeneratorLocalCutBoundary
abbrev E2 := Schoenflies.Plane

def parameterArcHomeo (f g : C(unitInterval,E2))
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Schoenflies.ArcHomeo (range f) (range g) (f 0) (f 1) (g 0) (g 1) := by
  classical
  let ef := (f.continuous.isClosedEmbedding hf).isEmbedding.toHomeomorph
  let eg := (g.continuous.isClosedEmbedding hg).isEmbedding.toHomeomorph
  have hfi (x : range f) : Function.invFun f x.val=ef.symm x := by
    rcases x with ⟨x,⟨t,rfl⟩⟩
    change Function.invFun f (f t)=ef.symm (ef t)
    rw [Function.leftInverse_invFun hf,ef.symm_apply_apply]
  have hgi (x : range g) : Function.invFun g x.val=eg.symm x := by
    rcases x with ⟨x,⟨t,rfl⟩⟩
    change Function.invFun g (g t)=eg.symm (eg t)
    rw [Function.leftInverse_invFun hg,eg.symm_apply_apply]
  refine {
    toFun := fun x=>g (Function.invFun f x)
    invFun := fun x=>f (Function.invFun g x)
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_
    leftInvOn := ?_
    rightInvOn := ?_
    image_eq := ?_
    map_left := ?_
    map_right := ?_ }
  · apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun x : range f=>g (Function.invFun f x.val))
    convert g.continuous.comp ef.symm.continuous using 1
    funext x
    rw [hfi]
    rfl
  · apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun x : range g=>f (Function.invFun g x.val))
    convert f.continuous.comp eg.symm.continuous using 1
    funext x
    rw [hgi]
    rfl
  · rintro _ ⟨t,rfl⟩
    dsimp only
    rw [Function.leftInverse_invFun hf,Function.leftInverse_invFun hg]
  · rintro _ ⟨t,rfl⟩
    dsimp only
    rw [Function.leftInverse_invFun hg,Function.leftInverse_invFun hf]
  · ext y
    constructor
    · rintro ⟨x,⟨t,rfl⟩,rfl⟩
      exact mem_range_self _
    · rintro ⟨t,rfl⟩
      exact ⟨f t,mem_range_self t,by dsimp only; rw [Function.leftInverse_invFun hf]⟩
  · rw [Function.leftInverse_invFun hf]
  · rw [Function.leftInverse_invFun hf]

theorem parameterArcHomeo_apply (f g : C(unitInterval,E2))
    (hf : Function.Injective f) (hg : Function.Injective g) (t : unitInterval) :
    (parameterArcHomeo f g hf hg).toFun (f t)=g t := by
  change g (Function.invFun f (f t))=g t
  rw [Function.leftInverse_invFun hf]

def semicircle (upper : Bool) : C(unitInterval,E2) :=
  ⟨fun t=>Complex.orthonormalBasisOneI.repr
    (Circle.exp ((if upper then 1 else -1)*Real.pi*(t:ℝ)):ℂ),by fun_prop⟩

theorem injective_semicircle (upper : Bool) : Function.Injective (semicircle upper) := by
  intro t u h
  have he : Circle.exp ((if upper then 1 else -1)*Real.pi*(t:ℝ))=
      Circle.exp ((if upper then 1 else -1)*Real.pi*(u:ℝ)) :=
    Subtype.ext (Complex.orthonormalBasisOneI.repr.injective h)
  have ht0 := t.property.1
  have ht1 := t.property.2
  have hu0 := u.property.1
  have hu1 := u.property.2
  apply Subtype.ext
  cases upper
  · simp only [Bool.false_eq_true,ite_false,neg_mul,one_mul] at he
    have heq := Circle.exp_injOn_Icc (a:= -Real.pi) (b:=0) (by linarith [Real.pi_pos])
      (⟨by nlinarith [Real.pi_pos],by nlinarith [Real.pi_pos]⟩ : -(Real.pi*(t:ℝ))∈Icc _ _)
      (⟨by nlinarith [Real.pi_pos],by nlinarith [Real.pi_pos]⟩ : -(Real.pi*(u:ℝ))∈Icc _ _) he
    nlinarith [Real.pi_pos]
  · simp only [ite_true,one_mul] at he
    have heq := Circle.exp_injOn_Icc (a:=0) (b:=Real.pi) (by linarith [Real.pi_pos])
      (⟨by nlinarith [Real.pi_pos],by nlinarith [Real.pi_pos]⟩ : Real.pi*(t:ℝ)∈Icc _ _)
      (⟨by nlinarith [Real.pi_pos],by nlinarith [Real.pi_pos]⟩ : Real.pi*(u:ℝ)∈Icc _ _) he
    nlinarith [Real.pi_pos]

theorem semicircle_zero : semicircle false 0=semicircle true 0 := by simp [semicircle]

theorem semicircle_one : semicircle false 1=semicircle true 1 := by
  have he : Circle.exp (-Real.pi)=Circle.exp Real.pi := by
    have h := Circle.exp_sub_two_pi Real.pi
    rw [show Real.pi-2*Real.pi= -Real.pi by ring] at h
    exact h
  simpa only [semicircle,ContinuousMap.coe_mk,Icc.coe_one,mul_one,ite_true,Bool.false_eq_true,ite_false,
    neg_mul,one_mul] using congrArg (fun c : Circle=>Complex.orthonormalBasisOneI.repr (c:ℂ)) he

private theorem circleExp_im (x : ℝ) : (Circle.exp x:ℂ).im=Real.sin x := by
  rw [Circle.coe_exp,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
    Complex.I_im,Complex.I_re,mul_one,mul_zero,zero_add,add_zero]

theorem semicircles_meet (z : E2) (hz : z∈range (semicircle true)) (hz' : z∈range (semicircle false)) :
    z=semicircle true 0 ∨ z=semicircle true 1 := by
  obtain ⟨t,rfl⟩ := hz
  obtain ⟨u,hu⟩ := hz'
  have he : (Circle.exp (Real.pi*(t:ℝ)):ℂ)=(Circle.exp (-Real.pi*(u:ℝ)):ℂ) := by
    simpa only [semicircle,ContinuousMap.coe_mk,ite_true,Bool.false_eq_true,ite_false,neg_mul,one_mul] using
      (Complex.orthonormalBasisOneI.repr.injective hu).symm
  have him := congrArg Complex.im he
  rw [circleExp_im,circleExp_im,show -Real.pi*(u:ℝ)= -(Real.pi*(u:ℝ)) by ring,Real.sin_neg] at him
  by_cases ht0 : t=0
  · exact Or.inl (congrArg (semicircle true) ht0)
  · right
    have ht1 : t=1 := by
      by_contra ht1
      have h0 : 0<(t:ℝ) := lt_of_le_of_ne t.property.1 (fun h=>ht0 (Subtype.ext h.symm))
      have h1 : (t:ℝ)<1 := lt_of_le_of_ne t.property.2 (fun h=>ht1 (Subtype.ext h))
      have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos] : Real.pi*(t:ℝ)<Real.pi)
      have hs' := Real.sin_nonneg_of_mem_Icc (⟨mul_nonneg Real.pi_pos.le u.property.1,
        mul_le_of_le_one_right Real.pi_pos.le u.property.2⟩ : Real.pi*(u:ℝ)∈Icc 0 Real.pi)
      linarith
    exact congrArg (semicircle true) ht1

def topFace : C(unitInterval,E2) :=
  ⟨fun t=>Schoenflies.Plane.mk (1-2*(t:ℝ)) 1,by fun_prop⟩

theorem injective_topFace : Function.Injective topFace := by
  intro t u he
  have h := congrArg (fun p : E2=>p 0) he
  apply Subtype.ext
  change 1-2*(t:ℝ)=1-2*(u:ℝ) at h
  linarith

theorem range_topFace : range topFace=Schoenflies.sideTop := by
  ext x
  rw [Schoenflies.mem_sideTop]
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨rfl,?_⟩
    change |1-2*(t:ℝ)|≤1
    exact abs_le.mpr ⟨by linarith [t.property.2],by linarith [t.property.1]⟩
  · rintro ⟨hx1,hx0⟩
    let t : unitInterval := ⟨(1-x 0)/2,by constructor <;> linarith [(abs_le.mp hx0).1,(abs_le.mp hx0).2]⟩
    refine ⟨t,?_⟩
    ext i
    fin_cases i
    · change 1-2*((1-x 0)/2)=x 0
      ring
    · exact hx1.symm

def otherSides : Set E2 := (Schoenflies.sideRight ∪ Schoenflies.sideBottom) ∪ Schoenflies.sideLeft

theorem otherSides_isArc : Schoenflies.IsArcBetween otherSides Schoenflies.cornerNE Schoenflies.cornerNW := by
  have hrb := Schoenflies.isArcBetween_sideRight.reverse.concatenate Schoenflies.isArcBetween_sideBottom.reverse (by
    intro z hz hz'
    exact Schoenflies.sideBottom_meet_sideRight z hz' hz)
  exact hrb.concatenate Schoenflies.isArcBetween_sideLeft.reverse (by
    intro z hz hz'
    rcases hz with hz|hz
    · have h0 := (Schoenflies.mem_sideRight.mp hz).1
      have h1 := (Schoenflies.mem_sideLeft.mp hz').1
      linarith
    · have h0 := (Schoenflies.mem_sideBottom.mp hz).1
      have h1 := (Schoenflies.mem_sideLeft.mp hz').1
      ext i
      fin_cases i
      · exact h1
      · exact h0)

theorem topFace_meet_otherSides (z : E2) (hz : z∈Schoenflies.sideTop) (hz' : z∈otherSides) :
    z=Schoenflies.cornerNE ∨ z=Schoenflies.cornerNW := by
  have htop := Schoenflies.mem_sideTop.mp hz
  rcases hz' with (hz'|hz')|hz'
  · left
    have hr := Schoenflies.mem_sideRight.mp hz'
    ext i
    fin_cases i
    · exact hr.1
    · exact htop.1
  · have hb := (Schoenflies.mem_sideBottom.mp hz').1
    linarith [htop.1]
  · right
    have hl := Schoenflies.mem_sideLeft.mp hz'
    ext i
    fin_cases i
    · exact hl.1
    · exact htop.1


theorem semicircle_range_union : range (semicircle true) ∪ range (semicircle false)=sphere (0:E2) 1 := by
  apply Subset.antisymm
  · rintro _ (⟨t,rfl⟩|⟨t,rfl⟩) <;> rw [mem_sphere_zero_iff_norm] <;>
      simp only [semicircle,ContinuousMap.coe_mk,LinearIsometryEquiv.norm_map,Circle.norm_coe]
  · intro x hx
    let z : Circle := ⟨Complex.orthonormalBasisOneI.repr.symm x,mem_sphere_zero_iff_norm.mpr (by
      rw [LinearIsometryEquiv.norm_map]
      exact mem_sphere_zero_iff_norm.mp hx)⟩
    let a : ℝ := Complex.arg (z:ℂ)
    have ha0 : -Real.pi<a := Complex.neg_pi_lt_arg _
    have ha1 : a≤Real.pi := Complex.arg_le_pi _
    have hrec : Complex.orthonormalBasisOneI.repr (Circle.exp a:ℂ)=x := by
      rw [Circle.exp_arg]
      exact Complex.orthonormalBasisOneI.repr.apply_symm_apply x
    by_cases h0 : 0≤a
    · let t : unitInterval := ⟨a/Real.pi,div_nonneg h0 Real.pi_pos.le,(div_le_one Real.pi_pos).mpr ha1⟩
      left
      refine ⟨t,?_⟩
      change Complex.orthonormalBasisOneI.repr (Circle.exp (1*Real.pi*(a/Real.pi)):ℂ)=x
      rw [show 1*Real.pi*(a/Real.pi)=a by field_simp]
      exact hrec
    · let t : unitInterval := ⟨-a/Real.pi,div_nonneg (by linarith) Real.pi_pos.le,
        (div_le_one Real.pi_pos).mpr (by linarith)⟩
      right
      refine ⟨t,?_⟩
      change Complex.orthonormalBasisOneI.repr (Circle.exp (-1*Real.pi*(-a/Real.pi)):ℂ)=x
      rw [show -1*Real.pi*(-a/Real.pi)=a by field_simp]
      exact hrec

theorem exists_cap_plane_homeomorph : ∃F : E2≃ₜE2,
    (∀t : unitInterval,F (semicircle true t)=topFace t) ∧
    F '' closedBall (0:E2) 1=Schoenflies.Plane.closedSquare 0 1 ∧
    F '' sphere (0:E2) 1=Schoenflies.modelCurve := by
  have hu := isArcBetween_range (semicircle true) (injective_semicircle true)
  have hl := isArcBetween_range (semicircle false) (injective_semicircle false)
  rw [semicircle_zero,semicircle_one] at hl
  have ht := isArcBetween_range topFace injective_topFace
  have ht0 : topFace 0=Schoenflies.cornerNE := by ext i; fin_cases i <;> norm_num [topFace,Schoenflies.cornerNE]
  have ht1 : topFace 1=Schoenflies.cornerNW := by ext i; fin_cases i <;> norm_num [topFace,Schoenflies.cornerNW]
  have ho := otherSides_isArc
  rw [←ht0,←ht1] at ho
  let M := parameterArcHomeo (semicircle true) topFace (injective_semicircle true) injective_topFace
  obtain ⟨N⟩ := Schoenflies.exists_arcHomeo hl ho
  have hmeet : ∀z∈range topFace,z∈otherSides→z=topFace 0 ∨ z=topFace 1 := by
    intro z hz hz'
    rw [range_topFace] at hz
    simpa only [ht0,ht1] using topFace_meet_otherSides z hz hz'
  obtain ⟨F,hFu,hFl⟩ := PlanarJordan.exists_homeomorph_extending_two_arcs hu hl ht ho semicircles_meet hmeet M N
  have hFtop (t : unitInterval) : F (semicircle true t)=topFace t :=
    (hFu (mem_range_self t)).trans (parameterArcHomeo_apply _ _ _ _ t)
  have hFcircle : F '' sphere (0:E2) 1=Schoenflies.modelCurve := by
    rw [←semicircle_range_union,image_union,hFu.image_eq.trans M.image_eq,hFl.image_eq.trans N.image_eq,range_topFace]
    ext x
    simp only [mem_union,otherSides,Schoenflies.modelCurve_eq_sides]
    tauto
  refine ⟨F,hFtop,?_,hFcircle⟩
  rw [PlanarJordan.image_closedBall_eq_closure_inside_image_sphere F 0 (by norm_num : (0:ℝ)<1),hFcircle,
    closure_eq_self_union_frontier,(Schoenflies.jordan_curve_theorem Schoenflies.isJordanCurve_modelCurve).frontier_inside,
    union_comm,Schoenflies.modelCurve_union_inside]


def squareCoordinates : Schoenflies.Plane.closedSquare (0:E2) 1 ≃ₜ (unitInterval×unitInterval) where
  toFun x := (⟨(1-x.val 0)/2,by
      have h := (Schoenflies.Plane.abs_zero_le_supNorm x.val).trans (Schoenflies.mem_closedSquare_zero_one.mp x.property)
      constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]⟩,
    ⟨(x.val 1+1)/2,by
      have h := (Schoenflies.Plane.abs_one_le_supNorm x.val).trans (Schoenflies.mem_closedSquare_zero_one.mp x.property)
      constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]⟩)
  invFun p := ⟨Schoenflies.Plane.mk (1-2*(p.1:ℝ)) (2*(p.2:ℝ)-1),by
    rw [Schoenflies.mem_closedSquare_zero_one]
    change max |1-2*(p.1:ℝ)| |2*(p.2:ℝ)-1|≤1
    apply max_le
    · exact abs_le.mpr ⟨by linarith [p.1.property.2],by linarith [p.1.property.1]⟩
    · exact abs_le.mpr ⟨by linarith [p.2.property.1],by linarith [p.2.property.2]⟩⟩
  left_inv x := by
    apply Subtype.ext
    ext i
    fin_cases i
    · change 1-2*((1-x.val 0)/2)=x.val 0
      ring
    · change 2*((x.val 1+1)/2)-1=x.val 1
      ring
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      change (1-(1-2*(p.1:ℝ)))/2=(p.1:ℝ)
      ring
    · apply Subtype.ext
      change ((2*(p.2:ℝ)-1)+1)/2=(p.2:ℝ)
      ring
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      fun_prop
    · apply Continuous.subtype_mk
      fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    fun_prop

def capPlaneHomeomorph : E2≃ₜE2 := exists_cap_plane_homeomorph.choose

theorem capPlaneHomeomorph_upper (t : unitInterval) : capPlaneHomeomorph (semicircle true t)=topFace t :=
  exists_cap_plane_homeomorph.choose_spec.1 t

theorem capPlaneHomeomorph_closedBall :
    capPlaneHomeomorph '' closedBall (0:E2) 1=Schoenflies.Plane.closedSquare 0 1 :=
  exists_cap_plane_homeomorph.choose_spec.2.1

theorem capPlaneHomeomorph_sphere :
    capPlaneHomeomorph '' sphere (0:E2) 1=Schoenflies.modelCurve :=
  exists_cap_plane_homeomorph.choose_spec.2.2

def diskCoordinates : GeneratorRadiusChange.HandleDisk ≃ₜ closedBall (0:E2) 1 :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype (fun z=>by
    simp only [mem_closedBall_zero_iff]
    change ‖z‖≤1 ↔ ‖Complex.orthonormalBasisOneI.repr z‖≤1
    rw [LinearIsometryEquiv.norm_map])

/-- A homeomorphism of the WHOLE actual unit normal child disk. -/
def capSquare : GeneratorRadiusChange.HandleDisk ≃ₜ (unitInterval×unitInterval) :=
  diskCoordinates.trans (((capPlaneHomeomorph.image (closedBall (0:E2) 1)).trans
    (Homeomorph.setCongr capPlaneHomeomorph_closedBall)).trans squareCoordinates)

def capUpper (t : unitInterval) : GeneratorRadiusChange.HandleDisk :=
  ⟨(Circle.exp (Real.pi*(t:ℝ)):ℂ),sphere_subset_closedBall (Circle.exp (Real.pi*(t:ℝ))).property⟩

theorem diskCoordinates_capUpper (t : unitInterval) : (diskCoordinates (capUpper t):E2)=semicircle true t := by
  change Complex.orthonormalBasisOneI.repr (Circle.exp (Real.pi*(t:ℝ)):ℂ)=semicircle true t
  simp only [semicircle,ContinuousMap.coe_mk,ite_true,one_mul]

/-- Every point of the original local-time HALF CIRCLE, including both
endpoints, has its prescribed same parameter on the whole square face. -/
theorem capSquare_upper (t : unitInterval) : capSquare (capUpper t)=(t,1) := by
  apply Prod.ext
  · apply Subtype.ext
    change (1-(capPlaneHomeomorph (diskCoordinates (capUpper t):E2)) 0)/2=(t:ℝ)
    rw [diskCoordinates_capUpper,capPlaneHomeomorph_upper]
    change (1-(1-2*(t:ℝ)))/2=(t:ℝ)
    ring
  · apply Subtype.ext
    change ((capPlaneHomeomorph (diskCoordinates (capUpper t):E2)) 1+1)/2=(1:ℝ)
    rw [diskCoordinates_capUpper,capPlaneHomeomorph_upper]
    norm_num [topFace]

theorem capSquare_symm_top (t : unitInterval) : capSquare.symm (t,1)=capUpper t := by
  apply capSquare.injective
  rw [capSquare.apply_symm_apply,capSquare_upper]

theorem capSquare_top_iff (p : GeneratorRadiusChange.HandleDisk) :
    (capSquare p).2=1 ↔ ∃t : unitInterval,p=capUpper t := by
  constructor
  · intro h
    refine ⟨(capSquare p).1,?_⟩
    rw [←capSquare_symm_top]
    apply capSquare.injective
    rw [capSquare.apply_symm_apply]
    exact Prod.ext rfl h
  · rintro ⟨t,rfl⟩
    rw [capSquare_upper]

end Poincare4D.CoreFramedTubeBridge.GeneratorCapSquare
