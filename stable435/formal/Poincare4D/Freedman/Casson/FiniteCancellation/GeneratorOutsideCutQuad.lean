import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorCentralEmbedding

/-! The ACTUAL four-arc contour of the exterior cut: two complete
ribbon edges and the long arcs on BOTH original hole circles. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorOutsideCutQuad
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open BoundaryPeriodicOutside GeneratorMarkedQuadrilateral
variable {r : ℝ}

abbrev SmallStrip (r : ℝ) := unitInterval×closedBall (0:ℝ) r

def strip (hstrip : r≤GeneratorOutsideRibbon.radius) : C(SmallStrip r,Plane) :=
  GeneratorOutsideRibbon.ribbon.comp ⟨fun p=>(p.1,Set.inclusion (closedBall_subset_closedBall hstrip) p.2),
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)⟩

theorem injective_strip (hstrip : r≤GeneratorOutsideRibbon.radius) : Function.Injective (strip hstrip) := by
  intro p q he
  have hp := GeneratorOutsideRibbon.isClosedEmbedding_ribbon.injective he
  apply Prod.ext
  · exact congrArg (fun p : GeneratorOutsideRibbon.Source=>p.1) hp
  · exact Subtype.ext (congrArg (fun p : GeneratorOutsideRibbon.Source=>(p.2:ℝ)) hp)

def endNormal (hr0 : 0<r) (b : Bool) : closedBall (0:ℝ) r :=
  ⟨if b then r else -r,by rw [mem_closedBall_zero_iff,Real.norm_eq_abs]; cases b <;> simp [abs_of_pos hr0]⟩

def edge (hr0 : 0<r) (hstrip : r≤GeneratorOutsideRibbon.radius) (b : Bool) : C(unitInterval,Plane) :=
  (strip hstrip).comp ⟨fun t=>(t,endNormal hr0 b),continuous_id.prodMk continuous_const⟩

def longArc (b : Bool) : C(unitInterval,Plane) :=
  ⟨fun t=>center b+portRadius • (Complex.I*(Circle.exp (r/2+(2*Real.pi-r)*(t:ℝ)):Plane)),by fun_prop⟩

theorem norm_longArc (b : Bool) (t : unitInterval) : dist (longArc (r:=r) b t) (center b)=portRadius := by
  rw [dist_eq_norm]
  change ‖center b+portRadius • (Complex.I*(Circle.exp _:Plane))-center b‖=_
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by norm_num : 0≤portRadius),norm_mul,Complex.norm_I,Circle.norm_coe]
  ring

theorem injective_edge (hr0 : 0<r) (hstrip : r≤GeneratorOutsideRibbon.radius) (b : Bool) : Function.Injective (edge hr0 hstrip b) := by
  intro t u he
  exact congrArg Prod.fst (injective_strip hstrip he)

theorem injective_longArc (hr0 : 0<r) (hrpi : r<Real.pi) (b : Bool) : Function.Injective (longArc (r:=r) b) := by
  intro t u he
  have hh := add_left_cancel he
  have hs : (Complex.I*(Circle.exp (r/2+(2*Real.pi-r)*(t:ℝ)):Plane))=
      (Complex.I*(Circle.exp (r/2+(2*Real.pi-r)*(u:ℝ)):Plane)) :=
    (smul_right_injective Plane (by norm_num [portRadius] : portRadius≠0)) hh
  have he' : Circle.exp (r/2+(2*Real.pi-r)*(t:ℝ))=Circle.exp (r/2+(2*Real.pi-r)*(u:ℝ)) :=
    Subtype.ext (mul_left_cancel₀ Complex.I_ne_zero hs)
  have hc : 0<2*Real.pi-r := by linarith [Real.pi_pos]
  have ht0 := mul_nonneg hc.le t.property.1
  have ht1 := mul_le_of_le_one_right hc.le t.property.2
  have hu0 := mul_nonneg hc.le u.property.1
  have hu1 := mul_le_of_le_one_right hc.le u.property.2
  have ha := Circle.exp_injOn_Icc (a:=r/2) (b:=2*Real.pi-r/2) (by linarith)
    (⟨by linarith,by linarith⟩ : r/2+(2*Real.pi-r)*(t:ℝ)∈Icc _ _)
    (⟨by linarith,by linarith⟩ : r/2+(2*Real.pi-r)*(u:ℝ)∈Icc _ _) he'
  apply Subtype.ext
  nlinarith

private theorem phase_endpoint_iff (hr0 : 0<r) (hrpi : r<Real.pi) (s : Bool) (t : unitInterval) :
    Circle.exp ((if s then r else -r)/2)=Circle.exp (r/2+(2*Real.pi-r)*(t:ℝ)) ↔
      t=(if s then 0 else 1) := by
  have hpos : 0<2*Real.pi-r := by linarith [Real.pi_pos]
  have ht0 := mul_nonneg hpos.le t.property.1
  have ht1 := mul_le_of_le_one_right hpos.le t.property.2
  have hinj := Circle.exp_injOn_Icc (a:=r/2) (b:=2*Real.pi-r/2) (by linarith)
  cases s
  · simp only [Bool.false_eq_true,ite_false]
    rw [←Circle.exp_add_two_pi (-r/2)]
    constructor
    · intro h
      have he := hinj (⟨by linarith,by linarith⟩ : -r/2+2*Real.pi∈Icc _ _)
        (⟨by linarith,by linarith⟩ : r/2+(2*Real.pi-r)*(t:ℝ)∈Icc _ _) h
      apply Subtype.ext
      change (t:ℝ)=1
      nlinarith
    · rintro rfl
      congr 1
      simp only [Icc.coe_one]
      ring
  · simp only [ite_true]
    constructor
    · intro h
      have he := hinj (⟨le_rfl,by linarith⟩ : r/2∈Icc _ _)
        (⟨by linarith,by linarith⟩ : r/2+(2*Real.pi-r)*(t:ℝ)∈Icc _ _) h
      apply Subtype.ext
      change (t:ℝ)=0
      nlinarith
    · rintro rfl
      simp

/-- Exact endpoints, with the left port reversing the transverse angle. -/
theorem edge_eq_longArc_iff (hr0 : 0<r) (hrpi : r<Real.pi)
    (hstrip : r≤GeneratorOutsideRibbon.radius) (s b : Bool) (t u : unitInterval) :
    edge hr0 hstrip s t=longArc (r:=r) b u ↔
      t=(if b then 1 else 0)∧u=(if (s != b) then 0 else 1) := by
  constructor
  · intro he
    let p : GeneratorOutsideRibbon.Source := (t,Set.inclusion (closedBall_subset_closedBall hstrip) (endNormal hr0 s))
    have hd : dist (GeneratorOutsideRibbon.ribbon p) (center b)=portRadius := he ▸ norm_longArc b u
    have ht := GeneratorSeifertPhase.ribbon_meets_port_time p b hd
    refine ⟨ht,?_⟩
    have hp : p=(if b then 1 else 0,p.2) := Prod.ext ht rfl
    change GeneratorOutsideRibbon.ribbon p=longArc b u at he
    rw [hp] at he
    have hphase : Circle.exp ((if (s != b) then r else -r)/2)=Circle.exp (r/2+(2*Real.pi-r)*(u:ℝ)) := by
      have hc : (Complex.I*(Circle.exp ((if (s != b) then r else -r)/2):Plane))=
          Complex.I*(Circle.exp (r/2+(2*Real.pi-r)*(u:ℝ)):Plane) := by
        apply smul_right_injective Plane (by norm_num [portRadius] : portRadius≠0)
        apply add_left_cancel (a:=center b)
        cases b <;> cases s <;> simpa only [p,GeneratorOutsideRibbon.ribbon,ContinuousMap.coe_mk,Function.comp_apply,
          Set.inclusion,GeneratorOutsideCutQuad.endNormal,Bool.false_eq_true,↓reduceIte,
          Bool.bne_false,Bool.bne_true, Bool.not_false,Bool.not_true,Icc.coe_zero,Icc.coe_one,GlobalSelfPlumbing.center,neg_neg,gamma_zero,gamma_one,direction,longArc] using he
      exact Subtype.ext (mul_left_cancel₀ Complex.I_ne_zero hc)
    exact (phase_endpoint_iff hr0 hrpi (s != b) u).mp hphase
  · rintro ⟨ht,hu⟩
    subst t
    subst u
    cases b <;> cases s <;>
      simp only [edge,strip,GeneratorOutsideRibbon.ribbon,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
        GeneratorOutsideCutQuad.endNormal,Set.inclusion,Bool.false_eq_true,↓reduceIte,
        Bool.bne_false,Bool.bne_true,Bool.not_false,Bool.not_true,Icc.coe_zero,Icc.coe_one,GlobalSelfPlumbing.center,neg_neg,gamma_zero,gamma_one,direction,longArc,
        Icc.coe_zero,Icc.coe_one,mul_zero,add_zero]
    all_goals rw [show r/2+(2*Real.pi-r)*1= -r/2+2*Real.pi by ring,Circle.exp_add_two_pi]



def repr : Plane≃ₜE2 := Complex.orthonormalBasisOneI.repr.toHomeomorph

def edgeCurve (hr0 : 0<r) (hstrip : r≤GeneratorOutsideRibbon.radius) (b : Bool) : C(unitInterval,E2) :=
  ⟨fun t=>repr (edge hr0 hstrip b t),repr.continuous.comp (edge hr0 hstrip b).continuous⟩

def portCurve (b : Bool) : C(unitInterval,E2) :=
  ⟨fun t=>repr (longArc (r:=r) b t),repr.continuous.comp (longArc b).continuous⟩

private theorem edges_disjoint (hr0 : 0<r) (hstrip : r≤GeneratorOutsideRibbon.radius) (t u : unitInterval) :
    edge hr0 hstrip false t≠edge hr0 hstrip true u := by
  intro he
  have hp := injective_strip hstrip he
  have hn := congrArg (fun p : SmallStrip r=>(p.2:ℝ)) hp
  change -r=r at hn
  linarith

private theorem ports_disjoint (t u : unitInterval) : longArc (r:=r) true t≠longArc (r:=r) false u := by
  intro he
  have h := dist_triangle (center false) (longArc (r:=r) false u) (center true)
  have hf : dist (center false) (longArc (r:=r) false u)=portRadius := by
    rw [dist_comm]
    exact norm_longArc false u
  have ht : dist (longArc (r:=r) false u) (center true)=portRadius := by
    rw [←he]
    exact norm_longArc true t
  rw [hf,ht] at h
  norm_num [GlobalSelfPlumbing.center,dist_eq_norm,portRadius] at h

def outsideQuad (hr0 : 0<r) (hrpi : r<Real.pi)
    (hstrip : r≤GeneratorOutsideRibbon.radius) : Quad where
  f := edgeCurve hr0 hstrip false
  g := portCurve true
  h := GeneratorLocalCutSquare.reverse (edgeCurve hr0 hstrip true)
  k := portCurve false
  fi := repr.injective.comp (injective_edge hr0 hstrip false)
  gi := repr.injective.comp (injective_longArc hr0 hrpi true)
  hi := (repr.injective.comp (injective_edge hr0 hstrip true)).comp unitInterval.symm_bijective.injective
  ki := repr.injective.comp (injective_longArc hr0 hrpi false)
  fg := by
    intro t u
    change repr (edge hr0 hstrip false t)=repr (longArc true u)↔_
    rw [repr.injective.eq_iff,edge_eq_longArc_iff hr0 hrpi hstrip]
    simp only [↓reduceIte,Bool.bne_true,Bool.not_false]
  gh := by
    intro t u
    change repr (longArc true t)=repr (edge hr0 hstrip true (unitInterval.symm u))↔_
    rw [repr.injective.eq_iff,eq_comm,edge_eq_longArc_iff hr0 hrpi hstrip]
    have hu : unitInterval.symm u=1↔u=0 := by rw [←unitInterval.symm_zero,unitInterval.symm_inj]
    simp only [↓reduceIte,Bool.bne_true,Bool.not_true,Bool.false_eq_true,hu]
    tauto
  hk := by
    intro t u
    change repr (edge hr0 hstrip true (unitInterval.symm t))=repr (longArc false u)↔_
    rw [repr.injective.eq_iff,edge_eq_longArc_iff hr0 hrpi hstrip]
    have ht : unitInterval.symm t=0↔t=1 := by rw [←unitInterval.symm_one,unitInterval.symm_inj]
    simp only [Bool.false_eq_true,↓reduceIte,Bool.bne_false,ht]
  kf := by
    intro t u
    change repr (longArc false t)=repr (edge hr0 hstrip false u)↔_
    rw [repr.injective.eq_iff,eq_comm,edge_eq_longArc_iff hr0 hrpi hstrip]
    simp only [Bool.false_eq_true,↓reduceIte,Bool.bne_false]
    tauto
  fh := fun t u he=>edges_disjoint hr0 hstrip t (unitInterval.symm u) (repr.injective he)
  gk := fun t u he=>ports_disjoint t u (repr.injective he)

def contour (hr0 : 0<r) (hrpi : r<Real.pi) (hstrip : r≤GeneratorOutsideRibbon.radius) : Set E2 :=
  (outsideQuad hr0 hrpi hstrip).loop '' Icc (0:ℝ) 1

theorem isJordanCurve_contour (hr0 : 0<r) (hrpi : r<Real.pi) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    Schoenflies.IsJordanCurve (contour hr0 hrpi hstrip) :=
  ⟨(outsideQuad hr0 hrpi hstrip).loop,(outsideQuad hr0 hrpi hstrip).isLoop,rfl⟩

theorem contour_eq (hr0 : 0<r) (hrpi : r<Real.pi) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    contour hr0 hrpi hstrip=(range (edgeCurve hr0 hstrip false)∪range (portCurve (r:=r) true))∪
      (range (edgeCurve hr0 hstrip true)∪range (portCurve (r:=r) false)) := by
  rw [contour,Quad.loop_image]
  have hh : range (GeneratorLocalCutSquare.reverse (edgeCurve hr0 hstrip true))=range (edgeCurve hr0 hstrip true) := by
    change range ((edgeCurve hr0 hstrip true)∘unitInterval.symm)=_
    rw [range_comp,unitInterval.symm_bijective.surjective.range_eq,image_univ]
  exact congrArg (fun A:Set E2=>(range (edgeCurve hr0 hstrip false)∪range (portCurve (r:=r) true))∪
    (A∪range (portCurve (r:=r) false))) hh

theorem norm_edgeCurve_lt_three (hr0 : 0<r) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (b : Bool) (t : unitInterval) : ‖edgeCurve hr0 hstrip b t‖<3 := by
  rw [show ‖edgeCurve hr0 hstrip b t‖=‖edge hr0 hstrip b t‖ from Complex.orthonormalBasisOneI.repr.norm_map _]
  exact GeneratorOutsideRibbon.ribbon_norm_lt_three _

theorem norm_portCurve_lt_three (b : Bool) (t : unitInterval) : ‖portCurve (r:=r) b t‖<3 := by
  have ht := norm_add_le (center b) (portRadius • (Complex.I*(Circle.exp (r/2+(2*Real.pi-r)*(t:ℝ)):Plane)))
  rw [norm_center,norm_smul,Real.norm_of_nonneg (by norm_num : 0≤portRadius),norm_mul,Complex.norm_I,Circle.norm_coe,mul_one,mul_one] at ht
  have hn : ‖portCurve (r:=r) b t‖=‖longArc (r:=r) b t‖ := Complex.orthonormalBasisOneI.repr.norm_map _
  rw [hn]
  exact ht.trans_lt (by norm_num [portRadius])

theorem contour_subset_ball (hr0 : 0<r) (hrpi : r<Real.pi) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    contour hr0 hrpi hstrip⊆ball (0:E2) 3 := by
  rw [contour_eq]
  rintro x ((⟨t,rfl⟩|⟨t,rfl⟩)|(⟨t,rfl⟩|⟨t,rfl⟩)) <;>
    rw [mem_ball_zero_iff]
  · exact norm_edgeCurve_lt_three hr0 hstrip false t
  · exact norm_portCurve_lt_three true t
  · exact norm_edgeCurve_lt_three hr0 hstrip true t
  · exact norm_portCurve_lt_three false t
end Poincare4D.CoreFramedTubeBridge.GeneratorOutsideCutQuad
