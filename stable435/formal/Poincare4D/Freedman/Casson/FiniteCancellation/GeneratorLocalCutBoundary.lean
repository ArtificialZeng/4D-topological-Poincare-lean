import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorAnnulusCut
import DifferentialGeometry.Topology.PlanarJordan.ArcExtension
import DifferentialGeometry.Topology.Surface.Recognition.JordanDomainDisk

/-! Four complete marked boundary arcs of the ACTUAL cut local annulus.
This file is used by the whole capped compression's disk recognition. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorLocalCutBoundary
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open BoundaryPeriodicLocal GeneratorCompressionDisk GeneratorCompression GeneratorAnnulusCut
variable {r : ℝ}

def planeCoordinates : (ℝ×ℝ) ≃ₜ Schoenflies.Plane :=
  Complex.equivRealProdCLM.symm.toHomeomorph.trans Complex.orthonormalBasisOneI.repr.toHomeomorph

def planeMap (negative : Bool) (hr0 : 0<r) (hr : r<ExplicitProtectedTube.radius negative) :
    C(LocalKept negative hr,Schoenflies.Plane) :=
  ⟨fun p=>planeCoordinates (cutCoordinates negative hr0 hr p),
    planeCoordinates.continuous.comp (cutCoordinates negative hr0 hr).continuous⟩

theorem isClosedEmbedding_planeMap (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) : IsClosedEmbedding (planeMap negative hr0 hr) :=
  planeCoordinates.isClosedEmbedding.comp (isClosedEmbedding_cutCoordinates negative hr0 hr)

def endTime (b : Bool) : unitInterval := if b then 1 else 0

theorem localPortLong_zero (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) (b : Bool) :
    localPortLong negative hr0 hr hstrip b 0=localSeam negative hr0 hr true (endTime b) := by
  apply Subtype.ext
  cases b
  · change portLong negative r false 0=localStrip negative hr (0,_)
    rw [localStrip_zero_phase]
    simp [portLong,portSigma,portAngle]
  · change portLong negative r true 0=localStrip negative hr (1,_)
    rw [localStrip_one_phase]
    simp [portLong,portSigma,portAngle]

theorem localPortLong_one (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) (b : Bool) :
    localPortLong negative hr0 hr hstrip b 1=localSeam negative hr0 hr false (endTime b) := by
  apply Subtype.ext
  cases b
  · change portLong negative r false 1=localStrip negative hr (0,_)
    rw [localStrip_zero_phase]
    apply Prod.ext
    · rfl
    change Circle.exp (portAngle negative false+r/2+(2*Real.pi-r)*1)=Circle.exp (portAngle negative false+ -r/2)
    rw [show portAngle negative false+r/2+(2*Real.pi-r)*1=portAngle negative false+ -r/2+2*Real.pi by ring,
      Circle.exp_add_two_pi]
  · change portLong negative r true 1=localStrip negative hr (1,_)
    rw [localStrip_one_phase]
    apply Prod.ext
    · rfl
    change Circle.exp (portAngle negative true+r/2+(2*Real.pi-r)*1)=Circle.exp (portAngle negative true+ -r/2)
    rw [show portAngle negative true+r/2+(2*Real.pi-r)*1=portAngle negative true+ -r/2+2*Real.pi by ring,
      Circle.exp_add_two_pi]

private theorem phase_endpoint_iff (hr0 : 0<r) (hrpi : r<Real.pi) (c : ℝ) (s : Bool) (t : unitInterval) :
    Circle.exp (c+(if s then r else -r)/2)=Circle.exp (c+r/2+(2*Real.pi-r)*(t:ℝ)) ↔
      t=(if s then 0 else 1) := by
  have hpos : 0<2*Real.pi-r := by linarith [Real.pi_pos]
  have ht0 := mul_nonneg hpos.le t.property.1
  have ht1 := mul_le_of_le_one_right hpos.le t.property.2
  have hinj := Circle.exp_injOn_Icc (a:=c+r/2) (b:=c+2*Real.pi-r/2) (by linarith)
  cases s
  · simp only [Bool.false_eq_true,ite_false]
    rw [←Circle.exp_add_two_pi (c+ -r/2)]
    constructor
    · intro h
      have he := hinj (⟨by linarith,by linarith⟩ : c+ -r/2+2*Real.pi∈Icc _ _)
        (⟨by linarith,by linarith⟩ : c+r/2+(2*Real.pi-r)*(t:ℝ)∈Icc _ _) h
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
      have he := hinj (⟨le_rfl,by linarith⟩ : c+r/2∈Icc _ _)
        (⟨by linarith,by linarith⟩ : c+r/2+(2*Real.pi-r)*(t:ℝ)∈Icc _ _) h
      apply Subtype.ext
      change (t:ℝ)=0
      nlinarith
    · rintro rfl
      simp

theorem localSeam_eq_portLong_iff (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (s b : Bool) (t u : unitInterval) :
    localSeam negative hr0 hr s t=localPortLong negative hr0 hr hstrip b u ↔
      t=endTime b ∧ u=(if s then 0 else 1) := by
  have hrpi : r<Real.pi := hr.trans
    ((ExplicitProtectedTube.radius_lt_width negative).trans
      (BoundaryPeriodicFamily.width_lt_local.trans (by norm_num [gap,portRadius,normalRadius]; linarith [Real.two_le_pi] : gap<Real.pi)))
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    change localStrip negative hr (t,_)=portLong negative r b u at h'
    have hs := congrArg (fun p : Annulus => (p.1:ℝ)) h'
    have ht : t=endTime b := by
      cases b
      · exact (localStrip_sigma_gap_iff negative hr _).mp hs
      · exact (localStrip_sigma_neg_gap_iff negative hr _).mp hs
    refine ⟨ht,?_⟩
    apply (phase_endpoint_iff hr0 hrpi (portAngle negative b) s u).mp
    have he := congrArg Prod.snd h'
    cases b
    · change t=0 at ht
      rw [ht,localStrip_zero_phase] at he
      exact he
    · change t=1 at ht
      rw [ht,localStrip_one_phase] at he
      exact he
  · rintro ⟨rfl,hu⟩
    cases s
    · change u=1 at hu
      rw [hu,localPortLong_one]
    · change u=0 at hu
      rw [hu,localPortLong_zero]


def seamCurve (negative : Bool) (hr0 : 0<r) (hr : r<ExplicitProtectedTube.radius negative)
    (s : Bool) : C(unitInterval,Schoenflies.Plane) :=
  (planeMap negative hr0 hr).comp ⟨localSeam negative hr0 hr s,continuous_localSeam negative hr0 hr s⟩

def portCurve (negative : Bool) (hr0 : 0<r) (hr : r<ExplicitProtectedTube.radius negative)
    (hstrip : r≤GeneratorOutsideRibbon.radius) (b : Bool) : C(unitInterval,Schoenflies.Plane) :=
  (planeMap negative hr0 hr).comp (localPortLong negative hr0 hr hstrip b)

theorem portCurve_zero (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) (b : Bool) :
    portCurve negative hr0 hr hstrip b 0=seamCurve negative hr0 hr true (endTime b) :=
  congrArg (planeMap negative hr0 hr) (localPortLong_zero negative hr0 hr hstrip b)

theorem portCurve_one (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) (b : Bool) :
    portCurve negative hr0 hr hstrip b 1=seamCurve negative hr0 hr false (endTime b) :=
  congrArg (planeMap negative hr0 hr) (localPortLong_one negative hr0 hr hstrip b)

private theorem arc_of_injective (f : C(unitInterval,Schoenflies.Plane)) (hf : Function.Injective f) :
    Schoenflies.IsArcBetween (range f) (f 0) (f 1) := by
  refine ⟨fun t=>f (projIcc 0 1 zero_le_one t),
    (f.continuous.comp continuous_projIcc).continuousOn,?_,?_,?_,?_⟩
  · intro x hx y hy he
    dsimp only at he
    rw [projIcc_of_mem zero_le_one hx,projIcc_of_mem zero_le_one hy] at he
    exact congrArg Subtype.val (hf he)
  · ext x
    constructor
    · rintro ⟨t,_,rfl⟩
      exact mem_range_self _
    · rintro ⟨t,rfl⟩
      exact ⟨t,t.property,by dsimp only; rw [projIcc_of_mem zero_le_one t.property]⟩
  · dsimp only
    rw [projIcc_of_mem zero_le_one (show (0:ℝ)∈Icc 0 1 by constructor <;> norm_num)]
    rfl
  · dsimp only
    rw [projIcc_of_mem zero_le_one (show (1:ℝ)∈Icc 0 1 by constructor <;> norm_num)]
    rfl

theorem seamCurve_isArc (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (s : Bool) :
    Schoenflies.IsArcBetween (range (seamCurve negative hr0 hr s))
      (seamCurve negative hr0 hr s 0) (seamCurve negative hr0 hr s 1) :=
  arc_of_injective _ ((isClosedEmbedding_planeMap negative hr0 hr).injective.comp
    (isClosedEmbedding_localSeam negative hr0 hr s).injective)

theorem portCurve_isArc (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) (b : Bool) :
    Schoenflies.IsArcBetween (range (portCurve negative hr0 hr hstrip b))
      (portCurve negative hr0 hr hstrip b 0) (portCurve negative hr0 hr hstrip b 1) :=
  arc_of_injective _ ((isClosedEmbedding_planeMap negative hr0 hr).injective.comp
    (fun _ _ h=>(isClosedEmbedding_portLong negative hr0 hr b).injective (congrArg Subtype.val h)))

theorem seamCurve_eq_portCurve_iff (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (s b : Bool) (t u : unitInterval) :
    seamCurve negative hr0 hr s t=portCurve negative hr0 hr hstrip b u ↔
      t=endTime b ∧ u=(if s then 0 else 1) := by
  rw [←localSeam_eq_portLong_iff negative hr0 hr hstrip s b t u]
  exact (isClosedEmbedding_planeMap negative hr0 hr).injective.eq_iff

theorem seamCurves_disjoint (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (t u : unitInterval) :
    seamCurve negative hr0 hr false t≠seamCurve negative hr0 hr true u := by
  intro h
  have he := (isClosedEmbedding_planeMap negative hr0 hr).injective h
  have hp := (isClosedEmbedding_localStrip negative hr).injective (congrArg Subtype.val he)
  have hn := congrArg (fun p=> (p.2:ℝ)) hp
  change -r=r at hn
  linarith

theorem portCurves_disjoint (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (t u : unitInterval) :
    portCurve negative hr0 hr hstrip false t≠portCurve negative hr0 hr hstrip true u := by
  intro h
  have he := (isClosedEmbedding_planeMap negative hr0 hr).injective h
  have hs := congrArg (fun p : LocalKept negative hr=>(p.val.1:ℝ)) he
  change gap= -gap at hs
  linarith [gap_pos]

def boundaryCurveSet (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) : Set Schoenflies.Plane :=
  range (seamCurve negative hr0 hr false) ∪
    ((range (portCurve negative hr0 hr hstrip false) ∪ range (seamCurve negative hr0 hr true)) ∪
      range (portCurve negative hr0 hr hstrip true))

/-- The four WHOLE actual arcs, with their original time and port-phase
parameters, form one Jordan curve in the cut plane. -/
theorem isJordanCurve_boundaryCurveSet (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    Schoenflies.IsJordanCurve (boundaryCurveSet negative hr0 hr hstrip) := by
  have ha := seamCurve_isArc negative hr0 hr false
  have hb := seamCurve_isArc negative hr0 hr true
  have hp := portCurve_isArc negative hr0 hr hstrip false
  have hq := portCurve_isArc negative hr0 hr hstrip true
  rw [portCurve_zero,portCurve_one] at hp hq
  change Schoenflies.IsArcBetween _ (seamCurve negative hr0 hr true 0) (seamCurve negative hr0 hr false 0) at hp
  change Schoenflies.IsArcBetween _ (seamCurve negative hr0 hr true 1) (seamCurve negative hr0 hr false 1) at hq
  have hpb := hp.reverse.concatenate hb (by
    rintro z ⟨u,rfl⟩ ⟨t,ht⟩
    have he := (seamCurve_eq_portCurve_iff negative hr0 hr hstrip true false t u).mp ht
    have hu : u=0 := he.2
    rw [hu,portCurve_zero]
    rfl)
  have hwhole := hpb.concatenate hq (by
    rintro z (⟨u,rfl⟩|⟨t,rfl⟩) ⟨v,hv⟩
    · exact False.elim (portCurves_disjoint negative hr0 hr hstrip u v hv.symm)
    · have he := (seamCurve_eq_portCurve_iff negative hr0 hr hstrip true true t v).mp hv.symm
      have ht : t=1 := he.1
      rw [ht])
  exact Schoenflies.isJordanCurve_union ha hwhole (by
    rintro z ⟨t,rfl⟩ ((⟨u,hu⟩|⟨u,hu⟩)|⟨u,hu⟩)
    · have he := (seamCurve_eq_portCurve_iff negative hr0 hr hstrip false false t u).mp hu.symm
      left
      rw [show t=0 from he.1]
    · exact False.elim (seamCurves_disjoint negative hr0 hr t u hu.symm)
    · have he := (seamCurve_eq_portCurve_iff negative hr0 hr hstrip false true t u).mp hu.symm
      right
      rw [show t=1 from he.1])


theorem localStrip_endTime_phase (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative)
    (b : Bool) (u : closedBall (0:ℝ) r) :
    localStrip negative hr (endTime b,u)=(portSigma b,Circle.exp (portAngle negative b+(u:ℝ)/2)) := by
  cases b
  · exact localStrip_zero_phase negative hr u
  · exact localStrip_one_phase negative hr u

/-- Every retained point of either ENTIRE port circle occurs on its marked
long arc. This excludes an unaccounted port segment in the planar frontier. -/
theorem port_mem_range_localPortLong (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (b : Bool) (p : LocalKept negative hr) (hs : p.val.1=portSigma b) :
    ∃t : unitInterval,localPortLong negative hr0 hr hstrip b t=p := by
  let c := portAngle negative b
  let d : Circle := Circle.exp (-c)*p.val.2
  let a : ℝ := Complex.arg (d:Plane)
  have ha0 : -Real.pi<a := Complex.neg_pi_lt_arg _
  have ha1 : a≤Real.pi := Complex.arg_le_pi _
  have hrec : Circle.exp (c+a)=p.val.2 := by
    rw [Circle.exp_add,Circle.exp_arg]
    dsimp only [d]
    rw [Circle.exp_neg]
    simp only [mul_inv_cancel_left]
  have hn : ¬|a|<r/2 := by
    intro hlt
    have hu : |2*a|<r := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
    let u : closedBall (0:ℝ) r := ⟨2*a,mem_closedBall_zero_iff.mpr (by simpa only [Real.norm_eq_abs] using hu.le)⟩
    have he : localStrip negative hr (endTime b,u)=p.val := by
      rw [localStrip_endTime_phase]
      apply Prod.ext hs.symm
      change Circle.exp (c+(2*a)/2)=p.val.2
      rw [show c+(2*a)/2=c+a by ring]
      exact hrec
    exact p.property ((annulus_mem_openTube_iff negative hr hstrip _).mpr ⟨(endTime b,u),hu,he⟩)
  have hrpi : r<Real.pi := hr.trans
    ((ExplicitProtectedTube.radius_lt_width negative).trans
      (BoundaryPeriodicFamily.width_lt_local.trans (by norm_num [gap,portRadius,normalRadius]; linarith [Real.two_le_pi] : gap<Real.pi)))
  have hpos : 0<2*Real.pi-r := by linarith [Real.pi_pos]
  let a' := if 0≤a then a else a+2*Real.pi
  have hbds : r/2≤a' ∧ a'≤2*Real.pi-r/2 := by
    dsimp only [a']
    split
    · rename_i h0
      have hbound : r/2≤a := by rw [abs_of_nonneg h0] at hn; exact le_of_not_gt hn
      constructor <;> linarith
    · rename_i h0
      have halt : a<0 := lt_of_not_ge h0
      have hbound : a≤ -r/2 := by rw [abs_of_neg halt] at hn; linarith
      constructor <;> linarith
  let t : unitInterval := ⟨(a'-r/2)/(2*Real.pi-r),
    div_nonneg (sub_nonneg.mpr hbds.1) hpos.le,
    (div_le_one hpos).mpr (by linarith [hbds.2])⟩
  refine ⟨t,?_⟩
  apply Subtype.ext
  apply Prod.ext hs.symm
  change Circle.exp (c+r/2+(2*Real.pi-r)*((a'-r/2)/(2*Real.pi-r)))=p.val.2
  rw [mul_div_cancel₀ _ hpos.ne']
  have he : c+r/2+(a'-r/2)=c+a' := by ring
  rw [he]
  dsimp only [a']
  split
  · exact hrec
  · rw [show c+(a+2*Real.pi)=c+a+2*Real.pi by ring,Circle.exp_add_two_pi]
    exact hrec


theorem isArcBetween_range (f : C(unitInterval,Schoenflies.Plane)) (hf : Function.Injective f) :
    Schoenflies.IsArcBetween (range f) (f 0) (f 1) := arc_of_injective f hf

end Poincare4D.CoreFramedTubeBridge.GeneratorLocalCutBoundary
