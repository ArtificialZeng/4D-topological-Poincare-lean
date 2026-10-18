import ActualParentPage
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Immediate consumer: exact intersection of the round-four actual page
with the complete actual tube. These phase tests retain both full port faces. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.Round5ActualTubeEquation
open Set Metric Topology Function unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open GlobalPlumbingBoundaryLoop BoundaryPeriodicLocal BoundaryPeriodicFamily
open Round4ActualOutsidePage Round4ActualLocalPage

private theorem first_ne_zero (p : PhysicalBoundary) : (p:Ambient).1≠0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ)<normalRadius).trans_le p.property.2.1)
private theorem second_ne_zero (p : PhysicalBoundary) : (p:Ambient).2≠0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ)<normalRadius).trans_le p.property.2.2)

private def firstPhase (p : PhysicalBoundary) : Circle :=
  FramingInvariant.phase (p:Ambient).1 (first_ne_zero p)
private def secondPhase (p : PhysicalBoundary) : Circle :=
  FramingInvariant.phase (p:Ambient).2 (second_ne_zero p)

private def localEquation (negative : Bool) (p : PhysicalBoundary) : Prop :=
  secondPhase p = normalPhase negative (firstPhase p)

private theorem phase_scaled (s : ℝ) (hs : 0<s) (a : Circle)
    (hn : s • (a:Plane)≠0) : FramingInvariant.phase (s • (a:Plane)) hn = a := by
  apply Subtype.ext
  change (s • (a:Plane))/(‖s • (a:Plane)‖:ℂ) = (a:Plane)
  rw [norm_smul,Real.norm_of_nonneg hs.le,Circle.norm_coe,mul_one,Complex.real_smul]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')

private theorem first_of_scaled (p : PhysicalBoundary) {s : ℝ} (hs : 0<s) (a : Circle)
    (hp : (p:Ambient).1=s • (a:Plane)) : firstPhase p = a := by
  apply Subtype.ext
  change (p:Ambient).1/(‖(p:Ambient).1‖:ℂ) = (a:Plane)
  rw [hp,norm_smul,Real.norm_of_nonneg hs.le,Circle.norm_coe,mul_one,Complex.real_smul]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')
private theorem second_of_scaled (p : PhysicalBoundary) {s : ℝ} (hs : 0<s) (a : Circle)
    (hp : (p:Ambient).2=s • (a:Plane)) : secondPhase p = a := by
  apply Subtype.ext
  change (p:Ambient).2/(‖(p:Ambient).2‖:ℂ) = (a:Plane)
  rw [hp,norm_smul,Real.norm_of_nonneg hs.le,Circle.norm_coe,mul_one,Complex.real_smul]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')

/- Immediate consumer: local-family membership, including every local/outer
cross-fiber case. No converse cleanliness assumption is used. -/
private theorem localPage_equation (negative : Bool) (s : Annulus) (p : PhysicalBoundary)
    (he : localPage negative s = localBoundaryMap negative p) : localEquation negative p := by
  have h := injective_localBoundaryMap negative he
  have h1 := congrArg (fun x : PhysicalBoundary => (x:Ambient).1) h
  have h2 := congrArg (fun x : PhysicalBoundary => (x:Ambient).2) h
  change LocalPlumbingBoundary.firstRadius normalRadius s.1 • (s.2:Plane) = (p:Ambient).1 at h1
  change LocalPlumbingBoundary.secondRadius normalRadius s.1 • (normalPhase negative s.2:Plane) =
    (p:Ambient).2 at h2
  have hb := closed_radii s.1.property
  change secondPhase p = normalPhase negative (firstPhase p)
  rw [first_of_scaled p ((by norm_num : (0:ℝ)<normalRadius).trans_le hb.1) s.2 h1.symm,
    second_of_scaled p ((by norm_num : (0:ℝ)<normalRadius).trans_le hb.2.1) _ h2.symm]

private def basePhysical (a b : Circle) : PhysicalBoundary :=
  ⟨(portRadius • (a:Plane),normalRadius • (b:Plane)),by
    have ha : ‖portRadius • (a:Plane)‖=portRadius := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤portRadius),Circle.norm_coe,mul_one]
    have hb : ‖normalRadius • (b:Plane)‖=normalRadius := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤normalRadius),Circle.norm_coe,mul_one]
    change ((‖portRadius • (a:Plane)‖≤portRadius ∧ ‖normalRadius • (b:Plane)‖≤normalRadius) ∨ _) ∧ _ ∧ _
    exact ⟨Or.inl ⟨ha.le,hb.le⟩,(by rw [ha]; norm_num),hb.ge⟩⟩

private def portPhysical (negative side : Bool) (a b : Circle) : PhysicalBoundary :=
  if side then physicalSwap negative (basePhysical a b) else basePhysical a b

private theorem normal_involutive_false (a : Circle) : normalPhase false (normalPhase false a)=a := by
  simp [normalPhase,unitPower,phaseConstant,mul_comm]

private theorem port_equation (negative side : Bool) (a b : Circle) :
    localEquation negative (portPhysical negative side a b) ↔ b=normalPhase negative a := by
  cases side
  · change secondPhase (basePhysical a b)=normalPhase negative (firstPhase (basePhysical a b)) ↔ _
    rw [first_of_scaled _ (by norm_num : (0:ℝ)<portRadius) a rfl,
      second_of_scaled _ (by norm_num : (0:ℝ)<normalRadius) b rfl]
  · cases negative
    · change secondPhase (physicalSwap false (basePhysical a b)) =
        normalPhase false (firstPhase (physicalSwap false (basePhysical a b))) ↔ _
      rw [first_of_scaled _ (by norm_num : (0:ℝ)<normalRadius) b rfl,
        second_of_scaled _ (by norm_num : (0:ℝ)<portRadius) a rfl]
      constructor
      · intro he
        exact (congrArg (normalPhase false) he).trans (normal_involutive_false b) |>.symm
      · intro he
        exact (congrArg (normalPhase false) he).trans (normal_involutive_false a) |>.symm
    · have h1 : (physicalSwap true (basePhysical a b):Ambient).1 = normalRadius • (b⁻¹:Plane) := by
        change KinkyPlumbing.planeTwist true (normalRadius • (b:Plane)) = _
        rw [(KinkyPlumbing.planeTwist true).map_smul]
        exact congrArg (fun z : Plane => normalRadius • z) (Circle.coe_inv_eq_conj b).symm
      have h2 : (physicalSwap true (basePhysical a b):Ambient).2 = portRadius • (a⁻¹:Plane) := by
        change KinkyPlumbing.planeTwist true (portRadius • (a:Plane)) = _
        rw [(KinkyPlumbing.planeTwist true).map_smul]
        exact congrArg (fun z : Plane => portRadius • z) (Circle.coe_inv_eq_conj a).symm
      change secondPhase (physicalSwap true (basePhysical a b)) =
        normalPhase true (firstPhase (physicalSwap true (basePhysical a b))) ↔ _
      rw [first_of_scaled _ (by norm_num : (0:ℝ)<normalRadius) (b⁻¹) h1,
        second_of_scaled _ (by norm_num : (0:ℝ)<portRadius) (a⁻¹) h2]
      simp only [normalPhase,unitPower,phaseConstant,ite_true,Circle.exp_zero,one_mul]
      exact inv_inj.trans eq_comm

private def face (negative : Bool) (z : outsideBase) (a : Circle) : BoundarySpace negative :=
  outsideGraph negative (ContinuousMap.const _ a) z

private theorem port_compatibility (negative : Bool) (f : C(outsideBase,Circle))
    (hf : ∀ (side : Bool) (a : Circle), f ⟨GlobalSelfPlumbing.center side+(basePoint a:Plane),
      innerPort_mem_outsideBase side (basePoint a)⟩ = normalPhase negative a)
    (p : PhysicalBoundary) (z : outsideBase) (b : Circle)
    (he : localBoundaryMap negative p = face negative z b) :
    localEquation negative p ↔ b=f z := by
  obtain ⟨v,hv,hz⟩ := (adjunction_cell_eq_lower_iff (localPorts negative) outsidePorts
    injective_outsidePorts _ _).mp (congrArg Subtype.val he)
  let a := FramingInvariant.phase (v.2.1:Plane) (norm_ne_zero_iff.mp (by
    rw [mem_sphere_zero_iff_norm.mp v.2.1.property]; norm_num))
  have hbase : (basePoint a:Plane)=(v.2.1:Plane) := by
    change portRadius • ((v.2.1:Plane)/(‖(v.2.1:Plane)‖:ℂ)) = _
    rw [mem_sphere_zero_iff_norm.mp v.2.1.property,Complex.real_smul]
    exact mul_div_cancel₀ _ (by norm_num : (portRadius:ℂ)≠0)
  have hnormal : (v.2.2:Plane)=normalRadius • (b:Plane) :=
    congrArg (fun x : Outside => (x.2:Plane)) hz
  have hz' : (⟨GlobalSelfPlumbing.center v.1+(basePoint a:Plane),
      innerPort_mem_outsideBase v.1 (basePoint a)⟩:outsideBase)=z := by
    apply Subtype.ext
    change GlobalSelfPlumbing.center v.1+(basePoint a:Plane)=(z:Plane)
    rw [hbase]
    exact congrArg (fun x : Outside => (x.1:Plane)) hz
  have hphysical : (p:Ambient) = (portPhysical negative v.1 a b:Ambient) := by
    have hreal := congrArg (KinkyPlumbing.closedRealization negative
      (by norm_num : normalRadius≤portRadius)) hv
    have hp := congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius≤portRadius)).apply_symm_apply ⟨p,p.property.1⟩)
    change KinkyPlumbing.closedRealization negative
      (by norm_num : normalRadius≤portRadius) (localBoundaryPoint negative p) = (p:Ambient) at hp
    rw [GlobalPlumbingCore.localPorts_realization,hp] at hreal
    change portRadius • (a:Plane)=(v.2.1:Plane) at hbase
    cases hside : v.1
    · change (p:Ambient)=(portRadius • (a:Plane),normalRadius • (b:Plane))
      simpa only [hside,Bool.false_eq_true,ite_false,← hbase,hnormal] using hreal.symm
    · change (p:Ambient)=KinkyPlumbing.signedSwap negative
        (portRadius • (a:Plane),normalRadius • (b:Plane))
      simpa only [hside,ite_true,← hbase,hnormal] using hreal.symm
  have hp' : p=portPhysical negative v.1 a b := Subtype.ext hphysical
  rw [hp',port_equation]
  rw [← hf v.1 a,hz']

private theorem normalPhase_exp (negative : Bool) (a : ℝ) :
    normalPhase negative (Circle.exp a) = Circle.exp (phaseConstant negative-epsilon negative*a) := by
  cases negative <;> simp [normalPhase,unitPower,phaseConstant,epsilon,Circle.exp_sub,div_eq_mul_inv]

private def localPhysical (negative : Bool) (t : I) (q : BoundaryPeriodicLocal.Transverse) :
    PhysicalBoundary :=
  physicalPoint (localCoordinates negative (longitudinal negative t,(q.1:ℝ),q.2))
    (sigma_mem_of_between negative _ _ _ (longitudinal_mem negative t) (abs_lt.mpr q.1.property))

private theorem local_tube_equation (negative : Bool) (t : I)
    (q : BoundaryPeriodicLocal.Transverse) :
    localEquation negative (localPhysical negative t q) ↔ Circle.exp q.2=1 := by
  let c := localCoordinates negative (longitudinal negative t,(q.1:ℝ),q.2)
  have hc := sigma_mem_of_between negative (longitudinal negative t) (q.1:ℝ) q.2
    (longitudinal_mem negative t) (abs_lt.mpr q.1.property)
  have hb := closed_radii hc
  change secondPhase (localPhysical negative t q) = normalPhase negative (firstPhase (localPhysical negative t q)) ↔ _
  rw [first_of_scaled _ ((by norm_num : (0:ℝ)<normalRadius).trans_le hb.1) (Circle.exp c.2.1) rfl,
    second_of_scaled _ ((by norm_num : (0:ℝ)<normalRadius).trans_le hb.2.1) (Circle.exp c.2.2) rfl,
    normalPhase_exp]
  have ha : c.2.2 + epsilon negative*c.2.1 = phaseConstant negative+q.2 := by
    cases negative <;> dsimp [c,localCoordinates,angleHomeomorph,angleMap,
      liftedBaseHomeomorph,epsilon,phaseConstant] <;> ring
  rw [show c.2.2=(phaseConstant negative-epsilon negative*c.2.1)+q.2 by linarith,
    Circle.exp_add]
  constructor
  · intro he
    apply mul_left_cancel (a:=Circle.exp (phaseConstant negative-epsilon negative*c.2.1))
    simpa only [mul_one] using he
  · intro he
    rw [he,mul_one]

private theorem exp_small_eq_zero {v : ℝ} (hv : |v|<width) (he : Circle.exp v=1) : v=0 := by
  have hpi : 2≤Real.pi := by
    have h := Real.sin_le (x:=Real.pi/2) Real.pi_div_two_pos.le
    rw [Real.sin_pi_div_two] at h
    linarith
  have hbound : |v|<Real.pi := by
    have h := hv.trans width_lt_local
    norm_num [gap,portRadius,normalRadius] at h
    linarith
  have h := congrArg (fun z : Circle => (z:Plane)) he
  have hx : Complex.exp ((v:Plane)*Complex.I)=Complex.exp 0 := by
    simpa only [Circle.coe_exp,Circle.coe_one,Complex.exp_zero] using h
  have hi := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (x:=(v:Plane)*Complex.I) (y:=0)
    (by simpa using (abs_lt.mp hbound).1) (by simpa using (abs_lt.mp hbound).2.le)
    (by simpa using Real.pi_pos) (by simpa using Real.pi_pos.le) hx
  have him := congrArg Complex.im hi
  simpa using him

private theorem local_member_exp (negative : Bool) (f : C(outsideBase,Circle))
    (hf : ∀ (side : Bool) (a : Circle), f ⟨GlobalSelfPlumbing.center side+(basePoint a:Plane),
      innerPort_mem_outsideBase side (basePoint a)⟩ = normalPhase negative a)
    (t : I) (q : BoundaryPeriodicLocal.Transverse)
    (hm : closedArcPoint negative t q ∈ range (pageEmbedding negative f hf)) : Circle.exp q.2=1 := by
  apply (local_tube_equation negative t q).mp
  rw [range_pageEmbedding] at hm
  rcases hm with ⟨s,he⟩ | ⟨z,he⟩
  · exact localPage_equation negative s (localPhysical negative t q) he
  · have he' : localBoundaryMap negative (localPhysical negative t q)=face negative z (f z) := he.symm
    exact (port_compatibility negative f hf _ z (f z) he').mpr rfl

private theorem outside_member_phase (negative : Bool) (f : C(outsideBase,Circle))
    (hf : ∀ (side : Bool) (a : Circle), f ⟨GlobalSelfPlumbing.center side+(basePoint a:Plane),
      innerPort_mem_outsideBase side (basePoint a)⟩ = normalPhase negative a)
    (z : outsideBase) (b : Circle)
    (hm : face negative z b ∈ range (pageEmbedding negative f hf)) : b=f z := by
  rw [range_pageEmbedding] at hm
  rcases hm with ⟨s,he⟩ | ⟨z',he⟩
  · obtain ⟨p,hp⟩ : ∃ p : PhysicalBoundary, localPage negative s=localBoundaryMap negative p := ⟨_,rfl⟩
    exact (port_compatibility negative f hf p z b (hp.symm.trans he)).mp
      (localPage_equation negative s p hp)
  · have hprod := (isClosedEmbedding_outsideInclusion negative).injective (congrArg Subtype.val he)
    have hz : z'=z := congrArg Prod.fst hprod
    have hc : normalRadius • (f z':Plane)=normalRadius • (b:Plane) :=
      congrArg (fun x : Outside => (x.2:Plane)) hprod
    rw [hz] at hc
    exact (Subtype.ext (smul_right_injective Plane (by norm_num : (normalRadius:ℝ)≠0) hc)).symm

private theorem periodic_branch (negative : Bool) (q : BoundaryPeriodicFamily.Transverse) (θ : loopCircle) :
    (∃ t : I, localFamily negative (t,q)=periodicFamily negative (θ,q)) ∨
      (∃ t : I, outsideFamily negative (t,q)=periodicFamily negative (θ,q)) := by
  obtain ⟨t,rfl⟩ := unitInterval_to_loopCircle_surjective θ
  rw [periodicFamily_interval]
  let F := localFamily negative
  let G := outsideFamily negative
  have hm := mem_range_self (f:=ParametricCirclePasting.closedPath F G
    (faces_zero negative) (faces_one negative) q) t
  have hrange : range (ParametricCirclePasting.closedPath F G
      (faces_zero negative) (faces_one negative) q) =
      range (ParametricCirclePasting.slice F q) ∪ range (ParametricCirclePasting.slice G q) := by
    simp only [ParametricCirclePasting.closedPath,Path.trans_range,
      ParametricCirclePasting.returnPath,Path.cast_coe,Path.symm_range]
  rw [hrange] at hm
  exact hm

/- Immediate consumer: `diskMap_page_iff`, then transport by the already
constructed actual supported shrink. These are the two full actual branches,
with their port overlaps handled by `port_compatibility` above. -/
private theorem periodic_exclusion {d : ℝ} (negative : Bool) (f : C(outsideBase,Circle))
    (hf : ∀ (side : Bool) (a : Circle), f ⟨GlobalSelfPlumbing.center side+(basePoint a:Plane),
      innerPort_mem_outsideBase side (basePoint a)⟩ = normalPhase negative a)
    (hs : ∀ p : Round4ActualOutsideCorrection.Strip d,
      ∃ hz : BoundaryPeriodicOutside.gamma p.1 p.2 ∈ outsideBase,
      f ⟨BoundaryPeriodicOutside.gamma p.1 p.2,hz⟩=Circle.exp (BoundaryPeriodicFamily.normalAngle negative p.1 p.2 0))
    (q : BoundaryPeriodicFamily.Transverse) (hu : |(q.1:ℝ)|≤d) (θ : loopCircle)
    (hm : periodicFamily negative (θ,q) ∈ range (pageEmbedding negative f hf)) : Circle.exp q.2=1 := by
  rcases periodic_branch negative q θ with ⟨t,ht⟩ | ⟨t,ht⟩
  · have hm' : localFamily negative (t,q) ∈ range (pageEmbedding negative f hf) := by
      rwa [ht]
    exact local_member_exp negative f hf t (localTransverse q) hm' 
  · let u : Icc (-d) d := ⟨(q.1:ℝ),abs_le.mp hu⟩
    obtain ⟨hz,he⟩ := hs (t,u)
    have hm' : face negative ⟨BoundaryPeriodicOutside.gamma t u,hz⟩
        (Circle.exp (BoundaryPeriodicFamily.normalAngle negative t u q.2)) ∈ range (pageEmbedding negative f hf) := by
      change outsideFamily negative (t,q) ∈ range (pageEmbedding negative f hf)
      rwa [ht]
    have hphase := (outside_member_phase negative f hf _ _ hm').trans he
    have ha : BoundaryPeriodicFamily.normalAngle negative t u q.2=BoundaryPeriodicFamily.normalAngle negative t u 0+q.2 := by
      unfold BoundaryPeriodicFamily.normalAngle
      ring
    rw [ha,Circle.exp_add] at hphase
    apply mul_left_cancel (a:=Circle.exp (BoundaryPeriodicFamily.normalAngle negative t u 0))
    simpa only [mul_one] using hphase

private theorem periodic_real_member {d : ℝ} (negative : Bool) (f : C(outsideBase,Circle))
    (hf : ∀ (side : Bool) (a : Circle), f ⟨GlobalSelfPlumbing.center side+(basePoint a:Plane),
      innerPort_mem_outsideBase side (basePoint a)⟩ = normalPhase negative a)
    (hs : ∀ p : Round4ActualOutsideCorrection.Strip d,
      ∃ hz : BoundaryPeriodicOutside.gamma p.1 p.2 ∈ outsideBase,
      f ⟨BoundaryPeriodicOutside.gamma p.1 p.2,hz⟩=Circle.exp (BoundaryPeriodicFamily.normalAngle negative p.1 p.2 0))
    (q : BoundaryPeriodicFamily.Transverse) (hu : |(q.1:ℝ)|≤d) (hv : q.2=0) (θ : loopCircle) :
    periodicFamily negative (θ,q) ∈ range (pageEmbedding negative f hf) := by
  rw [range_pageEmbedding]
  rcases periodic_branch negative q θ with ⟨t,ht⟩ | ⟨t,ht⟩
  · obtain ⟨p,hp⟩ := local_real_strip negative t (localTransverse q).1
    refine Or.inl ⟨p,?_⟩
    have he : localFamily negative (t,q)=closedArcPoint negative t ((localTransverse q).1,0) := by
      change closedArcPoint negative t (localTransverse q)=_
      congr 1
      exact Prod.ext rfl hv
    exact hp.trans (he.symm.trans ht)
  · let u : Icc (-d) d := ⟨(q.1:ℝ),abs_le.mp hu⟩
    obtain ⟨hz,he⟩ := hs (t,u)
    refine Or.inr ⟨⟨BoundaryPeriodicOutside.gamma t u,hz⟩,?_⟩
    apply (Eq.trans ?_ ht)
    apply Subtype.ext
    apply congrArg (outsideInclusion negative)
    refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
    change normalRadius • (f ⟨BoundaryPeriodicOutside.gamma t u,hz⟩:Plane) =
      normalRadius • (Circle.exp (BoundaryPeriodicFamily.normalAngle negative t u q.2):Plane)
    rw [he,hv]

/-- Exact full-disk tube test on the actual round-four page: ALL nonreal
transverse parameters are excluded, including every port and seam case.
The field hypotheses are the actual properties constructed in round four;
they are consumed without a page/tube cleanliness assumption. -/
theorem diskMap_page_iff {d : ℝ} (hdw : d<width) (negative : Bool) (f : C(outsideBase,Circle))
    (hf : ∀ (side : Bool) (a : Circle), f ⟨GlobalSelfPlumbing.center side+(basePoint a:Plane),
      innerPort_mem_outsideBase side (basePoint a)⟩ = normalPhase negative a)
    (hs : ∀ p : Round4ActualOutsideCorrection.Strip d,
      ∃ hz : BoundaryPeriodicOutside.gamma p.1 p.2 ∈ outsideBase,
      f ⟨BoundaryPeriodicOutside.gamma p.1 p.2,hz⟩=Circle.exp (BoundaryPeriodicFamily.normalAngle negative p.1 p.2 0))
    (θ : loopCircle) (w : closedBall (0:Plane) d) :
    ExplicitPeriodicTube.diskMap negative hdw (θ,w) ∈ range (pageEmbedding negative f hf) ↔
      (w:Plane).im=0 := by
  let q := ExplicitPeriodicTube.transverseCoordinates hdw w
  have hu : |(q.1:ℝ)|≤d := (Complex.abs_re_le_norm (w:Plane)).trans
    (mem_closedBall_zero_iff.mp w.property)
  have hv : |q.2|<width := ((Complex.abs_im_le_norm (w:Plane)).trans
    (mem_closedBall_zero_iff.mp w.property)).trans_lt hdw
  constructor
  · intro hm
    exact exp_small_eq_zero hv (periodic_exclusion negative f hf hs q hu θ hm)
  · intro he
    exact periodic_real_member negative f hf hs q hu he θ

end Poincare4D.Round5ActualTubeEquation
