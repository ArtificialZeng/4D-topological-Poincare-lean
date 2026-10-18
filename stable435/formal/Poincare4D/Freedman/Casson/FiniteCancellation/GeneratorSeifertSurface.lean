import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorOutsideSurface
import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorRadiusChange
import Poincare4D.GlobalPlumbingCore

/-! A single surface condition on the ACTUAL plumbing quotient. Its two
representative formulas will be proved compatible on every whole port,
so tube intersections can be computed without silently ignoring the seam. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Poincare4D.CoreFramedTubeBridge.GeneratorSeifertSurface
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open GeneratorOutsideSurface GeneratorHopfBand BoundaryPeriodicLocal

def localCondition (negative : Bool) (p : LocalPatch negative) : Prop :=
  p∈localBoundary negative ∧
    hopfProduct negative (KinkyPlumbing.closedRealization negative (by norm_num : normalRadius≤portRadius) p) =
      (‖(KinkyPlumbing.closedRealization negative (by norm_num : normalRadius≤portRadius) p).1‖ *
        ‖(KinkyPlumbing.closedRealization negative (by norm_num : normalRadius≤portRadius) p).2‖) •
          (Circle.exp (phaseConstant negative) : Plane)

def outsideCondition (negative : Bool) (p : Outside) : Prop :=
  (p.2 : Plane) = normalRadius • (surfacePhase negative p.1 : Plane)

private theorem portPhase (negative b : Bool) (a : Torus) :
    surfacePhase negative (outsidePort b a).1 = Circle.exp (phaseConstant negative) *
      (if negative then FramingInvariant.phase (a.1 : Plane) (by
          exact norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp a.1.property]; norm_num [portRadius]))
        else (FramingInvariant.phase (a.1 : Plane) (by
          exact norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp a.1.property]; norm_num [portRadius])))⁻¹) := by
  let z : sphere (center b) portRadius := ⟨center b+(a.1 : Plane),by
    rw [mem_sphere,dist_eq_norm,add_sub_cancel_left]
    exact mem_sphere_zero_iff_norm.mp a.1.property⟩
  have h := surfacePhase_port negative b z
  simpa only [portBase,z,outsidePort,add_sub_cancel_left] using h

private theorem portProduct_expected (negative b : Bool) (a : Torus) :
    (a.1 : Plane) * KinkyPlumbing.planeTwist negative
        (normalRadius • (surfacePhase negative (outsidePort b a).1 : Plane)) =
      (portRadius*normalRadius) • (Circle.exp (phaseConstant negative) : Plane) := by
  have hx : ‖(a.1 : Plane)‖=portRadius := mem_sphere_zero_iff_norm.mp a.1.property
  have hx0 : (a.1 : Plane)≠0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num [portRadius])
  let c := FramingInvariant.phase (a.1 : Plane) hx0
  have hc : (a.1 : Plane)=portRadius • (c : Plane) := by
    change (a.1 : Plane)=portRadius • ((a.1 : Plane)/(‖(a.1 : Plane)‖ : Plane))
    rw [hx,Complex.real_smul,mul_div_cancel₀ _ (by norm_num [portRadius] : (portRadius : Plane)≠0)]
  have hphase := portPhase negative b a
  change surfacePhase negative (outsidePort b a).1 =
    Circle.exp (phaseConstant negative)*(if negative then c else c⁻¹) at hphase
  have ht : KinkyPlumbing.planeTwist negative
      (surfacePhase negative (outsidePort b a).1 : Plane) =
        (Circle.exp (phaseConstant negative)*c⁻¹ : Circle) := by
    rw [hphase]
    cases negative
    · rfl
    · simpa only [KinkyPlumbing.planeTwist,Complex.conjCLE_apply,phaseConstant,ite_true,Circle.exp_zero,one_mul] using
        (Circle.coe_inv_eq_conj c).symm
  rw [map_smul,ht,hc]
  simp only [Complex.real_smul,Circle.coe_mul,Circle.coe_inv,Complex.ofReal_mul]
  field_simp

private theorem boundary_port_iff (negative : Bool) (a : Ports) :
    localPorts negative a∈localBoundary negative ↔ ‖(a.2.2 : Plane)‖=normalRadius := by
  change ¬localPorts negative a∈GlobalPlumbingInterior.localGood negative ↔ _
  rw [GlobalPlumbingInterior.localGood_port]
  have hn := mem_closedBall_zero_iff.mp a.2.2.property
  constructor
  · intro h
    exact le_antisymm hn (le_of_not_gt h)
  · intro he
    rw [he]
    exact lt_irrefl _

/-- Compatibility is on the ENTIRE actual port solid tori, including
normal zero and the closed normal boundary. -/
theorem condition_port_iff (negative : Bool) (a : Ports) :
    localCondition negative (localPorts negative a) ↔ outsideCondition negative (outsidePorts a) := by
  have hx : ‖(a.2.1 : Plane)‖=portRadius := mem_sphere_zero_iff_norm.mp a.2.1.property
  have hx0 : (a.2.1 : Plane)≠0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num [portRadius])
  have hprod :
      ‖(KinkyPlumbing.closedRealization negative (by norm_num : normalRadius≤portRadius) (localPorts negative a)).1‖ *
      ‖(KinkyPlumbing.closedRealization negative (by norm_num : normalRadius≤portRadius) (localPorts negative a)).2‖ =
        portRadius*‖(a.2.2 : Plane)‖ := by
    rw [GlobalPlumbingCore.localPorts_realization]
    rcases a with ⟨b,z,w⟩
    cases b <;> simp [KinkyPlumbing.signedSwap_apply,KinkyPlumbing.norm_planeTwist,hx,mul_comm]
  have hQ : hopfProduct negative
      (KinkyPlumbing.closedRealization negative (by norm_num : normalRadius≤portRadius) (localPorts negative a)) =
        (a.2.1 : Plane)*KinkyPlumbing.planeTwist negative (a.2.2 : Plane) := by
    rw [GlobalPlumbingCore.localPorts_realization]
    cases a.1
    · rfl
    · exact hopfProduct_swap negative _
  have hnorm : ‖normalRadius • (surfacePhase negative (outsidePorts a).1 : Plane)‖=normalRadius := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0≤normalRadius),Circle.norm_coe,mul_one]
  constructor
  · rintro ⟨hb,h⟩
    have hn := (boundary_port_iff negative a).mp hb
    rw [hQ,hprod,hn] at h
    unfold outsideCondition
    apply (KinkyPlumbing.planeTwist negative).injective
    apply mul_left_cancel₀ hx0
    exact h.trans (portProduct_expected negative a.1 a.2).symm
  · intro h
    have hn : ‖(a.2.2 : Plane)‖=normalRadius := by rw [show (a.2.2 : Plane)=_ from h]; exact hnorm
    refine ⟨(boundary_port_iff negative a).mpr hn,?_⟩
    rw [hQ,hprod,hn,show (a.2.2 : Plane)=_ from h]
    exact portProduct_expected negative a.1 a.2

def representativeCondition (negative : Bool) : LocalPatch negative ⊕ Outside → Prop :=
  Sum.elim (localCondition negative) (outsideCondition negative)

private theorem representativeCondition_rel (negative : Bool) (x y : LocalPatch negative ⊕ Outside)
    (h : adjunctionRel (localPorts negative) outsidePorts x y) :
    representativeCondition negative x=representativeCondition negative y := by
  rcases h with ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact propext (condition_port_iff negative a)
  · exact propext (condition_port_iff negative a).symm

/-- The surface condition descends through the original whole quotient,
not through an assumed overlap chart or a guessed surface field. -/
def surfaceSet (negative : Bool) : Set (Space negative) :=
  Quot.lift (representativeCondition negative) (representativeCondition_rel negative)

@[simp] theorem localInclusion_mem_surfaceSet (negative : Bool) (p : LocalPatch negative) :
    localInclusion negative p∈surfaceSet negative ↔ localCondition negative p := Iff.rfl

@[simp] theorem outsideInclusion_mem_surfaceSet (negative : Bool) (p : Outside) :
    outsideInclusion negative p∈surfaceSet negative ↔ outsideCondition negative p := Iff.rfl


private theorem exp_one_small {v : ℝ} (hv : |v|<1) : Circle.exp v=1 ↔ v=0 := by
  constructor
  · intro h
    have hinj := Circle.exp_injOn_Icc (a := (-1 : ℝ)) (b := 1) (by linarith [Real.two_le_pi])
    exact hinj (abs_le.mp hv.le) (by constructor <;> norm_num) (h.trans Circle.exp_zero.symm)
  · rintro rfl
    exact Circle.exp_zero

private theorem exp_phase_small (negative : Bool) {v : ℝ} (hv : |v|<1) :
    Circle.exp (phaseConstant negative+epsilon negative*v)=Circle.exp (phaseConstant negative) ↔ v=0 := by
  rw [Circle.exp_add,mul_eq_left]
  cases negative
  · simpa [epsilon] using exp_one_small hv
  · simpa [epsilon] using exp_one_small (show |-v|<1 by simpa using hv)

/-- Both local endpoints are included: the surface condition is evaluated
through the actual quotient and its proved full-port compatibility. -/
theorem localFamily_mem_surfaceSet_iff (negative : Bool) (t : unitInterval)
    (q : BoundaryPeriodicFamily.Transverse) (hv : |q.2|<1) :
    (BoundaryPeriodicFamily.localFamily negative (t,q) : Space negative) ∈ surfaceSet negative ↔ q.2=0 := by
  let c : BoundaryPeriodicLocal.Coordinates :=
    localCoordinates negative (longitudinal negative t,(q.1 : ℝ),q.2)
  have hc : c.1∈Icc (-gap) gap := sigma_mem_of_between negative _ _ _
    (longitudinal_mem negative t) ((abs_lt.mpr q.1.property).trans BoundaryPeriodicFamily.width_lt_local)
  let p := GlobalPlumbingBoundaryLoop.localBoundaryPoint negative (physicalPoint c hc)
  have hr : KinkyPlumbing.closedRealization negative (by norm_num : normalRadius≤portRadius) p.val = polarMap c :=
    congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius≤portRadius)).apply_symm_apply _)
  change localCondition negative p.val ↔ q.2=0
  have hbd : p.val∈localBoundary negative := p.property
  simp only [localCondition,hbd,true_and]
  rw [hr]
  have hpos := closed_radii hc
  have h1 : 0<LocalPlumbingBoundary.firstRadius normalRadius c.1 :=
    (by norm_num : 0<normalRadius).trans_le hpos.1
  have h2 : 0<LocalPlumbingBoundary.secondRadius normalRadius c.1 :=
    (by norm_num : 0<normalRadius).trans_le hpos.2.1
  have hn : ‖(polarMap c).1‖*‖(polarMap c).2‖ =
      LocalPlumbingBoundary.firstRadius normalRadius c.1 *
        LocalPlumbingBoundary.secondRadius normalRadius c.1 := by
    simp only [polarMap,norm_smul,Real.norm_eq_abs,abs_of_pos h1,abs_of_pos h2,Circle.norm_coe,mul_one]
  rw [hn]
  have hQ := actual_local_hopfProduct negative (longitudinal negative t) q.1 q.2
  change hopfProduct negative (polarMap c) = _ at hQ
  rw [hQ]
  have hp : (LocalPlumbingBoundary.firstRadius normalRadius c.1 *
      LocalPlumbingBoundary.secondRadius normalRadius c.1) ≠ 0 := (mul_pos h1 h2).ne'
  constructor
  · intro he
    have he' : Circle.exp (phaseConstant negative+epsilon negative*q.2)=Circle.exp (phaseConstant negative) := by
      apply Subtype.ext
      exact (smul_right_injective Plane hp) he
    exact (exp_phase_small negative hv).mp he'
  · intro he
    simp only [c,he,mul_zero,add_zero]

theorem outsideFamily_mem_surfaceSet_iff (negative : Bool) (t : unitInterval)
    (q : BoundaryPeriodicFamily.Transverse) (hu : |(q.1 : ℝ)|≤GeneratorOutsideRibbon.radius)
    (hv : |q.2|<1) :
    (BoundaryPeriodicFamily.outsideFamily negative (t,q) : Space negative)∈surfaceSet negative ↔ q.2=0 := by
  let p : GeneratorOutsideRibbon.Source := (t,⟨q.1,mem_closedBall_zero_iff.mpr (by simpa [Real.norm_eq_abs] using hu)⟩)
  have hphase : surfacePhase negative (BoundaryPeriodicFamily.outsidePoint negative t q).1 =
      Circle.exp (BoundaryPeriodicFamily.normalAngle negative t q.1 0) :=
    surfacePhase_ribbon negative p (BoundaryPeriodicFamily.outsidePoint negative t q).1.property
  change normalRadius • (Circle.exp (BoundaryPeriodicFamily.normalAngle negative t q.1 q.2) : Plane) =
    normalRadius • (surfacePhase negative (BoundaryPeriodicFamily.outsidePoint negative t q).1 : Plane) ↔ _
  rw [hphase]
  have he : BoundaryPeriodicFamily.normalAngle negative t q.1 q.2 =
      BoundaryPeriodicFamily.normalAngle negative t q.1 0+q.2 := by
    unfold BoundaryPeriodicFamily.normalAngle
    ring
  rw [he,Circle.exp_add,Circle.coe_mul]
  constructor
  · intro h
    have hc : Circle.exp (BoundaryPeriodicFamily.normalAngle negative t q.1 0)*Circle.exp q.2 =
        Circle.exp (BoundaryPeriodicFamily.normalAngle negative t q.1 0) := by
      apply Subtype.ext
      exact (smul_right_injective Plane (by norm_num [normalRadius] : normalRadius≠0)) h
    have hh : Circle.exp q.2=1 := (mul_eq_left.mp hc)
    exact (exp_one_small hv).mp hh
  · intro hv0
    rw [hv0,Circle.exp_zero,Circle.coe_one,mul_one]

/-- Complete actual periodic circle, with both quotient joins, not merely
one arc or a collection of pointwise germs. -/
theorem periodicFamily_mem_surfaceSet_iff (negative : Bool) (z : loopCircle)
    (q : BoundaryPeriodicFamily.Transverse) (hu : |(q.1 : ℝ)|≤GeneratorOutsideRibbon.radius)
    (hv : |q.2|<1) :
    (BoundaryPeriodicFamily.periodicFamily negative (z,q) : Space negative)∈surfaceSet negative ↔ q.2=0 := by
  obtain ⟨t,rfl⟩ := unitInterval_to_loopCircle_surjective z
  by_cases ht : (t : ℝ)≤1/2
  · rw [BoundaryPeriodicInteriorInjectivity.periodicFamily_first negative t q ht]
    exact localFamily_mem_surfaceSet_iff negative _ q hv
  · rw [BoundaryPeriodicInteriorInjectivity.periodicFamily_second negative t q (lt_of_not_ge ht)]
    exact outsideFamily_mem_surfaceSet_iff negative _ q hu hv

/-- The WHOLE small closed attaching tube meets the actual global surface
exactly in its real-normal annulus. The statement covers every theta and
all transverse disk points, including disk boundary and both source joins. -/
theorem restrictedTube_mem_surfaceSet_iff (negative : Bool) {r : ℝ}
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (p : loopCircle × closedBall (0 : Plane) r) :
    GeneratorRadiusChange.restrictedTube negative hr p∈surfaceSet negative ↔ (p.2 : Plane).im=0 := by
  have hu : |(p.2 : Plane).re|≤GeneratorOutsideRibbon.radius :=
    (Complex.abs_re_le_norm _).trans ((mem_closedBall_zero_iff.mp p.2.property).trans hstrip)
  have hgap : BoundaryPeriodicLocal.gap<1 := by
    norm_num [BoundaryPeriodicLocal.gap,portRadius,normalRadius]
  have hr1 : r<1 := hstrip.trans_lt
    ((GeneratorOutsideRibbon.radius_lt_width.trans BoundaryPeriodicFamily.width_lt_local).trans hgap)
  have hv : |(p.2 : Plane).im|<1 :=
    (Complex.abs_im_le_norm _).trans_lt ((mem_closedBall_zero_iff.mp p.2.property).trans_lt hr1)
  exact periodicFamily_mem_surfaceSet_iff negative p.1 _ hu hv


private theorem isClosed_localCondition (negative : Bool) : IsClosed {p | localCondition negative p} := by
  have hr : Continuous (KinkyPlumbing.closedRealization negative (by norm_num : normalRadius≤portRadius)) :=
    continuous_subtype_val.comp (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num)).continuous
  apply (isClosed_localBoundary negative).inter
  apply isClosed_eq
  · exact (continuous_fst.comp hr).mul
      ((KinkyPlumbing.planeTwist negative).continuous.comp (continuous_snd.comp hr))
  · exact (((continuous_fst.comp hr).norm).mul ((continuous_snd.comp hr).norm)).smul continuous_const

private theorem isClosed_outsideCondition (negative : Bool) : IsClosed {p | outsideCondition negative p} := by
  apply isClosed_eq
  · exact continuous_subtype_val.comp continuous_snd
  · exact ((continuous_subtype_val.comp (surfacePhase negative).continuous).comp continuous_fst).const_smul normalRadius

theorem surfaceSet_eq_union (negative : Bool) : surfaceSet negative =
    localInclusion negative '' {p | localCondition negative p} ∪
      outsideInclusion negative '' {p | outsideCondition negative p} := by
  apply Subset.antisymm
  · intro x hx
    induction x using Quot.ind with
    | mk p =>
      cases p with
      | inl p => exact Or.inl ⟨p,hx,rfl⟩
      | inr p => exact Or.inr ⟨p,hx,rfl⟩
  · rintro x (⟨p,hp,rfl⟩|⟨p,hp,rfl⟩)
    · exact hp
    · exact hp

theorem isCompact_surfaceSet (negative : Bool) : IsCompact (surfaceSet negative) := by
  rw [surfaceSet_eq_union]
  exact (((isClosed_localCondition negative).isCompact).image
    (isClosedEmbedding_localInclusion negative).continuous).union
      (((isClosed_outsideCondition negative).isCompact).image
        (isClosedEmbedding_outsideInclusion negative).continuous)

theorem surfaceSet_subset_boundary (negative : Bool) : surfaceSet negative⊆boundarySet negative := by
  rw [surfaceSet_eq_union]
  rintro x (⟨p,hp,rfl⟩|⟨p,hp,rfl⟩)
  · exact (localInclusion_mem_iff negative p).mpr hp.1
  · apply (outsideInclusion_mem_iff negative p).mpr
    intro h
    have hn : ‖(p.2 : Plane)‖=normalRadius := by
      rw [hp,norm_smul,Real.norm_of_nonneg (by norm_num : 0≤normalRadius),Circle.norm_coe,mul_one]
    have hlt := h.2
    change ‖(p.2 : Plane)‖<normalRadius at hlt
    rw [hn] at hlt
    exact (lt_irrefl normalRadius) hlt

/-- The entire radial-normal annulus reaches the ORIGINAL zero-normal
outer center. Its other boundary is the computed outside graph marking. -/
def outerAnnulus (negative : Bool) : C(GeneratorOutsideSurface.OuterCircle × unitInterval,BoundarySpace negative) where
  toFun p := ⟨outerMark negative (p.1,⟨(p.2 : ℝ) •
      (normalRadius • (surfacePhase negative (outerBase p.1) : Plane)),by
        rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg p.2.property.1,norm_smul,
          Real.norm_of_nonneg (by norm_num : 0≤normalRadius),Circle.norm_coe,mul_one]
        exact mul_le_of_le_one_left (by norm_num : 0≤normalRadius) p.2.property.2⟩),by
      apply (outsideInclusion_mem_iff negative _).mpr
      intro h
      have he : ‖(p.1 : Plane)‖=3 := mem_sphere_zero_iff_norm.mp p.1.property
      have hh := h.1
      change ‖(p.1 : Plane)‖<3 at hh
      rw [he] at hh
      exact (lt_irrefl 3) hh⟩
  continuous_toFun := by
    have hb : Continuous outerBase :=
      (continuous_outerMarkOutside.comp (continuous_id.prodMk continuous_const)).fst
    have hn : Continuous (fun p : GeneratorOutsideSurface.OuterCircle × unitInterval =>
        (p.2 : ℝ) • (normalRadius • (surfacePhase negative (outerBase p.1) : Plane))) :=
      (continuous_subtype_val.comp continuous_snd).smul
        (((continuous_subtype_val.comp (surfacePhase negative).continuous).comp
          (hb.comp continuous_fst)).const_smul normalRadius)
    exact ((isClosedEmbedding_outerMark negative).continuous.comp
      (continuous_fst.prodMk (hn.subtype_mk _))).subtype_mk _

theorem outerAnnulus_zero (negative : Bool) (z : GeneratorOutsideSurface.OuterCircle) :
    (outerAnnulus negative (z,0) : Space negative)=outerMark negative (z,GlobalPlumbingCore.normalZero) := by
  apply congrArg (outerMark negative)
  refine Prod.ext ?_ ?_
  · rfl
  · apply Subtype.ext
    change (0 : ℝ) • _ = 0
    exact zero_smul _ _

theorem outerAnnulus_one (negative : Bool) (z : GeneratorOutsideSurface.OuterCircle) :
    outerAnnulus negative (z,1)=outsideSurface negative (outerBase z) := by
  apply Subtype.ext
  apply congrArg (outsideInclusion negative)
  refine Prod.ext ?_ ?_
  · rfl
  · apply Subtype.ext
    exact one_smul _ _

private theorem outerAnnulus_mem_collar (negative : Bool)
    (p : GeneratorOutsideSurface.OuterCircle × unitInterval) :
    (outerAnnulus negative p : Space negative)∈range (GlobalPlumbingCollar.collar negative) :=
  ⟨(_,0),GlobalPlumbingCollar.collar_zero negative _⟩

/-- This is the complete concrete candidate surface, including the annulus
back to the original zero-normal outer center; disk recognition is separate. -/
def markedSurfaceSet (negative : Bool) : Set (Space negative) :=
  surfaceSet negative ∪ range (fun p => (outerAnnulus negative p : Space negative))

theorem isCompact_markedSurfaceSet (negative : Bool) : IsCompact (markedSurfaceSet negative) :=
  (isCompact_surfaceSet negative).union (isCompact_range
    (continuous_subtype_val.comp (outerAnnulus negative).continuous))

/-- The added original-outer annulus creates NO hidden attaching-tube
intersection, since the complete protected tube avoids the whole outer collar. -/
theorem restrictedTube_mem_markedSurfaceSet_iff (negative : Bool) {r : ℝ}
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (p : loopCircle × closedBall (0 : Plane) r) :
    GeneratorRadiusChange.restrictedTube negative hr p∈markedSurfaceSet negative ↔ (p.2 : Plane).im=0 := by
  change (_∈surfaceSet negative ∨ _) ↔ _
  rw [restrictedTube_mem_surfaceSet_iff negative hr hstrip p]
  constructor
  · rintro (h|⟨q,hq⟩)
    · exact h
    · have hc := outerAnnulus_mem_collar negative q
      change (outerAnnulus negative q : Space negative)=GeneratorRadiusChange.restrictedTube negative hr p at hq
      rw [hq] at hc
      exact (ExplicitProtectedTube.tube_avoids_collar negative
        (p.1,Set.inclusion (closedBall_subset_closedBall hr.le) p.2) hc).elim
  · exact Or.inl

end Poincare4D.CoreFramedTubeBridge.GeneratorSeifertSurface


