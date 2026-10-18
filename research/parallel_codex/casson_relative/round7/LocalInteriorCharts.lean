import PageChartFromCoordinates
import FiniteOuterDiskRead

/-! Immediate consumer: plane charts on the remaining interior of the
actual local Hopf page. The phase calculation is on the FULL closed local
piece, including both closed ports; the open charts below cover its strict
radial interior off the closed tube. The literal weighted phase is retained. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.Round7LocalInteriorCharts
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open CoreFramedTubeBridge GeneratorRadiusChange GeneratorCompressionSphere GeneratorFiniteSpanningDisk
open GeneratorHopfBand GeneratorSeifertSurface
open Round7ActualUncutBoundary Round7FiniteOuterDiskRead Round7PageChartFromCoordinates
open BoundaryPeriodicLocal

private theorem exp_phase_eq_iff (negative : Bool) {v : ℝ} (hv : |v|<1) :
    Circle.exp (phaseConstant negative+epsilon negative*v)=Circle.exp (phaseConstant negative) ↔ v=0 := by
  have hsmall {w : ℝ} (hw : |w|<1) : Circle.exp w=1 ↔ w=0 := by
    constructor
    · intro h
      exact Circle.exp_injOn_Icc (a:=(-1:ℝ)) (b:=1) (by linarith [Real.two_le_pi])
        (abs_le.mp hw.le) (by constructor <;> norm_num) (h.trans Circle.exp_zero.symm)
    · rintro rfl
      exact Circle.exp_zero
  rw [Circle.exp_add,mul_eq_left]
  cases negative
  · simpa [epsilon] using hsmall hv
  · simpa [epsilon] using hsmall (show |-v|<1 by simpa using hv)

/-- Actual weighted phase on the whole closed local piece, including both
port faces and their edge points, read in the ORIGINAL plumbing quotient. -/
theorem closedBoundaryPoint_mem_marked_iff (negative : Bool) (q : Coordinates)
    (hc : (localCoordinates negative q).1∈Icc (-gap) gap) (hv : |q.2.2|<1) :
    (closedBoundaryPoint negative q hc:Space negative)∈markedSurfaceSet negative ↔ q.2.2=0 := by
  let p := GlobalPlumbingBoundaryLoop.localBoundaryPoint negative (physicalPoint (localCoordinates negative q) hc)
  have hr : KinkyPlumbing.closedRealization negative (by norm_num : normalRadius≤portRadius) p.val=
      polarMap (localCoordinates negative q) := congrArg Subtype.val
    ((KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius≤portRadius)).apply_symm_apply _)
  have hsurface : (closedBoundaryPoint negative q hc:Space negative)∈surfaceSet negative ↔ q.2.2=0 := by
    change localCondition negative p.val ↔ q.2.2=0
    simp only [localCondition,p.property,true_and]
    rw [hr]
    have hb := closed_radii hc
    have h1 : 0<LocalPlumbingBoundary.firstRadius normalRadius (localCoordinates negative q).1 :=
      (by norm_num : (0:ℝ)<normalRadius).trans_le hb.1
    have h2 : 0<LocalPlumbingBoundary.secondRadius normalRadius (localCoordinates negative q).1 :=
      (by norm_num : (0:ℝ)<normalRadius).trans_le hb.2.1
    have hn : ‖(polarMap (localCoordinates negative q)).1‖*‖(polarMap (localCoordinates negative q)).2‖=
        LocalPlumbingBoundary.firstRadius normalRadius (localCoordinates negative q).1*
          LocalPlumbingBoundary.secondRadius normalRadius (localCoordinates negative q).1 := by
      simp only [polarMap,norm_smul,Real.norm_eq_abs,abs_of_pos h1,abs_of_pos h2,Circle.norm_coe,mul_one]
    rw [hn,actual_local_hopfProduct]
    have hp : (LocalPlumbingBoundary.firstRadius normalRadius (localCoordinates negative q).1*
        LocalPlumbingBoundary.secondRadius normalRadius (localCoordinates negative q).1)≠0 := (mul_pos h1 h2).ne'
    constructor
    · intro h
      exact (exp_phase_eq_iff negative hv).mp (Subtype.ext ((smul_right_injective Plane hp) h))
    · intro h
      rw [(exp_phase_eq_iff negative hv).mpr h]
  constructor
  · rintro (h|⟨z,hz⟩)
    · exact hsurface.mp h
    · have hl : (GeneratorSeifertSurface.outerAnnulus negative z:Space negative)∈range (localInclusion negative) := ⟨p.val,hz.symm⟩
      have ho : (GeneratorSeifertSurface.outerAnnulus negative z:Space negative)∈range (outerMark negative) := mem_range_self _
      exact (disjoint_left.mp (disjoint_outerMark_localInclusion negative) ho hl).elim
  · intro h
    exact Or.inl (hsurface.mpr h)

private def coordinates : E3 ≃ₜ Coordinates where
  toFun y := (y 0,y 1,y 2)
  invFun q := WithLp.toLp 2 ![q.1,q.2.1,q.2.2]
  left_inv y := by ext i; fin_cases i <;> rfl
  right_inv q := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 (fun _:Fin 3=>ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop

def baseDomain (negative : Bool) (c d : ℝ) : Set E3 :=
  coordinates ⁻¹' BoundaryPeriodicLocal.chartDomain negative c d ∩ {y | |y 2|<1}

private theorem isOpen_baseDomain (negative : Bool) (c d : ℝ) : IsOpen (baseDomain negative c d) :=
  ((BoundaryPeriodicLocal.isOpen_chartDomain negative c d).preimage coordinates.continuous).inter
    (isOpen_lt (by fun_prop) continuous_const)

private def sourceParameter (negative : Bool) (c d : ℝ) :
    C(baseDomain negative c d,BoundaryPeriodicLocal.chartDomain negative c d) :=
  ⟨fun y=>⟨coordinates y.val,y.property.1⟩,(coordinates.continuous.comp continuous_subtype_val).subtype_mk _⟩

def preliminary (negative : Bool) (c d : ℝ) : C(baseDomain negative c d,BoundarySpace negative) :=
  ⟨fun y=>boundaryChart negative c d (sourceParameter negative c d y),
    (isOpenEmbedding_boundaryChart negative c d).continuous.comp (sourceParameter negative c d).continuous⟩

private theorem injective_preliminary (negative : Bool) (c d : ℝ) : Function.Injective (preliminary negative c d) := by
  intro x y h
  have he := (isOpenEmbedding_boundaryChart negative c d).injective h
  exact Subtype.ext (coordinates.injective (congrArg Subtype.val he))

private theorem preliminary_mem_marked_iff (negative : Bool) (c d : ℝ) (y : baseDomain negative c d) :
    (preliminary negative c d y:Space negative)∈markedSurfaceSet negative ↔ y.val 2=0 := by
  have hc := (chartDomain_sigma negative c d (sourceParameter negative c d y))
  change (boundaryChart negative c d (sourceParameter negative c d y):Space negative)∈_ ↔ _
  rw [boundaryChart_eq_closedBoundaryPoint negative c d _ ⟨hc.1.le,hc.2.le⟩]
  exact closedBoundaryPoint_mem_marked_iff negative (coordinates y.val) _ y.property.2

def chartDomain (negative : Bool) {r : ℝ} (hr : r<ExplicitProtectedTube.radius negative) (c d : ℝ) : Set E3 :=
  Subtype.val '' ((preliminary negative c d) ⁻¹' uncutSet negative hr)

private theorem isOpen_chartDomain (negative : Bool) {r : ℝ} (hr : r<ExplicitProtectedTube.radius negative) (c d : ℝ) :
    IsOpen (chartDomain negative hr c d) :=
  (isOpen_baseDomain negative c d).isOpenEmbedding_subtypeVal.isOpenMap _
    ((isOpen_uncutSet negative hr).preimage (preliminary negative c d).continuous)

private def projection (negative : Bool) {r : ℝ} (hr : r<ExplicitProtectedTube.radius negative) (c d : ℝ) :
    C(chartDomain negative hr c d,baseDomain negative c d) :=
  ⟨fun x=>⟨x.val,by obtain ⟨y,_,hy⟩ := x.property; exact hy ▸ y.property⟩,
    continuous_subtype_val.subtype_mk _⟩

private theorem projection_uncut (negative : Bool) {r : ℝ} (hr : r<ExplicitProtectedTube.radius negative)
    (c d : ℝ) (y : chartDomain negative hr c d) :
    preliminary negative c d (projection negative hr c d y)∈uncutSet negative hr := by
  obtain ⟨x,hx,hxy⟩ := y.property
  have he : projection negative hr c d y=x := Subtype.ext hxy.symm
  rw [he]
  exact hx

def parameter (negative : Bool) {r : ℝ} (hr : r<ExplicitProtectedTube.radius negative) (c d : ℝ) :
    C(chartDomain negative hr c d,Uncut negative hr) :=
  ⟨fun y=>⟨preliminary negative c d (projection negative hr c d y),projection_uncut negative hr c d y⟩,
    ((preliminary negative c d).continuous.comp (projection negative hr c d).continuous).subtype_mk _⟩

private theorem injective_parameter (negative : Bool) {r : ℝ} (hr : r<ExplicitProtectedTube.radius negative) (c d : ℝ) :
    Function.Injective (parameter negative hr c d) := by
  intro x y h
  have he := injective_preliminary negative c d (congrArg Subtype.val h)
  exact Subtype.ext (congrArg (fun z : baseDomain negative c d=>z.val) he)

def chartMap (sign : Fin 1→Bool) (c d : ℝ) : C(chartDomain (sign 0) (radius_protected sign) c d,S3) :=
  (sphereParent (sign 0) (radius_protected sign) (radius_pos sign)).comp (parameter (sign 0) (radius_protected sign) c d)

private theorem injective_chartMap (sign : Fin 1→Bool) (c d : ℝ) : Function.Injective (chartMap sign c d) :=
  (isEmbedding_sphereParent (sign 0) (radius_protected sign) (radius_pos sign)).injective.comp
    (injective_parameter (sign 0) (radius_protected sign) c d)

def localChart (sign : Fin 1→Bool) (c d : ℝ) (y : chartDomain (sign 0) (radius_protected sign) c d) :
    OpenPartialHomeomorph S3 E3 := by
  letI : Nonempty (chartDomain (sign 0) (radius_protected sign) c d) := ⟨y⟩
  exact ambientChart (isOpen_chartDomain (sign 0) (radius_protected sign) c d) (chartMap sign c d) (injective_chartMap sign c d)

/-- Whole-disk plane equation on an actual OPEN local Hopf-page chart. -/
theorem localChart_disk_iff (sign : Fin 1→Bool) (c d : ℝ) (y : chartDomain (sign 0) (radius_protected sign) c d)
    (x : S3) (hx : x∈(localChart sign c d y).source) :
    x∈range (finiteSpanningDisk sign) ↔ localChart sign c d y x 2=0 := by
  let _ : Nonempty (chartDomain (sign 0) (radius_protected sign) c d) := ⟨y⟩
  change x∈(ambientChart _ _ _).source at hx
  rw [ambientChart_source] at hx
  obtain ⟨z,rfl⟩ := hx
  change _ ↔ ambientChart _ _ _ (chartMap sign c d z) 2=0
  rw [ambientChart_apply,range_disk]
  exact (sphereParent_mem_compression_iff (sign 0) (radius_protected sign) (radius_pos sign) (radius_strip sign)
    (parameter (sign 0) (radius_protected sign) c d z)).trans
      (preliminary_mem_marked_iff (sign 0) c d (projection (sign 0) (radius_protected sign) c d z))

/-! Immediate consumer: actual coverage of EVERY strict-interior point
of the OLD local annulus, with no coordinate-chart witness supplied. -/
private def zeroCoordinates (negative : Bool) (p : GeneratorCompressionDisk.Annulus) : Coordinates :=
  (localCoordinates negative).symm
    ((p.1:ℝ),Complex.arg (p.2:Plane),-epsilon negative*Complex.arg (p.2:Plane)+phaseConstant negative)

private theorem zeroCoordinates_v (negative : Bool) (p : GeneratorCompressionDisk.Annulus) :
    (zeroCoordinates negative p).2.2=0 := by
  change (-epsilon negative*Complex.arg (p.2:Plane)+phaseConstant negative)+
    epsilon negative*Complex.arg (p.2:Plane)-phaseConstant negative=0
  ring

private theorem zeroCoordinates_sigma (negative : Bool) (p : GeneratorCompressionDisk.Annulus) :
    (localCoordinates negative (zeroCoordinates negative p)).1=(p.1:ℝ) :=
  congrArg Prod.fst ((localCoordinates negative).apply_symm_apply _)

private theorem zeroCoordinates_physical (negative : Bool) (p : GeneratorCompressionDisk.Annulus) :
    polarMap (localCoordinates negative (zeroCoordinates negative p))=GeneratorCompressionDisk.annulusPhysical negative p := by
  change polarMap ((localCoordinates negative) ((localCoordinates negative).symm _))=_
  rw [Homeomorph.apply_symm_apply]
  have hc : (Circle.exp (Complex.arg (p.2:Plane)):Plane)=(p.2:Plane) := by
    simpa only [Circle.coe_exp,Circle.norm_coe,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I (p.2:Plane)
  apply Prod.ext
  · change _ • (Circle.exp (Complex.arg (p.2:Plane)):Plane)=_ • (p.2:Plane)
    rw [hc]
  · change _ • (Circle.exp (-epsilon negative*Complex.arg (p.2:Plane)+phaseConstant negative):Plane)=
      _ • KinkyPlumbing.planeTwist negative ((Circle.exp (phaseConstant negative)*p.2⁻¹:Circle):Plane)
    apply congrArg (fun z : Plane=>LocalPlumbingBoundary.secondRadius normalRadius (p.1:ℝ) • z)
    have hcc : Circle.exp (Complex.arg (p.2:Plane))=p.2 := Subtype.ext hc
    conv_rhs => rw [←hcc]
    cases negative
    · simp only [epsilon,phaseConstant,Bool.false_eq_true,↓reduceIte,neg_one_mul,KinkyPlumbing.planeTwist,ContinuousLinearEquiv.refl_apply]
      rw [Circle.exp_add,Circle.exp_neg,Circle.coe_mul]
      exact mul_comm _ _
    · simp only [epsilon,phaseConstant,↓reduceIte,neg_neg,add_zero,Circle.exp_zero,one_mul]
      rw [←Circle.exp_neg,planeTwist_exp]
      simp [epsilon]

private theorem zeroCoordinates_domain (negative : Bool) (p : GeneratorCompressionDisk.Annulus)
    (hp : (p.1:ℝ)∈Ioo (-gap) gap) :
    zeroCoordinates negative p∈BoundaryPeriodicLocal.chartDomain negative
      (Complex.arg (p.2:Plane)) (-epsilon negative*Complex.arg (p.2:Plane)+phaseConstant negative) := by
  change BoundaryLocalFlowbox.angleShift _ _
    (localCoordinates negative ((localCoordinates negative).symm _))∈BoundaryLocalFlowbox.box
  rw [Homeomorph.apply_symm_apply]
  have he : BoundaryLocalFlowbox.angleShift (Complex.arg (p.2:Plane))
      (-epsilon negative*Complex.arg (p.2:Plane)+phaseConstant negative)
      ((p.1:ℝ),Complex.arg (p.2:Plane),-epsilon negative*Complex.arg (p.2:Plane)+phaseConstant negative)=((p.1:ℝ),0,0) := by
    ext <;> simp [BoundaryLocalFlowbox.angleShift]
  rw [he]
  exact ⟨hp,⟨by constructor <;> linarith [Real.pi_pos],by constructor <;> linarith [Real.pi_pos]⟩⟩

private theorem zeroCoordinates_point (negative : Bool) (p : GeneratorCompressionDisk.Annulus)
    (hc : (localCoordinates negative (zeroCoordinates negative p)).1∈Icc (-gap) gap) :
    closedBoundaryPoint negative (zeroCoordinates negative p) hc=GeneratorAnnulusCut.annulusInclusion negative p := by
  apply Subtype.ext
  change localInclusion negative (GlobalPlumbingBoundaryLoop.localBoundaryPoint negative
    (physicalPoint (localCoordinates negative (zeroCoordinates negative p)) hc)).val=
      localInclusion negative (GeneratorCompressionDisk.annulusMap negative p).val
  apply congrArg (localInclusion negative)
  apply (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius≤portRadius)).injective
  apply Subtype.ext
  change KinkyPlumbing.closedRealization negative (by norm_num : normalRadius≤portRadius)
    (GlobalPlumbingBoundaryLoop.localBoundaryPoint negative
      (physicalPoint (localCoordinates negative (zeroCoordinates negative p)) hc)).val=
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius≤portRadius)
      (GeneratorCompressionDisk.annulusMap negative p).val
  rw [GeneratorCompressionDisk.annulusMap_realization]
  have hr := congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph negative
    (by norm_num : normalRadius≤portRadius)).apply_symm_apply
      ⟨polarMap (localCoordinates negative (zeroCoordinates negative p)),
        (polarMap_mem (localCoordinates negative (zeroCoordinates negative p)) hc).1⟩)
  exact hr.trans (zeroCoordinates_physical negative p)

private theorem closedPoint_congr (negative : Bool) {q q' : Coordinates}
    (hc : (localCoordinates negative q).1∈Icc (-gap) gap)
    (hc' : (localCoordinates negative q').1∈Icc (-gap) gap) (he : q=q') :
    closedBoundaryPoint negative q hc=closedBoundaryPoint negative q' hc' := by
  cases he
  rfl

/-- EVERY strict radial-interior point of the whole old local Hopf annulus
off the closed tube has an actual ambient plane chart for the ENTIRE disk. -/
theorem local_interior_local_flat (sign : Fin 1→Bool) (p : GeneratorCompressionDisk.Annulus)
    (hp : (p.1:ℝ)∈Ioo (-gap) gap)
    (hu : GeneratorAnnulusCut.annulusInclusion (sign 0) p∈uncutSet (sign 0) (radius_protected sign)) :
    ∃e : OpenPartialHomeomorph S3 E3,
      sphereParent (sign 0) (radius_protected sign) (radius_pos sign)
        ⟨GeneratorAnnulusCut.annulusInclusion (sign 0) p,hu⟩∈e.source ∧
      ∀x∈e.source,x∈range (finiteSpanningDisk sign) ↔ e x 2=0 := by
  let c := Complex.arg (p.2:Plane)
  let d := -epsilon (sign 0)*c+phaseConstant (sign 0)
  let q : baseDomain (sign 0) c d := ⟨coordinates.symm (zeroCoordinates (sign 0) p),by
    refine ⟨?_,?_⟩
    · change coordinates (coordinates.symm (zeroCoordinates (sign 0) p))∈BoundaryPeriodicLocal.chartDomain (sign 0) c d
      rw [Homeomorph.apply_symm_apply]
      exact zeroCoordinates_domain (sign 0) p hp
    · change |(coordinates (coordinates.symm (zeroCoordinates (sign 0) p))).2.2|<1
      rw [Homeomorph.apply_symm_apply,zeroCoordinates_v]
      norm_num⟩
  have hq : preliminary (sign 0) c d q=GeneratorAnnulusCut.annulusInclusion (sign 0) p := by
    change boundaryChart (sign 0) c d _=_
    rw [boundaryChart_eq_closedBoundaryPoint (sign 0) c d _ (by
      change (localCoordinates (sign 0) (coordinates q.val)).1∈Icc (-gap) gap
      rw [show coordinates q.val=zeroCoordinates (sign 0) p from coordinates.apply_symm_apply _]
      rw [zeroCoordinates_sigma]
      exact p.1.property)]
    have he : (sourceParameter (sign 0) c d q).val=zeroCoordinates (sign 0) p := coordinates.apply_symm_apply _
    exact (closedPoint_congr (sign 0) _ (by
      rw [zeroCoordinates_sigma]; exact p.1.property) he).trans (zeroCoordinates_point (sign 0) p _)
  let y : chartDomain (sign 0) (radius_protected sign) c d :=
    ⟨q.val,⟨q,(show preliminary (sign 0) c d q∈uncutSet (sign 0) (radius_protected sign) from hq.symm ▸ hu),rfl⟩⟩
  refine ⟨localChart sign c d y,?_,localChart_disk_iff sign c d y⟩
  let _ : Nonempty (chartDomain (sign 0) (radius_protected sign) c d) := ⟨y⟩
  change _∈(ambientChart _ _ _).source
  rw [ambientChart_source]
  refine ⟨y,?_⟩
  apply congrArg (sphereParent (sign 0) (radius_protected sign) (radius_pos sign))
  apply Subtype.ext
  exact hq

end Poincare4D.Round7LocalInteriorCharts
