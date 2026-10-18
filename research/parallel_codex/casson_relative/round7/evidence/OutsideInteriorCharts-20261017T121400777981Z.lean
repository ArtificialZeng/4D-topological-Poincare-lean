import PageChartFromCoordinates
import FiniteOuterDiskRead

/-! Immediate consumer: ambient plane charts for every outside-page point
strictly between its three base boundary circles and away from the CLOSED
attaching tube. Cap/seam points are handled by the reused A6 charts.
Membership is always in the ENTIRE old disk, including other pieces. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.Round7OutsideInteriorCharts
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open CoreFramedTubeBridge GeneratorRadiusChange GeneratorCompressionSphere GeneratorFiniteSpanningDisk
open Round7ActualUncutBoundary Round7FiniteOuterDiskRead Round7PageChartFromCoordinates

private def plane (y : E3) : Plane := ⟨y 0,y 1⟩
private theorem continuous_plane : Continuous plane := by
  have h : Continuous (fun y : E3=>(y 0:Plane)+Complex.I*(y 1:Plane)) := by fun_prop
  convert h using 1
  funext y
  apply Complex.ext <;> simp [plane]

def baseDomain : Set E3 := {y | ‖plane y‖<3 ∧ portRadius<dist (plane y) 1 ∧
  portRadius<dist (plane y) (-1) ∧ |y 2|<1}

private theorem isOpen_baseDomain : IsOpen baseDomain := by
  change IsOpen ({y : E3 | ‖plane y‖<3} ∩ ({y : E3 | portRadius<dist (plane y) 1} ∩
    ({y : E3 | portRadius<dist (plane y) (-1)} ∩ {y : E3 | |y 2|<1})))
  exact (isOpen_lt continuous_plane.norm continuous_const).inter
    ((isOpen_lt continuous_const (continuous_plane.dist continuous_const)).inter
      ((isOpen_lt continuous_const (continuous_plane.dist continuous_const)).inter
        (isOpen_lt (by fun_prop) continuous_const)))

private def basePoint (y : baseDomain) : outsideBase := ⟨plane y.val,by
  refine ⟨mem_closedBall_zero_iff.mpr y.property.1.le,?_⟩
  rintro (h|h)
  · exact (not_lt_of_ge y.property.2.1.le) (mem_ball.mp h)
  · exact (not_lt_of_ge y.property.2.2.1.le) (mem_ball.mp h)⟩

private theorem continuous_basePoint : Continuous basePoint :=
  (continuous_plane.comp continuous_subtype_val).subtype_mk _

private def point (negative : Bool) : C(baseDomain,Outside) where
  toFun y := (basePoint y,⟨normalRadius •
    ((GeneratorOutsideSurface.surfacePhase negative (basePoint y)*Circle.exp (y.val 2):Circle):Plane),by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤normalRadius),Circle.norm_coe,mul_one]⟩)
  continuous_toFun := continuous_basePoint.prodMk
    (((continuous_subtype_val.comp (((GeneratorOutsideSurface.surfacePhase negative).continuous.comp continuous_basePoint).mul
      (Circle.exp.continuous.comp (by fun_prop)))).const_smul (normalRadius:ℝ)).subtype_mk _)

private theorem point_normal_norm (negative : Bool) (y : baseDomain) : ‖((point negative y).2:Plane)‖=normalRadius := by
  change ‖normalRadius • (_:Plane)‖=_
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤normalRadius),Circle.norm_coe,mul_one]

def preliminary (negative : Bool) : C(baseDomain,BoundarySpace negative) where
  toFun y := ⟨outsideInclusion negative (point negative y),by
    apply (outsideInclusion_mem_iff negative _).mpr
    intro h
    have hn := point_normal_norm negative y
    have hlt := h.2
    change ‖((point negative y).2:Plane)‖<normalRadius at hlt
    rw [hn] at hlt
    exact (lt_irrefl normalRadius) hlt⟩
  continuous_toFun := ((isClosedEmbedding_outsideInclusion negative).continuous.comp (point negative).continuous).subtype_mk _

private theorem injective_preliminary (negative : Bool) : Function.Injective (preliminary negative) := by
  intro x y h
  have he := (isClosedEmbedding_outsideInclusion negative).injective (congrArg Subtype.val h)
  have hz := congrArg (fun p : Outside=>(p.1:Plane)) he
  change plane x.val=plane y.val at hz
  have hb : basePoint x=basePoint y := Subtype.ext hz
  have hw := congrArg (fun p : Outside=>(p.2:Plane)) he
  change normalRadius • ((GeneratorOutsideSurface.surfacePhase negative (basePoint x)*Circle.exp (x.val 2):Circle):Plane)=
    normalRadius • ((GeneratorOutsideSurface.surfacePhase negative (basePoint y)*Circle.exp (y.val 2):Circle):Plane) at hw
  rw [hb] at hw
  have hc : GeneratorOutsideSurface.surfacePhase negative (basePoint y)*Circle.exp (x.val 2)=
      GeneratorOutsideSurface.surfacePhase negative (basePoint y)*Circle.exp (y.val 2) :=
    Subtype.ext ((smul_right_injective Plane (by norm_num [normalRadius] : normalRadius≠0)) hw)
  have hv : x.val 2=y.val 2 := Circle.exp_injOn_Icc (a:=(-1:ℝ)) (b:=1)
    (by linarith [Real.two_le_pi]) (abs_le.mp x.property.2.2.2.le) (abs_le.mp y.property.2.2.2.le)
      (mul_left_cancel hc)
  apply Subtype.ext
  ext i
  fin_cases i
  · exact congrArg Complex.re hz
  · exact congrArg Complex.im hz
  · exact hv

private theorem preliminary_mem_marked_iff (negative : Bool) (y : baseDomain) :
    (preliminary negative y:Space negative)∈GeneratorSeifertSurface.markedSurfaceSet negative ↔ y.val 2=0 := by
  constructor
  · rintro (h|⟨q,hq⟩)
    · change normalRadius • ((GeneratorOutsideSurface.surfacePhase negative (basePoint y)*Circle.exp (y.val 2):Circle):Plane)=
        normalRadius • (GeneratorOutsideSurface.surfacePhase negative (basePoint y):Plane) at h
      have he : GeneratorOutsideSurface.surfacePhase negative (basePoint y)*Circle.exp (y.val 2)=
          GeneratorOutsideSurface.surfacePhase negative (basePoint y) :=
        Subtype.ext ((smul_right_injective Plane (by norm_num [normalRadius] : normalRadius≠0)) h)
      have hex : Circle.exp (y.val 2)=1 := mul_eq_left.mp he
      exact Circle.exp_injOn_Icc (a:=(-1:ℝ)) (b:=1) (by linarith [Real.two_le_pi])
        (abs_le.mp y.property.2.2.2.le) (by constructor <;> norm_num) (hex.trans Circle.exp_zero.symm)
    · have he := (isClosedEmbedding_outsideInclusion negative).injective hq
      have hz := congrArg (fun p : Outside=>‖(p.1:Plane)‖) he
      change ‖(q.1:Plane)‖=‖plane y.val‖ at hz
      rw [mem_sphere_zero_iff_norm.mp q.1.property] at hz
      exact (lt_irrefl (3:ℝ) (y.property.1.trans_eq hz.symm)).elim
  · intro hv
    left
    change normalRadius • ((GeneratorOutsideSurface.surfacePhase negative (basePoint y)*Circle.exp (y.val 2):Circle):Plane)=_
    rw [hv,Circle.exp_zero,mul_one]
    rfl

def chartDomain (negative : Bool) {r : ℝ} (hr : r<ExplicitProtectedTube.radius negative) : Set E3 :=
  Subtype.val '' ((preliminary negative) ⁻¹' uncutSet negative hr)

private theorem isOpen_chartDomain (negative : Bool) {r : ℝ} (hr : r<ExplicitProtectedTube.radius negative) :
    IsOpen (chartDomain negative hr) :=
  isOpen_baseDomain.isOpenEmbedding_subtypeVal.isOpenMap _
    ((isOpen_uncutSet negative hr).preimage (preliminary negative).continuous)

private def projection (negative : Bool) {r : ℝ} (hr : r<ExplicitProtectedTube.radius negative) :
    C(chartDomain negative hr,baseDomain) :=
  ⟨fun x=>⟨x.val,by obtain ⟨y,_,hy⟩ := x.property; exact hy ▸ y.property⟩,
    continuous_subtype_val.subtype_mk _⟩

private theorem projection_uncut (negative : Bool) {r : ℝ} (hr : r<ExplicitProtectedTube.radius negative)
    (y : chartDomain negative hr) : preliminary negative (projection negative hr y)∈uncutSet negative hr := by
  obtain ⟨x,hx,hxy⟩ := y.property
  have he : projection negative hr y=x := Subtype.ext hxy.symm
  rw [he]
  exact hx

def parameter (negative : Bool) {r : ℝ} (hr : r<ExplicitProtectedTube.radius negative) :
    C(chartDomain negative hr,Uncut negative hr) :=
  ⟨fun y=>⟨preliminary negative (projection negative hr y),projection_uncut negative hr y⟩,
    ((preliminary negative).continuous.comp (projection negative hr).continuous).subtype_mk _⟩

private theorem injective_parameter (negative : Bool) {r : ℝ} (hr : r<ExplicitProtectedTube.radius negative) :
    Function.Injective (parameter negative hr) := by
  intro x y h
  have he := injective_preliminary negative (congrArg Subtype.val h)
  exact Subtype.ext (congrArg (fun z : baseDomain=>z.val) he)

def chartMap (sign : Fin 1→Bool) : C(chartDomain (sign 0) (radius_protected sign),S3) :=
  (sphereParent (sign 0) (radius_protected sign) (radius_pos sign)).comp (parameter (sign 0) (radius_protected sign))

private theorem injective_chartMap (sign : Fin 1→Bool) : Function.Injective (chartMap sign) :=
  (isEmbedding_sphereParent (sign 0) (radius_protected sign) (radius_pos sign)).injective.comp
    (injective_parameter (sign 0) (radius_protected sign))

def outsideChart (sign : Fin 1→Bool) (y : chartDomain (sign 0) (radius_protected sign)) : OpenPartialHomeomorph S3 E3 := by
  letI : Nonempty (chartDomain (sign 0) (radius_protected sign)) := ⟨y⟩
  exact ambientChart (isOpen_chartDomain (sign 0) (radius_protected sign)) (chartMap sign) (injective_chartMap sign)

/-- Every point in this OPEN chart is tested against the ENTIRE old disk. -/
theorem outsideChart_disk_iff (sign : Fin 1→Bool) (y : chartDomain (sign 0) (radius_protected sign)) (x : S3)
    (hx : x∈(outsideChart sign y).source) :
    x∈range (finiteSpanningDisk sign) ↔ outsideChart sign y x 2=0 := by
  let _ : Nonempty (chartDomain (sign 0) (radius_protected sign)) := ⟨y⟩
  change x∈(ambientChart _ _ _).source at hx
  rw [ambientChart_source] at hx
  obtain ⟨z,rfl⟩ := hx
  change _ ↔ ambientChart _ _ _ (chartMap sign z) 2=0
  rw [ambientChart_apply,range_disk]
  exact (sphereParent_mem_compression_iff (sign 0) (radius_protected sign) (radius_pos sign) (radius_strip sign)
    (parameter (sign 0) (radius_protected sign) z)).trans
      (preliminary_mem_marked_iff (sign 0) (projection (sign 0) (radius_protected sign) z))

/-- The explicit original v=0 outside graph is covered at every strict
base-interior point off the CLOSED tube. All inputs specify the covered
geometric region, rather than supplying a disk/chart/neighborhood. -/
theorem outside_interior_local_flat (sign : Fin 1→Bool) (z : outsideBase)
    (hz : ‖(z:Plane)‖<3) (hpos : portRadius<dist (z:Plane) 1)
    (hneg : portRadius<dist (z:Plane) (-1))
    (hu : GeneratorOutsideSurface.outsideSurface (sign 0) z∈uncutSet (sign 0) (radius_protected sign)) :
    ∃e : OpenPartialHomeomorph S3 E3,
      sphereParent (sign 0) (radius_protected sign) (radius_pos sign)
        ⟨GeneratorOutsideSurface.outsideSurface (sign 0) z,hu⟩∈e.source ∧
      ∀x∈e.source,x∈range (finiteSpanningDisk sign) ↔ e x 2=0 := by
  let q : baseDomain := ⟨WithLp.toLp 2 ![(z:Plane).re,(z:Plane).im,0],by
    change ‖(⟨(z:Plane).re,(z:Plane).im⟩:Plane)‖<3 ∧ _
    exact ⟨hz,hpos,hneg,by norm_num⟩⟩
  have hq : preliminary (sign 0) q=GeneratorOutsideSurface.outsideSurface (sign 0) z := by
    apply Subtype.ext
    apply congrArg (outsideInclusion (sign 0))
    refine Prod.ext ?_ ?_
    · rfl
    · apply Subtype.ext
      change normalRadius • ((GeneratorOutsideSurface.surfacePhase (sign 0) _*Circle.exp 0:Circle):Plane)=_
      rw [Circle.exp_zero,mul_one]
      rfl
  let y : chartDomain (sign 0) (radius_protected sign) := ⟨q.val,⟨q,(show preliminary (sign 0) q∈uncutSet (sign 0) (radius_protected sign) from hq.symm ▸ hu),rfl⟩⟩
  refine ⟨outsideChart sign y,?_,outsideChart_disk_iff sign y⟩
  let _ : Nonempty (chartDomain (sign 0) (radius_protected sign)) := ⟨y⟩
  change _∈(ambientChart _ _ _).source
  rw [ambientChart_source]
  refine ⟨y,?_⟩
  apply congrArg (sphereParent (sign 0) (radius_protected sign) (radius_pos sign))
  apply Subtype.ext
  exact hq

end Poincare4D.Round7OutsideInteriorCharts
