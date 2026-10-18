import Poincare4D.Freedman.Casson.FiniteCancellation.PortSurface
import Poincare4D.Freedman.Casson.FiniteCancellation.PageChartFromCoordinates
import Poincare4D.Freedman.Casson.FiniteCancellation.FiniteOuterDiskRead

/-! Ambient charts across both complete original port circles. The actual
phase varies over an open radial annulus, and only the closed attaching
tube is removed. Membership always tests the entire old spanning disk. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonPortAmbient
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open GlobalPlumbingBoundarySeam CassonPortCharts
open CoreFramedTubeBridge GeneratorRadiusChange GeneratorCompressionSphere GeneratorFiniteSpanningDisk
open Round7ActualUncutBoundary Round7FiniteOuterDiskRead Round7PageChartFromCoordinates

private def plane (y : E3) : Plane := ⟨y 0,y 1⟩

private theorem continuous_plane : Continuous plane := by
  have h : Continuous (fun y : E3 => (y 0 : Plane) + Complex.I * (y 1 : Plane)) := by fun_prop
  convert h using 1
  funext y
  apply Complex.ext <;> simp [plane]

def baseDomain : Set E3 := {y | plane y ∈ baseAnnulus ∧ |y 2| < 1}

private theorem isOpen_baseDomain : IsOpen baseDomain := by
  change IsOpen ((plane ⁻¹' baseAnnulus) ∩ {y : E3 | |y 2| < 1})
  exact (isOpen_baseAnnulus.preimage continuous_plane).inter
    (isOpen_lt (by fun_prop) continuous_const)

private def basePoint (y : baseDomain) : baseAnnulus := ⟨plane y.val,y.property.1⟩

private theorem continuous_basePoint : Continuous basePoint :=
  (continuous_plane.comp continuous_subtype_val).subtype_mk _

private def normalPoint (negative b : Bool) : C(baseDomain,sphere (0 : Plane) normalRadius) where
  toFun y := ⟨normalRadius • ((seamPhase negative b (basePoint y) * Circle.exp (y.val 2) : Circle) : Plane), by
    rw [mem_sphere_zero_iff_norm,norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ normalRadius),Circle.norm_coe,mul_one]⟩
  continuous_toFun :=
    (((continuous_subtype_val.comp (((seamPhase negative b).continuous.comp continuous_basePoint).mul
      (Circle.exp.continuous.comp (by fun_prop)))).const_smul (normalRadius : ℝ)).subtype_mk _)

def preliminary (negative b : Bool) : C(baseDomain,BoundarySpace negative) where
  toFun y := boundarySeamChart negative b (basePoint y,normalPoint negative b y)
  continuous_toFun := (isOpenEmbedding_boundarySeamChart negative b).continuous.comp
    (continuous_basePoint.prodMk (normalPoint negative b).continuous)

private theorem injective_preliminary (negative b : Bool) : Function.Injective (preliminary negative b) := by
  intro x y h
  have he := (isOpenEmbedding_boundarySeamChart negative b).injective h
  have hb : basePoint x = basePoint y := congrArg Prod.fst he
  have hz : plane x.val = plane y.val := congrArg Subtype.val hb
  have hw := congrArg (fun p : baseAnnulus × sphere (0 : Plane) normalRadius => (p.2 : Plane)) he
  change normalRadius • ((seamPhase negative b (basePoint x) * Circle.exp (x.val 2) : Circle) : Plane) =
    normalRadius • ((seamPhase negative b (basePoint y) * Circle.exp (y.val 2) : Circle) : Plane) at hw
  rw [hb] at hw
  have hc : seamPhase negative b (basePoint y) * Circle.exp (x.val 2) =
      seamPhase negative b (basePoint y) * Circle.exp (y.val 2) :=
    Subtype.ext ((smul_right_injective Plane (by norm_num [normalRadius] : normalRadius ≠ 0)) hw)
  have hv : x.val 2 = y.val 2 := Circle.exp_injOn_Icc (a := (-1 : ℝ)) (b := 1)
    (by linarith [Real.two_le_pi]) (abs_le.mp x.property.2.le) (abs_le.mp y.property.2.le)
      (mul_left_cancel hc)
  apply Subtype.ext
  ext i
  fin_cases i
  · exact congrArg Complex.re hz
  · exact congrArg Complex.im hz
  · exact hv

private theorem preliminary_mem_marked_iff (negative b : Bool) (y : baseDomain) :
    (preliminary negative b y : Space negative) ∈ GeneratorSeifertSurface.markedSurfaceSet negative ↔
      y.val 2 = 0 := by
  rw [show (preliminary negative b y : Space negative) =
      (boundarySeamChart negative b (basePoint y,normalPoint negative b y) : Space negative) from rfl,
    seam_marked_iff]
  change normalRadius • ((seamPhase negative b (basePoint y) * Circle.exp (y.val 2) : Circle) : Plane) =
    normalRadius • (seamPhase negative b (basePoint y) : Plane) ↔ _
  constructor
  · intro h
    have he : seamPhase negative b (basePoint y) * Circle.exp (y.val 2) =
        seamPhase negative b (basePoint y) :=
      Subtype.ext ((smul_right_injective Plane (by norm_num [normalRadius] : normalRadius ≠ 0)) h)
    have hex : Circle.exp (y.val 2) = 1 := mul_eq_left.mp he
    exact Circle.exp_injOn_Icc (a := (-1 : ℝ)) (b := 1) (by linarith [Real.two_le_pi])
      (abs_le.mp y.property.2.le) (by constructor <;> norm_num) (hex.trans Circle.exp_zero.symm)
  · intro h
    rw [h,Circle.exp_zero,mul_one]

def chartDomain (negative b : Bool) {r : ℝ} (hr : r < ExplicitProtectedTube.radius negative) : Set E3 :=
  Subtype.val '' ((preliminary negative b) ⁻¹' uncutSet negative hr)

private theorem isOpen_chartDomain (negative b : Bool) {r : ℝ} (hr : r < ExplicitProtectedTube.radius negative) :
    IsOpen (chartDomain negative b hr) :=
  isOpen_baseDomain.isOpenEmbedding_subtypeVal.isOpenMap _
    ((isOpen_uncutSet negative hr).preimage (preliminary negative b).continuous)

private def projection (negative b : Bool) {r : ℝ} (hr : r < ExplicitProtectedTube.radius negative) :
    C(chartDomain negative b hr,baseDomain) :=
  ⟨fun x => ⟨x.val,by obtain ⟨y,_,hy⟩ := x.property; exact hy ▸ y.property⟩,
    continuous_subtype_val.subtype_mk _⟩

private theorem projection_uncut (negative b : Bool) {r : ℝ} (hr : r < ExplicitProtectedTube.radius negative)
    (y : chartDomain negative b hr) : preliminary negative b (projection negative b hr y) ∈ uncutSet negative hr := by
  obtain ⟨x,hx,hxy⟩ := y.property
  have he : projection negative b hr y = x := Subtype.ext hxy.symm
  rw [he]
  exact hx

def parameter (negative b : Bool) {r : ℝ} (hr : r < ExplicitProtectedTube.radius negative) :
    C(chartDomain negative b hr,Uncut negative hr) :=
  ⟨fun y => ⟨preliminary negative b (projection negative b hr y),projection_uncut negative b hr y⟩,
    ((preliminary negative b).continuous.comp (projection negative b hr).continuous).subtype_mk _⟩

private theorem injective_parameter (negative b : Bool) {r : ℝ} (hr : r < ExplicitProtectedTube.radius negative) :
    Function.Injective (parameter negative b hr) := by
  intro x y h
  have he := injective_preliminary negative b (congrArg Subtype.val h)
  exact Subtype.ext (congrArg (fun z : baseDomain => z.val) he)

def chartMap (sign : Fin 1 → Bool) (b : Bool) : C(chartDomain (sign 0) b (radius_protected sign),S3) :=
  (sphereParent (sign 0) (radius_protected sign) (radius_pos sign)).comp
    (parameter (sign 0) b (radius_protected sign))

private theorem injective_chartMap (sign : Fin 1 → Bool) (b : Bool) : Function.Injective (chartMap sign b) :=
  (isEmbedding_sphereParent (sign 0) (radius_protected sign) (radius_pos sign)).injective.comp
    (injective_parameter (sign 0) b (radius_protected sign))

def portChart (sign : Fin 1 → Bool) (b : Bool) (y : chartDomain (sign 0) b (radius_protected sign)) :
    OpenPartialHomeomorph S3 E3 := by
  letI : Nonempty (chartDomain (sign 0) b (radius_protected sign)) := ⟨y⟩
  exact ambientChart (isOpen_chartDomain (sign 0) b (radius_protected sign))
    (chartMap sign b) (injective_chartMap sign b)

/-- The entire old disk, rather than a selected piece, is a plane throughout
the actual ambient chart on both sides of the closed port seam. -/
theorem portChart_disk_iff (sign : Fin 1 → Bool) (b : Bool)
    (y : chartDomain (sign 0) b (radius_protected sign)) (x : S3)
    (hx : x ∈ (portChart sign b y).source) :
    x ∈ range (finiteSpanningDisk sign) ↔ portChart sign b y x 2 = 0 := by
  let _ : Nonempty (chartDomain (sign 0) b (radius_protected sign)) := ⟨y⟩
  change x ∈ (ambientChart _ _ _).source at hx
  rw [ambientChart_source] at hx
  obtain ⟨z,rfl⟩ := hx
  change _ ↔ ambientChart _ _ _ (chartMap sign b z) 2 = 0
  rw [ambientChart_apply,range_disk]
  exact (sphereParent_mem_compression_iff (sign 0) (radius_protected sign) (radius_pos sign) (radius_strip sign)
    (parameter (sign 0) b (radius_protected sign) z)).trans
      (preliminary_mem_marked_iff (sign 0) b (projection (sign 0) b (radius_protected sign) z))

def pagePoint (negative b : Bool) (x : baseAnnulus) : BoundarySpace negative :=
  boundarySeamChart negative b (x,⟨normalRadius • (seamPhase negative b x : Plane),by
    rw [mem_sphere_zero_iff_norm,norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ normalRadius),Circle.norm_coe,mul_one]⟩)

/-- Every actual page point on the full open port annulus, including both
closed port circles, has an ambient plane chart after the same compression.
The only exclusion is the whole closed tube, covered separately by cap charts. -/
theorem port_annulus_local_flat (sign : Fin 1 → Bool) (b : Bool) (x : baseAnnulus)
    (hu : pagePoint (sign 0) b x ∈ uncutSet (sign 0) (radius_protected sign)) :
    ∃ e : OpenPartialHomeomorph S3 E3,
      sphereParent (sign 0) (radius_protected sign) (radius_pos sign)
        ⟨pagePoint (sign 0) b x,hu⟩ ∈ e.source ∧
      ∀ z ∈ e.source,z ∈ range (finiteSpanningDisk sign) ↔ e z 2 = 0 := by
  let q : baseDomain := ⟨WithLp.toLp 2 ![(x : Plane).re,(x : Plane).im,0],by
    exact ⟨x.property,by norm_num⟩⟩
  have hq : preliminary (sign 0) b q = pagePoint (sign 0) b x := by
    apply congrArg (boundarySeamChart (sign 0) b)
    refine Prod.ext rfl (Subtype.ext ?_)
    change normalRadius • ((seamPhase (sign 0) b _ * Circle.exp 0 : Circle) : Plane) = _
    rw [Circle.exp_zero,mul_one]
    rfl
  let y : chartDomain (sign 0) b (radius_protected sign) :=
    ⟨q.val,⟨q,(show preliminary (sign 0) b q ∈ uncutSet (sign 0) (radius_protected sign) from hq.symm ▸ hu),rfl⟩⟩
  refine ⟨portChart sign b y,?_,portChart_disk_iff sign b y⟩
  let _ : Nonempty (chartDomain (sign 0) b (radius_protected sign)) := ⟨y⟩
  change _ ∈ (ambientChart _ _ _).source
  rw [ambientChart_source]
  refine ⟨y,?_⟩
  apply congrArg (sphereParent (sign 0) (radius_protected sign) (radius_pos sign))
  apply Subtype.ext
  exact hq

/-- A caller may use any actual marked point in the seam coordinates;
the exact phase-graph representation is proved, rather than supplied. -/
theorem seam_marked_local_flat (sign : Fin 1 → Bool) (b : Bool) (x : baseAnnulus)
    (w : sphere (0 : Plane) normalRadius)
    (hm : (boundarySeamChart (sign 0) b (x,w) : Space (sign 0)) ∈
      GeneratorSeifertSurface.markedSurfaceSet (sign 0))
    (hu : boundarySeamChart (sign 0) b (x,w) ∈ uncutSet (sign 0) (radius_protected sign)) :
    ∃ e : OpenPartialHomeomorph S3 E3,
      sphereParent (sign 0) (radius_protected sign) (radius_pos sign)
        ⟨boundarySeamChart (sign 0) b (x,w),hu⟩ ∈ e.source ∧
      ∀ z ∈ e.source,z ∈ range (finiteSpanningDisk sign) ↔ e z 2 = 0 := by
  have hw := (seam_marked_iff (sign 0) b x w).mp hm
  have he : boundarySeamChart (sign 0) b (x,w) = pagePoint (sign 0) b x :=
    congrArg (boundarySeamChart (sign 0) b) (Prod.ext rfl (Subtype.ext hw))
  have hu' : pagePoint (sign 0) b x ∈ uncutSet (sign 0) (radius_protected sign) := he ▸ hu
  obtain ⟨e,hp,hd⟩ := port_annulus_local_flat sign b x hu'
  refine ⟨e,?_,hd⟩
  have hv : (⟨boundarySeamChart (sign 0) b (x,w),hu⟩ : Uncut (sign 0) (radius_protected sign)) =
      ⟨pagePoint (sign 0) b x,hu'⟩ := Subtype.ext he
  rw [hv]
  exact hp

end Poincare4D.CassonPortAmbient
