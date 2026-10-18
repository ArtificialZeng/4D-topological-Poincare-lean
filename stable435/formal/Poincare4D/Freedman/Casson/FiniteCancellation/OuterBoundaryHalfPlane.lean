import Poincare4D.Freedman.Casson.FiniteCancellation.PageChartFromCoordinates
import Poincare4D.Freedman.Casson.FiniteCancellation.FiniteOuterDiskRead

/-! Immediate consumer: half-plane charts at EVERY original outer boundary
point of the OLD finite spanning disk. The actual signed normal strip moves
the center and includes its negative real continuation in the ambient S3. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.Round7OuterBoundaryHalfPlane
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CoreFramedTubeBridge GeneratorRadiusChange GeneratorCompressionSphere GeneratorFiniteSpanningDisk
open Round7FiniteOuterDiskRead Round7PageChartFromCoordinates

def baseAngle (a : ℝ) : sphere (0:Plane) 3 :=
  ⟨(3:ℝ) • (Circle.exp a:Plane),mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Circle.norm_coe,mul_one]
    norm_num)⟩

theorem continuous_baseAngle : Continuous baseAngle := by
  exact ((continuous_subtype_val.comp Circle.exp.continuous).const_smul (3:ℝ)).subtype_mk _

private def pagePhase (negative : Bool) (a : ℝ) : Circle :=
  GeneratorOutsideSurface.surfacePhase negative (GeneratorOutsideSurface.outerBase (baseAngle a))

private theorem continuous_pagePhase (negative : Bool) : Continuous (pagePhase negative) := by
  have hb : Continuous GeneratorOutsideSurface.outerBase :=
    (continuous_outerMarkOutside.comp (continuous_id.prodMk continuous_const)).fst
  exact (GeneratorOutsideSurface.surfacePhase negative).continuous.comp (hb.comp continuous_baseAngle)

def box (a : ℝ) : Set E3 := {y | a-1<y 0 ∧ y 0<a+1 ∧
  |y 1|<normalRadius/4 ∧ |y 2|<normalRadius/4}

private theorem isOpen_box (a : ℝ) : IsOpen (box a) := by
  have hc (i : Fin 3) : Continuous (fun y : E3=>y i) := by fun_prop
  change IsOpen ({y : E3 | a-1<y 0} ∩ ({y : E3 | y 0<a+1} ∩
    ({y : E3 | |y 1|<normalRadius/4} ∩ {y : E3 | |y 2|<normalRadius/4})))
  exact (isOpen_lt continuous_const (hc 0)).inter
    ((isOpen_lt (hc 0) continuous_const).inter
      ((isOpen_lt (hc 1).abs continuous_const).inter (isOpen_lt (hc 2).abs continuous_const)))

private def center (a : ℝ) : box a :=
  ⟨WithLp.toLp 2 ![a,0,0],by
    change a-1<a ∧ a<a+1 ∧ |(0:ℝ)|<normalRadius/4 ∧ |(0:ℝ)|<normalRadius/4
    norm_num [normalRadius]⟩

private theorem normal_bound (a : ℝ) (y : box a) : ‖(⟨y.val 1,y.val 2⟩:Plane)‖<normalRadius := by
  have he : (⟨y.val 1,y.val 2⟩:Plane)=(y.val 1:Plane)+Complex.I*(y.val 2:Plane) := by
    apply Complex.ext <;> simp
  rw [he]
  have hb := norm_add_le (y.val 1:Plane) (Complex.I*(y.val 2:Plane))
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at hb
  have h1 := y.property.2.2.1
  have h2 := y.property.2.2.2
  norm_num [normalRadius] at *
  linarith

/-- A genuine moving normal strip, with negative real ambient continuation.
At v=0 and u>=0 it is precisely the original outer radial annulus. -/
def outerParameter (negative : Bool) (a : ℝ) : C(box a,OuterTorus) where
  toFun y := (baseAngle (y.val 0),⟨(⟨y.val 1,y.val 2⟩:Plane)*(pagePhase negative (y.val 0):Plane),by
    apply mem_closedBall_zero_iff.mpr
    rw [norm_mul,Circle.norm_coe,mul_one]
    exact (normal_bound a y).le⟩)
  continuous_toFun := by
    have hz : Continuous (fun y : box a=>baseAngle (y.val 0)) := continuous_baseAngle.comp (by fun_prop)
    have hn : Continuous (fun y : box a=>(⟨y.val 1,y.val 2⟩:Plane)) := by
      have h : Continuous (fun y : box a=>(y.val 1:Plane)+Complex.I*(y.val 2:Plane)) := by fun_prop
      convert h using 1
      funext y
      apply Complex.ext <;> simp
    exact hz.prodMk ((hn.mul (continuous_subtype_val.comp
      ((continuous_pagePhase negative).comp (by fun_prop)))).subtype_mk _)

private theorem injective_outerParameter (negative : Bool) (a : ℝ) :
    Function.Injective (outerParameter negative a) := by
  intro x y h
  have hz := congrArg (fun p : OuterTorus=>(p.1:Plane)) h
  change (3:ℝ) • (Circle.exp (x.val 0):Plane)=3 • (Circle.exp (y.val 0):Plane) at hz
  have hex : Circle.exp (x.val 0)=Circle.exp (y.val 0) := Subtype.ext
    ((smul_right_injective Plane (by norm_num : (3:ℝ)≠0)) hz)
  have ha : x.val 0=y.val 0 := Circle.exp_injOn_Icc (a:=a-1) (b:=a+1)
    (by linarith [Real.two_le_pi]) ⟨x.property.1.le,x.property.2.1.le⟩
      ⟨y.property.1.le,y.property.2.1.le⟩ hex
  have hw := congrArg (fun p : OuterTorus=>(p.2:Plane)) h
  change (⟨x.val 1,x.val 2⟩:Plane)*(pagePhase negative (x.val 0):Plane)=
    (⟨y.val 1,y.val 2⟩:Plane)*(pagePhase negative (y.val 0):Plane) at hw
  rw [ha] at hw
  have hc := mul_right_cancel₀ (Circle.coe_ne_zero (pagePhase negative (y.val 0))) hw
  apply Subtype.ext
  ext i
  fin_cases i
  · exact ha
  · exact congrArg Complex.re hc
  · exact congrArg Complex.im hc

private theorem outerParameter_page_iff (sign : Fin 1→Bool) (a : ℝ) (y : box a) :
    (∃t : unitInterval,((outerParameter (sign 0) a y).2:Plane)=(t:ℝ) •
      (normalRadius • (GeneratorOutsideSurface.surfacePhase (sign 0)
        (GeneratorOutsideSurface.outerBase (outerParameter (sign 0) a y).1):Plane))) ↔
      y.val 2=0 ∧ 0≤y.val 1 := by
  constructor
  · rintro ⟨t,ht⟩
    change (⟨y.val 1,y.val 2⟩:Plane)*(pagePhase (sign 0) (y.val 0):Plane)=
      (t:ℝ) • (normalRadius • (pagePhase (sign 0) (y.val 0):Plane)) at ht
    rw [smul_smul,Complex.real_smul] at ht
    have he := mul_right_cancel₀ (Circle.coe_ne_zero (pagePhase (sign 0) (y.val 0))) ht
    have hi := congrArg Complex.im he
    have hr := congrArg Complex.re he
    simp only [Complex.ofReal_im,Complex.ofReal_re] at hi hr
    exact ⟨hi,by rw [hr]; exact mul_nonneg t.property.1 (by norm_num [normalRadius])⟩
  · rintro ⟨hv,hu⟩
    have hp : (0:ℝ)<normalRadius := by norm_num
    have hub : y.val 1≤normalRadius := by
      have h := y.property.2.2.1
      have he := le_abs_self (y.val 1)
      norm_num [normalRadius] at *
      linarith
    let t : unitInterval := ⟨y.val 1/normalRadius,div_nonneg hu hp.le,(div_le_one hp).mpr hub⟩
    refine ⟨t,?_⟩
    change (⟨y.val 1,y.val 2⟩:Plane)*(pagePhase (sign 0) (y.val 0):Plane)=
      (y.val 1/normalRadius) • (normalRadius • (pagePhase (sign 0) (y.val 0):Plane))
    rw [smul_smul,div_mul_cancel₀ _ hp.ne',Complex.real_smul]
    congr 1
    apply Complex.ext <;> simp [hv]

def chartMap (sign : Fin 1→Bool) (a : ℝ) : C(box a,S3) :=
  (finiteOuter sign).comp (outerParameter (sign 0) a)

private theorem injective_chartMap (sign : Fin 1→Bool) (a : ℝ) : Function.Injective (chartMap sign a) :=
  (isEmbedding_finiteOuter sign).injective.comp (injective_outerParameter (sign 0) a)

/-- Actual ambient chart through the original outer boundary; the normal
center moves transversely rather than being fixed by all phase leaves. -/
def outerChart (sign : Fin 1→Bool) (a : ℝ) : OpenPartialHomeomorph S3 E3 := by
  letI : Nonempty (box a) := ⟨center a⟩
  exact ambientChart (isOpen_box a) (chartMap sign a) (injective_chartMap sign a)

theorem outerChart_source (sign : Fin 1→Bool) (a : ℝ) :
    (outerChart sign a).source=range (chartMap sign a) := by
  let _ : Nonempty (box a) := ⟨center a⟩
  exact ambientChart_source (isOpen_box a) (chartMap sign a) (injective_chartMap sign a)

theorem outerChart_chartMap (sign : Fin 1→Bool) (a : ℝ) (y : box a) :
    outerChart sign a (chartMap sign a y)=y.val := by
  let _ : Nonempty (box a) := ⟨center a⟩
  exact ambientChart_apply (isOpen_box a) (chartMap sign a) (injective_chartMap sign a) y

/-- Exact membership in the ENTIRE old disk in an OPEN ambient chart,
including the half-plane boundary u=0. -/
theorem outerChart_disk_iff (sign : Fin 1→Bool) (a : ℝ) (x : S3)
    (hx : x∈(outerChart sign a).source) :
    x∈range (finiteSpanningDisk sign) ↔ outerChart sign a x 2=0 ∧ 0≤outerChart sign a x 1 := by
  rw [outerChart_source] at hx
  obtain ⟨y,rfl⟩ := hx
  rw [outerChart_chartMap]
  exact (finiteOuter_mem_disk_iff sign (outerParameter (sign 0) a y)).trans (outerParameter_page_iff sign a y)

theorem baseAngle_surjective : Function.Surjective baseAngle := by
  intro z
  let c : Circle := ⟨(1/3:ℝ) • (z:Plane),mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,mem_sphere_zero_iff_norm.mp z.property]
    norm_num)⟩
  refine ⟨Complex.arg (c:Plane),?_⟩
  have he : (Circle.exp (Complex.arg (c:Plane)):Plane)=(c:Plane) := by
    simpa only [Circle.coe_exp,Circle.norm_coe,Complex.ofReal_one,one_mul] using
      (Complex.norm_mul_exp_arg_mul_I (c:Plane))
  apply Subtype.ext
  change (3:ℝ) • (Circle.exp (Complex.arg (c:Plane)):Plane)=(z:Plane)
  rw [he]
  change (3:ℝ) • ((1/3:ℝ) • (z:Plane))=(z:Plane)
  rw [smul_smul]
  norm_num

/-- Every actual original outer CENTER point is in one of the proved
half-plane charts, with the exact whole-disk equation there. -/
theorem every_outer_center_half_flat (sign : Fin 1→Bool) (z : sphere (0:Plane) 3) :
    ∃e : OpenPartialHomeomorph S3 E3,
      finiteOuter sign (z,GlobalPlumbingCore.normalZero)∈e.source ∧
      ∀x∈e.source,x∈range (finiteSpanningDisk sign) ↔ e x 2=0 ∧ 0≤e x 1 := by
  obtain ⟨a,rfl⟩ := baseAngle_surjective z
  refine ⟨outerChart sign a,?_,outerChart_disk_iff sign a⟩
  rw [outerChart_source]
  refine ⟨center a,?_⟩
  apply congrArg (finiteOuter sign)
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (⟨(0:ℝ),0⟩:Plane)*(pagePhase (sign 0) a:Plane)=0
    apply Complex.ext <;> simp

/-- Half-plane charts at EVERY original radius-eight boundary parameter
of the OLD disk in the SAME original finite Filled coordinates. -/
theorem every_original_boundary_half_flat (sign : Fin 1→Bool)
    (z : sphere (0:Plane) (FiniteKinkPorts.outerRadius 1)) :
    ∃e : OpenPartialHomeomorph S3 E3,
      finiteSpanningDisk sign (finiteCircleParameter z)∈e.source ∧
      ∀x∈e.source,x∈range (finiteSpanningDisk sign) ↔ e x 2=0 ∧ 0≤e x 1 := by
  obtain ⟨e,he,hflat⟩ := every_outer_center_half_flat sign
    (FiniteSingleCancellation.outerCoordinates (z,GlobalPlumbingCore.normalZero)).1
  refine ⟨e,?_,hflat⟩
  have hv : finiteSpanningDisk sign (finiteCircleParameter z)=
      finiteOuter sign (FiniteSingleCancellation.outerCoordinates (z,GlobalPlumbingCore.normalZero)) := by
    apply Subtype.ext
    rw [finiteSpanningDisk_originalOuterCircle,finiteOuter_original_mark]
  rw [hv]
  exact he

end Poincare4D.Round7OuterBoundaryHalfPlane
