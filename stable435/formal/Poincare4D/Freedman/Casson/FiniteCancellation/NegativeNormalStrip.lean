import Poincare4D.Freedman.Casson.FiniteCancellation.FiniteCompressionProduct
import Poincare4D.Freedman.Casson.FiniteCancellation.ExpandedDisk

/-! The same transverse parameter continues through the negative outer
annulus, so the original disk edge can lie inside the enlarged base. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Poincare4D.CassonNormalProduct
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open CoreFramedTubeBridge GeneratorRadiusChange GeneratorCompression GeneratorSeifertSurface
open GeneratorCompressionSphere GeneratorFiniteSpanningDisk GeneratorWholeCompressionDisk
open GeneratorOutsideSurface Round7FiniteOuterDiskRead Round7PageChartFromCoordinates CassonDiskExtension

private theorem negative_time_abs (p : NegativeSource) : |-(p.2:ℝ)/8|<1 := by
  rw [abs_lt]
  constructor <;> linarith [p.2.property.1,p.2.property.2]
private theorem outerTime_abs (a : OuterTime) : |(a:ℝ)|<1 := by
  rw [abs_lt]
  constructor <;> linarith [a.property.1,a.property.2]

theorem outerMobius_norm_lt_one {t a : ℝ} (ht : |t|<1) (ha : |a|<1) :
    ‖outerMobius t a‖<1 := by
  have ht2 : t^2<1 := by nlinarith [abs_lt.mp ht]
  have ha2 : a^2<1 := by nlinarith [abs_lt.mp ha]
  have hd : 0<1+a^2*t^2 := by positivity
  have hn : Complex.normSq (outerMobius t a)<1 := by
    rw [normSq_outerMobius,div_lt_one hd]
    nlinarith [mul_pos (sub_pos.mpr ht2) (sub_pos.mpr ha2)]
  rw [Complex.normSq_eq_norm_sq] at hn
  nlinarith [norm_nonneg (outerMobius t a)]

def negativeStripNormal (negative : Bool) (a : OuterTime) (p : NegativeSource) :
    closedBall (0:Plane) normalRadius :=
  ⟨normalRadius • (outerMobius (-(p.2:ℝ)/8) (a:ℝ)*(surfacePhase negative (outerBase p.1):Plane)),by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤normalRadius),
      norm_mul,Circle.norm_coe,mul_one]
    exact (mul_lt_of_lt_one_right (by norm_num : (0:ℝ)<normalRadius)
      (outerMobius_norm_lt_one (negative_time_abs p) (outerTime_abs a))).le⟩

private theorem continuous_negativeStripNormal (negative : Bool) :
    Continuous (fun p : OuterTime×NegativeSource=>negativeStripNormal negative p.1 p.2) := by
  have hb : Continuous outerBase :=
    (continuous_outerMarkOutside.comp (continuous_id.prodMk continuous_const)).fst
  have hm : Continuous (fun p : OuterTime×NegativeSource=>outerMobius (-(p.2.2:ℝ)/8) (p.1:ℝ)) :=
    continuous_outerMobius.comp
      (((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).neg.div_const 8).prodMk
        (continuous_subtype_val.comp continuous_fst))
  exact ((hm.mul ((continuous_subtype_val.comp (surfacePhase negative).continuous).comp
    (hb.comp (continuous_fst.comp continuous_snd)))).const_smul normalRadius).subtype_mk _

def negativeNormalStrip (sign : Fin 1→Bool) :
    C(ProductTime (radius sign)×NegativeSource,S3) := by
  let j : ProductTime (radius sign)×NegativeSource → OuterTime×NegativeSource :=
    fun p=>(p.1.val,p.2)
  have hj : Continuous j := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hc : Continuous (fun p : ProductTime (radius sign)×NegativeSource=>negativeStripNormal (sign 0) p.1.val p.2) :=
    Continuous.comp (f:=j) (continuous_negativeStripNormal (sign 0)) hj
  exact (finiteOuter sign).comp
    ⟨fun p=>(p.2.1,negativeStripNormal (sign 0) p.1.val p.2),
      (continuous_fst.comp continuous_snd).prodMk hc⟩

theorem negativeStripNormal_norm_lt (negative : Bool) (a : OuterTime) (p : NegativeSource) :
    ‖(negativeStripNormal negative a p:Plane)‖<normalRadius := by
  rw [negativeStripNormal,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤normalRadius),
    norm_mul,Circle.norm_coe,mul_one]
  exact mul_lt_of_lt_one_right (by norm_num : (0:ℝ)<normalRadius)
    (outerMobius_norm_lt_one (negative_time_abs p) (outerTime_abs a))

theorem injective_negativeNormalStrip (sign : Fin 1→Bool) : Function.Injective (negativeNormalStrip sign) := by
  intro p q he
  have h:=(isEmbedding_finiteOuter sign).injective he
  have hz : p.2.1=q.2.1 := congrArg (fun p : OuterTorus=>p.1) h
  have hn:=congrArg (fun p : OuterTorus=>(p.2:Plane)) h
  change normalRadius • (outerMobius (-(p.2.2:ℝ)/8) (p.1.val:ℝ)*_)=
    normalRadius • (outerMobius (-(q.2.2:ℝ)/8) (q.1.val:ℝ)*_) at hn
  rw [←hz] at hn
  have hp : (surfacePhase (sign 0) (outerBase p.2.1):Plane)≠0 :=
    norm_ne_zero_iff.mp (by rw [Circle.norm_coe]; norm_num)
  have hm:=mul_right_cancel₀ hp ((smul_right_injective Plane
    (by norm_num [normalRadius] : normalRadius≠0)) hn)
  have ht:=outerMobius_injective (outerTime_abs p.1.val) (outerTime_abs q.1.val) hm
  have htime : p.1=q.1 := Subtype.ext (Subtype.ext ht.2)
  have hrad : p.2.2=q.2.2 := Subtype.ext (by linarith [ht.1])
  exact Prod.ext htime (Prod.ext hz hrad)

/-- Any rotated page reaching the whole retained marking has boundary
normal norm, even though the page action parameter can be nonzero. -/
theorem action_page_outer_norm (negative : Bool) (v : ℝ) (y : BoundarySpace negative)
    (hy : (y:Space negative)∈surfaceSet negative) (p : OuterTorus)
    (he : boundaryAction negative (v,y)=Round7ActualUncutBoundary.outerBoundary negative p) :
    ‖(p.2:Plane)‖=normalRadius := by
  have hi:=congrArg (fun z=>parentAction negative (-v,z))
    (congrArg (fun z : BoundarySpace negative=>(z:Space negative)) he)
  change parentAction negative (-v,parentAction negative (v,y.val))=_ at hi
  rw [parentAction_add,neg_add_cancel,parentAction_zero] at hi
  have hm : parentAction negative (-v,(Round7ActualUncutBoundary.outerBoundary negative p:Space negative))∈surfaceSet negative := hi ▸ hy
  have hphase : (Circle.exp (-v):Plane)*(p.2:Plane)=normalRadius • (surfacePhase negative (outerBase p.1):Plane) := hm
  have hn:=congrArg norm hphase
  simpa only [norm_mul,Circle.norm_coe,one_mul,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ)≤normalRadius),mul_one] using hn

end Poincare4D.CassonNormalProduct
