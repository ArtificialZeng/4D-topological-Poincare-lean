import OuterBoundaryHalfPlane

/-! Immediate consumer: plane charts along the ENTIRE positive part of the
old outer annulus, including its normal-disk RIM and the outside-graph join.
The actual collar gives a literal corner-crossing map; no rounded boundary
model or product-neighborhood hypothesis is substituted. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.Round7OuterRimCharts
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open CoreFramedTubeBridge GeneratorRadiusChange GeneratorCompressionSphere GeneratorFiniteSpanningDisk
open Round7ActualUncutBoundary Round7FiniteOuterDiskRead Round7PageChartFromCoordinates
open Round7OuterBoundaryHalfPlane (baseAngle continuous_baseAngle baseAngle_surjective)

def box (a : ℝ) : Set E3 := {y | a-1<y 0 ∧ y 0<a+1 ∧
  -(1/4:ℝ)<y 1 ∧ y 1<normalRadius ∧ |y 2|<1}

private theorem isOpen_box (a : ℝ) : IsOpen (box a) := by
  have hc (i : Fin 3) : Continuous (fun y : E3=>y i) := by fun_prop
  change IsOpen ({y : E3 | a-1<y 0} ∩ ({y : E3 | y 0<a+1} ∩
    ({y : E3 | -(1/4:ℝ)<y 1} ∩ ({y : E3 | y 1<normalRadius} ∩ {y : E3 | |y 2|<1}))))
  exact (isOpen_lt continuous_const (hc 0)).inter ((isOpen_lt (hc 0) continuous_const).inter
    ((isOpen_lt continuous_const (hc 1)).inter ((isOpen_lt (hc 1) continuous_const).inter
      (isOpen_lt (hc 2).abs continuous_const))))

private def time {a : ℝ} (y : box a) : unitInterval :=
  ⟨-min (y.val 1) 0,neg_nonneg.mpr (min_le_right _ _),by
    have hh := y.property.2.2.1
    have hm : -(1:ℝ)≤min (y.val 1) 0 := le_min (by linarith) (by norm_num)
    linarith⟩

private theorem continuous_time (a : ℝ) : Continuous (time (a:=a)) := by
  apply Continuous.subtype_mk
  change Continuous (fun y : box a=>-min (y.val 1) 0)
  fun_prop

private def scale {a : ℝ} (y : box a) : ℝ := normalRadius-max (y.val 1) 0
private theorem scale_pos {a : ℝ} (y : box a) : 0<scale y := by
  exact sub_pos.mpr (max_lt y.property.2.2.2.1 (by norm_num [normalRadius]))
private theorem scale_le {a : ℝ} (y : box a) : scale y≤normalRadius := by
  dsimp [scale]
  linarith [le_max_right (y.val 1) 0]

private def basePoint {a : ℝ} (y : box a) : outsideBase :=
  (GlobalPlumbingCollar.collarOutside ((baseAngle (y.val 0),GlobalPlumbingCore.normalZero),time y)).1
private theorem continuous_basePoint (a : ℝ) : Continuous (basePoint (a:=a)) :=
  (GlobalPlumbingCollar.continuous_collarOutside.comp
    (((continuous_baseAngle.comp (by fun_prop)).prodMk continuous_const).prodMk (continuous_time a))).fst

private def outerParameter (negative : Bool) (a : ℝ) : C(box a,OuterTorus) where
  toFun y := (baseAngle (y.val 0),⟨scale y •
    ((GeneratorOutsideSurface.surfacePhase negative (basePoint y)*Circle.exp (y.val 2):Circle):Plane),by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (scale_pos y).le,Circle.norm_coe,mul_one]
      exact scale_le y⟩)
  continuous_toFun := (continuous_baseAngle.comp (by fun_prop)).prodMk
    (((show Continuous (fun y : box a=>scale y) by unfold scale; fun_prop).smul
      (continuous_subtype_val.comp (((GeneratorOutsideSurface.surfacePhase negative).continuous.comp
        (continuous_basePoint a)).mul (Circle.exp.continuous.comp (by fun_prop))))).subtype_mk _)

private theorem norm_outerParameter (negative : Bool) (a : ℝ) (y : box a) :
    ‖((outerParameter negative a y).2:Plane)‖=scale y := by
  change ‖scale y • (_:Plane)‖=_
  rw [norm_smul,Real.norm_of_nonneg (scale_pos y).le,Circle.norm_coe,mul_one]

private theorem basePoint_outer {a : ℝ} (y : box a) (ht : time y=0) :
    basePoint y=GeneratorOutsideSurface.outerBase (baseAngle (y.val 0)) := by
  apply Subtype.ext
  change GlobalPlumbingCollar.collarBase (baseAngle (y.val 0)) (time y)=_
  rw [ht]
  simp only [GlobalPlumbingCollar.collarBase,Set.Icc.coe_zero,zero_div,sub_zero,one_smul]
  rfl

def preliminary (negative : Bool) (a : ℝ) : C(box a,BoundarySpace negative) where
  toFun y := ⟨GlobalPlumbingCollar.collar negative (outerParameter negative a y,time y),by
    apply (outsideInclusion_mem_iff negative _).mpr
    intro h
    by_cases hh : y.val 1≤0
    · have hs : scale y=normalRadius := by simp [scale,max_eq_right hh]
      have he := norm_outerParameter negative a y
      rw [hs] at he
      have hl := h.2
      change ‖((outerParameter negative a y).2:Plane)‖<normalRadius at hl
      rw [he] at hl
      exact (lt_irrefl normalRadius) hl
    · have ht : time y=0 := Subtype.ext (by simp [time,min_eq_right (le_of_not_ge hh)])
      have he := GlobalPlumbingCollar.norm_collarBase (baseAngle (y.val 0)) (time y)
      rw [ht] at he
      have hl := h.1
      change ‖GlobalPlumbingCollar.collarBase (baseAngle (y.val 0)) (time y)‖<3 at hl
      rw [ht,he] at hl
      norm_num at hl⟩
  continuous_toFun := ((GlobalPlumbingCollar.isClosedEmbedding_collar negative).continuous.comp
    ((outerParameter negative a).continuous.prodMk (continuous_time a))).subtype_mk _

private theorem preliminary_uncut (negative : Bool) {r : ℝ} (hr : r<ExplicitProtectedTube.radius negative)
    (a : ℝ) (y : box a) : preliminary negative a y∈uncutSet negative hr := by
  rintro ⟨q,hq⟩
  apply ExplicitProtectedTube.tube_avoids_collar negative
    (q.1,Set.inclusion (closedBall_subset_closedBall hr.le) q.2)
  have he := congrArg (fun x : BoundarySpace negative=>(x:Space negative)) hq
  change (ExplicitProtectedTube.tube negative
    (q.1,Set.inclusion (closedBall_subset_closedBall hr.le) q.2):Space negative)=
      GlobalPlumbingCollar.collar negative (outerParameter negative a y,time y) at he
  rw [he]
  exact mem_range_self _

def parameter (negative : Bool) {r : ℝ} (hr : r<ExplicitProtectedTube.radius negative) (a : ℝ) :
    C(box a,Uncut negative hr) :=
  ⟨fun y=>⟨preliminary negative a y,preliminary_uncut negative hr a y⟩,
    (preliminary negative a).continuous.subtype_mk _⟩

private theorem height_eq {a : ℝ} (y : box a) : y.val 1=normalRadius-scale y-(time y:ℝ) := by
  have he := min_add_max (y.val 1) (0:ℝ)
  dsimp [scale,time]
  linarith

private theorem injective_preliminary (negative : Bool) (a : ℝ) : Function.Injective (preliminary negative a) := by
  intro x y h
  have he := (GlobalPlumbingCollar.isClosedEmbedding_collar negative).injective (congrArg Subtype.val h)
  have ht : time x=time y := congrArg Prod.snd he
  have hn := congrArg (fun p : OuterTorus×unitInterval=>‖(p.1.2:Plane)‖) he
  change ‖((outerParameter negative a x).2:Plane)‖=‖((outerParameter negative a y).2:Plane)‖ at hn
  rw [norm_outerParameter,norm_outerParameter] at hn
  have hh : x.val 1=y.val 1 := by rw [height_eq x,height_eq y,hn,ht]
  have hz := congrArg (fun p : OuterTorus×unitInterval=>(p.1.1:Plane)) he
  change (3:ℝ) • (Circle.exp (x.val 0):Plane)=3 • (Circle.exp (y.val 0):Plane) at hz
  have ha : x.val 0=y.val 0 := Circle.exp_injOn_Icc (a:=a-1) (b:=a+1) (by linarith [Real.two_le_pi])
    ⟨x.property.1.le,x.property.2.1.le⟩ ⟨y.property.1.le,y.property.2.1.le⟩
      (Subtype.ext ((smul_right_injective Plane (by norm_num : (3:ℝ)≠0)) hz))
  have hb : basePoint x=basePoint y := by
    apply congrArg (fun p : OuterTorus×unitInterval=>(GlobalPlumbingCollar.collarOutside p).1)
    exact Prod.ext (Prod.ext (congrArg baseAngle ha) rfl) ht
  have hw := congrArg (fun p : OuterTorus×unitInterval=>(p.1.2:Plane)) he
  change scale x • ((GeneratorOutsideSurface.surfacePhase negative (basePoint x)*Circle.exp (x.val 2):Circle):Plane)=
    scale y • ((GeneratorOutsideSurface.surfacePhase negative (basePoint y)*Circle.exp (y.val 2):Circle):Plane) at hw
  rw [hn,hb] at hw
  have hc : GeneratorOutsideSurface.surfacePhase negative (basePoint y)*Circle.exp (x.val 2)=
      GeneratorOutsideSurface.surfacePhase negative (basePoint y)*Circle.exp (y.val 2) :=
    Subtype.ext ((smul_right_injective Plane (scale_pos y).ne') hw)
  have hv : x.val 2=y.val 2 := Circle.exp_injOn_Icc (a:=(-1:ℝ)) (b:=1) (by linarith [Real.two_le_pi])
    (abs_le.mp x.property.2.2.2.2.le) (abs_le.mp y.property.2.2.2.2.le) (mul_left_cancel hc)
  apply Subtype.ext
  ext i
  fin_cases i
  · exact ha
  · exact hh
  · exact hv

private theorem detect_phase {A B v : ℝ} (hA : 0≤A) (hB : 0<B) (hv : |v|<1) (c : Circle)
    (he : A • (c:Plane)=B • ((c*Circle.exp v:Circle):Plane)) : v=0 := by
  have hn := congrArg norm he
  simp only [norm_smul,Real.norm_of_nonneg hA,Real.norm_of_nonneg hB.le,Circle.norm_coe,mul_one] at hn
  rw [hn] at he
  have hc : c=c*Circle.exp v := Subtype.ext ((smul_right_injective Plane hB.ne') he)
  have hex : Circle.exp v=1 := mul_eq_left.mp hc.symm
  exact Circle.exp_injOn_Icc (a:=(-1:ℝ)) (b:=1) (by linarith [Real.two_le_pi])
    (abs_le.mp hv.le) (by constructor <;> norm_num) (hex.trans Circle.exp_zero.symm)

private theorem preliminary_mem_marked_iff (negative : Bool) (a : ℝ) (y : box a) :
    (preliminary negative a y:Space negative)∈GeneratorSeifertSurface.markedSurfaceSet negative ↔ y.val 2=0 := by
  constructor
  · rintro (h|⟨q,hq⟩)
    · change scale y • ((GeneratorOutsideSurface.surfacePhase negative (basePoint y)*Circle.exp (y.val 2):Circle):Plane)=
        normalRadius • (GeneratorOutsideSurface.surfacePhase negative (basePoint y):Plane) at h
      exact detect_phase (by norm_num [normalRadius]) (scale_pos y) y.property.2.2.2.2 _ h.symm
    · have he := (isClosedEmbedding_outsideInclusion negative).injective hq
      have hbase := congrArg (fun p : Outside=>(p.1:Plane)) he
      change (q.1:Plane)=GlobalPlumbingCollar.collarBase (baseAngle (y.val 0)) (time y) at hbase
      have hb : GeneratorOutsideSurface.outerBase q.1=basePoint y := Subtype.ext hbase
      have hw := congrArg (fun p : Outside=>(p.2:Plane)) he
      change (q.2:ℝ) • (normalRadius • (GeneratorOutsideSurface.surfacePhase negative (GeneratorOutsideSurface.outerBase q.1):Plane))=
        scale y • ((GeneratorOutsideSurface.surfacePhase negative (basePoint y)*Circle.exp (y.val 2):Circle):Plane) at hw
      rw [hb,smul_smul] at hw
      exact detect_phase (mul_nonneg q.2.property.1 (by norm_num [normalRadius])) (scale_pos y) y.property.2.2.2.2 _ hw
  · intro hv
    by_cases hh : y.val 1≤0
    · left
      change scale y • ((GeneratorOutsideSurface.surfacePhase negative (basePoint y)*Circle.exp (y.val 2):Circle):Plane)=_
      rw [hv,Circle.exp_zero,mul_one,show scale y=normalRadius by simp [scale,max_eq_right hh]]
      rfl
    · have ht : time y=0 := Subtype.ext (by simp [time,min_eq_right (le_of_not_ge hh)])
      have he : (preliminary negative a y:Space negative)=outerMark negative (outerParameter negative a y) := by
        change GlobalPlumbingCollar.collar negative (outerParameter negative a y,time y)=_
        rw [ht,GlobalPlumbingCollar.collar_zero]
      rw [he,outerMark_mem_marked_iff]
      let t : unitInterval := ⟨scale y/normalRadius,div_nonneg (scale_pos y).le (by norm_num [normalRadius]),
        (div_le_one (by norm_num : (0:ℝ)<normalRadius)).mpr (scale_le y)⟩
      refine ⟨t,?_⟩
      change scale y • ((GeneratorOutsideSurface.surfacePhase negative (basePoint y)*Circle.exp (y.val 2):Circle):Plane)=
        (scale y/normalRadius) • (normalRadius • (GeneratorOutsideSurface.surfacePhase negative (GeneratorOutsideSurface.outerBase (baseAngle (y.val 0))):Plane))
      rw [hv,Circle.exp_zero,mul_one,basePoint_outer y ht,smul_smul,div_mul_cancel₀ _ (by norm_num [normalRadius] : normalRadius≠0)]

def chartMap (sign : Fin 1→Bool) (a : ℝ) : C(box a,S3) :=
  (sphereParent (sign 0) (radius_protected sign) (radius_pos sign)).comp (parameter (sign 0) (radius_protected sign) a)

private theorem injective_chartMap (sign : Fin 1→Bool) (a : ℝ) : Function.Injective (chartMap sign a) := by
  intro x y h
  apply injective_preliminary (sign 0) a
  exact congrArg Subtype.val ((isEmbedding_sphereParent (sign 0) (radius_protected sign) (radius_pos sign)).injective h)

private def center (a : ℝ) : box a := ⟨WithLp.toLp 2 ![a,0,0],by
  change a-1<a ∧ a<a+1 ∧ -(1/4:ℝ)<0 ∧ (0:ℝ)<normalRadius ∧ |(0:ℝ)|<1
  norm_num [normalRadius]⟩

def rimChart (sign : Fin 1→Bool) (a : ℝ) : OpenPartialHomeomorph S3 E3 := by
  letI : Nonempty (box a) := ⟨center a⟩
  exact ambientChart (isOpen_box a) (chartMap sign a) (injective_chartMap sign a)

/-- Exact whole-disk plane equation across the original closed normal RIM. -/
theorem rimChart_disk_iff (sign : Fin 1→Bool) (a : ℝ) (x : S3) (hx : x∈(rimChart sign a).source) :
    x∈range (finiteSpanningDisk sign) ↔ rimChart sign a x 2=0 := by
  let _ : Nonempty (box a) := ⟨center a⟩
  change x∈(ambientChart _ _ _).source at hx
  rw [ambientChart_source] at hx
  obtain ⟨y,rfl⟩ := hx
  change _ ↔ ambientChart _ _ _ (chartMap sign a y) 2=0
  rw [ambientChart_apply,range_disk]
  exact (sphereParent_mem_compression_iff (sign 0) (radius_protected sign) (radius_pos sign) (radius_strip sign)
    (parameter (sign 0) (radius_protected sign) a y)).trans (preliminary_mem_marked_iff (sign 0) a y)

/-! Immediate consumer: every point of the ORIGINAL complete outer annulus,
including t=1 at the closed normal rim and t=0 at the actual disk boundary. -/
private def annulusCoordinates (a : ℝ) (t : unitInterval) (ht : 0<(t:ℝ)) : box a :=
  ⟨WithLp.toLp 2 ![a,normalRadius*(1-(t:ℝ)),0],by
    change a-1<a ∧ a<a+1 ∧ -(1/4:ℝ)<normalRadius*(1-(t:ℝ)) ∧
      normalRadius*(1-(t:ℝ))<normalRadius ∧ |(0:ℝ)|<1
    have hn : 0≤normalRadius*(1-(t:ℝ)) := mul_nonneg
      (by norm_num [normalRadius]) (sub_nonneg.mpr t.property.2)
    refine ⟨by linarith,by linarith,lt_of_lt_of_le (by norm_num : -(1/4:ℝ)<0) hn,?_,by norm_num⟩
    have hr : (0:ℝ)<normalRadius := by norm_num
    nlinarith⟩

private theorem annulusCoordinates_time (a : ℝ) (t : unitInterval) (ht : 0<(t:ℝ)) :
    time (annulusCoordinates a t ht)=0 := by
  apply Subtype.ext
  change -min (normalRadius*(1-(t:ℝ))) 0=0
  rw [min_eq_right (mul_nonneg (by norm_num [normalRadius]) (sub_nonneg.mpr t.property.2))]
  ring

private theorem preliminary_annulus (negative : Bool) (a : ℝ) (t : unitInterval) (ht : 0<(t:ℝ)) :
    preliminary negative a (annulusCoordinates a t ht)=GeneratorSeifertSurface.outerAnnulus negative (baseAngle a,t) := by
  let y := annulusCoordinates a t ht
  have htime : time y=0 := annulusCoordinates_time a t ht
  have hscale : scale y=(t:ℝ)*normalRadius := by
    change normalRadius-max (normalRadius*(1-(t:ℝ))) 0=(t:ℝ)*normalRadius
    rw [max_eq_left (mul_nonneg (by norm_num [normalRadius]) (sub_nonneg.mpr t.property.2))]
    ring
  apply Subtype.ext
  change GlobalPlumbingCollar.collar negative (outerParameter negative a y,time y)=_
  rw [htime,GlobalPlumbingCollar.collar_zero]
  apply congrArg (outerMark negative)
  refine Prod.ext ?_ ?_
  · rfl
  · apply Subtype.ext
    change scale y • ((GeneratorOutsideSurface.surfacePhase negative (basePoint y)*Circle.exp 0:Circle):Plane)=
      (t:ℝ) • (normalRadius • (GeneratorOutsideSurface.surfacePhase negative (GeneratorOutsideSurface.outerBase (baseAngle a)):Plane))
    rw [Circle.exp_zero,mul_one,basePoint_outer y htime,hscale,smul_smul]
    rfl

/-- The already constructed old annulus point in the already constructed
old spanning disk's S3. It is not a newly named model annulus. -/
def oldOuterPoint (sign : Fin 1→Bool) (p : GeneratorCompressionOuterPieces.OuterSource) : S3 :=
  finiteSphereCompression sign (GeneratorCompressionOuterPieces.outerMap (sign 0)
    (radius_pos sign) (radius_protected sign) (radius_strip sign) p)

private theorem chartMap_annulus (sign : Fin 1→Bool) (a : ℝ) (t : unitInterval) (ht : 0<(t:ℝ)) :
    chartMap sign a (annulusCoordinates a t ht)=oldOuterPoint sign (baseAngle a,t) := by
  apply Subtype.ext
  change (GeneratorCompressionSphere.cancellationBall (sign 0) _ _
    (adjunctionLower (i:=handleAttach (radius sign)) (restrictedTube (sign 0) (radius_protected sign))
      (preliminary (sign 0) a (annulusCoordinates a t ht):Space (sign 0))):StandardKirbyReference.E4)=
    (GeneratorCompressionSphere.cancellationBall (sign 0) _ _
      (adjunctionLower (i:=handleAttach (radius sign)) (restrictedTube (sign 0) (radius_protected sign))
        (GeneratorSeifertSurface.outerAnnulus (sign 0) (baseAngle a,t):Space (sign 0))):StandardKirbyReference.E4)
  rw [preliminary_annulus]

private theorem oldOuterPoint_zero (sign : Fin 1→Bool) (z : GeneratorOutsideSurface.OuterCircle) :
    oldOuterPoint sign (z,0)=finiteOuter sign (z,GlobalPlumbingCore.normalZero) := by
  apply Subtype.ext
  change (GeneratorCompressionSphere.cancellationBall (sign 0) _ _
    (adjunctionLower (i:=handleAttach (radius sign)) (restrictedTube (sign 0) (radius_protected sign))
      (GeneratorSeifertSurface.outerAnnulus (sign 0) (z,0):Space (sign 0))):StandardKirbyReference.E4)=_
  rw [GeneratorSeifertSurface.outerAnnulus_zero]
  rfl

/-- Plane charts cover EVERY positive annulus parameter, including its
WHOLE t=1 rim where the outside graph joins it. -/
theorem every_positive_outer_annulus_flat (sign : Fin 1→Bool) (p : GeneratorCompressionOuterPieces.OuterSource)
    (ht : 0<(p.2:ℝ)) :
    ∃e : OpenPartialHomeomorph S3 E3,oldOuterPoint sign p∈e.source ∧
      ∀x∈e.source,x∈range (finiteSpanningDisk sign) ↔ e x 2=0 := by
  obtain ⟨a,ha⟩ := baseAngle_surjective p.1
  have he : p=(baseAngle a,p.2) := Prod.ext ha.symm rfl
  rw [he]
  refine ⟨rimChart sign a,?_,rimChart_disk_iff sign a⟩
  let _ : Nonempty (box a) := ⟨center a⟩
  change _∈(ambientChart _ _ _).source
  rw [ambientChart_source]
  exact ⟨annulusCoordinates a p.2 ht,chartMap_annulus sign a p.2 ht⟩

/-- Complete old outer-annulus coverage. The actual outer boundary t=0
has a half-plane equation; every t>0 point has a plane equation. The
normal rim t=1 and both sides of its actual corner are included. -/
theorem every_outer_annulus_flat (sign : Fin 1→Bool) (p : GeneratorCompressionOuterPieces.OuterSource) :
    ∃e : OpenPartialHomeomorph S3 E3,oldOuterPoint sign p∈e.source ∧
      ∀x∈e.source,x∈range (finiteSpanningDisk sign) ↔
        e x 2=0 ∧ (if p.2=0 then 0≤e x 1 else True) := by
  by_cases ht : p.2=0
  · obtain ⟨e,he,hflat⟩ := Round7OuterBoundaryHalfPlane.every_outer_center_half_flat sign p.1
    refine ⟨e,?_,?_⟩
    · have hp : p=(p.1,0) := Prod.ext rfl ht
      rw [hp,oldOuterPoint_zero]
      exact he
    · intro x hx
      simpa only [ht,↓reduceIte] using hflat x hx
  · have hpos : 0<(p.2:ℝ) := lt_of_le_of_ne p.2.property.1 (fun h=>ht (Subtype.ext h.symm))
    obtain ⟨e,he,hflat⟩ := every_positive_outer_annulus_flat sign p hpos
    refine ⟨e,he,?_⟩
    intro x hx
    simpa only [ht,↓reduceIte,and_true] using hflat x hx

end Poincare4D.Round7OuterRimCharts
