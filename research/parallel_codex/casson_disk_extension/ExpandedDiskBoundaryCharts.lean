import ExpandedDisk

/-! Exact FULL closed-torus read of the enlarged disk and genuine ambient
charts at its old seam and its new outer boundary. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CassonDiskExtension
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CoreFramedTubeBridge GeneratorRadiusChange GeneratorFiniteSpanningDisk
open Round7FiniteOuterDiskRead Round7PageChartFromCoordinates Round7OuterBoundaryHalfPlane

/-- Exact entire enlarged-disk intersection with the ENTIRE original
retained closed solid torus, including every closed normal edge. -/
theorem finiteOuter_mem_expandedDisk_iff (sign : Fin 1→Bool) (p : OuterTorus) :
    finiteOuter sign p∈range (expandedDisk sign) ↔
      ∃ s : Icc (-1/8:ℝ) 1, (p.2:Plane)=(s:ℝ) •
        (normalRadius • (GeneratorOutsideSurface.surfacePhase (sign 0)
          (GeneratorOutsideSurface.outerBase p.1):Plane)) := by
  rw [range_expandedDisk,mem_union]
  constructor
  · rintro (ho|⟨q,hq⟩)
    · obtain ⟨t,ht⟩ := (finiteOuter_mem_disk_iff sign p).mp ho
      exact ⟨⟨t,by linarith [t.property.1],t.property.2⟩,ht⟩
    · have he := (isEmbedding_finiteOuter sign).injective hq
      change (q.1,negativeNormal (sign 0) q)=p at he
      have hz : q.1=p.1 := congrArg (fun a : OuterTorus => a.1) he
      have hw : (negativeNormal (sign 0) q:Plane)=(p.2:Plane) :=
        congrArg (fun a : OuterTorus => (a.2:Plane)) he
      refine ⟨⟨-(q.2:ℝ)/8,by constructor <;> linarith [q.2.property.1,q.2.property.2]⟩,?_⟩
      rw [←hw]
      change (-(q.2:ℝ)*depth) • (GeneratorOutsideSurface.surfacePhase (sign 0)
        (GeneratorOutsideSurface.outerBase q.1):Plane)=_
      rw [hz,smul_smul]
      congr 1
      dsimp [depth]
      ring
  · rintro ⟨s,hs⟩
    by_cases hnonneg : 0≤(s:ℝ)
    · exact Or.inl ((finiteOuter_mem_disk_iff sign p).mpr ⟨⟨s,hnonneg,s.property.2⟩,hs⟩)
    · let t : unitInterval := ⟨-8*(s:ℝ),by constructor <;> linarith [s.property.1,lt_of_not_ge hnonneg]⟩
      refine Or.inr ⟨(p.1,t),?_⟩
      apply congrArg (finiteOuter sign)
      change (p.1,negativeNormal (sign 0) (p.1,t))=p
      refine Prod.ext rfl (Subtype.ext ?_)
      rw [hs]
      change (-(-8*(s:ℝ))*depth) • (_:Plane)=(s:ℝ) • (normalRadius • (_:Plane))
      rw [smul_smul]
      congr 1
      dsimp [depth]
      ring

private theorem outerParameter_expanded_iff (sign : Fin 1→Bool) (a : ℝ) (y : box a) :
    (∃s : Icc (-1/8:ℝ) 1,((outerParameter (sign 0) a y).2:Plane)=(s:ℝ) •
      (normalRadius • (GeneratorOutsideSurface.surfacePhase (sign 0)
        (GeneratorOutsideSurface.outerBase (outerParameter (sign 0) a y).1):Plane))) ↔
      y.val 2=0 ∧ -depth≤y.val 1 := by
  constructor
  · rintro ⟨s,hs⟩
    change (⟨y.val 1,y.val 2⟩:Plane)*(_ : Plane)=(s:ℝ) • (normalRadius • (_:Plane)) at hs
    rw [smul_smul,Complex.real_smul] at hs
    have he := mul_right_cancel₀ (Circle.coe_ne_zero (GeneratorOutsideSurface.surfacePhase (sign 0)
      (GeneratorOutsideSurface.outerBase (baseAngle (y.val 0))))) hs
    have h1 := congrArg Complex.re he
    have h2 := congrArg Complex.im he
    simp only [Complex.ofReal_re,Complex.ofReal_im] at h1 h2
    refine ⟨h2,?_⟩
    have hlo := s.property.1
    norm_num [depth,normalRadius] at h1 ⊢
    linarith
  · rintro ⟨hv,hu⟩
    have hp : 0<normalRadius := by norm_num [normalRadius]
    let s : Icc (-1/8:ℝ) 1 := ⟨y.val 1/normalRadius,by
      have hbox := y.property.2.2.1
      have hle := le_abs_self (y.val 1)
      constructor <;> norm_num [depth,normalRadius] at * <;> linarith⟩
    refine ⟨s,?_⟩
    change (⟨y.val 1,y.val 2⟩:Plane)*(_ : Plane)=
      (y.val 1/normalRadius) • (normalRadius • (_:Plane))
    rw [smul_smul,div_mul_cancel₀ _ hp.ne',Complex.real_smul]
    congr 1
    apply Complex.ext <;> simp [hv]

/-- Whole-source equation in the actual original outer chart. -/
theorem outerChart_expandedDisk_iff (sign : Fin 1→Bool) (a : ℝ) (x : S3)
    (hx : x∈(outerChart sign a).source) :
    x∈range (expandedDisk sign) ↔ outerChart sign a x 2=0 ∧ -depth≤outerChart sign a x 1 := by
  rw [outerChart_source] at hx
  obtain ⟨y,rfl⟩ := hx
  rw [outerChart_chartMap]
  exact (finiteOuter_mem_expandedDisk_iff sign (outerParameter (sign 0) a y)).trans
    (outerParameter_expanded_iff sign a y)

def annulusChartCoordinates (a : ℝ) (t : unitInterval) : box a :=
  ⟨WithLp.toLp 2 ![a,-(t:ℝ)*depth,0],by
    change a-1<a ∧ a<a+1 ∧ |-(t:ℝ)*depth|<normalRadius/4 ∧ |(0:ℝ)|<normalRadius/4
    have ht := t.property.1
    have ht1 := t.property.2
    rw [abs_mul,abs_neg,abs_of_nonneg ht,abs_of_pos depth_pos]
    norm_num [depth,normalRadius] at *
    linarith⟩

private theorem chartMap_annulus (sign : Fin 1→Bool) (a : ℝ) (t : unitInterval) :
    chartMap sign a (annulusChartCoordinates a t)=negativeAnnulus sign (baseAngle a,t) := by
  apply congrArg (finiteOuter sign)
  change (baseAngle a,_)=(baseAngle a,_)
  apply Prod.ext rfl
  apply Subtype.ext
  change (⟨-(t:ℝ)*depth,0⟩:Plane)*(_ : Plane)=(-(t:ℝ)*depth) • (_:Plane)
  rw [Complex.real_smul]
  congr 1

private theorem annulus_in_outerChart (sign : Fin 1→Bool) (a : ℝ) (t : unitInterval) :
    negativeAnnulus sign (baseAngle a,t)∈(outerChart sign a).source := by
  rw [←chartMap_annulus,outerChart_source]
  exact mem_range_self (annulusChartCoordinates a t)

private theorem outerChart_annulus (sign : Fin 1→Bool) (a : ℝ) (t : unitInterval) :
    outerChart sign a (negativeAnnulus sign (baseAngle a,t))=(annulusChartCoordinates a t).val := by
  rw [←chartMap_annulus,outerChart_chartMap]

/-- At EVERY old seam point, a genuine restricted ambient chart sees the
ENTIRE enlarged disk as a plane. The original D2 boundary became internal. -/
theorem old_seam_plane_chart (sign : Fin 1→Bool) (z : GeneratorOutsideSurface.OuterCircle) :
    ∃e : OpenPartialHomeomorph S3 E3,negativeAnnulus sign (z,0)∈e.source ∧
      ∀x∈e.source,x∈range (expandedDisk sign) ↔ e x 2=0 := by
  obtain ⟨a,rfl⟩ := baseAngle_surjective z
  let e := outerChart sign a
  let U : Set S3 := e.source ∩ e ⁻¹' {y : E3 | -depth<y 1}
  have hU : IsOpen U := e.isOpen_inter_preimage (isOpen_lt continuous_const (by fun_prop))
  let e' := e.restrOpen U hU
  refine ⟨e',?_,?_⟩
  · change _∈e.source∩U
    have hx := annulus_in_outerChart sign a 0
    refine ⟨hx,hx,?_⟩
    change -depth<outerChart sign a (negativeAnnulus sign (baseAngle a,0)) 1
    rw [outerChart_annulus]
    simpa [annulusChartCoordinates] using neg_lt_zero.mpr depth_pos
  · intro x hx
    change x∈e.source∩U at hx
    have hf := outerChart_expandedDisk_iff sign a x hx.1
    change (x∈range (expandedDisk sign) ↔ e x 2=0)
    exact hf.trans ⟨And.left,fun h => ⟨h,hx.2.2.le⟩⟩

/-- The new outer edge has an ACTUAL half-plane chart, with its normal
boundary coordinate zero, and the complete enlarged-disk membership test. -/
theorem new_boundary_halfplane_chart (sign : Fin 1→Bool) (z : GeneratorOutsideSurface.OuterCircle) :
    ∃e : OpenPartialHomeomorph S3 E3,negativeAnnulus sign (z,1)∈e.source ∧
      e (negativeAnnulus sign (z,1)) 1=0 ∧
      ∀x∈e.source,x∈range (expandedDisk sign) ↔ e x 2=0 ∧ 0≤e x 1 := by
  obtain ⟨a,rfl⟩ := baseAngle_surjective z
  let v : E3 := WithLp.toLp 2 ![0,depth,0]
  let e := (outerChart sign a).trans (Homeomorph.addRight v).toOpenPartialHomeomorph
  refine ⟨e,?_,?_,?_⟩
  · exact ⟨annulus_in_outerChart sign a 1,mem_univ _⟩
  · change (outerChart sign a (negativeAnnulus sign (baseAngle a,1))+v) 1=0
    rw [outerChart_annulus]
    simp [annulusChartCoordinates,v]
  · intro x hx
    have hf := outerChart_expandedDisk_iff sign a x hx.1
    change (x∈range (expandedDisk sign) ↔ (outerChart sign a x+v) 2=0 ∧ 0≤(outerChart sign a x+v) 1)
    have h0 : v 2=0 := rfl
    have h1 : v 1=depth := rfl
    change (x∈range (expandedDisk sign) ↔ outerChart sign a x 2+v 2=0 ∧ 0≤outerChart sign a x 1+v 1)
    rw [h0,h1,add_zero]
    exact hf.trans ⟨fun h => ⟨h.1,by linarith [h.2]⟩,fun h => ⟨h.1,by linarith [h.2]⟩⟩

end Poincare4D.CassonDiskExtension
