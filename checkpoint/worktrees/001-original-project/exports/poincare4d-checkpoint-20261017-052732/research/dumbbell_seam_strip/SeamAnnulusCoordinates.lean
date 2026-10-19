import UnifiedSeamMap
import Poincare4D.CutSeamCornerFlat
import Poincare4D.OpenCoordinateComparison

/-! A single circle-valued corner chart on the entire original joining
circle. Its transverse translation has exactly the same height on both
branches, and its ambient realization is the actual unified seam map. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.DumbbellSeamStrip
open Set Metric Topology
open GlobalSelfPlumbing ActualParentKirbyBridge BoundaryPhaseCoordinates

abbrev CornerSource (δ : ℝ) := (ℝ × Iio δ) × Phase
abbrev Flat := (ℝ × ℝ) × Phase

def radialFull (δ : ℝ) (p : Iio δ × Phase) : Plane :=
  (δ-(p.1:ℝ)) • (p.2:Plane)

theorem isOpenEmbedding_radialFull (δ : ℝ) : IsOpenEmbedding (radialFull δ) :=
  isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
    ((homeomorphUnitSphereProd Plane).symm.isOpenEmbedding.comp
      (((Homeomorph.refl Phase).isOpenEmbedding.prodMap
        (CutSeamCornerFlat.deficitRadius δ).isOpenEmbedding).comp
          (Homeomorph.prodComm (Iio δ) Phase).isOpenEmbedding))

theorem norm_radialFull (δ : ℝ) (p : Iio δ × Phase) :
    ‖radialFull δ p‖ = δ-(p.1:ℝ) := by
  rw [radialFull,norm_smul,Real.norm_of_nonneg (sub_pos.mpr p.1.property).le,
    mem_sphere_zero_iff_norm.mp p.2.property,mul_one]

def parameterMap (δ : ℝ) : CornerSource δ → Spatial :=
  CutSeamCornerFlat.splitComplex ∘
    Prod.map CutSeamCornerFlat.longitudinal (radialFull δ) ∘
      Homeomorph.prodAssoc ℝ (Iio δ) Phase

theorem isOpenEmbedding_parameterMap (δ : ℝ) : IsOpenEmbedding (parameterMap δ) :=
  CutSeamCornerFlat.splitComplex.isOpenEmbedding.comp
    ((CutSeamCornerFlat.longitudinal.isOpenEmbedding.prodMap
      (isOpenEmbedding_radialFull δ)).comp
        (Homeomorph.prodAssoc ℝ (Iio δ) Phase).isOpenEmbedding)

def flatMap (δ : ℝ) (p : CornerSource δ) : Flat :=
  (CutSeamCornerFlat.flatten (p.1.1,(p.1.2:ℝ)),p.2)

theorem isOpenEmbedding_flatMap (δ : ℝ) : IsOpenEmbedding (flatMap δ) :=
  (CutSeamCornerFlat.flatten.isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap isOpen_Iio.isOpenEmbedding_subtypeVal)).prodMap
      IsOpenEmbedding.id

theorem flatMap_nonneg_iff (δ : ℝ) (p : CornerSource δ) :
    0 ≤ (flatMap δ p).1.2 ↔
      (1/2:ℝ) ≤ (parameterMap δ p).1.1 ∨
        ‖CutSeamUnionChart.normalParameter (parameterMap δ p)‖ ≤ δ := by
  change 0 ≤ (CutSeamCornerFlat.flatten (p.1.1,(p.1.2:ℝ))).2 ↔
    (1/2:ℝ) ≤ 1/2-2*p.1.1 ∨
      ‖CutSeamUnionChart.normalParameter
        (((1/2:ℝ)-2*p.1.1,(radialFull δ (p.1.2,p.2)).re),
          (radialFull δ (p.1.2,p.2)).im)‖ ≤ δ
  have hn : CutSeamUnionChart.normalParameter
      (((1/2:ℝ)-2*p.1.1,(radialFull δ (p.1.2,p.2)).re),
        (radialFull δ (p.1.2,p.2)).im) = radialFull δ (p.1.2,p.2) := by
    apply Complex.ext <;> simp [CutSeamUnionChart.normalParameter]
  rw [CutSeamCornerFlat.flatten_nonneg_iff,hn,norm_radialFull]
  constructor <;> rintro (h|h)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

def cornerCenter (δ : ℝ) (hδ : 0 < δ) (ζ : Phase) : CornerSource δ :=
  ((0,⟨0,hδ⟩),ζ)

theorem flatMap_center (δ : ℝ) (hδ : 0 < δ) (ζ : Phase) :
    flatMap δ (cornerCenter δ hδ ζ) = ((0,0),ζ) := by
  change (CutSeamCornerFlat.flatten (0,0),ζ) = _
  rw [CutSeamCornerFlat.flatten_apply]
  norm_num

theorem parameterMap_center (δ : ℝ) (hδ : 0 < δ) (ζ : Phase) :
    parameterMap δ (cornerCenter δ hδ ζ) = (middle (δ • (ζ:Plane))).val := by
  change CutSeamCornerFlat.splitComplex
    (CutSeamCornerFlat.longitudinal 0,radialFull δ (⟨0,hδ⟩,ζ)) = _
  simp only [radialFull,sub_zero]
  simp [CutSeamCornerFlat.splitComplex,CutSeamCornerFlat.longitudinal,middle]

/-- Exact compatibility of one transverse time for both corner branches.
This is an equality of actual coordinates, not an assumed collar overlap. -/
theorem flatten_translate (a κ h : ℝ) :
    CutSeamCornerFlat.flatten (a-h,κ+h) =
      ((CutSeamCornerFlat.flatten (a,κ)).1,
        (CutSeamCornerFlat.flatten (a,κ)).2+h) := by
  simp only [CutSeamCornerFlat.flatten_apply]
  apply Prod.ext
  · ring
  · have hn : -(a-h) = -a+h := by ring
    rw [hn,← max_add_add_right]

private def positiveDiskPoint (negative : Bool) : Disk negative :=
  ⟨0,mem_closedBall_zero_iff.mpr (by simpa using (ExplicitPeriodicTube.radius_pos negative).le)⟩

/-- One actual ambient chart contains the entire original closed end disk,
and recognizes the whole joining union on its entire source. -/
theorem exists_disk_chart (negative b : Bool) :
    ∃ e : OpenPartialHomeomorph Spatial S3,
      (∀ w : Disk negative, (middle w).val ∈ e.source ∧
        e (middle w).val = CutParentCocore.sphereCocore negative b (tubeCutDisk negative w)) ∧
      (∀ p ∈ e.source, e p ∈ range (CutDumbbell.sphereBall negative) ↔
        (1/2:ℝ) ≤ p.1.1 ∨ ‖CutSeamUnionChart.normalParameter p‖ ≤
          ExplicitPeriodicTube.radius negative) ∧
      (∀ p ∈ e.source, ∃ hp : p ∈ source, e p = map negative b ⟨p,hp⟩) := by
  obtain ⟨U,hU,hKU,hUmap,hUnion⟩ := exists_disk_neighborhood negative b
  let i : U → Spatial := fun p => p.val.val
  have hi : IsOpenEmbedding i :=
    isOpen_source.isOpenEmbedding_subtypeVal.comp hU.isOpenEmbedding_subtypeVal
  let f : U → S3 := U.domRestrict (map negative b)
  let : Nonempty U := ⟨⟨middle (positiveDiskPoint negative),
    hKU ⟨0,(positiveDiskPoint negative).property,rfl⟩⟩⟩
  let e := OpenCoordinateComparison.comparison i f hi hUmap
  refine ⟨e,?_,?_,?_⟩
  · intro w
    let q : U := ⟨middle w,hKU ⟨w,w.property,rfl⟩⟩
    refine ⟨OpenCoordinateComparison.comparison_mem_source i f hi hUmap q,?_⟩
    exact (OpenCoordinateComparison.comparison_apply i f hi hUmap q).trans (map_middle negative b w)
  · intro p hp
    rw [OpenCoordinateComparison.comparison_source] at hp
    obtain ⟨q,rfl⟩ := hp
    rw [OpenCoordinateComparison.comparison_apply]
    exact hUnion q.val q.property
  · intro p hp
    rw [OpenCoordinateComparison.comparison_source] at hp
    obtain ⟨q,rfl⟩ := hp
    exact ⟨q.val.property,OpenCoordinateComparison.comparison_apply i f hi hUmap q⟩

/-- A genuine single annular chart contains the complete joining circle,
including every original transverse phase. Its second flat coordinate is
the common signed transverse height for the two actual pieces. -/
theorem exists_annular_chart (negative b : Bool) :
    ∃ e : OpenPartialHomeomorph Flat S3,
      (∀ ζ : Phase, ((0,0),ζ) ∈ e.source ∧
        e ((0,0),ζ) = CutParentCocore.sphereCocore negative b
          (tubeCutDisk negative ⟨ExplicitPeriodicTube.radius negative • (ζ:Plane),by
            rw [mem_closedBall_zero_iff,norm_smul,
              Real.norm_of_nonneg (ExplicitPeriodicTube.radius_pos negative).le,
              mem_sphere_zero_iff_norm.mp ζ.property,mul_one]⟩)) ∧
      (∀ p ∈ e.source, e p ∈ range (CutDumbbell.sphereBall negative) ↔ 0 ≤ p.1.2) ∧
      (∀ q : CornerSource (ExplicitPeriodicTube.radius negative), flatMap _ q ∈ e.source →
        ∃ hp : parameterMap _ q ∈ source,
          e (flatMap _ q) = map negative b ⟨parameterMap _ q,hp⟩) := by
  let δ := ExplicitPeriodicTube.radius negative
  have hδ : 0 < δ := ExplicitPeriodicTube.radius_pos negative
  let : Nonempty (CornerSource δ) := ⟨cornerCenter δ hδ ⟨1,by simp⟩⟩
  let k := OpenCoordinateComparison.comparison (flatMap δ) (parameterMap δ)
    (isOpenEmbedding_flatMap δ) (isOpenEmbedding_parameterMap δ)
  obtain ⟨e,heCenter,heUnion,heFormula⟩ := exists_disk_chart negative b
  refine ⟨k.trans e,?_,?_,?_⟩
  · intro ζ
    let w : Disk negative := ⟨δ • (ζ:Plane),by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg hδ.le,
        mem_sphere_zero_iff_norm.mp ζ.property,mul_one]⟩
    have hk : ((0,0),ζ) ∈ k.source := by
      rw [← flatMap_center δ hδ ζ]
      exact OpenCoordinateComparison.comparison_mem_source _ _ _ _ _
    have hv : k ((0,0),ζ) = (middle w).val := by
      rw [← flatMap_center δ hδ ζ,OpenCoordinateComparison.comparison_apply,
        parameterMap_center]
    have hs : ((0,0),ζ) ∈ (k.trans e).source := by
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨hk,?_⟩
      change k ((0,0),ζ) ∈ e.source
      rw [hv]
      exact (heCenter w).1
    refine ⟨hs,?_⟩
    change e (k ((0,0),ζ)) = _
    rw [hv]
    exact (heCenter w).2
  · intro p hp
    rw [OpenPartialHomeomorph.trans_source] at hp
    have hk : p ∈ range (flatMap δ) := by
      simpa only [k,OpenCoordinateComparison.comparison_source] using hp.1
    obtain ⟨q,rfl⟩ := hk
    have hv : k (flatMap δ q) = parameterMap δ q :=
      OpenCoordinateComparison.comparison_apply _ _ _ _ q
    change e (k (flatMap δ q)) ∈ _ ↔ _
    rw [hv]
    exact (heUnion _ (hv ▸ hp.2)).trans (flatMap_nonneg_iff δ q).symm
  · intro q hq
    rw [OpenPartialHomeomorph.trans_source] at hq
    have hv : k (flatMap δ q) = parameterMap δ q :=
      OpenCoordinateComparison.comparison_apply _ _ _ _ q
    have hq' : k (flatMap δ q) ∈ e.source := hq.2
    obtain ⟨hp,he⟩ := heFormula _ (hv ▸ hq')
    refine ⟨hp,?_⟩
    change e (k (flatMap δ q)) = _
    rw [hv]
    exact he

end Poincare4D.DumbbellSeamStrip
