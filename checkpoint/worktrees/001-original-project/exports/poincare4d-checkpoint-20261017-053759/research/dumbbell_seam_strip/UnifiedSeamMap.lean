import Poincare4D.CutSeamUnionMembership
import Poincare4D.CompactCoreTube

/-! One literal seam map, independent of a selected endpoint chart center.
The entire original closed attaching disk has one genuine open embedded
neighborhood, obtained from actual local inverses and compact injectivity. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.DumbbellSeamStrip
open Set Metric Topology
open GlobalSelfPlumbing ActualParentKirbyBridge

abbrev Spatial := CutSeamSpatialChart.Spatial
abbrev S3 := CocoreSphereChart.S3
abbrev Disk (negative : Bool) := CutGeneratorLift.NormalDisk negative

def source : Set Spatial :=
  (fun p => BoundaryPeriodicOutside.gamma p.1.1 p.1.2) ⁻¹' CutSeamRadialCoordinates.source

theorem isOpen_source : IsOpen source :=
  CutSeamRadialCoordinates.isOpen_source.preimage
    (BoundaryPeriodicOutside.continuous_gamma.comp continuous_fst)

def radialCoordinates (p : source) : CutSeamRadialCoordinates.Target :=
  CutSeamRadialCoordinates.homeomorph ⟨BoundaryPeriodicOutside.gamma p.1.1.1 p.1.1.2,p.property⟩

theorem continuous_radialCoordinates : Continuous radialCoordinates :=
  CutSeamRadialCoordinates.homeomorph.continuous.comp
    ((BoundaryPeriodicOutside.continuous_gamma.comp
      (continuous_fst.comp continuous_subtype_val)).subtype_mk _)

def map (negative b : Bool) : C(source,S3) where
  toFun p := CocoreSphereChart.chart negative b
    ((radialCoordinates p).1,
      (normalRadius / ((radialCoordinates p).2:ℝ)) •
        (Circle.exp (Real.pi/2+CutSeamSpatialChart.phaseShift negative b p.1.1+p.1.2):Plane))
  continuous_toFun := by
    apply (CocoreSphereChart.isOpenEmbedding_chart negative b).continuous.comp
    apply Continuous.prodMk
    · exact continuous_fst.comp continuous_radialCoordinates
    · have hr : Continuous (fun p : source => normalRadius / ((radialCoordinates p).2:ℝ)) :=
        continuous_const.div
          (continuous_subtype_val.comp (continuous_snd.comp continuous_radialCoordinates))
          (fun p => (lt_trans (by norm_num : (0:ℝ)<portRadius)
            (radialCoordinates p).2.property).ne')
      have he : Continuous (fun p : source =>
          (Circle.exp (Real.pi/2+CutSeamSpatialChart.phaseShift negative b p.1.1+p.1.2):Plane)) := by
        unfold CutSeamSpatialChart.phaseShift BoundaryPeriodicOutside.smoothstep
        fun_prop
      exact hr.smul he

def inclusion (negative b : Bool) (u v : ℝ) :
    CutSeamSpatialChart.source negative b u v → source :=
  fun p => ⟨p.val,p.property.1.2⟩

theorem isOpenEmbedding_inclusion (negative b : Bool) (u v : ℝ) :
    IsOpenEmbedding (inclusion negative b u v) :=
  .of_comp _ isOpen_source.isOpenEmbedding_subtypeVal
    (CutSeamSpatialChart.isOpen_source negative b u v).isOpenEmbedding_subtypeVal

theorem map_inclusion (negative b : Bool) (u v : ℝ)
    (p : CutSeamSpatialChart.source negative b u v) :
    map negative b (inclusion negative b u v p) =
      CutSeamSpatialChart.chartMap negative b u v p := by
  rw [CutSeamSpatialChart.chartMap_formula]
  rfl

def middle (w : Plane) : source :=
  ⟨((1/2,w.re),w.im),CutSeamSpatialChart.gamma_midpoint_mem_radialSource w.re⟩

theorem continuous_middle : Continuous middle := by
  apply Continuous.subtype_mk
  fun_prop

theorem map_middle (negative b : Bool) (w : Disk negative) :
    map negative b (middle w) = CutParentCocore.sphereCocore negative b (tubeCutDisk negative w) := by
  exact (map_inclusion negative b (w:Plane).re (w:Plane).im
    ⟨((1/2,(w:Plane).re),(w:Plane).im),
      CutSeamSpatialChart.center_mem_source negative b (w:Plane).re (w:Plane).im⟩).trans
      (CutSeamSpatialChart.chartMap_center_tubeCutDisk negative b w)

/-- The original local maps are restrictions of this same global formula. -/
def localInclusion (negative b : Bool) (w : Disk negative) :
    CutSeamUnionChart.localizedSource negative b w → source :=
  inclusion negative b (w:Plane).re (w:Plane).im ∘ Subtype.val

theorem isOpenEmbedding_localInclusion (negative b : Bool) (w : Disk negative) :
    IsOpenEmbedding (localInclusion negative b w) :=
  (isOpenEmbedding_inclusion negative b (w:Plane).re (w:Plane).im).comp
    (CutSeamUnionChart.isOpen_localizedSource negative b w).isOpenEmbedding_subtypeVal

theorem map_localInclusion (negative b : Bool) (w : Disk negative)
    (p : CutSeamUnionChart.localizedSource negative b w) :
    map negative b (localInclusion negative b w p) = CutSeamUnionChart.localMap negative b w p :=
  map_inclusion negative b (w:Plane).re (w:Plane).im p.val

def neighborhood (negative b : Bool) : Set source :=
  ⋃ w : Disk negative, range (localInclusion negative b w)

theorem isOpen_neighborhood (negative b : Bool) : IsOpen (neighborhood negative b) :=
  isOpen_iUnion (fun w => (isOpenEmbedding_localInclusion negative b w).isOpen_range)

theorem middle_mem_neighborhood (negative b : Bool) (w : Disk negative) :
    middle w ∈ neighborhood negative b :=
  mem_iUnion.mpr ⟨w,CutSeamUnionChart.center negative b w,rfl⟩

theorem map_mem_ball_iff (negative b : Bool) (p : source)
    (hp : p ∈ neighborhood negative b) :
    map negative b p ∈ range (CutDumbbell.sphereBall negative) ↔
      (1/2:ℝ) ≤ p.1.1.1 ∨ ‖CutSeamUnionChart.normalParameter p.val‖ ≤
        ExplicitPeriodicTube.radius negative := by
  obtain ⟨w,q,rfl⟩ := mem_iUnion.mp hp
  rw [map_localInclusion]
  exact CutSeamUnionChart.localMap_mem_sphereBall_iff negative b w q

/-- Every point of the entire localized source really has an open inverse;
this is obtained from the already proved actual charts. -/
theorem neighborhood_subset_inverseLocus (negative b : Bool) :
    neighborhood negative b ⊆ CompactCoreTube.inverseLocus (map negative b) := by
  intro p hp
  obtain ⟨w,q,rfl⟩ := mem_iUnion.mp hp
  let i := localInclusion negative b w
  let hi := isOpenEmbedding_localInclusion negative b w
  let H := hi.isEmbedding.toHomeomorph
  refine ⟨range i,hi.isOpen_range.mem_nhds (mem_range_self q),?_⟩
  have he : (range i).domRestrict (map negative b) =
      CutSeamUnionChart.localMap negative b w ∘ H.symm := by
    funext x
    have hx : i (H.symm x) = (x:source) :=
      congrArg Subtype.val (H.apply_symm_apply x)
    change map negative b (x:source) = _
    rw [←hx,map_localInclusion]
    rfl
  rw [he]
  exact (CutSeamUnionChart.isOpenEmbedding_localMap negative b w).comp H.symm.isOpenEmbedding

def diskCore (negative : Bool) : Set source :=
  middle '' closedBall (0:Plane) (ExplicitPeriodicTube.radius negative)

theorem isCompact_diskCore (negative : Bool) : IsCompact (diskCore negative) :=
  (isCompact_closedBall (0:Plane) _).image continuous_middle

theorem diskCore_subset_neighborhood (negative b : Bool) :
    diskCore negative ⊆ neighborhood negative b := by
  rintro p ⟨w,hw,rfl⟩
  exact middle_mem_neighborhood negative b ⟨w,hw⟩

theorem injOn_diskCore (negative b : Bool) : InjOn (map negative b) (diskCore negative) := by
  rintro p ⟨w,hw,rfl⟩ q ⟨v,hv,rfl⟩ he
  have h := he
  rw [map_middle negative b ⟨w,hw⟩,map_middle negative b ⟨v,hv⟩] at h
  have hvw := (isClosedEmbedding_tubeCutDisk negative).injective
    ((CutParentCocore.isClosedEmbedding_sphereCocore negative b).injective h)
  exact congrArg middle (congrArg Subtype.val hvw)

/-- The full original closed disk, not only one transverse center, has a
single actual open embedded neighborhood with the whole union predicate. -/
theorem exists_disk_neighborhood (negative b : Bool) :
    ∃ U : Set source, IsOpen U ∧ diskCore negative ⊆ U ∧
      IsOpenEmbedding (U.domRestrict (map negative b)) ∧
      ∀ p ∈ U, map negative b p ∈ range (CutDumbbell.sphereBall negative) ↔
        (1/2:ℝ) ≤ p.1.1.1 ∨ ‖CutSeamUnionChart.normalParameter p.val‖ ≤
          ExplicitPeriodicTube.radius negative := by
  have hl := neighborhood_subset_inverseLocus negative b
  obtain ⟨U,hU,hKU,hUinj⟩ := (injOn_diskCore negative b).exists_isOpen_superset
    (isCompact_diskCore negative) (fun _ _ => (map negative b).continuous.continuousAt) (by
      intro p hp
      obtain ⟨V,hV,he⟩ := hl (diskCore_subset_neighborhood negative b hp)
      exact ⟨V,hV,Set.injOn_iff_injective.mpr he.injective⟩)
  refine ⟨U ∩ neighborhood negative b,hU.inter (isOpen_neighborhood negative b),
    fun p hp => ⟨hKU hp,diskCore_subset_neighborhood negative b hp⟩,?_,?_⟩
  · exact CompactCoreTube.isOpenEmbedding_of_injOn (map negative b)
      (hU.inter (isOpen_neighborhood negative b)) (fun _ hp => hl hp.2)
      (hUinj.mono inter_subset_left)
  · intro p hp
    exact map_mem_ball_iff negative b p hp.2

end Poincare4D.DumbbellSeamStrip
