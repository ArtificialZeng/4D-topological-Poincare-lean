import Poincare4D.CutSeamTubeComparison
import Poincare4D.CutSeamRadialSide
import Poincare4D.CutSeamLocalization

/-! Actual open source and ambient localization for the complete cut-tube
seam. All three original real parameters vary in this open set. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutSeamUnionChart
open Set Metric Topology unitInterval
open GlobalSelfPlumbing BoundaryPeriodicOutside

abbrev Spatial := CutSeamSpatialChart.Spatial
abbrev Disk (negative : Bool) := CutGeneratorLift.NormalDisk negative
abbrev Q (negative b : Bool) (w₀ : Disk negative) :=
  CutSeamSpatialChart.source negative b (w₀:Plane).re (w₀:Plane).im

def normalParameter (p : Spatial) : Plane := (p.1.2:Plane)+Complex.I*(p.2:Plane)

def goodDomain (negative b : Bool) (w₀ : Disk negative) : Set Spatial :=
  CutSeamSpatialChart.source negative b (w₀:Plane).re (w₀:Plane).im ∩
    {p | p.1.1 ∈ Ioo (0:ℝ) 1 ∧
      |(gamma p.1.1 p.1.2).im| < 3*(1-(gamma p.1.1 p.1.2).re)}

theorem isOpen_goodDomain (negative b : Bool) (w₀ : Disk negative) :
    IsOpen (goodDomain negative b w₀) := by
  have hγ : Continuous (fun p : Spatial => gamma p.1.1 p.1.2) :=
    continuous_gamma.comp continuous_fst
  exact (CutSeamSpatialChart.isOpen_source negative b (w₀:Plane).re (w₀:Plane).im).inter
    ((isOpen_Ioo.preimage (by fun_prop : Continuous (fun p : Spatial => p.1.1))).inter
      (isOpen_lt (Complex.continuous_im.comp hγ).abs
        (continuous_const.mul (continuous_const.sub (Complex.continuous_re.comp hγ)))))

theorem center_mem_goodDomain (negative b : Bool) (w₀ : Disk negative) :
    ((1/2,(w₀:Plane).re),(w₀:Plane).im) ∈ goodDomain negative b w₀ := by
  refine ⟨CutSeamSpatialChart.center_mem_source negative b (w₀:Plane).re (w₀:Plane).im,
    ⟨by constructor <;> norm_num,?_⟩⟩
  change |(gamma (1/2) (w₀:Plane).re).im| < 3*(1-(gamma (1/2) (w₀:Plane).re).re)
  rw [CutFacePlanarChart.gamma_midpoint]
  simpa using CutSeamTubeComparison.height_abs_lt_three negative w₀

theorem goodDomain_radial {negative b : Bool} {w₀ : Disk negative} {p : Spatial}
    (hp : p ∈ goodDomain negative b w₀) :
    gamma p.1.1 p.1.2 ∈ CutSeamRadialCoordinates.source := hp.1.1.2

theorem goodDomain_slope_lt {negative b : Bool} {w₀ : Disk negative} {p : Spatial}
    (hp : p ∈ goodDomain negative b w₀) :
    |CutSeamRadialCoordinates.slope (gamma p.1.1 p.1.2)| < 3 := by
  have ha : 0 < 1-(gamma p.1.1 p.1.2).re := sub_pos.mpr (goodDomain_radial hp).1
  change |(gamma p.1.1 p.1.2).im / (1-(gamma p.1.1 p.1.2).re)| < 3
  rw [abs_div,abs_of_pos ha,div_lt_iff₀ ha]
  exact hp.2.2

theorem endParameter_involutive (b : Bool) (t : I) :
    CutTubeSeamRead.endParameter b (CutTubeSeamRead.endParameter b t) = t := by
  cases b
  · rfl
  · apply Subtype.ext
    change 1-(1-(t:ℝ)) = (t:ℝ)
    ring

def tubeCoordinates (negative b : Bool) (p : CutDumbbell.Cylinder negative) : Spatial :=
  CutSeamTubeComparison.endCoordinates (CutTubeSeamRead.endParameter b p.1)
    (p.2:Plane).re (p.2:Plane).im

theorem continuous_tubeCoordinates (negative b : Bool) : Continuous (tubeCoordinates negative b) := by
  cases b
  · change Continuous (fun p : CutDumbbell.Cylinder negative =>
      ((1/2-2*(p.1:ℝ),(p.2:Plane).re),(p.2:Plane).im))
    fun_prop
  · change Continuous (fun p : CutDumbbell.Cylinder negative =>
      ((1/2-2*(1-(p.1:ℝ)),(p.2:Plane).re),(p.2:Plane).im))
    fun_prop

theorem normalParameter_tubeCoordinates (negative b : Bool) (p : CutDumbbell.Cylinder negative) :
    normalParameter (tubeCoordinates negative b p) = (p.2:Plane) := by
  apply Complex.ext <;> simp [normalParameter,tubeCoordinates,CutSeamTubeComparison.endCoordinates]

theorem endCoordinates_reconstruct (p : Spatial) :
    CutSeamTubeComparison.endCoordinates ((1/2-p.1.1)/2)
      (normalParameter p).re (normalParameter p).im = p := by
  ext <;> simp [normalParameter,CutSeamTubeComparison.endCoordinates]
  ring

def tubeDomain (negative b : Bool) (w₀ : Disk negative) : Set (CutDumbbell.Cylinder negative) :=
  tubeCoordinates negative b ⁻¹' goodDomain negative b w₀

theorem isOpen_tubeDomain (negative b : Bool) (w₀ : Disk negative) :
    IsOpen (tubeDomain negative b w₀) :=
  (isOpen_goodDomain negative b w₀).preimage (continuous_tubeCoordinates negative b)

theorem endpoint_mem_tubeDomain (negative b : Bool) (w₀ : Disk negative) :
    CutDumbbell.endInclusion negative (b,w₀) ∈ tubeDomain negative b w₀ := by
  cases b <;> simpa [tubeDomain,tubeCoordinates,CutSeamTubeComparison.endCoordinates,
    CutTubeSeamRead.endParameter,CutDumbbell.endInclusion] using
    center_mem_goodDomain negative _ w₀

def ambientNeighborhood (negative b : Bool) (w₀ : Disk negative) : Set CocoreSphereChart.S3 :=
  CutSeamLocalization.neighborhood negative b (tubeDomain negative b w₀)

theorem isOpen_ambientNeighborhood (negative b : Bool) (w₀ : Disk negative) :
    IsOpen (ambientNeighborhood negative b w₀) :=
  CutSeamLocalization.isOpen_neighborhood negative b (isOpen_tubeDomain negative b w₀)

def localizedSource (negative b : Bool) (w₀ : Disk negative) : Set (Q negative b w₀) :=
  {p | (p:Spatial) ∈ goodDomain negative b w₀ ∧
    CutSeamSpatialChart.chartMap negative b (w₀:Plane).re (w₀:Plane).im p ∈
      ambientNeighborhood negative b w₀}

theorem isOpen_localizedSource (negative b : Bool) (w₀ : Disk negative) :
    IsOpen (localizedSource negative b w₀) :=
  ((isOpen_goodDomain negative b w₀).preimage continuous_subtype_val).inter
    ((isOpen_ambientNeighborhood negative b w₀).preimage
      (CutSeamSpatialChart.isOpenEmbedding_chartMap negative b (w₀:Plane).re (w₀:Plane).im).continuous)

theorem center_mem_localizedSource (negative b : Bool) (w₀ : Disk negative) :
    (⟨((1/2,(w₀:Plane).re),(w₀:Plane).im),
      CutSeamSpatialChart.center_mem_source negative b (w₀:Plane).re (w₀:Plane).im⟩ : Q negative b w₀) ∈
        localizedSource negative b w₀ := by
  refine ⟨center_mem_goodDomain negative b w₀,?_⟩
  rw [CutSeamSpatialChart.chartMap_center_tubeCutDisk]
  exact CutSeamLocalization.endpoint_mem_neighborhood negative b w₀
    (endpoint_mem_tubeDomain negative b w₀)

def localMap (negative b : Bool) (w₀ : Disk negative) :
    localizedSource negative b w₀ → CocoreSphereChart.S3 :=
  fun p => CutSeamSpatialChart.chartMap negative b (w₀:Plane).re (w₀:Plane).im p.val

theorem isOpenEmbedding_localMap (negative b : Bool) (w₀ : Disk negative) :
    IsOpenEmbedding (localMap negative b w₀) :=
  (CutSeamSpatialChart.isOpenEmbedding_chartMap negative b (w₀:Plane).re (w₀:Plane).im).comp
    (isOpen_localizedSource negative b w₀).isOpenEmbedding_subtypeVal

def center (negative b : Bool) (w₀ : Disk negative) : localizedSource negative b w₀ :=
  ⟨⟨((1/2,(w₀:Plane).re),(w₀:Plane).im),
    CutSeamSpatialChart.center_mem_source negative b (w₀:Plane).re (w₀:Plane).im⟩,
      center_mem_localizedSource negative b w₀⟩

theorem localMap_center (negative b : Bool) (w₀ : Disk negative) :
    localMap negative b w₀ (center negative b w₀) =
      CutParentCocore.sphereCocore negative b (ActualParentKirbyBridge.tubeCutDisk negative w₀) :=
  CutSeamSpatialChart.chartMap_center_tubeCutDisk negative b w₀

end Poincare4D.CutSeamUnionChart
