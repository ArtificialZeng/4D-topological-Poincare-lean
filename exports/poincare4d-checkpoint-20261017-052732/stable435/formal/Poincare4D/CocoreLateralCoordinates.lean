import Poincare4D.CocoreAttachmentHeight
import Poincare4D.BoundaryPhaseCoordinates

/-! Actual two-dimensional coordinates for the co-core lateral surface,
with the original entire closed cut-tube disk retained exactly. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CocoreLateralChart
open Set Metric Topology ContinuousMap
open GlobalSelfPlumbing ActualParentKirbyBridge CocoreAttachmentChart

abbrev HeightInterval := Ioo (-3:ℝ) 3
abbrev NormalCircle := sphere (0 : Plane) normalRadius

def source : Set Plane :=
  {z | height z.re ∈ Ioo (-3:ℝ) 3 ∧ z.im ∈ Ioo (-Real.pi) Real.pi}

abbrev Source := source

theorem isOpen_source : IsOpen source :=
  (isOpen_Ioo.preimage (continuous_height.comp Complex.continuous_re)).inter
    (isOpen_Ioo.preimage Complex.continuous_im)

def sourceCoordinates : Source ≃ₜ HeightInterval × BoundaryPhaseCoordinates.AngleWindow where
  toFun z := (⟨height (z:Plane).re,z.property.1⟩,⟨(z:Plane).im,z.property.2⟩)
  invFun p := ⟨⟨heightHomeomorph.symm p.1,p.2⟩,by
    constructor
    · change height (heightHomeomorph.symm (p.1:ℝ)) ∈ Ioo (-3:ℝ) 3
      rw [height_heightHomeomorph_symm]
      exact p.1.property
    · exact p.2.property⟩
  left_inv z := by
    apply Subtype.ext
    apply Complex.ext
    · exact heightHomeomorph_symm_height (z:Plane).re
    · rfl
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      exact height_heightHomeomorph_symm p.1
    · rfl
  continuous_toFun := by
    apply Continuous.prodMk
    · exact (continuous_height.comp (Complex.continuous_re.comp continuous_subtype_val)).subtype_mk _
    · exact (Complex.continuous_im.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((heightHomeomorph.symm.continuous.comp continuous_subtype_val).comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))

def normalPhase (v : BoundaryPhaseCoordinates.AngleWindow) : NormalCircle :=
  BoundaryPhaseCoordinates.radiusWindow normalRadius (by norm_num) (Real.pi/2) v

@[simp] theorem normalPhase_coe (v : BoundaryPhaseCoordinates.AngleWindow) :
    (normalPhase v : Plane) = normalRadius • (Circle.exp (Real.pi/2+(v:ℝ)) : Plane) := rfl

theorem isOpenEmbedding_normalPhase : IsOpenEmbedding normalPhase :=
  BoundaryPhaseCoordinates.isOpenEmbedding_radiusWindow normalRadius (by norm_num) (Real.pi/2)

def parameterMap (z : Source) : HeightInterval × NormalCircle :=
  ((sourceCoordinates z).1,normalPhase (sourceCoordinates z).2)

theorem isOpenEmbedding_parameterMap : IsOpenEmbedding parameterMap := by
  exact ((Homeomorph.refl HeightInterval).isOpenEmbedding.prodMap
    isOpenEmbedding_normalPhase).comp sourceCoordinates.isOpenEmbedding

/-- Actual open lateral-surface coordinates in the complete height-circle cylinder. -/
def lateralMap (z : Source) : ℝ × NormalCircle :=
  ((parameterMap z).1, (parameterMap z).2)

theorem isOpenEmbedding_lateralMap : IsOpenEmbedding lateralMap :=
  (isOpen_Ioo.isOpenEmbedding_subtypeVal.prodMap
    (Homeomorph.refl NormalCircle).isOpenEmbedding).comp isOpenEmbedding_parameterMap

@[simp] theorem lateralMap_height (z : Source) :
    (lateralMap z).1 = height (z:Plane).re := rfl

@[simp] theorem lateralMap_normal (z : Source) :
    ((lateralMap z).2 : Plane) =
      normalRadius • (Circle.exp (Real.pi/2+(z:Plane).im) : Plane) := rfl

/-- Every point of the original closed normal disk, including its edge,
lies in the actual open parameter source. -/
theorem closedDisk_mem_source (negative : Bool)
    (w : closedBall (0 : Plane) (ExplicitPeriodicTube.radius negative)) : (w:Plane) ∈ source := by
  have hn := mem_closedBall_zero_iff.mp w.property
  have hd := (ExplicitPeriodicTube.radius_lt_width negative).trans BoundaryPeriodicFamily.width_lt_local
  have hre := (Complex.abs_re_le_norm (w:Plane)).trans hn
  have him := (Complex.abs_im_le_norm (w:Plane)).trans hn
  have hsmall : ExplicitPeriodicTube.radius negative < (1/8:ℝ) := by
    norm_num [BoundaryPeriodicLocal.gap,portRadius,normalRadius] at hd
    exact hd
  have hr := abs_le.mp hre
  have hi := abs_le.mp him
  have hb := height_bounds (w:Plane).re
  constructor
  · constructor <;> linarith
  · constructor <;> linarith [Real.two_le_pi]

def diskSource (negative : Bool) :
    C(closedBall (0 : Plane) (ExplicitPeriodicTube.radius negative),Source) :=
  ⟨fun w => ⟨w,closedDisk_mem_source negative w⟩,continuous_subtype_val.subtype_mk _⟩

theorem lateralMap_disk_height (negative : Bool)
    (w : closedBall (0 : Plane) (ExplicitPeriodicTube.radius negative)) :
    (lateralMap (diskSource negative w)).1 = ((tubeCutDisk negative w).1 : ℝ) :=
  (CocoreAttachmentChart.tubeCutDisk_height negative w).symm

theorem lateralMap_disk_normal (negative : Bool)
    (w : closedBall (0 : Plane) (ExplicitPeriodicTube.radius negative)) :
    ((lateralMap (diskSource negative w)).2 : Plane) = ((tubeCutDisk negative w).2 : Plane) :=
  (ActualParentKirbyBridge.tubeCutDisk_normal negative w).symm

theorem lateralMap_disk (negative : Bool)
    (w : closedBall (0 : Plane) (ExplicitPeriodicTube.radius negative)) :
    ((lateralMap (diskSource negative w)).1, ((lateralMap (diskSource negative w)).2 : Plane)) =
      (((tubeCutDisk negative w).1 : ℝ),((tubeCutDisk negative w).2 : Plane)) :=
  Prod.ext (lateralMap_disk_height negative w) (lateralMap_disk_normal negative w)

end Poincare4D.CocoreLateralChart
