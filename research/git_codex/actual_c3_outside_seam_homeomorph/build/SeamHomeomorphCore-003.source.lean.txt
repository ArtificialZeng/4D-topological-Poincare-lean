import SeamHomeomorphTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualC3OutsideSeamHomeomorph
open Set Metric Function Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteKinkPorts (outerRadius)
open ActualOriginalC3TransverseAssembly (OriginalExpandedDisk)
open ActualTruncatedThirdCoreIncidence (t₁)
open ActualC3OutsideSeamSource

lemma sourceBox_open : IsOpen sourceBox := isOpen_Ioo.prod isOpen_Ioo

lemma sourceBox_nonempty : Nonempty sourceBox := ⟨⟨(0,3/4),by norm_num [sourceBox]⟩⟩

lemma sourceMap_mem_disk (T : LevelTree) (w : Vertex T 2) {x : ℝ × ℝ}
    (hx : x ∈ sourceBox) : sourceMap (T.kinkCount 2 w) x ∈ OriginalExpandedDisk T w := by
  apply mem_closedBall_zero_iff.mpr
  rw [sourceMap_norm _ hx]
  have hb := (radius_bounds (T.kinkCount 2 w) hx.1).2
  have hR := R_pos (T.kinkCount 2 w)
  change _ ≤ (1+(1:ℝ)/4)*_
  nlinarith

/-- Forward map lands in the SAME expanded disk and the exact lower-half annulus. -/
def seamForward (T : LevelTree) (w : Vertex T 2) (x : sourceBox) : targetSet T w :=
  ⟨⟨sourceMap (T.kinkCount 2 w) x,sourceMap_mem_disk T w x.property⟩,by
    have hb := radius_bounds (T.kinkCount 2 w) x.property.1
    change outerRadius _-1/64 < ‖sourceMap _ x‖ ∧ ‖sourceMap _ x‖ < (9/8)*outerRadius _ ∧
      (sourceMap _ x).im < 0
    rw [sourceMap_norm _ x.property]
    exact ⟨hb.1,hb.2,sourceMap_im_neg _ x.property⟩⟩

/-- The already proved polar radius/angle inverse, restricted to the actual target. -/
def seamBackward (T : LevelTree) (w : Vertex T 2) (z : targetSet T w) : sourceBox :=
  ⟨(depth (T.kinkCount 2 w) ‖(z.val : ℂ)‖,angle (z.val : ℂ)),
    depth_bounds _ ⟨z.property.1,z.property.2.1⟩,angle_bounds z.property.2.2⟩

lemma seam_left (T : LevelTree) (w : Vertex T 2) (x : sourceBox) :
    seamBackward T w (seamForward T w x) = x := by
  apply Subtype.ext
  apply Prod.ext
  · change depth _ ‖sourceMap _ x‖ = x.val.1
    rw [sourceMap_norm _ x.property,depth_radius]
  · exact angle_sourceMap _ x.property

lemma seam_right (T : LevelTree) (w : Vertex T 2) (z : targetSet T w) :
    seamForward T w (seamBackward T w z) = z := by
  apply Subtype.ext
  apply Subtype.ext
  change radius _ (depth _ ‖(z.val : ℂ)‖) • ThreeStageSmoothAtlas.eArg (angle (z.val : ℂ)) = (z.val : ℂ)
  rw [radius_depth]
  exact polar_inverse z.property.2.2

lemma seamForward_continuous (T : LevelTree) (w : Vertex T 2) : Continuous (seamForward T w) :=
  (((sourceMap_continuous _).comp continuous_subtype_val).subtype_mk _).subtype_mk _

lemma seamBackward_continuous (T : LevelTree) (w : Vertex T 2) : Continuous (seamBackward T w) := by
  have hc : Continuous (fun z : targetSet T w => (z.val : ℂ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact (((depth_continuous _).comp hc.norm).prodMk
    (angle_continuousOn.comp_continuous hc (fun z => z.property.2.2))).subtype_mk _

/-- Actual homeomorphism of the complete requested open source and target subtypes. -/
def seamHomeomorph (T : LevelTree) (w : Vertex T 2) : sourceBox ≃ₜ targetSet T w where
  toFun := seamForward T w
  invFun := seamBackward T w
  left_inv := seam_left T w
  right_inv := seam_right T w
  continuous_toFun := seamForward_continuous T w
  continuous_invFun := seamBackward_continuous T w

lemma targetSet_open (T : LevelTree) (w : Vertex T 2) : IsOpen (targetSet T w) := by
  have hc : Continuous (fun z : OriginalExpandedDisk T w => ‖(z : ℂ)‖) :=
    continuous_norm.comp continuous_subtype_val
  have hi : Continuous (fun z : OriginalExpandedDisk T w => (z : ℂ).im) :=
    Complex.continuous_im.comp continuous_subtype_val
  exact (isOpen_lt continuous_const hc).inter
    ((isOpen_lt hc continuous_const).inter (isOpen_lt hi continuous_const))

def sourceOpen : TopologicalSpace.Opens (ℝ × ℝ) := ⟨sourceBox,sourceBox_open⟩
def targetOpen (T : LevelTree) (w : Vertex T 2) : TopologicalSpace.Opens (OriginalExpandedDisk T w) :=
  ⟨targetSet T w,targetSet_open T w⟩
lemma targetSet_nonempty (T : LevelTree) (w : Vertex T 2) : Nonempty (targetSet T w) :=
  sourceBox_nonempty.map (seamForward T w)

/-- Extension as a partial homeomorphism on the genuine original disk. -/
def seamChart (T : LevelTree) (w : Vertex T 2) :
    OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w) :=
  (sourceOpen.openPartialHomeomorphSubtypeCoe sourceBox_nonempty).symm.trans
    ((seamHomeomorph T w).toOpenPartialHomeomorph.trans
      ((targetOpen T w).openPartialHomeomorphSubtypeCoe (targetSet_nonempty T w)))

lemma seamChart_source (T : LevelTree) (w : Vertex T 2) : (seamChart T w).source = sourceBox := by
  ext x
  change (x ∈ (sourceOpen.openPartialHomeomorphSubtypeCoe sourceBox_nonempty).target ∧ True ∧ True) ↔ _
  simp only [and_true]
  rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target sourceOpen sourceBox_nonempty]
  rfl

lemma seamChart_target (T : LevelTree) (w : Vertex T 2) : (seamChart T w).target = targetSet T w := by
  ext z
  change (z ∈ ((targetOpen T w).openPartialHomeomorphSubtypeCoe (targetSet_nonempty T w)).target ∧ True) ∧ True ↔ _
  simp only [and_true]
  rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target (targetOpen T w) (targetSet_nonempty T w)]
  rfl

lemma seamChart_value (T : LevelTree) (w : Vertex T 2) {x : ℝ × ℝ}
    (hx : x ∈ (seamChart T w).source) : (seamChart T w x : ℂ) = sourceMap (T.kinkCount 2 w) x := by
  have hx0 : x ∈ sourceBox := seamChart_source T w ▸ hx
  have ht : x ∈ (sourceOpen.openPartialHomeomorphSubtypeCoe sourceBox_nonempty).target := by
    rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target sourceOpen sourceBox_nonempty]
    exact hx0
  have h := (sourceOpen.openPartialHomeomorphSubtypeCoe sourceBox_nonempty).right_inv ht
  change sourceMap (T.kinkCount 2 w)
    (((sourceOpen.openPartialHomeomorphSubtypeCoe sourceBox_nonempty).symm x) : ℝ × ℝ) = _
  have hval : (((sourceOpen.openPartialHomeomorphSubtypeCoe sourceBox_nonempty).symm x) : ℝ × ℝ) = x := h
  exact congrArg (sourceMap (T.kinkCount 2 w)) hval

end Poincare4D.ActualC3OutsideSeamHomeomorph
