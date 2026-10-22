import OriginalHoleSeamNullity

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualIncomingLongitudeRange
open Set Metric Topology unitInterval Function
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open FiniteOuterTorusTwist (phaseCoordinate phaseCoordinate_real)
open FiniteKinkPorts (Label center outerRadius)
open ThreeStageMeridian ThreeStageSmoothAtlas
open ActualCassonMarkedNullityNextSpec ActualSameSeamMeridianNextSpec ActualPureMarkedCutNextSpec
variable {n : ℕ}

/-- The fixed explicit footprint contains the original saSet by the literal union. -/
def seamIntoIncoming (T : LevelTree) (v : Vertex T 1) : C(saSet T v,explicitIncomingFootprint T v) :=
  ⟨fun x => ⟨x.val,Or.inl (Or.inl x.property)⟩,continuous_subtype_val.subtype_mk _⟩

/-- An ORIGINAL outer mark with strict normal bound lies on the ORIGINAL
corrected incoming seam, using the inverse of the literal markingTwist. -/
theorem outerMark_incoming (T : LevelTree) (v : Vertex T 1)
    (x : ThreeStageLowSpineComplement T)
    (a : FiniteKinkPorts.OuterTorus (T.kinkCount 1 v))
    (hn : ‖(a.2 : Plane)‖<normalRadius)
    (hx : x.val=blockIn T 1 v (FiniteKinkPlumbing.outerMark (T.sign 1 v) a)) :
    x∈explicitIncomingFootprint T v := by
  let b := (FiniteCorrectedOuterMark.markingTwist (T.sign 1 v)).symm a
  have he : FiniteCorrectedOuterMark.markingTwist (T.sign 1 v) b=a := Homeomorph.apply_symm_apply _ _
  refine Or.inr ⟨b,?_,?_⟩
  · have hh := FiniteCorrectedOuterMark.markingTwist_norm (T.sign 1 v) b
    rw [he] at hh
    exact hh.symm.trans_lt hn
  · change x.val=blockIn T 1 v (FiniteKinkPlumbing.outerMark (T.sign 1 v)
      (FiniteCorrectedOuterMark.markingTwist (T.sign 1 v) b))
    rw [he]
    exact hx

theorem fieldN_strict_norm (sign : Fin n → Bool) (t : ℝ) (x : Plane) :
    ‖(fieldN sign t x : Plane)‖<normalRadius := by
  change ‖meridianRadius • fieldAt sign t x‖<normalRadius
  rw [norm_smul,Real.norm_of_nonneg meridianRadius_pos.le]
  have hb := norm_fieldAt_le sign t x
  have hr : meridianRadius<normalRadius := by norm_num [meridianRadius,normalRadius]
  nlinarith [meridianRadius_pos]

/-- Strict source points use the actual parent child-block interior. Source
boundary points use the incoming corrected seam; neither case is retyped into saSet. -/
theorem outerPush_incoming (T : LevelTree) (v : Vertex T 1)
    (x : FiniteKinkCore.SourceDisk (T.kinkCount 1 v)) (ho : x∈FiniteKinkCore.outerPiece _):
    (⟨_,pushOffPoint_mem T v x (outer_ne_center x ho)⟩ : ThreeStageLowSpineComplement T)∈
      explicitIncomingFootprint T v := by
  by_cases hi : ‖(x : Plane)‖<outerRadius (T.kinkCount 1 v)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨_,
      ActualSeamAtlasNullityDispatch.pushOffInterior_holds _ _ x _ hi (fieldN_strict_norm _ _ _),rfl⟩))))
  · have he : ‖(x : Plane)‖=outerRadius (T.kinkCount 1 v) :=
      le_antisymm (mem_closedBall_zero_iff.mp x.property) (le_of_not_gt hi)
    let b : sphere (0 : Plane) (outerRadius (T.kinkCount 1 v)) := ⟨x,mem_sphere_zero_iff_norm.mpr he⟩
    apply outerMark_incoming T v _ (b,fieldN (T.sign 1 v) 1 (x:Plane)) (fieldN_strict_norm _ _ _)
    change blockIn T 1 v (FiniteNormalPushOff.pushOff (T.sign 1 v) _ ⟨b,sphere_subset_closedBall b.property⟩)=_
    rw [FiniteNormalPushOff.pushOff_outerCircle]

/-- Actual old boundary homotopy has a NEW proved range in the explicit incoming
seam, using its literal outer-mark formula and strict original field bound. -/
theorem boundaryHomotopy_incoming (T : LevelTree) (v : Vertex T 1) (θ₀ : loopCircle)
    (p : I × loopCircle) : boundaryHomotopy T v θ₀ p∈explicitIncomingFootprint T v :=
  outerMark_incoming T v _ (bdry _ θ₀ p.2,fieldN (T.sign 1 v) p.1 (bdry _ θ₀ p.2))
    (fieldN_strict_norm _ _ _) rfl

def incomingBoundaryHomotopy (T : LevelTree) (v : Vertex T 1) (θ₀ : loopCircle) :
    C(I × loopCircle,explicitIncomingFootprint T v) :=
  ⟨fun p => ⟨boundaryHomotopy T v θ₀ p,boundaryHomotopy_incoming T v θ₀ p⟩,
    (boundaryHomotopy T v θ₀).continuous.subtype_mk _⟩

end Poincare4D.ActualIncomingLongitudeRange
