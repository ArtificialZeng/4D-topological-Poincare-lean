import InteriorHoleRadiiConsumer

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

def strictHoleCoords (sign : Fin n → Bool) (a : Label n) (p : I × loopCircle) : Plane × Plane :=
  ((interiorHoleRadii a.2 p.1).1 • (phaseCoordinate p.2 : Plane),
    (interiorHoleRadii a.2 p.1).2 • ((phaseCoordinate p.2 : Plane) ^ holeExp sign a * otherField sign a (shrunkPoint a p.1 p.2)))

theorem norm_strictHoleCoords (sign : Fin n → Bool) (a : Label n) (p : I × loopCircle) :
    ‖(strictHoleCoords sign a p).1‖ = (interiorHoleRadii a.2 p.1).1 ∧ ‖(strictHoleCoords sign a p).2‖ = (interiorHoleRadii a.2 p.1).2 := by
  obtain ⟨h1, h2⟩ := (interiorHoleRadii_bounds a.2 p.1).1
  constructor
  · rw [strictHoleCoords, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg h1.le]
  · rw [strictHoleCoords, norm_smul, norm_mul, norm_zpow, Circle.norm_coe, one_zpow, one_mul,
      norm_otherField sign a _ (dist_shrunkPoint a p.1 p.2), mul_one, Real.norm_of_nonneg h2.le]

theorem strictHoleCoords_cross (sign : Fin n → Bool) (a : Label n) (p : I × loopCircle) :
    CrossR (strictHoleCoords sign a p).1 (strictHoleCoords sign a p).2 := by
  obtain ⟨hp,hr,hi⟩ := interiorHoleRadii_bounds a.2 p.1
  have hr1 : (interiorHoleRadii a.2 p.1).1≤portRadius := by
    simpa only [Real.norm_of_nonneg hp.1.le] using hr.1
  have hr2 : (interiorHoleRadii a.2 p.1).2≤portRadius := by
    simpa only [Real.norm_of_nonneg hp.2.le] using hr.2
  rw [CrossR,(norm_strictHoleCoords sign a p).1,(norm_strictHoleCoords sign a p).2]
  rcases hi with hi | hi
  · exact Or.inr ⟨hi.le,hr2⟩
  · exact Or.inl ⟨hr1,hi.le⟩

theorem continuous_strictHoleCoords (sign : Fin n → Bool) (a : Label n) : Continuous (strictHoleCoords sign a) := by
  have hr : Continuous fun p : I × loopCircle => interiorHoleRadii a.2 (p.1 : ℝ) :=
    (interiorHoleRadii_continuous a.2).comp (continuous_subtype_val.comp continuous_fst)
  have hφ : Continuous fun p : I × loopCircle => (phaseCoordinate p.2 : Plane) :=
    continuous_subtype_val.comp (phaseCoordinate.continuous.comp continuous_snd)
  have hG : Continuous fun p : I × loopCircle => otherField sign a (shrunkPoint a p.1 p.2) :=
    (continuousOn_otherField sign a).comp_continuous (continuous_shrunkPoint a)
      (fun p => mem_closedBall.mpr (dist_shrunkPoint a p.1 p.2))
  have hpow : Continuous fun p : I × loopCircle => (phaseCoordinate p.2 : Plane) ^ holeExp sign a := by
    have : Continuous fun p : I × loopCircle => ((phaseCoordinate p.2 ^ holeExp sign a : Circle) : Plane) :=
      continuous_subtype_val.comp ((continuous_phase_zpow _).comp continuous_snd)
    simpa only [Circle.coe_zpow] using this
  exact ((continuous_fst.comp hr).smul hφ).prodMk ((continuous_snd.comp hr).smul (hpow.mul hG))


/-- The actual child local plumbing point with the supplied STRICT radius path. -/
def strictHoleLocal (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v))
    (b : Bool) (p : I × loopCircle) : FiniteKinkPlumbing.Space (T.sign 1 v) :=
  FiniteKinkPlumbing.localInclusion (T.sign 1 v) j
    ((KinkyPlumbing.closedPlumbingHomeomorph (T.sign 1 v j) (by norm_num : normalRadius≤portRadius)).symm
      ⟨sheetAmbient (T.sign 1 v j) b (strictHoleCoords (T.sign 1 v) (j,b) p).1
        (strictHoleCoords (T.sign 1 v) (j,b) p).2,
        sheetAmbient_mem _ _ (strictHoleCoords_cross _ _ p)⟩)

theorem strictHoleLocal_interior (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v))
    (b : Bool) (p : I × loopCircle) : strictHoleLocal T v j b p∈blockInterior (T.sign 1 v) := by
  have hr : KinkyPlumbing.closedRealization (T.sign 1 v j) (by norm_num : normalRadius≤portRadius)
      ((KinkyPlumbing.closedPlumbingHomeomorph (T.sign 1 v j) (by norm_num : normalRadius≤portRadius)).symm
        ⟨sheetAmbient (T.sign 1 v j) b (strictHoleCoords (T.sign 1 v) (j,b) p).1
          (strictHoleCoords (T.sign 1 v) (j,b) p).2,sheetAmbient_mem _ _ (strictHoleCoords_cross _ _ p)⟩)=
      sheetAmbient (T.sign 1 v j) b (strictHoleCoords (T.sign 1 v) (j,b) p).1
        (strictHoleCoords (T.sign 1 v) (j,b) p).2 := congrArg Subtype.val (Homeomorph.apply_symm_apply
    (KinkyPlumbing.closedPlumbingHomeomorph (T.sign 1 v j) (by norm_num : normalRadius≤portRadius))
    ⟨sheetAmbient (T.sign 1 v j) b (strictHoleCoords (T.sign 1 v) (j,b) p).1
      (strictHoleCoords (T.sign 1 v) (j,b) p).2,sheetAmbient_mem _ _ (strictHoleCoords_cross _ _ p)⟩)
  unfold strictHoleLocal
  rw [localInclusion_interior_iff,hr]
  have hi : ‖(strictHoleCoords (T.sign 1 v) (j,b) p).1‖<normalRadius ∨
      ‖(strictHoleCoords (T.sign 1 v) (j,b) p).2‖<normalRadius := by
    rw [(norm_strictHoleCoords _ _ p).1,(norm_strictHoleCoords _ _ p).2]
    exact (interiorHoleRadii_bounds b p.1).2.2
  cases b
  · exact hi
  · simpa only [sheetAmbient,ite_true,KinkyPlumbing.signedSwap_apply,KinkyPlumbing.norm_planeTwist] using hi.symm

theorem strictHoleLocal_not_core (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v))
    (b : Bool) (p : I × loopCircle) : strictHoleLocal T v j b p∉FiniteKinkRetraction.coreSet (T.sign 1 v) := by
  have hr : KinkyPlumbing.closedRealization (T.sign 1 v j) (by norm_num : normalRadius≤portRadius)
      ((KinkyPlumbing.closedPlumbingHomeomorph (T.sign 1 v j) (by norm_num : normalRadius≤portRadius)).symm
        ⟨sheetAmbient (T.sign 1 v j) b (strictHoleCoords (T.sign 1 v) (j,b) p).1
          (strictHoleCoords (T.sign 1 v) (j,b) p).2,sheetAmbient_mem _ _ (strictHoleCoords_cross _ _ p)⟩)=
      sheetAmbient (T.sign 1 v j) b (strictHoleCoords (T.sign 1 v) (j,b) p).1
        (strictHoleCoords (T.sign 1 v) (j,b) p).2 := congrArg Subtype.val (Homeomorph.apply_symm_apply
    (KinkyPlumbing.closedPlumbingHomeomorph (T.sign 1 v j) (by norm_num : normalRadius≤portRadius))
    ⟨sheetAmbient (T.sign 1 v j) b (strictHoleCoords (T.sign 1 v) (j,b) p).1
      (strictHoleCoords (T.sign 1 v) (j,b) p).2,sheetAmbient_mem _ _ (strictHoleCoords_cross _ _ p)⟩)
  have hz : (strictHoleCoords (T.sign 1 v) (j,b) p).1≠0 := by
    intro he
    have hn := (norm_strictHoleCoords (T.sign 1 v) (j,b) p).1
    rw [he,norm_zero] at hn
    exact (interiorHoleRadii_bounds b p.1).1.1.ne hn
  have hw : (strictHoleCoords (T.sign 1 v) (j,b) p).2≠0 := by
    intro he
    have hn := (norm_strictHoleCoords (T.sign 1 v) (j,b) p).2
    rw [he,norm_zero] at hn
    exact (interiorHoleRadii_bounds b p.1).1.2.ne hn
  unfold strictHoleLocal
  apply local_not_core <;> rw [hr] <;> cases b
  · exact hz
  · simp only [sheetAmbient,ite_true,KinkyPlumbing.signedSwap_apply]
    exact fun he => hw ((KinkyPlumbing.planeTwist _).map_eq_zero_iff.mp he)
  · exact hw
  · simp only [sheetAmbient,ite_true,KinkyPlumbing.signedSwap_apply]
    exact fun he => hz ((KinkyPlumbing.planeTwist _).map_eq_zero_iff.mp he)

/-- A NEW actual quotient-valued homotopy in saSet, with strict interior proof
at every time. This does not retype the old boundary-reaching homotopy. -/
def strictHoleHomotopy (T : LevelTree) (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (b : Bool) :
    C(I × loopCircle,saSet T v) :=
  ⟨fun p => toSa T v (strictHoleLocal T v j b p)
      (strictHoleLocal_not_core T v j b p) (strictHoleLocal_interior T v j b p),
    (((continuous_sheetPoint T v j b).comp ((continuous_strictHoleCoords _ _).subtype_mk (fun p => strictHoleCoords_cross _ _ p))).subtype_mk _).subtype_mk _⟩

end Poincare4D.ActualIncomingLongitudeRange
