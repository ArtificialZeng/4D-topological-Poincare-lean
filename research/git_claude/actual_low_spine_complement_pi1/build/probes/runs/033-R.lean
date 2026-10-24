import LowSpineCollar
import BlockFlatPieces
import Poincare4D.ExplicitFiniteTubeInterior

/-! Assembly of the collar-free surjectivity obligation from the block pushoff. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualLowSpinePi1Proof
open Set Topology Function Metric unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex rootVertex_unique)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian
open ActualLowSpinePi1Next
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open ActualReembeddingContract (PositiveBoundary positiveBoundary negativeFace)

/-! ## The open attaching tube is relatively open in the parent boundary -/

theorem explicit_open_tube {n : ℕ} (parentSign : Fin n → Bool) (count : Fin n → ℕ) (k : Fin n) :
    ∃ U : Set (FiniteKinkPlumbing.Space parentSign), IsOpen U ∧
      U ∩ FiniteKinkBoundary.boundarySet parentSign =
        CoreFramedTubeBridge.explicitAttachMap parentSign count k '' {a | ‖(a.2 : Plane)‖ < normalRadius} := by
  have hopen := (ExplicitFiniteGeneratorTubes.isOpenEmbedding_interiorBoundaryTube parentSign k).isOpen_range
  obtain ⟨U, hU, hpre⟩ := isOpen_induced_iff.mp hopen
  refine ⟨U, hU, ?_⟩
  have hrad := ExplicitFiniteGeneratorTubes.radius_pos parentSign k
  have hnr : (0 : ℝ) < normalRadius := by norm_num [GlobalSelfPlumbing.normalRadius]
  ext y
  constructor
  · rintro ⟨hyU, hyb⟩
    have hmem : (⟨y, hyb⟩ : FiniteKinkBoundary.BoundarySpace parentSign) ∈
        range (ExplicitFiniteGeneratorTubes.interiorBoundaryTube parentSign k) := by
      rw [← hpre]
      exact hyU
    obtain ⟨⟨θ, v⟩, hv⟩ := hmem
    have hy : ExplicitFiniteGeneratorTubes.tube parentSign k (θ, ⟨v, ball_subset_closedBall v.2⟩) = y :=
      congrArg Subtype.val hv
    let a := (FiniteOuterCoordinates.torusCoordinates (count k) (ExplicitFiniteGeneratorTubes.radius parentSign k)
      hrad).symm (θ, ⟨v, ball_subset_closedBall v.2⟩)
    refine ⟨a, ?_, ?_⟩
    · change ‖((BoundaryTubeMarking.diskScale normalRadius _ (by norm_num) hrad).symm
        ⟨v, ball_subset_closedBall v.2⟩ : Plane)‖ < normalRadius
      rw [BoundaryTubeMarking.diskScale_symm_coe, norm_smul, Real.norm_of_nonneg (div_pos hnr hrad).le]
      have hv' : ‖(v : Plane)‖ < ExplicitFiniteGeneratorTubes.radius parentSign k := mem_ball_zero_iff.mp v.2
      calc normalRadius / ExplicitFiniteGeneratorTubes.radius parentSign k * ‖(v : Plane)‖
          < normalRadius / ExplicitFiniteGeneratorTubes.radius parentSign k *
            ExplicitFiniteGeneratorTubes.radius parentSign k :=
            mul_lt_mul_of_pos_left hv' (div_pos hnr hrad)
        _ = normalRadius := div_mul_cancel₀ _ hrad.ne'
    · change ExplicitFiniteGeneratorTubes.tube parentSign k
        ((FiniteOuterCoordinates.torusCoordinates (count k) _ hrad) a) = y
      rw [Homeomorph.apply_symm_apply]
      exact hy
  · rintro ⟨a, ha, rfl⟩
    let tc := FiniteOuterCoordinates.torusCoordinates (count k) (ExplicitFiniteGeneratorTubes.radius parentSign k) hrad a
    have hnorm : ‖(tc.2 : Plane)‖ < ExplicitFiniteGeneratorTubes.radius parentSign k := by
      change ‖((BoundaryTubeMarking.diskScale normalRadius _ (by norm_num) hrad) a.2 : Plane)‖ < _
      rw [BoundaryTubeMarking.diskScale_coe, norm_smul, Real.norm_of_nonneg (div_pos hrad hnr).le]
      have ha' : ‖(a.2 : Plane)‖ < normalRadius := ha
      calc ExplicitFiniteGeneratorTubes.radius parentSign k / normalRadius * ‖(a.2 : Plane)‖
          < ExplicitFiniteGeneratorTubes.radius parentSign k / normalRadius * normalRadius :=
            mul_lt_mul_of_pos_left ha' (div_pos hrad hnr)
        _ = _ := div_mul_cancel₀ _ hnr.ne'
    have hb := CoreFramedTubeBridge.explicitAttachMap_mem_boundary parentSign count k a
    refine ⟨?_, hb⟩
    have hrange : (⟨_, hb⟩ : FiniteKinkBoundary.BoundarySpace parentSign) ∈
        range (ExplicitFiniteGeneratorTubes.interiorBoundaryTube parentSign k) :=
      ⟨(tc.1, ⟨tc.2, mem_ball_zero_iff.mpr hnorm⟩), Subtype.ext rfl⟩
    rw [← hpre] at hrange
    exact hrange

end Poincare4D.ActualLowSpinePi1Proof
