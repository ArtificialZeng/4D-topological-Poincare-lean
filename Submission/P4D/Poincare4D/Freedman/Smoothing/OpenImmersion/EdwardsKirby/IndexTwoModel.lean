import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.RelativeTwoSideTorus
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.AlphaPlane

noncomputable section

/-! The original index-two embedding space, actual spatial alpha-plane and
coordinate isometry into the four-dimensional two-side block. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyMultiHandle
open Set Topology Function EdwardsKirbyPeriodization EdwardsKirbyRelativeHandle
open scoped ContinuousMap
local instance : Fact (0 < (8 : ℝ)) := ⟨by norm_num⟩

abbrev Spatial2 := Fin 2 → ℝ
abbrev SpatialCube2 := Metric.closedBall (0 : Spatial2) 4
abbrev Source2 := SidePair × SpatialCube2
abbrev Space2 := SidePair × Spatial2

def inclusion2 : C(Source2, Space2) :=
  ⟨fun p => (p.1, p.2.1), continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩

/-- Original proper-boundary embeddings, with the entire attaching boundary
fixed. All interior coordinates may be mixed. -/
abbrev Emb2 := {e : C(Source2, Space2) // Injective e ∧
  (∀p, sideBoundary (e p).1 ↔ sideBoundary p.1) ∧
  (∀p, sideBoundary p.1 → e p = inclusion2 p)}

def inclusionEmbedding2 : Emb2 :=
  ⟨inclusion2, by
    constructor
    · intro p q h
      exact Prod.ext (congrArg (fun y : Space2 => y.1) h)
        (Subtype.ext (congrArg (fun y : Space2 => y.2) h))
    · exact ⟨fun _ => Iff.rfl, fun _ _ => rfl⟩⟩

theorem isClosedEmbedding_embedding2 (e : Emb2) : IsClosedEmbedding e.1 :=
  e.1.continuous.isClosedEmbedding e.property.1

private def originalSpatialError : C(Emb2 × Source2, Spatial2) :=
  ⟨fun p => (p.1.1 p.2).2 - p.2.2.1, by
    have he : Continuous (fun p : Emb2 × Source2 => p.1.1 p.2) :=
      continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    exact (continuous_snd.comp he).sub
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))⟩

/-- Actual whole-source spatial smallness in the original Emb2 topology. -/
def indexTwoSpatialNeighborhood : TopologicalSpace.Opens Emb2 :=
  ⟨{e | MapsTo (originalSpatialError.curry e) univ (Metric.ball 0 (1 / 4))},
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ Metric.isOpen_ball).preimage
      originalSpatialError.curry.continuous⟩

theorem inclusion_mem_indexTwoSpatialNeighborhood :
    inclusionEmbedding2 ∈ indexTwoSpatialNeighborhood := by
  intro p _
  change p.2.1 - p.2.1 ∈ Metric.ball (0 : Spatial2) (1 / 4)
  simp

theorem indexTwoSpatialNeighborhood_error (e : indexTwoSpatialNeighborhood) (p : Source2) :
    ‖(e.1.1 p).2 - p.2.1‖ < 1 / 4 := by
  have h := e.property (mem_univ p)
  rw [Metric.mem_ball, dist_zero_right] at h
  exact h

private def planeCoordinates : (ℝ × ℝ) ≃ₗᵢ[ℝ] Spatial2 where
  toFun p := ![p.1, p.2]
  invFun p := (p 0, p 1)
  left_inv _ := rfl
  right_inv p := by funext i; fin_cases i <;> rfl
  map_add' _ _ := by funext i; fin_cases i <;> rfl
  map_smul' _ _ := by funext i; fin_cases i <;> rfl
  norm_map' p := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg p)).mpr fun i => by
        fin_cases i
        · exact norm_fst_le p
        · exact norm_snd_le p
    · rw [Prod.norm_def]
      exact max_le (norm_le_pi_norm ![p.1, p.2] 0) (norm_le_pi_norm ![p.1, p.2] 1)

abbrev AlphaTwoSource := AlphaInterval × PeriodCircle

def alphaTwo : C(AlphaTwoSource, Spatial2) :=
  ⟨fun p => planeCoordinates (alphaPlane p), planeCoordinates.continuous.comp alphaPlane.continuous⟩

theorem injective_alphaTwo : Injective alphaTwo :=
  planeCoordinates.injective.comp injective_alphaPlane

theorem alphaTwo_coordinate_bounds (p : AlphaTwoSource) (i : Fin 2) : |alphaTwo p i| < 4 := by
  fin_cases i
  · exact (alphaPlane_bounds p).1
  · exact (alphaPlane_bounds p).2

theorem alphaTwo_mem_cube (p : AlphaTwoSource) : alphaTwo p ∈ SpatialCube2 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)).mpr
    (fun i => by simpa only [Real.norm_eq_abs] using (alphaTwo_coordinate_bounds p i).le)

private theorem small_coordinate (x : Metric.closedBall (0 : Spatial2) 3) (i : Fin 2) :
    |x.1 i| ≤ 3 := by
  have hn : ‖x.1‖ ≤ 3 := by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property
  exact (norm_le_pi_norm x.1 i).trans hn

private theorem first_mem (x : Metric.closedBall (0 : Spatial2) 3) : x.1 0 ∈ alphaInterval := by
  have h := abs_le.mp (small_coordinate x 0)
  change -6 < x.1 0 ∧ x.1 0 < 6
  constructor <;> linarith [h.1, h.2]

def alphaTwoCentralInput : C(Metric.closedBall (0 : Spatial2) 3, AlphaTwoSource) :=
  ⟨fun x => (⟨x.1 0, first_mem x⟩, (x.1 1 : PeriodCircle)),
    (((continuous_apply 0).comp continuous_subtype_val).subtype_mk first_mem).prodMk
      ((AddCircle.continuous_mk' (8 : ℝ)).comp ((continuous_apply 1).comp continuous_subtype_val))⟩

theorem alphaTwo_central (x : Metric.closedBall (0 : Spatial2) 3) :
    alphaTwo (alphaTwoCentralInput x) = x.1 := by
  have h := alphaPlane_central (alphaTwoCentralInput x).1
    (small_coordinate x 0) (small_coordinate x 1)
  change alphaPlane (alphaTwoCentralInput x) = (x.1 0, x.1 1) at h
  change planeCoordinates (alphaPlane (alphaTwoCentralInput x)) = _
  rw [h]
  funext i
  fin_cases i <;> rfl

theorem isOpenEmbedding_alphaTwo : IsOpenEmbedding alphaTwo :=
  planeCoordinates.toHomeomorph.isOpenEmbedding.comp isOpenEmbedding_alphaPlane

def sideAlphaTwo : C(SidePair × AlphaTwoSource, Space2) :=
  ⟨fun p => (p.1, alphaTwo p.2), continuous_fst.prodMk (alphaTwo.continuous.comp continuous_snd)⟩

theorem injective_sideAlphaTwo : Injective sideAlphaTwo :=
  (injective_id : Injective (id : SidePair → SidePair)).prodMap injective_alphaTwo

theorem isOpenEmbedding_sideAlphaTwo : IsOpenEmbedding sideAlphaTwo :=
  Topology.IsOpenEmbedding.prodMap
    (show IsOpenEmbedding (id : SidePair → SidePair) from Topology.IsOpenEmbedding.id)
    isOpenEmbedding_alphaTwo

/-- The actual full four-dimensional sup-norm linear isometry. -/
def indexTwoCoordinates : ((ℝ × ℝ) × Spatial2) ≃ₗᵢ[ℝ] (Fin 4 → ℝ) where
  toFun p := ![p.1.1, p.1.2, p.2 0, p.2 1]
  invFun x := ((x 0, x 1), ![x 2, x 3])
  left_inv p := by
    apply Prod.ext
    · rfl
    · funext i; fin_cases i <;> rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' _ _ := by funext i; fin_cases i <;> rfl
  map_smul' _ _ := by funext i; fin_cases i <;> rfl
  norm_map' p := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg p)).mpr fun i => by
        fin_cases i
        · exact (norm_fst_le p.1).trans (norm_fst_le p)
        · exact (norm_snd_le p.1).trans (norm_fst_le p)
        · exact (norm_le_pi_norm p.2 0).trans (norm_snd_le p)
        · exact (norm_le_pi_norm p.2 1).trans (norm_snd_le p)
    · rw [Prod.norm_def, Prod.norm_def]
      apply max_le
      · exact max_le (norm_le_pi_norm ![p.1.1, p.1.2, p.2 0, p.2 1] 0)
          (norm_le_pi_norm ![p.1.1, p.1.2, p.2 0, p.2 1] 1)
      · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
          fin_cases i
          · exact norm_le_pi_norm ![p.1.1, p.1.2, p.2 0, p.2 1] 2
          · exact norm_le_pi_norm ![p.1.1, p.1.2, p.2 0, p.2 1] 3

/-- The same coordinate block carrier as the terminal's I={0,1}, before
identifying the two definitionally equal finite-set presentations. -/
def indexTwoCarrier : Set (Fin 4 → ℝ) := {x | |x 0| ≤ 1 ∧ |x 1| ≤ 1}

def indexTwoBlockHomeomorph : Space2 ≃ₜ indexTwoCarrier where
  toFun p := ⟨indexTwoCoordinates (((p.1.1 : ℝ), (p.1.2 : ℝ)), p.2),
    abs_le.mpr p.1.1.property, abs_le.mpr p.1.2.property⟩
  invFun x := ((⟨x.1 0, abs_le.mp x.property.1⟩, ⟨x.1 1, abs_le.mp x.property.2⟩),
    ![x.1 2, x.1 3])
  left_inv p := by
    apply Prod.ext
    · rfl
    · funext i; fin_cases i <;> rfl
  right_inv x := by apply Subtype.ext; funext i; fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.prodMk
    · exact (((continuous_apply 0).comp continuous_subtype_val).subtype_mk _).prodMk
        (((continuous_apply 1).comp continuous_subtype_val).subtype_mk _)
    · apply continuous_pi
      intro i
      fin_cases i
      · change Continuous (fun x : indexTwoCarrier => x.1 2)
        exact (continuous_apply 2).comp continuous_subtype_val
      · change Continuous (fun x : indexTwoCarrier => x.1 3)
        exact (continuous_apply 3).comp continuous_subtype_val

theorem isometry_indexTwoBlockHomeomorph : Isometry indexTwoBlockHomeomorph := by
  apply Isometry.of_dist_eq
  intro p q
  exact indexTwoCoordinates.isometry.dist_eq _ _

theorem indexTwoBlockHomeomorph_apply (p : Space2) :
    (indexTwoBlockHomeomorph p).1 = ![(p.1.1 : ℝ), (p.1.2 : ℝ), p.2 0, p.2 1] := rfl

theorem indexTwoBlockHomeomorph_boundary (p : Space2) :
    sideBoundary p.1 ↔
      |(indexTwoBlockHomeomorph p).1 0| = 1 ∨ |(indexTwoBlockHomeomorph p).1 1| = 1 := Iff.rfl

end EdwardsKirbyMultiHandle
