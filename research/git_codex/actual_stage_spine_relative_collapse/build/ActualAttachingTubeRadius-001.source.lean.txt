import ActualAttachingTubeTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageSpineRelativeCollapse
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteKinkGeneratorTubes
variable {n : ℕ}

/-- A compact entire closed tube inside an open coordinate domain admits a
strict increase of the radius; the original seam is not shrunk. -/
theorem exists_larger_radius {δ : ℝ} (hδ : 0 ≤ δ)
    {V : Set (loopCircle × Plane)} (hV : IsOpen V)
    (hclosed : univ ×ˢ closedBall (0 : Plane) δ ⊆ V) :
    ∃ R : ℝ, δ < R ∧ univ ×ˢ closedBall (0 : Plane) R ⊆ V := by
  obtain ⟨A,B,_,hB,hA,hδB,hAB⟩ :=
    generalized_tube_lemma isCompact_univ (isCompact_closedBall 0 δ) hV hclosed
  obtain ⟨ε,hε,hεB⟩ := (isCompact_closedBall (0 : Plane) δ).exists_thickening_subset_open hB hδB
  rw [thickening_closedBall hε hδ] at hεB
  refine ⟨δ + ε/2, by linarith, ?_⟩
  rintro ⟨z,w⟩ ⟨_,hw⟩
  apply hAB
  refine ⟨hA (mem_univ z), hεB ?_⟩
  rw [mem_ball_zero_iff]
  have hw' := mem_closedBall_zero_iff.mp hw
  linarith

def protectedOldInterior (sign : Fin n → Bool) (k : Fin n) :
    TubeCoordinates (ExplicitProtectedTube.radius (sign k)) → modelBoundary sign :=
  oldBoundaryInclusion sign k ∘ ExplicitProtectedTube.interiorTube (sign k)

theorem isOpenEmbedding_protectedOldInterior (sign : Fin n → Bool) (k : Fin n) :
    IsOpenEmbedding (protectedOldInterior sign k) :=
  (isOpenEmbedding_oldBoundaryInclusion sign k).comp
    (ExplicitProtectedTube.isOpenEmbedding_interiorTube (sign k))

def coordinateInclusion (R : ℝ) : TubeCoordinates R → loopCircle × Plane :=
  Prod.map id Subtype.val

theorem isOpenEmbedding_coordinateInclusion (R : ℝ) :
    IsOpenEmbedding (coordinateInclusion R) :=
  IsOpenEmbedding.id.prodMap isOpen_ball.isOpenEmbedding_subtypeVal

/-- The old periodic boundary chart, restricted by the actual common quotient
corridor, viewed as an open subset in its literal normal coordinates. -/
def originalOpenCoordinates (sign : Fin n → Bool) (k : Fin n) : Set (loopCircle × Plane) :=
  coordinateInclusion (ExplicitProtectedTube.radius (sign k)) ''
    (protectedOldInterior sign k ⁻¹' range (boundaryOldMap sign))

theorem isOpen_originalOpenCoordinates (sign : Fin n → Bool) (k : Fin n) :
    IsOpen (originalOpenCoordinates sign k) :=
  (isOpenEmbedding_coordinateInclusion _).isOpenMap _
    ((isOpenEmbedding_boundaryOldMap sign).isOpen_range.preimage
      (isOpenEmbedding_protectedOldInterior sign k).continuous)

theorem original_closed_tube_in_open (sign : Fin n → Bool) (k : Fin n) :
    univ ×ˢ closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k) ⊆
      originalOpenCoordinates sign k := by
  rintro ⟨z,w⟩ ⟨_,hw⟩
  have hwP : w ∈ ball (0 : Plane) (ExplicitProtectedTube.radius (sign k)) :=
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt
      (ExplicitFiniteGeneratorTubes.radius_lt sign k))
  refine ⟨(z,⟨w,hwP⟩), ?_, rfl⟩
  refine ⟨⟨ExplicitFiniteGeneratorTubes.coordinateLift sign k (z,⟨w,hw⟩),
    ExplicitFiniteGeneratorTubes.tube_mem_boundary sign k _⟩, ?_⟩
  apply Subtype.ext
  exact ExplicitFiniteGeneratorTubes.coordinateLift_spec sign k _

theorem exists_original_larger_radius (sign : Fin n → Bool) (k : Fin n) :
    ∃ R : ℝ, ExplicitFiniteGeneratorTubes.radius sign k < R ∧
      univ ×ˢ closedBall (0 : Plane) R ⊆ originalOpenCoordinates sign k :=
  exists_larger_radius (ExplicitFiniteGeneratorTubes.radius_pos sign k).le
    (isOpen_originalOpenCoordinates sign k) (original_closed_tube_in_open sign k)

end Poincare4D.ActualStageSpineRelativeCollapse
