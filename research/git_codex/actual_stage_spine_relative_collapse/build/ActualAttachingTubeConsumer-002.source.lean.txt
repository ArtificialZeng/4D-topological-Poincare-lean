import ActualAttachingTubeMain

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageSpineRelativeCollapse
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualStageConnectingSpine CoreFramedTubeBridge
variable {n : ℕ}

/-- The center circle is exactly the parent endpoint of the already embedded
connecting mapping cylinder, with the original child circle clock. -/
theorem original_attaching_core_eq (sign : Fin n → Bool) (m : ℕ) (k : Fin n)
    (z : CoreCircle m) :
    (attachingCoreCircle sign m k z).val =
      ExplicitFiniteGeneratorTubes.coreCircle sign k (FiniteOuterCoordinates.circleCoordinate m z) := by
  change ExplicitFiniteGeneratorTubes.tube sign k
    (FiniteOuterCoordinates.torusCoordinates m (ExplicitFiniteGeneratorTubes.radius sign k)
      (ExplicitFiniteGeneratorTubes.radius_pos sign k) (z,GlobalPlumbingCore.normalZero)) = _
  rw [FiniteOuterCoordinates.torusCoordinates_core]
  rfl

theorem original_full_attach_in_chart (sign : Fin n → Bool) (m : ℕ) (k : Fin n)
    (R : ℝ) (hscope : univ ×ˢ closedBall (0 : Plane) R ⊆ originalOpenCoordinates sign k)
    (hR : ExplicitFiniteGeneratorTubes.radius sign k < R)
    (a : FiniteKinkPorts.OuterTorus m) :
    ∃ p : TubeCoordinates R,
      (widePositiveChart sign k R hscope p).val = explicitAttachMap sign (fun _ => m) k a := by
  let q := FiniteOuterCoordinates.torusCoordinates m (ExplicitFiniteGeneratorTubes.radius sign k)
    (ExplicitFiniteGeneratorTubes.radius_pos sign k) a
  refine ⟨(q.1,⟨q.2,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp q.2.2).trans_lt hR)⟩),?_⟩
  exact widePositiveChart_restrict sign k R hscope hR q.1 q.2

theorem original_connector_freeEnd_in_chart (sign : Fin n → Bool) (m : ℕ) (k : Fin n)
    (R : ℝ) (hscope : univ ×ˢ closedBall (0 : Plane) R ⊆ originalOpenCoordinates sign k)
    (hR : ExplicitFiniteGeneratorTubes.radius sign k < R) (z : CoreCircle m) :
    ∃ p : TubeCoordinates R,
      (widePositiveChart sign k R hscope p).val =
        connectorIn sign m k (MappingCylinderHomotopy.freeEnd (connectorProjection sign m k) z) := by
  rw [connectorIn_freeEnd]
  exact original_full_attach_in_chart sign m k R hscope hR _

/-- A genuine nonempty one-kink instance; the full original closed torus,
including its transverse boundary, lies in the resulting larger chart. -/
theorem one_kink_whole_seam_resident :
    ∃ (R : ℝ) (_hR : ExplicitFiniteGeneratorTubes.radius (fun _ : Fin 1 => false) 0 < R)
      (e : C(TubeCoordinates R,PositiveBoundary (fun _ : Fin 1 => false))),
      IsOpenEmbedding e ∧
      (∀ a : FiniteKinkPorts.OuterTorus 1, ∃ p,
        (e p).val = explicitAttachMap (fun _ : Fin 1 => false) (fun _ => 1) 0 a) ∧
      (∀ p, (e p).val ∉ range (FiniteChildOuterCollar.collar (fun _ : Fin 1 => false))) := by
  obtain ⟨R,hR,hs⟩ := exists_original_larger_radius (fun _ : Fin 1 => false) 0
  exact ⟨R,hR,widePositiveChart _ _ _ hs,isOpenEmbedding_widePositiveChart _ _ _ hs,
    original_full_attach_in_chart _ _ _ _ hs hR,wideBoundaryChart_avoids_collar _ _ _ hs⟩

end Poincare4D.ActualStageSpineRelativeCollapse
