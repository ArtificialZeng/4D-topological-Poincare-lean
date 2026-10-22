import StrictHoleEndpoints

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

/-- The actual original hole loop, reconstructed with its strict saSet range. -/
def holeLoopInSeam (T : LevelTree) (v : Vertex T 1) (a : Label (T.kinkCount 1 v)) :
    C(loopCircle,saSet T v) :=
  ⟨fun θ => strictHoleHomotopy T v a.1 a.2 (0,θ),
    (strictHoleHomotopy T v a.1 a.2).continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem originalHoleNullityInSeamTarget_holds : originalHoleNullityInSeamTarget := by
  intro T hT v a
  obtain ⟨j,b⟩ := a
  obtain ⟨α,β,k,hk,he⟩ := strictHoleHomotopy_one T v j b
  obtain ⟨G,hG0,hG1⟩ := interiorChildLineNullity_holds T hT v j α β k hk
  let L : C(loopCircle,saSet T v) :=
    ⟨fun θ => strictHoleHomotopy T v j b (1,θ),
      (strictHoleHomotopy T v j b).continuous.comp (continuous_const.prodMk continuous_id)⟩
  let A : ContinuousMap.Homotopy (holeLoopInSeam T v (j,b)) L := {
    toContinuousMap := strictHoleHomotopy T v j b
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl }
  let B : ContinuousMap.Homotopy L (ContinuousMap.const _ (G (1,0))) := {
    toContinuousMap := G
    map_zero_left := fun θ => by
      apply Subtype.ext
      apply Subtype.ext
      exact (hG0 θ).trans (he θ).symm
    map_one_left := hG1 }
  let H := A.trans B
  refine ⟨H.toContinuousMap,?_,?_⟩
  · intro θ
    exact (congrArg (saVal T v) (H.apply_zero θ)).trans (strictHoleHomotopy_zero T v j b θ)
  · intro θ
    exact (H.apply_one θ).trans (H.apply_one 0).symm

/-- Same-saSet nullity for the literal reconstructed loop; used to PRODUCE
new hole fillings in saSet, never to retype old opaque holeFill. -/
theorem holeLoopInSeam_null (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (v : Vertex T 1) (a : Label (T.kinkCount 1 v)) : (holeLoopInSeam T v a).Nullhomotopic := by
  obtain ⟨H,h0,h1⟩ := originalHoleNullityInSeamTarget_holds T hT v a
  exact ⟨H (1,0),⟨{
    toContinuousMap := H
    map_zero_left := fun θ => by
      apply Subtype.ext
      apply Subtype.ext
      exact (h0 θ).trans (strictHoleHomotopy_zero T v a.1 a.2 θ).symm
    map_one_left := h1 }⟩⟩

end Poincare4D.ActualIncomingLongitudeRange
