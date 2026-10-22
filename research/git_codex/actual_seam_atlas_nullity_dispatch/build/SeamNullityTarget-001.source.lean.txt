import SeamAtlas

/-! Frozen next geometric producer, not a proof. All spaces and the radial map
are the original corrected block model. No W-contained nullity input. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSeamAtlasNullityDispatch
open Set Metric Topology unitInterval Function
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Plane normalRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian
open ThreeStageSmoothAtlas

/-- The explicit contraction already used by `depthTwoLoop_null`, before any
change of codomain. Its time-zero boundary is the ORIGINAL corrected longitude. -/
def depthTwoRadial (T : LevelTree) (u : Vertex T 2) (p : I × loopCircle) : BlockUnion T :=
  blockIn T 2 u (FiniteNormalPushOff.jointPush (T.sign 2 u)
    (shrinkSource _ p.1
      ⟨((depthTwoMark T u p.2).1 : Plane), sphere_subset_closedBall (depthTwoMark T u p.2).1.2⟩,
     shrinkNormal p.1 (depthTwoMark T u p.2).2))

/-- First real geometric leaf: both strict bounds imply actual block interior,
including the local plumbing pieces and their port interfaces. -/
def pushOffInteriorTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (x : FiniteKinkCore.SourceDisk n)
    (w : GlobalPlumbingPushOff.NormalDisk),
    ‖(x : Plane)‖ < FiniteKinkPorts.outerRadius n → ‖(w : Plane)‖ < normalRadius →
      FiniteNormalPushOff.jointPush sign (x, w) ∈ blockInterior sign

/-- Same explicit map, SAME `saSet T v`, all times including both endpoints.
The existence part requires genuine continuity in the subtype topology. -/
def depthTwoContractionInSeamTarget : Prop :=
  ∀ (T : LevelTree) (v : Vertex T 1) (u : Vertex T 2), (T.children 1 u).1 = v →
    (∀ p : I × loopCircle,
      ∃ hp : depthTwoRadial T u p ∈ threeStagePrefix T \ lowSpine T,
        (⟨depthTwoRadial T u p, hp⟩ : ThreeStageLowSpineComplement T) ∈ saSet T v) ∧
    ∃ F : C(I × loopCircle, saSet T v),
      (∀ p, saVal T v (F p) = depthTwoRadial T u p) ∧
      (∀ θ, saVal T v (F (0, θ)) = (depthTwoLoop T u θ).val) ∧
      ∀ θ, F (1, θ) = F (1, 0)

/-- Final desired cut-loop statement, frozen for interface diagnosis only.
Its feasibility in the present footprint is NOT established by the leaf above. -/
def originalMarkedCutNullityGoal : Prop :=
  ∀ (T : LevelTree), CoreCassonTarget.NoTerminalVertices T →
    ∀ (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (β : Circle),
      ∃ H : C(I × Circle, saSet T v),
        (∀ z, saVal T v (H (0, z)) = TorusNeighborhood.innerTorPoint T v j (z, β)) ∧
        ∀ z, H (1, z) = H (1, 1)
end Poincare4D.ActualSeamAtlasNullityDispatch
#print Poincare4D.ActualSeamAtlasNullityDispatch.depthTwoRadial
#print Poincare4D.ActualSeamAtlasNullityDispatch.pushOffInteriorTarget
#print Poincare4D.ActualSeamAtlasNullityDispatch.depthTwoContractionInSeamTarget
#print Poincare4D.ActualSeamAtlasNullityDispatch.originalMarkedCutNullityGoal
