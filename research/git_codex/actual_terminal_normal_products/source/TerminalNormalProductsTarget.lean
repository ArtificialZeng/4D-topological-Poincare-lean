import PositiveStageCollarMain
import TerminalAnnularShadowsMain

/-! Actual ambient open normal products of the original positive-time annuli.
All parameters and original tube markings are retained. No smooth or prescribed
Whitney framing is asserted. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTerminalNormalProducts
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageConnectingSpine
open ActualFiniteStageMappingCylinder ActualFiniteStageRays ActualStageBoundaryLayers
open ActualPositiveStageCollar ActualTerminalAnnularShadows

abbrev NormalDisk (T : LevelTree) (N : ℕ) (i : TerminalPort T N) :=
  ball (0 : Plane) (ExplicitFiniteGeneratorTubes.radius (T.sign N i.1) i.2)

def normalZero (T : LevelTree) (N : ℕ) (i : TerminalPort T N) : NormalDisk T N i :=
  ⟨0,mem_ball_self (ExplicitFiniteGeneratorTubes.radius_pos (T.sign N i.1) i.2)⟩

def originalTubePoint (T : LevelTree) (N : ℕ) (i : TerminalPort T N)
    (p : loopCircle × NormalDisk T N i) : Stage T N :=
  stageBlock T N N le_rfl i.1 (ExplicitFiniteGeneratorTubes.tube (T.sign N i.1) i.2
    (p.1,⟨p.2.val,ball_subset_closedBall p.2.property⟩))

def thicken (T : LevelTree) (N : ℕ) (i : TerminalPort T N)
    (E : C(loopCircle × NormalDisk T N i, PositiveBoundary T N)) :
    C((loopCircle × NormalDisk T N i) × PositiveTime,Stage T N) :=
  (positiveRay T N).comp (E.prodMap (ContinuousMap.id PositiveTime))

structure TerminalNormalProducts (T : LevelTree) (N : ℕ) where
  tube : ∀ i : TerminalPort T N, C(loopCircle × NormalDisk T N i, PositiveBoundary T N)
  marked : ∀ i p, (tube i p).val = originalTubePoint T N i p
  ambient_open : ∀ i, IsOpenEmbedding (thicken T N i (tube i))
  top_marked : ∀ i p, thicken T N i (tube i) (p,⟨1,by norm_num⟩) = originalTubePoint T N i p
  normal_zero : ∀ i z t, thicken T N i (tube i) ((z,normalZero T N i),t) =
    actualRay T N (originalCircle T N i z,t.val)
  annulus : ∀ i (r s : I) (hr : 0 < r) (hrs : r < s) (p : loopCircle × I),
    thicken T N i (tube i)
      ((p.1,normalZero T N i),⟨Icc.convexComb r s p.2,clock_ne_zero hr hrs.le p.2⟩) =
      shadow T N (originalCircle T N i) r s p
  avoids_negative : ∀ i p, thicken T N i (tube i) p ∉ negativeFace T N
  avoids_spine : ∀ i p, thicken T N i (tube i) p ∉ connectingSpine T N
  disjoint : ∀ i j, i ≠ j →
    Disjoint (range (thicken T N i (tube i))) (range (thicken T N j (tube j)))

def terminalNormalProductsTarget : Prop :=
  ∀ (T : LevelTree) (N : ℕ), Nonempty (TerminalNormalProducts T N)

end Poincare4D.ActualTerminalNormalProducts
#print axioms Poincare4D.ActualTerminalNormalProducts.terminalNormalProductsTarget
