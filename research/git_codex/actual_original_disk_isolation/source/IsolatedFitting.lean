import ExteriorIsolation
import CollarReadout
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalDiskIsolation
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
open ActualNativeTwistFitting
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set ActualBoundaryTwistStrip.Plane}
  {B : ProtectedGenericDisk W.collar F N}


/-- Produce the SAME room, isolator, scale and both signed patches internally. -/
theorem isolatedFittingTarget_holds :
    isolatedFittingTarget (O:=O) (T:=T) (Q:=Q) (S:=S) (a:=a) (b:=b) := by
  intro A γL γR E W F N B
  obtain ⟨room⟩ := ActualNativeTwistRoomFull.native_room A γL γR E W F N B
  have hc : room.chart ActualNativeTwistRoom.center=B.beta p0 :=
    room.center_value.trans (beta_p0 B).symm
  have hread := collarReadout_holds room
  obtain ⟨U,hU,hp,hdis⟩ := original_exterior_isolation B (sourcePatch room.delta) hread.1 hread.2.1
  have hcenter : room.chart ActualNativeTwistRoom.center∈U := by rw [hc]; exact hp
  obtain ⟨τ,h0,h1,ht,hpτ,hpg,hpn,hpc,ε,V,hfit,hlaws,hgerm⟩ :=
    fullNativeTwistFittingTarget_holds room U hU hcenter
  refine ⟨room,hc,hread,U,hU,hp,hdis,τ,h0,h1,ht,hpτ,hpg,hpn,hpc,ε,V,hfit,hlaws,hgerm,?_,?_⟩
  · intro q hq
    refine ⟨?_,?_⟩
    · simpa only [sourcePatch,oldSource,sourceReadout_original,Set.mem_ofPred_eq] using hgerm.1 q hq
    · simp only [oldSource,sourceReadout_original]
  · intro sg q hq y hy he
    have hpatch : nativePatch room τ ε sg q∈U := (hfit.2.2.2.2.2.1 q hq).2 sg
    exact Set.disjoint_left.mp hdis hpatch ⟨y,hy,he.symm⟩
end Poincare4D.ActualOriginalDiskIsolation
