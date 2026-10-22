import InsidePCollision
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualTwistIncidenceLedger
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
open ActualNativeTwistFitting ActualOriginalDiskIsolation ActualTwistInsertionDispatch
open CleanSphereArcs ActualWhitneyCircle SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries SignedWhitneyFillings
open ActualTwistIncidenceNextSpec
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


theorem other_sheet_range (g : C(CleanSphereArcs.SphereTwo,X))
    (hg : ∀ u,g u=normalSlice Q S b (cellBoundary3Sphere.symm u)) :
    range (normalSlice Q S b)=range g := by
  ext x
  constructor
  · rintro ⟨q,rfl⟩
    refine ⟨cellBoundary3Sphere q,?_⟩
    rw [hg,cellBoundary3Sphere.symm_apply_apply]
  · rintro ⟨u,rfl⟩
    exact ⟨cellBoundary3Sphere.symm u,(hg u).symm⟩

theorem other_sheet_closed (g : C(CleanSphereArcs.SphereTwo,X))
    (hg : ∀ u,g u=normalSlice Q S b (cellBoundary3Sphere.symm u)) :
    IsClosed (range (normalSlice Q S b)) := by
  rw [other_sheet_range g hg]
  exact (isCompact_range g.continuous).isClosed

/-- Both isolations precede the ONE fitting of both signs. -/
theorem retainedSignedIsolationLedgerTarget_holds :
    retainedSignedIsolationLedgerTarget (O:=O) (T:=T) (Q:=Q) (S:=S) (a:=a) (b:=b) := by
  intro A γL γR E W F N B f g mate sign P D hG p hleft hright hg
  obtain ⟨room⟩ := ActualNativeTwistRoomFull.native_room A γL γR E W F N B
  have hc : room.chart ActualNativeTwistRoom.center=B.beta ActualOriginalDiskIsolation.p0 :=
    room.center_value.trans (beta_p0 B).symm
  have hread := collarReadout_holds room
  obtain ⟨U0,hU0,hp0,hdis0⟩ := original_exterior_isolation B (sourcePatch room.delta) hread.1 hread.2.1
  have hnot : B.beta ActualOriginalDiskIsolation.p0∉range (normalSlice Q S b) := by
    rw [beta_p0 B]
    exact retainedSignedMidpointTarget_holds X r s O T Q S a b A f g mate sign P D hG p hleft hright hg
  let U : Set X := U0 ∩ (range (normalSlice Q S b))ᶜ
  have hU : IsOpen U := hU0.inter (other_sheet_closed g hg).isOpen_compl
  have hp : B.beta ActualOriginalDiskIsolation.p0∈U := ⟨hp0,hnot⟩
  have hdis : Disjoint U (B.beta '' (ActualOriginalDiskIsolation.complexLens \ sourcePatch room.delta)) :=
    hdis0.mono_left inter_subset_left
  have hother : Disjoint U (range (normalSlice Q S b)) := by
    exact Set.disjoint_left.mpr (fun _ hx hy=>hx.2 hy)
  have hcenter : room.chart ActualNativeTwistRoom.center∈U := by rw [hc]; exact hp
  obtain ⟨τ,h0,h1,ht,hpτ,hpg,hpn,hpc,ε,V,hfit,hlaws,hgerm⟩ :=
    fullNativeTwistFittingTarget_holds room U hU hcenter
  have hsource : ∀ q∈V,planeCoordinates.symm (oldSource τ ε q)∈sourcePatch room.delta ∧
      sourceReadout (planeCoordinates.symm (oldSource τ ε q))=(ε*q.2,time τ ε q) := by
    intro q hq
    refine ⟨?_,?_⟩
    · simpa only [sourcePatch,oldSource,sourceReadout_original,Set.mem_ofPred_eq] using hgerm.1 q hq
    · simp only [oldSource,sourceReadout_original]
  refine ⟨room,hc,hread,U,hU,hp,hdis,hother,τ,h0,h1,ht,hpτ,hpg,hpn,hpc,ε,V,hfit,hlaws,hgerm,hsource,?_⟩
  intro sg q hq
  have hpatch : nativePatch room τ ε sg q∈U := (hfit.2.2.2.2.2.1 q hq).2 sg
  refine ⟨fun hy=>Set.disjoint_left.mp hother hpatch hy,?_⟩
  intro z hz
  by_cases hzin : z∈sourcePatch room.delta
  · exact insidePCollisionTarget_holds room U τ ε V hfit sg q hq z hzin
  · constructor
    · intro he
      exact (Set.disjoint_left.mp hdis hpatch ⟨z,⟨hz,hzin⟩,he.symm⟩).elim
    · intro he
      apply False.elim
      apply hzin
      rw [he.1]
      exact (hsource q (hfit.2.2.1 hq)).1
end Poincare4D.ActualTwistIncidenceLedger
