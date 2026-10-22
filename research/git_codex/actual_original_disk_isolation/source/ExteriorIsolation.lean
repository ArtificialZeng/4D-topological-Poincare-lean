import IsolationTarget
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


theorem p0_frontier : p0∈planeCoordinates ⁻¹' frontier lens := by
  simpa [p0] using ActualNativeTwistRoom.lower_center_frontier

theorem p0_mem : p0∈complexLens := by
  change planeCoordinates p0∈lens
  norm_num [p0,WholeWhitneyCollar.diam,lens]

theorem compact_complexLens : IsCompact complexLens := by
  have he : complexLens=planeCoordinates.symm '' lens := by
    ext z
    constructor
    · intro hz; exact ⟨planeCoordinates z,hz,planeCoordinates.symm_apply_apply z⟩
    · rintro ⟨p,hp,rfl⟩; simpa [complexLens] using hp
  rw [he]
  exact ActualCollarImmersionBridge.isCompact_lens.image planeCoordinates.symm.continuous

theorem beta_p0 (B : ProtectedGenericDisk W.collar F N) :
    B.beta p0=A.arcs.leftExtension (1/2) := by
  have h := B.left (⟨1/2,by norm_num⟩ : unitInterval)
  simpa [p0] using h

/-- Compact original exterior has no preimage of this fixed clean boundary value. -/
theorem original_exterior_isolation (B : ProtectedGenericDisk W.collar F N)
    (P : Set ℂ) (hP : IsOpen P) (hp : p0∈P) :
    ∃ U : Set X, IsOpen U ∧ B.beta p0∈U ∧ Disjoint U (B.beta '' (complexLens \ P)) := by
  have hk : IsCompact (complexLens \ P) := compact_complexLens.inter_right hP.isClosed_compl
  have him : IsClosed (B.beta '' (complexLens \ P)) := (hk.image B.smooth.continuous).isClosed
  have hnot : B.beta p0∉B.beta '' (complexLens \ P) := by
    rintro ⟨y,hy,he⟩
    have h := B.boundary_clean p0 p0_frontier y hy.1 he.symm
    exact hy.2 (h ▸ hp)
  refine ⟨(B.beta '' (complexLens \ P))ᶜ,him.isOpen_compl,hnot,?_⟩
  exact disjoint_compl_left

theorem exteriorIsolationTarget_holds :
    exteriorIsolationTarget (O:=O) (T:=T) (Q:=Q) (S:=S) (a:=a) (b:=b) := by
  intro A γL γR E W F N B P hP hp
  exact original_exterior_isolation B P hP hp
end Poincare4D.ActualOriginalDiskIsolation
