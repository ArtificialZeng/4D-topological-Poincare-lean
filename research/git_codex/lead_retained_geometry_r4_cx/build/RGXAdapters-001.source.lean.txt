import RGXStatements
import JointMeetingTarget
import Mathlib.Geometry.Manifold.LocalDiffeomorph

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.PlacementContractR4
open FiniteBranchingPlumbingTower (LevelTree step)
open PlacementContractR3 (SBDefiningData GeometricTower)
open PlacementContractR3 (rootMark standardMark)

/-- Geometric comparison needed by the historical raw finite-stage fields.
The defining regions, quotient, and attaching parameters are inherited directly. -/
structure RawDefiningComparison {T : LevelTree} (D : SBDefiningData T) where
  zeroFraming : PlacementContract.ZeroFramingCalibration T
  spines : PlacementContract.SpineData T
  rawStage : ∀ n, PlacementContract.SmoothStage T n
  stage : ∀ n, letI := (rawStage n).charts; letI := (D.smoothStage n).charts
    Diffeomorph (𝓡∂ 4) (𝓡∂ 4) (FiniteBranchingPlumbingTower.Stage T n) (PlacementContractR3.Stage T n) ∞
  step_eq : ∀ n x, stage (n+1) (step T n x) =
    PlacementContractR3.stageMap T (Nat.le_succ n) (stage n x)
  root_eq : ∀ n a, stage n (Consumers.rootAttaching T n a) = rootMark T n a
  finite_ambient : ∀ n, letI := (D.smoothStage n).charts
    ContMDiff (𝓡∂ 4) 𝓘(ℝ,ℂ × ℂ) ∞
      (fun x : PlacementContractR3.Stage T n =>
        (((D.finiteModel n x).val.1 : ℂ),((D.finiteModel n x).val.2 : ℂ)))

def RawDefiningComparison.stageHomeomorph {T : LevelTree} {D : SBDefiningData T}
    (B : RawDefiningComparison D) (n : ℕ) :
    FiniteBranchingPlumbingTower.Stage T n ≃ₜ PlacementContractR3.Stage T n :=
  letI := (B.rawStage n).charts
  letI := (D.smoothStage n).charts
  (B.stage n).toHomeomorph

def _root_.Poincare4D.PlacementContractR3.SBDefiningData.toR1 {T : LevelTree} (D : SBDefiningData T) (B : RawDefiningComparison D) :
    PlacementContract.SBDefiningData T where
  infinite := D.infinite
  zeroFraming := B.zeroFraming
  spines := B.spines
  region := D.region
  slice := D.slice
  region_compact := D.compact
  region_nonempty := D.nonempty
  nested := D.nested
  disjoint := D.disjoint
  finiteModel n := (B.stageHomeomorph n).trans (D.finiteModel n)
  finite_coherent n x := by
    change (D.finiteModel (n+1) (B.stageHomeomorph (n+1) (step T n x))).val = (D.finiteModel n (B.stageHomeomorph n x)).val
    rw [show B.stageHomeomorph (n+1) (step T n x) =
      PlacementContractR3.stageMap T (Nat.le_succ n) (B.stageHomeomorph n x) from B.step_eq n x]
    exact D.finite_coherent n (B.stageHomeomorph n x)
  finite_root n a := by
    change (D.finiteModel n (B.stageHomeomorph n (Consumers.rootAttaching T n a))).val = standardMark _ a
    rw [show B.stageHomeomorph n (Consumers.rootAttaching T n a) = rootMark T n a from B.root_eq n a]
    exact D.finite_root n a
  smoothStage := B.rawStage
  exteriorCharts := D.exteriorCharts
  exteriorManifold := D.exteriorManifold
  finite_forward_smooth n := by
    let := (B.rawStage n).charts
    let := (D.smoothStage n).charts
    let := D.exteriorCharts n
    exact (D.finite_forward n).comp (B.stage n).contMDiff
  finite_inverse_smooth n := by
    let := (B.rawStage n).charts
    let := (D.smoothStage n).charts
    let := D.exteriorCharts n
    have hi := D.finite_inverse n
    have hs := (B.stage n).symm.contMDiff
    exact @ContMDiff.comp _ _ _ _ _ _ _ (𝓡∂ 4) _ _
      _ _ _ _ _ (𝓡∂ 4) _ _
      _ _ _ _ _ (𝓡∂ 4) _ _
      (D.exteriorCharts n) (D.smoothStage n).charts (B.rawStage n).charts _ ∞ _ hs hi
  finite_smooth n := by
    let := (B.rawStage n).charts
    let := (D.smoothStage n).charts
    let := D.exteriorCharts n
    exact (B.finite_ambient n).comp (B.stage n).contMDiff

theorem SBDefiningData.toR1_q {T : LevelTree} (D : SBDefiningData T) (B : RawDefiningComparison D) :
    (D.toR1 B).q = D.q := rfl

theorem SBDefiningData.toR1_positiveFrontier {T : LevelTree} (D : SBDefiningData T)
    (B : RawDefiningComparison D) : (D.toR1 B).positiveFrontier = D.positiveFrontier := rfl

theorem SBDefiningData.toR1_closedAttaching {T : LevelTree} (D : SBDefiningData T)
    (B : RawDefiningComparison D) : (D.toR1 B).closedAttaching = D.closedAttaching := rfl

theorem SBDefiningData.toR1_openAttaching {T : LevelTree} (D : SBDefiningData T)
    (B : RawDefiningComparison D) : (D.toR1 B).openAttaching = D.openAttaching := rfl

/-- The old placement constructor requires this equality when reusing the
R4 charts and the R4 smooth regular embedding on the very same set. -/
def OffLimitIsIntrinsic {T : LevelTree} (D : SBDefiningData T) : Prop :=
  (D.q '' D.limitSet)ᶜ = {x | ∃ c : OpenPartialHomeomorph (EuclideanHalfSpace 4) D.K, x ∈ c.target}

/-- The R2 source uses raw stages at both ends of the map and additionally
stores smooth stage certificates and an intrinsic regularity equality. -/
structure RawSourceComparison {Q : LevelTree} {G : GeometricTower Q 5}
    (S : SourcePlacementR4 G) (G₂ : PlacementContractR2.GeometricTower Q 5) where
  defining : RawDefiningComparison S.defining
  certifiedStages : ∀ n, PlacementContractR2.SmoothStage S.tree n
  charts_eq : ∀ n, (certifiedStages n).charts = (defining.rawStage n).charts
  stage : letI := G.smoothStage.charts; letI := G₂.smoothStage.charts
    Diffeomorph (𝓡∂ 4) (𝓡∂ 4) (PlacementContractR3.Stage Q 5) (FiniteBranchingPlumbingTower.Stage Q 5) ∞
  root_eq : ∀ a, stage (rootMark Q 5 a) = Consumers.rootAttaching Q 5 a
  boundary_eq : stage '' PlacementContractR3.physicalBoundary Q 5 = FiniteBranchingPlumbingTower.physicalBoundary Q 5
  source_spine_eq : ∀ j : Fin 4, (defining.stageHomeomorph 5) ''
    PlacementContract.lowerSpine S.tree defining.spines 5 ⟨j.val,by omega⟩ =
    PlacementContractR3.lowerSpine S.defining.spines ⟨j.val,by omega⟩
  target_spine_eq : ∀ j : Fin 4, stage '' PlacementContractR3.lowerSpine G.spines ⟨j.val,by omega⟩ =
    PlacementContractR2.lowerSpine G₂.spines ⟨j.val,by omega⟩

def RawSourceComparison.stageHomeomorph {Q : LevelTree} {G : GeometricTower Q 5}
    {S : SourcePlacementR4 G} {G₂ : PlacementContractR2.GeometricTower Q 5}
    (B : RawSourceComparison S G₂) :
    PlacementContractR3.Stage Q 5 ≃ₜ FiniteBranchingPlumbingTower.Stage Q 5 :=
  letI := G.smoothStage.charts
  letI := G₂.smoothStage.charts
  B.stage.toHomeomorph

def RawSourceComparison.definingR2 {Q : LevelTree} {G : GeometricTower Q 5}
    {S : SourcePlacementR4 G} {G₂ : PlacementContractR2.GeometricTower Q 5}
    (B : RawSourceComparison S G₂) : PlacementContractR2.SBDefiningData S.tree where
  toSBDefiningData := S.defining.toR1 B.defining
  certifiedStages := B.certifiedStages
  charts_eq := B.charts_eq

private theorem smoothEmbedding_diffeomorph_comp {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace 4) X] [ChartedSpace (EuclideanHalfSpace 4) Y]
    [ChartedSpace (EuclideanHalfSpace 4) Z] [IsManifold (𝓡∂ 4) ∞ X]
    [IsManifold (𝓡∂ 4) ∞ Y] [IsManifold (𝓡∂ 4) ∞ Z]
    {f : X → Y} (hf : PlacementContractR2.SmoothEmbedding4 f)
    (e : Diffeomorph (𝓡∂ 4) (𝓡∂ 4) Y Z ∞) :
    PlacementContractR2.SmoothEmbedding4 (fun x => e (f x)) := by
  refine ⟨e.contMDiff.comp hf.1, e.toHomeomorph.isEmbedding.comp hf.2.1, fun x => ?_⟩
  have he := e.isLocalDiffeomorph (f x)
  change Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (e ∘ f) x)
  rw [mfderiv_comp x (he.contMDiffAt.mdifferentiableAt (by simp))
    (hf.1.contMDiffAt.mdifferentiableAt (by simp))]
  exact (he.mfderivToContinuousLinearEquiv (by simp)).injective.comp (hf.2.2 x)

def SourcePlacementR4.toR2 {Q : LevelTree} {G : GeometricTower Q 5}
    (S : SourcePlacementR4 G) {G₂ : PlacementContractR2.GeometricTower Q 5}
    (B : RawSourceComparison S G₂) (h : OffLimitIsIntrinsic S.defining) :
    PlacementContractR2.SourcePlacement G₂ where
  tree := S.tree
  defining := B.definingR2
  retainedGeometry := {
    hausdorff := S.geometry.hausdorff
    retained_dense := S.geometry.dense
    endPoint := S.geometry.endPoint
    openAttaching_mem := S.geometry.attaching_mem
    retainedCharts := S.geometry.charts
    retainedManifold := S.geometry.manifold
    regular := S.geometry.regular
    regular_eq := S.geometry.regular_eq.trans h
    retained_regular := S.geometry.retained_regular
    regularCharts := S.geometry.regularCharts
    regularManifold := S.geometry.regularManifold
    retained_inclusion_smooth := S.geometry.retained_smooth }
  intoTower := (⟨B.stageHomeomorph, B.stageHomeomorph.continuous⟩ : C(_, _)).comp S.intoTower
  embedding := B.stageHomeomorph.isEmbedding.comp S.embedding
  negative_eq := by
    change (B.stageHomeomorph ∘ S.intoTower) '' range S.defining.closedAttaching = range (Consumers.rootAttaching Q 5)
    calc
      _ = B.stageHomeomorph '' (S.intoTower '' range S.defining.closedAttaching) := by
        simp only [Set.image_image, Function.comp_def]
      _ = B.stageHomeomorph '' range (rootMark Q 5) := by rw [S.negative_eq]
      _ = _ := by rw [← Set.range_comp]; exact congrArg range (funext B.root_eq)
  boundary_meet := by
    change range (B.stageHomeomorph ∘ S.intoTower) ∩ FiniteBranchingPlumbingTower.physicalBoundary Q 5 =
      range (Consumers.rootAttaching Q 5)
    have hboundary : B.stageHomeomorph '' PlacementContractR3.physicalBoundary Q 5 =
        FiniteBranchingPlumbingTower.physicalBoundary Q 5 := B.boundary_eq
    rw [Set.range_comp, ← hboundary, ← Set.image_inter B.stageHomeomorph.injective, S.boundary_meet,
      ← Set.range_comp]
    exact congrArg range (funext B.root_eq)
  stage_frontier := by
    change frontier (range (B.stageHomeomorph ∘ S.intoTower)) =
      (B.stageHomeomorph ∘ S.intoTower) '' S.defining.positiveFrontier
    calc
      _ = B.stageHomeomorph '' frontier (range S.intoTower) := by
        rw [Set.range_comp, B.stageHomeomorph.image_frontier]
      _ = B.stageHomeomorph '' (S.intoTower '' S.defining.positiveFrontier) := by rw [S.stage_frontier]
      _ = _ := by simp only [Set.image_image, Function.comp_def]
  four_spines j := by
    let f := fun x => (S.defining.finiteModel 5 x).val
    let L := PlacementContract.lowerSpine S.tree B.defining.spines 5 ⟨j.val,by omega⟩
    change (B.stageHomeomorph ∘ S.intoTower) '' (S.defining.q '' ((f ∘ B.defining.stageHomeomorph 5) '' L)) = _
    have hsource : (f ∘ B.defining.stageHomeomorph 5) '' L =
        f '' (B.defining.stageHomeomorph 5 '' L) := by simp only [Set.image_image, Function.comp_def]
    have hspine : B.defining.stageHomeomorph 5 '' L =
        PlacementContractR3.lowerSpine S.defining.spines ⟨j.val,by omega⟩ := B.source_spine_eq j
    rw [hsource, hspine]
    calc
      _ = B.stageHomeomorph '' (S.intoTower '' (S.defining.q '' (f ''
          PlacementContractR3.lowerSpine S.defining.spines ⟨j.val,by omega⟩))) := by
        simp only [Set.image_image, Function.comp_def]
      _ = B.stageHomeomorph '' PlacementContractR3.lowerSpine G.spines ⟨j.val,by omega⟩ := by
        rw [show S.intoTower '' (S.defining.q '' (f ''
          PlacementContractR3.lowerSpine S.defining.spines ⟨j.val,by omega⟩)) =
          PlacementContractR3.lowerSpine G.spines ⟨j.val,by omega⟩ from S.four_spines j]
      _ = _ := B.target_spine_eq j
  smooth_retained := by
    let := S.geometry.charts
    let := G.smoothStage.charts
    let := G₂.smoothStage.charts
    let := S.geometry.manifold
    let := G.smoothStage.manifold
    let := G₂.smoothStage.manifold
    exact smoothEmbedding_diffeomorph_comp S.smooth_retained B.stage
  smooth_regular := by
    let := S.geometry.regularCharts
    let := G.smoothStage.charts
    let := G₂.smoothStage.charts
    let := S.geometry.regularManifold
    let := G.smoothStage.manifold
    let := G₂.smoothStage.manifold
    exact smoothEmbedding_diffeomorph_comp S.smooth_regular B.stage

def geometricAssociationProducerTargetR4 {Q : LevelTree} {G : GeometricTower Q 5}
    (S : SourcePlacementR4 G) {G₂ : PlacementContractR2.GeometricTower Q 5}
    (B : RawSourceComparison S G₂) (_h : OffLimitIsIntrinsic S.defining) : Prop :=
  ∃ O : JointAssociation.OrderedAssociation S.tree, Nonempty (JointAssociation.GeometricAssociation O B.definingR2)

theorem geometricAssociationProducerTargetR4_iff {Q : LevelTree} {G : GeometricTower Q 5}
    (S : SourcePlacementR4 G) {G₂ : PlacementContractR2.GeometricTower Q 5}
    (B : RawSourceComparison S G₂) (h : OffLimitIsIntrinsic S.defining) :
    geometricAssociationProducerTargetR4 S B h ↔ JointAssociation.geometricAssociationProducerTarget (S.toR2 B h) :=
  Iff.rfl

def jointAssociationMeetingProducerTargetR4 {Q : LevelTree} {G : GeometricTower Q 5}
    (S : SourcePlacementR4 G) {G₂ : PlacementContractR2.GeometricTower Q 5}
    (B : RawSourceComparison S G₂) (h : OffLimitIsIntrinsic S.defining)
    {N X : Type} [TopologicalSpace N] [TopologicalSpace X]
    {F : ThreadingContract.FramedTower N Q} (P : ThreadingContract.OpenCassonPlacement F X)
    (model : X ≃ₜ S.defining.Retained) : Prop :=
  JointAssociation.jointAssociationMeetingProducerTarget (S.toR2 B h) P model

/-- The real beta compact quotient isolates each point of the original R4
positive frontier, with beta data interpreted over the same quotient. -/
theorem compact_frontier_singletonR4 {Q : LevelTree} {G : GeometricTower Q 5}
    (S : SourcePlacementR4 G) (A : RawDefiningComparison S.defining)
    (B : ActualBetaDesign.BetaPresentation (S.defining.toR1 A))
    {x y : S.defining.K} (hx : x ∈ S.defining.positiveFrontier)
    (h : B.compactQ x = B.compactQ y) : x = y :=
  B.compact_frontier_singleton hx h

end Poincare4D.PlacementContractR4
