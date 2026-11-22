import RGXStatements
import JointMeetingTarget

/-!
# T2 (Frozen): Row 10 Consumer Statements Migrated Directly to Canonical R4

Replaces the legacy R1/R2 inputs (`PlacementContract.SBDefiningData`,
`PlacementContractR2.SBDefiningData`, `PlacementContractR2.GeometricTower`,
`PlacementContractR2.SourcePlacement`) in:
- `lead_beta_design/source/ActualBetaDecomposition.lean` (l. 20), `ActualBetaRecognitionTarget.lean`,
  `ActualBetaCommonQuotientTarget.lean`
- `lead_joint_association/source/JointAssociationTarget.lean` (l. 62, 68-116)
- `lead_joint_association/source/JointMeetingTarget.lean` (l. 22-120)
by canonical R3/R4 types (`PlacementContractR3.SBDefiningData`, `PlacementContractR3.GeometricTower`,
`PlacementContractR4.SourcePlacementR4`). No backward adapter through the intrinsic equality is used.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
open scoped OnePoint ContinuousMap

namespace Poincare4D.ActualBetaDesignR4
open FiniteBranchingPlumbingTower PlacementContractR3 ActualBetaDesign

/-- R4 migration of `ActualBetaDesign.BetaPresentation`: takes `PlacementContractR3.SBDefiningData T`
directly. Image-level geometry only; the producer must identify `design` with `Φ(S(T))`. -/
structure BetaPresentationR4 {T : LevelTree} (D : SBDefiningData T) where
  design : Set D.K
  design_closed : IsClosed design
  frontier_in_design : D.positiveFrontier ⊆ design
  negative_in_design : range D.closedAttaching ⊆ design
  disk : ℕ → C(Disk, D.Retained)
  disk_embedding : ∀ n, IsEmbedding (disk n)
  disk_flat : ∀ n, BingShrinking.IsFlatTwoCell (range (disk n))
  disk_disjoint : Pairwise (fun n m => Disjoint (range (disk n)) (range (disk m)))
  disk_in_design : ∀ n z, (disk n z).val ∈ design
  cut : ℝ
  cut_pos : 0 < cut
  cut_lt : cut < FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks T)
  collar : C(ThreadingContract.OpenCollar T cut, D.Retained)
  collar_embedding : IsEmbedding collar
  collar_root : ∀ (a : CoreCassonTarget.OpenAttachingRegion T)
    (x : ThreadingContract.OpenCollar T cut),
    x.val = CoreCassonTarget.standardAttachingMap T a → (collar x).val = D.openAttaching a
  collar_in_design : ∀ x, (collar x).val ∈ design

namespace BetaPresentationR4
variable {T : LevelTree} {D : SBDefiningData T} (B : BetaPresentationR4 D)

def openDesign : Set D.Retained := {x | x.val ∈ B.design}
abbrev Unexplored := B.openDesignᶜ

def bareGap (x : B.Unexplored) : Set D.Retained :=
  closure (connectedComponentIn B.openDesignᶜ x.val)

def support : Set D.Retained :=
  (⋃ x : B.Unexplored, B.bareGap x) ∪ ⋃ n : ℕ, range (B.disk n)

def gapPlus (x : B.support) : Set D.Retained :=
  connectedComponentIn B.support x.val

def betaLabel (x : D.Retained) : ConnectedComponents B.support ⊕ D.Retained := by
  classical
  exact if hx : x ∈ B.support then Sum.inl (ConnectedComponents.mk ⟨x, hx⟩) else Sum.inr x

def betaSetoid : Setoid D.Retained := Setoid.ker B.betaLabel
abbrev Space := Quotient B.betaSetoid
def q : C(D.Retained, B.Space) := ⟨Quotient.mk _, continuous_quotient_mk'⟩

def compactBetaLabel (x : D.K) : B.Space ⊕ D.K := by
  classical
  exact if hx : x ∈ D.positiveFrontierᶜ then Sum.inl (B.q ⟨x, hx⟩) else Sum.inr x

def compactBetaSetoid : Setoid D.K := Setoid.ker B.compactBetaLabel
abbrev CompactQuotient := Quotient B.compactBetaSetoid
def compactQ : C(D.K, B.CompactQuotient) := ⟨Quotient.mk _, continuous_quotient_mk'⟩

def negativeFace (_B : BetaPresentationR4 D) : Set D.Retained := {x | x.val ∈ range D.openAttaching}
abbrev Interior := B.negativeFaceᶜ

def sphereBetaLabel : OnePoint B.Interior → OnePoint B.Space :=
  OnePoint.rec ∞ (fun x => ↑(B.q x.val))

def sphereBetaSetoid : Setoid (OnePoint B.Interior) := Setoid.ker B.sphereBetaLabel
abbrev SphereQuotient := Quotient B.sphereBetaSetoid
def sphereQ : C(OnePoint B.Interior, B.SphereQuotient) := ⟨Quotient.mk _, continuous_quotient_mk'⟩

end BetaPresentationR4

section BetaTargets
universe u v
variable {T : LevelTree} {D : SBDefiningData T} (B : BetaPresentationR4 D)

def betaCollarSeparationTargetR4 : Prop := Disjoint (range B.collar) B.support

def realizedBetaMapR4 {Y : Type v} [MetricSpace Y] (r : B.Space ≃ₜ Y) : C(D.Retained, Y) :=
  ⟨fun x => r (B.q x), r.continuous.comp B.q.continuous⟩

def actualBetaRecognitionTargetR4 {Y : Type v} [MetricSpace Y] (r : B.Space ≃ₜ Y) : Prop :=
  IsProperMap (realizedBetaMapR4 B r) ∧
    CollarEndpoint.RelativeMajorantApproximation (realizedBetaMapR4 B r) (range B.collar)

def betaSphereMapR4 (s : OnePoint B.Interior ≃ₜ DiagramSphere)
    (t : B.SphereQuotient ≃ₜ DiagramSphere) : C(DiagramSphere, DiagramSphere) :=
  ⟨fun x => t (B.sphereQ (s.symm x)),
    t.continuous.comp (B.sphereQ.continuous.comp s.symm.continuous)⟩

def betaSphereControlTargetR4 : Prop :=
  ∃ (s : OnePoint B.Interior ≃ₜ DiagramSphere) (t : B.SphereQuotient ≃ₜ DiagramSphere),
    (∀ δ : ℝ, 0 < δ → (LargeFiberValues (betaSphereMapR4 B s t) δ).Finite) ∧
    IsNowhereDense (SingularValues (betaSphereMapR4 B s t)) ∧
    ∃ C : Set DiagramSphere, IsClosed C ∧ Disjoint C (SingularValues (betaSphereMapR4 B s t)) ∧
      betaSphereMapR4 B s t (s ∞) ∈ C ∧
      ∀ x : B.Interior, x.val ∈ range B.collar → betaSphereMapR4 B s t (s ↑x) ∈ C

def actualBetaDesignIdentificationTargetR4 {Φ : Type u} [TopologicalSpace Φ]
    {Y : Type v} [TopologicalSpace Y] (designToY : C(Φ, Y))
    (designCollar : C(ThreadingContract.OpenCollar T B.cut, Φ)) : Prop :=
  ∃ g : C(Φ, D.Retained), IsEmbedding g ∧ range g = B.openDesign ∧
    (∀ x, g (designCollar x) = B.collar x) ∧
    ∃ r : B.Space ≃ₜ Y, ∀ z, r (B.q (g z)) = designToY z

def betaOnPlacementR4 {N X : Type u} [TopologicalSpace N] [TopologicalSpace X]
    {Q : LevelTree} {F : ThreadingContract.FramedTower N Q} (_P : ThreadingContract.OpenCassonPlacement F X)
    (model : X ≃ₜ D.Retained) {Y : Type v} [MetricSpace Y] (r : B.Space ≃ₜ Y) : C(X, Y) :=
  ⟨fun x => realizedBetaMapR4 B r (model x),
    (realizedBetaMapR4 B r).continuous.comp model.continuous⟩

def actualBetaToCommonQuotientTargetR4 {N X : Type u} [TopologicalSpace N] [TopologicalSpace X]
    {Q : LevelTree} {F : ThreadingContract.FramedTower N Q} (P : ThreadingContract.OpenCassonPlacement F X)
    (model : X ≃ₜ D.Retained) {Y : Type v} [MetricSpace Y]
    (qα : C(ThreadingContract.OpenHandle Q, Y)) : Prop :=
  ∃ r : B.Space ≃ₜ Y,
    IsQuotientMap (betaOnPlacementR4 B P model r) ∧
    IsProperMap (betaOnPlacementR4 B P model r) ∧
    CollarEndpoint.RelativeMajorantApproximation (betaOnPlacementR4 B P model r) (range P.collar) ∧
    ∀ x : ThreadingContract.OpenCollar Q F.cut, qα x.val = betaOnPlacementR4 B P model r (P.collar x)

end BetaTargets
end Poincare4D.ActualBetaDesignR4

namespace Poincare4D.JointAssociationR4
open FiniteBranchingPlumbingTower IdealAdapter IdealDesign IdealHandleModel ActualAlphaDesign
open PlacementContractR3 PlacementContractR4 JointAssociation ActualBetaDesignR4

/-- Continuous finite-stage inclusion into `D.K` for canonical R3/R4 defining data. -/
def finiteInKR4 {T : LevelTree} (D : SBDefiningData T) (m : ℕ) :
    C(PlacementContractR3.Stage T m, D.K) :=
  D.q.comp ⟨fun x => (D.finiteModel m x).val,
    continuous_subtype_val.comp (D.finiteModel m).continuous⟩

/-- R4 migration of `JointAssociation.GeometricAssociation`: sibling placements are canonical
`SourcePlacementR4` and all stages and defining records are R3/R4. -/
structure GeometricAssociationR4 {T : LevelTree} (O : OrderedAssociation T) (D : SBDefiningData T) where
  tower : ∀ e i, GeometricTower (O.packageTree e i) 5
  sibling : ∀ e i, SourcePlacementR4 (tower (e ++ [true]) i)
  siblingRoot : ∀ e i, PlacementContract.RootCoordinates (O.packageTree (e ++ [true]) i) (sibling e i).tree
  sibling_marking : ∀ e i a,
    (sibling e i).intoTower ((sibling e i).defining.closedAttaching ((siblingRoot e i).full a)) =
      rootMark (O.packageTree (e ++ [true]) i) 5 a
  sibling_tail : ∀ e i k,
    range (vertexPath (sibling e i).tree (6 * (k + 1))) =
      {p | vertexPath (O.trees (e ++ [false])) (startDepth (e ++ [false]))
        (O.rootOrder (e ++ [false]) (O.lowerIndex e i)) ++ p ∈
          pathDesignOf O.readout (e ++ [false] ++ List.replicate k true)}
  branchTree : (ℕ → Bool) → LevelTree
  branchData : ∀ c, SBDefiningData (branchTree c)
  branch_prefix : ∀ c n, PrefixMatches (branchTree c)
    (O.trees (JointAssociation.branchWord c n)) (blockDepth (JointAssociation.branchWord c n))
  branchRoot : ∀ c, PlacementContract.RootCoordinates T (branchTree c)
  intoK : ∀ c, C((branchData c).K, D.K)
  embedding : ∀ c, IsEmbedding (intoK c)
  packageInto : ∀ e i, C(PlacementContractR3.Stage (O.packageTree e i) 5, D.K)
  package_embedding : ∀ e i, IsEmbedding (packageInto e i)
  tailIntoBranch : ∀ e i, C((sibling e i).defining.K,
    (branchData (eventuallyTrue (e ++ [false]))).K)
  tail_embedding : ∀ e i, IsEmbedding (tailIntoBranch e i)
  sibling_commutes : ∀ e i x,
    packageInto (e ++ [true]) i ((sibling e i).intoTower x) =
      intoK (eventuallyTrue (e ++ [false])) (tailIntoBranch e i x)
  packageInStage : ∀ c n i, C(PlacementContractR3.Stage (O.packageTree (JointAssociation.branchWord c n) i) 5,
    PlacementContractR3.Stage (branchTree c) (6 * (n + 1) - 1))
  packageInStage_embedding : ∀ c n i, IsEmbedding (packageInStage c n i)
  package_commutes : ∀ c n i x,
    packageInto (JointAssociation.branchWord c n) i x =
      intoK c (finiteInKR4 (branchData c) (6 * (n + 1) - 1) (packageInStage c n i x))
  negative : ∀ c a, intoK c ((branchData c).closedAttaching ((branchRoot c).full a)) = D.closedAttaching a
  nesting : ∀ c d, CantorLE c d → range (intoK c) ⊆ range (intoK d)
  top_onto : range (intoK (fun _ => true)) = univ
  stageCompare : ∀ c d n, JointAssociation.branchWord c n = JointAssociation.branchWord d n →
    PlacementContractR3.Stage (branchTree c) (6 * (n + 1) - 1) ≃ₜ
      PlacementContractR3.Stage (branchTree d) (6 * (n + 1) - 1)
  common_stage : ∀ c d n h x,
    intoK c (finiteInKR4 (branchData c) (6 * (n + 1) - 1) x) =
      intoK d (finiteInKR4 (branchData d) (6 * (n + 1) - 1) (stageCompare c d n h x))
  frontier_overlap_control : ∀ c d n, c n ≠ d n →
    JointAssociation.branchWord c n = JointAssociation.branchWord d n →
    (intoK c '' (branchData c).positiveFrontier) ∩ (intoK d '' (branchData d).positiveFrontier) ⊆
      range ((intoK c).comp (finiteInKR4 (branchData c) (6 * (n + 1) - 1)))

/-- OPEN R4 geometric association producer from a supplied canonical `SourcePlacementR4`. -/
def geometricAssociationProducerTargetR4 {Q : LevelTree} {G : GeometricTower Q 5}
    (P : SourcePlacementR4 G) : Prop :=
  ∃ O : OrderedAssociation P.tree, Nonempty (GeometricAssociationR4 O P.defining)

def gapForR4 {T : LevelTree} {D : SBDefiningData T}
    (B : BetaPresentationR4 D) (j : ConnectedComponents B.Unexplored) : Set D.Retained :=
  B.bareGap (Quotient.out j)

/-- R4 migration of `JointAssociation.Meeting`: takes `PlacementContractR3.SBDefiningData T`
and `BetaPresentationR4 D` directly. -/
structure MeetingR4 {T : LevelTree} (O : OrderedAssociation T)
    (D : SBDefiningData T) (Y : Type) [MetricSpace Y] where
  θ : Word → List Step → ℝ × ℝ → ℝ
  admissible : AdmissibleDesign (pathDesignOf O.readout) θ
  B : BetaPresentationR4 D
  qA : C(IdealHandleModel.Handle, Y)
  alpha_exact : IsAlphaQuotient O.readout θ qA
  f : C(DesignSpace O.readout, Y)
  f_rep : ∀ a : designCarrier O.readout, f (designProjection O.readout a) = qA a.val
  g : C(DesignSpace O.readout, D.Retained)
  g_embedding : IsEmbedding g
  g_range : range g = B.openDesign
  r : B.Space ≃ₜ Y
  representative : ∀ z, r (B.q (g z)) = f z
  designLift : C(ThreadingContract.OpenCollar T B.cut, designCarrier O.readout)
  collar_protected : ∀ v, (designLift v).val ∈ protectedCollar
  collar_lift : ∀ v, g (designProjection O.readout (designLift v)) = B.collar v
  diskIndex : ℕ ≃ DiskIndex O.readout
  disk_carrier : ∀ j : DiskIndex O.readout, modelDisk θ j ⊆ designCarrier O.readout
  diskParam : ℕ → C(ActualBetaDesign.Disk, DesignSpace O.readout)
  diskParam_range : ∀ n, range (diskParam n) = designSubset O.readout (modelDisk θ (diskIndex n))
  disk_transport : ∀ n z, g (diskParam n z) = B.disk n z
  gapIndex : HoleIndex O.readout ≃ ConnectedComponents B.Unexplored
  hole_frontier_carrier : ∀ j, frontier (modelHole O.readout j) ⊆ designCarrier O.readout
  gap_frontier : ∀ j, g '' designSubset O.readout (frontier (modelHole O.readout j)) =
    frontier (gapForR4 B (gapIndex j))

namespace MeetingR4
variable {T : LevelTree} {O : OrderedAssociation T} {D : SBDefiningData T}
variable {Y : Type} [MetricSpace Y] (M : MeetingR4 O D Y)

def designCollar : C(ThreadingContract.OpenCollar T M.B.cut, DesignSpace O.readout) :=
  ⟨fun v => designProjection O.readout (M.designLift v),
    continuous_quot_mk.comp M.designLift.continuous⟩

def upperDiagonalControlTarget : Prop :=
  ∃ metric : MetricSpace D.K,
    metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace D.K) ∧
    ∃ cells : ℕ → C(closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, D.K),
      (∀ n, IsEmbedding (cells n)) ∧
      (letI := metric; ∀ ε : ℝ, 0 < ε → {n | ε ≤ Metric.diam (range (cells n))}.Finite) ∧
      ∀ n, (Subtype.val : D.Retained → D.K) ''
        (range (M.B.disk n) ∪ gapForR4 M.B (M.gapIndex (some (M.diskIndex n)))) ⊆ range (cells n)

def recognitionTarget : Prop := actualBetaRecognitionTargetR4 M.B M.r

structure ConsumerBinding {N X : Type} [TopologicalSpace N] [TopologicalSpace X]
    {Q : LevelTree} {F : ThreadingContract.FramedTower N Q}
    (P : ThreadingContract.OpenCassonPlacement F X) (model : X ≃ₜ D.Retained) where
  nu : ThreadingContract.OpenHandle Q ≃ₜ IdealHandleModel.Handle
  nu_base : ∀ z, (nu z).val.1 =
    ((4 / FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks Q) : ℝ) : ℂ) * z.1.val
  nu_normal : ∀ z, (nu z).val.2 = ((4 / GlobalSelfPlumbing.normalRadius : ℝ) : ℂ) * z.2.val
  delta : C(ThreadingContract.OpenCollar Q F.cut, ThreadingContract.OpenCollar T M.B.cut)
  collar_model : ∀ u, model (P.collar u) = M.B.collar (delta u)
  collar_coordinates : ∀ u, (M.designLift (delta u)).val = nu u.val

end MeetingR4

structure BranchBindingR4 {T : LevelTree} {O : OrderedAssociation T}
    {D : SBDefiningData T} (G : GeometricAssociationR4 O D)
    {Y : Type} [MetricSpace Y] (M : MeetingR4 O D Y) where
  sliceDomain : ∀ c, Set (G.branchData c).K
  slice_positive : ∀ c, sliceDomain c ⊆ (G.branchData c).positiveFrontier
  slice_retained : ∀ c x, x ∈ sliceDomain c → G.intoK c x ∈ D.positiveFrontierᶜ
  slice : ∀ c, C(sliceDomain c, DesignSpace O.readout)
  slice_embedding : ∀ c, IsEmbedding (slice c)
  slice_range : ∀ c, range (slice c) = frontierSlice O.readout c
  slice_agrees : ∀ c x, (M.g (slice c x)).val = G.intoK c x.val

/-- OPEN R4 joint association/meeting producer, taking canonical `SourcePlacementR4 G` directly. -/
def jointAssociationMeetingProducerTargetR4 {Q : LevelTree} {G : GeometricTower Q 5}
    (source : SourcePlacementR4 G)
    {N X : Type} [TopologicalSpace N] [TopologicalSpace X]
    {F : ThreadingContract.FramedTower N Q} (P : ThreadingContract.OpenCassonPlacement F X)
    (model : X ≃ₜ source.defining.Retained) : Prop :=
  ∃ O : OrderedAssociation source.tree, ∃ geometry : GeometricAssociationR4 O source.defining,
    ∃ (Y : Type) (_metric : MetricSpace Y) (M : MeetingR4 O source.defining Y),
      Nonempty (BranchBindingR4 geometry M) ∧ Nonempty (M.ConsumerBinding P model) ∧
        M.upperDiagonalControlTarget ∧ M.recognitionTarget

end Poincare4D.JointAssociationR4
