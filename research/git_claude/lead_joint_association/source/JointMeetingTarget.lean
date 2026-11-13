import JointAssociationTarget

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.JointAssociation
open FiniteBranchingPlumbingTower IdealDesign IdealHandleModel ActualAlphaDesign

abbrev DiskIndex (S : CantorTreeCode) := Σ e : Word, {p : List Step // p ∈ pathDesignOf S e}
abbrev HoleIndex (S : CantorTreeCode) := Option (DiskIndex S)

def modelDisk {S : CantorTreeCode} (θ : Word → List Step → ℝ × ℝ → ℝ) (j : DiskIndex S) : Set Handle :=
  designChart '' {x : DesignAnnular | x.val ∈ placedDisk j.2.val (θ j.1 j.2.val)}

def modelHole (S : CantorTreeCode) : HoleIndex S → Set Handle
  | none => typeIII
  | some j => handleHole j.1 j.2.val

def designSubset (S : CantorTreeCode) (U : Set Handle) : Set (DesignSpace S) :=
  designProjection S '' {a : designCarrier S | a.val ∈ U}

def gapFor {T : LevelTree} {D : PlacementContract.SBDefiningData T}
    (B : ActualBetaDesign.BetaPresentation D) (j : ConnectedComponents B.Unexplored) : Set D.Retained :=
  B.bareGap (Quotient.out j)

/-- One chosen-data tuple. Geometric existence and beta recognition have separate
named output obligations. Every disk and hole equation uses the selected readout. -/
structure Meeting {T : LevelTree} (O : OrderedAssociation T)
    (D : PlacementContractR2.SBDefiningData T) (Y : Type) [MetricSpace Y] where
  θ : Word → List Step → ℝ × ℝ → ℝ
  admissible : AdmissibleDesign (pathDesignOf O.readout) θ
  B : ActualBetaDesign.BetaPresentation D.toSBDefiningData
  qA : C(Handle,Y)
  alpha_exact : IsAlphaQuotient O.readout θ qA
  f : C(DesignSpace O.readout,Y)
  f_rep : ∀ a : designCarrier O.readout, f (designProjection O.readout a) = qA a.val
  g : C(DesignSpace O.readout,D.Retained)
  g_embedding : IsEmbedding g
  g_range : range g = B.openDesign
  r : B.Space ≃ₜ Y
  representative : ∀ z, r (B.q (g z)) = f z
  designLift : C(ThreadingContract.OpenCollar T B.cut,designCarrier O.readout)
  collar_protected : ∀ v, (designLift v).val ∈ protectedCollar
  collar_lift : ∀ v, g (designProjection O.readout (designLift v)) = B.collar v
  diskIndex : ℕ ≃ DiskIndex O.readout
  disk_carrier : ∀ j : DiskIndex O.readout, modelDisk θ j ⊆ designCarrier O.readout
  diskParam : ℕ → C(ActualBetaDesign.Disk,DesignSpace O.readout)
  diskParam_range : ∀ n, range (diskParam n) = designSubset O.readout (modelDisk θ (diskIndex n))
  disk_transport : ∀ n z, g (diskParam n z) = B.disk n z
  gapIndex : HoleIndex O.readout ≃ ConnectedComponents B.Unexplored
  hole_frontier_carrier : ∀ j, frontier (modelHole O.readout j) ⊆ designCarrier O.readout
  gap_frontier : ∀ j, g '' designSubset O.readout (frontier (modelHole O.readout j)) =
    frontier (gapFor B (gapIndex j))

namespace Meeting
variable {T : LevelTree} {O : OrderedAssociation T} {D : PlacementContractR2.SBDefiningData T}
variable {Y : Type} [MetricSpace Y] (M : Meeting O D Y)

def designCollar : C(ThreadingContract.OpenCollar T M.B.cut,DesignSpace O.readout) :=
  ⟨fun v => designProjection O.readout (M.designLift v),
    continuous_quot_mk.comp M.designLift.continuous⟩

/-- Geometric upper-diagonal support control, with a compatible chosen metric.
The same cell contains the disk and its associated closed bare gap. -/
def upperDiagonalControlTarget : Prop :=
  ∃ metric : MetricSpace D.K, metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace D.K) ∧
    ∃ cells : ℕ → C(closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,D.K),
      (∀ n, IsEmbedding (cells n)) ∧
      (letI := metric; ∀ ε : ℝ, 0 < ε → {n | ε ≤ Metric.diam (range (cells n))}.Finite) ∧
      ∀ n, (Subtype.val : D.Retained → D.K) ''
        (range (M.B.disk n) ∪ gapFor M.B (M.gapIndex (some (M.diskIndex n)))) ⊆ range (cells n)

/-- The SAME selected r is used for recognition. -/
def recognitionTarget : Prop := ActualBetaDesign.actualBetaRecognitionTarget M.B M.r

/-- Literal normalized consumer binding. Both factors and the full collar occur. -/
structure ConsumerBinding {N X : Type} [TopologicalSpace N] [TopologicalSpace X]
    {Q : LevelTree} {F : ThreadingContract.FramedTower N Q}
    (P : ThreadingContract.OpenCassonPlacement F X) (model : X ≃ₜ D.Retained) where
  nu : ThreadingContract.OpenHandle Q ≃ₜ Handle
  nu_base : ∀ z, (nu z).val.1 =
    ((4 / FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks Q) : ℝ) : ℂ) * z.1.val
  nu_normal : ∀ z, (nu z).val.2 = ((4 / GlobalSelfPlumbing.normalRadius : ℝ) : ℂ) * z.2.val
  delta : C(ThreadingContract.OpenCollar Q F.cut,ThreadingContract.OpenCollar T M.B.cut)
  collar_model : ∀ u, model (P.collar u) = M.B.collar (delta u)
  collar_coordinates : ∀ u, (M.designLift (delta u)).val = nu u.val

end Meeting

/-- Standard ternary coordinate of the same Cantor branch. -/
def cantorHeight (c : ℕ → Bool) : ℝ := ∑' n : ℕ, if c n then 2 / (3 : ℝ)^(n+1) else 0

def frontierSlice (S : CantorTreeCode) (c : ℕ → Bool) : Set (DesignSpace S) :=
  designSubset S (designChart '' {x : DesignAnnular |
    x.val.2.1 = cantorHeight c ∧ ‖x.val.2.2‖ ≤ 3})

/-- Bind the realized open Cantor slices to the association's SAME compact
branch maps. The deleted normal end is excluded by the explicit domain. -/
structure BranchBinding {T : LevelTree} {O : OrderedAssociation T}
    {D : PlacementContractR2.SBDefiningData T} (G : GeometricAssociation O D)
    {Y : Type} [MetricSpace Y] (M : Meeting O D Y) where
  sliceDomain : ∀ c, Set (G.branchData c).K
  slice_positive : ∀ c, sliceDomain c ⊆ (G.branchData c).positiveFrontier
  slice_retained : ∀ c x, x ∈ sliceDomain c → G.intoK c x ∈ D.positiveFrontierᶜ
  slice : ∀ c, C(sliceDomain c,DesignSpace O.readout)
  slice_embedding : ∀ c, IsEmbedding (slice c)
  slice_range : ∀ c, range (slice c) = frontierSlice O.readout c
  slice_agrees : ∀ c x, (M.g (slice c x)).val = G.intoK c x.val

/-- OPEN joint producer, conditional on the supplied geometric source and actual
placement/model comparison. No theorem assumes this proposition inhabited. -/
def jointAssociationMeetingProducerTarget {Q : LevelTree} {G : PlacementContractR2.GeometricTower Q 5}
    (source : PlacementContractR2.SourcePlacement G)
    {N X : Type} [TopologicalSpace N] [TopologicalSpace X]
    {F : ThreadingContract.FramedTower N Q} (P : ThreadingContract.OpenCassonPlacement F X)
    (model : X ≃ₜ source.defining.Retained) : Prop :=
  ∃ O : OrderedAssociation source.tree, ∃ geometry : GeometricAssociation O source.defining,
    ∃ (Y : Type) (_metric : MetricSpace Y) (M : Meeting O source.defining Y),
      Nonempty (BranchBinding geometry M) ∧ Nonempty (M.ConsumerBinding P model) ∧
        M.upperDiagonalControlTarget ∧ M.recognitionTarget

end Poincare4D.JointAssociation
