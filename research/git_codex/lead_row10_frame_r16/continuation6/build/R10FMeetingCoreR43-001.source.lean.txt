import R10FClosedMeetingR43

noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped ContinuousMap

namespace Poincare4D.R10F.R43

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 JointAssociation JointAssociationR4 ActualBetaDesignR4
open IdealDesign IdealHandleModel ActualAlphaDesign
open R42

/-- The geometric inputs of an R4 meeting, with its exact fiber identification.
The already-proved alpha producer and quotient descent supply the other fields. -/
structure MeetingCore {T : LevelTree} (O : OrderedAssociation T) (D : SBDefiningData T) where
  θ : Word → List Step → ℝ × ℝ → ℝ
  admissible : AdmissibleDesign (pathDesignOf O.readout) θ
  B : BetaPresentationR4 D
  g : C(DesignSpace O.readout,D.Retained)
  g_embedding : IsEmbedding g
  g_range : range g = B.openDesign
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
    frontier (gapForR4 B (gapIndex j))
  design_quotient : IsQuotientMap (B.q ∘ g)
  fibers : ∀ x y : designCarrier O.readout,
    B.q (g (designProjection O.readout x)) = B.q (g (designProjection O.readout y)) ↔
      HandleAlphaRel (pathDesignOf O.readout) θ x.val y.val

def meeting_to_core {T : LevelTree} {O : OrderedAssociation T} {D : SBDefiningData T}
    {Y : Type} [MetricSpace Y] (M : MeetingR4 O D Y) : MeetingCore O D where
  θ := M.θ
  admissible := M.admissible
  B := M.B
  g := M.g
  g_embedding := M.g_embedding
  g_range := M.g_range
  designLift := M.designLift
  collar_protected := M.collar_protected
  collar_lift := M.collar_lift
  diskIndex := M.diskIndex
  disk_carrier := M.disk_carrier
  diskParam := M.diskParam
  diskParam_range := M.diskParam_range
  disk_transport := M.disk_transport
  gapIndex := M.gapIndex
  hole_frontier_carrier := M.hole_frontier_carrier
  gap_frontier := M.gap_frontier
  design_quotient := (design_beta_proper_quotient M).2
  fibers := by
    intro x y
    rw [← M.r.injective.eq_iff, M.representative, M.representative, M.f_rep, M.f_rep]
    exact M.alpha_exact.2 x.val y.val

theorem meeting_of_core {T : LevelTree} {O : OrderedAssociation T} {D : SBDefiningData T}
    (G : MeetingCore O D) : Nonempty (R10F.MeetingChoice O D) := by
  obtain ⟨Y,m,a,ha⟩ :=
    (actualAlphaRecognition_holds T O.base_infinite O.readout O.readout_valid G.θ G.admissible).1
  letI := m
  obtain ⟨f,hfq,_,hf,_⟩ := exists_design_descent G.admissible a ha
  have hrel : ∀ z w, (G.B.q ∘ G.g) z = (G.B.q ∘ G.g) w ↔ f z = f w := by
    rintro ⟨x⟩ ⟨y⟩
    change G.B.q (G.g (designProjection O.readout x)) = G.B.q (G.g (designProjection O.readout y)) ↔
      f (designProjection O.readout x) = f (designProjection O.readout y)
    rw [hf,hf]
    exact (G.fibers x y).trans (ha.2 _ _).symm
  obtain ⟨r,hr⟩ := BetaCappedLayers.quotient_homeomorph (G.B.q ∘ G.g)
    G.design_quotient f hfq hrel
  exact ⟨{
    space := Y
    metric := m
    meeting := {
      θ := G.θ
      admissible := G.admissible
      B := G.B
      qA := ⟨a,ha.1.continuous⟩
      alpha_exact := ha
      f := ⟨f,hfq.continuous⟩
      f_rep := hf
      g := G.g
      g_embedding := G.g_embedding
      g_range := G.g_range
      r := r
      representative := hr
      designLift := G.designLift
      collar_protected := G.collar_protected
      collar_lift := G.collar_lift
      diskIndex := G.diskIndex
      disk_carrier := G.disk_carrier
      diskParam := G.diskParam
      diskParam_range := G.diskParam_range
      disk_transport := G.disk_transport
      gapIndex := G.gapIndex
      hole_frontier_carrier := G.hole_frontier_carrier
      gap_frontier := G.gap_frontier } }⟩

theorem meetingChoice_iff_core {T : LevelTree} {O : OrderedAssociation T} {D : SBDefiningData T} :
    Nonempty (R10F.MeetingChoice O D) ↔ Nonempty (MeetingCore O D) := by
  constructor
  · rintro ⟨M⟩
    letI := M.metric
    exact ⟨meeting_to_core M.meeting⟩
  · rintro ⟨G⟩
    exact meeting_of_core G

end Poincare4D.R10F.R43
