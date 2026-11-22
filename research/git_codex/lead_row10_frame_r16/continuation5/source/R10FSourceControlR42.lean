import R10FSourceFromPlacements

/-! Finite-stage residues for the two source readouts. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter
open scoped ContinuousMap Manifold ContDiff

namespace Poincare4D.R10F.R42

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 PlacementContractR4
open JointAssociationR4 (finiteInKR4)
open R41

variable {Q : LevelTree} {hQ : CoreCassonTarget.NoTerminalVertices Q}
    {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P} (I : IterationData P E Q hQ)

/-- The finite first image already meets the host boundary just in the root.
Only the added ball carriers require a separate boundary check. -/
theorem initial_image_boundary :
    range (I.finite 0) ∩ physicalBoundary Q 5 = range (rootMark Q 5) := by
  let J := placed P (sourceHost Q hQ) (sourceHostPin Q hQ)
  let H := engulf P E (sourceHost Q hQ) (sourceHostPin Q hQ) 1 (by norm_num)
  apply le_antisymm
  · rintro _ ⟨⟨k,rfl⟩,hb⟩
    let a := stageMap J.tree (by decide : 5 ≤ 12) (I.firstChart k)
    have he : I.finite 0 k = H.move (J.into.into a) := I.initial k
    have hf : H.move (I.finite 0 k) = I.finite 0 k := H.fixes_boundary _ hb
    have hi : J.into.into a = I.finite 0 k := H.move.injective (he.symm.trans hf.symm)
    rw [← J.into.boundary_meet]
    exact ⟨⟨a,hi⟩,hb⟩
  · rintro _ ⟨a,rfl⟩
    refine ⟨⟨_, I.root_read a⟩, ?_⟩
    have hr := (J.into.boundary_meet.symm ▸ mem_range_self a :
      rootMark Q 5 a ∈ range J.into.into ∩ physicalBoundary Q 5)
    exact hr.2

def InitialBallBoundaryLeaf : Prop :=
  ∀ v, (I.occurrence 0 v).ballImage ∩ physicalBoundary Q 5 ⊆ range (rootMark Q 5)

theorem host_boundary_of_balls (B : InitialBallBoundaryLeaf I) :
    (Prod.snd '' I.graph 0) ∩ physicalBoundary Q 5 ⊆ range (rootMark Q 5) := by
  rintro y ⟨⟨⟨x,z⟩,h,hzy⟩,hb⟩
  change z = y at hzy
  subst z
  rcases h with ⟨k,hk⟩ | h
  · have hky : I.finite 0 k = y := congrArg Prod.snd hk
    rw [← initial_image_boundary I]
    exact ⟨⟨k,hky⟩,hb⟩
  · obtain ⟨v,_,hv⟩ := mem_iUnion.mp h
    exact B v ⟨hv,hb⟩

theorem host_boundary_iff_balls :
    (Prod.snd '' I.graph 0) ∩ physicalBoundary Q 5 ⊆ range (rootMark Q 5) ↔
      InitialBallBoundaryLeaf I := by
  refine ⟨fun H v y ⟨hy,hb⟩ => ?_, host_boundary_of_balls I⟩
  obtain ⟨a,ha⟩ := I.defining.nonempty (chunkDepth 0) v
  exact H ⟨⟨(I.defining.q a,y), Or.inr (mem_iUnion.mpr ⟨v,⟨⟨a,ha,rfl⟩,hy⟩⟩),rfl⟩,hb⟩

/-- The canonical chart inclusion supplies the retained germs from the regular
germs. There is a single regular chart producer. -/
theorem regularChart_of_regular_read
    (R : letI := I.geometry.regularCharts
         FiniteChartRead I (Subtype.val : I.geometry.regular → I.defining.K)) :
    RegularChartLeaf I := by
  refine ⟨?_,R⟩
  letI := (sourceHost Q hQ).smoothStage.charts
  letI := I.geometry.charts
  letI := I.geometry.regularCharts
  let i : I.defining.Retained → I.geometry.regular := fun x =>
    ⟨x.val,I.geometry.retained_regular x⟩
  have hi : SmoothEmbedding4 i := I.geometry.retained_smooth
  intro x
  obtain ⟨n,lift,hread,hsmooth,hfull⟩ := R (i x)
  refine ⟨n,lift ∘ i, ?_, hsmooth.comp x hi.1.contMDiffAt, ?_⟩
  · exact (hi.1.continuous.continuousAt.tendsto.eventually hread)
  · change Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) ((I.finite n ∘ lift) ∘ i) x)
    rw [mfderiv_comp x (hsmooth.mdifferentiableAt (by simp))
      (hi.1.contMDiffAt.mdifferentiableAt (by simp))]
    exact hfull.comp (hi.2.2 x)

end Poincare4D.R10F.R42
