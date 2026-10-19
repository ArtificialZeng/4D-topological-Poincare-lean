import Poincare4D.BranchingBoundary

/-! Complete compatible half-space charts for every actual finite stage of
the branching tower. All chart coverage and literal boundary identifications
are derived by induction on the actual quotient recursion. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped Manifold
namespace Poincare4D.FiniteBranchingPlumbingTower
open Set Metric Topology Function ContinuousMap DifferentialGeometry.Topology GlobalSelfPlumbing
open HalfSpaceBoundaryRestriction ActualAttachmentAtlas
variable (T:LevelTree)

def nodeBoundary (d:ℕ) : Set (Σv:Vertex T d,NodeModel T d v) :=
  {z | z.2∈FiniteKinkAttachmentAtlas.physicalBoundary (T.sign d z.1)
    (nodeChildCount T d z.1) (nodeChildSign T d z.1)}

theorem exists_frontier_chart (d:ℕ) (x:Frontier T d) :
    ∃e:OpenPartialHomeomorph (Frontier T d) Model,x∈e.source ∧ Compatible e (frontierBoundary T d) := by
  let hg:=@IsOpenEmbedding.sigmaMk (Vertex T d) (fun v=>FiniteKinkPlumbing.Space (T.sign d v))
    (fun _=>inferInstance) x.1
  obtain ⟨e,he,hcomp⟩:=FiniteKinkBoundary.exists_chart (T.sign d x.1) x.2
  refine ⟨e.lift_openEmbedding hg,?_,?_⟩
  · rw [OpenPartialHomeomorph.lift_openEmbedding_source]
    exact ⟨x.2,he,rfl⟩
  · intro y hy
    rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hy
    obtain ⟨z,hz,rfl⟩:=hy
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
    exact hcomp z hz

theorem exists_node_chart (d:ℕ) (x:Σv:Vertex T d,NodeModel T d v) :
    ∃e:OpenPartialHomeomorph (Σv:Vertex T d,NodeModel T d v) Model,
      x∈e.source ∧ Compatible e (nodeBoundary T d) := by
  let hg:=@IsOpenEmbedding.sigmaMk (Vertex T d) (fun v=>NodeModel T d v) (fun _=>inferInstance) x.1
  obtain ⟨e,he,hcomp⟩:=FiniteKinkAttachmentAtlas.exists_compatible_chart
    (T.sign d x.1) (nodeChildCount T d x.1) (nodeChildSign T d x.1) x.2
  refine ⟨e.lift_openEmbedding hg,?_,?_⟩
  · rw [OpenPartialHomeomorph.lift_openEmbedding_source]
    exact ⟨x.2,he,rfl⟩
  · intro y hy
    rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hy
    obtain ⟨z,hz,rfl⟩:=hy
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
    exact hcomp z hz

theorem exists_model_chart (d:ℕ) (x:ModelStage T d) :
    ∃e:OpenPartialHomeomorph (ModelStage T d) Model,
      x∈e.source ∧ Compatible e (modelPhysicalBoundary T d) := by
  obtain ⟨e,he,hcomp⟩:=exists_node_chart T d (modelHomeomorph T d x)
  refine ⟨(modelHomeomorph T d).toOpenPartialHomeomorph.trans e,?_,?_⟩
  · exact ⟨mem_univ _,he⟩
  · intro y hy
    change (e (modelHomeomorph T d y)).val 0=0 ↔ y∈modelPhysicalBoundary T d
    exact (hcomp _ hy.2).trans (modelHomeomorph_boundary_iff T d y).symm

theorem away_kept_iff (d:ℕ) (x:Away T d) :
    x.val∈keptFrontier T d ↔ awayInclusion T d x∈keptStage T d (physicalBoundary T d) := by
  exact and_congr (away_boundary_iff T d x).symm
    (not_congr (FiniteKinkAttachmentAtlas.markedImage_iff Subtype.val (awayInclusion T d)
      (markIntoAway T d) (frontierMark T d) (markedAttachingMap T d)
      Subtype.val_injective (isOpenEmbedding_awayInclusion T d).injective
      (fun _=>rfl) (fun _=>rfl) (markInterior T d) x))

theorem exists_compatible_chart (d:ℕ) (x:Stage T d) :
    ∃e:OpenPartialHomeomorph (Stage T d) Model,
      x∈e.source ∧ Compatible e (physicalBoundary T d) := by
  induction d with
  | zero=>exact exists_frontier_chart T 0 x
  | succ d ih=>
    exact CompatibleAdjunctionTransfer.exists_compatible_chart
      (FiniteKinkMarkedAttachment.childMark (childSign T d))
      (frontierMark T d) (markedAttachingMap T d) (markIntoAway T d)
      Subtype.val (awayInclusion T d) (fun _=>rfl) (fun _=>rfl)
      (isClosedEmbedding_outerMark T d).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
      (isOpenEmbedding_awayInclusion T d) (FiniteKinkMarkedAttachment.injective_childMark _)
      (injective_frontierMark T d) (injective_markedAttachingMap T d)
      (isCompact_range (markedAttachingMap T d).continuous).isClosed
      (keptChildren T d) (keptFrontier T d) (keptStage T d (physicalBoundary T d))
      (physicalBoundary T d) (markEdge T d) (childMark_mem_kept_iff T d)
      (frontierMark_mem_kept_iff T d) (markedAttachingMap_mem_kept_iff T d)
      (away_kept_iff T d)
      (fun y hy=>and_iff_left (by rintro ⟨a,_,h⟩; exact hy ⟨a,h⟩))
      ih (exists_model_chart T d) x

def chosenChart (d:ℕ) (x:Stage T d) : OpenPartialHomeomorph (Stage T d) Model :=
  Classical.choose (exists_compatible_chart T d x)
theorem chosenChart_mem_source (d:ℕ) (x:Stage T d) : x∈(chosenChart T d x).source :=
  (Classical.choose_spec (exists_compatible_chart T d x)).1
theorem chosenChart_compatible (d:ℕ) (x:Stage T d) : Compatible (chosenChart T d x) (physicalBoundary T d) :=
  (Classical.choose_spec (exists_compatible_chart T d x)).2

@[instance_reducible]
def chartedSpace (d:ℕ) : ChartedSpace Model (Stage T d) where
  atlas:=range (chosenChart T d)
  chartAt:=chosenChart T d
  mem_chart_source:=chosenChart_mem_source T d
  chart_mem_atlas:=fun x=>mem_range_self x

theorem isBoundaryPoint_iff (d:ℕ) (x:Stage T d) :
    letI:=chartedSpace T d
    (𝓡∂ 4).IsBoundaryPoint x ↔ x∈physicalBoundary T d := by
  let : ChartedSpace Model (Stage T d):=chartedSpace T d
  change (chosenChart T d x x).val∈frontier (range (𝓡∂ 4)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0=(chosenChart T d x x).val 0 ↔ _
  simpa only [eq_comm] using chosenChart_compatible T d x x (chosenChart_mem_source T d x)
theorem manifoldBoundary_eq (d:ℕ) :
    letI:=chartedSpace T d
    (𝓡∂ 4).boundary (Stage T d)=physicalBoundary T d := by
  let : ChartedSpace Model (Stage T d):=chartedSpace T d
  ext x
  exact isBoundaryPoint_iff T d x
theorem manifoldInterior_eq (d:ℕ) :
    letI:=chartedSpace T d
    (𝓡∂ 4).interior (Stage T d)=(physicalBoundary T d)ᶜ := by
  let : ChartedSpace Model (Stage T d):=chartedSpace T d
  ext x
  change (𝓡∂ 4).IsInteriorPoint x ↔ _
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,isBoundaryPoint_iff]
  rfl
theorem isManifold_zero (d:ℕ) : letI:=chartedSpace T d; IsManifold (𝓡∂ 4) 0 (Stage T d) := by infer_instance
theorem secondCountableSpace (d:ℕ) : SecondCountableTopology (Stage T d) := by
  let : ChartedSpace Model (Stage T d):=chartedSpace T d
  let : SecondCountableTopology Model := by
    change SecondCountableTopology {z:EuclideanSpace ℝ (Fin 4) // 0≤z 0}
    infer_instance
  exact ChartedSpace.secondCountable_of_sigmaCompact Model _
theorem isClosed_physicalBoundary (d:ℕ) : IsClosed (physicalBoundary T d) := by
  rw [←isOpen_compl_iff]
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨e,he,hcomp⟩:=exists_compatible_chart T d x
  let Z:Set Model:={z | z.val 0=0}
  have hZ:IsClosed Z:=isClosed_eq (by fun_prop : Continuous (fun z:Model=>z.val 0)) continuous_const
  refine ⟨e.source ∩ e ⁻¹' Zᶜ,?_,e.continuousOn.isOpen_inter_preimage e.open_source hZ.isOpen_compl,?_⟩
  · intro y hy
    exact fun hb=>hy.2 ((hcomp y hy.1).mpr hb)
  · exact ⟨he,fun hz=>hx ((hcomp x he).mp hz)⟩
end Poincare4D.FiniteBranchingPlumbingTower
