import R10FFiniteBallControl

/-! Compact source assembly from the actual finite-piece readout. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Metric Topology Filter
open scoped ContinuousMap Manifold ContDiff

namespace Poincare4D.R10F.R41

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 PlacementContractR4
open JointAssociationR4 (finiteInKR4)

variable {Q : LevelTree} {hQ : CoreCassonTarget.NoTerminalVertices Q}
  {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P} (I : IterationData P E Q hQ)

/-- The finite exposure and exclusion tests that identify the compact frontier.
Each exterior witness already misses an entire finite outer approximation. -/
structure FrontierControlLeaf : Prop where
  retained_interior : ∀ x : I.defining.K, x ∈ I.defining.positiveFrontierᶜ →
    ∃ (n : ℕ) (k : Stage I.tree (chunkDepth n)),
      finiteInKR4 I.defining (chunkDepth n) k = x ∧ I.finite n k ∈ interior (range (I.finite n))
  positive_exterior : ∀ x ∈ I.defining.positiveFrontier, ∀ ε : ℝ, 0 < ε →
    ∃ n y, y ∉ Prod.snd '' I.graph n ∧
      ∀ z, (x,z) ∈ I.graph n → dist y z < ε
  host_boundary : (Prod.snd '' I.graph 0) ∩ physicalBoundary Q 5 ⊆ range (rootMark Q 5)

def IterationData.geometry : RetainedGeometryR4 I.defining :=
  (retainedGeometryR4_explicit I.infinite).some

/-- The chart witnesses are read on one actual stabilized finite stage near
each point. The full rank is checked there. -/
def FiniteChartRead {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (s : X → I.defining.K) : Prop :=
  letI := (sourceHost Q hQ).smoothStage.charts
  ∀ x : X, ∃ (n : ℕ) (lift : X → Stage I.tree (chunkDepth n)),
    (fun z => finiteInKR4 I.defining (chunkDepth n) (lift z)) =ᶠ[𝓝 x] s ∧
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (I.finite n ∘ lift) x ∧
    Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (I.finite n ∘ lift) x)

structure RegularChartLeaf : Prop where
  retained : letI := I.geometry.charts
             FiniteChartRead I (Subtype.val : I.defining.Retained → I.defining.K)
  regular : letI := I.geometry.regularCharts
            FiniteChartRead I (Subtype.val : I.geometry.regular → I.defining.K)

variable (C : IterationControl I)

theorem IterationData.read_embedding : IsClosedEmbedding (I.reads C).read :=
  (I.reads C).read_closedEmbedding

theorem IterationData.stage_image_subset (n : ℕ) :
    range (I.finite n) ⊆ range (I.reads C).read := by
  rintro _ ⟨z, rfl⟩
  exact ⟨_, I.finite_read C n z⟩

theorem IterationData.negative_read (a : RootTorus Q) :
    (I.reads C).read (I.defining.closedAttaching (I.root.full a)) = rootMark Q 5 a := by
  rw [← I.root_read a]
  have hm : finiteInKR4 I.defining 5 (rootMark I.tree 5 (I.root.full a)) =
      I.defining.closedAttaching (I.root.full a) := congrArg I.defining.q (I.defining.finite_root 5 _)
  rw [← hm]
  exact I.finite_read C 0 _

theorem IterationData.negative_eq :
    (I.reads C).read '' range I.defining.closedAttaching = range (rootMark Q 5) := by
  ext x
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    obtain ⟨b, rfl⟩ := I.root.full.surjective a
    exact ⟨b, (I.negative_read C b).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, mem_range_self _, I.negative_read C a⟩

theorem IterationData.initial_spine_read (j : Fin 3) :
    I.finite 0 '' lowerSpine I.defining.spines ⟨j.val, by dsimp [chunkDepth]; omega⟩ =
      lowerSpine (sourceHost Q hQ).spines ⟨j.val, by omega⟩ := by
  let J := placed P (sourceHost Q hQ) (sourceHostPin Q hQ)
  let H := engulf P E (sourceHost Q hQ) (sourceHostPin Q hQ) 1 (by norm_num)
  have hfun : (I.finite 0 : Stage I.tree 5 → Stage Q 5) =
      H.move ∘ J.into.into ∘ (fun x => stageMap J.tree (by decide : 5 ≤ 12) (I.firstChart x)) :=
    funext I.initial
  rw [hfun, image_comp, image_comp, I.initial_spines]
  change H.move '' (J.into.into '' lowerSpine J.tower.spines ⟨j.val, by omega⟩) = _
  rw [show J.into.into '' lowerSpine J.tower.spines ⟨j.val, by omega⟩ =
    lowerSpine (sourceHost Q hQ).spines ⟨j.val, by omega⟩ from J.agrees j]
  exact image_congr (H.fixes_spines j) |>.trans (image_id _)

theorem IterationData.spine_read (j : Fin 3) :
    (I.reads C).read '' (I.defining.q '' (fun x => (I.defining.finiteModel 5 x).val) ''
      lowerSpine I.defining.spines ⟨j.val, by omega⟩) =
      lowerSpine (sourceHost Q hQ).spines ⟨j.val, by omega⟩ := by
  rw [image_image, image_image]
  exact (image_congr (fun z _ => I.finite_read C 0 z)).trans (I.initial_spine_read j)

theorem IterationData.boundary_meet (F : FrontierControlLeaf I) :
    range (I.reads C).read ∩ physicalBoundary Q 5 = range (rootMark Q 5) := by
  apply le_antisymm
  · rintro _ ⟨⟨x, rfl⟩, hy⟩
    exact F.host_boundary ⟨⟨(x,(I.reads C).read x), (I.reads C).readPoint_mem 0 x, rfl⟩, hy⟩
  · rintro _ ⟨a, rfl⟩
    have hboundary : range (rootMark Q 5) ⊆ physicalBoundary Q 5 := by
      rw [← (placed P (sourceHost Q hQ) (sourceHostPin Q hQ)).into.boundary_meet]
      exact inter_subset_right
    exact ⟨⟨_, I.negative_read C a⟩, hboundary (mem_range_self _)⟩

theorem IterationData.frontier_eq (F : FrontierControlLeaf I) :
    frontier (range (I.reads C).read) = (I.reads C).read '' I.defining.positiveFrontier := by
  have hc := (I.read_embedding C).isClosed_range
  ext y
  constructor
  · rintro ⟨hy, hyi⟩
    obtain ⟨x, rfl⟩ := hc.closure_eq ▸ hy
    refine ⟨x, ?_, rfl⟩
    by_contra hx
    obtain ⟨n,k,hk,hi⟩ := F.retained_interior x hx
    exact hyi (hk ▸ (I.finite_read C n k).symm ▸ interior_mono (I.stage_image_subset C n) hi)
  · rintro ⟨x, hx, rfl⟩
    refine ⟨subset_closure (mem_range_self _), ?_⟩
    intro hi
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hi
    obtain ⟨n,z,hz,hnear⟩ := F.positive_exterior x hx ε hε
    have hzin : z ∈ interior (range (I.reads C).read) :=
      hball (hnear _ ((I.reads C).readPoint_mem n x))
    obtain ⟨a, ha⟩ := interior_subset hzin
    exact hz ⟨(a, (I.reads C).read a), (I.reads C).readPoint_mem n a, ha⟩

theorem smooth_of_finite_chart {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (s : X → I.defining.K) (hs : IsEmbedding s) (H : FiniteChartRead I s) :
    letI := (sourceHost Q hQ).smoothStage.charts
    SmoothEmbedding4 ((I.reads C).read ∘ s) := by
  letI := (sourceHost Q hQ).smoothStage.charts
  change ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ ((I.reads C).read ∘ s) ∧
    IsEmbedding ((I.reads C).read ∘ s) ∧
    (∀ x, Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) ((I.reads C).read ∘ s) x))
  have he (x : X) : ∃ (n : ℕ) (lift : X → Stage I.tree (chunkDepth n)),
      (I.finite n ∘ lift) =ᶠ[𝓝 x] ((I.reads C).read ∘ s) ∧
      ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (I.finite n ∘ lift) x ∧
      Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (I.finite n ∘ lift) x) := by
    obtain ⟨n,lift,hl,hsm,hr⟩ := H x
    refine ⟨n,lift,?_,hsm,hr⟩
    filter_upwards [hl] with z hz
    exact (I.finite_read C n (lift z)).symm.trans (congrArg (I.reads C).read hz)
  refine ⟨?_, (I.read_embedding C).isEmbedding.comp hs, ?_⟩
  · intro x
    obtain ⟨n,lift,hl,hsm,hr⟩ := he x
    exact hsm.congr_of_eventuallyEq hl.symm
  · intro x
    obtain ⟨n,lift,hl,hsm,hr⟩ := he x
    intro u v huv
    apply hr
    rw [hl.mfderiv_eq]
    simp only [ContinuousLinearMap.comp_apply, huv]

include C in
def sourceFromSelectedPlacements (F : FrontierControlLeaf I) (S : RegularChartLeaf I) :
    SourceChoice Q hQ where
  source :=
    { tree := I.tree
      defining := I.defining
      geometry := I.geometry
      intoTower := (I.reads C).read
      embedding := (I.read_embedding C).isEmbedding
      negative_eq := I.negative_eq C
      boundary_meet := I.boundary_meet C F
      stage_frontier := I.frontier_eq C F
      three_spines := I.spine_read C
      smooth_retained := by
        letI := I.geometry.charts
        exact smooth_of_finite_chart I C _ IsEmbedding.subtypeVal S.retained
      smooth_regular := by
        letI := I.geometry.regularCharts
        exact smooth_of_finite_chart I C _ IsEmbedding.subtypeVal S.regular }
  defining_actual := rfl

def sourceOfLeaves (J : FiniteBallIterationLeaf P E Q hQ)
    (F : FrontierControlLeaf J.selected) (H : RegularChartLeaf J.selected) :
    SourceChoice Q hQ :=
  sourceFromSelectedPlacements J.selected J.selected_control F H

/-- Source assembly with explicit placements, engulfing choices, and the
selected finite-ball iteration and chart tests. -/
theorem sourceChoice_of_placements
    (P : PlacementFamilyLeaf) (E : RelativeEngulfingLeaf P)
    (J : FiniteBallIterationLeaf P E Q hQ)
    (F : FrontierControlLeaf J.selected) (H : RegularChartLeaf J.selected) :
    Nonempty (SourceChoice Q hQ) :=
  ⟨sourceOfLeaves J F H⟩

end Poincare4D.R10F.R41
