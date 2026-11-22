import R10FStatementsR45
import R10FRegularGermsR42

/-!
# R4.5 Smooth Source Assembly (`Poincare4D.R10F.R45`)

Proves:
1. `frontierControl_of_repaired_iteration_R45`: derives `FrontierControlLeaf` from
   `RepairedBallControl` + `protectedEngulfingR45_interior`.
2. `smooth_regular_of_smooth_iteration` & `smooth_retained_of_smooth_iteration`:
   derives `SmoothEmbedding4` on `offLimit` and `Retained` directly from
   `SmoothIterationDataR45.finite_smooth` and the transparent `explicitRetainedGeometryR4`,
   eliminating the wild-input-vulnerable `RegularReadLeaf` leaf.
3. `transportSourcePlacement` & `sourceOfRepairedIterationR45`: builds
   `R41.SourceChoice Q hQ` incorporating `J.align : CollarAlignmentR45 Q hQ`.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open Set Metric Topology TopologicalSpace Function Filter IsManifold
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.R10F.R45

open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices)
open PlacementContractR3 PlacementContractR4
open ActualOffLimitStage
open R41 R42 R43 R44

local notation "H4" => EuclideanHalfSpace 4

variable {Q : LevelTree} {hQ : NoTerminalVertices Q}
  {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P}

/-- `RepairedBallControl` + interior engulfing balls supply `FrontierControlLeaf`. -/
theorem frontierControl_of_repaired_iteration_R45 {N : Type} [TopologicalSpace N]
    {F : RepairedFramedTower N Q} {CF : ClosedFrameLeafR45 F}
    (U : ProtectedUpperChartLeaf P)
    (J : RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) F hQ CF) :
    FrontierControlLeaf J.selected.base :=
  frontierControl_of_interior_engulfing (protectedEngulfingR45_interior U)
    J.selected.base (J.control.toIterationControl J.selected.base)

/-- Smooth finite stages + transparent `offLimitCharts` yield `SmoothEmbedding4` on
the entire regular (`offLimit`) locus, eliminating `RegularReadLeaf` as a separate leaf. -/
theorem smooth_regular_of_smooth_iteration (I : SmoothIterationDataR45 P E Q hQ)
    (C : IterationControl I.base) :
    letI := offLimitCharts I.base.infinite
    letI := (sourceHost Q hQ).smoothStage.charts
    SmoothEmbedding4 (fun x : offLimit I.base.infinite => (I.base.reads C).read x.val) := by
  let T := I.base.tree
  let hT := I.base.infinite
  let D := I.base.defining
  let f : offLimit hT → Stage Q 5 := fun x => (I.base.reads C).read x.val
  letI : ChartedSpace H4 (offLimit hT) := offLimitCharts hT
  letI : IsManifold (𝓡∂ 4) ∞ (offLimit hT) := offLimitManifold hT
  letI : ChartedSpace H4 (Stage Q 5) := (sourceHost Q hQ).smoothStage.charts
  letI : IsManifold (𝓡∂ 4) ∞ (Stage Q 5) := (sourceHost Q hQ).smoothStage.manifold
  have hgerm (x : offLimit hT) :
      ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f x ∧
        Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) f x) := by
    obtain ⟨n, k, hk⟩ := regular_chunk_cover I.base x
    letI : ChartedSpace H4 (Stage T (chunkDepth n)) := (D.smoothStage (chunkDepth n)).charts
    letI : IsManifold (𝓡∂ 4) ∞ (Stage T (chunkDepth n)) := (D.smoothStage (chunkDepth n)).manifold
    let c : D.FiniteChart (chunkDepth n) := ⟨chartAt H4 k.val, chart_mem_atlas H4 k.val⟩
    let e₀ := offLimitChart hT (chunkDepth n) c
    let e₁ := c.val
    have ha₀ : e₀ ∈ maximalAtlas (𝓡∂ 4) ∞ (offLimit hT) :=
      subset_maximalAtlas (⟨⟨chunkDepth n, c⟩, rfl⟩ : e₀ ∈ (offLimitCharts hT).atlas)
    have ha₁ : e₁ ∈ maximalAtlas (𝓡∂ 4) ∞ (Stage T (chunkDepth n)) :=
      subset_maximalAtlas c.property
    let φ : PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) (offLimit hT) H4 ∞ :=
      { __ := e₀
        contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas ha₀
        contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas ha₀ }
    let ψ : PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) (Stage T (chunkDepth n)) H4 ∞ :=
      { __ := e₁
        contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas ha₁
        contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas ha₁ }
    let χ := φ.trans ψ.symm
    have hx₀ : x ∈ e₀.source := by
      rw [offLimitChart_source]
      exact ⟨k, mem_chart_source H4 k.val, hk⟩
    have he₀x : e₀ x = e₁ k.val := by
      rw [← hk]
      exact offLimitChart_apply hT (chunkDepth n) c k
    have hx_src : x ∈ χ.source := by
      refine ⟨hx₀, ?_⟩
      change e₀ x ∈ e₁.target
      rw [he₀x]
      exact e₁.map_source (mem_chart_source H4 k.val)
    have hread : (I.base.finite n ∘ χ) =ᶠ[𝓝 x] f := by
      filter_upwards [χ.open_source.mem_nhds hx_src] with y hy
      obtain ⟨u, hu, rfl⟩ :=
        (Set.ext_iff.mp (offLimitChart_source hT (chunkDepth n) c) y).mp hy.1
      have hχu : χ (offLimitPoint hT (chunkDepth n) u) = u.val := by
        change e₁.symm (e₀ (offLimitPoint hT (chunkDepth n) u)) = u.val
        rw [offLimitChart_apply hT (chunkDepth n) c u, e₁.left_inv hu]
      change I.base.finite n (χ (offLimitPoint hT (chunkDepth n) u)) =
        (I.base.reads C).read (offLimitPoint hT (chunkDepth n) u).val
      rw [hχu]
      exact (I.base.finite_read C n u.val).symm
    have hld : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ χ x :=
      ⟨χ, hx_src, fun _ _ => rfl⟩
    have hχ_sm : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ χ x := hld.contMDiffAt
    have hχ_inj : Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) χ x) :=
      (hld.mfderivToContinuousLinearEquiv (by simp)).injective
    have hfin := I.finite_smooth n
    have hcomp_sm : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (I.base.finite n ∘ χ) x :=
      (hfin.1 (χ x)).comp x hχ_sm
    have hcomp_inj : Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (I.base.finite n ∘ χ) x) := by
      rw [mfderiv_comp x ((hfin.1 (χ x)).mdifferentiableAt (by simp))
        (hχ_sm.mdifferentiableAt (by simp))]
      exact (hfin.2.2 (χ x)).comp hχ_inj
    refine ⟨hcomp_sm.congr_of_eventuallyEq hread.symm, fun u v huv => ?_⟩
    apply hcomp_inj
    rw [hread.mfderiv_eq]
    simp only [ContinuousLinearMap.comp_apply, huv]
  exact ⟨fun x => (hgerm x).1, (I.base.read_embedding C).isEmbedding.comp IsEmbedding.subtypeVal,
    fun x => (hgerm x).2⟩

theorem smooth_retained_of_smooth_iteration (I : SmoothIterationDataR45 P E Q hQ)
    (C : IterationControl I.base) :
    letI := ActualStableStage.retainedCharts I.base.infinite
    letI := (sourceHost Q hQ).smoothStage.charts
    SmoothEmbedding4 (fun x : I.base.defining.Retained => (I.base.reads C).read x.val) := by
  letI := ActualStableStage.retainedCharts I.base.infinite
  letI := offLimitCharts I.base.infinite
  letI := (sourceHost Q hQ).smoothStage.charts
  have hreg := smooth_regular_of_smooth_iteration I C
  have hret := retainedIntoOffLimit_smoothEmbedding I.base.infinite
  refine ⟨hreg.1.comp hret.1, hreg.2.1.comp hret.2.1, fun x => ?_⟩
  change Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4)
    ((fun y : offLimit I.base.infinite => (I.base.reads C).read y.val) ∘
      retainedIntoOffLimit I.base.infinite) x)
  rw [mfderiv_comp x (hreg.1.contMDiffAt.mdifferentiableAt (by simp))
    (hret.1.contMDiffAt.mdifferentiableAt (by simp))]
  exact (hreg.2.2 _).comp (hret.2.2 x)

/-- Transporting any `R41.SourcePlacement` along a `CollarAlignmentR45` preserves every field. -/
def transportSourcePlacement (A : CollarAlignmentR45 Q hQ)
    (S : R41.SourcePlacement (sourceHost Q hQ)) : R41.SourcePlacement (sourceHost Q hQ) := by
  letI := (sourceHost Q hQ).smoothStage.charts
  letI := (sourceHost Q hQ).smoothStage.manifold
  let m : C(Stage Q 5, Stage Q 5) := ⟨A.move, A.move.continuous⟩
  have hroot_bdry : range (rootMark Q 5) ⊆ physicalBoundary Q 5 := by
    rw [← S.boundary_meet]
    exact inter_subset_right
  have hm_bdry (y : Stage Q 5) : A.move y ∈ physicalBoundary Q 5 ↔ y ∈ physicalBoundary Q 5 := by
    constructor
    · intro hb
      have hfix := A.fixes_boundary _ hb
      have hinv : A.move.symm (A.move y) = A.move.symm (A.move (A.move y)) :=
        congrArg A.move.symm hfix.symm
      rw [A.move.symm_apply_apply, A.move.symm_apply_apply] at hinv
      exact hinv.symm ▸ hb
    · intro hb
      rwa [A.fixes_boundary y hb]
  have hm_inj (y : Stage Q 5) : Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) A.move y) := by
    intro u v huv
    have hcomp : (mfderiv (𝓡∂ 4) (𝓡∂ 4) A.move.symm (A.move y)).comp
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) A.move y) =
        ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ 4) y) := by
      rw [← mfderiv_comp y (A.move.symm.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
        (A.move.contMDiff.contMDiffAt.mdifferentiableAt (by simp))]
      have hid : (A.move.symm ∘ A.move) = id := funext A.move.symm_apply_apply
      rw [hid, mfderiv_id]
    have hu := congrArg (fun L => L u) hcomp
    have hv := congrArg (fun L => L v) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
    exact hu.symm.trans ((congrArg _ huv).trans hv)
  have hm_sm_comp {X : Type} [TopologicalSpace X] [ChartedSpace H4 X]
      {g : X → Stage Q 5} (hg : SmoothEmbedding4 g) : SmoothEmbedding4 (A.move ∘ g) := by
    refine ⟨A.move.contMDiff.comp hg.1, A.move.toHomeomorph.isEmbedding.comp hg.2.1, fun x => ?_⟩
    rw [mfderiv_comp x (A.move.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      (hg.1.contMDiffAt.mdifferentiableAt (by simp))]
    exact (hm_inj (g x)).comp (hg.2.2 x)
  exact {
    tree := S.tree
    defining := S.defining
    geometry := S.geometry
    intoTower := m.comp S.intoTower
    embedding := A.move.toHomeomorph.isEmbedding.comp S.embedding
    negative_eq := by
      rw [ContinuousMap.coe_comp, image_comp]
      change A.move '' (S.intoTower '' range S.defining.closedAttaching) = range (rootMark Q 5)
      rw [S.negative_eq]
      exact (image_congr fun y hy => A.fixes_boundary y (hroot_bdry hy)).trans (image_id _)
    boundary_meet := by
      ext y
      constructor
      · rintro ⟨⟨x, rfl⟩, hb⟩
        have hxb : S.intoTower x ∈ physicalBoundary Q 5 := (hm_bdry _).mp hb
        have hxr : S.intoTower x ∈ range (rootMark Q 5) := S.boundary_meet ▸ ⟨mem_range_self x, hxb⟩
        change A.move (S.intoTower x) ∈ range (rootMark Q 5)
        rwa [A.fixes_boundary _ hxb]
      · intro hr
        have hb : y ∈ physicalBoundary Q 5 := hroot_bdry hr
        obtain ⟨x, hx⟩ := (S.boundary_meet.symm ▸ hr).1
        exact ⟨⟨x, (congrArg A.move hx).trans (A.fixes_boundary y hb)⟩, hb⟩
    stage_frontier := by
      rw [ContinuousMap.coe_comp, range_comp, image_comp]
      change frontier (A.move.toHomeomorph '' range S.intoTower) =
        A.move.toHomeomorph '' (S.intoTower '' S.defining.positiveFrontier)
      rw [← A.move.toHomeomorph.image_frontier, S.stage_frontier]
    three_spines := fun j => by
      rw [ContinuousMap.coe_comp, image_comp]
      change A.move '' (S.intoTower '' _) = _
      rw [S.three_spines j]
      exact A.preserves_spines j
    smooth_retained := by
      letI := S.geometry.charts
      exact hm_sm_comp S.smooth_retained
    smooth_regular := by
      letI := S.geometry.regularCharts
      exact hm_sm_comp S.smooth_regular }

/-- Canonical R4.5 `R41.SourceChoice Q hQ` built from `U` and `J`, using the transparent
`explicitRetainedGeometryR4`, smooth finite-stage readout, and `J.align`. -/
def sourceOfRepairedIterationR45 {N : Type} [TopologicalSpace N]
    {F : RepairedFramedTower N Q} {CF : ClosedFrameLeafR45 F}
    (U : ProtectedUpperChartLeaf P)
    (J : RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) F hQ CF) :
    R41.SourceChoice Q hQ :=
  let I := J.selected
  let C := J.control.toIterationControl I.base
  let Bdry := frontierControl_of_repaired_iteration_R45 U J
  let S₀ : R41.SourcePlacement (sourceHost Q hQ) :=
    { tree := I.base.tree
      defining := I.base.defining
      geometry := explicitRetainedGeometryR4 I.base.tree I.base.infinite
      intoTower := (I.base.reads C).read
      embedding := (I.base.read_embedding C).isEmbedding
      negative_eq := I.base.negative_eq C
      boundary_meet := I.base.boundary_meet C Bdry
      stage_frontier := I.base.frontier_eq C Bdry
      three_spines := I.base.spine_read C
      smooth_retained := smooth_retained_of_smooth_iteration I C
      smooth_regular := smooth_regular_of_smooth_iteration I C }
  ⟨transportSourcePlacement J.align S₀, rfl⟩

end Poincare4D.R10F.R45
