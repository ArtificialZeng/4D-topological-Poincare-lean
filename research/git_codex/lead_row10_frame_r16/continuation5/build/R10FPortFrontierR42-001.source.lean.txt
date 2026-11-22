import R10FFrontierReadR42
import DifferentialGeometry.Topology.InvarianceOfDomainManifold

/-! A next attaching interior is a genuine interior point after adding the
next block. Invariance of domain then reads its ambient normal coordinate. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Function
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.R10F.R42

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 JointAssociationR4
open GlobalSelfPlumbing (normalRadius)
open DifferentialGeometry.Topology

theorem equal_dim_interior_range {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    {f : X → ℂ × ℂ} (hf : Continuous f) (hi : Injective f)
    {x : X} (hx : (𝓡∂ 4).IsInteriorPoint x) :
    f x ∈ interior (range f) := by
  let e := extChartAt (𝓡∂ 4) x
  let g : EuclideanSpace ℝ (Fin 4) → ℂ × ℂ := f ∘ e.symm
  have Hg : ContinuousOn g e.target := hf.comp_continuousOn (continuousOn_extChartAt_symm x)
  have hgi : InjOn g e.target := fun _ hx _ hy h => e.symm.injOn hx hy (hi h)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = Module.finrank ℝ (ℂ × ℂ) := by
    simp [Module.finrank_prod,Complex.finrank_real_complex]
  have ho := invariance_of_domain_isOpen_image_of_finrank_eq hdim isOpen_interior
    (Hg.mono interior_subset) (hgi.mono interior_subset)
  apply interior_maximal (show g '' interior e.target ⊆ range f by
    rintro _ ⟨z,_,rfl⟩; exact mem_range_self _) ho
  exact ⟨e x,ModelWithCorners.isInteriorPoint_iff.mp hx,
    congrArg f (e.left_inv (mem_extChartAt_source x))⟩

theorem stage_interior_normal_lt {T : LevelTree} {m : ℕ} (G : SmoothStage T m)
    {x : Stage T m} (hx : x ∉ physicalBoundary T m) :
    ‖x.val.2.val‖ < normalRadius := by
  letI := G.charts
  letI := G.manifold
  let f : Stage T m → ℂ × ℂ := fun x => (x.val.1.val,x.val.2.val)
  have he : IsEmbedding f :=
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal
  have xi : (𝓡∂ 4).IsInteriorPoint x := by
    apply ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    intro h
    apply hx
    rw [← G.boundary_eq]
    exact h
  have hs : range f ⊆ (univ : Set ℂ) ×ˢ closedBall (0 : ℂ) normalRadius := by
    rintro y ⟨z,rfl⟩
    exact ⟨mem_univ _,z.val.2.property⟩
  have h := interior_mono hs (equal_dim_interior_range he.continuous he.injective xi)
  rw [interior_prod_eq, interior_univ, interior_closedBall _ (by norm_num [normalRadius])] at h
  exact mem_ball_zero_iff.mp h.2

theorem next_port_mem_openSeams {T : LevelTree} {m : ℕ} {x : Stage T m}
    (hx : x ∈ R10F.nextOpenPorts T m) :
    stageMap T (Nat.le_succ m) x ∈ openSeams T (m+1) := by
  obtain ⟨a,u,rfl⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨⟨m,Nat.lt_succ_self m⟩,mem_iUnion.mpr ⟨a,u,rfl⟩⟩

theorem next_ports_disjoint_positive {T : LevelTree}
    (hT : CoreCassonTarget.NoTerminalVertices T) (m : ℕ) :
    Disjoint (R10F.nextOpenPorts T m)
      ((finiteInKR4 (ActualStableStage.definingData T hT) m) ⁻¹'
        (ActualStableStage.definingData T hT).positiveFrontier) := by
  apply disjoint_left.mpr
  intro x hp hF
  have hnot : stageMap T (Nat.le_succ m) x ∉ physicalBoundary T (m+1) :=
    fun ht => ht.2 (next_port_mem_openSeams hp)
  have hlt := stage_interior_normal_lt ((ActualStableStage.definingData T hT).smoothStage (m+1)) hnot
  change ‖x.val.2.val‖ < normalRadius at hlt
  exact hlt.ne ((finite_positive_iff_norm hT m x).mp hF)

theorem finitePositiveTrace_next_ports_redundant {T : LevelTree}
    (hT : CoreCassonTarget.NoTerminalVertices T) (m : ℕ) :
    R10F.finitePositiveTrace (ActualStableStage.definingData T hT) m =
      finiteInKR4 (ActualStableStage.definingData T hT) m ''
        ((finiteInKR4 (ActualStableStage.definingData T hT) m) ⁻¹'
          (ActualStableStage.definingData T hT).positiveFrontier) := by
  unfold R10F.finitePositiveTrace
  rw [sdiff_eq_left.mpr (next_ports_disjoint_positive hT m).symm]

end Poincare4D.R10F.R42
