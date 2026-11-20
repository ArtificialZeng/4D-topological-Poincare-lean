import RGXStatements
import ActualOffLimitRetainedSmooth
import ActualRetainedDensity

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology TopologicalSpace IsManifold
open scoped Manifold ContDiff
namespace Poincare4D.PlacementContractR4
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices)
open PlacementContractR3 (Stage)
open ActualSBDefining (actualSBDefiningData)
open CorrectedPresentation SmoothStageLead SBA5
open ActualStableStage (definingData region_eq stable_iff)
open ActualOffLimitStage

variable {T : LevelTree} (hT : NoTerminalVertices T)

/-- The explicit stage record used throughout the proved stable and off-limit atlases. -/
theorem retainedGeometryR4_explicit :
    Nonempty (RetainedGeometryR4 (definingData T hT)) := by
  refine ⟨{
    hausdorff := definingQuotientT2 _ (region_eq hT)
    dense := actual_retained_dense _ (region_eq hT)
    endPoint := actualEndRepresentative _ (region_eq hT)
    attaching_mem := root_openAttaching_mem _ (region_eq hT)
    finiteCharts := ActualStableStage.finiteChart hT
    source_eq := ActualStableStage.finiteChart_source hT
    value_eq := ActualStableStage.finiteChart_value hT
    charts := ActualStableStage.retainedCharts hT
    atlas_eq := ActualStableStage.retainedCharts_atlas hT
    manifold := ActualStableStage.retainedManifold hT
    regular := offLimit hT
    regular_eq := rfl
    retained_regular := fun x => retained_subset_offLimit hT x.property
    regularCharts := offLimitCharts hT
    regularManifold := offLimitManifold hT
    regular_chart_eq := ?_
    retained_smooth := retainedIntoOffLimit_smoothEmbedding hT }⟩
  intro n c
  exact ⟨offLimitChart hT n c, ⟨⟨n,c⟩,rfl⟩, retainedFiniteChart_extends hT n c⟩

section Transport
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (U : Opens X) (hU : Nonempty U) (f : U → Y) (hf : IsOpenEmbedding f)
variable (e : OpenPartialHomeomorph X H4) (p : H4)

private theorem transport_symm_source :
    p ∈ (transport U hU f hf e).target ↔ p ∈ e.target ∧ e.symm p ∈ U := by
  let a := transport U hU f hf e
  constructor
  · intro hp
    have hy := a.map_target hp
    rw [show a.source = f '' {x : U | x.val ∈ e.source} from transport_source U hU f hf e] at hy
    obtain ⟨x,hx,he⟩ := hy
    have hv : e x.val = p := by
      rw [← transport_apply U hU f hf e x, he, a.right_inv hp]
    refine ⟨hv ▸ e.map_source hx, ?_⟩
    rw [← hv, e.left_inv hx]
    exact x.property
  · rintro ⟨hp,hs⟩
    let x : U := ⟨e.symm p,hs⟩
    have hx : f x ∈ a.source := by
      change f x ∈ (transport U hU f hf e).source
      rw [transport_source]
      exact ⟨x,e.map_target hp,rfl⟩
    have hy := a.map_source hx
    rwa [show a (f x) = e x.val from transport_apply U hU f hf e x,
      show x.val = e.symm p from rfl, e.right_inv hp] at hy

private theorem transport_symm_value (hp : p ∈ (transport U hU f hf e).target) :
    (transport U hU f hf e).symm p = f ⟨e.symm p,(transport_symm_source U hU f hf e p).mp hp |>.2⟩ := by
  obtain ⟨ht,hs⟩ := (transport_symm_source U hU f hf e p).mp hp
  let x : U := ⟨e.symm p,hs⟩
  have hx : f x ∈ (transport U hU f hf e).source := by
    rw [transport_source]
    exact ⟨x,e.map_target ht,rfl⟩
  have hv : transport U hU f hf e (f x) = p :=
    (transport_apply U hU f hf e x).trans (e.right_inv ht)
  rw [← (transport U hU f hf e).left_inv hx, hv]
end Transport

/-- A literal chart of the Stage atlas chosen by `actualSBDefiningData`,
transported across the proved off-limit open embedding. -/
def certifiedOffLimitChart (n : ℕ) (c : (actualSBDefiningData T hT).FiniteChart n) :
    OpenPartialHomeomorph (offLimit hT) H4 :=
  transport (offStageDomain hT n n) (nonempty_offStageDomain hT n)
    (offLimitPoint hT n) (offLimitPoint_openEmbedding hT n) c.val

/-- Missing cross-stage germ compatibility for the literal certified atlas.
The available off-limit compatibility theorem quantifies over the explicit seam atlas. -/
def CertifiedOffLimitCompatibility : Prop :=
  ∀ (n m : ℕ) (c : (actualSBDefiningData T hT).FiniteChart n)
    (d : (actualSBDefiningData T hT).FiniteChart m),
    Compat (certifiedOffLimitChart hT n c) (certifiedOffLimitChart hT m d)

abbrev CertifiedIndex := Σ n : ℕ, (actualSBDefiningData T hT).FiniteChart n

private theorem certifiedOffLimit_cover (y : offLimit hT) :
    ∃ i : CertifiedIndex hT, y ∈ (certifiedOffLimitChart hT i.1 i.2).source := by
  have hy : y.val ∈ ⋃ n, (definingData T hT).q '' outsideLevel (definingData T hT) n :=
    (iUnion_q_outsideLevel hT).symm ▸ y.property
  obtain ⟨n,hn⟩ := mem_iUnion.mp hy
  have hx : y ∈ range (offLimitPoint hT n) := by
    rw [offLimitPoint_range]
    exact hn
  obtain ⟨x,rfl⟩ := hx
  let : ChartedSpace H4 (Stage T n) := ((actualSBDefiningData T hT).smoothStage n).charts
  refine ⟨⟨n,chartAt H4 x.val,chart_mem_atlas H4 x.val⟩, ?_⟩
  change offLimitPoint hT n x ∈ (transport _ _ _ _ (chartAt H4 x.val)).source
  rw [transport_source]
  exact ⟨x,mem_chart_source H4 x.val,rfl⟩

private def retainedDomain : Opens (offLimit hT) :=
  ⟨Subtype.val ⁻¹' (definingData T hT).Retained,
    (isOpen_retained _ (region_eq hT)).preimage continuous_subtype_val⟩

private def retainedRead : retainedDomain hT ≃ₜ (definingData T hT).Retained where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨retainedIntoOffLimit hT x,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _
  continuous_invFun := (retainedIntoOffLimit_embedding hT).continuous.subtype_mk _

private theorem retainedDomain_nonempty : Nonempty (retainedDomain hT) := by
  obtain ⟨x⟩ := ActualStableStage.nonempty_stableDomain hT 0
  exact ⟨(retainedRead hT).symm (ActualStableStage.stablePoint hT 0 x)⟩

private def certifiedRetainedChart (i : CertifiedIndex hT) :
    OpenPartialHomeomorph (definingData T hT).Retained H4 :=
  transport (retainedDomain hT) (retainedDomain_nonempty hT)
    (retainedRead hT) (retainedRead hT).isOpenEmbedding (certifiedOffLimitChart hT i.1 i.2)

private theorem certifiedRetained_cover (y : (definingData T hT).Retained) :
    ∃ i : CertifiedIndex hT, y ∈ (certifiedRetainedChart hT i).source := by
  obtain ⟨i,hi⟩ := certifiedOffLimit_cover hT (retainedIntoOffLimit hT y)
  refine ⟨i,?_⟩
  rw [certifiedRetainedChart, transport_source]
  exact ⟨(retainedRead hT).symm y,hi,(retainedRead hT).apply_symm_apply y⟩

private theorem certified_extends (i : CertifiedIndex hT) (p : H4)
    (hp : p ∈ (certifiedRetainedChart hT i).target) :
    p ∈ (certifiedOffLimitChart hT i.1 i.2).target ∧
    ((certifiedOffLimitChart hT i.1 i.2).symm p).val = ((certifiedRetainedChart hT i).symm p).val := by
  have h := (transport_symm_source _ _ _ _ _ p).mp hp
  refine ⟨h.1,?_⟩
  rw [show (certifiedRetainedChart hT i).symm p =
    retainedRead hT ⟨(certifiedOffLimitChart hT i.1 i.2).symm p,h.2⟩ from
      transport_symm_value _ _ _ _ _ p hp]
  rfl

private theorem certifiedRetained_target (i : CertifiedIndex hT) (p : H4) :
    p ∈ (certifiedRetainedChart hT i).target ↔
      p ∈ i.2.val.target ∧ (actualSBDefiningData T hT).stableFinitePoint i.1 (i.2.val.symm p) := by
  rw [certifiedRetainedChart, transport_symm_source]
  constructor
  · rintro ⟨hp,hr⟩
    have hs := (transport_symm_source _ _ _ _ _ p).mp hp
    refine ⟨hs.1,(stable_iff hT i.1 _).mpr ⟨?_,hs.2⟩⟩
    rw [show (certifiedOffLimitChart hT i.1 i.2).symm p =
      offLimitPoint hT i.1 ⟨i.2.val.symm p,hs.2⟩ from transport_symm_value _ _ _ _ _ p hp] at hr
    exact (mem_retained_iff_raw _ (region_eq hT) _).mp hr
  · rintro ⟨hp,hs⟩
    have hx := (stable_iff hT i.1 _).mp hs
    have ht : p ∈ (certifiedOffLimitChart hT i.1 i.2).target :=
      (transport_symm_source _ _ _ _ _ p).mpr ⟨hp,hx.2⟩
    refine ⟨ht,?_⟩
    rw [show (certifiedOffLimitChart hT i.1 i.2).symm p =
      offLimitPoint hT i.1 ⟨i.2.val.symm p,hx.2⟩ from transport_symm_value _ _ _ _ _ p ht]
    exact (mem_retained_iff_raw _ (region_eq hT) _).mpr hx.1

private theorem certifiedRetained_value (i : CertifiedIndex hT) (p : H4)
    (hp : p ∈ (certifiedRetainedChart hT i).target) :
    ((certifiedRetainedChart hT i).symm p).val =
      (actualSBDefiningData T hT).finitePoint i.1 (i.2.val.symm p) := by
  obtain ⟨ht,he⟩ := certified_extends hT i p hp
  rw [← he, show (certifiedOffLimitChart hT i.1 i.2).symm p =
    offLimitPoint hT i.1 ⟨i.2.val.symm p,(transport_symm_source _ _ _ _ _ p).mp ht |>.2⟩ from
      transport_symm_value _ _ _ _ _ p ht]
  rfl

@[instance_reducible] private def certifiedOffLimitAtlas : ChartedSpace H4 (offLimit hT) :=
  chartedOf (fun i : CertifiedIndex hT => certifiedOffLimitChart hT i.1 i.2) (certifiedOffLimit_cover hT)

@[instance_reducible] private def certifiedRetainedAtlas : ChartedSpace H4 (definingData T hT).Retained :=
  chartedOf (certifiedRetainedChart hT) (certifiedRetained_cover hT)

private theorem certifiedOffLimit_manifold (h : CertifiedOffLimitCompatibility hT) :
    letI := certifiedOffLimitAtlas hT
    IsManifold (𝓡∂ 4) ∞ (offLimit hT) :=
  isManifoldOf _ (certifiedOffLimit_cover hT) (fun i j => h i.1 j.1 i.2 j.2)

private theorem certifiedRetained_manifold (h : CertifiedOffLimitCompatibility hT) :
    letI := certifiedRetainedAtlas hT
    IsManifold (𝓡∂ 4) ∞ (definingData T hT).Retained :=
  isManifoldOf _ (certifiedRetained_cover hT) (fun i j => transport_compat _ _ _ _ _ _ (h i.1 j.1 i.2 j.2))

private theorem certifiedRetained_localDiffeomorph (h : CertifiedOffLimitCompatibility hT)
    (x : (definingData T hT).Retained) :
    letI := certifiedRetainedAtlas hT
    letI := certifiedOffLimitAtlas hT
    IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (retainedIntoOffLimit hT) x := by
  let : ChartedSpace H4 (definingData T hT).Retained := certifiedRetainedAtlas hT
  let : ChartedSpace H4 (offLimit hT) := certifiedOffLimitAtlas hT
  let : IsManifold (𝓡∂ 4) ∞ (definingData T hT).Retained := certifiedRetained_manifold hT h
  let : IsManifold (𝓡∂ 4) ∞ (offLimit hT) := certifiedOffLimit_manifold hT h
  obtain ⟨i,hx⟩ := certifiedRetained_cover hT x
  let e₀ := certifiedRetainedChart hT i
  let e₁ := certifiedOffLimitChart hT i.1 i.2
  have hm₀ : e₀ ∈ (certifiedRetainedAtlas hT).atlas := ⟨i,rfl⟩
  have hm₁ : e₁ ∈ (certifiedOffLimitAtlas hT).atlas := ⟨i,rfl⟩
  have ha₀ : e₀ ∈ maximalAtlas (𝓡∂ 4) ∞ (definingData T hT).Retained :=
    subset_maximalAtlas hm₀
  have ha₁ : e₁ ∈ maximalAtlas (𝓡∂ 4) ∞ (offLimit hT) := subset_maximalAtlas hm₁
  let φ : PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) (definingData T hT).Retained H4 ∞ :=
    { __ := e₀
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas ha₀
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas ha₀ }
  let ψ : PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) (offLimit hT) H4 ∞ :=
    { __ := e₁
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas ha₁
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas ha₁ }
  let χ := φ.trans ψ.symm
  have hs : χ.source = e₀.source := by
    change e₀.source ∩ (e₀ ⁻¹' e₁.target) = e₀.source
    exact inter_eq_left.mpr fun y hy => (certified_extends hT i (e₀ y) (e₀.map_source hy)).1
  refine ⟨χ,hs.symm ▸ hx,?_⟩
  intro y hy
  have hy' : y ∈ e₀.source := hs ▸ hy
  apply Subtype.ext
  change y.val = (e₁.symm (e₀ y)).val
  rw [(certified_extends hT i (e₀ y) (e₀.map_source hy')).2,e₀.left_inv hy']

private theorem certifiedRetained_smooth (h : CertifiedOffLimitCompatibility hT) :
    letI := certifiedRetainedAtlas hT
    letI := certifiedOffLimitAtlas hT
    PlacementContractR3.SmoothEmbedding4 (retainedIntoOffLimit hT) := by
  let : ChartedSpace H4 (definingData T hT).Retained := certifiedRetainedAtlas hT
  let : ChartedSpace H4 (offLimit hT) := certifiedOffLimitAtlas hT
  let : IsManifold (𝓡∂ 4) ∞ (definingData T hT).Retained := certifiedRetained_manifold hT h
  let : IsManifold (𝓡∂ 4) ∞ (offLimit hT) := certifiedOffLimit_manifold hT h
  exact ⟨fun x => (certifiedRetained_localDiffeomorph hT h x).contMDiffAt,
    retainedIntoOffLimit_embedding hT,
    fun x => ((certifiedRetained_localDiffeomorph hT h x).mfderivToContinuousLinearEquiv
      (by simp)).injective⟩

theorem retainedGeometryR4_actual_of_compatibility (h : CertifiedOffLimitCompatibility hT) :
    Nonempty (RetainedGeometryR4 (actualSBDefiningData T hT)) := by
  refine ⟨{
    hausdorff := definingQuotientT2 _ (region_eq hT)
    dense := actual_retained_dense _ (region_eq hT)
    endPoint := actualEndRepresentative _ (region_eq hT)
    attaching_mem := root_openAttaching_mem _ (region_eq hT)
    finiteCharts := fun n c => (certifiedRetainedChart hT ⟨n,c⟩).symm
    source_eq := fun n c => Set.ext (certifiedRetained_target hT ⟨n,c⟩)
    value_eq := fun n c => certifiedRetained_value hT ⟨n,c⟩
    charts := certifiedRetainedAtlas hT
    atlas_eq := ?_
    manifold := certifiedRetained_manifold hT h
    regular := offLimit hT
    regular_eq := rfl
    retained_regular := fun x => retained_subset_offLimit hT x.property
    regularCharts := certifiedOffLimitAtlas hT
    regularManifold := certifiedOffLimit_manifold hT h
    regular_chart_eq := ?_
    retained_smooth := certifiedRetained_smooth hT h }⟩
  · ext e
    change e ∈ range (certifiedRetainedChart hT) ↔ _
    constructor
    · rintro ⟨⟨n,c⟩,rfl⟩
      exact mem_iUnion.mpr ⟨n,c,OpenPartialHomeomorph.symm_symm _⟩
    · intro he
      obtain ⟨n,c,hc⟩ := mem_iUnion.mp he
      exact ⟨⟨n,c⟩,(OpenPartialHomeomorph.symm_symm _).symm.trans hc⟩
  · intro n c
    exact ⟨certifiedOffLimitChart hT n c,⟨⟨n,c⟩,rfl⟩,
      fun p hp => (certified_extends hT ⟨n,c⟩ p hp).1,
      fun p hp => (certified_extends hT ⟨n,c⟩ p hp).2⟩

end Poincare4D.PlacementContractR4
