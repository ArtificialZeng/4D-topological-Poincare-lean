import RGACertifiedCompat
import ActualRetainedDensity

/-!
# T2 (Part 2b): Compiled Reduction for Literal `ActualSBDefining.actualSBDefiningData`

Proves `retainedGeometryR4_actual_of_stageCompat`:
given the frozen cross-stage local-diffeomorphism hypothesis `ActualCertifiedStageCompat T hT`
on `ActualSBDefining.certifiedSmoothStage`, constructs `Nonempty (RetainedGeometryR4 (actualSBDefiningData T hT))`.
-/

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
open CorrectedPresentation
open ActualSBDefining (actualSBDefiningData certifiedSmoothStage)
open ActualStableStage
  (definingData stableDomain stablePoint stable_iff)
open ActualOffLimitStage
  (offLimit retained_subset_offLimit iUnion_q_outsideLevel offLimitPoint_range)
open SmoothStageLead (H4 chartedOf isManifoldOf)
open SBA5 (transport_source transport_apply)

variable {T : LevelTree} (hT : NoTerminalVertices T)

/-- Compiled reduction for literal `ActualSBDefining.actualSBDefiningData T hT`,
conditional ONLY on the frozen cross-stage compatibility statement `ActualCertifiedStageCompat T hT`. -/
theorem retainedGeometryR4_actual_of_stageCompat (hcomp : ActualCertifiedStageCompat T hT) :
    Nonempty (RetainedGeometryR4 (actualSBDefiningData T hT)) := by
  have hretCover : ∀ y : (definingData T hT).Retained,
      ∃ i : Σ n : ℕ, (certD hT).FiniteChart n, y ∈ (certRetChart hT i.1 i.2).source := by
    intro y
    obtain ⟨n, x, he, hy⟩ := actual_stableFinitePoint_cover (certD hT) (cert_region_eq hT) y
    let sx : stableDomain hT n n := ⟨x, (stable_iff hT n x).mp ⟨y, he, hy⟩⟩
    let : ChartedSpace H4 (Stage T n) := (certifiedSmoothStage T n).charts
    refine ⟨⟨n, chartAt H4 x, chart_mem_atlas H4 x⟩, ?_⟩
    rw [certRetChart, transport_source]
    exact ⟨sx, mem_chart_source H4 x, Subtype.ext he.symm⟩
  have hoffCover : ∀ y : offLimit hT,
      ∃ i : Σ n : ℕ, (certD hT).FiniteChart n, y ∈ (certOffChart hT i.1 i.2).source := by
    intro y
    have hy : y.val ∈ ⋃ n, (definingData T hT).q '' outsideLevel (definingData T hT) n :=
      (iUnion_q_outsideLevel hT).symm ▸ y.property
    obtain ⟨n, hn⟩ := mem_iUnion.mp hy
    have hx : y ∈ range (ActualOffLimitStage.offLimitPoint hT n) := by
      rw [offLimitPoint_range]; exact hn
    obtain ⟨x, rfl⟩ := hx
    let : ChartedSpace H4 (Stage T n) := (certifiedSmoothStage T n).charts
    refine ⟨⟨n, chartAt H4 x.val, chart_mem_atlas H4 x.val⟩, ?_⟩
    rw [certOffChart, transport_source]
    exact ⟨x, mem_chart_source H4 x.val, rfl⟩
  let rCharts : ChartedSpace H4 (definingData T hT).Retained :=
    chartedOf (fun i : Σ n : ℕ, (certD hT).FiniteChart n => certRetChart hT i.1 i.2) hretCover
  let oCharts : ChartedSpace H4 (offLimit hT) :=
    chartedOf (fun i : Σ n : ℕ, (certD hT).FiniteChart n => certOffChart hT i.1 i.2) hoffCover
  have hrMan : letI := rCharts; IsManifold (𝓡∂ 4) ∞ (definingData T hT).Retained :=
    isManifoldOf _ hretCover (fun i j => certRetChart_compat hT hcomp i.1 j.1 i.2 j.2)
  have hoMan : letI := oCharts; IsManifold (𝓡∂ 4) ∞ (offLimit hT) :=
    isManifoldOf _ hoffCover (fun i j => certOffChart_compat hT hcomp i.1 j.1 i.2 j.2)
  have hsrc : ∀ n (c : (certD hT).FiniteChart n),
      (certFinChart hT n c).source =
        {p | p ∈ c.val.target ∧ (certD hT).stableFinitePoint n (c.val.symm p)} := by
    intro n c
    ext p
    change p ∈ (certRetChart hT n c).target ↔ _
    constructor
    · intro hp
      have hy := (certRetChart hT n c).map_target hp
      rw [certRetChart, transport_source] at hy
      obtain ⟨x, hx, he⟩ := hy
      have hv : c.val x.val = p := by
        have h1 : certRetChart hT n c (stablePoint hT n x) = c.val x.val :=
          transport_apply _ _ _ _ c.val x
        rw [← h1, he]
        exact (certRetChart hT n c).right_inv hp
      refine ⟨hv ▸ c.val.map_source hx, ?_⟩
      rw [← hv, c.val.left_inv hx]
      exact (stable_iff hT n x.val).mpr x.property
    · rintro ⟨hp, hs⟩
      let x : stableDomain hT n n := ⟨c.val.symm p, (stable_iff hT n _).mp hs⟩
      have hx : stablePoint hT n x ∈ (certRetChart hT n c).source := by
        rw [certRetChart, transport_source]; exact ⟨x, c.val.map_target hp, rfl⟩
      have hy := (certRetChart hT n c).map_source hx
      rwa [certRetChart, transport_apply, show x.val = c.val.symm p from rfl, c.val.right_inv hp] at hy
  have hval : ∀ n (c : (certD hT).FiniteChart n) p, p ∈ (certFinChart hT n c).source →
      (certFinChart hT n c p).val = (certD hT).finitePoint n (c.val.symm p) := by
    intro n c p hp
    obtain ⟨ht, hs⟩ := (Set.ext_iff.mp (hsrc n c) p).mp hp
    let x : stableDomain hT n n := ⟨c.val.symm p, (stable_iff hT n _).mp hs⟩
    have hx : stablePoint hT n x ∈ (certRetChart hT n c).source := by
      rw [certRetChart, transport_source]; exact ⟨x, c.val.map_target ht, rfl⟩
    have hv : certRetChart hT n c (stablePoint hT n x) = p :=
      (transport_apply _ _ _ _ c.val x).trans (c.val.right_inv ht)
    change ((certRetChart hT n c).symm p).val = (stablePoint hT n x).val
    exact congrArg Subtype.val
      ((congrArg (certRetChart hT n c).symm hv).symm.trans ((certRetChart hT n c).left_inv hx))
  refine ⟨{
    hausdorff := definingQuotientT2 (certD hT) (cert_region_eq hT)
    dense := actual_retained_dense (certD hT) (cert_region_eq hT)
    endPoint := actualEndRepresentative (certD hT) (cert_region_eq hT)
    attaching_mem := root_openAttaching_mem (certD hT) (cert_region_eq hT)
    finiteCharts := certFinChart hT
    source_eq := hsrc
    value_eq := hval
    charts := rCharts
    atlas_eq := by
      ext e
      change e ∈ range (fun i : Σ n : ℕ, (certD hT).FiniteChart n => certRetChart hT i.1 i.2) ↔ _
      constructor
      · rintro ⟨⟨n, f⟩, rfl⟩
        exact mem_iUnion.mpr ⟨n, f, OpenPartialHomeomorph.symm_symm _⟩
      · intro he
        obtain ⟨n, f, hf⟩ := mem_iUnion.mp he
        exact ⟨⟨n, f⟩, (OpenPartialHomeomorph.symm_symm _).symm.trans hf⟩
    manifold := hrMan
    regular := offLimit hT
    regular_eq := rfl
    retained_regular := fun x => retained_subset_offLimit hT x.property
    regularCharts := oCharts
    regularManifold := hoMan
    regular_chart_eq := fun n c =>
      ⟨certOffChart hT n c, ⟨⟨n, c⟩, rfl⟩,
        (certFinChart_extends hT n c).1, (certFinChart_extends hT n c).2⟩
    retained_smooth := by
      let : ChartedSpace H4 (definingData T hT).Retained := rCharts
      let : ChartedSpace H4 (offLimit hT) := oCharts
      let : IsManifold (𝓡∂ 4) ∞ (definingData T hT).Retained := hrMan
      let : IsManifold (𝓡∂ 4) ∞ (offLimit hT) := hoMan
      have hloc : ∀ x : (definingData T hT).Retained,
          IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞
            (fun y : (definingData T hT).Retained =>
              (⟨y.val, retained_subset_offLimit hT y.property⟩ : offLimit hT)) x := by
        intro x
        obtain ⟨⟨n, c⟩, hx⟩ := hretCover x
        let e₀ := certRetChart hT n c
        let e₁ := certOffChart hT n c
        have ha₀ : e₀ ∈ maximalAtlas (𝓡∂ 4) ∞ (definingData T hT).Retained :=
          subset_maximalAtlas ⟨⟨n, c⟩, rfl⟩
        have ha₁ : e₁ ∈ maximalAtlas (𝓡∂ 4) ∞ (offLimit hT) := subset_maximalAtlas ⟨⟨n, c⟩, rfl⟩
        let φ : PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) (definingData T hT).Retained H4 ∞ :=
          { __ := e₀, contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas ha₀,
            contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas ha₀ }
        let ψ : PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) (offLimit hT) H4 ∞ :=
          { __ := e₁, contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas ha₁,
            contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas ha₁ }
        let χ := φ.trans ψ.symm
        have hs : χ.source = e₀.source := by
          change e₀.source ∩ (e₀ ⁻¹' e₁.target) = e₀.source
          exact inter_eq_left.mpr fun _ hy => (certFinChart_extends hT n c).1 (e₀.map_source hy)
        refine ⟨χ, hs.symm ▸ hx, fun y hy => ?_⟩
        have hy' : y ∈ e₀.source := hs ▸ hy
        apply Subtype.ext
        change y.val = (e₁.symm (e₀ y)).val
        rw [(certFinChart_extends hT n c).2 _ (e₀.map_source hy')]
        change y.val = (e₀.symm (e₀ y)).val
        rw [e₀.left_inv hy']
      exact ⟨fun x => (hloc x).contMDiffAt,
        (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp IsEmbedding.subtypeVal,
        fun x => ((hloc x).mfderivToContinuousLinearEquiv (by simp)).injective⟩
  }⟩

end Poincare4D.PlacementContractR4
