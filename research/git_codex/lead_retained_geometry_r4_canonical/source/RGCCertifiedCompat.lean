import RGXActual
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# T1 (Part 2): Stage-Germ Compatibility ↔ Canonical `RGXActual.CertifiedOffLimitCompatibility`

Ports `certOffChart_compat` from `RGACertifiedCompat.lean:97` onto the canonical `RGXActual`
transported charts `certifiedOffLimitChart`, keeping `StageMapOffLimitLocalDiffeo` and
`ActualCertifiedStageCompat` outside the freeze, and proves the converse equivalence
`ActualCertifiedStageCompat T hT ↔ CertifiedOffLimitCompatibility hT`.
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
open PlacementContractR3 (SBDefiningData Stage stageMap)
open ActualSBDefining (actualSBDefiningData certifiedSmoothStage)
open ActualOffLimitStage
  (offLimit offStageDomain nonempty_offStageDomain offLimitPoint
   offLimitPoint_openEmbedding offLimitPoint_stageMap offStageDomain_mono
   mem_offStageDomain_stageMap)
open SmoothStageLead (H4 Compat compat_of_local)
open SBA5 (transport transport_source transport_apply transport_compat)

/-- Cross-stage local-diffeomorphism compatibility of `D.smoothStage` on off-limit stage domains. -/
def StageMapOffLimitLocalDiffeo {T : LevelTree} (D : SBDefiningData T) : Prop :=
  ∀ n m (h : n ≤ m) (x : Stage T n),
    (D.finiteModel n x).val ∉ ⋃ v, D.region n v →
    letI := (D.smoothStage n).charts
    letI := (D.smoothStage m).charts
    IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (stageMap T h) x

/-- Geometric stage-germ predicate on `ActualSBDefining.actualSBDefiningData T hT` (outside freeze). -/
def ActualCertifiedStageCompat (T : LevelTree) (hT : NoTerminalVertices T) : Prop :=
  StageMapOffLimitLocalDiffeo (actualSBDefiningData T hT)

variable {T : LevelTree} (hT : NoTerminalVertices T)

private theorem compat_of_mem_atlas {X : Type*} [TopologicalSpace X]
    [ChartedSpace H4 X] [IsManifold (𝓡∂ 4) ∞ X]
    {e f : OpenPartialHomeomorph X H4} (he : e ∈ atlas H4 X) (hf : f ∈ atlas H4 X) :
    Compat e f :=
  (contDiffGroupoid ∞ (𝓡∂ 4)).compatible he hf

private theorem compat_restr_left {X : Type*} [TopologicalSpace X]
    {e f : OpenPartialHomeomorph X H4} (h : Compat e f) {U : Set X} (hU : IsOpen U) :
    Compat (e.restr U) f := by
  have hs : IsOpen (f.target ∩ f.symm ⁻¹' U) :=
    f.symm.continuousOn_toFun.isOpen_inter_preimage f.open_target hU
  exact Compat.symm ((contDiffGroupoid ∞ (𝓡∂ 4)).mem_of_eqOnSource
    (closedUnderRestriction' h.symm hs) (f.symm_trans_restr (e := e) hU))

private theorem partialDiffeo_chart_compat {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace H4 X] [IsManifold (𝓡∂ 4) ∞ X]
    [ChartedSpace H4 Y] [IsManifold (𝓡∂ 4) ∞ Y]
    (φ : PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) X Y ∞)
    {e : OpenPartialHomeomorph X H4} (he : e ∈ atlas H4 X)
    {f : OpenPartialHomeomorph Y H4} (hf : f ∈ atlas H4 Y) :
    Compat (φ.toOpenPartialHomeomorph.symm.trans e) f := by
  let eD : PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) X H4 ∞ :=
    { __ := e
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas (subset_maximalAtlas he)
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas (subset_maximalAtlas he) }
  let fD : PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) Y H4 ∞ :=
    { __ := f
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas (subset_maximalAtlas hf)
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas (subset_maximalAtlas hf) }
  let ψ : PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) H4 H4 ∞ := (eD.symm.trans φ).trans fD
  have hmem : ψ.toOpenPartialHomeomorph ∈ contDiffGroupoid ∞ (𝓡∂ 4) := by
    have hm : ψ.toOpenPartialHomeomorph ∈ maximalAtlas (𝓡∂ 4) ∞ H4 :=
      (IsManifold.mem_maximalAtlas_iff_contMDiffOn ψ.toOpenPartialHomeomorph).mpr
        ⟨ψ.contMDiffOn_toFun, ψ.contMDiffOn_invFun⟩
    simpa [OpenPartialHomeomorph.refl_trans, OpenPartialHomeomorph.refl_symm] using
      compatible_of_mem_maximalAtlas (subset_maximalAtlas (chartedSpaceSelf_atlas.mpr rfl)) hm
  have heq : ψ.toOpenPartialHomeomorph = (φ.toOpenPartialHomeomorph.symm.trans e).symm.trans f := by
    change (e.symm.trans φ.toOpenPartialHomeomorph).trans f = _
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  unfold Compat
  rwa [← heq]

/-- Port of `RGACertifiedCompat.certOffChart_compat` onto canonical `RGXActual.certifiedOffLimitChart`:
geometric stage-germ compatibility implies `RGXActual.CertifiedOffLimitCompatibility`. -/
theorem certOffChart_compat (hcomp : ActualCertifiedStageCompat T hT)
    (n m : ℕ) (e : (actualSBDefiningData T hT).FiniteChart n)
    (f : (actualSBDefiningData T hT).FiniteChart m) :
    Compat (certifiedOffLimitChart hT n e) (certifiedOffLimitChart hT m f) := by
  suffices ordered : ∀ {a b : ℕ}, a ≤ b → ∀ (ea : (actualSBDefiningData T hT).FiniteChart a)
      (eb : (actualSBDefiningData T hT).FiniteChart b),
      Compat (certifiedOffLimitChart hT a ea) (certifiedOffLimitChart hT b eb) by
    rcases le_total n m with h | h
    · exact ordered h e f
    · exact (ordered h f e).symm
  intro a b h ea eb
  let : ChartedSpace H4 (Stage T a) := (certifiedSmoothStage T a).charts
  let : IsManifold (𝓡∂ 4) ∞ (Stage T a) := (certifiedSmoothStage T a).manifold
  let : ChartedSpace H4 (Stage T b) := (certifiedSmoothStage T b).charts
  let : IsManifold (𝓡∂ 4) ∞ (Stage T b) := (certifiedSmoothStage T b).manifold
  apply compat_of_local
  intro y hy
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hy
  have hx := (certifiedOffLimitChart hT a ea).map_target hy.1
  rw [certifiedOffLimitChart, transport_source] at hx
  obtain ⟨x, hxe, hxy⟩ := hx
  obtain ⟨φ, hxφ, hφeq⟩ := hcomp a b h x.val x.property
  let ψ : OpenPartialHomeomorph (Stage T b) H4 := φ.toOpenPartialHomeomorph.symm.trans ea.val
  let g : OpenPartialHomeomorph (offLimit hT) H4 :=
    transport (offStageDomain hT b b) (nonempty_offStageDomain hT b) (offLimitPoint hT b)
      (offLimitPoint_openEmbedding hT b) ψ
  let U : Set (offLimit hT) :=
    offLimitPoint hT a '' {z : offStageDomain hT a a | z.val ∈ φ.source ∧ z.val ∈ ea.val.source}
  have hU_open : IsOpen U :=
    (offLimitPoint_openEmbedding hT a).isOpenMap _
      ((φ.open_source.inter ea.val.open_source).preimage continuous_subtype_val)
  have hcompat_gb : Compat g (certifiedOffLimitChart hT b eb) :=
    transport_compat _ _ _ _ ψ eb.val (partialDiffeo_chart_compat φ ea.property eb.property)
  have heq_ag : (certifiedOffLimitChart hT a ea).restr U ≈ g.restr U := by
    constructor
    · rw [OpenPartialHomeomorph.restr_source' _ _ hU_open,
          OpenPartialHomeomorph.restr_source' _ _ hU_open]
      ext w
      constructor
      · rintro ⟨_, hwU⟩
        refine ⟨?_, hwU⟩
        obtain ⟨z, ⟨hzφ, hze⟩, rfl⟩ := hwU
        rw [transport_source]
        let zb : offStageDomain hT b b :=
          ⟨stageMap T h z.val, offStageDomain_mono hT b h
            ((mem_offStageDomain_stageMap hT h).mpr z.property)⟩
        refine ⟨zb, ?_, offLimitPoint_stageMap hT h z⟩
        have hfz : φ.toPartialEquiv z.val = zb.val := (hφeq hzφ).symm
        refine ⟨hfz ▸ φ.map_source hzφ, ?_⟩
        change φ.toPartialEquiv.symm zb.val ∈ ea.val.source
        rw [← hfz, φ.toPartialEquiv.left_inv hzφ]
        exact hze
      · rintro ⟨_, hwU⟩
        refine ⟨?_, hwU⟩
        obtain ⟨z, ⟨_, hze⟩, rfl⟩ := hwU
        rw [certifiedOffLimitChart, transport_source]
        exact ⟨z, hze, rfl⟩
    · intro w hw
      rw [OpenPartialHomeomorph.restr_source' _ _ hU_open] at hw
      obtain ⟨z, ⟨hzφ, _⟩, rfl⟩ := hw.2
      let zb : offStageDomain hT b b :=
        ⟨stageMap T h z.val, offStageDomain_mono hT b h
          ((mem_offStageDomain_stageMap hT h).mpr z.property)⟩
      have hfz : φ.toPartialEquiv z.val = zb.val := (hφeq hzφ).symm
      change certifiedOffLimitChart hT a ea (offLimitPoint hT a z) = g (offLimitPoint hT a z)
      rw [certifiedOffLimitChart, transport_apply, ← offLimitPoint_stageMap hT h z, transport_apply]
      change ea.val z.val = ea.val (φ.toPartialEquiv.symm zb.val)
      rw [← hfz, φ.toPartialEquiv.left_inv hzφ]
  have hmemU : (certifiedOffLimitChart hT a ea).symm y ∈ U := by
    change (transport (offStageDomain hT a a) (nonempty_offStageDomain hT a) (offLimitPoint hT a)
      (offLimitPoint_openEmbedding hT a) ea.val).symm y ∈ U
    rw [← hxy]; exact ⟨x, ⟨hxφ, hxe⟩, rfl⟩
  have hself : Compat (certifiedOffLimitChart hT a ea) ((certifiedOffLimitChart hT a ea).restr U) :=
    (compat_restr_left (compat_of_mem_atlas (X := Stage T a) ea.property ea.property |>
      transport_compat _ _ _ _ ea.val ea.val) hU_open).symm
  have h1 : Compat (certifiedOffLimitChart hT a ea) (g.restr U) :=
    (contDiffGroupoid ∞ (𝓡∂ 4)).mem_of_eqOnSource hself
      (OpenPartialHomeomorph.EqOnSource.trans' (refl _) (Setoid.symm heq_ag))
  refine ⟨g.restr U, ?_, h1, compat_restr_left hcompat_gb hU_open⟩
  rw [OpenPartialHomeomorph.restr_source' _ _ hU_open]
  refine ⟨?_, hmemU⟩
  have hsrc : (certifiedOffLimitChart hT a ea).source ∩ U = g.source ∩ U := by
    have h0 := heq_ag.1
    rwa [OpenPartialHomeomorph.restr_source' _ _ hU_open,
         OpenPartialHomeomorph.restr_source' _ _ hU_open] at h0
  exact ((Set.ext_iff.mp hsrc _).mp ⟨(certifiedOffLimitChart hT a ea).map_target hy.1, hmemU⟩).1

private theorem chartRead {n : ℕ} (e : (actualSBDefiningData T hT).FiniteChart n)
    (z : offStageDomain hT n n) (hz : z.val ∈ e.val.source) :
    offLimitPoint hT n z ∈ (certifiedOffLimitChart hT n e).source ∧
      certifiedOffLimitChart hT n e (offLimitPoint hT n z) = e.val z.val := by
  constructor
  · rw [certifiedOffLimitChart, transport_source]
    exact ⟨z, hz, rfl⟩
  · exact transport_apply _ _ _ _ _ z

/-- Converse direction: `RGXActual.CertifiedOffLimitCompatibility` implies `ActualCertifiedStageCompat`. -/
theorem certifiedOffLimitCompatibility_to_stageCompat
    (hc : CertifiedOffLimitCompatibility hT) : ActualCertifiedStageCompat T hT := by
  intro n m h x hx
  let : ChartedSpace H4 (Stage T n) := (certifiedSmoothStage T n).charts
  let : IsManifold (𝓡∂ 4) ∞ (Stage T n) := (certifiedSmoothStage T n).manifold
  let : ChartedSpace H4 (Stage T m) := (certifiedSmoothStage T m).charts
  let : IsManifold (𝓡∂ 4) ∞ (Stage T m) := (certifiedSmoothStage T m).manifold
  let e : (actualSBDefiningData T hT).FiniteChart n := ⟨chartAt H4 x, chart_mem_atlas H4 x⟩
  let f : (actualSBDefiningData T hT).FiniteChart m :=
    ⟨chartAt H4 (stageMap T h x), chart_mem_atlas H4 (stageMap T h x)⟩
  let a := certifiedOffLimitChart hT n e
  let b := certifiedOffLimitChart hT m f
  let θ := a.symm.trans b
  let eD : PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) (Stage T n) H4 ∞ :=
    { __ := e.val
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas (subset_maximalAtlas e.property)
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas (subset_maximalAtlas e.property) }
  let fD : PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) (Stage T m) H4 ∞ :=
    { __ := f.val
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas (subset_maximalAtlas f.property)
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas (subset_maximalAtlas f.property) }
  let θD : PartialDiffeomorph (𝓡∂ 4) (𝓡∂ 4) H4 H4 ∞ :=
    { __ := θ
      contMDiffOn_toFun := contMDiffOn_of_mem_contDiffGroupoid (hc n m e f)
      contMDiffOn_invFun := by
        change ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ θ.symm θ.symm.source
        apply contMDiffOn_of_mem_contDiffGroupoid
        change (a.symm.trans b).symm ∈ contDiffGroupoid ∞ (𝓡∂ 4)
        rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
        exact hc m n f e }
  let φ := (eD.trans θD).trans fD.symm
  have ex : x ∈ e.val.source := mem_chart_source H4 x
  have fx : stageMap T h x ∈ f.val.source := mem_chart_source H4 (stageMap T h x)
  let xn : offStageDomain hT n n := ⟨x, hx⟩
  let xm : offStageDomain hT m m :=
    ⟨stageMap T h x, offStageDomain_mono hT m h ((mem_offStageDomain_stageMap hT h).mpr xn.property)⟩
  obtain ⟨ha, hra⟩ := chartRead hT e xn ex
  obtain ⟨hb, hrb⟩ := chartRead hT f xm fx
  have heq := offLimitPoint_stageMap hT h xn
  have hinv : a.symm (e.val x) = offLimitPoint hT n xn := by rw [← hra]; exact a.left_inv ha
  have ht : e.val x ∈ θ.source := ⟨hra ▸ a.map_source ha, by change a.symm (e.val x) ∈ b.source; rw [hinv, ← heq]; exact hb⟩
  have htval : θ (e.val x) = f.val (stageMap T h x) := by change b (a.symm (e.val x)) = _; rw [hinv, ← heq]; exact hrb
  refine ⟨φ, ⟨⟨ex, ht⟩, by change θ (e.val x) ∈ f.val.target; rw [htval]; exact f.val.map_source fx⟩, ?_⟩
  intro z hz
  have hz' : (z ∈ e.val.source ∧ e.val z ∈ θ.source) ∧ θ (e.val z) ∈ f.val.target := hz
  have hp : a.symm (e.val z) ∈ a.source := a.map_target hz'.1.2.1
  rw [show a = certifiedOffLimitChart hT n e from rfl, certifiedOffLimitChart, transport_source] at hp
  obtain ⟨zn, hzn, hread⟩ := hp
  have hcoord : e.val zn.val = e.val z := by
    rw [← (chartRead hT e zn hzn).2, hread]; exact a.right_inv hz'.1.2.1
  have hzcoord := e.val.injOn hzn hz'.1.1 hcoord
  let zm : offStageDomain hT m m :=
    ⟨stageMap T h zn.val, offStageDomain_mono hT m h ((mem_offStageDomain_stageMap hT h).mpr zn.property)⟩
  have hpoint : offLimitPoint hT m zm = a.symm (e.val z) := (offLimitPoint_stageMap hT h zn).trans hread
  have hbz : offLimitPoint hT m zm ∈ b.source := hpoint ▸ hz'.1.2.2
  rw [show b = certifiedOffLimitChart hT m f from rfl, certifiedOffLimitChart, transport_source] at hbz
  obtain ⟨zm', hzm', hread'⟩ := hbz
  have hfz : stageMap T h zn.val ∈ f.val.source := by
    change zm.val ∈ f.val.source; rw [← (offLimitPoint_openEmbedding hT m).injective hread']; exact hzm'
  change stageMap T h z = f.val.symm (b (a.symm (e.val z)))
  rw [← hpoint, ← hzcoord, show certifiedOffLimitChart hT m f (offLimitPoint hT m zm) =
    f.val (stageMap T h zn.val) from (chartRead hT f zm hfz).2]
  exact (f.val.left_inv hfz).symm

theorem actualCertifiedStageCompat_iff_certifiedOffLimitCompatibility :
    ActualCertifiedStageCompat T hT ↔ CertifiedOffLimitCompatibility hT :=
  ⟨certOffChart_compat hT, certifiedOffLimitCompatibility_to_stageCompat hT⟩

theorem retainedGeometryR4_actual_of_stageCompat (h : ActualCertifiedStageCompat T hT) :
    Nonempty (RetainedGeometryR4 (actualSBDefiningData T hT)) :=
  retainedGeometryR4_actual_of_compatibility hT (certOffChart_compat hT h)

end Poincare4D.PlacementContractR4
