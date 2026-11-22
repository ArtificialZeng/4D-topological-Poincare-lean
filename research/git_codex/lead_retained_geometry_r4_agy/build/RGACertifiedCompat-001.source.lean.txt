import RGAStatements
import ActualOffLimitRetainedSmooth

/-!
# T2 (Part 2a): Chart Transport & Compatibility Helpers for `actualSBDefiningData`

Given the frozen cross-stage hypothesis `ActualCertifiedStageCompat T hT`, proves smooth
compatibility across stages for the transported off-limit and retained charts of
`ActualSBDefining.actualSBDefiningData T hT`.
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
open CorrectedPresentation
open ActualSBDefining (actualSBDefiningData certifiedSmoothStage)
open ActualStableStage
  (stableDomain nonempty_stableDomain stablePoint stablePoint_openEmbedding stable_iff)
open ActualOffLimitStage
  (offLimit offStageDomain nonempty_offStageDomain offLimitPoint
   offLimitPoint_openEmbedding offLimitPoint_stageMap offStageDomain_mono
   mem_offStageDomain_stageMap)
open SmoothStageLead (H4 Compat compat_of_local)
open SBA5 (transport transport_source transport_apply transport_compat)

variable {T : LevelTree} (hT : NoTerminalVertices T)

abbrev certD : SBDefiningData T := actualSBDefiningData T hT

theorem cert_region_eq : (certD hT).region = definingRegion T := rfl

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

def certOffChart (n : ℕ) (e : (certD hT).FiniteChart n) :
    OpenPartialHomeomorph (offLimit hT) H4 :=
  transport (offStageDomain hT n n) (nonempty_offStageDomain hT n) (offLimitPoint hT n)
    (offLimitPoint_openEmbedding hT n) e.val

def certRetChart (n : ℕ) (e : (certD hT).FiniteChart n) :
    OpenPartialHomeomorph (ActualStableStage.definingData T hT).Retained H4 :=
  transport (stableDomain hT n n) (nonempty_stableDomain hT n) (stablePoint hT n)
    (stablePoint_openEmbedding hT n) e.val

def certFinChart (n : ℕ) (e : (certD hT).FiniteChart n) :
    OpenPartialHomeomorph H4 (ActualStableStage.definingData T hT).Retained :=
  (certRetChart hT n e).symm

theorem certOffChart_compat (hcomp : ActualCertifiedStageCompat T hT)
    (n m : ℕ) (e : (certD hT).FiniteChart n) (f : (certD hT).FiniteChart m) :
    Compat (certOffChart hT n e) (certOffChart hT m f) := by
  suffices ordered : ∀ {a b : ℕ}, a ≤ b → ∀ (ea : (certD hT).FiniteChart a)
      (eb : (certD hT).FiniteChart b), Compat (certOffChart hT a ea) (certOffChart hT b eb) by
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
  have hx := (certOffChart hT a ea).map_target hy.1
  rw [certOffChart, transport_source] at hx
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
  have hcompat_gb : Compat g (certOffChart hT b eb) :=
    transport_compat _ _ _ _ ψ eb.val (partialDiffeo_chart_compat φ ea.property eb.property)
  have heq_ag : (certOffChart hT a ea).restr U ≈ g.restr U := by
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
        rw [certOffChart, transport_source]
        exact ⟨z, hze, rfl⟩
    · intro w hw
      rw [OpenPartialHomeomorph.restr_source' _ _ hU_open] at hw
      obtain ⟨z, ⟨hzφ, _⟩, rfl⟩ := hw.2
      let zb : offStageDomain hT b b :=
        ⟨stageMap T h z.val, offStageDomain_mono hT b h
          ((mem_offStageDomain_stageMap hT h).mpr z.property)⟩
      have hfz : φ.toPartialEquiv z.val = zb.val := (hφeq hzφ).symm
      change certOffChart hT a ea (offLimitPoint hT a z) = g (offLimitPoint hT a z)
      rw [certOffChart, transport_apply, ← offLimitPoint_stageMap hT h z, transport_apply]
      change ea.val z.val = ea.val (φ.toPartialEquiv.symm zb.val)
      rw [← hfz, φ.toPartialEquiv.left_inv hzφ]
  have hmemU : (certOffChart hT a ea).symm y ∈ U := by
    change (transport (offStageDomain hT a a) (nonempty_offStageDomain hT a) (offLimitPoint hT a)
      (offLimitPoint_openEmbedding hT a) ea.val).symm y ∈ U
    rw [← hxy]; exact ⟨x, ⟨hxφ, hxe⟩, rfl⟩
  have hself : Compat (certOffChart hT a ea) ((certOffChart hT a ea).restr U) :=
    (compat_restr_left (compat_of_mem_atlas (X := Stage T a) ea.property ea.property |>
      transport_compat _ _ _ _ ea.val ea.val) hU_open).symm
  have h1 : Compat (certOffChart hT a ea) (g.restr U) :=
    (contDiffGroupoid ∞ (𝓡∂ 4)).mem_of_eqOnSource hself
      (OpenPartialHomeomorph.EqOnSource.trans' (refl _) (Setoid.symm heq_ag))
  refine ⟨g.restr U, ?_, h1, compat_restr_left hcompat_gb hU_open⟩
  rw [OpenPartialHomeomorph.restr_source' _ _ hU_open]
  refine ⟨?_, hmemU⟩
  have hsrc : (certOffChart hT a ea).source ∩ U = g.source ∩ U := by
    have h0 := heq_ag.1
    rwa [OpenPartialHomeomorph.restr_source' _ _ hU_open,
         OpenPartialHomeomorph.restr_source' _ _ hU_open] at h0
  exact ((Set.ext_iff.mp hsrc _).mp ⟨(certOffChart hT a ea).map_target hy.1, hmemU⟩).1

theorem certFinChart_extends (n : ℕ) (c : (certD hT).FiniteChart n) :
    (certFinChart hT n c).source ⊆ (certOffChart hT n c).target ∧
    ∀ p ∈ (certFinChart hT n c).source,
      ((certOffChart hT n c).symm p).val = (certFinChart hT n c p).val := by
  constructor
  · intro p hp
    have hy := (certRetChart hT n c).map_target hp
    rw [certRetChart, transport_source] at hy
    obtain ⟨x, hxc, he⟩ := hy
    have hv : c.val x.val = p := by
      have h1 : certRetChart hT n c (stablePoint hT n x) = c.val x.val :=
        transport_apply _ _ _ _ c.val x
      rw [← h1, he]
      exact (certRetChart hT n c).right_inv hp
    let xo : offStageDomain hT n n := ⟨x.val, x.property.2⟩
    have hxo : offLimitPoint hT n xo ∈ (certOffChart hT n c).source := by
      rw [certOffChart, transport_source]; exact ⟨xo, hxc, rfl⟩
    have hm := (certOffChart hT n c).map_source hxo
    rwa [certOffChart, transport_apply, hv] at hm
  · intro p hp
    have hy := (certRetChart hT n c).map_target hp
    rw [certRetChart, transport_source] at hy
    obtain ⟨x, hxc, he⟩ := hy
    have hv : c.val x.val = p := by
      have h1 : certRetChart hT n c (stablePoint hT n x) = c.val x.val :=
        transport_apply _ _ _ _ c.val x
      rw [← h1, he]
      exact (certRetChart hT n c).right_inv hp
    let xo : offStageDomain hT n n := ⟨x.val, x.property.2⟩
    have hxo : offLimitPoint hT n xo ∈ (certOffChart hT n c).source := by
      rw [certOffChart, transport_source]; exact ⟨xo, hxc, rfl⟩
    have hval : certOffChart hT n c (offLimitPoint hT n xo) = p :=
      (transport_apply _ _ _ _ c.val xo).trans hv
    have hlo : (certOffChart hT n c).symm p = offLimitPoint hT n xo := by
      rw [← hval, (certOffChart hT n c).left_inv hxo]
    rw [hlo]
    have he' : stablePoint hT n x = (certRetChart hT n c).symm p := he
    change (offLimitPoint hT n xo).val = ((certRetChart hT n c).symm p).val
    rw [← he']; rfl

theorem certRetChart_compat (hcomp : ActualCertifiedStageCompat T hT)
    (n m : ℕ) (e : (certD hT).FiniteChart n) (f : (certD hT).FiniteChart m) :
    Compat (certRetChart hT n e) (certRetChart hT m f) := by
  have hce := certOffChart_compat hT hcomp n m e f
  have hopen : IsOpen ((certRetChart hT n e).symm.trans (certRetChart hT m f)).source :=
    ((certRetChart hT n e).symm.trans (certRetChart hT m f)).open_source
  refine (contDiffGroupoid ∞ (𝓡∂ 4)).mem_of_eqOnSource
    (closedUnderRestriction' hce hopen) ⟨?_, ?_⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ hopen]
    refine (inter_eq_right.mpr ?_).symm
    intro p hp
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hp ⊢
    refine ⟨(certFinChart_extends hT n e).1 hp.1, ?_⟩
    have hmem : (certRetChart hT n e).symm p ∈ (certRetChart hT m f).source := hp.2
    rw [certRetChart, transport_source] at hmem
    obtain ⟨x, hxf, he⟩ := hmem
    let xo : offStageDomain hT m m := ⟨x.val, x.property.2⟩
    have heq : (certOffChart hT n e).symm p = offLimitPoint hT m xo :=
      Subtype.ext (((certFinChart_extends hT n e).2 p hp.1).trans (congrArg Subtype.val he.symm))
    rw [mem_preimage, heq, certOffChart, transport_source]
    exact ⟨xo, hxf, rfl⟩
  · intro p hp
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hp
    have hmem : (certRetChart hT n e).symm p ∈ (certRetChart hT m f).source := hp.2
    rw [certRetChart, transport_source] at hmem
    obtain ⟨x, _, he⟩ := hmem
    let xo : offStageDomain hT m m := ⟨x.val, x.property.2⟩
    have heq : (certOffChart hT n e).symm p = offLimitPoint hT m xo :=
      Subtype.ext (((certFinChart_extends hT n e).2 p hp.1).trans (congrArg Subtype.val he.symm))
    change certRetChart hT m f ((certRetChart hT n e).symm p) =
      certOffChart hT m f ((certOffChart hT n e).symm p)
    rw [heq, ← he, certOffChart, certRetChart, transport_apply, transport_apply]

end Poincare4D.PlacementContractR4
