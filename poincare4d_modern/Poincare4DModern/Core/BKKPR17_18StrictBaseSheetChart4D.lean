import Poincare4DModern.Core.OAIRootBaseMeridianTransport4D

/-! The local product-chart hypothesis for a sheet-crossing on the
strict part of the actual model root base. Its entire source is the
strict punctured base times the open normal disk: the chart cannot
see any other root core branch or any higher stage. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

theorem SmoothModelHeight2Grope4D.exists_strictBase_sheetChart
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelHeight2Grope4D b) {p : Euc2}
    (hp : p ∈ strictRootPuncturedBase G.stage1.toThickened.genus) :
    ∃ (W : Set Euc4),
      IsOpen W ∧ euc2ProdToEuc4 (p,0) ∈ W ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ G.stage1.baseMap W ∧
      (∀ z ∈ W, Bijective (fderiv ℝ
        (chartAt Euc4 (G.stage1.baseMap z) ∘ G.stage1.baseMap) z)) ∧
      InjOn G.stage1.baseMap W ∧
      Disjoint (G.stage1.baseMap '' W) K ∧
      (∀ z ∈ W, G.stage1.baseMap z ∈ G.stage1.toThickened.coreSurface ↔
        (euc4ToEuc2Prod z).2=0) ∧
      (∀ z ∈ W, (euc4ToEuc2Prod z).1 ∈ strictRootPuncturedBase G.stage1.toThickened.genus) := by
  let S := G.stage1
  let W : Set Euc4 := {z | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧
    ‖(euc4ToEuc2Prod z).2‖ < 1 ∧ ∀ j : Fin S.toThickened.genus,
      punctureRadius S.toThickened.genus <
      ‖(euc4ToEuc2Prod z).1-punctureCenter S.toThickened.genus j‖}
  have hWo : IsOpen W := by
    change IsOpen ({z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1} ∩
      ({z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 1} ∩
      {z : Euc4 | ∀ j : Fin S.toThickened.genus,
        punctureRadius S.toThickened.genus <
        ‖(euc4ToEuc2Prod z).1 - punctureCenter S.toThickened.genus j‖}))
    apply (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
    apply (isOpen_lt euc4SndCLM.continuous.norm continuous_const).inter
    rw [show {z : Euc4 | ∀ j : Fin S.toThickened.genus, punctureRadius S.toThickened.genus <
        ‖(euc4ToEuc2Prod z).1-punctureCenter S.toThickened.genus j‖} =
      ⋂ j : Fin S.toThickened.genus, {z : Euc4 | punctureRadius S.toThickened.genus <
        ‖(euc4ToEuc2Prod z).1-punctureCenter S.toThickened.genus j‖} by ext z; simp]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm
  have hpW : euc2ProdToEuc4 (p,0) ∈ W := by
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p,0))).1‖ < 1 ∧ _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ⟨hp.1,by simp,hp.2⟩
  let P (z : Euc4) (hz : z ∈ W) : StandardHandle :=
    (⟨(euc4ToEuc2Prod z).1,mem_closedBall_zero_iff.mpr hz.1.le⟩,
      ⟨(euc4ToEuc2Prod z).2,mem_closedBall_zero_iff.mpr hz.2.1.le⟩)
  have hP (z : Euc4) (hz : z ∈ W) : handleToEuc4 (P z hz) = z :=
    euc2ProdToEuc4_euc4ToEuc2Prod z
  have hWsub : W ⊆ handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos := fun z hz =>
    ⟨P z hz,fun j => (hz.2.2 j).le,hP z hz⟩
  have hDom : W ⊆ S.baseOpenDom := hWsub.trans S.base_subset_dom
  have hGeo (z : Euc4) (hz : z ∈ W) :=
    G.strictBase_core_and_higher (x := (euc4ToEuc2Prod z).1) ⟨hz.1,hz.2.2⟩
      (P z hz).2
  refine ⟨W,hWo,hpW,S.contMDiffOn_baseMap.mono hDom,fun z hz => S.bij_fderiv_baseMap z (hDom hz),
    S.injOn_base.mono hWsub,?_,?_,fun z hz => ⟨hz.1,hz.2.2⟩⟩
  · apply S.toThickened.disjoint_K.mono_left
    rintro _ ⟨z,hz,rfl⟩
    have h := (hGeo z hz).1
    change S.baseMap (handleToEuc4 (P z hz)) ∈ S.toThickened.thickening at h
    simpa only [hP z hz] using h
  · intro z hz
    have h := (hGeo z hz).2.1
    change S.baseMap (handleToEuc4 (P z hz)) ∈ S.toThickened.coreSurface ↔
      (euc4ToEuc2Prod z).2=0 at h
    simpa only [hP z hz] using h

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.SmoothModelHeight2Grope4D.exists_strictBase_sheetChart
