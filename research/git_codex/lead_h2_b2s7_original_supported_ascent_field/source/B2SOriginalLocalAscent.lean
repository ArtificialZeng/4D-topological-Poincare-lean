import B2SSweptClearance
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

omit [T2Space P] in
/-- Continuity of the differential evaluated on a local section of the
original carrier, including chart sources with boundary. -/
theorem original_rate_continuousOn {L : W U → ℝ}
    (hL : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ L) {O : Set (W U)}
    {Y : (x : W U) → TangentSpace fiveModel x}
    (hY : ContinuousOn (fun x => (⟨x,Y x⟩ : TangentBundle fiveModel (W U))) O) :
    ContinuousOn (dfV fiveModel L Y) O := by
  have hF := hL.continuous_tangentMap (by simp)
  exact continuous_snd.comp_continuousOn
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ)).continuous.comp_continuousOn
      (hF.comp_continuousOn hY))

omit [T2Space P] in
/-- On the actual carrier, a smooth local ascent direction can be kept
strictly above unit rate throughout one admitted neighborhood. -/
theorem original_local_ascent {L : W U → ℝ}
    (hL : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ L) {O : Set (W U)}
    (hO : IsOpen O) {x : W U} (hx : x ∈ O)
    (hneq : mfderiv fiveModel 𝓘(ℝ,ℝ) L x ≠ 0) :
    ∃ (Y : (y : W U) → TangentSpace fiveModel y) (V : Set (W U)),
      IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧
      ContMDiffOn fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5 → ℝ)) ∞
        (fun y => (⟨y,Y y⟩ : TangentBundle fiveModel (W U))) V ∧
      ∀ y ∈ V, 1 < dfV fiveModel L Y y := by
  let l : TangentSpace fiveModel x →L[ℝ] ℝ := mfderiv fiveModel 𝓘(ℝ,ℝ) L x
  have hl : l.toLinearMap ≠ 0 := by
    intro he
    apply hneq
    apply ContinuousLinearMap.ext
    intro w
    have he' := DFunLike.congr_fun he w
    exact he'
  obtain ⟨v, hv⟩ := (LinearMap.surjective hl) (2 : ℝ)
  let e := trivializationAt (Fin 5 → ℝ) (TangentSpace fiveModel : W U → Type) x
  have he : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let a := (e.continuousLinearEquivAt ℝ x he) v
  let Y := fun y => e.symmL ℝ y a
  have hY : ContMDiffOn fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5 → ℝ)) ∞
      (fun y => (⟨y,Y y⟩ : TangentBundle fiveModel (W U))) e.baseSet := by
    apply e.contMDiffOn_section_baseSet_iff.mpr
    apply (contMDiffOn_const (c := a)).congr
    intro y hy
    change (e ⟨y,e.symmL ℝ y a⟩).2 = a
    rw [e.apply_eq_prod_continuousLinearEquivAt ℝ y hy]
    change (e.continuousLinearEquivAt ℝ y hy) (e.symmL ℝ y a) = a
    rw [← e.symm_continuousLinearEquivAt_eq' (R := ℝ) hy]
    exact (e.continuousLinearEquivAt ℝ y hy).apply_symm_apply a
  have h2 : dfV fiveModel L Y x = 2 := by
    change l (e.symmL ℝ x a) = 2
    dsimp only [a]
    rw [← e.symm_continuousLinearEquivAt_eq' (R := ℝ) he]
    exact (congrArg l ((e.continuousLinearEquivAt ℝ x he).symm_apply_apply v)).trans hv
  let V := O ∩ (e.baseSet ∩ (dfV fiveModel L Y) ⁻¹' Ioi (1 : ℝ))
  have hVo : IsOpen V := hO.inter
    ((original_rate_continuousOn hL hY.continuousOn).isOpen_inter_preimage
      e.open_baseSet isOpen_Ioi)
  exact ⟨Y,V,hVo,⟨hx,he,by rw [mem_preimage,h2]; norm_num⟩,inter_subset_left,
    hY.mono (inter_subset_right.trans inter_subset_left),fun _ hy => hy.2.2⟩

end Poincare4D.B2S
