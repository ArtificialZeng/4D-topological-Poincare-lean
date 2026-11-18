import ActualPrototypeCollapseMargin
import ActualBranchNeighborhoodContraction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum

open Set Metric Topology
open scoped unitInterval Classical
open ActualFrontier (rawRadialClosedDisk signedTubeParam₀_strict_ambient)
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)
open ActualDesignOpenCharts (toPair)

/-- The verified whole-prototype contraction has strict parent radius at every
time. The normal coordinate is the actual lifted normal scaled by (1-t). -/
theorem signedPrototypePlacementContraction_strict (b : Bool)
    (t : unitInterval) (p : Parameters) :
    ‖((signedPrototypePlacementContraction b (t,p)).2 : ℂ)‖ < 2 := by
  let a : ℝ := 1 - (t : ℝ)
  change ‖a • ((signedTubeParam₀ b p).2 : ℂ)‖ < 2
  have ha : 0 ≤ a := sub_nonneg.mpr t.property.2
  have h1 : a ≤ 1 := sub_le_self _ t.property.1
  rw [norm_smul, Real.norm_of_nonneg ha]
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans_lt (signedTubeParam₀_strict_ambient b p)

namespace PrototypeCollapseMargin

variable {b : Bool} {U : Set Parameters} (M : PrototypeCollapseMargin b U)

private def innerMap (p : PrototypeAmbient) : Parameters :=
  signedPrototypePlacementContraction b (prototypeCollapseTime M.δ p, prototypeClamp p)

private theorem continuous_innerMap : Continuous M.innerMap :=
  (signedPrototypePlacementContraction b).continuous_toFun.comp
    ((continuous_prototypeCollapseTime M.δ).prodMk continuous_prototypeClamp)

private def outerMap (p : PrototypeAmbient) : Parameters :=
  prototypeClamp (M.e (prototypeRake M.δ p))

private theorem outerMap_strict {p : PrototypeAmbient}
    (hm : 2 + M.δ / 2 ≤ ‖p.2‖) (hp : p ∈ rawRadialClosedDisk (2 + M.δ)) :
    ‖((M.outerMap p).2 : ℂ)‖ < 2 := by
  have hq := prototypeRake_mem_closedDisk M.positive hm hp
  have he := congrArg Prod.snd (M.raw_image_of_pair hq)
  change ((M.outerMap p).2 : ℂ) = (M.e (prototypeRake M.δ p)).2 at he
  rw [he]
  exact M.image_strict hq

private theorem innerMap_eq_outerMap {p : PrototypeAmbient} (hp : ‖p.2‖ = 2 + M.δ / 2) :
    M.innerMap p = M.outerMap p := by
  unfold innerMap outerMap
  rw [prototypeCollapseTime_zero M.positive hp, (signedPrototypePlacementContraction b).apply_zero,
    prototypeRake_eq_clamp hp, prototypeOpenChart_read, prototypeClamp_toPair]
  rfl

private def collapseRaw (p : PrototypeAmbient) : Parameters :=
  if ‖p.2‖ ≤ 2 + M.δ / 2 then M.innerMap p else M.outerMap p

private theorem continuousOn_collapseRaw :
    ContinuousOn M.collapseRaw (rawRadialClosedDisk (2 + M.δ)) := by
  unfold collapseRaw
  apply ContinuousOn.if
  · intro p hp
    exact M.innerMap_eq_outerMap (frontier_le_subset_eq continuous_snd.norm continuous_const hp.2)
  · exact M.continuous_innerMap.continuousOn
  · have hge : closure {p : PrototypeAmbient | ¬ ‖p.2‖ ≤ 2 + M.δ / 2} ⊆
        {p : PrototypeAmbient | 2 + M.δ / 2 ≤ ‖p.2‖} :=
      closure_minimal (fun p hp => (lt_of_not_ge hp).le) (isClosed_le continuous_const continuous_snd.norm)
    unfold outerMap
    exact continuous_prototypeClamp.comp_continuousOn
      (M.e.continuousOn.comp (continuous_prototypeRake M.δ).continuousOn fun p hp =>
        (M.admitted (prototypeRake_mem_closedDisk M.positive (hge hp.2) hp.1)).1)

private theorem collapseRaw_strict {p : PrototypeAmbient} (hp : p ∈ rawRadialClosedDisk (2 + M.δ)) :
    ‖((M.collapseRaw p).2 : ℂ)‖ < 2 := by
  unfold collapseRaw
  split_ifs with hm
  · exact signedPrototypePlacementContraction_strict b _ _
  · exact M.outerMap_strict (lt_of_not_ge hm).le hp

private def collapseFun (x : Parameters) : Parameters :=
  if x ∈ M.closedImage then M.collapseRaw (M.chartRead x) else x

private theorem raw_outer_wall {x : Parameters} (hx : x ∈ M.closedImage)
    (hw : ‖(M.chartRead x).2‖ = 2 + M.δ) :
    M.collapseRaw (M.chartRead x) = x := by
  have h : ¬ ‖(M.chartRead x).2‖ ≤ 2 + M.δ / 2 := by linarith [M.positive]
  unfold collapseRaw outerMap
  rw [ite_eq_right h, prototypeRake_eq_self M.positive hw, M.chartRead_roundtrip hx, prototypeClamp_toPair]

private theorem continuous_collapseFun : Continuous M.collapseFun := by
  unfold collapseFun
  apply continuous_if
  · intro x hx
    have hk : x ∈ M.closedImage := M.compact_closedImage.isClosed.closure_eq ▸ hx.1
    have ho : x ∉ M.openImage := fun h =>
      hx.2 (interior_maximal M.openImage_subset_closedImage M.open_openImage h)
    exact M.raw_outer_wall hk (M.chartRead_wall hk ho)
  · change ContinuousOn (fun x => M.collapseRaw (M.chartRead x)) (closure M.closedImage)
    rw [M.compact_closedImage.isClosed.closure_eq]
    exact M.continuousOn_collapseRaw.comp M.continuousOn_chartRead (fun _ => M.chartRead_mem)
  · exact continuous_id.continuousOn

/-- Paste the original chart collar calculation to the identity along the
closed outer wall. Both changes occur in the original parameter space. -/
def collapse : C(Parameters, Parameters) :=
  ⟨M.collapseFun, M.continuous_collapseFun⟩

theorem collapse_eq_self_off {x : Parameters} (hx : x ∉ M.closedImage) : M.collapse x = x :=
  ite_eq_right hx

theorem collapse_eq_self_outer_wall {x : Parameters} (hx : x ∈ M.closedImage)
    (hw : ‖(M.chartRead x).2‖ = 2 + M.δ) : M.collapse x = x :=
  (ite_eq_left hx).trans (M.raw_outer_wall hx hw)

theorem collapse_inner {x : Parameters} (hx : x ∈ M.closedImage)
    (hm : ‖(M.chartRead x).2‖ ≤ 2 + M.δ / 2) :
    M.collapse x = signedPrototypePlacementContraction b
      (prototypeCollapseTime M.δ (M.chartRead x), prototypeClamp (M.chartRead x)) := by
  change (if x ∈ M.closedImage then M.collapseRaw (M.chartRead x) else x) = _
  rw [ite_eq_left hx]
  exact ite_eq_left hm

theorem collapse_outer {x : Parameters} (hx : x ∈ M.closedImage)
    (hm : 2 + M.δ / 2 ≤ ‖(M.chartRead x).2‖) :
    toPair (M.collapse x) = prototypeOpenChart b (prototypeRake M.δ (M.chartRead x)) := by
  have he : M.collapse x = M.outerMap (M.chartRead x) := by
    change (if x ∈ M.closedImage then M.collapseRaw (M.chartRead x) else x) = _
    rw [ite_eq_left hx]
    unfold collapseRaw
    by_cases h : ‖(M.chartRead x).2‖ ≤ 2 + M.δ / 2
    · rw [ite_eq_left h]
      exact M.innerMap_eq_outerMap (le_antisymm h hm)
    · exact ite_eq_right h
  rw [he]
  exact M.raw_image_of_pair (prototypeRake_mem_closedDisk M.positive hm (M.chartRead_mem hx))

theorem collapse_core {x : Parameters} (hx : x ∈ M.closedImage)
    (h2 : ‖(M.chartRead x).2‖ ≤ 2) :
    M.collapse x = zeroTubeParam 0 := by
  rw [M.collapse_inner hx (h2.trans (by linarith [M.positive])),
    prototypeCollapseTime_one M.positive h2, (signedPrototypePlacementContraction b).apply_one]
  rfl

theorem collapse_signedTube (p : Parameters) :
    M.collapse (signedTubeParam₀ b p) = zeroTubeParam 0 := by
  have hx := M.signedTube_in_closedImage p
  have hp : toPair p ∈ rawRadialClosedDisk (2 + M.δ) := by
    change ‖(p.2 : ℂ)‖ ≤ 2 + M.δ
    linarith [mem_closedBall_zero_iff.mp p.2.property, M.positive]
  apply M.collapse_core hx
  rw [M.chartRead_eq hp (prototypeOpenChart_read b p)]
  exact mem_closedBall_zero_iff.mp p.2.property

theorem collapse_strict {x : Parameters} (hx : x ∈ M.closedImage) :
    ‖((M.collapse x).2 : ℂ)‖ < 2 := by
  change ‖((if x ∈ M.closedImage then M.collapseRaw (M.chartRead x) else x).2 : ℂ)‖ < 2
  rw [ite_eq_left hx]
  exact M.collapseRaw_strict (M.chartRead_mem hx)

end PrototypeCollapseMargin

/-- For any open neighborhood of the entire actual signed tube, collapse
that whole tube and fix the exterior of a compact subset of that neighborhood.
Every changed point, and its image, has strict parent radius. -/
theorem exists_supported_prototype_collapse (b : Bool) {U : Set Parameters}
    (hU : IsOpen U) (hTube : range (signedTubeParam₀ b) ⊆ U) :
    ∃ (R : C(Parameters,Parameters)) (K : Set Parameters),
      IsCompact K ∧ K ⊆ (U ∩ {x | ‖(x.2 : ℂ)‖ < 2}) ∧
      range (signedTubeParam₀ b) ⊆ K ∧
      EqOn R (fun _ => zeroTubeParam 0) (range (signedTubeParam₀ b)) ∧
      EqOn R id Kᶜ ∧ EqOn R id Uᶜ ∧
      ∀ x, R x ≠ x → ‖((R x).2 : ℂ)‖ < 2 := by
  obtain ⟨M⟩ := exists_prototypeCollapseMargin b hU hTube
  refine ⟨M.collapse,M.closedImage,M.compact_closedImage,fun _ hx => M.closedImage_in hx,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact M.signedTube_in_closedImage p
  · rintro _ ⟨p,rfl⟩
    exact M.collapse_signedTube p
  · exact fun _ hx => M.collapse_eq_self_off hx
  · exact fun _ hx => M.collapse_eq_self_off (fun h => hx (M.closedImage_in h).1)
  · exact fun x hx => M.collapse_strict (not_not.mp fun h => hx (M.collapse_eq_self_off h))

end Poincare4D.ActualDesignDatum
