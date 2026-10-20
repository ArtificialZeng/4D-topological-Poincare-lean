import NativeModelFlowExits

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
namespace RelativeGradientFlow
variable {D:GradientLikeStrip fiveModel g a b crit} (F:RelativeGradientFlow D)

omit [T2Space P] in
theorem flow_level_unique (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {c : ℝ}
    (hcU : ∀ y, g y = c → dfV fiveModel g D.V y = -1) {x : CappedCylinder (U:Set P)} {t t' : ℝ} (ht : g (F.flow t x) = c)
    (ht' : g (F.flow t' x) = c) : t = t' := by
  have key : ∀ t t' : ℝ, t < t' → g (F.flow t x) = c → g (F.flow t' x) = c → False := by
    intro t t' htt' ht ht'
    set φ : ℝ → ℝ := fun s => g (F.flow s x) with hg
    have hanti : Antitone φ := F.f_flow_antitone hf x
    have hconst : ∀ s ∈ Icc t t', φ s = c := fun s hs =>
      le_antisymm (ht ▸ hanti hs.1) (ht' ▸ hanti hs.2)
    have h1 : HasDerivWithinAt φ (-1) (Ici t) t := by
      have := (F.hasDerivAt_f_flow hf x t).hasDerivWithinAt (s := Ici t)
      rwa [hcU _ ht] at this
    have h2 : HasDerivWithinAt φ 0 (Ici t) t := by
      refine (hasDerivWithinAt_const t (Ici t) c).congr_of_eventuallyEq ?_
        (hconst t ⟨le_rfl, htt'.le⟩)
      filter_upwards [Icc_mem_nhdsGE htt'] with s hs
      exact hconst s hs
    have := (uniqueDiffWithinAt_Ici t).eq_deriv _ h1 h2
    norm_num at this
  rcases lt_trichotomy t t' with h | h | h
  · exact absurd (key t t' h ht ht') id
  · exact h
  · exact absurd (key t' t h ht' ht) id

end RelativeGradientFlow

theorem flow_eq_of_agree_levels {D₁ D₂ : GradientLikeStrip fiveModel g a b crit}
    (F₁:RelativeGradientFlow D₁) (F₂:RelativeGradientFlow D₂)
    (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {ℓ c : ℝ} (hℓ : ℓ ∈ Icc a b) (hc : c ∈ Icc a b)
    (hunit : ∀ y, g y ∈ uIcc ℓ c → ∀ p hp, y ∉ D₁.smallBall p hp) {O : Set (CappedCylinder (U:Set P))} (hUo : IsOpen O)
    (hV : ∀ x ∈ O, D₁.V x = D₂.V x) (hU : ∀ y, g y ∈ uIcc ℓ c → y ∈ O) {x : CappedCylinder (U:Set P)} (hx : g x = ℓ) :
    F₂.flow (ℓ - c) x = F₁.flow (ℓ - c) x := by
  have hlev := F₁.f_flow_eq_sub_of_levels hf (x := x) (T := ℓ - c) (by rw [hx]; exact hℓ)
    (by rw [hx, sub_sub_cancel]; exact hc) (by rw [hx, sub_sub_cancel]; exact hunit)
  have hmem : ∀ s ∈ uIcc 0 (ℓ - c), F₁.flow s x ∈ O := fun s hs => by
    apply hU
    rw [hlev s hs, hx]
    have := sub_mem_uIcc_of_mem_uIcc (ℓ := ℓ) hs
    rwa [sub_sub_cancel] at this
  rcases le_or_gt 0 (ℓ - c) with h | h
  · rw [uIcc_of_le h] at hmem
    exact relative_flow_eq_of_agree F₁ F₂ hUo hV (fun s hs => hmem s (Ico_subset_Icc_self hs)) _
      (right_mem_Icc.2 h)
  · rw [uIcc_of_ge h.le] at hmem
    have := relative_flow_eq_of_agree_neg F₁ F₂ hUo hV (T := c - ℓ) (by linarith)
      (fun s hs => hmem s ⟨by linarith [hs.1], hs.2.le⟩) (ℓ - c) ⟨by linarith, by linarith⟩
    exact this

theorem flow_image_eq_of_agree_levels {D₁ D₂ : GradientLikeStrip fiveModel g a b crit}
    (F₁:RelativeGradientFlow D₁) (F₂:RelativeGradientFlow D₂)
    (hf : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g) {ℓ c : ℝ} (hℓ : ℓ ∈ Icc a b) (hc : c ∈ Icc a b)
    (hunit : ∀ y, g y ∈ uIcc ℓ c → ∀ p hp, y ∉ D₁.smallBall p hp) {O : Set (CappedCylinder (U:Set P))} (hUo : IsOpen O)
    (hV : ∀ x ∈ O, D₁.V x = D₂.V x) (hU : ∀ y, g y ∈ uIcc ℓ c → y ∈ O) {K : Set (CappedCylinder (U:Set P))}
    (hK : ∀ x ∈ K, g x = ℓ) : F₂.flow (ℓ - c) '' K = F₁.flow (ℓ - c) '' K :=
  image_congr fun x hx => flow_eq_of_agree_levels F₁ F₂ hf hℓ hc hunit hUo hV hU (hK x hx)

end Poincare4D.NativeRelativeCriticalSwap
