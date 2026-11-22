import H2KMarkSubmersion
import H2KFrontierBase

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport
open DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem mark_noncritical_surjective (f : W U → ℝ) (x : W U)
    (h : ¬ Morse.IsCriticalPointAt nativeModel f x) :
    Surjective (mfderiv nativeModel 𝓘(ℝ) f x) := by
  change Surjective (mvfderiv nativeModel f x)
  have he : ∃ v, mvfderiv nativeModel f x v ≠ 0 := by
    by_contra! hz
    apply h
    exact ContinuousLinearMap.ext hz
  obtain ⟨v,hv⟩ := he
  intro t
  exact ⟨(t / mvfderiv nativeModel f x v) • v,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]⟩

theorem mark_end_depth_rank (O : AnchoredOutput seed) (i : ℕ) (s : Bool) (x : W U) :
    Surjective (mfderiv nativeModel 𝓘(ℝ) (ridgeDepth O i s) x) := by
  apply mark_noncritical_surjective
  have hb := (ridgeDepth_smooth O i s).contMDiffAt (x := x)
  cases s
  · exact CappedEndRounding.noncritical_of_vertical_derivative U _ x hb
      (fun t => t-squeezeScale O i/2) 1 one_ne_zero
      ((hasDerivAt_id (level U x)).sub_const _) (fun _ => rfl)
  · exact CappedEndRounding.noncritical_of_vertical_derivative U _ x hb
      (fun t => 1-squeezeScale O i/2-t) (-1) (by norm_num)
      ((hasDerivAt_id (level U x)).const_sub _) (fun _ => rfl)

theorem mark_raw_bottom_germ (O : AnchoredOutput seed) (i : ℕ)
    {S : Set (W U)} (hS : S ⊆ whole O i) (p : P)
    (hp : bottom (U : Set P) p ∈ interior S) :
    let b := squeezeScale O i
    let x := bottomSlice U (squeezeScale_pos O i) ((squeezeScale_le O i).trans (by norm_num)) p
    ∀ᶠ y in 𝓝 x, y ∈ smoothImage O i hS ↔ 0 ≤ ridgeDepth O i false y := by
  dsimp only
  let b := squeezeScale O i
  let h₁ := squeezeScale_pos O i
  let h₂ := (squeezeScale_le O i).trans (show (1/8:ℝ) ≤ 1/4 by norm_num)
  let x := bottomSlice U h₁ h₂ p
  have hpre : bottomPreimage b x = bottom (U : Set P) p := bottomSlice_read h₁ h₂ p
  have hnear : ∀ᶠ y in 𝓝 x, bottomPreimage b y ∈ interior S :=
    (bottomPreimage_continuous b).continuousAt.eventually
      (isOpen_interior.mem_nhds (hpre.symm ▸ hp))
  have hread : level U x < 3*b/4 := by rw [bottomSlice_level]; linarith
  filter_upwards [hnear,(isOpen_Iio.preimage (continuous_level U)).mem_nhds hread] with y hy hz
  change (y ∈ smoothImage O i hS) ↔ 0 ≤ level U y-b/2
  constructor
  · intro h
    exact sub_nonneg.2 (smoothImage_bounds O i hS h).1
  · intro h
    exact (smoothImage_bottom_read O i hS ⟨sub_nonneg.1 h,hz.le⟩).2 (interior_subset hy)

theorem mark_raw_top_germ (O : AnchoredOutput seed) (i : ℕ)
    {S : Set (W U)} (hS : S ⊆ whole O i) (p : U)
    (hp : top (U : Set P) p ∈ interior S) :
    let b := squeezeScale O i
    let x := topSlice U (squeezeScale_pos O i) ((squeezeScale_le O i).trans (by norm_num)) p
    ∀ᶠ y in 𝓝 x, y ∈ smoothImage O i hS ↔ 0 ≤ ridgeDepth O i true y := by
  dsimp only
  let b := squeezeScale O i
  let h₁ := squeezeScale_pos O i
  let h₂ := (squeezeScale_le O i).trans (show (1/8:ℝ) ≤ 1/4 by norm_num)
  let x := topSlice U h₁ h₂ p
  have hcap : x ∈ backedByCap U := p.property
  have hpre : topPreimage b x = top (U : Set P) p := topSlice_read h₁ h₂ p
  have hnear : ∀ᶠ y in 𝓝 x, topPreimage b y ∈ interior S :=
    ((topPreimage_continuousOn_cap b).continuousAt ((backedByCap_open U).mem_nhds hcap)).eventually
      (isOpen_interior.mem_nhds (hpre.symm ▸ hp))
  have hread : 1-3*b/4 < level U x := by rw [topSlice_level]; linarith
  filter_upwards [hnear,(backedByCap_open U).mem_nhds hcap,
    (isOpen_Ioi.preimage (continuous_level U)).mem_nhds hread] with y hy hc hz
  change (y ∈ smoothImage O i hS) ↔ 0 ≤ 1-b/2-level U y
  constructor
  · intro h
    exact sub_nonneg.2 (smoothImage_bounds O i hS h).2
  · intro h
    exact (smoothImage_top_read O i hS ⟨hc,hz.le,sub_nonneg.1 h⟩).2 (interior_subset hy)

end Poincare4D.H2K
