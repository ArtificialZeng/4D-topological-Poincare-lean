import H1I1Components
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1I1
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport H1
open ActualClosedTailCompactRegion

/-- Local equality with a real function preserves its critical-point predicate. -/
theorem critical_congr {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] (I : ModelWithCorners ℝ E H)
    [ChartedSpace H M] {f g : M → ℝ} {x : M} (h : f =ᶠ[𝓝 x] g) :
    Morse.IsCriticalPointAt I f x ↔ Morse.IsCriticalPointAt I g x := by
  have hd : mfderiv I 𝓘(ℝ) f x = mfderiv I 𝓘(ℝ) g x := by
    ext v
    exact congrArg (fun L => L v) (h.mfderiv_eq (I := I) (I' := 𝓘(ℝ)))
  unfold Morse.IsCriticalPointAt
  rw [hd]
  rfl

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Delete exactly the compact components with a smooth cutoff. The regular level
is unchanged locally at every surviving boundary point, on all three strata. -/
theorem retained_neat (R : OriginalRealization U) (k : ℕ) :
    Nonempty (NeatFrontier U (retainedSet R k)) := by
  let : SigmaCompactSpace (W U) := sigmaCompact R
  let : LocallyCompactSpace (W U) := ActualImprovedCompactEndComponents.actual_locallyCompactSpace
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    nativeModel (n := (⊤ : ℕ∞)) (retained_closed R k) (deleted_closed R k) (deleted_disjoint R k)
  obtain ⟨m, hm⟩ := (deleted_compact R k).bddAbove_image R.data.smooth.continuous.continuousOn
  let M : ℝ := max 0 (m - R.inputs.level k) + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hlarge : m - M < R.inputs.level k := by
    have := le_max_right 0 (m - R.inputs.level k)
    dsimp [M]; linarith
  let ρ : W U → ℝ := fun x => R.function x - M * χ x
  have h0 : ∀ x ∈ retainedSet R k, χ x = 0 := by
    intro x hx
    exact (show x ∈ {y | χ y = 0} from mem_of_mem_nhds ((mem_nhdsSet_iff_forall.mp hχ0) x hx))
  have h1 : ∀ x ∈ deletedSet R k, χ x = 1 := by
    intro x hx
    exact (show x ∈ {y | χ y = 1} from mem_of_mem_nhds ((mem_nhdsSet_iff_forall.mp hχ1) x hx))
  have heq : retainedSet R k = {x | R.inputs.level k ≤ ρ x} := by
    ext x
    constructor
    · intro hx
      simpa [ρ, h0 x hx] using hx.1
    · intro hx
      by_contra hn
      have hnonneg : 0 ≤ M * χ x := mul_nonneg hM (hχ x).1
      by_cases ha : x ∈ originalTail R k
      · have hdel : x ∈ deletedSet R k := ⟨ha, hn⟩
        have hbound : R.function x ≤ m := hm ⟨x, hdel, rfl⟩
        have hval : χ x = 1 := h1 x hdel
        change R.inputs.level k ≤ R.function x - M * χ x at hx
        rw [hval, mul_one] at hx
        linarith
      · have hlt : R.function x < R.inputs.level k := lt_of_not_ge ha
        change R.inputs.level k ≤ R.function x - M * χ x at hx
        linarith
  have hlocal : ∀ x ∈ retainedSet R k, ρ =ᶠ[𝓝 x] R.function := by
    intro x hx
    filter_upwards [(mem_nhdsSet_iff_forall.mp hχ0) x hx] with y hy
    simp [ρ, hy]
  have hlevel : ∀ x, ρ x = R.inputs.level k →
      x ∈ retainedSet R k ∧ R.function x = R.inputs.level k := by
    intro x hx
    have hr : x ∈ retainedSet R k := by rw [heq]; exact hx.ge
    exact ⟨hr, by simpa [ρ, h0 x hr] using hx⟩
  refine ⟨{
    ρ := ρ
    c := R.inputs.level k
    smooth := R.data.smooth.sub (contMDiff_const.mul χ.contMDiff)
    eq := heq
    regular := ?_
    bottom_regular := ?_
    top_regular := ?_ }⟩
  · intro x hx hc
    obtain ⟨hr, hf⟩ := hlevel x hx
    exact R.inputs.regular k x ⟨hf.ge, hf.le.trans (R.inputs.lower k).le⟩
      ((critical_congr nativeModel (hlocal x hr)).mp hc)
  · intro p hp hc
    obtain ⟨hr, hf⟩ := hlevel _ hp
    have hloc : (fun q : P => ρ (bottom (U : Set P) q)) =ᶠ[𝓝 p] R.bottom_function := by
      simpa only [Function.comp_def, R.bottom_baseline] using
        (hlocal _ hr).comp_tendsto ((bottom (U : Set P)).continuous.tendsto p)
    have hb : R.bottom_function p = R.inputs.level k := by
      simpa only [R.bottom_baseline] using hf
    exact R.inputs.bottom_regular k p ⟨hb.ge, hb.le.trans (R.inputs.lower k).le⟩
      ((critical_congr 𝓘(ℝ,Euclidean4) hloc).mp hc)
  · intro u hu hc
    obtain ⟨hr, hf⟩ := hlevel _ hu
    have hloc : (fun q : (U : Set P) => ρ (top (U : Set P) q)) =ᶠ[𝓝 u] R.top_function := by
      simpa only [Function.comp_def, R.top_baseline] using
        (hlocal _ hr).comp_tendsto ((top (U : Set P)).continuous.tendsto u)
    have hb : R.top_function u = R.inputs.level k := by
      simpa only [R.top_baseline] using hf
    exact R.inputs.top_regular k u ⟨hb.ge, hb.le.trans (R.inputs.lower k).le⟩
      ((critical_congr 𝓘(ℝ,Euclidean4) hloc).mp hc)

end Poincare4D.H1I1
