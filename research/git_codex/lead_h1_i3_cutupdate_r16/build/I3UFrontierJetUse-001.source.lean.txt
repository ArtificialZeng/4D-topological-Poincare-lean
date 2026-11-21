import I3UFrontierJet
import I3CExchangeClearance

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem frontier_eq_off_exchange_closure {X Y O : Set (W U)} (h : Y \ O = X \ O) :
    ∀ w ∈ (closure O)ᶜ, w ∈ frontier X ↔ w ∈ frontier Y := by
  let V := (closure O)ᶜ
  have hV : IsOpen V := isClosed_closure.isOpen_compl
  have hVO : V ⊆ Oᶜ := compl_subset_compl.mpr subset_closure
  have hE : Y ∩ V = X ∩ V := by
    ext z
    constructor
    · rintro ⟨hY,hz⟩
      exact ⟨(h ▸ (show z ∈ Y \ O from ⟨hY,hVO hz⟩)).1,hz⟩
    · rintro ⟨hX,hz⟩
      exact ⟨(h.symm ▸ (show z ∈ X \ O from ⟨hX,hVO hz⟩)).1,hz⟩
  have he : frontier X ∩ V = frontier Y ∩ V := by
    rw [← frontier_inter_open_inter hV,← hE,frontier_inter_open_inter hV]
  intro w hw
  exact ⟨fun hf => (he ▸ (show w ∈ frontier X ∩ V from ⟨hf,hw⟩)).1,
    fun hf => (he.symm ▸ (show w ∈ frontier Y ∩ V from ⟨hf,hw⟩)).1⟩

private theorem strict_level_iff_not_frontier {X : Set (W U)} (N : NeatFrontier U X)
    {w : W U} : N.c < N.ρ w ↔ w ∈ X ∧ w ∉ frontier X := by
  have hmem : w ∈ X ↔ N.c ≤ N.ρ w :=
    (congrArg (fun T : Set (W U) => w ∈ T) N.eq).to_iff
  constructor
  · intro hw
    exact ⟨hmem.mpr hw.le,fun hf => hw.ne (N.frontier_subset hf).symm⟩
  · rintro ⟨hx,hf⟩
    exact (hmem.mp hx).lt_of_ne (fun he => hf (by rw [neat_frontier_eq N]; exact he.symm))

theorem strict_level_eq_off_exchange_closure {X Y O : Set (W U)}
    (N : NeatFrontier U X) (L : NeatFrontier U Y) (h : Y \ O = X \ O)
    {w : W U} (hw : w ∉ closure O) : N.c < N.ρ w ↔ L.c < L.ρ w := by
  have hO : w ∉ O := fun ho => hw (subset_closure ho)
  have hmem : w ∈ X ↔ w ∈ Y :=
    ⟨fun hx => (h.symm ▸ (show w ∈ X \ O from ⟨hx,hO⟩)).1,
      fun hy => (h ▸ (show w ∈ Y \ O from ⟨hy,hO⟩)).1⟩
  rw [strict_level_iff_not_frontier N,strict_level_iff_not_frontier L,hmem,
    frontier_eq_off_exchange_closure h w hw]

/-- Regularity of a pulled-back scalar transfers on any uniquely
differentiable parameter set, including the closed disk and its shell. -/
theorem scalar_regularity_within_off_exchange {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y O : Set (W U)} {N : NeatFrontier U X} {L : NeatFrontier U Y}
    (h : Y \ O = X \ O) {f : E → W U} {s : Set E} {z : E}
    (hf : MDifferentiableWithinAt 𝓘(ℝ,E) nativeModel f s z)
    (hu : UniqueMDiffWithinAt 𝓘(ℝ,E) s z)
    (hz : f z ∈ frontier X) (hO : f z ∉ closure O)
    (hr : fderivWithin ℝ (N.ρ ∘ f) s z ≠ 0) :
    fderivWithin ℝ (L.ρ ∘ f) s z ≠ 0 := by
  have hKernel := frontier_jet_kernel_eq (N := N) (L := L)
    isClosed_closure.isOpen_compl hO hz (frontier_eq_off_exchange_closure h)
  have hComp (g : W U → ℝ) (hg : ContMDiff nativeModel 𝓘(ℝ) ∞ g) :
      fderivWithin ℝ (g ∘ f) s z =
        (show DGP.nativeCoords →L[ℝ] ℝ from mfderiv nativeModel 𝓘(ℝ) g (f z)).comp
          (show E →L[ℝ] DGP.nativeCoords from mfderivWithin 𝓘(ℝ,E) nativeModel f s z) := by
    have hh := mfderivWithin_comp (u := Set.univ) z
      (hg.mdifferentiableAt (by simp) (x := f z)).mdifferentiableWithinAt hf (fun _ _ => mem_univ _) hu
    rw [mfderivWithin_univ,mfderivWithin_eq_fderivWithin] at hh
    exact hh
  intro hn
  apply hr
  rw [hComp _ N.smooth]
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun T : E →L[ℝ] ℝ => T v) ((hComp _ L.smooth).symm.trans hn)
  change mfderiv nativeModel 𝓘(ℝ) L.ρ (f z) (mfderivWithin 𝓘(ℝ,E) nativeModel f s z v) = 0 at hv
  exact (hKernel _).mpr hv

theorem scalar_regularity_off_exchange {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y O : Set (W U)} {N : NeatFrontier U X} {L : NeatFrontier U Y}
    (h : Y \ O = X \ O) {f : E → W U} {z : E}
    (hf : MDifferentiableAt 𝓘(ℝ,E) nativeModel f z)
    (hz : f z ∈ frontier X) (hO : f z ∉ closure O)
    (hr : fderiv ℝ (N.ρ ∘ f) z ≠ 0) :
    fderiv ℝ (L.ρ ∘ f) z ≠ 0 := by
  simpa only [fderivWithin_univ] using scalar_regularity_within_off_exchange h
    (s := Set.univ) hf.mdifferentiableWithinAt (uniqueMDiffWithinAt_univ _) hz hO
    (by simpa only [fderivWithin_univ] using hr)

end Poincare4D.H1.Handle.I3U
