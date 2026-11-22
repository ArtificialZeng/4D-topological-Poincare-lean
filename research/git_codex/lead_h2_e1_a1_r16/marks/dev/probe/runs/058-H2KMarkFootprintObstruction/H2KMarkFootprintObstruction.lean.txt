import H2KMarkFootprintDepth
import H2KMarkContactDifferential
import H2KMarkTouchingContact
import H2KMarkFitZero

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport
open CoordinateFootprint

section Base

variable {D : Type} [TopologicalSpace D] [T2Space D] [ChartedSpace Euclidean4 D]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ D]

private theorem mark_depth_derivative_in_base_chart (p : D) {f : D → ℝ}
    (hf : ContMDiffAt 𝓘(ℝ,Euclidean4) 𝓘(ℝ) ∞ f p) :
    let I := 𝓘(ℝ,Euclidean4)
    let e := extChartAt I p
    HasFDerivAt (f ∘ e.symm) (mvfderiv I f p) (e p) := by
  dsimp only
  let I := 𝓘(ℝ,Euclidean4)
  let e := extChartAt I p
  let F := f ∘ e.symm
  have hu : e.target ∈ 𝓝 (e p) := by
    simpa only [ModelWithCorners.range_eq_univ,nhdsWithin_univ] using (extChartAt_target_mem_nhdsWithin (I := I) p)
  have he : e.symm (e p) = p := e.left_inv (mem_extChartAt_source p)
  have hm : ContMDiffAt I I ∞ e.symm (e p) :=
    (contMDiffOn_extChartAt_symm _).contMDiffAt hu
  have hF : DifferentiableAt ℝ F (e p) :=
    ((contMDiffAt_iff_contDiffAt.mp ((he.symm ▸ hf).comp _ hm)).differentiableAt (by simp))
  have ha : F ∘ e =ᶠ[𝓝 p] f := by
    filter_upwards [(isOpen_extChartAt_source (I := I) p).mem_nhds (mem_extChartAt_source p)] with q hq
    exact congrArg f (e.left_inv hq)
  have hh : mvfderiv I (F ∘ e) p = mvfderiv I f p := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun L : Euclidean4 →L[ℝ] ℝ => L v)
      (ha.mfderiv_eq (I := I) (I' := 𝓘(ℝ)))
  have hcomp := mvfderiv_comp p hF.mdifferentiableAt
    ((contMDiffAt_extChartAt (I := I) (n := ∞) (x := p)).mdifferentiableAt (by simp))
  rw [hh,mvfderiv_eq_fderiv,mfderiv_extChartAt_self] at hcomp
  have hEq : fderiv ℝ F (e p) = mvfderiv I f p := by
    ext v
    exact congrArg (fun L : Euclidean4 →L[ℝ] ℝ => L v) hcomp.symm
  exact hEq ▸ hF.hasFDerivAt

/-- An exposed contact of the two footprint balls has no ambient
nonnegative regular supporting depth. This is an obstruction on the
actual base a fitting witness is allowed to supply. -/
theorem touching_away_depth_zero (A B : H2L.CoordinateFootprint D) {p : D}
    (ha : p ∈ frontier A.carrier) (hb : p ∈ frontier B.carrier)
    (hd : Disjoint A.carrier (interior B.carrier))
    {F : D → ℝ} (hF : ContMDiffAt 𝓘(ℝ,Euclidean4) 𝓘(ℝ) ∞ F p) (h0 : F p = 0)
    (hs : ∀ᶠ y in 𝓝 p, y ∈ A.carrier ∪ B.carrier → 0 ≤ F y) :
    mvfderiv 𝓘(ℝ,Euclidean4) F p = 0 := by
  let I := 𝓘(ℝ,Euclidean4)
  let e := extChartAt I p
  let q := e p
  let f := markFootprintDepth A
  let g := markFootprintDepth B
  have he : e.symm q = p := e.left_inv (mem_extChartAt_source p)
  have hA := mark_footprint_source A (A.compact.isClosed.frontier_subset ha)
  have hB := mark_footprint_source B (B.compact.isClosed.frontier_subset hb)
  have hAn := (chartAt Euclidean4 A.centre).open_source.mem_nhds hA
  have hBn := (chartAt Euclidean4 B.centre).open_source.mem_nhds hB
  have hfa : ContMDiffAt I 𝓘(ℝ) ∞ f p := (markFootprintDepth_smooth A).contMDiffAt hAn
  have hgb : ContMDiffAt I 𝓘(ℝ) ∞ g p := (markFootprintDepth_smooth B).contMDiffAt hBn
  have htop : Tendsto e.symm (𝓝 q) (𝓝 p) := by
    have hc := continuousAt_extChartAt_symm (I := I) p
    have hc' : ContinuousAt e.symm q := by simpa only [ModelWithCorners.range_eq_univ,nhdsWithin_univ] using hc
    exact he ▸ hc'.tendsto
  have hsep : ∀ᶠ y in 𝓝 p, 0 < f y → g y ≤ 0 := by
    filter_upwards [hAn,hBn] with y hyA hyB hf'
    by_contra! hg'
    exact disjoint_left.1 hd ((markFootprintDepth_read A hyA).2 hf'.le)
      (markFootprintDepth_positive_interior B hyB hg')
  have hcap : ∀ᶠ y in 𝓝 p, 0 < f y ∨ 0 < g y → 0 ≤ F y := by
    filter_upwards [hAn,hBn,hs] with y hyA hyB hy hp
    exact hy (hp.imp (fun h => (markFootprintDepth_read A hyA).2 h.le)
      (fun h => (markFootprintDepth_read B hyB).2 h.le))
  apply contact_union_no_regular_depth (mark_depth_derivative_in_base_chart p hfa)
    (mark_depth_derivative_in_base_chart p hgb) (mark_depth_derivative_in_base_chart p hF)
  · exact (congrArg f he).trans (markFootprintDepth_zero A ha)
  · exact (congrArg g he).trans (markFootprintDepth_zero B hb)
  · exact (congrArg F he).trans h0
  · exact markFootprintDepth_regular A ha
  · exact markFootprintDepth_regular B hb
  · exact htop.eventually hsep
  · exact htop.eventually hcap

end Base

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- A legal zero-index fit can have an exposed Y-away contact whose
supporting boundary differentials all vanish. The witness theorem is
about the choice type used by the fixed `designedFit`, with no selection
claim about that opaque choice. -/
theorem zero_fit_allows_singular_away_base (O : AnchoredOutput seed) :
    ∃ D : SharpFittedPatches (canonicalWindows O) 0,
      ∃ p ∈ frontier D.yAway, ∀ F : P ⊕ U → ℝ,
        ContMDiffAt 𝓘(ℝ,Euclidean4) 𝓘(ℝ) ∞ F p → F p = 0 →
        (∀ᶠ y in 𝓝 p, y ∈ D.yAway → 0 ≤ F y) →
        mvfderiv 𝓘(ℝ,Euclidean4) F p = 0 := by
  obtain ⟨D,E,hE,ht,hd,hf⟩ := zero_fit_allows_touching_away O
  have he : D.yAway = D.bottomResident.carrier ∪ E.carrier := by
    rw [D.bottom_eq,hE]
    rfl
  obtain ⟨p,ha,hb,hp⟩ := mark_exposed_contact D.bottomResident E ht hd hf
  refine ⟨D,p,he.symm ▸ hp,fun F hF h₀ hF' => ?_⟩
  exact touching_away_depth_zero D.bottomResident E ha hb hd hF h₀ (he ▸ hF')

end Poincare4D.H2K
