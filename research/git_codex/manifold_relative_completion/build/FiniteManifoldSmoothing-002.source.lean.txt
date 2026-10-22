import FiniteConstraintReplacements
import FiniteChartPatches

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ManifoldRelativeCompletion
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- EXECUTED finite smoothing induction. All chart constraints, processed
smooth cores, old smooth points, interior image, supports and homotopies are
updated after every actual replacement. Empty index is included. -/
theorem finite_family_smoothing {ι : Type} [Fintype ι]
    (δ : ℂ→X) (hδ : Continuous δ) (p : ChartPatches X ι) {U S : Set ℂ}
    (hroom : ∀ i, p.control i⊆U) (hchart : ∀ i, MapsTo δ (p.control i) (p.chart i).source)
    (hinterior : ∀ z∈S, JFour.IsInteriorPoint (δ z)) :
    ∃ d : ℂ→X, (∀ i z, z∈p.core i → ContMDiffAt IPlane JFour ∞ d z) ∧
      (∀ z, ContMDiffAt IPlane JFour ∞ δ z → ContMDiffAt IPlane JFour ∞ d z) ∧
      (∀ i, MapsTo d (p.control i) (p.chart i).source) ∧
      (∀ z∈S, JFour.IsInteriorPoint (d z)) ∧ RelativeReplacement δ d U := by
  have hpartial : ∀ J : Finset ι, ∃ d : ℂ→X,
      (∀ i∈J, ∀ z∈p.core i, ContMDiffAt IPlane JFour ∞ d z) ∧
      (∀ z, ContMDiffAt IPlane JFour ∞ δ z → ContMDiffAt IPlane JFour ∞ d z) ∧
      (∀ i, MapsTo d (p.control i) (p.chart i).source) ∧
      (∀ z∈S, JFour.IsInteriorPoint (d z)) ∧ RelativeReplacement δ d U := by
    intro J
    induction J using Finset.induction_on with
    | empty => exact ⟨δ,by simp,fun _ h=>h,hchart,hinterior,relativeReplacement_refl δ hδ U⟩
    | @insert i J _ ih =>
      obtain ⟨d,hdcore,hdold,hdchart,hdint,hdrep⟩ := ih
      obtain ⟨g,hgcore,hgold,hgchart,hgint,hgrep⟩ := smooth_patch_with_constraints
        (p.chart i) d hdrep.1 (p.domain_open i) (p.modify_open i) (p.buffer_compact i)
        (p.core_compact i) (p.core_modify i) (p.modify_buffer i) (p.buffer_domain i)
        ((hdchart i).mono (p.domain_control i) Subset.rfl) p.control (fun j=>(p.chart j).source)
        p.control_compact (fun j=>(p.chart j).open_source) hdchart hdint
      have hmod : p.modify i⊆U := (p.modify_buffer i).trans ((p.buffer_domain i).trans
        ((p.domain_control i).trans (hroom i)))
      have hrep := relativeReplacement_trans hδ hdrep (relativeReplacement_mono hgrep hmod)
      refine ⟨g,?_,fun z hz=>hgold z (hdold z hz),hgchart,hgint,?_⟩
      · intro j hj z hz
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact hgcore z hz
        · exact hgold z (hdcore j hj z hz)
      · simpa only [union_self] using hrep
  obtain ⟨d,hd,hold,hc,hi,hr⟩ := hpartial Finset.univ
  exact ⟨d,fun i=>hd i (Finset.mem_univ i),hold,hc,hi,hr⟩

/-- Actual full finite smoothing producer from the ORIGINAL raw hypotheses.
No chart family or successful finite chain is supplied by the caller. -/
theorem finiteSmoothingTarget_holds : finiteSmoothingTarget := by
  intro X _ _ _ _ δ hδ S N U _hS hN hU hNU hUS hsmooth hinterior
  obtain ⟨ι,hι,p,hcover,hroom,hchart⟩ := choose_chart_patches δ hδ hN hU hNU
    (fun z hz=>hinterior z (hUS (hNU hz)))
  let : Fintype ι := hι
  obtain ⟨d,hdcore,hold,_,hdint,hrep⟩ := finite_family_smoothing δ hδ p hroom hchart hinterior
  refine ⟨d,?_,hdint,hrep⟩
  intro z
  by_cases hz : z∈N
  · obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hz)
    exact hdcore i z (p.inner_core i hi)
  · exact hold z (hsmooth z hz)

end Poincare4D.ManifoldRelativeCompletion
