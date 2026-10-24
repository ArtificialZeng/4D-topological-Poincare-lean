import OpenHomotopyLocal

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeImmersionOpenHomotopy
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ManifoldRelativeCompletion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Execute finite smoothing while retaining the external constraints along
one composed path, as well as every future chart-source constraint. -/
theorem finite_smoothing_controlled {ι κ : Type} [Fintype ι] [Fintype κ]
    (δ : ℂ→X) (hδ : Continuous δ) (p : ChartPatches X ι) {U S : Set ℂ}
    (hroom : ∀ i, p.control i⊆U) (hchart : ∀ i, MapsTo δ (p.control i) (p.chart i).source)
    (hinterior : ∀ z∈S, JFour.IsInteriorPoint (δ z))
    (A : κ→Set ℂ) (O : κ→Set X) (hA : ∀ i, IsCompact (A i))
    (hO : ∀ i, IsOpen (O i)) (hAO : ∀ i, MapsTo δ (A i) (O i)) :
    ∃ d : ℂ→X, (∀ i z, z∈p.core i → ContMDiffAt IPlane JFour ∞ d z) ∧
      (∀ z, ContMDiffAt IPlane JFour ∞ δ z → ContMDiffAt IPlane JFour ∞ d z) ∧
      (∀ i, MapsTo d (p.control i) (p.chart i).source) ∧
      (∀ z∈S, JFour.IsInteriorPoint (d z)) ∧ ControlledReplacement δ d U A O := by
  let B : Sum ι κ→Set ℂ := Sum.elim p.control A
  let V : Sum ι κ→Set X := Sum.elim (fun j=>(p.chart j).source) O
  have hB : ∀ i, IsCompact (B i) := by
    intro i
    cases i with
    | inl j => exact p.control_compact j
    | inr j => exact hA j
  have hV : ∀ i, IsOpen (V i) := by
    intro i
    cases i with
    | inl j => exact (p.chart j).open_source
    | inr j => exact hO j
  have hpartial : ∀ J : Finset ι, ∃ d : ℂ→X,
      (∀ i∈J, ∀ z∈p.core i, ContMDiffAt IPlane JFour ∞ d z) ∧
      (∀ z, ContMDiffAt IPlane JFour ∞ δ z → ContMDiffAt IPlane JFour ∞ d z) ∧
      (∀ i, MapsTo d (p.control i) (p.chart i).source) ∧
      (∀ z∈S, JFour.IsInteriorPoint (d z)) ∧ ControlledReplacement δ d U A O := by
    intro J
    induction J using Finset.induction_on with
    | empty => exact ⟨δ,by simp,fun _ h=>h,hchart,hinterior,controlled_refl δ hδ U A O hAO⟩
    | @insert i J _ ih =>
      obtain ⟨d,hdcore,hdold,hdchart,hdint,hdrep⟩ := ih
      have hdBV : ∀ j, MapsTo d (B j) (V j) := by
        intro j
        cases j with
        | inl j => exact hdchart j
        | inr j => exact controlled_endpoint hdrep j
      obtain ⟨g,hgcore,hgold,hgchart,hgint,hgrep⟩ := smooth_patch_controlled
        (p.chart i) d hdrep.1 (p.domain_open i) (p.modify_open i) (p.buffer_compact i)
        (p.core_compact i) (p.core_modify i) (p.modify_buffer i) (p.buffer_domain i)
        ((hdchart i).mono (p.domain_control i) Subset.rfl) B V hB hV hdBV hdint
      have hmod : p.modify i⊆U := (p.modify_buffer i).trans ((p.buffer_domain i).trans
        ((p.domain_control i).trans (hroom i)))
      have hlocal : ControlledReplacement d g (p.modify i) A O :=
        controlled_reindex hgrep Sum.inr
      have hrep := controlled_trans hδ hdrep (controlled_mono hlocal hmod)
      refine ⟨g,?_,fun z hz=>hgold z (hdold z hz),fun j=>hgchart (Sum.inl j),hgint,?_⟩
      · intro j hj z hz
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact hgcore z hz
        · exact hgold z (hdcore j hj z hz)
      · simpa only [union_self] using hrep
  obtain ⟨d,hd,hold,hc,hi,hr⟩ := hpartial Finset.univ
  exact ⟨d,fun i=>hd i (Finset.mem_univ i),hold,hc,hi,hr⟩

/-- Full smoothing from the original unsmoothed compact; the actual open
constraints are preserved through the whole finite execution. -/
theorem smoothing_controlled {κ : Type} [Fintype κ]
    (δ : ℂ→X) (hδ : Continuous δ) (S N U : Set ℂ)
    (hN : IsCompact N) (hU : IsOpen U) (hNU : N⊆U) (hUS : U⊆S)
    (hsmooth : ∀ z, z∉N → ContMDiffAt IPlane JFour ∞ δ z)
    (hinterior : ∀ z∈S, JFour.IsInteriorPoint (δ z))
    (A : κ→Set ℂ) (O : κ→Set X) (hA : ∀ i, IsCompact (A i))
    (hO : ∀ i, IsOpen (O i)) (hAO : ∀ i, MapsTo δ (A i) (O i)) :
    ∃ d : ℂ→X, ContMDiff IPlane JFour ∞ d ∧
      (∀ z∈S, JFour.IsInteriorPoint (d z)) ∧ ControlledReplacement δ d U A O := by
  obtain ⟨ι,hι,p,hcover,hroom,hchart⟩ := choose_chart_patches δ hδ hN hU hNU
    (fun z hz=>hinterior z (hUS (hNU hz)))
  let : Fintype ι := hι
  obtain ⟨d,hdcore,hold,_,hdint,hrep⟩ :=
    finite_smoothing_controlled δ hδ p hroom hchart hinterior A O hA hO hAO
  refine ⟨d,?_,hdint,hrep⟩
  intro z
  by_cases hz : z∈N
  · obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hz)
    exact hdcore i z (p.inner_core i hi)
  · exact hold z (hsmooth z hz)

end Poincare4D.ActualRelativeImmersionOpenHomotopy
