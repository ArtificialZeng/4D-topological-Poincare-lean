import FiniteManifoldSmoothing

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ManifoldRelativeCompletion
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- EXECUTED finite rank-repair induction. The protected compact set is A0
union the already repaired compact cores. Actual C1 stability and the finite
chart margin are re-established at each step, including an empty family. -/
theorem finite_family_immersion {ι : Type} [Fintype ι]
    (δ : ℂ→X) (hδ : ContMDiff IPlane JFour ∞ δ) (p : ChartPatches X ι) {U S A0 : Set ℂ}
    (hA0 : IsCompact A0) (himmA0 : ∀ z∈A0, Injective (mfderiv IPlane JFour δ z))
    (hroom : ∀ i, p.control i⊆U) (hchart : ∀ i, MapsTo δ (p.control i) (p.chart i).source)
    (hinterior : ∀ z∈S, JFour.IsInteriorPoint (δ z)) :
    ∃ d : ℂ→X, ContMDiff IPlane JFour ∞ d ∧
      (∀ z∈A0 ∪ ⋃ i, p.core i, Injective (mfderiv IPlane JFour d z)) ∧
      (∀ i, MapsTo d (p.control i) (p.chart i).source) ∧
      (∀ z∈S, JFour.IsInteriorPoint (d z)) ∧ RelativeReplacement δ d U := by
  have hpartial : ∀ J : Finset ι, ∃ d : ℂ→X, ContMDiff IPlane JFour ∞ d ∧
      (∀ z∈A0, Injective (mfderiv IPlane JFour d z)) ∧
      (∀ i∈J, ∀ z∈p.core i, Injective (mfderiv IPlane JFour d z)) ∧
      (∀ i, MapsTo d (p.control i) (p.chart i).source) ∧
      (∀ z∈S, JFour.IsInteriorPoint (d z)) ∧ RelativeReplacement δ d U := by
    intro J
    induction J using Finset.induction_on with
    | empty => exact ⟨δ,hδ,himmA0,by simp,hchart,hinterior,relativeReplacement_refl δ hδ.continuous U⟩
    | @insert i J _ ih =>
      obtain ⟨d,hd,hdA0,hdcore,hdchart,hdint,hdrep⟩ := ih
      let A := A0 ∪ ⋃ j∈J, p.core j
      have hA : IsCompact A := hA0.union (J.isCompact_biUnion (fun j _=>p.core_compact j))
      have himmA : ∀ z∈A, Injective (mfderiv IPlane JFour d z) := by
        intro z hz
        rcases hz with hz|hz
        · exact hdA0 z hz
        · obtain ⟨j,hj,hzj⟩ := mem_iUnion₂.mp hz
          exact hdcore j hj z hzj
      obtain ⟨g,hg,hgimm,hgchart,hgint,hgrep⟩ := immerse_patch_with_constraints
        (p.chart i) d hd (p.domain_open i) (p.modify_open i) (p.buffer_compact i)
        (p.core_compact i) hA (p.core_modify i) (p.modify_buffer i) (p.buffer_domain i)
        ((hdchart i).mono (p.domain_control i) Subset.rfl) himmA p.control (fun j=>(p.chart j).source)
        p.control_compact (fun j=>(p.chart j).open_source) hdchart hdint
      have hmod : p.modify i⊆U := (p.modify_buffer i).trans ((p.buffer_domain i).trans
        ((p.domain_control i).trans (hroom i)))
      have hrep := relativeReplacement_trans hδ.continuous hdrep (relativeReplacement_mono hgrep hmod)
      refine ⟨g,hg,fun z hz=>hgimm z (Or.inr (Or.inl hz)),?_,hgchart,hgint,?_⟩
      · intro j hj z hz
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact hgimm z (Or.inl hz)
        · exact hgimm z (Or.inr (Or.inr (mem_iUnion₂.mpr ⟨j,hj,hz⟩)))
      · simpa only [union_self] using hrep
  obtain ⟨d,hd,hdA,hdK,hc,hi,hr⟩ := hpartial Finset.univ
  refine ⟨d,hd,?_,hc,hi,hr⟩
  intro z hz
  rcases hz with hz|hz
  · exact hdA z hz
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact hdK i (Finset.mem_univ i) z hi

/-- The actual raw finite manifold immersion producer. Bad-rank compactness,
chart/core selection and the protected COMPACT complement are all derived. -/
theorem finiteImmersionTarget_holds : finiteImmersionTarget := by
  intro X _ _ _ _ δ hδ S U hS hU _hUS himm hinterior
  let Q := {z∈S | ¬Injective (mfderiv IPlane JFour δ z)}
  obtain ⟨hQ,hQU⟩ := compact_native_bad_rank δ hδ hS himm hinterior
  obtain ⟨ι,hι,p,hcover,hroom,hchart⟩ := choose_chart_patches δ hδ.continuous hQ hU hQU
    (fun z hz=>hinterior z hz.1)
  let : Fintype ι := hι
  let W := ⋃ i, p.inner i
  let A0 := S \ W
  have hW : IsOpen W := isOpen_iUnion p.inner_open
  have hA0 : IsCompact A0 := hS.diff hW
  have himmA0 : ∀ z∈A0, Injective (mfderiv IPlane JFour δ z) := by
    intro z hz
    by_contra hn
    exact hz.2 (hcover ⟨hz.1,hn⟩)
  obtain ⟨d,hd,hdimm,_,_,hrep⟩ := finite_family_immersion δ hδ p hA0 himmA0 hroom hchart hinterior
  refine ⟨d,hd,?_,hrep⟩
  intro z hz
  apply hdimm z
  by_cases hw : z∈W
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hw
    exact Or.inr (mem_iUnion.mpr ⟨i,p.inner_core i hi⟩)
  · exact Or.inl ⟨hz,hw⟩

end Poincare4D.ManifoldRelativeCompletion
