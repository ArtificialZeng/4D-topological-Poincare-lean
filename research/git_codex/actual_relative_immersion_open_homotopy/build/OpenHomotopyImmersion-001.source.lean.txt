import OpenHomotopySmoothing

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeImmersionOpenHomotopy
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ManifoldRelativeCompletion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The rank-repair induction keeps old immersed compacts, all future chart
ranges, and all external open constraints along the SAME concatenated path. -/
theorem finite_immersion_controlled {ι κ : Type} [Fintype ι] [Fintype κ]
    (δ : ℂ→X) (hδ : ContMDiff IPlane JFour ∞ δ) (p : ChartPatches X ι) {U S A0 : Set ℂ}
    (hA0 : IsCompact A0) (himmA0 : ∀ z∈A0, Injective (mfderiv IPlane JFour δ z))
    (hroom : ∀ i, p.control i⊆U) (hchart : ∀ i, MapsTo δ (p.control i) (p.chart i).source)
    (hinterior : ∀ z∈S, JFour.IsInteriorPoint (δ z))
    (A : κ→Set ℂ) (O : κ→Set X) (hA : ∀ i, IsCompact (A i))
    (hO : ∀ i, IsOpen (O i)) (hAO : ∀ i, MapsTo δ (A i) (O i)) :
    ∃ d : ℂ→X, ContMDiff IPlane JFour ∞ d ∧
      (∀ z∈A0 ∪ ⋃ i, p.core i, Injective (mfderiv IPlane JFour d z)) ∧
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
  have hpartial : ∀ J : Finset ι, ∃ d : ℂ→X, ContMDiff IPlane JFour ∞ d ∧
      (∀ z∈A0, Injective (mfderiv IPlane JFour d z)) ∧
      (∀ i∈J, ∀ z∈p.core i, Injective (mfderiv IPlane JFour d z)) ∧
      (∀ i, MapsTo d (p.control i) (p.chart i).source) ∧
      (∀ z∈S, JFour.IsInteriorPoint (d z)) ∧ ControlledReplacement δ d U A O := by
    intro J
    induction J using Finset.induction_on with
    | empty => exact ⟨δ,hδ,himmA0,by simp,hchart,hinterior,
        controlled_refl δ hδ.continuous U A O hAO⟩
    | @insert i J _ ih =>
      obtain ⟨d,hd,hdA0,hdcore,hdchart,hdint,hdrep⟩ := ih
      let P := A0 ∪ ⋃ j∈J, p.core j
      have hP : IsCompact P := hA0.union (J.isCompact_biUnion (fun j _=>p.core_compact j))
      have himmP : ∀ z∈P, Injective (mfderiv IPlane JFour d z) := by
        intro z hz
        rcases hz with hz|hz
        · exact hdA0 z hz
        · obtain ⟨j,hj,hzj⟩ := mem_iUnion₂.mp hz
          exact hdcore j hj z hzj
      have hdBV : ∀ j, MapsTo d (B j) (V j) := by
        intro j
        cases j with
        | inl j => exact hdchart j
        | inr j => exact controlled_endpoint hdrep j
      obtain ⟨g,hg,hgimm,hgchart,hgint,hgrep⟩ := immerse_patch_controlled
        (p.chart i) d hd (p.domain_open i) (p.modify_open i) (p.buffer_compact i)
        (p.core_compact i) hP (p.core_modify i) (p.modify_buffer i) (p.buffer_domain i)
        ((hdchart i).mono (p.domain_control i) Subset.rfl) himmP B V hB hV hdBV hdint
      have hmod : p.modify i⊆U := (p.modify_buffer i).trans ((p.buffer_domain i).trans
        ((p.domain_control i).trans (hroom i)))
      have hlocal : ControlledReplacement d g (p.modify i) A O :=
        controlled_reindex hgrep Sum.inr
      have hrep := controlled_trans hδ.continuous hdrep (controlled_mono hlocal hmod)
      refine ⟨g,hg,fun z hz=>hgimm z (Or.inr (Or.inl hz)),?_,fun j=>hgchart (Sum.inl j),hgint,?_⟩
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

/-- The actual final rank set K may be strictly smaller than the support
container S. In particular this does NOT require U subset K. -/
theorem immersion_controlled {κ : Type} [Fintype κ]
    (δ : ℂ→X) (hδ : ContMDiff IPlane JFour ∞ δ) (S K U : Set ℂ)
    (hK : IsCompact K) (hU : IsOpen U) (hKS : K⊆S)
    (himm : ∀ z∈K, z∉U → Injective (mfderiv IPlane JFour δ z))
    (hinterior : ∀ z∈S, JFour.IsInteriorPoint (δ z))
    (A : κ→Set ℂ) (O : κ→Set X) (hA : ∀ i, IsCompact (A i))
    (hO : ∀ i, IsOpen (O i)) (hAO : ∀ i, MapsTo δ (A i) (O i)) :
    ∃ d : ℂ→X, ContMDiff IPlane JFour ∞ d ∧
      (∀ z∈K, Injective (mfderiv IPlane JFour d z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (d z)) ∧ ControlledReplacement δ d U A O := by
  let Q := {z∈K | ¬Injective (mfderiv IPlane JFour δ z)}
  obtain ⟨hQ,hQU⟩ := compact_native_bad_rank δ hδ hK himm (fun z hz=>hinterior z (hKS hz))
  obtain ⟨ι,hι,p,hcover,hroom,hchart⟩ := choose_chart_patches δ hδ.continuous hQ hU hQU
    (fun z hz=>hinterior z (hKS hz.1))
  let : Fintype ι := hι
  let W := ⋃ i, p.inner i
  let A0 := K \ W
  have hW : IsOpen W := isOpen_iUnion p.inner_open
  have hA0 : IsCompact A0 := hK.diff hW
  have himmA0 : ∀ z∈A0, Injective (mfderiv IPlane JFour δ z) := by
    intro z hz
    by_contra hn
    exact hz.2 (hcover ⟨hz.1,hn⟩)
  obtain ⟨d,hd,hdimm,_,hdint,hrep⟩ :=
    finite_immersion_controlled δ hδ p hA0 himmA0 hroom hchart hinterior A O hA hO hAO
  refine ⟨d,hd,?_,hdint,hrep⟩
  intro z hz
  apply hdimm z
  by_cases hw : z∈W
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hw
    exact Or.inr (mem_iUnion.mpr ⟨i,p.inner_core i hi⟩)
  · exact Or.inl ⟨hz,hw⟩

end Poincare4D.ActualRelativeImmersionOpenHomotopy
