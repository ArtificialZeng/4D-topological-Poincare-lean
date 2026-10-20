import ActualNativeStageInclusion
import SameOriginalSingletonDynamics

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.OriginalHighNativeStagePi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse DifferentialGeometry.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment ProperMorseHandleCharts

section Local
variable {n : ℕ} {H X : Type*} [TopologicalSpace H] [TopologicalSpace X]
  [ChartedSpace H X] (I : ModelWithCorners ℝ (MorseModel n) H) [IsManifold I ∞ X]

private theorem index_le (Q : QuadraticForm ℝ (MorseModel n)) : sigNeg Q≤n := by
  have hdim : Module.finrank ℝ (MorseModel n)=n := by simp [MorseModel]
  simpa only [sigNeg,hdim] using sigPos_le_finrank (-Q)

/-- Strengthen the EXISTING real finite chart construction by retaining the
index it actually chooses. Adapted proof: MorseHandleCharts.lean87-119.
No arbitrary old chart is asserted to carry an unstated index certificate. -/
theorem exists_indexed_finite_disjoint_handle_charts [T2Space X] {f : X → ℝ}
    (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (A : Set X) (hA : A.Finite)
    (hinterior : ∀p∈A,I.IsInteriorPoint p)
    (hnd : ∀p∈A,IsNondegenerateCriticalPointAt I f p)
    (O : Set X) (hO : IsOpen O) (hAO : A⊆O) :
    ∃ (k : A → ℕ) (hk : ∀p,k p≤n)
      (D : (p:A) → MorseChart n (k p) (hk p) (f p.val) I f),
      (∀p,k p=morseIndex I f p.val) ∧
      (∀p,(D p).p=p.val ∧ 0∈(D p).χ.source ∧ p.val∈(D p).χ.target ∧
        (D p).χ.target⊆O ∧ (∀x∈(D p).χ.target,I.IsInteriorPoint x) ∧
        (∀y∈(D p).χ.source,f ((D p).χ y)=morseNormalForm (hk p) (f p.val) y)) ∧
      Pairwise (fun p q:A => Disjoint (D p).χ.target (D q).χ.target) := by
  classical
  obtain ⟨V,hV,hdisj⟩ := hA.t2_separation
  let Q (p:A) := chartHessianAt (fun y=>f ((extChartAt I p.val).symm y))
    (extChartAt I p.val p.val)
  let k (p:A) := sigNeg (Q p)
  have hk (p:A) : k p≤n := index_le (Q p)
  have hd (p:A) := exists_morse_chart_in I hf p.val (hinterior _ p.property)
    (k p) (hk p) (hnd _ p.property) rfl (V p.val ∩ O) ((hV _).2.inter hO)
    ⟨(hV _).1,hAO p.property⟩
  choose D hD using hd
  refine ⟨k,hk,D,fun _=>rfl,?_,?_⟩
  · intro p
    exact ⟨(hD p).1,(hD p).2.1,(hD p).2.2.1,
      (hD p).2.2.2.1.trans inter_subset_right,(hD p).2.2.2.2.1,(hD p).2.2.2.2.2⟩
  · intro p q hpq
    exact (hdisj p.property q.property (fun h=>hpq (Subtype.ext h))).mono
      ((hD p).2.2.2.1.trans inter_subset_left)
      ((hD q).2.2.2.1.trans inter_subset_left)
end Local

end Poincare4D.OriginalHighNativeStagePi1
