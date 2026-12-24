import Submission.P4D.Port436
import Submission.P4D.ChartCenterCompression
import Submission.P4D.FinitePointCell

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Compression of the original locally finite centers. The precompact cell is
produced by DS-010; it is not an input to the terminal theorem. -/
noncomputable section
set_option autoImplicit false
namespace OriginalCenterCompression
open Set Metric Topology

/-- Move precisely the finitely many exceptional original centers into a nonempty
open set, while fixing every original center that was already there. -/
theorem exists_original_center_compression {M ι : Type*} [MetricSpace M]
    [ChartedSpace E4 M] [ContractibleSpace M]
    (f : ι → M) (hf : Function.Injective f)
    (hLF : LocallyFinite (fun i => ({f i} : Set M)))
    (E : Set M) (hE : IsOpen E) (hEn : E.Nonempty)
    (hbad : {i | f i ∉ E}.Finite) :
    ∃ H : M ≃ₜ M,
      IsCompact (closure {x : M | H x ≠ x}) ∧
      (∀ i, H (f i) ∈ E) ∧ (∀ i, f i ∈ E → H (f i) = f i) := by
  obtain ⟨a, ha⟩ := hEn
  obtain ⟨u, hu, hsub, hc⟩ :=
    DSFinitePointCell.exists_precompact_open_cell_containing_finite_set a (hbad.image f)
  apply exists_compression_in_precompact_chart f hf hLF E hE hbad u hu hc
  · intro i hi
    exact hsub (Or.inl ⟨i, hi, rfl⟩)
  · exact ⟨a, ha, hsub (Or.inr rfl)⟩

/-- A genuine bad center is moved, while a distinct original good center is fixed. -/
theorem zero_and_positive_center_calibration :
    ∃ H : E4 ≃ₜ E4,
      IsCompact (closure {x : E4 | H x ≠ x}) ∧
      0 < (H 0) 0 ∧
      H (EuclideanSpace.single 0 2) = EuclideanSpace.single 0 2 ∧ H 0 ≠ 0 := by
  classical
  let v : E4 := EuclideanSpace.single 0 2
  let f : Fin 2 → E4 := fun i => if i = 0 then 0 else v
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h := congrArg (fun y : E4 => y 0) hij
      norm_num [f, v] at h
    · have h := congrArg (fun y : E4 => y 0) hij
      norm_num [f, v] at h
    · rfl
  let E : Set E4 := {x | 0 < x 0}
  have hE : IsOpen E := isOpen_lt continuous_const (by fun_prop)
  have hv : v ∈ E := by norm_num [E, v]
  obtain ⟨H, hc, hm, hfix⟩ := exists_original_center_compression f hf
    (locallyFinite_of_finite _) E hE ⟨v, hv⟩ (Set.toFinite _)
  have hzero : 0 < (H 0) 0 := by simpa [f, E] using hm 0
  have hgood : H v = v := by simpa [f] using hfix 1 (by simpa [f] using hv)
  refine ⟨H, hc, hzero, hgood, ?_⟩
  intro h
  simp [h] at hzero

end OriginalCenterCompression
