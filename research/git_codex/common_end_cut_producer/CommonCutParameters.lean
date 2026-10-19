import CommonEndCutContract

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.CommonEndCutProducer
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseSlabCrossing

variable {k l : ℕ}
abbrev Cell (k l : ℕ) := StandardHandle k l × unitInterval

structure CutData where
  E : ℝ
  R : ℝ
  e : ℝ
  δ : ℝ
  s : ℝ
  E_pos : 0 < E
  δ_pos : 0 < δ
  δ_small : δ < E / 2
  s_pos : 0 < s
  s_le : s ≤ 1
  e_pos : 0 < e
  time_bound : e * s ≤ E

def factor (d : CutData) (q : Cell k l) : ℝ :=
  Real.sqrt ((2*d.δ+d.R^2*‖d.s • (q.1.2:EuclideanSpace ℝ (Fin l))‖^2+
    d.e*d.s*(q.2:ℝ))/(2*d.E+d.R^2*‖d.s • (q.1.2:EuclideanSpace ℝ (Fin l))‖^2))

theorem factor_bounds (d : CutData) (q : Cell k l) : 0 < factor d q ∧ factor d q ≤ 1 := by
  have hN : 0 < 2*d.δ+d.R^2*‖d.s • (q.1.2:EuclideanSpace ℝ (Fin l))‖^2+
      d.e*d.s*(q.2:ℝ) := by
    have ht:=q.2.property.1
    have hδ:=d.δ_pos
    have he:=d.e_pos
    have hs:=d.s_pos
    positivity
  have hD : 0 < 2*d.E+d.R^2*‖d.s • (q.1.2:EuclideanSpace ℝ (Fin l))‖^2 := by
    have hE:=d.E_pos; positivity
  constructor
  · exact Real.sqrt_pos.mpr (div_pos hN hD)
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    norm_num only [one_pow]
    apply (div_le_one hD).mpr
    have ht : d.e*d.s*(q.2:ℝ) ≤ d.E :=
      (mul_le_of_le_one_right (mul_pos d.e_pos d.s_pos).le q.2.property.2).trans d.time_bound
    have hδ := d.δ_small
    linarith

def parameters (d : CutData) (q : Cell k l) : Cell k l :=
  ((⟨factor d q • (q.1.1:EuclideanSpace ℝ (Fin k)), by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (factor_bounds d q).1]
    exact (mul_le_mul_of_nonneg_left q.1.1.property (factor_bounds d q).1.le).trans
      (by simpa using (factor_bounds d q).2)⟩,
    ⟨d.s • (q.1.2:EuclideanSpace ℝ (Fin l)), by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos d.s_pos]
      exact (mul_le_mul_of_nonneg_left q.1.2.property d.s_pos.le).trans
        (by simpa using d.s_le)⟩),
    ⟨d.s*(q.2:ℝ), mul_nonneg d.s_pos.le q.2.property.1,
      (mul_le_of_le_one_right d.s_pos.le q.2.property.2).trans d.s_le⟩)

theorem continuous_parameters (d : CutData) : Continuous (parameters (k:=k) (l:=l) d) := by
  have hd (q : Cell k l) :
      2*d.E+d.R^2*‖d.s • (q.1.2:EuclideanSpace ℝ (Fin l))‖^2 ≠ 0 := by
    have hE := d.E_pos
    positivity
  have hf : Continuous (factor (k:=k) (l:=l) d) := by
    unfold factor
    apply Continuous.sqrt
    exact Continuous.div (by fun_prop) (by fun_prop) hd
  unfold parameters
  fun_prop

theorem isClosedEmbedding_parameters (d : CutData) :
    IsClosedEmbedding (parameters (k:=k) (l:=l) d) := by
  apply (continuous_parameters d).isClosedEmbedding
  intro p q hpq
  have ht := congrArg (fun z : Cell k l => (z.2:ℝ)) hpq
  change d.s*(p.2:ℝ) = d.s*(q.2:ℝ) at ht
  have htime : p.2=q.2 := Subtype.ext (mul_left_cancel₀ d.s_pos.ne' ht)
  have hv := congrArg (fun z : Cell k l => (z.1.2:EuclideanSpace ℝ (Fin l))) hpq
  change d.s • (p.1.2:EuclideanSpace ℝ (Fin l)) =
    d.s • (q.1.2:EuclideanSpace ℝ (Fin l)) at hv
  have hnormal : p.1.2=q.1.2 := Subtype.ext (smul_right_injective _ d.s_pos.ne' hv)
  have hα : factor d p = factor d q := by simp only [factor, htime, hnormal]
  have hu := congrArg (fun z : Cell k l => (z.1.1:EuclideanSpace ℝ (Fin k))) hpq
  change factor d p • (p.1.1:EuclideanSpace ℝ (Fin k)) =
    factor d q • (q.1.1:EuclideanSpace ℝ (Fin k)) at hu
  rw [←hα] at hu
  have hnegative : p.1.1=q.1.1 := Subtype.ext
    (smul_right_injective _ (factor_bounds d p).1.ne' hu)
  exact Prod.ext (Prod.ext hnegative hnormal) htime

theorem parameters_zero_time_iff (d : CutData) (q : Cell k l) :
    (parameters d q).2 = 0 ↔ q.2 = 0 := by
  constructor
  · intro h
    apply Subtype.ext
    have hv := congrArg (fun t : unitInterval => (t:ℝ)) h
    change d.s*(q.2:ℝ)=0 at hv
    exact (mul_eq_zero.mp hv).resolve_left d.s_pos.ne'
  · intro h
    apply Subtype.ext
    change d.s*(q.2:ℝ)=0
    rw [h]
    simp

#print axioms isClosedEmbedding_parameters
#print axioms parameters_zero_time_iff
end Poincare4D.CommonEndCutProducer
