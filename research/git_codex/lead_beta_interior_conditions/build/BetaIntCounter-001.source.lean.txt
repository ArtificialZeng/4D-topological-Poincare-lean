import BetaIntFieldsTarget
import Mathlib.Topology.Instances.NNReal.Lemmas

/-! Abstract countermodels for the quotient-map + open-source implication ONLY.
These are NOT BetaPresentations or counterexamples to the full field list.
No honest SBDefiningData constructor was found in the supplied task closure. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.BetaInterior.Counter

def collapse : C(ℝ,NNReal) := ⟨Real.toNNReal,continuous_real_toNNReal⟩
def U : Set ℝ := Iio 0

theorem collapse_quotient : IsQuotientMap collapse :=
  by
  apply IsQuotientMap.of_inverse NNReal.continuous_coe collapse.continuous
  intro x
  change Real.toNNReal (x : ℝ) = x
  exact Real.toNNReal_coe

theorem U_open : IsOpen U := isOpen_Iio

theorem collapse_image : collapse '' U = {0} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change Real.toNNReal x = 0
    exact Real.toNNReal_of_nonpos (le_of_lt hx)
  · intro hy
    have hy' : y = 0 := hy
    subst y
    exact ⟨-1,by norm_num [U],by norm_num [collapse]⟩

theorem collapse_not_open_target : ¬ IsOpen (collapse '' U) := by
  rw [collapse_image]
  exact not_isOpen_singleton 0

theorem collapse_not_saturated : collapse ⁻¹' (collapse '' U) ≠ U := by
  intro h
  have hx : (0 : ℝ) ∈ collapse ⁻¹' (collapse '' U) := by
    change collapse 0 ∈ collapse '' U
    rw [collapse_image]
    norm_num [collapse]
  rw [h] at hx
  exact lt_irrefl 0 (show (0 : ℝ) < 0 from hx)

theorem collapse_not_regular_complement :
    ¬ (∀ x, x ∉ U → ∀ z, collapse z = collapse x → z = x) := by
  intro h
  have he := h 0 (by simp [U]) (-1) (by norm_num [collapse])
  norm_num at he

theorem collapse_not_proper : ¬ IsProperMap collapse := by
  intro h
  have hc := h.isCompact_preimage (isCompact_singleton (x := (0 : NNReal)))
  have he : collapse ⁻¹' ({0} : Set NNReal) = Iic (0 : ℝ) := by
    ext x
    simp [collapse, Real.toNNReal_eq_zero]
  rw [he] at hc
  obtain ⟨b,hb⟩ := hc.bddBelow
  have hh := hb (show b - |b| - 1 ∈ Iic (0 : ℝ) by
    change b - |b| - 1 ≤ 0
    linarith [le_abs_self b])
  linarith [abs_nonneg b]

/-- A compact-domain quotient witnesses that properness does not alone protect
boundary fibres. This example also is not a BetaPresentation. -/
def compactCollapse : C(unitInterval,Unit) := ⟨fun _ => (),continuous_const⟩
def compactU : Set unitInterval := {x | 0 < (x : ℝ)}

theorem compactCollapse_proper : IsProperMap compactCollapse :=
  compactCollapse.continuous.isProperMap

theorem compactCollapse_quotient : IsQuotientMap compactCollapse := by
  apply IsQuotientMap.of_inverse (f := fun _ : Unit => (0 : unitInterval))
    continuous_const compactCollapse.continuous
  intro x
  cases x
  rfl

theorem compactU_open : IsOpen compactU :=
  isOpen_lt continuous_const continuous_subtype_val

theorem compactCollapse_not_regular :
    ¬ (∀ x, x ∉ compactU → ∀ z, compactCollapse z = compactCollapse x → z = x) := by
  intro h
  have he := h 0 (by simp [compactU]) 1 rfl
  have hv := congrArg (fun x : unitInterval => (x : ℝ)) he
  norm_num at hv

/-- This conjunction specifies exactly what the abstract example refutes. -/
theorem quotient_open_source_insufficient :
    IsQuotientMap collapse ∧ IsOpen U ∧
      ¬ IsProperMap collapse ∧ ¬ IsOpen (collapse '' U) ∧
      collapse ⁻¹' (collapse '' U) ≠ U ∧
      ¬ (∀ x, x ∉ U → ∀ z, collapse z = collapse x → z = x) :=
  ⟨collapse_quotient,U_open,collapse_not_proper,collapse_not_open_target,
    collapse_not_saturated,collapse_not_regular_complement⟩
end Poincare4D.BetaInterior.Counter
