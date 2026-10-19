import AllStrataCriticalValues
import Mathlib.Data.Finset.Sort

/-! Exact finite order of the original interior, bottom and top critical values.
Distinct points and distinct strata at the same value form one common stage. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.FiniteCommonCriticalAttachments
open ProperCobordism ProperJointHandles HCAllStrataCriticalValueContract

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U : Set P))}
variable (F : JointFamily U g f₀ f₁ u v N)

/-- The index counts precisely DISTINCT values from ALL three original strata. -/
abbrev valueIndex := Fin (allCriticalValues F).card

/-- Increasing enumeration of the literal all-strata finite value set. -/
def value : valueIndex F → ℝ := (allCriticalValues F).orderEmbOfFin rfl

theorem value_strictMono : StrictMono (value F) :=
  ((allCriticalValues F).orderEmbOfFin rfl).strictMono

theorem value_mem (i : valueIndex F) : value F i ∈ allCriticalValues F :=
  (allCriticalValues F).orderEmbOfFin_mem rfl i

theorem value_exhaustive {c : ℝ} (hc : c ∈ allCriticalValues F) :
    ∃ i : valueIndex F, value F i = c := by
  exact (show c ∈ range ((allCriticalValues F).orderEmbOfFin rfl) by
    rw [Finset.range_orderEmbOfFin]
    exact hc)

theorem value_range : range (value F) = (allCriticalValues F : Set ℝ) :=
  Finset.range_orderEmbOfFin _ rfl

theorem value_injective : Injective (value F) := (value_strictMono F).injective

/-- Adjacency refers to ALL original critical values, including both ends. -/
theorem adjacent_values {i j : valueIndex F}
    (hadj : i.val+1=j.val) {d : ℝ} (hd : d ∈ allCriticalValues F) :
    d ≤ value F i ∨ value F j ≤ d := by
  obtain ⟨k,rfl⟩ := value_exhaustive F hd
  by_cases hki : k ≤ i
  · exact Or.inl ((value_strictMono F).monotone hki)
  · right
    have hik : i < k := lt_of_not_ge hki
    have hik' : i.val < k.val := hik
    have hjk : j ≤ k := by
      change j.val ≤ k.val
      omega
    exact (value_strictMono F).monotone hjk

/-- A point at any original ordered critical value is strictly between the
regular original endpoints; no condition excludes end critical points inside. -/
theorem value_interior
    (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (i : valueIndex F) : value F i ∈ Ioo u v := by
  obtain ⟨ε,hε,hband,-,-,-⟩ := common_band_checkpoint F hends (value F i) (value_mem F i)
  exact hband ⟨by linarith,by linarith⟩

end Poincare4D.FiniteCommonCriticalAttachments

#print axioms Poincare4D.FiniteCommonCriticalAttachments.value
#print axioms Poincare4D.FiniteCommonCriticalAttachments.value_strictMono
#print axioms Poincare4D.FiniteCommonCriticalAttachments.value_exhaustive
#print axioms Poincare4D.FiniteCommonCriticalAttachments.value_interior
