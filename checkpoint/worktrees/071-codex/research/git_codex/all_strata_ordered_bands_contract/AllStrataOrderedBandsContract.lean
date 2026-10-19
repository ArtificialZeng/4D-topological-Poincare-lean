import AllStrataCriticalValues

/-! DS067: exact ordered three-stratum critical-value schedule on the SAME
actual CappedCylinder and original g/f₀/f₁. These Prop-valued definitions
state pending targets only; no proof or axiom is supplied here.
-/

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.HCAllStrataOrderedBandsContract

open DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles HCAllStrataCriticalValueContract

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U : Set P))}
variable (F : JointFamily U g f₀ f₁ u v N)

/-- Each DISTINCT critical value occurs once; multiple original critical points
and multiple strata may share that value. The empty value set uses n = 0. -/
def OrderedValuesCheckpoint : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℝ), StrictMono c ∧
    Set.range c = (allCriticalValues F : Set ℝ)

/-- Regularity of all three ORIGINAL maps at one common level. -/
def AllStrataRegularAt (t : ℝ) : Prop :=
  (∀ x, g x = t → ¬IsCriticalPointAt ((𝓘(ℝ, Euclidean4)).prod (𝓡∂ 1)) g x) ∧
  (∀ x, f₀ x = t → ¬IsCriticalPointAt (𝓘(ℝ, Euclidean4)) f₀ x) ∧
  (∀ x, f₁ x = t → ¬IsCriticalPointAt (𝓘(ℝ, Euclidean4)) f₁ x)

/-- One positive radius works simultaneously for every ordered critical-value
band. Closed bands stay inside the original slab and are strictly separated.
Every remaining level of the entire closed slab is regular for ALL three maps.
Only endpoint regularity is assumed; no internal end-critical values are banned.
The finite set may be empty, and no u < v or distinct-critical-point-values
hypothesis is added. This is scheduling data, not a geometric crossing. -/
def OrderedBandsCheckpoint : Prop :=
  RegularEndpoints (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) →
  ∃ (n : ℕ) (c : Fin n → ℝ) (δ : ℝ),
    StrictMono c ∧ Set.range c = (allCriticalValues F : Set ℝ) ∧ 0 < δ ∧
    (∀ i : Fin n, Icc (c i - δ) (c i + δ) ⊆ Ioo u v) ∧
    (∀ i j : Fin n, i < j → c i + δ < c j - δ) ∧
    (∀ t ∈ Icc u v, (∀ i : Fin n, t ∉ Ioo (c i - δ) (c i + δ)) →
      AllStrataRegularAt (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) t)

end Poincare4D.HCAllStrataOrderedBandsContract
