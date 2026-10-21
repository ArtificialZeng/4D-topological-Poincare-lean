import ProperExhaustionProduct
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Separation.Hausdorff

/-!
LEAD-016 Q1 frozen raw target. The raw inputs are compact block maps, not
homeomorphisms on the cumulative stages. Matching incidence excludes collisions
between different blocks. No existence of these charts on the actual W is claimed.
-/
noncomputable section
set_option autoImplicit false
open Set Topology

namespace Poincare4D.CompactBlockStage
universe u v

/-- Finite union of the first n+1 actual blocks. -/
def stageUnion {X : Type u} (B : ℕ → Set X) (n : ℕ) : Set X :=
  {x | ∃ i, i ≤ n ∧ x ∈ B i}

/-- Raw local charts, with the overlap and incidence conditions owed by the
grand cancellation geometry. No cumulative-stage maps are fields. -/
structure CompactBlockCharts (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y] where
  B : ℕ → Set X
  C : ℕ → Set Y
  compactB : ∀ i, IsCompact (B i)
  compactC : ∀ i, IsCompact (C i)
  chart : ∀ i, B i ≃ₜ C i
  overlap : ∀ i j (x : X) (hi : x ∈ B i) (hj : x ∈ B j),
    (chart i ⟨x, hi⟩ : Y) = (chart j ⟨x, hj⟩ : Y)
  incidence : ∀ i j (x : B i), (chart i x : Y) ∈ C j ↔ (x : X) ∈ B j
  coverB : ∀ x : X, ∃ n, x ∈ interior (stageUnion B n)
  coverC : ∀ y : Y, ∃ n, y ∈ interior (stageUnion C n)

/-- Exact output, retaining the original block maps, including on all seams. -/
def Realizes {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (D : CompactBlockCharts X Y)
    (E : ProperExhaustionProduct.CompatibleExhaustionHomeomorphs X Y) : Prop :=
  E.K = stageUnion D.B ∧ E.L = stageUnion D.C ∧
  ∀ n i, i ≤ n → ∀ x : D.B i, ∀ hx : (x : X) ∈ E.K n,
    (E.e n ⟨x, hx⟩ : Y) = (D.chart i x : Y)

/-- Named missing geometric input. This is not asserted or proved. -/
def ActualCompactBlockCharts {M : Type u} [TopologicalSpace M]
    (p : M) (U : TopologicalSpace.Opens ({p}ᶜ : Set M)) : Prop :=
  Nonempty (CompactBlockCharts
    (ProperCobordism.CappedCylinder (U : Set ({p}ᶜ : Set M)))
    (({p}ᶜ : Set M) × unitInterval))

/-- Raw actual-W target, arbitrary universe. No smooth or dimension gate. -/
def compactBlockStageTarget : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] [T2Space M] (p : M)
    (U : TopologicalSpace.Opens ({p}ᶜ : Set M))
    (D : CompactBlockCharts
      (ProperCobordism.CappedCylinder (U : Set ({p}ᶜ : Set M)))
      (({p}ᶜ : Set M) × unitInterval)),
    ∃ E : ProperExhaustionProduct.CompatibleExhaustionHomeomorphs
      (ProperCobordism.CappedCylinder (U : Set ({p}ᶜ : Set M)))
      (({p}ᶜ : Set M) × unitInterval), Realizes D E

end Poincare4D.CompactBlockStage

#check @Poincare4D.CompactBlockStage.compactBlockStageTarget
