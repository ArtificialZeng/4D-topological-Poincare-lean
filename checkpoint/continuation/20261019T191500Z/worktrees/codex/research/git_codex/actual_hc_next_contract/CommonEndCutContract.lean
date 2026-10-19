import ActualBottomHalfAdjunction
import AllStrataCriticalValueContract

/-! The next genuine geometric obligation, after literal local adjunction.
These are specifications only. No `CommonEndCutCheckpoint` proof is declared. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.HCCommonEndCutContract
open DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U : Set P))}
variable (F : JointFamily U g f₀ f₁ u v N) (c : ℝ)

abbrev BottomAt := {p : {x | f₀ x ∈ Icc u v ∧
  IsCriticalPointAt (𝓘(ℝ, Euclidean4)) f₀ x} // f₀ p.val = c}
abbrev TopAt := {p : {x : U | f₁ x ∈ Icc u v ∧
  IsCriticalPointAt (𝓘(ℝ, Euclidean4)) f₁ x} // f₁ p.val = c}
abbrev BottomCell (p : BottomAt (f₀ := f₀) (u := u) (v := v) c) :=
  StandardHandle (F.bottom.k p.val) (4 - F.bottom.k p.val) × unitInterval
abbrev TopCell (p : TopAt (f₁ := f₁) (u := u) (v := v) c) :=
  StandardHandle (F.top.k p.val) (4 - F.top.k p.val) × unitInterval

/-- Produce actual smaller embedded half-handles INSIDE the original selected
boxes, with one shared original lower cut and an arbitrarily prescribed band.
All negative/normal disk parameters and inward-time parameters are retained.
The statement includes all same-value bottom/top points, not just one point. -/
def CommonEndCutCheckpoint : Prop := ∀ ε : ℝ, 0 < ε →
  Nonempty (BottomAt (f₀ := f₀) (u := u) (v := v) c ⊕
    TopAt (f₁ := f₁) (u := u) (v := v) c) →
  ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
  ∃ rB : ∀ p : BottomAt (f₀ := f₀) (u := u) (v := v) c,
      BottomCell F c p → BottomCell F c p,
  ∃ rT : ∀ p : TopAt (f₁ := f₁) (u := u) (v := v) c,
      TopCell F c p → TopCell F c p,
    (∀ p, IsClosedEmbedding (rB p)) ∧ (∀ p, IsClosedEmbedding (rT p)) ∧
    (∀ p, bottom (U : Set P) p.val.val ∈ range
      (bottomHalf U (closedHandle (F.bottom.D p.val)) (F.bottom.e p.val) ∘ rB p)) ∧
    (∀ p, top (U : Set P) p.val.val ∈ range
      (topHalf U (closedHandle (F.top.D p.val)) (F.top.e p.val) ∘ rT p)) ∧
    (∀ p q, (rB p q).2 = 0 ↔ q.2 = 0) ∧
    (∀ p q, (rT p q).2 = 0 ↔ q.2 = 0) ∧
    (∀ p q, g (bottomHalf U (closedHandle (F.bottom.D p.val)) (F.bottom.e p.val)
      (rB p q)) ∈ Ioo (c - ε) (c + ε)) ∧
    (∀ p q, g (topHalf U (closedHandle (F.top.D p.val)) (F.top.e p.val)
      (rT p q)) ∈ Ioo (c - ε) (c + ε)) ∧
    (∀ p q, g (bottomHalf U (closedHandle (F.bottom.D p.val)) (F.bottom.e p.val)
      (rB p q)) ≤ c - δ ↔
      ‖(q.1.1 : EuclideanSpace ℝ (Fin (F.bottom.k p.val)))‖ = 1) ∧
    (∀ p q, g (topHalf U (closedHandle (F.top.D p.val)) (F.top.e p.val)
      (rT p q)) ≤ c - δ ↔
      ‖(q.1.1 : EuclideanSpace ℝ (Fin (F.top.k p.val)))‖ = 1)

#check CommonEndCutCheckpoint
end Poincare4D.HCCommonEndCutContract
