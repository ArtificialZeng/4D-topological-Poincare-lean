import ManifoldFiniteFamilyDiskClearing
import Mathlib.Geometry.Manifold.LocalDiffeomorph

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualInteriorClearingPushforward
open ManifoldArcRealization.FiniteFamilyDiskClearing

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H H' X Y : Type*} [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
  [ChartedSpace H X] [ChartedSpace H' Y]
  {J : ModelWithCorners ℝ E H} {K : ModelWithCorners ℝ E' H'}
  {HN N : Type*} [TopologicalSpace HN] [TopologicalSpace N] [ChartedSpace HN N]
  [CompactSpace N] {I : ModelWithCorners ℝ ℂ HN}

/-- All times remain proper in the original target by compactness of N. -/
def regularStepPushforwardTarget : Prop :=
  ∀ (e : Y → X), Injective e → ∀ he : IsLocalDiffeomorph K J ∞ e,
  ∀ (P : Set N) (fI gI : C(N,Y)), RegularStep (I:=I) (J:=K) P fI gI →
    RegularStep (I:=I) (J:=J) P
      ((⟨e, he.contMDiff.continuous⟩ : C(Y,X)).comp fI)
      ((⟨e, he.contMDiff.continuous⟩ : C(Y,X)).comp gI)

/-- Push the actual clearing result back to the original disks. Only the
original closed disks need agree with their lifted representatives. -/
def clearingConclusionsPushforwardTarget {ι : Type*} [Fintype ι] : Prop :=
  ∀ (e : Y → X), Injective e → ∀ he : IsLocalDiffeomorph K J ∞ e,
  ∀ (P : Set N) (fI gI : C(N,Y)) (δI : ι → ℂ → Y) (δ : ι → ℂ → X),
  (∀ i z, z ∈ closedBall (0:ℂ) 1 → e (δI i z) = δ i z) →
  (∀ i, Disjoint (range gI) (δI i '' ball (0:ℂ) 1)) →
  Nonempty (fI.HomotopyRel gI P) → (∀ x ∈ P, gI x = fI x) →
  BoundaryAgreement fI gI δI → RegularStep (I:=I) (J:=K) P fI gI →
  let f := (⟨e, he.contMDiff.continuous⟩ : C(Y,X)).comp fI
  let g := (⟨e, he.contMDiff.continuous⟩ : C(Y,X)).comp gI
  (∀ i, Disjoint (range g) (δ i '' ball (0:ℂ) 1)) ∧
  Nonempty (f.HomotopyRel g P) ∧ (∀ x ∈ P, g x = f x) ∧
  BoundaryAgreement f g δ ∧ RegularStep (I:=I) (J:=J) P f g

end Poincare4D.ActualInteriorClearingPushforward
