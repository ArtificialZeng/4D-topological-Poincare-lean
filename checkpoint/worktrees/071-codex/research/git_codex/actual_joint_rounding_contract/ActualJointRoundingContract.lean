import ActualEndRoundingScales
import AllStrataCutFamily

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualJointRoundingContract
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open ProperMorseHandleCharts
open NativeCriticalAttachment CommonEndCutProducer HCCommonEndCutContract AllStrataCommonCut

def Ratios {n k : ℕ} {hk : k ≤ n} {c a : ℝ}
    {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : X → ℝ}
    {D : MorseChart n k hk c I f} (q : RoundingData D a) (b : ℝ) : Prop :=
  q.ε = b/4 ∧ q.r = Real.sqrt b/2 ∧ q.δ = b/20 ∧ q.θ = b/20 ∧ q.τ = b/200

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

/-- Actual three-stratum data: original charts and boxes, one common rounding
scale and the SAME physical crossing cut for every original attached cell.
No geometric crossing, comparison or product conclusion is included. -/
structure JointRoundings (F : JointFamily U g f₀ f₁ u v N) (c η : ℝ) where
  b : ℝ
  positive : 0 < b
  small : b ≤ η
  DI : (p : InteriorAt (g:=g) (u:=u) (v:=v) c) →
    MorseChart 5 (F.interior.k p.val) (F.interior.hk p.val) (g p.val.val) fiveModel g
  DB : (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) →
    MorseChart 4 (F.bottom.k p.val) (F.bottom.hk p.val) (f₀ p.val.val) fourModel f₀
  DT : (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) →
    MorseChart 4 (F.top.k p.val) (F.top.hk p.val) (f₁ p.val.val) fourModel f₁
  sameI : ∀ p, (DI p).χ = (F.interior.D p.val).χ ∧
    (DI p).p = (F.interior.D p.val).p ∧
    (DI p).smoothRadius = (F.interior.D p.val).smoothRadius ∧ (DI p).R ≤ (F.interior.D p.val).R
  sameB : ∀ p, (DB p).χ = (F.bottom.D p.val).χ ∧
    (DB p).p = (F.bottom.D p.val).p ∧
    (DB p).smoothRadius = (F.bottom.D p.val).smoothRadius ∧ (DB p).R ≤ (F.bottom.D p.val).R
  sameT : ∀ p, (DT p).χ = (F.top.D p.val).χ ∧
    (DT p).p = (F.top.D p.val).p ∧
    (DT p).smoothRadius = (F.top.D p.val).smoothRadius ∧ (DT p).R ≤ (F.top.D p.val).R
  qI : ∀ p, RoundingData (DI p) η
  qB : ∀ p, RoundingData (DB p) η
  qT : ∀ p, RoundingData (DT p) η
  ratiosI : ∀ p, Ratios (qI p) b
  ratiosB : ∀ p, Ratios (qB p) b
  ratiosT : ∀ p, Ratios (qT p) b
  boundI : ∀ p, (qI p).R₂ < handleRadius (F.interior.D p.val) ∧
    (qI p).ε < handleHeight (F.interior.D p.val)/2
  boundB : ∀ p, (qB p).R₂ < handleRadius (F.bottom.D p.val) ∧
    (qB p).R₂^2 < (F.bottom.e p.val : ℝ) ∧
    (qB p).ε < handleHeight (F.bottom.D p.val)/2
  boundT : ∀ p, (qT p).R₂ < handleRadius (F.top.D p.val) ∧
    (qT p).R₂^2 < (F.top.e p.val : ℝ) ∧
    (qT p).ε < handleHeight (F.top.D p.val)/2
  cut : CutFamily F c η
  cut_eq : cut.δ = b/4
  energyI : ∀ p, (cut.d (.inl p)).R^2 * (cut.d (.inl p)).s^2 +
    (cut.d (.inl p)).e * (cut.d (.inl p)).s < min η ((qI p).R₀^2/64)
  energyB : ∀ p, (cut.d (.inr (.inl p))).R^2 * (cut.d (.inr (.inl p))).s^2 +
    (cut.d (.inr (.inl p))).e * (cut.d (.inr (.inl p))).s < min η ((qB p).R₀^2/64)
  energyT : ∀ p, (cut.d (.inr (.inr p))).R^2 * (cut.d (.inr (.inr p))).s^2 +
    (cut.d (.inr (.inr p))).e * (cut.d (.inr (.inr p))).s < min η ((qT p).R₀^2/64)

/-- The outstanding producer, with no nonempty-critical-fiber requirement.
It is a specification, not a proved theorem or an extra input to the final goal. -/
def JointRoundingsInput : Prop :=
  ∀ (F : JointFamily U g f₀ f₁ u v N) (c η : ℝ), 0 < η → Nonempty (JointRoundings F c η)

#check JointRoundingsInput
end Poincare4D.ActualJointRoundingContract
