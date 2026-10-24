import TerminalCompactChartMain

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualAnnulusIntersectionSupportCoverNext
open Set Metric Topology unitInterval GlobalSelfPlumbing
open scoped ContDiff
open DifferentialGeometry.Topology
open ActualTerminalCompactChartCover (nativeBand)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)

/-- **UNPROVED specification (CL-ACTUAL-ANNULUS-INTERSECTION-SUPPORT-COVER).** For an arbitrary compact `A` and an
arbitrary OPEN permitted `U` containing `A ∩ range nativeBand`, there are finitely many three-layer nested ORIGINAL
chart balls such that:
- the outer chart images lie in `U` and avoid the whole physical boundary;
- the inner chart images cover the whole intersection;
- at each outer ball, the one-chart band localization holds exactly.

NOT claimed: multi-chart iteration, changed `C_j` arcs, framing, 4.2/4.3, infinite Casson, DET. -/
def annulusIntersectionSupportCoverTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (r s : I),
    0 < (r : ℝ) → r < s → (s : ℝ) < 1 →
    ∀ (A U : Set (FiniteKinkPlumbing.Space sign)), IsCompact A → IsOpen U →
      A ∩ range (nativeBand sign k r s) ⊆ U →
    ∃ (m : ℕ) (i : Fin m → ChartIndex n) (c : Fin m → Ambient) (ρ₁ ρ₂ ρ₃ : Fin m → ℝ),
      -- three nested positive radii
      (∀ j, 0 < ρ₁ j ∧ ρ₁ j < ρ₂ j ∧ ρ₂ j < ρ₃ j) ∧
      -- (1) the outer closed ball lies in the original chart source
      (∀ j, closedBall (c j) (ρ₃ j) ⊆ sourceSet (i j)) ∧
      -- (2) the outer chart image lies in the permitted open set
      (∀ j, chartMap sign (i j) '' (Subtype.val ⁻¹' closedBall (c j) (ρ₃ j)) ⊆ U) ∧
      -- (3) the inner chart images cover the WHOLE actual intersection
      (A ∩ range (nativeBand sign k r s) ⊆ ⋃ j, chartMap sign (i j) '' (Subtype.val ⁻¹' ball (c j) (ρ₁ j))) ∧
      -- (4) every outer support image is compact and disjoint from the ENTIRE physical boundary
      (∀ j, IsCompact (chartMap sign (i j) '' (Subtype.val ⁻¹' closedBall (c j) (ρ₃ j))) ∧
        Disjoint (chartMap sign (i j) '' (Subtype.val ⁻¹' closedBall (c j) (ρ₃ j)))
          (FiniteKinkBoundary.boundarySet sign)) ∧
      -- (5) the one-chart band localization (cf1c23d39) at EVERY outer closed ball
      (∀ j, ∃ (m' : ℕ) (D : Fin m' → Set (ℝ × ℝ)) (b : Fin m' → ℝ × ℝ → Ambient)
          (θ : Fin m' → ℝ × ℝ → loopCircle × I) (hb : ∀ l p, p ∈ D l → b l p ∈ sourceSet (i j)),
        (∀ l, IsCompact (D l)) ∧ (∀ l, ContDiff ℝ ∞ (b l)) ∧ (∀ l, ContinuousOn (θ l) (D l)) ∧
        (∀ l, D l ⊆ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ∧
          ((∀ p : ℝ × ℝ, θ l p = (((p.1/2 : ℝ) : loopCircle), projIcc (0:ℝ) 1 zero_le_one p.2)) ∨
           (∀ p : ℝ × ℝ, θ l p = ((((1+p.1)/2 : ℝ) : loopCircle), projIcc (0:ℝ) 1 zero_le_one p.2)))) ∧
        (∀ l, b l '' D l ⊆ closedBall (c j) (ρ₃ j)) ∧
        (⋃ l, θ l '' D l) =
          nativeBand sign k r s ⁻¹' (chartMap sign (i j) '' (Subtype.val ⁻¹' closedBall (c j) (ρ₃ j))) ∧
        (∀ l p (hp : p ∈ D l), chartMap sign (i j) ⟨b l p, hb l p hp⟩ = nativeBand sign k r s (θ l p)) ∧
        (⋃ l, chartMap sign (i j) '' (Subtype.val ⁻¹' (b l '' D l))) =
          range (nativeBand sign k r s) ∩ chartMap sign (i j) '' (Subtype.val ⁻¹' closedBall (c j) (ρ₃ j)))

end Poincare4D.ActualAnnulusIntersectionSupportCoverNext

#print axioms Poincare4D.ActualAnnulusIntersectionSupportCoverNext.annulusIntersectionSupportCoverTarget
