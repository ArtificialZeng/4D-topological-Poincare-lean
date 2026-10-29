import FootProductIsotopyMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteDisjointSupportedZeroFamily
open Set Function Filter Metric Topology
open scoped ContDiff BigOperators

def finiteSupportedAggregate {ι : Type} [Fintype ι]
    (F : ι → ℝ × (ℂ × ℂ) → ℂ × ℂ) (q : ℝ × (ℂ × ℂ)) : ℂ × ℂ :=
  q.2 + ∑ i, (F i q - q.2)

/-- Literal finite aggregation on CLOSED disjoint source supports. Complete
zero jets come from actual local function equality, including empty index. -/
structure FiniteSupportedZeroFamily {ι : Type} [Fintype ι]
    (F : ι → ℝ × (ℂ × ℂ) → ℂ × ℂ) (C : ι → Set ℂ) (rho : ℝ) where
  joint_smooth : ContDiffOn ℝ ∞ (finiteSupportedAggregate F)
    (univ ×ˢ (univ ×ˢ ball (0:ℂ) rho))
  zero : ∀ (s : ℝ) (z : ℂ), finiteSupportedAggregate F (s,(z,0)) = (z,0)
  start : ∀ p, finiteSupportedAggregate F (0,p) = p
  on_support : ∀ i (s : ℝ) p, p.1 ∈ C i → finiteSupportedAggregate F (s,p) = F i (s,p)
  outside : ∀ (s : ℝ) p, p.1 ∉ ⋃ i, C i → finiteSupportedAggregate F (s,p) = p
  germ_on_support : ∀ i (s : ℝ) (z : ℂ), z ∈ C i →
    (fun p => finiteSupportedAggregate F (s,p)) =ᶠ[𝓝 (z,(0:ℂ))] (fun p => F i (s,p))
  germ_outside : ∀ (s : ℝ) (z : ℂ), z ∉ ⋃ i, C i →
    (fun p => finiteSupportedAggregate F (s,p)) =ᶠ[𝓝 (z,(0:ℂ))] (fun p => p)
  complete_jet_on_support : ∀ i (s : ℝ) (z : ℂ), z ∈ C i →
    fderiv ℝ (fun p => finiteSupportedAggregate F (s,p)) (z,0) =
      fderiv ℝ (fun p => F i (s,p)) (z,0)
  complete_jet_outside : ∀ (s : ℝ) (z : ℂ), z ∉ ⋃ i, C i →
    fderiv ℝ (fun p => finiteSupportedAggregate F (s,p)) (z,0) =
      ContinuousLinearMap.id ℝ (ℂ × ℂ)
  derivative_invertible : ∀ (s : ℝ) (z : ℂ),
    (fderiv ℝ (fun p => finiteSupportedAggregate F (s,p)) (z,0)).IsInvertible
  empty : IsEmpty ι → ∀ q, finiteSupportedAggregate F q = q.2

def finiteSupportedZeroFamilyTarget : Prop :=
  ∀ (ι : Type) [Fintype ι] (rho : ℝ)
    (F : ι → ℝ × (ℂ × ℂ) → ℂ × ℂ) (C : ι → Set ℂ),
    0 < rho →
    (∀ i, ContDiffOn ℝ ∞ (F i) (univ ×ˢ (univ ×ˢ ball (0:ℂ) rho))) →
    (∀ i (s : ℝ) (z : ℂ), F i (s,(z,0)) = (z,0)) →
    (∀ i (s : ℝ) (z : ℂ), (fderiv ℝ (fun p => F i (s,p)) (z,0)).IsInvertible) →
    (∀ i p, F i (0,p) = p) →
    (∀ i, IsClosed (C i)) → Pairwise (fun i j => Disjoint (C i) (C j)) →
    (∀ i (s : ℝ) p, p.1 ∉ C i → F i (s,p) = p) →
    Nonempty (FiniteSupportedZeroFamily F C rho)

end Poincare4D.ActualFiniteDisjointSupportedZeroFamily
#print axioms Poincare4D.ActualFiniteDisjointSupportedZeroFamily.finiteSupportedZeroFamilyTarget
