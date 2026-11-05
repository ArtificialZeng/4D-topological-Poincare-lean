import SameGMixedHitCompact

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualExpandedOpposingAnnulus
open Set Function Filter Metric Topology
open scoped Classical

/-- A smaller parameter ball for the SAME actual family and SAME old e.
The expanded hit subtype retains both literal complex source coordinates.
No desired perturbed exclusion, new e, nonempty label or unit-in-cut input. -/
def expandedOpposingAnnulusTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    (family : ℂ → ℂ → X) (g : ℂ → X)
    (r R rho : ℝ) (_hr : 0<r) (_hrR : r<R) (hrho : 0<rho)
    (_hfamily : Continuous (fun p : ball (0:ℂ) rho × ℂ => family p.1.val p.2))
    (_hg : Continuous g)
    (_hzero : ∀ z∈closedBall (0:ℂ) 1, ∀ y∈closedBall (0:ℂ) R,
      family 0 z=g y → ‖y‖<r)
    (I : Type) [TopologicalSpace I]
    (e : ∀ v : ball (0:ℂ) rho,
      I ≃ {p : ℂ × ℂ // p.1∈closedBall (0:ℂ) 1 ∧
        p.2∈closedBall (0:ℂ) r ∧ family v.val p.1=g p.2})
    (_he : Continuous (fun p : ball (0:ℂ) rho × I => (e p.1 p.2).val)),
    ∃ (eta : ℝ) (heta : 0<eta) (hetarho : eta<rho),
      (∀ v∈ball (0:ℂ) eta, -v∈ball (0:ℂ) eta) ∧
      (∀ t : unitInterval, ∀ v∈ball (0:ℂ) eta, (t:ℝ) • v∈ball (0:ℂ) eta) ∧
      (∀ v∈ball (0:ℂ) eta, ∀ z∈closedBall (0:ℂ) 1,
        ∀ y∈closedBall (0:ℂ) R, family v z=g y → ‖y‖<r) ∧
      (∀ v∈ball (0:ℂ) eta, ∀ z∈closedBall (0:ℂ) 1,
        ∀ y∈closedBall (0:ℂ) R \ ball (0:ℂ) r, family v z≠g y) ∧
      ∃ E : ∀ v : ball (0:ℂ) eta,
        I ≃ {p : ℂ × ℂ // p.1∈closedBall (0:ℂ) 1 ∧
          p.2∈closedBall (0:ℂ) R ∧ family v.val p.1=g p.2},
        (∀ (v : ball (0:ℂ) eta) (i : I),
          (E v i).val=(e ⟨v.val,ball_subset_ball hetarho.le v.property⟩ i).val) ∧
        (∀ i : I,
          (E ⟨0,mem_ball_self heta⟩ i).val=(e ⟨0,mem_ball_self hrho⟩ i).val) ∧
        Continuous (fun p : ball (0:ℂ) eta × I => (E p.1 p.2).val)

end Poincare4D.ActualExpandedOpposingAnnulus
#print axioms Poincare4D.ActualExpandedOpposingAnnulus.expandedOpposingAnnulusTarget
