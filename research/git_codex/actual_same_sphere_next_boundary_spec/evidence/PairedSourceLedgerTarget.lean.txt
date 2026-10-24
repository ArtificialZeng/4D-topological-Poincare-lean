import TwoDimensionalSourceArcsConsumer
import MovingSourcePatch

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function
namespace Poincare4D.ActualPairedSourceIntersectionLedger
open CoreReembedding.FiniteWhitneyCancellation CoreReembedding.SingularWhitneyMove
open CoreReembedding.GeometricDualMeridian
open ActualFiniteProtectedSourceNeighborhoods

/-- The complete source-intersection enumeration is raw original pairing
geometry, not a single-intersection or hlast success premise. All patch and
normal formulas use the same original witnesses. -/
def pairedSourceIntersectionLedgerTarget : Prop :=
  ∀ {ι X M : Type} [Finite ι] [TopologicalSpace X] [T2Space X] [TopologicalSpace M]
    (S : Set M) (f : C(X,M)) (e : ι ⊕ ι → X) (_he : Injective e)
    (p : X) (_hp : p ∉ range e) (_henum : f ⁻¹' S = insert p (range e))
    (γ : ι → ℝ → X)
    (_hzero : ∀ i, γ i 0 = e (Sum.inl i)) (_hone : ∀ i, γ i 1 = e (Sum.inr i))
    (b : ι → OpenPartialHomeomorph X ℂ)
    (_hclock : ∀ i t, t ∈ Icc (-1:ℝ) 1 →
      (t:ℂ) ∈ (b i).target ∧ (b i).symm (t:ℂ) = γ i ((t+1)/2))
    (d : ι → BoundaryData S f)
    (_hpatch : ∀ i (y : Patch (d i).η),
      (d i).patch y = (b i).symm (⟨y.val 0,y.val 2⟩:ℂ))
    (_hdisj : Pairwise (fun i j => Disjoint (range (d i).patch) (range (d j).patch)))
    (A : Set X) (_hpA : p ∈ A)
    (_hprotected : ∀ x ∈ A, ∀ i, x ∉ range (d i).patch),
    (∀ i, sourceArc (b i) ⊆ range (d i).patch) ∧
    (∀ i, e (Sum.inl i) ∈ range (d i).patch ∧ e (Sum.inr i) ∈ range (d i).patch) ∧
    (∀ x, ((∀ i, x ∉ range (d i).patch) ∧ f x ∈ S) ↔ x = p) ∧
    ∃ (g : C(X,M)) (H : f.HomotopyRel g A) (G : C(ℝ × X,M)),
      (∀ t x, G (t,x) = H (projIcc 0 1 zero_le_one t,x)) ∧
      (∀ t x, t ≤ 0 → G (t,x) = f x) ∧
      (∀ t x, 1 ≤ t → G (t,x) = g x) ∧
      (∀ t x, x ∈ A → G (t,x) = f x) ∧
      (∀ x, g x ∈ S ↔ x = p) ∧
      (∀ x, G (1,x) ∈ S ↔ x = p) ∧
      ∀ (a : ℝ) (ha : 0 < a) (σ : C(Disk a,X))
        (_hσ : Injective σ) (_hcenter : σ (diskCenter ha) = p)
        (_hσA : range σ ⊆ A)
        (c : OpenPartialHomeomorph (ℂ × ℂ) M),
        (∀ w, f (σ w) = c (0,(w:ℂ))) →
        (∀ t w, G (t,σ w) = c (0,(w:ℂ))) ∧
        (∀ w, g (σ w) = c (0,(w:ℂ)))

end Poincare4D.ActualPairedSourceIntersectionLedger
