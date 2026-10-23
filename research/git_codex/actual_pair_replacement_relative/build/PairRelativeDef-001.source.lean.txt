import PairReplacementDef
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPairReplacementRelative
open Set Topology Geometric23Cancellation StandardPair ActualBoxCP3Transfer

/-- SAME replacement map with literal physical-set fixing and a common deep threshold, both directions.
This is a relative law for X→Y; it does not claim X→oldLower fixes every boundary point. -/
def relativeReplacementConclusion {W L : Type} [TopologicalSpace W] [TopologicalSpace L]
    (S : Set W) (g : W → ℝ) (E : Set W) {Z : Set W} (ΨZ : Z ≃ₜ Body) (Ψlow : L ≃ₜ Box) (jl : L → W) : Prop :=
  (∀ z ∈ Z, z ∉ E) ∧
  ∃ r : Body ≃ₜ Box,
    (∀ p : Body, (r p).val.1 = p.val.1) ∧
    (∀ p : Body, p.val.2 = -1 → (r p).val = p.val) ∧
    (∀ p : Body, φstd p.val.1 = 0 → (r p).val = p.val) ∧
    ∃ J : Z ≃ₜ range jl,
      (∀ p : Z, (J p).val = jl (Ψlow.symm (r (ΨZ p)))) ∧
      (∀ p : Z, (ΨZ p).val.2 = -1 → (J p).val = p.val) ∧
      (∀ p : Z, φstd (ΨZ p).val.1 = 0 → (J p).val = p.val) ∧
      (∀ p : Z, (2 ≤ ‖(ΨZ p).val.1.1‖ ∨ 2 ≤ ‖(ΨZ p).val.1.2‖) →
        (J p).val = p.val) ∧
      ∃ K : S ≃ₜ ({x : S | x.val ∉ Z ∨ x.val ∈ range jl} : Set S),
        (∀ (z : Z) (hs : z.val ∈ S), (K ⟨z.val,hs⟩).val.val = (J z).val) ∧
        (∀ (x : S), x.val ∉ Z → (K x).val.val = x.val) ∧
        (∀ (x : S), x.val ∈ E → (K x).val.val = x.val) ∧
        (∀ (y : ({x : S | x.val ∉ Z ∨ x.val ∈ range jl} : Set S)),
          y.val.val ∈ E → (K.symm y).val = y.val.val) ∧
        ∃ d : ℝ,
          (∀ x : S, g x.val ≤ d → (K x).val.val = x.val) ∧
          (∀ y : ({x : S | x.val ∉ Z ∨ x.val ∈ range jl} : Set S),
            g y.val.val ≤ d → (K.symm y).val = y.val.val)
end Poincare4D.ActualPairReplacementRelative
