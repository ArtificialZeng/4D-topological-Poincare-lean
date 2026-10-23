import BoxCP3Transfer
import ReplacementMain
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPairExteriorReplacement
open Set Topology Geometric23Cancellation StandardPair ActualBoxCP3Transfer

/-- SAME model product and placed map, now extended inside the given ambient subspace. -/
def exteriorReplacementConclusion {W L : Type} [TopologicalSpace W] [TopologicalSpace L]
    (S : Set W) {Z : Set W} (ΨZ : Z ≃ₜ Body) (Ψlow : L ≃ₜ Box) (jl : L → W) : Prop :=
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
        (∀ (x : S), x.val ∉ Z → (K x).val.val = x.val)
end Poincare4D.ActualPairExteriorReplacement
