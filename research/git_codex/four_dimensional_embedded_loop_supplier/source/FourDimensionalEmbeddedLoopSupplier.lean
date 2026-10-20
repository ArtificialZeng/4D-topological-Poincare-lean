import ReferenceEmbeddedSlices
import FourDimensionalProductModel

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold ContDiff

namespace Poincare4D.FourDimensionalEmbeddedLoopSupplier
open FourDimensionalProductModel

variable {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (I4 : ModelWithCorners ℝ (Fin 4 → ℝ) H)
  [IsManifold I4 ∞ M] [T2Space M] [I4.Boundaryless]

/-- Relative embedded approximation of a smooth periodic loop in a genuine
boundaryless four-dimensional manifold. The actual five-dimensional regular
level engine is applied to M × ℝ with height zero, then projected back to M.
The fixed closed set and arbitrary open diagonal neighborhood are preserved.
No embedding, perturbation, regular-level witness or approximation is an input. -/
theorem exists_relative_embedded_periodic_loop
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I4 ∞ γ) (hper : Periodic γ 1)
    {U P : Set ℝ} (hU : IsOpen U)
    (hUper : ∀ θ : ℝ, θ ∈ U ↔ θ + 1 ∈ U) (hP : IsClosed P)
    (hPper : ∀ θ : ℝ, θ ∈ P ↔ θ + 1 ∈ P) (hPU : P ⊆ U)
    (himm : ∀ θ ∈ U, mfderiv 𝓘(ℝ, ℝ) I4 γ θ (1 : ℝ) ≠ 0)
    (hinj : ∀ θ θ', θ ∈ U → θ' ∈ U → γ θ = γ θ' → ∃ k : ℤ, θ' = θ + k)
    {O : Set (M × M)} (hO : IsOpen O) (hdiag : ∀ x : M, (x, x) ∈ O) :
    ∃ γ' : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I4 ∞ γ' ∧ Periodic γ' 1 ∧
      (∀ θ ∈ P, γ' θ = γ θ) ∧ (∀ θ : ℝ, (γ θ, γ' θ) ∈ O) ∧
      (∀ θ : ℝ, mfderiv 𝓘(ℝ, ℝ) I4 γ' θ (1 : ℝ) ≠ 0) ∧
      (∀ θ θ' : ℝ, γ' θ = γ' θ' → ∃ k : ℤ, θ' = θ + k) := by
  let h : ℝ → ℝ → M × ℝ := fun θ _ => (γ θ, 0)
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) (productModel I4) ∞ (uncurry h) :=
    contMDiff_lift I4 (hγ.comp
      (contDiff_fst.contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ Prod.fst))
  let U2 : Set (ℝ × ℝ) := Prod.fst ⁻¹' U
  let P2 : Set (ℝ × ℝ) := Prod.fst ⁻¹' P
  let O2 : Set ((M × ℝ) × (M × ℝ)) :=
    (fun z : (M × ℝ) × (M × ℝ) => (z.1.1, z.2.1)) ⁻¹' O
  have hO2 : IsOpen O2 := hO.preimage
    (continuous_fst.fst.prodMk continuous_snd.fst)
  obtain ⟨h', hhsm, hhper, hhlev, hhfix, hhnear, hhemb⟩ :=
    DifferentialGeometry.Topology.IndexOnePartner.exists_embedded_slices
      (I := productModel I4) (f := @Prod.snd M ℝ) (c := 0)
      (h := h) (U := U2) (P := P2) (O := O2)
      (by decide : 5 ≤ 5) (contMDiff_snd I4)
      (fun x _ => snd_not_isCriticalPointAt I4 x)
      hsm (fun θ _ => by exact Prod.ext (hper θ) rfl)
      (fun _ _ => rfl) (hU.preimage continuous_fst)
      (fun θ _ => hUper θ) (hP.preimage continuous_fst)
      (fun θ _ => hPper θ) (fun _ hz => hPU hz)
      (fun z hz => lift_immersion I4 hγ z.1 (himm z.1 hz))
      (fun θ θ' _ hθ hθ' heq => hinj θ θ' hθ hθ' (congrArg Prod.fst heq))
      hO2 (fun x => hdiag x.1)
  let c : ℝ → M × ℝ := fun θ => h' θ 0
  have hcs : ContMDiff 𝓘(ℝ, ℝ) (productModel I4) ∞ c :=
    hhsm.comp ((contDiff_id.prodMk contDiff_const).contMDiff :
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun θ : ℝ => (θ, (0 : ℝ))))
  have hcl : ∀ θ : ℝ, (c θ).2 = 0 := fun θ => hhlev θ 0
  have hemb := hhemb 0 (by constructor <;> norm_num)
  refine ⟨fun θ => (c θ).1, contMDiff_fst_comp I4 hcs, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ
    exact congrArg Prod.fst (hhper θ 0)
  · intro θ hθ
    exact congrArg Prod.fst (hhfix θ 0 hθ)
  · intro θ
    exact hhnear θ 0
  · intro θ
    exact descent_immersion I4 hcs hcl θ (hemb.1 θ)
  · intro θ θ' heq
    apply hemb.2 θ θ'
    exact Prod.ext heq ((hcl θ).trans (hcl θ').symm)

end Poincare4D.FourDimensionalEmbeddedLoopSupplier
