import Collar
import OpenSubsetIdentityExtension

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open Poincare4D.ActualRegularCollarIsotopyExtension (collarInterval)

namespace Poincare4D.ActualTopologicalCollarExtension

/-- The literal compact image in the SAME ambient space. -/
def support {W X : Type} [TopologicalSpace W] [TopologicalSpace X]
    {a b : ℝ} (O : Opens W) (F : (collarInterval a b × X) ≃ₜ O)
    (sm sp : ℝ) (K : Set X) : Set W :=
  (fun p : collarInterval a b × X => (F p).val) ''
    {p | p.1.val ∈ Icc sm sp ∧ p.2 ∈ K}

/-- Purely topological extension, retaining the WHOLE original collar formula.
The level isotopy is given with both joint continuity laws, never inferred from
one endpoint homeomorphism. There are no differentiability hypotheses. -/
def extensionLaws {W X : Type} [TopologicalSpace W] [TopologicalSpace X]
    {a b : ℝ} (O : Opens W) (F : (collarInterval a b × X) ≃ₜ O)
    (s : ℝ) (K : Set X) (Ψ : ℝ → X ≃ₜ X) (sm sp : ℝ) (χ : ℝ → ℝ)
    (H : ℝ → W ≃ₜ W) : Prop :=
  a < sm ∧ sm < s ∧ s < sp ∧ sp < b ∧
  Continuous χ ∧ (∀ h, 0 ≤ χ h ∧ χ h ≤ 1) ∧
  (∀ h, h ∉ Ioo sm sp → χ h = 0) ∧
  (∃ im ip : ℝ, sm < im ∧ im < s ∧ s < ip ∧ ip < sp ∧ ∀ h ∈ Icc im ip, χ h = 1) ∧
  H 0 = Homeomorph.refl W ∧
  Continuous (fun z : ℝ × W => H z.1 z.2) ∧
  Continuous (fun z : ℝ × W => (H z.1).symm z.2) ∧
  (∀ t (p : collarInterval a b × X), H t (F p).val =
    (F (p.1, Ψ (t * χ p.1.val) p.2)).val) ∧
  (∀ t (p : collarInterval a b × X), (H t).symm (F p).val =
    (F (p.1, (Ψ (t * χ p.1.val)).symm p.2)).val) ∧
  (∀ t (p : collarInterval a b × X), χ p.1.val = 1 →
    H t (F p).val = (F (p.1, Ψ t p.2)).val) ∧
  IsCompact (support O F sm sp K) ∧ support O F sm sp K ⊆ (O : Set W) ∧
  (∀ t y, y ∉ support O F sm sp K → H t y = y ∧ (H t).symm y = y) ∧
  (∀ t y (hy : y ∈ O), ∃ hy' : H t y ∈ O,
    (F.symm ⟨H t y, hy'⟩).1 = (F.symm ⟨y, hy⟩).1) ∧
  (∀ t y (hy : y ∈ O), ∃ hy' : (H t).symm y ∈ O,
    (F.symm ⟨(H t).symm y, hy'⟩).1 = (F.symm ⟨y, hy⟩).1) ∧
  (∀ Z : Set W, Disjoint Z (support O F sm sp K) →
    ∀ t y, y ∈ Z → H t y = y ∧ (H t).symm y = y)

/-- Frozen actual extension statement. No charted/smooth structure is required.
Uniform compact support and an actual level isotopy are the explicit inputs. -/
def topologicalCollarExtensionTarget : Prop :=
  ∀ {W X : Type} [TopologicalSpace W] [TopologicalSpace X] [T2Space W]
    {a b : ℝ} (O : Opens W) (F : (collarInterval a b × X) ≃ₜ O)
    (s : ℝ), s ∈ Ioo a b →
    ∀ K : Set X, IsCompact K → ∀ Ψ : ℝ → X ≃ₜ X,
    Ψ 0 = Homeomorph.refl X →
    Continuous (fun z : ℝ × X => Ψ z.1 z.2) →
    Continuous (fun z : ℝ × X => (Ψ z.1).symm z.2) →
    (∀ t x, x ∉ K → Ψ t x = x) →
    ∃ (sm sp : ℝ) (χ : ℝ → ℝ) (H : ℝ → W ≃ₜ W),
      extensionLaws O F s K Ψ sm sp χ H

end Poincare4D.ActualTopologicalCollarExtension
