import ReferencePairModel
import PairBoxChartTools
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoxCP3Transfer
open Set Topology
open Geometric23Cancellation StandardPair
abbrev Box : Set Pt := {p | p ∈ slab Base ∧ ‖p.1.1‖ ≤ 2 ∧ ‖p.1.2‖ ≤ 2}
abbrev Whole : Set Pt := slab Base ∪ H2 ∪ H3
abbrev Body : Set Pt := Box ∪ H2 ∪ H3

def boxCP3Target : Prop :=
  ∃ (h : Whole ≃ₜ slab Base),
    (∀ p : Whole, (h p).val.1 = p.val.1) ∧
    (∀ p : Whole, p.val.2 = -1 → (h p).val = p.val) ∧
    (∀ p : Whole, φstd p.val.1 = 0 → (h p).val = p.val) ∧
    ∃ r : Body ≃ₜ Box,
      (∀ p : Body, ∃ hp : p.val ∈ Whole, (r p).val = (h ⟨p.val,hp⟩).val) ∧
      (∀ p : Body, (r p).val.1 = p.val.1) ∧
      (∀ p : Body, p.val.2 = -1 → (r p).val = p.val) ∧
      (∀ p : Body, φstd p.val.1 = 0 → (r p).val = p.val) ∧
      (∀ p : Body, (2 ≤ ‖p.val.1.1‖ ∨ 2 ≤ ‖p.val.1.2‖) → (r p).val = p.val)
end Poincare4D.ActualBoxCP3Transfer
