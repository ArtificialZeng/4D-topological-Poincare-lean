import ActualFiniteFramedAssembly
import ActualBidiskBoundaryExtension

/-! Extend the actually proved simultaneous finite boundary comparison over
the whole original compact four-dimensional handle, then over its actual
finite filling.  No window-product or extension hypothesis remains. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualFiniteFramedAssembly
open Set Metric Topology
open Poincare4D.GlobalSelfPlumbing
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualMultiChildFramed
open Poincare4D.CassonDesignRealization.ArbitraryFinite

def extendActualBoundary {n : ℕ} (H : BoundarySphere n ≃ₜ BoundarySphere n) :
    CompactHandle n ≃ₜ CompactHandle n :=
  ActualBidiskBoundaryExtension.extend (a := FiniteKinkPorts.outerRadius n) (b := normalRadius)
    (FiniteKinkPorts.outerRadius_pos n)
    (by norm_num [normalRadius]) H

theorem extendActualBoundary_restrict {n : ℕ}
    (H : BoundarySphere n ≃ₜ BoundarySphere n) (z : BoundarySphere n) :
    extendActualBoundary H z.val = (H z).val :=
  ActualBidiskBoundaryExtension.extend_boundary (a := FiniteKinkPorts.outerRadius n) (b := normalRadius)
    (FiniteKinkPorts.outerRadius_pos n)
    (by norm_num [normalRadius]) H z

/-- ONE homeomorphism of the entire SAME compact handle fixes its complete
parent torus and simultaneously has every original child coface formula. -/
def WholeHandleFramedStatement {n : ℕ} (sign rL rN : Fin n → Bool) : Prop :=
  ∃ G : CompactHandle n ≃ₜ CompactHandle n,
    (∀ p : FiniteKinkPorts.OuterTorus n, G (parentOuterN p).val = (parentOuterN p).val) ∧
    ∀ k a, G (multiCoface sign k a) = multiTarget sign rL rN k a

theorem wholeHandleFramed_of_boundary {n : ℕ} (sign rL rN : Fin n → Bool)
    (h : MultiChildFramedStatement sign rL rN) : WholeHandleFramedStatement sign rL rN := by
  obtain ⟨H, hP, hC⟩ := h
  refine ⟨extendActualBoundary H, ?_, ?_⟩
  · intro p
    exact (extendActualBoundary_restrict H (parentOuterN p)).trans
      (congrArg Subtype.val (hP p))
  · intro k a
    obtain ⟨ha, h⟩ := hC k a
    exact (extendActualBoundary_restrict H
      (⟨multiCoface sign k a, ha⟩ : BoundarySphere n)).trans h

theorem actualWholeHandleFramed {n : ℕ} (sign : Fin n → Bool) :
    WholeHandleFramedStatement sign (fun _ => true) sign :=
  wholeHandleFramed_of_boundary sign (fun _ => true) sign (actualMultiChildFramed sign)

/-- A homeomorphism on the ACTUAL original finite filling, rather than only
its modeled boundary.  The source child inclusions and complete corrected
parent mark are the existing ones, independently defined before this map. -/
theorem actualFiniteFilledFramed {n : ℕ} (sign : Fin n → Bool) :
    ∃ F : Filled sign ≃ₜ CompactHandle n,
      (∀ p : FiniteKinkPorts.OuterTorus n,
        F (outerIn sign p) = (parentOuterN p).val) ∧
      ∀ k a, F (filledBlock sign k (localCoface sign k a)) =
        multiTarget sign (fun _ => true) sign k a := by
  obtain ⟨G, hP, hC⟩ := actualWholeHandleFramed sign
  refine ⟨(finitePair sign).trans G, ?_, ?_⟩
  · intro p
    change G (finitePair sign (outerIn sign p)) = _
    rw [finitePair_outer]
    exact hP p
  · intro k a
    change G (finitePair sign (filledBlock sign k (localCoface sign k a))) = _
    rw [← multiCoface_eq_block]
    exact hC k a

end Poincare4D.ActualFiniteFramedAssembly
