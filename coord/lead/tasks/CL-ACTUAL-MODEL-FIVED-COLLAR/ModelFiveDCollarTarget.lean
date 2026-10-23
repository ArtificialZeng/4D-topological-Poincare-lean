import OriginalCollaredFootprintTarget

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
namespace Poincare4D.ActualModelFiveDCollar
open Geometric23Cancellation ActualRelativeFaceFootprint ActualReferenceRelativeAdjunction

/-- The actual model lower region, before the three-handle is attached. -/
def modelLowerRegion : Set StandardPair.Pt := slab StandardPair.Base ∪ StandardPair.H2

/-- Genuine five-dimensional two-sided collar of the literal intermediate
frontier around both full marked faces. The initial neighborhood may shrink,
but no part of either marked face may be dropped. -/
def modelFiveDCollarTarget : Prop :=
  ∀ Ω₀ : Opens referenceIntermediateFrontier,
    referenceMarkedFaces ⊆
      (Subtype.val : referenceIntermediateFrontier → StandardPair.Pt) '' (Ω₀ : Set _) →
    ∃ ε : ℝ, ∃ hε : 0 < ε,
    ∃ Ω : Opens referenceIntermediateFrontier,
      (Ω : Set referenceIntermediateFrontier) ⊆ (Ω₀ : Set referenceIntermediateFrontier) ∧
      referenceMarkedFaces ⊆
        (Subtype.val : referenceIntermediateFrontier → StandardPair.Pt) '' (Ω : Set _) ∧
      ∃ V : Opens StandardPair.Pt,
      ∃ C : ((Ioo (-ε) ε : Set ℝ) × Ω) ≃ₜ V,
        (∀ x : Ω, (C (⟨0, by constructor <;> linarith⟩, x)).val = x.val.val) ∧
        (∀ p : (Ioo (-ε) ε : Set ℝ) × Ω,
          (C p).val ∈ modelLowerRegion ↔ p.1.val ≤ 0)

end Poincare4D.ActualModelFiveDCollar
