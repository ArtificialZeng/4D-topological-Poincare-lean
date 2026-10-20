import ActualMorseInputs
import ActualCountableColimit

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.CountableMorseSupplier
open ProperCobordism NativeComparisonTransport CountableBufferedAttachments

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- The original Morse data, actual physical-end baselines and original
controlled exhaustion produce the WHOLE literal countable attachment source
and its realization on the SAME W. The supplier, all fields/flows/families,
stage maps and colimit compatibility are constructed internally. This is a
Morse decomposition theorem; it asserts no handle cancellation or product. -/
theorem exists_actual_countable_decomposition_from_original_morse_data
    (D : OriginalMorseData U g f₀ f₁)
    (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (htop : ∀x : U, g (top (U:Set P) x)=f₁ x)
    (H J : C(unitInterval × CappedCylinder (U:Set P),CappedCylinder (U:Set P)))
    (K : CompactExhaustion (CappedCylinder (U:Set P)))
    (hK : ∀n, ProperEndExhaustion.StepControl (bottom (U:Set P)) (top (U:Set P))
      H J (K n) (K (n+1))) :
    ∃A : MorseInputs U g f₀ f₁, A.neighborhood=D.neighborhood ∧
      ∃Q : CompactExhaustion (CappedCylinder (U:Set P)),
        (∀n, Q n={x | g x≤A.level n}) ∧ (∀n, K n⊆interior (Q n)) ∧
        (∀n, ProperEndExhaustion.StepControl (bottom (U:Set P)) (top (U:Set P))
          H J (Q n) (Q (n+1))) ∧
        ∃E : actualColimit A D.smooth D.sublevels hbottom htop ≃ₜ CappedCylinder (U:Set P),
          E=actualCountableHomeomorph A D.smooth D.sublevels hbottom htop ∧
          (∀n x, E (colimitInclusion A D.smooth D.sublevels hbottom htop n x)=
            ((stages A D.smooth D.sublevels hbottom htop n).homeo x).val) ∧
          (∀z, (E z∈range (bottom (U:Set P)) ↔
            z∈colimitBottomTrace A D.smooth D.sublevels hbottom htop) ∧
            (E z∈range (top (U:Set P)) ↔
            z∈colimitTopTrace A D.smooth D.sublevels hbottom htop)) ∧
          ∀n, Topology.IsClosedEmbedding (colimitInclusion A D.smooth D.sublevels hbottom htop n) := by
  obtain ⟨A,hN,Q,hQ,hKQ,hctrl⟩ := exists_actual_morse_inputs D H J K hK
  obtain ⟨E,hE,hpoint,hends,hclosed⟩ :=
    exists_actual_countable_buffered_attachments A D.smooth D.sublevels hbottom htop
  exact ⟨A,hN,Q,hQ,hKQ,hctrl,E,hE,hpoint,hends,hclosed⟩

end Poincare4D.CountableMorseSupplier
