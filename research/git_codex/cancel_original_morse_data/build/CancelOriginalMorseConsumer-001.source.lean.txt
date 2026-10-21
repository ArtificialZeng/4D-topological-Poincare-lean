import CancelOriginalMorseFinal

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap
namespace Poincare4D.NativeRelativeCriticalSwap.CancelOriginalMorse
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles ControlledMorseLevels
open NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier CountableBufferedAttachments
open NativeFiniteDisjointCancelTargets NativeLocallyFiniteCancelCore
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

theorem exactRawFinalConsumer :
    cancelOriginalMorseTarget (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := cancelOriginalMorseTarget_holds

/-- The new actual OriginalMorseData is really consumed by the original
countable Morse-input producer, including its controlled compact sublevels.
No desired new MorseData or successful end formula is an input. -/
theorem actualCountableInputsConsumer (D₀ : OriginalMorseData U g f₀ f₁)
    (a b : ℕ→ℝ) (data : ∀ i, RawCancelPair (U:=U) g (a i) (b i))
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hlf : LocallyFinite (fun i => Icc (a i) (b i)))
    (H J : C(unitInterval × CappedCylinder (U:Set P),CappedCylinder (U:Set P)))
    (K : CompactExhaustion (CappedCylinder (U:Set P)))
    (hK : ∀ n, ProperEndExhaustion.StepControl (bottom (U:Set P)) (top (U:Set P))
      H J (K n) (K (n+1))) :
    ∃ f : ℕ→CappedCylinder (U:Set P)→ℝ,
      LocalOutputs g a b f ∧ BatchConclusion (g:=g) a b (assemble g f) ∧
      ∃ D : OriginalMorseData U (assemble g f) f₀ f₁,
        ∃ A : MorseInputs U (assemble g f) f₀ f₁,
          A.neighborhood=D.neighborhood ∧
          ∃ Q : CompactExhaustion (CappedCylinder (U:Set P)),
            (∀ n, Q n={x | assemble g f x≤A.level n}) ∧
            (∀ n, K n⊆interior (Q n)) ∧
            ∀ n, ProperEndExhaustion.StepControl (bottom (U:Set P)) (top (U:Set P))
              H J (Q n) (Q (n+1)) := by
  obtain ⟨f,hf,HB,HA,⟨D⟩,_⟩ := exactRawFinalConsumer D₀ a b data hd hlf
  obtain ⟨A,hA,Q,hQ,hKQ,hctrl⟩ := exists_actual_morse_inputs D H J K hK
  exact ⟨f,hf,HB,D,A,hA,Q,hQ,hKQ,hctrl⟩

end Poincare4D.NativeRelativeCriticalSwap.CancelOriginalMorse

#print axioms Poincare4D.NativeRelativeCriticalSwap.CancelOriginalMorse.actualCountableInputsConsumer
