import NativeLocallyFiniteCancelCore

/-! Properness under a locally finite family of compact numerical windows.
The proof handles every compact K in R, not just an interval exhaustion. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeLocallyFiniteCancelProper
universe u

/-- The finite set of numerical windows meeting an arbitrary compact target
set bounds its new preimage inside the original proper map's compact preimage. -/
theorem isProperMap_of_window_control {X : Type u} [TopologicalSpace X]
    {g h : X→ℝ} {a b : ℕ→ℝ}
    (hg : IsProperMap g) (hh : Continuous h)
    (hlf : LocallyFinite (fun i => Icc (a i) (b i)))
    (hoff : EqOn h g (g ⁻¹' (⋃ i, Ioo (a i) (b i)))ᶜ)
    (hclosed : ∀ i, h ⁻¹' Icc (a i) (b i)=g ⁻¹' Icc (a i) (b i)) :
    IsProperMap h := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hh, ?_⟩
  intro K hK
  let J : Set ℕ := {i | (Icc (a i) (b i) ∩ K).Nonempty}
  have hJ : J.Finite := hlf.finite_nonempty_inter_compact hK
  have hbound : IsCompact (K ∪ ⋃ i∈J, Icc (a i) (b i)) :=
    hK.union (hJ.isCompact_biUnion fun i _ => isCompact_Icc)
  apply (hg.isCompact_preimage hbound).of_isClosed_subset (hK.isClosed.preimage hh)
  intro x hx
  change g x∈K ∪ ⋃ i∈J, Icc (a i) (b i)
  by_cases hin : ∃ i, g x∈Ioo (a i) (b i)
  · obtain ⟨i, hi⟩ := hin
    have hhwin : h x∈Icc (a i) (b i) := by
      change x∈h ⁻¹' Icc (a i) (b i)
      rw [hclosed i]
      exact Ioo_subset_Icc_self hi
    have hiJ : i∈J := ⟨h x, hhwin, hx⟩
    exact Or.inr (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hiJ, Ioo_subset_Icc_self hi⟩⟩)
  · have heq : h x=g x := hoff (by
      intro hx'
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
      exact hin ⟨i, hi⟩)
    exact Or.inl (by rwa [← heq])

section Native
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeFiniteDisjointCancelTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g h : CappedCylinder (U:Set P)→ℝ} {a b : ℕ→ℝ}

/-- The actual same-W batch output supplies all support and window hypotheses
of the properness theorem. No properness assumption on h is introduced. -/
theorem batchConclusion_proper
    (hlf : LocallyFinite (fun i => Icc (a i) (b i)))
    (H : BatchConclusion (g:=g) a b h) (hg : IsProperMap g) : IsProperMap h :=
  isProperMap_of_window_control hg H.1.continuous hlf H.2.1 (fun i => (H.2.2.1 i).2)

end Native
end Poincare4D.NativeRelativeCriticalSwap.NativeLocallyFiniteCancelProper

#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeLocallyFiniteCancelProper.isProperMap_of_window_control
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeLocallyFiniteCancelProper.batchConclusion_proper
