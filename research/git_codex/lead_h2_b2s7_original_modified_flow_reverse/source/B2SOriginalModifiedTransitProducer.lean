import B2SOriginalModifiedNativeTransit

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Bundle
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap NativeFlow NativeCancelTimeCalculus

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

/-- One original no-return room, one supported field, and one complete
smooth native flow produce the existing two-sided cancellation transit.
The whole-neighborhood Lyapunov construction remains explicit. -/
theorem exists_original_modified_native_transit (X : OneCrossing C) {K : Set (W U)}
    (hK : IsCompact K) (hKΓ : closure (range X.gamma) ⊆ interior K)
    (hRoom : K ⊆ originalCancellationRoom D)
    (hLyapunov : ∀ O : Set (W U), IsOpen O → closure (range X.gamma) ⊆ O →
      ∃ L : W U → ℝ, ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ L ∧
        originalLyapunovBad C K L ⊆ O ∧
        ∀ x ∈ originalLyapunovBad C K L, mfderiv fiveModel 𝓘(ℝ,ℝ) L x ≠ 0) :
    ∃ (O : Set (W U)) (L : W U → ℝ) (A : OriginalSupportedAscentField C K O L)
      (c : SourceData fiveModel S.f C.a C.b) (T : Transit c),
      IsOpen O ∧ closure (range X.gamma) ⊆ O ∧ O ⊆ K ∧
      O ⊆ originalCancellationRoom D ∩ S.f ⁻¹' Ioo C.a C.b ∧ OriginalNoReturn C K O ∧
      T.cancellationField = A.field ∧
      ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞
        (fun q : ℝ × W U => T.cancellationFlow q.1 q.2) ∧
      ∀ x t, (T.cancellationFlow t x ∈ range (bottom (U : Set P)) ↔ x ∈ range (bottom (U : Set P))) ∧
        (T.cancellationFlow t x ∈ range (top (U : Set P)) ↔ x ∈ range (top (U : Set P))) := by
  obtain ⟨O,hO,hΓO,hOK,ho,hphys,hnr⟩ := original_noReturn_room_in_compact X hKΓ hRoom
  obtain ⟨L,hL,hbad,hnz⟩ := hLyapunov O hO hΓO
  obtain ⟨A⟩ := exists_originalSupportedAscentField C hK hO ho hL hbad hnz
  obtain ⟨Φ,h0,hγ,hadd,hsm,hends,_⟩ := A.exists_complete_smooth_native_flow hphys
  have hcrit (x : W U) (hx : x ∈ ({C.p,C.q} : Finset (W U))) : x ∈ K := by
    apply interior_subset
    apply hKΓ
    rw [crossing_closure_range X]
    exact Or.inr (by simpa only [Finset.mem_insert,Finset.mem_singleton,mem_insert_iff,mem_singleton_iff] using hx)
  obtain ⟨c,T,hfield,hφ⟩ := A.exists_native_transit_on_original_modified_flow
    hK hO hOK (ho.trans inter_subset_right) hnr hL hcrit h0 hγ hadd hsm
  have he : (fun q : ℝ × W U => T.cancellationFlow q.1 q.2) = fun q => Φ q.2 q.1 :=
    funext fun q => hφ q.2 q.1
  refine ⟨O,L,A,c,T,hO,hΓO,hOK,ho,hnr,hfield,he.symm ▸ hsm,?_⟩
  intro x t
  rw [hφ x t]
  exact ⟨(hends x t).1,(hends x t).2.1⟩

end Poincare4D.B2S
