import B2SOriginalModifiedHeightCollars

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Bundle
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap NativeFlow

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
variable {K O : Set (W U)} {L : W U → ℝ}

namespace OriginalSupportedAscentField

variable (A : OriginalSupportedAscentField C K O L)

omit [T2Space P] in
private theorem old_crit_in_changeSupport
    (hKcrit : ∀ p ∈ ({C.p,C.q} : Finset (W U)), p ∈ K) :
    ∀ p ∈ ({C.p,C.q} : Finset (W U)), p ∈ interior A.changeSupport := by
  intro p hp
  apply A.bad_interior
  refine ⟨hKcrit p hp,?_⟩
  change dfV fiveModel L C.strip.V p ≤ 0
  simp [dfV,C.strip.V_crit p hp]

/-- The real modified trajectory reaches the lower old height within one
uniform time budget. The budget includes initial old descent, compact
residence after a first support hit, and final old descent. -/
theorem modified_passes_lower_bounded (hK : IsCompact K) (hO : IsOpen O) (hOK : O ⊆ K)
    (hOs : O ⊆ S.f ⁻¹' Ioo C.a C.b) (hnr : OriginalNoReturn C K O)
    (hL : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ L)
    (hKcrit : ∀ p ∈ ({C.p,C.q} : Finset (W U)), p ∈ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ {γ : ℝ → W U}, IsMIntegralCurve γ (toNativeField A.field) →
      S.f (γ 0) ∈ Icc C.a C.b → ∃ t ∈ Icc 0 B, S.f (γ t) ≤ C.a := by
  obtain ⟨B₀,hB₀,hOld⟩ := old_flow_passes_lower_of_avoids C (A.old_crit_in_changeSupport hKcrit)
  obtain ⟨B₁,hB₁,hDeparture⟩ := A.modified_departure_after_support_hit hK hO hOK hnr hL
  refine ⟨2*B₀+B₁,by linarith,?_⟩
  intro γ hγ hstart
  by_cases hhit : ∃ t ∈ Icc 0 B₀, γ t ∈ A.changeSupport
  · obtain ⟨t₀,ht₀,ht₀J⟩ := hhit
    obtain ⟨s,hs,hsO,havoid⟩ := hDeparture hγ t₀ ht₀J
    have he := A.modified_eq_old_through_avoidance hγ (s:=s) (T:=s+B₀)
      (fun t ht => havoid t ht.1)
    have havoid' (u : ℝ) (hu : u ∈ Icc 0 B₀) : C.flow.flow u (γ s) ∉ A.changeSupport := by
      have hh := he (s+u) ⟨by linarith [hu.1],by linarith [hu.2]⟩
      rw [add_sub_cancel_left] at hh
      rw [← hh]
      apply havoid
      linarith [hu.1]
    obtain ⟨u,hu,hend⟩ := hOld (Ioo_subset_Icc_self (hOs hsO)) havoid'
    have hh := he (s+u) ⟨by linarith [hu.1],by linarith [hu.2]⟩
    rw [add_sub_cancel_left] at hh
    exact ⟨s+u,⟨by linarith [ht₀.1,hs.1,hu.1],by linarith [ht₀.2,hs.2,hu.2]⟩,
      hh.symm ▸ hend⟩
  · have hv (t : ℝ) (ht : t ∈ Icc 0 B₀) : γ t ∉ A.changeSupport := fun h => hhit ⟨t,ht,h⟩
    have he := A.modified_eq_old_through_avoidance hγ (s:=0) (T:=B₀)
      (fun t ht => hv t ⟨ht.1,ht.2.le⟩)
    have ha (t : ℝ) (ht : t ∈ Icc 0 B₀) : C.flow.flow t (γ 0) ∉ A.changeSupport := by
      rw [← sub_zero t,← he t ht]
      exact hv t ht
    obtain ⟨t,ht,hend⟩ := hOld hstart ha
    have hh := he t ht
    rw [sub_zero] at hh
    exact ⟨t,⟨ht.1,by linarith [ht.2]⟩,hh.symm ▸ hend⟩

/-- The actual modified trajectory reaches the exact original lower height.
Until then its old height remains in the closed original strip. -/
theorem modified_first_lower_bounded (hK : IsCompact K) (hO : IsOpen O) (hOK : O ⊆ K)
    (hOs : O ⊆ S.f ⁻¹' Ioo C.a C.b) (hnr : OriginalNoReturn C K O)
    (hL : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ L)
    (hKcrit : ∀ p ∈ ({C.p,C.q} : Finset (W U)), p ∈ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ {γ : ℝ → W U}, IsMIntegralCurve γ (toNativeField A.field) →
      S.f (γ 0) ∈ Icc C.a C.b → ∃ t ∈ Icc 0 B, S.f (γ t) = C.a ∧
        (∀ u ∈ Icc 0 t, S.f (γ u) ∈ Icc C.a C.b) ∧
        ∀ u ∈ Ico 0 t, C.a < S.f (γ u) := by
  obtain ⟨B,hB,hPass⟩ := A.modified_passes_lower_bounded hK hO hOK hOs hnr hL hKcrit
  refine ⟨B,hB,?_⟩
  intro γ hγ hstart
  obtain ⟨T,hT,hend⟩ := hPass hγ hstart
  let g := S.f ∘ γ
  have hg : Continuous g := S.smooth.continuous.comp hγ.continuous
  let Q := Icc 0 T ∩ g ⁻¹' Iic C.a
  have hQ : IsClosed Q := isClosed_Icc.inter (isClosed_Iic.preimage hg)
  have hne : Q.Nonempty := ⟨T,⟨hT.1,le_rfl⟩,hend⟩
  have hbd : BddBelow Q := ⟨0,fun u hu => hu.1.1⟩
  let t := sInf Q
  have htQ : t ∈ Q := hQ.csInf_mem hne hbd
  have htLT (u : ℝ) (hu : u ∈ Ico 0 t) : C.a < g u := by
    by_contra! h
    have ht_u : t ≤ u := csInf_le hbd ⟨⟨hu.1,hu.2.le.trans htQ.1.2⟩,h⟩
    exact hu.2.not_ge ht_u
  have htEq : g t = C.a := by
    apply le_antisymm htQ.2
    by_contra! h
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc' htQ.1.1 hg.continuousOn ⟨h.le,hstart.1⟩
    have hut : u < t := lt_of_le_of_ne hu.2 (fun hv => h.ne (hv ▸ he))
    exact (htLT u ⟨hu.1,hut⟩).ne' he
  have hUpper := A.modified_height_upper_barrier hOs hγ hstart.2
  refine ⟨t,⟨htQ.1.1,htQ.1.2.trans hT.2⟩,htEq,?_,htLT⟩
  intro u hu
  refine ⟨?_,hUpper u hu.1⟩
  rcases hu.2.lt_or_eq with h | h
  · exact (htLT u ⟨hu.1,h⟩).le
  · exact (h ▸ htEq).ge

end OriginalSupportedAscentField
/-- A supplied Lyapunov construction on arbitrary neighborhoods of the
closed original orbit now produces the actual complete whole-carrier
modified flow and its uniform first passage to the lower old height. -/
theorem exists_original_modified_flow_passage (X : OneCrossing C) {K : Set (W U)}
    (hK : IsCompact K) (hKΓ : closure (range X.gamma) ⊆ interior K)
    (hRoom : K ⊆ originalCancellationRoom D)
    (hLyapunov : ∀ O : Set (W U), IsOpen O → closure (range X.gamma) ⊆ O →
      ∃ L : W U → ℝ, ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ L ∧
        originalLyapunovBad C K L ⊆ O ∧
        ∀ x ∈ originalLyapunovBad C K L, mfderiv fiveModel 𝓘(ℝ,ℝ) L x ≠ 0) :
    ∃ (O : Set (W U)) (L : W U → ℝ) (A : OriginalSupportedAscentField C K O L)
      (Φ : W U → ℝ → W U), IsOpen O ∧ closure (range X.gamma) ⊆ O ∧
      OriginalNoReturn C K O ∧ (∀ x, Φ x 0 = x) ∧
      (∀ x, IsMIntegralCurve (Φ x) (toNativeField A.field)) ∧
      (∀ x s t, Φ x (t+s) = Φ (Φ x s) t) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞ (fun q : ℝ × W U => Φ q.2 q.1) ∧
      (∀ x t, (Φ x t ∈ range (bottom (U : Set P)) ↔ x ∈ range (bottom (U : Set P))) ∧
        (Φ x t ∈ range (top (U : Set P)) ↔ x ∈ range (top (U : Set P)))) ∧
      (∃ η : ℝ, 0 < η ∧ 2*η < C.b-C.a ∧
        ∀ x, S.f x ∈ Icc C.a (C.a+η) ∪ Icc (C.b-η) C.b →
          x ∉ A.changeSupport ∧ dfV fiveModel S.f A.field x = -1) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ x, S.f x ∈ Icc C.a C.b →
        ∃ t ∈ Icc 0 B, S.f (Φ x t) = C.a ∧
          (∀ u ∈ Icc 0 t, S.f (Φ x u) ∈ Icc C.a C.b) ∧
          ∀ u ∈ Ico 0 t, C.a < S.f (Φ x u) := by
  obtain ⟨O,hO,hΓO,hOK,ho,hphys,hnr⟩ := original_noReturn_room_in_compact X hKΓ hRoom
  obtain ⟨L,hL,hbad,hnz⟩ := hLyapunov O hO hΓO
  obtain ⟨A⟩ := exists_originalSupportedAscentField C hK hO ho hL hbad hnz
  obtain ⟨Φ,h0,hγ,hadd,hsm,hends,_⟩ := A.exists_complete_smooth_native_flow hphys
  have hcrit (x : W U) (hx : x ∈ ({C.p,C.q} : Finset (W U))) : x ∈ K := by
    apply interior_subset
    apply hKΓ
    rw [crossing_closure_range X]
    exact Or.inr (by simpa only [Finset.mem_insert,Finset.mem_singleton,mem_insert_iff,mem_singleton_iff] using hx)
  have hOs := ho.trans inter_subset_right
  obtain ⟨B,hB,hFirst⟩ := A.modified_first_lower_bounded hK hO hOK hOs hnr hL hcrit
  refine ⟨O,L,A,Φ,hO,hΓO,hnr,h0,hγ,hadd,hsm,fun x t => ⟨(hends x t).1,(hends x t).2.1⟩,
    A.modified_unit_height_collars hOs,B,hB,?_⟩
  intro x hx
  exact hFirst (hγ x) (by rw [h0]; exact hx)

end Poincare4D.B2S
