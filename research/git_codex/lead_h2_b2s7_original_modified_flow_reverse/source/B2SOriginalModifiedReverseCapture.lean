import B2SOriginalModifiedSignedCollar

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

/-- The same modified complete trajectory reaches the upper old height
in negative time, uniformly in its admitted starting point. -/
theorem modified_passes_upper_bounded (hK : IsCompact K) (hO : IsOpen O) (hOK : O ⊆ K)
    (hOs : O ⊆ S.f ⁻¹' Ioo C.a C.b) (hnr : OriginalNoReturn C K O)
    (hL : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ L)
    (hKcrit : ∀ p ∈ ({C.p,C.q} : Finset (W U)), p ∈ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ {γ : ℝ → W U}, IsMIntegralCurve γ (toNativeField A.field) →
      S.f (γ 0) ∈ Icc C.a C.b → ∃ t ∈ Icc 0 B, C.b ≤ S.f (γ (-t)) := by
  obtain ⟨B₀,hB₀,hOld⟩ := old_flow_passes_upper_of_avoids C (A.old_crit_in_changeSupport hKcrit)
  obtain ⟨B₁,hB₁,hDeparture⟩ := A.modified_reverse_departure_after_support_hit hK hO hOK hnr hL
  refine ⟨2*B₀+B₁,by linarith,?_⟩
  intro γ hγ hstart
  by_cases hhit : ∃ t ∈ Icc 0 B₀, γ (-t) ∈ A.changeSupport
  · obtain ⟨t₀,ht₀,ht₀J⟩ := hhit
    obtain ⟨s,hs,hsO,havoid⟩ := hDeparture hγ t₀ ht₀J
    have he := A.modified_reverse_eq_old_through_avoidance hγ (s:=s) (T:=s+B₀)
      (fun t ht => havoid t ht.1)
    have havoid' (u : ℝ) (hu : u ∈ Icc 0 B₀) : C.flow.flow (-u) (γ (-s)) ∉ A.changeSupport := by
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
  · have hv (t : ℝ) (ht : t ∈ Icc 0 B₀) : γ (-t) ∉ A.changeSupport := fun h => hhit ⟨t,ht,h⟩
    have he := A.modified_reverse_eq_old_through_avoidance hγ (s:=0) (T:=B₀)
      (fun t ht => hv t ⟨ht.1,ht.2.le⟩)
    have ha (t : ℝ) (ht : t ∈ Icc 0 B₀) : C.flow.flow (-t) (γ 0) ∉ A.changeSupport := by
      have hh := he t ht
      rw [sub_zero,neg_zero] at hh
      rw [← hh]
      exact hv t ht
    obtain ⟨t,ht,hend⟩ := hOld hstart ha
    have hh := he t ht
    rw [sub_zero,neg_zero] at hh
    exact ⟨t,⟨ht.1,by linarith [ht.2]⟩,hh.symm ▸ hend⟩

/-- The first exact negative-time upper hit of the same modified orbit.
Before this hit the trajectory remains in the original closed strip. -/
theorem modified_first_upper_bounded (hK : IsCompact K) (hO : IsOpen O) (hOK : O ⊆ K)
    (hOs : O ⊆ S.f ⁻¹' Ioo C.a C.b) (hnr : OriginalNoReturn C K O)
    (hL : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ L)
    (hKcrit : ∀ p ∈ ({C.p,C.q} : Finset (W U)), p ∈ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ {γ : ℝ → W U}, IsMIntegralCurve γ (toNativeField A.field) →
      S.f (γ 0) ∈ Icc C.a C.b → ∃ t ∈ Icc 0 B, S.f (γ (-t)) = C.b ∧
        (∀ u ∈ Icc 0 t, S.f (γ (-u)) ∈ Icc C.a C.b) ∧
        ∀ u ∈ Ico 0 t, S.f (γ (-u)) < C.b := by
  obtain ⟨B,hB,hPass⟩ := A.modified_passes_upper_bounded hK hO hOK hOs hnr hL hKcrit
  refine ⟨B,hB,?_⟩
  intro γ hγ hstart
  obtain ⟨T,hT,hend⟩ := hPass hγ hstart
  let g := fun t : ℝ => S.f (γ (-t))
  have hg : Continuous g := S.smooth.continuous.comp (hγ.continuous.comp continuous_neg)
  let Q := Icc 0 T ∩ g ⁻¹' Ici C.b
  have hQ : IsClosed Q := isClosed_Icc.inter (isClosed_Ici.preimage hg)
  have hne : Q.Nonempty := ⟨T,⟨hT.1,le_rfl⟩,hend⟩
  have hbd : BddBelow Q := ⟨0,fun u hu => hu.1.1⟩
  let t := sInf Q
  have htQ : t ∈ Q := hQ.csInf_mem hne hbd
  have htLT (u : ℝ) (hu : u ∈ Ico 0 t) : g u < C.b := by
    by_contra! h
    have ht_u : t ≤ u := csInf_le hbd ⟨⟨hu.1,hu.2.le.trans htQ.1.2⟩,h⟩
    exact hu.2.not_ge ht_u
  have htEq : g t = C.b := by
    apply le_antisymm _ htQ.2
    by_contra! h
    have hstart' : g 0 ≤ C.b := by simpa only [g,neg_zero] using hstart.2
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc htQ.1.1 hg.continuousOn ⟨hstart',h.le⟩
    have hut : u < t := lt_of_le_of_ne hu.2 (fun hv => h.ne' (hv ▸ he))
    exact (htLT u ⟨hu.1,hut⟩).ne he
  have hLower := (A.modified_strict_backward_above_level hOs hγ (Or.inl rfl) hstart.1).1
  refine ⟨t,⟨htQ.1.1,htQ.1.2.trans hT.2⟩,htEq,?_,htLT⟩
  intro u hu
  refine ⟨hLower u hu.1,?_⟩
  rcases hu.2.lt_or_eq with h | h
  · exact (htLT u ⟨hu.1,h⟩).le
  · exact (h ▸ htEq).le

end OriginalSupportedAscentField
end Poincare4D.B2S
