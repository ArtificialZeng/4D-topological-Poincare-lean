import B2SOriginalModifiedFlowQuantitative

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

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
variable {K O : Set (W U)} {L : W U → ℝ} {X : OneCrossing C}

namespace OriginalSupportedAscentField

variable (A : OriginalSupportedAscentField C K O L)

/-- Once an actual modified trajectory visits the change support, the
quantitative compact exit and the original no-return pair force it to
leave the support permanently within one uniform duration. -/
theorem modified_departure_after_support_hit (hK : IsCompact K) (hO : IsOpen O) (hOK : O ⊆ K)
    (hnr : OriginalNoReturn C K O) (hL : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ L) :
    ∃ B : ℝ, 0 < B ∧
      ∀ {γ : ℝ → W U}, IsMIntegralCurve γ (toNativeField A.field) →
      ∀ t₀, γ t₀ ∈ A.changeSupport →
      ∃ s ∈ Ioc t₀ (t₀+B), γ s ∈ O ∧ ∀ t, s ≤ t → γ t ∉ A.changeSupport := by
  obtain ⟨B,hB,hExit⟩ := A.modified_compact_exit_bound hK hL
  refine ⟨B,hB,?_⟩
  intro γ hγ t₀ ht₀
  obtain ⟨t₁,ht₁,ht₁K⟩ := hExit hγ t₀ (hOK (A.support_in ht₀))
  have ht₁J : γ t₁ ∉ A.changeSupport := fun h => ht₁K (hOK (A.support_in h))
  have hJ : IsClosed A.changeSupport := A.relative_support.1.isClosed
  let I := Icc t₀ t₁ ∩ γ ⁻¹' A.changeSupport
  have hI : IsClosed I := isClosed_Icc.inter (hJ.preimage hγ.continuous)
  have hIne : I.Nonempty := ⟨t₀,⟨le_rfl,ht₁.1.le⟩,ht₀⟩
  have hIbd : BddAbove I := ⟨t₁,fun t ht => ht.1.2⟩
  let u := sSup I
  have huI : u ∈ I := hI.csSup_mem hIne hIbd
  have hut : u < t₁ := lt_of_le_of_ne huI.1.2 (fun h => ht₁J (h ▸ huI.2))
  have havoid₁ (t : ℝ) (ht : u < t) (ht' : t ≤ t₁) : γ t ∉ A.changeSupport := by
    intro hj
    exact ht.not_ge (le_csSup hIbd ⟨⟨huI.1.1.trans ht.le,ht'⟩,hj⟩)
  have hpre : γ ⁻¹' O ∈ 𝓝[>] u :=
    nhdsWithin_le_nhds ((hO.preimage hγ.continuous).mem_nhds (A.support_in huI.2))
  obtain ⟨s,hsO,hsI⟩ := Filter.nonempty_of_mem (inter_mem hpre (Ioo_mem_nhdsGT hut))
  have hs : s ∈ Ioc t₀ (t₀+B) := ⟨huI.1.1.trans_lt hsI.1,hsI.2.le.trans ht₁.2⟩
  refine ⟨s,hs,hsO,?_⟩
  intro t hst htJ
  have ht₁t : t₁ < t := lt_of_not_ge (fun h => havoid₁ _ (hsI.1.trans_le hst) h htJ)
  let J := Icc t₁ t ∩ γ ⁻¹' A.changeSupport
  have hJc : IsClosed J := isClosed_Icc.inter (hJ.preimage hγ.continuous)
  have hJne : J.Nonempty := ⟨t,⟨ht₁t.le,le_rfl⟩,htJ⟩
  have hJbd : BddBelow J := ⟨t₁,fun v hv => hv.1.1⟩
  let v := sInf J
  have hvJ : v ∈ J := hJc.csInf_mem hJne hJbd
  have hav : ∀ r ∈ Ico s v, γ r ∉ A.changeSupport := by
    intro r hr hrJ
    rcases le_or_gt r t₁ with hr₁ | hr₁
    · exact havoid₁ r (hsI.1.trans_le hr.1) hr₁ hrJ
    · have hrv : v ≤ r := csInf_le hJbd ⟨⟨hr₁.le,hr.2.le.trans hvJ.1.2⟩,hrJ⟩
      exact hr.2.not_ge hrv
  have he := A.modified_eq_old_through_avoidance hγ hav
  have he₁ := he t₁ ⟨hsI.2.le,hvJ.1.1⟩
  have hev := he v ⟨hsI.2.le.trans hvJ.1.1,le_rfl⟩
  have hnr' := hnr (γ s) hsO (t₁-s) (v-s)
    (sub_nonneg.2 hsI.2.le) (sub_le_sub_right hvJ.1.1 s)
    (by simpa only [← he₁] using ht₁K)
  exact hnr' (hev ▸ A.support_in hvJ.2)

end OriginalSupportedAscentField

/-- Construct the actual original inner no-return room for any admitted
compact Lyapunov neighborhood whose interior contains the original orbit. -/
theorem original_noReturn_room_in_compact (X : OneCrossing C) {K : Set (W U)}
    (hKΓ : closure (range X.gamma) ⊆ interior K)
    (hK : K ⊆ originalCancellationRoom D) :
    ∃ O : Set (W U), IsOpen O ∧ closure (range X.gamma) ⊆ O ∧ O ⊆ K ∧
      O ⊆ originalCancellationRoom D ∩ S.f ⁻¹' Ioo C.a C.b ∧
      (∀ x ∈ O, nativeModel.IsInteriorPoint x) ∧ OriginalNoReturn C K O := by
  let G := interior K ∩ {x : W U | nativeModel.IsInteriorPoint x} ∩ S.f ⁻¹' Ioo C.a C.b
  have hG : IsOpen G := (isOpen_interior.inter (nativeModel.isOpen_interior (n:=∞) (by simp))).inter
    (isOpen_Ioo.preimage S.smooth.continuous)
  have hΓG : closure (range X.gamma) ⊆ G := fun x hx =>
    ⟨⟨hKΓ hx,crossing_closure_physical_interior X x hx⟩,original_closedOrbit_strictBand X hx⟩
  obtain ⟨O,hO,hΓO,_,hcl,hNR⟩ := originalCrossingNoReturn_holds X hG hΓG
  have hOG : O ⊆ G := subset_closure.trans (hcl.trans inter_subset_left)
  have hGK : G ⊆ K := fun _ hx => interior_subset hx.1.1
  exact ⟨O,hO,hΓO,hOG.trans hGK,fun x hx => ⟨hK (hGK (hOG hx)),(hOG hx).2⟩,
    fun x hx => (hOG hx).1.2, fun x hx s t hs hst hout =>
      hNR x hx s t hs hst (fun h => hout (hGK h.1))⟩

end Poincare4D.B2S
