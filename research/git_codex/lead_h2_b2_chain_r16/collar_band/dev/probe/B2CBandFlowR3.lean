import B2CStatementsR3
import B2CClosedIntervalFlow
import B2CCollarRegularR2
import NativeGradientFlowLaws

noncomputable section
set_option autoImplicit false
open Set Function Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}

omit [T2Space P] in
theorem b2c_band_height_eq_closed (S : MorseState D) :
    EqOn S.f D.base (closure D.N) :=
  closure_minimal S.fixed (isClosed_eq S.smooth.continuous D.smooth.continuous)

theorem b2c_field_eq_on_closed (N : Set (W U))
    {V V' : (x : W U) → TangentSpace fiveModel x}
    (hV : ContMDiff fiveModel fiveModel.tangent ∞
      (fun x => (⟨x,V x⟩ : TangentBundle fiveModel (W U))))
    (hV' : ContMDiff fiveModel fiveModel.tangent ∞
      (fun x => (⟨x,V' x⟩ : TangentBundle fiveModel (W U))))
    (hEq : ∀ x ∈ N, V x = V' x) : ∀ x ∈ closure N, V x = V' x := by
  let f (x : W U) : TangentBundle fiveModel (W U) := ⟨x,V x⟩
  let g (x : W U) : TangentBundle fiveModel (W U) := ⟨x,V' x⟩
  have hclosed : IsClosed {x | f x = g x} := isClosed_eq hV.continuous hV'.continuous
  have hsub : N ⊆ {x | f x = g x} := fun x hx => congrArg (fun v : TangentSpace fiveModel x =>
    (⟨x,v⟩ : TangentBundle fiveModel (W U))) (hEq x hx)
  intro x hx
  exact congrArg (fun q : TangentBundle fiveModel (W U) => (q.2 : Fin 5 → ℝ))
    (closure_minimal hsub hclosed hx)

variable (A : AdmissibleInputR3 D)

omit [T2Space P] in
theorem b2c_side_in_fixed_carrier : A.side ⊆ closure D.N ∩ Z.carrier := by
  rw [A.partition]
  exact subset_union_right

omit [T2Space P] in
theorem b2c_active_fixed_point_side
    {x : W U} (hx : x ∈ closure D.N ∩ Z.carrier)
    {a b : ℝ} (ha : A.δ < a) (hb : b < 1 - A.δ)
    (ht : S.f x ∈ Icc a b) : x ∈ A.side := by
  rw [A.partition] at hx
  rcases hx with (hl | hh) | hs
  · have h := A.low_height x hl
    rw [← b2c_band_height_eq_closed S
      (show x ∈ closure D.N ∩ Z.carrier by rw [A.partition]; exact Or.inl (Or.inl hl)).1] at h
    exact (not_lt_of_ge (ht.1.trans h) ha).elim
  · have h := A.high_height x hh
    rw [← b2c_band_height_eq_closed S
      (show x ∈ closure D.N ∩ Z.carrier by rw [A.partition]; exact Or.inl (Or.inr hh)).1] at h
    exact (not_lt_of_ge (h.trans ht.2) hb).elim
  · exact hs

variable {a b : ℝ} {crit : Finset (W U)}
  {G : GradientLikeStrip fiveModel S.f a b crit}

theorem b2c_flow_agrees_side_fiber (F : RelativeGradientFlow G)
    (hV : ∀ x ∈ D.N, G.V x = S.V x) {x : W U} (hx : x ∈ A.side) :
    ∀ t ∈ Icc (D.base x - 1) (D.base x),
      F.flow t x ∈ A.side ∧ S.f (F.flow t x) = D.base x - t := by
  obtain ⟨L,hL₀,htrace,hint,htime⟩ := A.side_fiber x hx
  have hcl := b2c_field_eq_on_closed D.N G.smooth D.Vref_smooth
    (fun y hy => (hV y hy).trans (S.V_fixed y hy))
  have hL : IsMIntegralCurveOn (I := fiveModel) L G.V (Icc (D.base x - 1) (D.base x)) := by
    intro t ht
    rw [hcl _ (b2c_side_in_fixed_carrier A (htrace ht)).1]
    exact hint t ht
  have hr := D.range x (b2c_side_in_fixed_carrier A hx).2
  have heq := b2c_integralCurveOn_Icc_eqOn (I := fiveModel)
    (G.smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)) hL
    ((F.integral x).isMIntegralCurveOn _) (show (0 : ℝ) ∈ Icc (D.base x - 1) (D.base x) from
      ⟨sub_nonpos.mpr hr.2,hr.1⟩) (hL₀.trans (F.initial x).symm)
  intro t ht
  have he : L t = F.flow t x := heq ht
  rw [← he]
  exact ⟨htrace ht,(b2c_band_height_eq_closed S (b2c_side_in_fixed_carrier A (htrace ht)).1).trans
    (htime t ht)⟩

theorem b2c_side_flow_in_active_band (F : RelativeGradientFlow G)
    (B : B2CStripBand A S G) {x : W U} (hx : x ∈ A.side) {t : ℝ}
    (ht : S.f (F.flow t x) ∈ Icc a b) : F.flow t x ∈ A.side := by
  have hr := D.range x (b2c_side_in_fixed_carrier A hx).2
  have ha : 0 < a := A.δ_pos.trans B.a_in
  have hb : b < 1 := B.b_in.trans (by linarith [A.δ_pos])
  have h := b2c_flow_agrees_side_fiber A F B.fixed hx
  have hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.f :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth
  have hant := F.f_flow_antitone hf x
  have ht₀ : D.base x - 1 ≤ t := by
    by_contra! hn
    have hh := hant hn.le
    dsimp only at hh
    rw [(h _ ⟨le_rfl,by linarith⟩).2,sub_sub_cancel] at hh
    exact (not_lt_of_ge (hh.trans ht.2)) hb
  have ht₁ : t ≤ D.base x := by
    by_contra! hn
    have hh := hant hn.le
    dsimp only at hh
    rw [(h _ ⟨by linarith,le_rfl⟩).2,sub_self] at hh
    exact (not_lt_of_ge (ht.1.trans hh)) ha
  exact (h _ ⟨ht₀,ht₁⟩).1

/-- A trajectory with both heights in the closed active band stays in the
same carrier room. The frontier is fixed and, in this band, belongs to the
side. Both time directions are needed for a finite signed sweep. -/
theorem b2c_flow_preserves_active_room (F : RelativeGradientFlow G)
    (B : B2CStripBand A S G) {x : W U} (hx : x ∈ originalCancellationRoom D)
    (hxa : S.f x ∈ Icc a b) {t : ℝ} (ht : S.f (F.flow t x) ∈ Icc a b) :
    F.flow t x ∈ originalCancellationRoom D := by
  have hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.f :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth
  have hAnti := F.f_flow_antitone hf x
  have h0 : S.f (F.flow 0 x) ∈ Icc a b := by simpa only [F.initial] using hxa
  have hband (r : ℝ) (hr : r ∈ uIcc 0 t) : S.f (F.flow r x) ∈ Icc a b :=
    (show OrdConnected (Icc a b) by infer_instance).uIcc_subset h0 ht
      (hAnti.mapsTo_uIcc hr)
  have hnotside (r : ℝ) (hr : r ∈ uIcc 0 t) : F.flow r x ∉ A.side := by
    intro hside
    have hy : S.f (F.flow (-r) (F.flow r x)) ∈ Icc a b := by
      rwa [F.flow_neg_flow]
    have hs := b2c_side_flow_in_active_band A F B hside hy
    rw [F.flow_neg_flow] at hs
    exact hx.2 (b2c_side_in_fixed_carrier A hs).1
  let E := (fun r => F.flow r x) '' uIcc 0 t
  have hc : IsPreconnected E := isPreconnected_uIcc.image _
    (F.smooth.comp (contMDiff_id.prodMk contMDiff_const)).continuous.continuousOn
  have hopen : IsOpen (Z.carrierᶜ) := Z.compact.isClosed.isOpen_compl
  have hdis : Disjoint (interior Z.carrier) (Z.carrierᶜ) :=
    disjoint_left.mpr (fun _ h h' => h' (interior_subset h))
  have hcover : E ⊆ interior Z.carrier ∪ Z.carrierᶜ := by
    rintro _ ⟨r,hr,rfl⟩
    by_cases hI : F.flow r x ∈ interior Z.carrier
    · exact Or.inl hI
    right
    intro hC
    have hFr : F.flow r x ∈ frontier Z.carrier :=
      ⟨subset_closure hC,hI⟩
    exact hnotside r hr (b2c_active_fixed_point_side A
      ⟨subset_closure (A.frontier_in hFr),hC⟩ B.a_in B.b_in (hband r hr))
  have hxE : x ∈ E := ⟨0,left_mem_uIcc,F.initial x⟩
  have hE : E ⊆ interior Z.carrier := by
    rcases hc.subset_or_subset isOpen_interior hopen hdis hcover with hi | he
    · exact hi
    · exact ((he hxE) (interior_subset hx.1)).elim
  have hT := hE ⟨t,right_mem_uIcc,rfl⟩
  refine ⟨hT,?_⟩
  intro hN
  exact hnotside t right_mem_uIcc
    (b2c_active_fixed_point_side A ⟨hN,interior_subset hT⟩ B.a_in B.b_in ht)

end Poincare4D.B2S
