import B2CIntrinsicStripFlowR3b
import B2CActiveStripBandR3

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap DifferentialGeometry.Analysis.ODE

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P} {Z : RelTriad U}
  {D : BoundaryData Z} {A : AdmissibleInputR3 D} {S : AdmissibleState A} {p q : W U}

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

variable {J : B2CIntrinsicPairWindowR3b S p q} {G : B2CIntrinsicChartBackgroundR3b J}
  {E : B2CIntrinsicStripR3b G} (F : B2CIntrinsicFlowR3b E)

namespace B2CIntrinsicFlowR3b

theorem flow_neg_flow (x : W U) (t : ℝ) : F.flow (-t) (F.flow t x) = x := by
  rw [F.add,add_neg_cancel,F.initial]

theorem hasDerivAt_f_flow (x : W U) (t : ℝ) :
    HasDerivAt (fun s => S.val.f (F.flow s x)) (dfV fiveModel S.val.f E.V (F.flow t x)) t :=
  hasDerivAt_df_comp_integralCurve S.val.f
    (fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.val.smooth) E.V (F.integral x) t

theorem f_flow_antitone (x : W U) : Antitone (fun t => S.val.f (F.flow t x)) := by
  apply antitone_of_deriv_nonpos (fun t => (F.hasDerivAt_f_flow x t).differentiableAt)
  intro t
  rw [(F.hasDerivAt_f_flow x t).deriv]
  exact (E.rate _).2

private theorem intrinsic_derivative_of_eqOn_affine {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {l u k d x : ℝ} (hu : l < u) (hx : x ∈ Icc l u)
    (h : EqOn f (fun t => k + d * t) (Icc l u)) : deriv f x = d := by
  have hD : HasDerivAt (fun t => k + d * t) d x := by
    simpa using ((hasDerivAt_id x).const_mul d).const_add k
  have hd : HasDerivWithinAt f d (Icc l u) x :=
    hD.hasDerivWithinAt.congr (fun _ hy => h hy) (h hx)
  have hU := uniqueDiffOn_Icc hu _ hx
  have hf' : HasDerivWithinAt f (deriv f x) (Icc l u) x :=
    (hf x).hasDerivAt.hasDerivWithinAt
  exact (hf'.derivWithin hU).symm.trans (hd.derivWithin hU)

/-- A differentiable antitone function with unit slope on the whole closed
active interval cannot wait at either endpoint of that interval. -/
private theorem intrinsic_time_in_unit_segment {f : ℝ → ℝ}
    (hd : Differentiable ℝ f) (hm : Antitone f) {a b k : ℝ} (hab : a < b)
    (h : ∀ r ∈ Icc (k-b) (k-a), f r = k-r)
    {t : ℝ} (ht : f t ∈ Icc a b) : t ∈ Icc (k-b) (k-a) := by
  have hLU : k-b < k-a := sub_lt_sub_left hab _
  have hl : f (k-b) = b := by rw [h _ ⟨le_rfl,hLU.le⟩]; ring
  have hu : f (k-a) = a := by rw [h _ ⟨hLU.le,le_rfl⟩]; ring
  have slope (x : ℝ) (hx : x ∈ Icc (k-b) (k-a)) : deriv f x = -1 := by
    apply intrinsic_derivative_of_eqOn_affine hd hLU hx (k := k)
    intro r hr
    dsimp
    rw [h r hr]
    ring
  constructor
  · by_contra! hn
    have hFlat : EqOn f (fun r => b + 0 * r) (Icc t (k-b)) := by
      intro r hr
      have hlo := hm hr.2
      have hhi := hm hr.1
      rw [hl] at hlo
      simpa using le_antisymm (hhi.trans ht.2) hlo
    have hzero := intrinsic_derivative_of_eqOn_affine hd hn ⟨hn.le,le_rfl⟩ hFlat
    linarith [slope (k-b) ⟨le_rfl,hLU.le⟩]
  · by_contra! hn
    have hFlat : EqOn f (fun r => a + 0 * r) (Icc (k-a) t) := by
      intro r hr
      have hlo := hm hr.2
      have hhi := hm hr.1
      rw [hu] at hhi
      simpa using le_antisymm hhi (ht.1.trans hlo)
    have hzero := intrinsic_derivative_of_eqOn_affine hd hn ⟨le_rfl,hn.le⟩ hFlat
    linarith [slope (k-a) ⟨hLU.le,le_rfl⟩]

theorem agrees_on_active_side
    {x : W U} (hx : x ∈ A.side) (hxf : S.val.f x ∈ Icc J.a J.b) :
    ∀ t ∈ Icc (D.base x - J.b) (D.base x - J.a),
      F.flow t x ∈ A.side ∧ S.val.f (F.flow t x) = D.base x - t := by
  obtain ⟨L,hL₀,htrace,hint,htime⟩ := A.side_fiber x hx
  let I := Icc (D.base x - J.b) (D.base x - J.a)
  have h0a : 0 < J.a := A.δ_pos.trans J.a_in
  have hb1 : J.b < 1 := J.b_in.trans (by linarith [A.δ_pos])
  have hsub : I ⊆ Icc (D.base x-1) (D.base x) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hside (y : W U) (hy : y ∈ A.side) : y ∈ closure D.N ∩ Z.carrier :=
    b2c_side_in_fixed_carrier A.toPredecessor hy
  have hcl := b2c_field_eq_on_closed D.N S.val.V_smooth D.Vref_smooth S.val.V_fixed
  have hl (t : ℝ) (ht : t ∈ I) : S.val.f (L t) = D.base x - t :=
    (b2c_band_height_eq_closed S.val (hside _ (htrace (hsub ht))).1).trans (htime _ (hsub ht))
  have hL : IsMIntegralCurveOn (I := fiveModel) L E.V I := by
    intro t ht
    have hxs := hside _ (htrace (hsub ht))
    have hg : S.val.f (L t) ∈ Icc J.a J.b := by
      rw [hl t ht]
      exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
    rw [E.fixed _ ⟨⟨hxs.2,hg⟩,hxs.1⟩,hcl _ hxs.1]
    exact (hint t (hsub ht)).mono hsub
  have hxb : D.base x ∈ Icc J.a J.b := by
    rw [← b2c_band_height_eq_closed S.val (hside x hx).1]
    exact hxf
  have hz : (0 : ℝ) ∈ I := ⟨sub_nonpos.mpr hxb.2,sub_nonneg.mpr hxb.1⟩
  have hEq := b2c_integralCurveOn_Icc_eqOn (I := fiveModel)
    (E.smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞))
    hL ((F.integral x).isMIntegralCurveOn I) hz (hL₀.trans (F.initial x).symm)
  intro t ht
  have he : L t = F.flow t x := hEq ht
  rw [← he]
  exact ⟨htrace (hsub ht),hl _ ht⟩

theorem side_flow_in_active_band (hab : J.a < J.b)
    {x : W U} (hx : x ∈ A.side) (hxf : S.val.f x ∈ Icc J.a J.b) {t : ℝ}
    (ht : S.val.f (F.flow t x) ∈ Icc J.a J.b) : F.flow t x ∈ A.side := by
  have H := F.agrees_on_active_side hx hxf
  have hd : Differentiable ℝ (fun t => S.val.f (F.flow t x)) :=
    fun t => (F.hasDerivAt_f_flow x t).differentiableAt
  exact (H _ (intrinsic_time_in_unit_segment hd (F.f_flow_antitone x) hab
    (fun r hr => (H r hr).2) ht)).1

/-- Signed trajectories cannot hit the fixed side or leave the carrier
while their endpoints are in the closed active interval. -/
theorem preserves_active_room {x : W U} (hx : x ∈ originalCancellationRoom D)
    (hxa : S.val.f x ∈ Icc J.a J.b) {t : ℝ} (ht : S.val.f (F.flow t x) ∈ Icc J.a J.b) :
    F.flow t x ∈ originalCancellationRoom D := by
  have hAnti := F.f_flow_antitone x
  have hab := J.p_in.1.trans J.p_in.2
  have h0 : S.val.f (F.flow 0 x) ∈ Icc J.a J.b := by simpa only [F.initial] using hxa
  have hband (r : ℝ) (hr : r ∈ uIcc 0 t) : S.val.f (F.flow r x) ∈ Icc J.a J.b :=
    (show OrdConnected (Icc J.a J.b) by infer_instance).uIcc_subset h0 ht (hAnti.mapsTo_uIcc hr)
  have hnotside (r : ℝ) (hr : r ∈ uIcc 0 t) : F.flow r x ∉ A.side := by
    intro hside
    have hy : S.val.f (F.flow (-r) (F.flow r x)) ∈ Icc J.a J.b := by rwa [F.flow_neg_flow]
    have hs := F.side_flow_in_active_band hab hside (hband r hr) hy
    rw [F.flow_neg_flow] at hs
    exact hx.2 (b2c_side_in_fixed_carrier A.toPredecessor hs).1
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
    have hFr : F.flow r x ∈ frontier Z.carrier := ⟨subset_closure hC,hI⟩
    exact hnotside r hr
      (J.protected_active_side ⟨hC,hband r hr⟩ (subset_closure (A.frontier_in hFr)))
  have hxE : x ∈ E := ⟨0,left_mem_uIcc,F.initial x⟩
  have hE : E ⊆ interior Z.carrier := by
    rcases hc.subset_or_subset isOpen_interior hopen hdis hcover with hi | he
    · exact hi
    · exact ((he hxE) (interior_subset hx.1)).elim
  have hT := hE ⟨t,right_mem_uIcc,rfl⟩
  exact ⟨hT,fun hN => hnotside t right_mem_uIcc
    (J.protected_active_side ⟨interior_subset hT,ht⟩ hN)⟩

end B2CIntrinsicFlowR3b
end Poincare4D.B2S.StandaloneR3b
