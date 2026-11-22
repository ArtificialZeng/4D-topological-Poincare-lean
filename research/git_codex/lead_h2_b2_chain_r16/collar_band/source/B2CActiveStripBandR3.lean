import B2CBandFlowR3

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {a b : ℝ} {crit : Finset (W U)} {G : GradientLikeStrip fiveModel S.f a b crit}

/-- Working-band version of the field clause. This asks for equality on the
closed protected region only during the closed working window. -/
structure B2CActiveStripBand (A : AdmissibleInputR3 D) (S : MorseState D)
    {a b : ℝ} {crit : Finset (W U)} (G : GradientLikeStrip fiveModel S.f a b crit) : Prop where
  a_in : A.δ < a
  b_in : b < 1 - A.δ
  fixed : ∀ x ∈ closure D.N ∩ Z.carrier, S.f x ∈ Icc a b → G.V x = S.V x
  defect_in : closure {x | S.f x ∈ Icc a b ∧ dfV fiveModel S.f G.V x ≠ -1} ⊆
    originalCancellationRoom D

theorem B2CStripBand.toActive {A : AdmissibleInputR3 D}
    (B : B2CStripBand A S G) : B2CActiveStripBand A S G :=
  ⟨B.a_in,B.b_in,(fun x hx _ => b2c_field_eq_on_closed D.N G.smooth S.V_smooth B.fixed x hx.1),
    B.defect_in⟩

private theorem derivative_of_eqOn_affine {f : ℝ → ℝ} (hf : Differentiable ℝ f)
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
private theorem active_time_in_unit_segment {f : ℝ → ℝ}
    (hd : Differentiable ℝ f) (hm : Antitone f) {a b k : ℝ} (hab : a < b)
    (h : ∀ r ∈ Icc (k-b) (k-a), f r = k-r)
    {t : ℝ} (ht : f t ∈ Icc a b) : t ∈ Icc (k-b) (k-a) := by
  have hLU : k-b < k-a := sub_lt_sub_left hab _
  have hl : f (k-b) = b := by rw [h _ ⟨le_rfl,hLU.le⟩]; ring
  have hu : f (k-a) = a := by rw [h _ ⟨hLU.le,le_rfl⟩]; ring
  have slope (x : ℝ) (hx : x ∈ Icc (k-b) (k-a)) : deriv f x = -1 := by
    apply derivative_of_eqOn_affine hd hLU hx (k := k)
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
    have hzero := derivative_of_eqOn_affine hd hn ⟨hn.le,le_rfl⟩ hFlat
    linarith [slope (k-b) ⟨le_rfl,hLU.le⟩]
  · by_contra! hn
    have hFlat : EqOn f (fun r => a + 0 * r) (Icc (k-a) t) := by
      intro r hr
      have hlo := hm hr.2
      have hhi := hm hr.1
      rw [hu] at hhi
      simpa using le_antisymm hhi (ht.1.trans hlo)
    have hzero := derivative_of_eqOn_affine hd hn ⟨le_rfl,hn.le⟩ hFlat
    linarith [slope (k-a) ⟨hLU.le,le_rfl⟩]

variable (A : AdmissibleInputR3 D)

theorem b2c_flow_agrees_on_active_side_segment (F : RelativeGradientFlow G)
    (B : B2CActiveStripBand A S G) (hab : a < b)
    {x : W U} (hx : x ∈ A.side) (hxf : S.f x ∈ Icc a b) :
    ∀ t ∈ Icc (D.base x - b) (D.base x - a),
      F.flow t x ∈ A.side ∧ S.f (F.flow t x) = D.base x - t := by
  obtain ⟨L,hL₀,htrace,hint,htime⟩ := A.side_fiber x hx
  let J := Icc (D.base x - b) (D.base x - a)
  have h0a : 0 < a := A.δ_pos.trans B.a_in
  have hb1 : b < 1 := B.b_in.trans (by linarith [A.δ_pos])
  have hsub : J ⊆ Icc (D.base x - 1) (D.base x) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hcl := b2c_field_eq_on_closed D.N S.V_smooth D.Vref_smooth S.V_fixed
  have hl (t : ℝ) (ht : t ∈ J) : S.f (L t) = D.base x - t :=
    (b2c_band_height_eq_closed S (b2c_side_in_fixed_carrier A (htrace (hsub ht))).1).trans
      (htime _ (hsub ht))
  have hL : IsMIntegralCurveOn (I := fiveModel) L G.V J := by
    intro t ht
    have hxs := b2c_side_in_fixed_carrier A (htrace (hsub ht))
    have hg : S.f (L t) ∈ Icc a b := by
      rw [hl t ht]
      exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
    rw [B.fixed _ hxs hg,hcl _ hxs.1]
    exact (hint t (hsub ht)).mono hsub
  have hxb : D.base x ∈ Icc a b := by
    rw [← b2c_band_height_eq_closed S (b2c_side_in_fixed_carrier A hx).1]
    exact hxf
  have hz : (0 : ℝ) ∈ J := ⟨sub_nonpos.mpr hxb.2,sub_nonneg.mpr hxb.1⟩
  have hEq := b2c_integralCurveOn_Icc_eqOn (I := fiveModel)
    (G.smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞))
    hL ((F.integral x).isMIntegralCurveOn J) hz (hL₀.trans (F.initial x).symm)
  intro t ht
  have he : L t = F.flow t x := hEq ht
  rw [← he]
  exact ⟨htrace (hsub ht),hl _ ht⟩

theorem b2c_side_flow_in_active_band_local (F : RelativeGradientFlow G)
    (B : B2CActiveStripBand A S G) (hab : a < b)
    {x : W U} (hx : x ∈ A.side) (hxf : S.f x ∈ Icc a b) {t : ℝ}
    (ht : S.f (F.flow t x) ∈ Icc a b) : F.flow t x ∈ A.side := by
  have H := b2c_flow_agrees_on_active_side_segment A F B hab hx hxf
  have hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.f :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth
  have hd : Differentiable ℝ (fun t => S.f (F.flow t x)) :=
    fun t => (F.hasDerivAt_f_flow hf x t).differentiableAt
  exact (H _ (active_time_in_unit_segment hd (F.f_flow_antitone hf x) hab
    (fun r hr => (H r hr).2) ht)).1

/-- A trajectory with both heights in the closed active band stays in the
same carrier room. The frontier is fixed and, in this band, belongs to the
side. Both time directions are needed for a finite signed sweep. -/
theorem b2c_flow_preserves_active_room_local (F : RelativeGradientFlow G)
    (B : B2CActiveStripBand A S G) (hab : a < b) {x : W U} (hx : x ∈ originalCancellationRoom D)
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
    have hs := b2c_side_flow_in_active_band_local A F B hab hside (hband r hr) hy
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
