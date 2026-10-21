import NativeCrossingRates

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CrossingRegion
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
open NativeLevelTransitionTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

open NativeCrossingRegionTargets
variable [T2Space P] {p q : CappedCylinder (U:Set P)}
  (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
  (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
  (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ} (hε : 0<ε)
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε< D.rm r hr^2)
  (hlt : g p+2*ε< g q) (C : CanonicalBufferCone D F hp hq ε)
  (K : NativeFullCancelConsts C.data C.σ ε)
  (G : NativeGood C K hg hε hchart hlt)
local notation "k" => (parameters C K hg hε hchart hlt)


include hg hε hchart hlt K


include G
open NativeQChartFlowODETargets


theorem qBall_height_lower {ρs : ℝ} {z : CappedCylinder (U:Set P)}
    (hzC : z∈crossingRegion C K hg hε hchart hlt ρs) (hz : z∈qBall C) : (k).middle.lo₂≤g z := by
  rcases hzC with (hA|hM)|hQ
  · exact False.elim (disjoint_left.mp (disjoint_pBall_qBall D F hg hp hq hε hchart hlt C K)
      (pClosedAnnulus_subset_pBall D F hp hq hε hchart C ρs hA) hz)
  · exact hM.2.1
  · exact (NativeQPositiveFaceCore.lo₂_lt_hi₁ D F hp hq hg hε hchart hlt C K G).le.trans
      (hi₁_le_of_qPositive D F hg hp hq hε hchart hlt C K G hQ)

theorem no_min_qBall {ρs : ℝ}
    (Φ : Flow ℝ (CappedCylinder (U:Set P))) (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    {z : CappedCylinder (U:Set P)} (hz : z∈qBall C)
    (hcon : ∀ t : ℝ,0≤t → Φ t z∈crossingRegion C K hg hε hchart hlt ρs)
    (hge : ∀ t : ℝ,g z≤g (Φ t z))
    (hconst : ∀ t : ℝ,lyapunovFunction C K hg hε hchart hlt (Φ t z)=lyapunovFunction C K hg hε hchart hlt z) : False := by
  let y := (D.chart q hq).χ.symm z
  let u := CancelModel.uq (D.chart q hq).hk C.data.hkq y
  have hcz : z∈crossingRegion C K hg hε hchart hlt ρs := by simpa only [Φ.map_zero_apply] using hcon 0 le_rfl
  have hb := qBall_inverse D F hg hp hq hε hchart hlt C K G hz
  have hmin : IsLocalMin (fun t=>g (Φ t z)) 0 := by
    filter_upwards [] with t
    simpa only [Φ.map_zero_apply] using hge t
  have hzero := hmin.hasDerivAt_eq_zero (height_deriv_q0 D F hg hp hq hε hchart hlt C K G Φ hΦ hz)
  change -u*qAxialRate (k) y+qPositiveRate (k) y*‖posPart (D.chart q hq).hk y‖^2=0 at hzero
  have hqneg := (NativeQPositiveLyapunovTargets.nativeQPositiveLyapunovTarget_proof D F hp hq hg hε hchart hlt ⟨C,K⟩).1 y hb.1
  have hσne : C.σ≠0 := by rcases C.sigma_cases with hs|hs <;> rw [hs] <;> norm_num
  by_cases hv : posPart (D.chart q hq).hk y=0
  · have hlo := qBall_height_lower D F hg hp hq hε hchart hlt C K G hcz hz
    have hax := NativeQAxisSignedVelocity.nativeQAxisSignedVelocityTarget_holds D F hp hq hg hε hchart hlt ⟨C,K⟩ y hb.1 hv
      (by
        change (k).middle.lo₂≤g ((D.chart q hq).χ y)
        rw [show (D.chart q hq).χ y=z from hb.2]
        exact hlo)
    change C.σ*qAxialRate (k) y<0 at hax
    have hax0 : qAxialRate (k) y≠0 := fun h=>by rw [h,mul_zero] at hax;exact lt_irrefl _ hax
    simp only [hv,norm_zero,zero_pow (by decide : 2≠0),mul_zero,add_zero,neg_mul,neg_eq_zero] at hzero
    have hu0 : u=0 := (mul_eq_zero.mp hzero).resolve_right hax0
    have hd := NativeQChartFlowODERecovery.nativeQChartFlowODETarget_holds
      D F hp hq hg hε hchart hlt ⟨C,K⟩ Φ hΦ z 0 (by simpa only [qBall,Φ.map_zero_apply] using hz)
    have hdu := hd.2.2.const_mul C.σ
    simp only [Φ.map_zero_apply] at hdu
    have hdec := PFirstAxialEntry.eventually_lt_of_hasDerivAt_neg hax hdu
    obtain ⟨d,hdpos,hmem⟩ := PAnnulusMiddleEntry.exists_Icc_curve_mem_open (hΦ z).continuous
      (s:=0) (isOpen_qBall D F hg hp hq hε hchart hlt C K G) (by simpa only [Φ.map_zero_apply] using hz)
    simp only [zero_add] at hmem
    obtain ⟨t,⟨htd,htdec⟩,ht⟩ := (((eventually_lt_nhds hdpos).filter_mono nhdsWithin_le_nhds).and hdec |>.and self_mem_nhdsWithin).exists
    have hball : ∀ s∈Icc 0 t,Φ s z∈qBall C := fun s hs=>hmem s ⟨hs.1,hs.2.trans htd.le⟩
    have hvt : posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (Φ t z))=0 := by
      by_contra hne
      obtain ⟨m,_,hm⟩ := q_positive_ray D F hg hp hq hε hchart hlt C K Φ hΦ z ht.le hball hne
      simp only [Φ.map_zero_apply] at hm
      change _=m • posPart (D.chart q hq).hk y at hm
      rw [hv,smul_zero] at hm
      exact hne hm
    simp only [Φ.map_zero_apply] at htdec
    change C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm (Φ t z))<C.σ*u at htdec
    rw [hu0,mul_zero] at htdec
    have hut : CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm (Φ t z))≠0 := by
      intro hh
      rw [hh,mul_zero] at htdec
      exact lt_irrefl _ htdec
    have hft := q_height D F hg hp hq hε hchart hlt C K G (hball t ⟨ht.le,le_rfl⟩)
    have hf0 := q_height D F hg hp hq hε hchart hlt C K G hz
    change g z=g q+(‖posPart (D.chart q hq).hk y‖^2-u^2)/2 at hf0
    rw [hv,hu0,norm_zero] at hf0
    rw [hvt,norm_zero] at hft
    have hsq := sq_pos_of_ne_zero hut
    nlinarith [hge t]
  · have hv2 : 0<‖posPart (D.chart q hq).hk y‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    by_cases hu0 : u=0
    · rw [hu0,neg_zero,zero_mul,zero_add] at hzero
      exact (mul_neg_of_neg_of_pos hqneg hv2).ne hzero
    have hσu : 0<C.σ*u := lt_of_le_of_ne
      ((q_data_of_crossing D F hg hp hq hε hchart hlt C K G hcz hz).2.resolve_left hv)
      (mul_ne_zero hσne hu0).symm
    have hQ : 0<NativeQPositiveFaceTargets.qNormProductSq C y := by
      rw [NativeQPositiveFaceTargets.qNormProductSq,CancelModel.norm_negPart_sq (D.chart q hq).hk C.data.hkq]
      exact mul_pos (sq_pos_of_ne_zero hu0) hv2
    by_cases hw : qPushWeight D F hg hp hq hε hchart hlt C K y=0 ∧ qTransverseWeight D F hg hp hq hε hchart hlt C K y=0
    · obtain ⟨hax,hpr⟩ := qRates_of_weights_zero D F hg hp hq hε hchart hlt C K hw.1 hw.2
      rw [hax,hpr] at hzero
      have hθ : 0<ModelField.theta (k).rq y := ModelField.theta_pos (D.chart q hq).hr₀ y
      have hsum : 0<u^2+‖posPart (D.chart q hq).hk y‖^2 := add_pos_of_nonneg_of_pos (sq_nonneg u) hv2
      have hn := mul_neg_of_neg_of_pos (neg_neg_of_pos hθ) hsum
      nlinarith only [hzero,hn]
    · have hne : qPushWeight D F hg hp hq hε hchart hlt C K y≠0 ∨ qTransverseWeight D F hg hp hq hε hchart hlt C K y≠0 := by
        by_cases hh : qPushWeight D F hg hp hq hε hchart hlt C K y=0
        · exact Or.inr (fun h=>hw ⟨hh,h⟩)
        · exact Or.inl hh
      obtain ⟨t,_,ht⟩ := exists_lyapunov_lt_qBall D F hg hp hq hε hchart hlt C K G Φ hΦ hz hσu hQ hne hcon
      rw [hconst t] at ht
      exact lt_irrefl _ ht

end Poincare4D.NativeRelativeCriticalSwap.CrossingRegion
