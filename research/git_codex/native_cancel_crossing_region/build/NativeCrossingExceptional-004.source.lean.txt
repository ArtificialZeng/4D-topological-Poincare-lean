import NativeCrossingStrict
import NativePBallMiddle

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

theorem rhoA_sq : C.data.ρA^2=2*C.data.γ-bufferEta D hp hq ε/2 := by
  have harg : 0< Real.sqrt (2*lowerEps D hp ε-bufferEta D hp hq ε/2) := by
    change 0< rhoA D hp hq ε
    rw [←C.rhoA_eq]
    exact C.data.rhoA_pos
  rw [C.rhoA_eq,C.gamma_eq,rhoA,Real.sq_sqrt (Real.sqrt_pos.mp harg).le]

theorem exists_lyapunov_lt_pClosedAnnulus {ρs : ℝ} (hAs : C.data.ρA≤ρs)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))) (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    {z : CappedCylinder (U:Set P)} (hz : z∈pClosedAnnulus C ρs)
    (hT : z∈(k).middle.orientedTube) (h0 : (k).middle.ζ z≠0) (hn : ‖(k).middle.ζ z‖< K.δ') :
    ∃ t : ℝ,0< t ∧ lyapunovFunction C K hg hε hchart hlt (Φ t z)< lyapunovFunction C K hg hε hchart hlt z := by
  have hpB := pClosedAnnulus_subset_pBall D F hp hq hε hchart C ρs hz
  have hpT := pBall_target D F hg hp hq hε hchart hlt C K hpB
  let y := (D.chart p hp).χ.symm z
  have hχ : (D.chart p hp).χ y=z := (D.chart p hp).χ.right_inv hpT
  have hsq : morseNorm 5 y^2<3*ε := pBall_inverse_sq D F hg hp hq hε hchart hlt C K hpB
  have hy0 : y≠0 := p_inverse_nonzero_of_crossing D F hg hp hq hε hchart hlt C K G hAs (Or.inl (Or.inl hz)) hpB
  have hyA : C.data.ρA≤ morseNorm 5 y := hAs.trans (pClosedAnnulus_inverse D F hp hq C hz).1
  have hA2 := rhoA_sq D F hg hp hq hε hchart hlt C K G
  have hN2 := pow_le_pow_left₀ C.data.rhoA_pos.le hyA 2
  have hform := LevelTransition.index_zero_level (hkp:=C.data.hkp) hp
    (((k).norm_lt_rm_of_sq_lt_three_ε hp hsq).le.trans (D.hrm p hp).2)
  rw [hχ] at hform
  have hlo₁ : (k).middle.lo₁≤ g z := by
    change g p+C.data.γ-bufferEta D hp hq ε/4≤ g z
    linarith
  have hhi₂ : g z≤(k).middle.hi₂ :=
    (height_le_lo₂_of_pClosedAnnulus D F hg hp hq hε hchart hlt C K G hz).trans
      ((NativeQPositiveFaceCore.lo₂_lt_hi₁ D F hp hq hg hε hchart hlt C K G).le.trans (k).middle.hi₁_lt_hi₂.le)
  have hψ : (k).middle.ψ' z=1 := CancelModel.plateau_eq_one (k).middle.outer_lo_lt (k).middle.outer_hi_lt hlo₁ hhi₂
  have hβ : 0<(k).middle.β' z := CancelModel.cut_pos_of_lt (k).middle.two_sq_lt_δ'
    ((pow_lt_pow_iff_left₀ (norm_nonneg _) K.hδ'.le two_ne_zero).mpr hn)
  obtain ⟨hrate,hderiv⟩ := PNormalizedDefect.nativePNormalizedDefectTarget_holds D F hg hp hq hε hchart hlt C K
  have hR := hrate y hsq hy0
  have hneq : CancelModel.axialDefectDeriv C.e₁ y (PChartFlowRates.actualPVelocity (k) y)≠0 := by
    intro hzero
    have hcl : (k).middle.β' z*(k).middle.ψ' z=0 ∨ (z∈(k).middle.orientedTube ∧ (k).middle.ζ z=0) := by
      simpa only [hχ,ite_eq_left hT] using (hR.2 hzero).2
    rcases hcl with hcl|hcl
    · rw [hψ,mul_one] at hcl
      exact hβ.ne' hcl
    · exact h0 hcl.2
  have hneg := lt_of_le_of_ne hR.1 hneq
  have hd := hderiv Φ hΦ z 0 (by simpa only [pBall,Φ.map_zero_apply] using hpB)
    (by simpa only [y,Φ.map_zero_apply] using hy0)
  simp only [Φ.map_zero_apply] at hd
  have hdec := PFirstAxialEntry.eventually_lt_of_hasDerivAt_neg hneg hd
  have hmem : ∀ᶠ t in 𝓝[>] (0:ℝ),Φ t z∈pBall C := nhdsWithin_le_nhds
    ((hΦ z).continuous.continuousAt.preimage_mem_nhds
      ((isOpen_pBall D F hg hp hq hε hchart hlt C K G).mem_nhds (by simpa only [pBall,Φ.map_zero_apply] using hpB)))
  obtain ⟨t,⟨hdec,hmem⟩,ht⟩ := ((hdec.and hmem).and self_mem_nhdsWithin).exists
  rw [Φ.map_zero_apply] at hdec
  refine ⟨t,ht,?_⟩
  rw [lyapunov_of_pBall D F hg hp hq hε hchart hlt C K hmem,lyapunov_of_pBall D F hg hp hq hε hchart hlt C K hpB]
  exact hdec

include G in
theorem qAxialDefect_lt_on_segment (Φ : Flow ℝ (CappedCylinder (U:Set P)))
    (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    (x : CappedCylinder (U:Set P)) {s t : ℝ} (hst : s≤ t)
    (hb : ∀ u∈Icc s t,Φ u x∈qBall C)
    (hσ : ∀ u∈Icc s t,posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (Φ u x))=0 ∨
      0≤ C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm (Φ u x)))
    (hQ0 : NativeQPositiveFaceTargets.qNormProductSq C ((D.chart q hq).χ.symm (Φ s x))≤
      NativeQPositiveFaceTargets.qNormProductBound C K)
    (hstrict : NativeQPositiveFaceTargets.qNormProductSq C ((D.chart q hq).χ.symm (Φ t x))<
      NativeQPositiveFaceTargets.qNormProductSq C ((D.chart q hq).χ.symm (Φ s x))) :
    qAxialDefect C ((D.chart q hq).χ.symm (Φ t x))< qAxialDefect C ((D.chart q hq).χ.symm (Φ s x)) := by
  let y := fun u : ℝ=>(D.chart q hq).χ.symm (Φ u x)
  have hanti := q_product_antitone D F hg hp hq hε hchart hlt C K Φ hΦ x hb hσ
  have hprod : NativeQPositiveFaceTargets.qNormProductSq C (y t)≤
      NativeQPositiveFaceTargets.qNormProductSq C (y s) := hanti (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst
  change sheetAxialDefect C (ζhat C (y t))< sheetAxialDefect C (ζhat C (y s))
  have hQpos : 0< NativeQPositiveFaceTargets.qNormProductSq C (y s) :=
    lt_of_le_of_lt (qNormProduct_nonneg D F hg hp hq hε hchart hlt C K (y t)) hstrict
  have hhat0 : ζhat C (y s)≠0 := fun h=>(ne_of_gt hQpos) ((ζhat_zero_iff D F hg hp hq hε hchart hlt C K (y s)).mp h)
  have hnorm := (norm_ζhat_le_δ' D F hg hp hq hε hchart hlt C K hQ0).trans_lt G.hδ'δ''
  by_cases hzero : NativeQPositiveFaceTargets.qNormProductSq C (y t)=0
  · rw [(ζhat_zero_iff D F hg hp hq hε hchart hlt C K (y t)).mpr hzero,
      sheetAxialDefect_zero D F hg hp hq hε hchart hlt C K]
    exact sheetAxialDefect_pos D F hg hp hq hε hchart hlt C K G hhat0 hnorm
  have hvfinal : posPart (D.chart q hq).hk (y t)≠0 := by
    intro hz
    apply hzero
    simp only [NativeQPositiveFaceTargets.qNormProductSq,hz,norm_zero,zero_pow (by decide : 2≠0),mul_zero]
  obtain ⟨m,hm,hv⟩ := q_positive_ray D F hg hp hq hε hchart hlt C K Φ hΦ x hst hb hvfinal
  change posPart (D.chart q hq).hk (y t)=m • posPart (D.chart q hq).hk (y s) at hv
  have hvs : posPart (D.chart q hq).hk (y s)≠0 := by
    intro hz
    rw [show posPart (D.chart q hq).hk (y s)=0 from hz,smul_zero] at hv
    exact hvfinal hv
  have hrt : 0< rζ C (y t) := by
    have hn := rζ_nonneg D F hg hp hq hε hchart hlt C K (y t)
    have hmul := rζ_mul D F hg hp hq hε hchart hlt C K (y t)
    apply lt_of_le_of_ne hn
    intro hz
    apply hzero
    rw [←hz,zero_mul] at hmul
    exact hmul.symm
  have hrle := rζ_mono D F hg hp hq hε hchart hlt C K hprod
  have hrs : 0< rζ C (y s) := hrt.trans_le hrle
  let α : ℝ := Real.sqrt (rζ C (y t))/Real.sqrt (rζ C (y s))
  have hα : 0<α := div_pos (Real.sqrt_pos.mpr hrt) (Real.sqrt_pos.mpr hrs)
  have hrlt : rζ C (y t)< rζ C (y s) := by
    unfold rζ
    have hpoly : C.data.ν^2+NativeQPositiveFaceTargets.qNormProductSq C (y t)<
        C.data.ν^2+NativeQPositiveFaceTargets.qNormProductSq C (y s) := by linarith
    have hsqrt := Real.sqrt_lt_sqrt (add_nonneg (sq_nonneg C.data.ν)
      (qNormProduct_nonneg D F hg hp hq hε hchart hlt C K (y t))) hpoly
    linarith
  have hα1 : α<1 := (div_lt_one (Real.sqrt_pos.mpr hrs)).mpr
    (Real.sqrt_lt_sqrt (rζ_nonneg D F hg hp hq hε hchart hlt C K (y t)) hrlt)
  have hhat : ζhat C (y t)=α • ζhat C (y s) := by
    unfold ζhat
    rw [hv,norm_smul,Real.norm_eq_abs,abs_of_pos hm,smul_smul,smul_smul]
    congr 1
    dsimp [α]
    have hn : ‖posPart (D.chart q hq).hk (y s)‖≠0 := norm_ne_zero_iff.mpr hvs
    have hs : Real.sqrt (rζ C (y s))≠0 := (Real.sqrt_pos.mpr hrs).ne'
    field_simp
  rw [hhat]
  exact sheetAxialDefect_smul_lt D F hg hp hq hε hchart hlt C K G hhat0 hnorm hα hα1


end Poincare4D.NativeRelativeCriticalSwap.CrossingRegion
