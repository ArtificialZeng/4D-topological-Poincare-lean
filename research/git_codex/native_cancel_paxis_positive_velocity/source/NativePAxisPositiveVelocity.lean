import NativePAxisPositiveVelocityTarget

/-! Actual positive p-axis velocity, including the origin. Reference
CancelFlow1697--1774; the existing real axis inequality is reused. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PAxisPositiveVelocity
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
open CancelAxisTube NativeTransverseFieldTargets NativeLevelTransitionTargets
open NativePChartRadialDefect
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- The actual nonnormalized zero-defect set is the nonnegative axis,
including its origin. -/
theorem axis_of_radialDefect_zero (e : Fin 5→ℝ) (he : morseNorm 5 e=1)
    {y : Fin 5→ℝ} (hR : radialDefect e y=0) : y=morseNorm 5 y • e := by
  by_cases hy : y=0
  · simp [hy,morseNorm_zero]
  have hN := CancelModel.morseNorm_pos hy
  have ha : CancelModel.axial e y=morseNorm 5 y := by
    unfold radialDefect at hR
    nlinarith
  apply (CancelModel.axialDefect_eq_zero_iff he hy).1
  rw [CancelModel.axialDefect,ha,div_self hN.ne',sub_self]

/-- Strict positive actual p-velocity on the entire nonnegative axis up to
rhoB. No Good or desired zero-Z premise is needed for this stronger helper. -/
theorem axial_velocity_positive_of_axis
    {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    {y : Fin 5→ℝ} (hyB : morseNorm 5 y≤C.data.ρB)
    (hyax : y=morseNorm 5 y • C.e₁) :
    0<CancelModel.axial C.e₁ (PChartFlowRates.actualPVelocity
      (GoodCancelConsts.parameters C K hg hε hchart hlt) y) := by
  let k := GoodCancelConsts.parameters C K hg hε hchart hlt
  have buf := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
  dsimp only at buf
  have hη : 0<bufferEta D hp hq ε := buf.eta_pos
  have hηl : bufferEta D hp hq ε<C.data.γ-(D.chart p hp).r₀^2/2 := by
    rw [C.gamma_eq]
    exact buf.eta_left
  have hlo : C.data.lo=g p+C.data.γ-bufferEta D hp hq ε := by
    rw [C.lo_eq,C.gamma_eq]
  have hhi : C.data.hi=g q-C.data.ν+bufferEta D hp hq ε := by
    rw [C.hi_eq,C.nu_eq]
  have hreg : g ⁻¹' Ioo C.data.lo C.data.hi⊆F.regularFlowDomain (g q-C.data.ν) := by
    rw [C.lo_eq,C.hi_eq,C.nu_eq]
    intro x hx
    exact buf.tube_flow_domain ⟨hx.1.le,hx.2.le⟩
  have hc₁ : g p+C.data.γ∈Ioo C.data.lo C.data.hi := by
    rw [hlo,hhi]
    constructor <;> linarith [C.data.levels]
  have hc₂ : g q-C.data.ν∈Ioo C.data.lo C.data.hi := by
    rw [hlo,hhi]
    constructor <;> linarith [C.data.levels]
  have hyrm : morseNorm 5 y<D.rm p hp := hyB.trans_lt C.data.right
  have hlev : g ((D.chart p hp).χ y)=g p+morseNorm 5 y^2/2 :=
    LevelTransition.index_zero_level hp (hkp:=C.data.hkp) (hyrm.le.trans (D.hrm p hp).2)
  have hN0 : 0≤morseNorm 5 y := ModelField.morseNorm_nonneg y
  have hπ_of_band (hN : 0<morseNorm 5 y)
      (hb : g ((D.chart p hp).χ y)∈Ioo C.data.lo C.data.hi) :
      F.π (g q-C.data.ν) ((D.chart p hp).χ y)=(D.chart q hq).χ C.data.u₀ := by
    apply PBallNonzero.pb_pi_of_axis_band F hp hq hg C.data hreg hc₁ hN ?_ hyrm hb
    simpa only [C.e₁_eq] using hyax
  have hA2 : C.data.ρA^2=2*lowerEps D hp ε-bufferEta D hp hq ε/2 := by
    rw [C.rhoA_eq]
    unfold rhoA
    exact Real.sq_sqrt (by
      have hl : lowerEps D hp ε=((D.chart p hp).r₀^2/2+ε)/2 := rfl
      rw [C.gamma_eq,hl] at hηl
      rw [hl]
      nlinarith [sq_nonneg (D.chart p hp).r₀])
  have hB2 : C.data.ρB^2=2*lowerEps D hp ε+bufferEta D hp hq ε/2 := by
    rw [C.rhoB_eq]
    unfold rhoB
    exact Real.sq_sqrt (by
      have hl : lowerEps D hp ε=((D.chart p hp).r₀^2/2+ε)/2 := rfl
      rw [hl]
      nlinarith [sq_nonneg (D.chart p hp).r₀])
  have hN2 : morseNorm 5 y^2≤C.data.ρB^2 := pow_le_pow_left₀ hN0 hyB 2
  have hηle : bufferEta D hp hq ε≤(lowerEps D hp ε-(D.chart p hp).r₀^2/2)/2 := by
    have hm := min_le_left (lowerEps D hp ε-(D.chart p hp).r₀^2/2)
      (upperEps D hq ε-(D.chart q hq).r₀^2/2)
    unfold bufferEta
    linarith
  have hψsum : CancelModel.ψp C.data.ρA C.data.ρB y+
      k.middle.ψ ((D.chart p hp).χ y)=1 := by
    have hs := CancelModel.ψp_add_plateau (fp:=g p)
      (lo₁:=g p+C.data.γ-bufferEta D hp hq ε/4)
      (lo₂:=g p+C.data.γ+bufferEta D hp hq ε/4)
      (hi₁:=g q-C.data.ν-bufferEta D hp hq ε/4)
      (hi₂:=g q-C.data.ν+bufferEta D hp hq ε/4)
      (by linarith) (by linarith)
      (by rw [hA2,C.gamma_eq];ring) (by rw [hB2,C.gamma_eq];ring)
      (y:=y) (by
        have hl : lowerEps D hp ε=((D.chart p hp).r₀^2/2+ε)/2 := rfl
        have hu : upperEps D hq ε=((D.chart q hq).r₀^2/2+ε)/2 := rfl
        rw [C.nu_eq]
        rw [hl] at hB2 hηle
        rw [hu]
        linarith [(hchart p hp).1,(hchart q hq).1,sq_nonneg (D.chart q hq).r₀])
    rw [←hlev] at hs
    exact hs
  have hpp : CancelModel.ψp C.data.ρA C.data.ρB y=1-k.middle.ψ ((D.chart p hp).χ y) := by
    linarith
  have hβp : CancelModel.βp K.δ K.τ C.e₁ y=1 := by
    conv_lhs => rw [hyax]
    exact CancelModel.βp_smul_self C.e₁_unit K.hδ (by linarith [K.hδ])
  have hkA : k.ρA=C.data.ρA := by rw [C.rhoA_eq];rfl
  have hkB : k.ρB=C.data.ρB := by rw [C.rhoB_eq];rfl
  have hpM : k.pModel y=(k.mprime*CancelModel.ψp C.data.ρA C.data.ρB y) • C.e₁ := by
    change CancelModel.pPerturbationField k.mprime K.δ K.τ k.ρA k.ρB C.e₁ y=_
    rw [hkA,hkB]
    change (k.mprime*(CancelModel.βp K.δ K.τ C.e₁ y*CancelModel.ψp C.data.ρA C.data.ρB y)) • C.e₁=_
    rw [hβp,one_mul]
  have hmf : ModelField.modelField 0 k.rp y=-(ModelField.theta k.rp y • y) :=
    CancelModel.modelField_index_zero _ _
  have hθm : ModelField.theta k.rp y*morseNorm 5 y<k.mprime := by
    apply CancelModel.theta_mul_morseNorm_lt (D.chart p hp).hr₀
    change 3/(D.chart p hp).r₀<3/(D.chart p hp).r₀+3/(D.chart q hq).r₀+1
    have : 0<3/(D.chart q hq).r₀ := by
      have hrq := (D.chart q hq).hr₀
      positivity
    linarith
  by_cases hT : (D.chart p hp).χ y∈k.middle.orientedTube
  · have ht : (D.chart p hp).χ y∈nativeTransverseTube F hq C.data.lo C.data.hi (g q-C.data.ν) := by
      have ht := hT.1
      change (D.chart p hp).χ y∈nativeTransverseTube F hq
        (g p+C.data.γ-bufferEta D hp hq ε) (g q-C.data.ν+bufferEta D hp hq ε) (g q-C.data.ν) at ht
      rw [←hlo,←hhi] at ht
      exact ht
    have hN : 0<morseNorm 5 y := by
      have hx := ht.1.1
      rw [hlev,hlo] at hx
      by_contra hn
      have hn' : morseNorm 5 y=0 := le_antisymm (not_lt.1 hn) hN0
      rw [hn'] at hx
      nlinarith [sq_nonneg (D.chart p hp).r₀]
    have hπ := hπ_of_band hN ht.1
    have hz := PBallNonzero.pb_zeta_zero_of_pi F hp hq C.data hπ
    have hZ : nativeTransverseField F hq (g q-C.data.ν) C.data.ν ((D.chart p hp).χ y)=0 :=
      (TransverseField.Z_eq_zero_iff F hq hg C.data.hν rfl hreg k.middle.hc₂ab hc₂ ht).2 hz
    have hZv : k.pChartZ y=0 := by
      change mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (D.chart p hp).χ.symm ((D.chart p hp).χ y)
        (nativeTransverseField F hq (g q-C.data.ν) C.data.ν ((D.chart p hp).χ y))=0
      rw [hZ,map_zero]
    have hb : k.middle.β ((D.chart p hp).χ y)=1 := by
      change CancelModel.cut (K.δ^2) ((2*K.δ)^2)
        (‖nativeTransverseZeta F hq (g q-C.data.ν) ((D.chart p hp).χ y)‖^2)=1
      rw [hz,norm_zero]
      exact CancelModel.cut_eq_one (by nlinarith [K.hδ]) (by nlinarith [sq_nonneg K.δ])
    have hv : PChartFlowRates.actualPVelocity k y=
        (ModelField.theta k.rp y*morseNorm 5 y*(2*k.middle.ψ ((D.chart p hp).χ y)-1)+
          k.mprime*(1-k.middle.ψ ((D.chart p hp).χ y))) • C.e₁ := by
      rw [PChartFlowRates.actualPVelocity,ite_eq_left hT,hmf,hpM,hZv,hb,hpp]
      simp only [smul_zero,add_zero,one_mul]
      exact PBallNonzero.pb_axis_vec _ _ _ _ hyax
    change 0<CancelModel.axial C.e₁ (PChartFlowRates.actualPVelocity k y)
    rw [hv,CancelModel.axial_smul_self C.e₁_unit]
    exact CancelModel.axis_ineq_p (mul_pos (ModelField.theta_pos (D.chart p hp).hr₀ y) hN)
      hθm (k.middle.ψ_nonneg _) (k.middle.ψ_le_one _)
  · have hψ : k.middle.ψ ((D.chart p hp).χ y)=0 := by
      by_contra hψ
      have hm := k.middle.g_mem_of_ψ_ne_zero hψ
      have hb : g ((D.chart p hp).χ y)∈Ioo C.data.lo C.data.hi := by
        rw [hlo,hhi]
        change g p+C.data.γ-bufferEta D hp hq ε/4<g ((D.chart p hp).χ y) ∧
          g ((D.chart p hp).χ y)<g q-C.data.ν+bufferEta D hp hq ε/4 at hm
        constructor <;> linarith
      have hN : 0<morseNorm 5 y := by
        have hx := hb.1
        rw [hlev,hlo] at hx
        by_contra hn
        have hn' : morseNorm 5 y=0 := le_antisymm (not_lt.1 hn) hN0
        rw [hn'] at hx
        nlinarith [sq_nonneg (D.chart p hp).r₀]
      have hπ := hπ_of_band hN hb
      apply hT
      change (D.chart p hp).χ y∈nativeTransverseTube F hq
        (g p+C.data.γ-bufferEta D hp hq ε) (g q-C.data.ν+bufferEta D hp hq ε) (g q-C.data.ν) ∧
        0<C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq
          (nativeTransverseCoordinates F hq (g q-C.data.ν) ((D.chart p hp).χ y))
      constructor
      · refine ⟨?_,?_⟩
        · rw [←hlo,←hhi];exact hb
        · change F.π (g q-C.data.ν) ((D.chart p hp).χ y) ∈
            (D.chart q hq).χ '' {z | morseNorm 5 z<D.rm q hq}
          rw [hπ];exact ⟨C.data.u₀,C.data.u_mem,rfl⟩
      · unfold nativeTransverseCoordinates
        rw [hπ,(D.chart q hq).χ.left_inv ((D.chart q hq).hsrc C.data.u₀
          (C.data.u_mem.le.trans (D.hrm q hq).2))]
        exact C.sigma_forward
    have hpone : CancelModel.ψp C.data.ρA C.data.ρB y=1 := by rw [hψ] at hpp;simpa using hpp
    have hv : PChartFlowRates.actualPVelocity k y=
        (k.mprime-ModelField.theta k.rp y*morseNorm 5 y) • C.e₁ := by
      rw [PChartFlowRates.actualPVelocity,ite_eq_right hT,hmf,hpM,hpone]
      simp only [add_zero,mul_one]
      have hv := PBallNonzero.pb_axis_vec (ModelField.theta k.rp y) (morseNorm 5 y) k.mprime 0 hyax
      simpa only [mul_zero,sub_zero,zero_sub,one_mul,mul_one,zero_smul,add_zero,mul_neg_one,
        ←sub_eq_add_neg,add_comm] using hv
    change 0<CancelModel.axial C.e₁ (PChartFlowRates.actualPVelocity k y)
    rw [hv,CancelModel.axial_smul_self C.e₁_unit]
    linarith

/-- Exact raw same-C/K/Good zero-defect consumer, including the origin. -/
theorem nativePAxisPositiveVelocityTarget_holds :
    NativePAxisPositiveVelocityTargets.nativePAxisPositiveVelocityTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K _G k y hyB hR
  exact axial_velocity_positive_of_axis D F hg hp hq hε hchart hlt C K hyB
    (axis_of_radialDefect_zero C.e₁ C.e₁_unit hR)

#print axioms nativePAxisPositiveVelocityTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.PAxisPositiveVelocity
