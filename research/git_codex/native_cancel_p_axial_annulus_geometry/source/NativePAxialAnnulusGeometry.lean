import NativePAxialAnnulusGeometryTarget

/-! Actual p-axial annulus geometry. The cone is obtained from the same
K.hcone; no successful tube/plateau/sign conclusion is assumed. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PAxialAnnulusGeometry
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
open NativeTransverseFieldTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
  {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))} {ε : ℝ}

/-- Normalized small defect forces a genuinely positive axial component.
This is the literal finite-dimensional geometry of reference1367--1389. -/
theorem of_axialDefect_le (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε) {y : Fin 5→ℝ}
    (hy : C.data.ρA≤morseNorm 5 y) (hB : CancelModel.axialDefect C.e₁ y≤K.τ^2/4) :
    0<CancelModel.axial C.e₁ y ∧
    (1-K.τ^2/4)*morseNorm 5 y≤CancelModel.axial C.e₁ y ∧
    (1-K.τ^2/4)^2*morseNorm 5 y^2≤CancelModel.axial C.e₁ y^2 ∧
    CancelModel.perpSq C.e₁ y≤morseNorm 5 y^2*(2*(K.τ^2/4)) := by
  have hN : 0<morseNorm 5 y := C.data.rhoA_pos.trans_le hy
  have hb : K.τ^2/4≤1/16 := by linarith [K.hτ1]
  have h1b : 0<1-K.τ^2/4 := by linarith
  have ha : (1-K.τ^2/4)*morseNorm 5 y≤CancelModel.axial C.e₁ y := by
    have hdiv : 1-K.τ^2/4≤CancelModel.axial C.e₁ y/morseNorm 5 y := by
      unfold CancelModel.axialDefect at hB
      linarith
    exact (le_div_iff₀ hN).1 hdiv
  have hapos := (mul_pos h1b hN).trans_le ha
  have hsq := pow_le_pow_left₀ (mul_pos h1b hN).le ha 2
  rw [mul_pow] at hsq
  refine ⟨hapos,ha,hsq,?_⟩
  unfold CancelModel.perpSq
  nlinarith [mul_nonneg (sq_nonneg (K.τ^2/4)) (sq_nonneg (morseNorm 5 y))]

theorem βp_eq_one_of_axialDefect_le (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε) {y : Fin 5→ℝ}
    (hy : C.data.ρA≤morseNorm 5 y) (hB : CancelModel.axialDefect C.e₁ y≤K.τ^2/4) :
    CancelModel.βp K.δ K.τ C.e₁ y=1 := by
  obtain ⟨ha,-,hsq,hperp⟩ := of_axialDefect_le C K hy hB
  have hb : K.τ^2/4≤1/16 := by linarith [K.hτ1]
  have hb0 : 0≤K.τ^2/4 := by positivity
  have hhalf : 1/2≤(1-K.τ^2/4)^2 := by nlinarith
  have hhalfN : 1/2*morseNorm 5 y^2≤(1-K.τ^2/4)^2*morseNorm 5 y^2 :=
    mul_le_mul_of_nonneg_right hhalf (sq_nonneg _)
  have ht := mul_le_mul_of_nonneg_left (hhalfN.trans hsq) (sq_nonneg K.τ)
  apply CancelModel.βp_eq_one K.hδ
  · nlinarith [sq_nonneg K.δ]
  · linarith [K.hδ]

/-- The literal normalized strict cone premise of K is proved from small B;
the real whole oriented chart tube and real zeta bound are outputs. -/
theorem mem_data_tube_of_axialDefect_le (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε) {y : Fin 5→ℝ}
    (hyA : C.data.ρA≤morseNorm 5 y) (hyB : morseNorm 5 y≤C.data.ρB)
    (hB : CancelModel.axialDefect C.e₁ y≤K.τ^2/4) :
    (D.chart p hp).χ y∈C.data.orientedTube C.σ ∧
      ‖nativeTransverseZeta F hq (g q-C.data.ν) ((D.chart p hp).χ y)‖<K.δ' := by
  obtain ⟨ha,-,-,hperp⟩ := of_axialDefect_le C K hyA hB
  have hN : 0<morseNorm 5 y := C.data.rhoA_pos.trans_le hyA
  have hpos : 0<2*K.δ^2/C.data.ρA^2 := by
    have hd := K.hδ
    have hA := C.data.rhoA_pos
    positivity
  have hstrict : CancelModel.perpSq C.e₁ y<
      (K.τ^2+2*K.δ^2/C.data.ρA^2)*morseNorm 5 y^2 := by
    have hp := mul_pos hpos (sq_pos_of_pos hN)
    have ht := mul_nonneg (sq_nonneg K.τ) (sq_nonneg (morseNorm 5 y))
    nlinarith
  have hax : C.data.axial y=CancelModel.axial C.e₁ y := by
    simp only [CancelAxisTube.AxisData.axial,CancelModel.axial,CancelModel.dot,C.e₁_eq]
  apply K.hcone y hyA hyB
  · simpa only [CancelAxisTube.AxisData.perpSq,CancelModel.perpSq,hax] using hstrict
  · simpa only [hax] using ha

variable (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hε : 0<ε)
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
  (hlt : g p+2*ε<g q)

/-- Canonical closed-annulus geometry, in the SAME middle-field tube. -/
theorem annulus_geometry (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε) {y : Fin 5→ℝ}
    (hyA : C.data.ρA≤morseNorm 5 y) (hyB : morseNorm 5 y≤C.data.ρB)
    (hB : CancelModel.axialDefect C.e₁ y≤K.τ^2/4) :
    let k := GoodCancelConsts.parameters C K hg hε hchart hlt
    CancelModel.βp K.δ K.τ C.e₁ y=1 ∧
    (D.chart p hp).χ y∈k.middle.orientedTube ∧
    ‖k.middle.ζ ((D.chart p hp).χ y)‖<K.δ' := by
  obtain ⟨hT,hζ⟩ := mem_data_tube_of_axialDefect_le C K hyA hyB hB
  refine ⟨βp_eq_one_of_axialDefect_le C K hyA hB,?_,hζ⟩
  change (D.chart p hp).χ y∈nativeTransverseTube F hq
    (g p+C.data.γ-bufferEta D hp hq ε) (g q-C.data.ν+bufferEta D hp hq ε) (g q-C.data.ν) ∧
    0<C.σ*C.data.qUq (nativeTransverseCoordinates F hq (g q-C.data.ν) ((D.chart p hp).χ y))
  change (D.chart p hp).χ y∈nativeTransverseTube F hq C.data.lo C.data.hi (g q-C.data.ν) ∧ _ at hT
  rw [C.lo_eq,C.hi_eq] at hT
  rw [C.gamma_eq,C.nu_eq]
  rw [C.nu_eq] at hT
  exact hT

/-- The actual canonical amplitude dominates theta*N by a factor of three
on this annulus. DS189 supplies the honest theta*N^2 bound. -/
theorem theta_mul_norm_lt_third (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε) {y : Fin 5→ℝ}
    (hyA : C.data.ρA≤morseNorm 5 y) :
    let k := GoodCancelConsts.parameters C K hg hε hchart hlt
    ModelField.theta k.rp y*morseNorm 5 y<k.mprime/3 := by
  let k := GoodCancelConsts.parameters C K hg hε hchart hlt
  have hrp := (D.chart p hp).hr₀
  have hrq := (D.chart q hq).hr₀
  have hN := C.data.rhoA_pos.trans_le hyA
  have hrN : k.rp<morseNorm 5 y := C.data.left.trans_le hyA
  have hθ : 0<ModelField.theta k.rp y := ModelField.theta_pos hrp y
  have hθsq : ModelField.theta k.rp y*morseNorm 5 y^2≤1 :=
    NativeQPositiveCoefficientTargets.theta_mul_morseNorm_sq_le hrp y
  have hθNrp : (ModelField.theta k.rp y*morseNorm 5 y)*k.rp<1 := by
    have ht := mul_lt_mul_of_pos_left hrN (mul_pos hθ hN)
    nlinarith
  have hθinv : ModelField.theta k.rp y*morseNorm 5 y<1/k.rp :=
    (lt_div_iff₀ hrp).2 hθNrp
  have hthird : 1/k.rp<k.mprime/3 := by
    change 1/(D.chart p hp).r₀<(3/(D.chart p hp).r₀+3/(D.chart q hq).r₀+1)/3
    have hp3 : 3/(D.chart p hp).r₀=3*(1/(D.chart p hp).r₀) := by ring
    have hq3 : 0<3/(D.chart q hq).r₀ := by positivity
    rw [hp3]
    linarith
  exact hθinv.trans hthird

/-- Reference1989--2023, specialized to the literal actual p velocity.
The cutoff premise is the existing control at the SAME supplied rhoS. -/
theorem inner_sphere_dot_positive (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε) (ρs : ℝ)
    (hAs : C.data.ρA≤ρs) (hsB : ρs<C.data.ρB)
    (hcut : ∀ z : Fin 5→ℝ, morseNorm 5 z≤ρs →
      9/10≤CancelModel.ψp C.data.ρA C.data.ρB z)
    {y : Fin 5→ℝ} (hy : morseNorm 5 y=ρs)
    (hB : CancelModel.axialDefect C.e₁ y≤K.τ^2/4) :
    0<CancelModel.dot y (PChartFlowRates.actualPVelocity
      (GoodCancelConsts.parameters C K hg hε hchart hlt) y) := by
  let k := GoodCancelConsts.parameters C K hg hε hchart hlt
  have hyA : C.data.ρA≤morseNorm 5 y := hy ▸ hAs
  have hyB : morseNorm 5 y≤C.data.ρB := hy ▸ hsB.le
  have hN := C.data.rhoA_pos.trans_le hyA
  obtain ⟨ha,halin,-,-⟩ := of_axialDefect_le C K hyA hB
  obtain ⟨hβ,hT,-⟩ := annulus_geometry hg hε hchart hlt C K hyA hyB hB
  have hψ := hcut y hy.le
  have hθN := theta_mul_norm_lt_third hg hε hchart hlt C K hyA
  have hθ : 0<ModelField.theta k.rp y := ModelField.theta_pos (D.chart p hp).hr₀ y
  have hmp : 0<k.mprime := by
    have hp3 := div_pos (by norm_num : (0:ℝ)<3) (D.chart p hp).hr₀
    have hq3 := div_pos (by norm_num : (0:ℝ)<3) (D.chart q hq).hr₀
    change 0<3/(D.chart p hp).r₀+3/(D.chart q hq).r₀+1
    linarith
  have hkA : k.ρA=C.data.ρA := by rw [C.rhoA_eq];rfl
  have hkB : k.ρB=C.data.ρB := by rw [C.rhoB_eq];rfl
  have hpM : k.pModel y=(k.mprime*CancelModel.ψp C.data.ρA C.data.ρB y) • C.e₁ := by
    change CancelModel.pPerturbationField k.mprime K.δ K.τ k.ρA k.ρB C.e₁ y=_
    rw [hkA,hkB]
    change (k.mprime*(CancelModel.βp K.δ K.τ C.e₁ y*CancelModel.ψp C.data.ρA C.data.ρB y)) • C.e₁=_
    rw [hβ,one_mul]
  have hM : ModelField.modelField 0 k.rp y=-(ModelField.theta k.rp y•y) :=
    CancelModel.modelField_index_zero _ _
  have hc₂lh : k.middle.c₂∈Ioo (k.middle.c₁-k.middle.η) (k.middle.c₂+k.middle.η) :=
    ⟨by linarith [k.middle.hc,k.middle.hη],by linarith [k.middle.hη]⟩
  have hyrm : morseNorm 5 y<D.rm p hp := hyB.trans_lt C.data.right
  have hZsum : ∑ i,y i*k.pChartZ y i=0 :=
    CancelHdB.pChartZ_orth F hp hq hg k.middle.hν k.middle.hc₂ k.middle.hreg
      k.middle.hc₂ab hc₂lh C.data.hkp hyrm hT.1
  have hZ : CancelModel.dot y (k.pChartZ y)=0 := by
    rw [PBallNonzero.pb_dot_eq_sum]
    exact hZsum
  have hW : 0≤k.middle.β ((D.chart p hp).χ y)*k.middle.ψ ((D.chart p hp).χ y) :=
    mul_nonneg (k.middle.β_nonneg _) (k.middle.ψ_nonneg _)
  have hbound : ModelField.theta k.rp y*morseNorm 5 y^2<k.mprime/3*morseNorm 5 y := by
    have ht := mul_lt_mul_of_pos_right hθN hN
    nlinarith
  have hb : K.τ^2/4≤1/16 := by linarith [K.hτ1]
  have hA15 : 15/16*morseNorm 5 y≤CancelModel.axial C.e₁ y := by
    have hbN := mul_le_mul_of_nonneg_right hb hN.le
    nlinarith
  have hcA : k.mprime*(9/10)*(15/16*morseNorm 5 y)≤
      k.mprime*CancelModel.ψp C.data.ρA C.data.ρB y*CancelModel.axial C.e₁ y := by
    have hs := mul_le_mul hψ hA15 (by positivity) (CancelModel.ψp_nonneg y)
    have ht := mul_le_mul_of_nonneg_left hs hmp.le
    nlinarith
  have hθsq : 0≤ModelField.theta k.rp y*morseNorm 5 y^2 := by positivity
  change 0<CancelModel.dot y (PChartFlowRates.actualPVelocity k y)
  rw [PChartFlowRates.actualPVelocity,ite_eq_left hT,hM,hpM]
  simp only [CancelModel.dot_add_right,CancelModel.dot_smul_right,CancelModel.dot_neg_right,
    CancelModel.dot_self,hZ,mul_zero,add_zero,neg_neg]
  change 0< -(ModelField.theta k.rp y*morseNorm 5 y^2)+
    k.mprime*CancelModel.ψp C.data.ρA C.data.ρB y*CancelModel.axial C.e₁ y+
    2*(k.middle.β ((D.chart p hp).χ y)*k.middle.ψ ((D.chart p hp).χ y))*
      (ModelField.theta k.rp y*morseNorm 5 y^2)
  nlinarith [mul_nonneg hW hθsq,mul_pos hmp hN]

/-- Exact frozen target: all three actual conclusions with no Good input. -/
theorem nativePAxialAnnulusGeometryTarget_holds :
    nativePAxialAnnulusGeometryTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K k
  exact ⟨fun _ hy hB=>of_axialDefect_le C K hy hB,
    fun _ hyA hyB hB=>annulus_geometry hg hε hchart hlt C K hyA hyB hB,
    fun ρs hAs hsB hcut _ hy hB=>inner_sphere_dot_positive hg hε hchart hlt C K ρs hAs hsB hcut hy hB⟩

#print axioms nativePAxialAnnulusGeometryTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.PAxialAnnulusGeometry
