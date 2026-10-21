import NativeCrossingLocal
import NativeCrossingCompactExit

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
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
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
  (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
  (K : NativeFullCancelConsts C.data C.σ ε)
  (G : NativeGood C K hg hε hchart hlt)
local notation "k" => (parameters C K hg hε hchart hlt)


include hg hε hchart hlt K

include G

open NativeQChartFlowODETargets

def qPushWeight (y : Fin 5→ℝ) : ℝ :=
  CancelModel.βq (D.chart q hq).hk C.data.hkq K.δ K.τ C.σ y*
    CancelModel.ψq (D.chart q hq).hk C.data.hkq (k).uA (k).uB y

def qTransverseWeight (y : Fin 5→ℝ) : ℝ :=
  if (D.chart q hq).χ y∈(k).middle.orientedTube then
    (k).middle.β' ((D.chart q hq).χ y)*(k).middle.ψ' ((D.chart q hq).χ y) else 0

def lyapunovExceptionalSet (ρs : ℝ) : Set (CappedCylinder (U:Set P)) :=
  {x | x∈pClosedAnnulus C ρs ∧ (x∉(k).middle.orientedTube ∨ (k).middle.ζ x=0 ∨ K.δ'≤‖(k).middle.ζ x‖)}∪
  {x | x∈middle C K hg hε hchart hlt ∧ ((k).middle.ζ x=0 ∨ K.δ'≤‖(k).middle.ζ x‖)}∪
  {x | x∈NativeQPositiveFaceTargets.qPositiveRegion C K hg hε hchart hlt ∧
    (C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm x)=0 ∨
      NativeQPositiveFaceTargets.qNormProductSq C ((D.chart q hq).χ.symm x)=0 ∨
      (qPushWeight D F hg hp hq hε hchart hlt C K ((D.chart q hq).χ.symm x)=0 ∧
        qTransverseWeight D F hg hp hq hε hchart hlt C K ((D.chart q hq).χ.symm x)=0))}

def qProductRate (y : Fin 5→ℝ) : ℝ :=
  2*CancelModel.uq (D.chart q hq).hk C.data.hkq y*qAxialRate (k) y*‖posPart (D.chart q hq).hk y‖^2+
    CancelModel.uq (D.chart q hq).hk C.data.hkq y^2*(2*qPositiveRate (k) y*‖posPart (D.chart q hq).hk y‖^2)

def qKappa (y : Fin 5→ℝ) : ℝ :=
  (2*‖(k).middle.ζ ((D.chart q hq).χ y)‖^2+2*C.data.ν)/
    (‖(k).middle.ζ ((D.chart q hq).χ y)‖^2+2*C.data.ν)

theorem qProductRate_eq (y : Fin 5→ℝ) :
    qProductRate D F hg hp hq hε hchart hlt C K y=
      -2*(C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y*((k).mprime*qPushWeight D F hg hp hq hε hchart hlt C K y))*‖posPart (D.chart q hq).hk y‖^2-
      2*(2*((k).middle.lam*qTransverseWeight D F hg hp hq hε hchart hlt C K y)*qKappa D F hg hp hq hε hchart hlt C K y)*
        CancelModel.uq (D.chart q hq).hk C.data.hkq y^2*‖posPart (D.chart q hq).hk y‖^2 := by
  let u := CancelModel.uq (D.chart q hq).hk C.data.hkq y
  let v := ‖posPart (D.chart q hq).hk y‖^2
  let θ := ModelField.theta (k).rq y
  let push := (k).mprime*(CancelModel.βq (D.chart q hq).hk C.data.hkq K.δ K.τ C.σ y*
        CancelModel.ψq (D.chart q hq).hk C.data.hkq (k).uA (k).uB y)
  let z := (D.chart q hq).χ y
  let A := (k).middle.β z*(k).middle.ψ z
  let B := 2*((k).middle.lam*((k).middle.β' z*(k).middle.ψ' z))*
    ((2*‖(k).middle.ζ z‖^2+2*(k).middle.ν)/(‖(k).middle.ζ z‖^2+2*(k).middle.ν))
  have hσ : C.σ^2=1 := by rcases C.sigma_cases with h|h <;> rw [h] <;> norm_num
  have hm : 0≤(k).mprime := by
    have hp0 : 0<(k).rp := (D.chart p hp).hr₀
    have hq0 : 0<(k).rq := (D.chart q hq).hr₀
    dsimp [NativeCancelFieldAssembly.Parameters.mprime]
    positivity
  have hp0 : 0≤push := mul_nonneg hm (mul_nonneg
    (CancelModel.βq_nonneg _ _ y) (CancelModel.ψq_nonneg _ _ y))
  have hθ : 0≤θ := (ModelField.theta_pos (D.chart q hq).hr₀ y).le
  have hv : 0≤v := sq_nonneg _
  have hA : 0≤A := mul_nonneg ((k).middle.β_nonneg z) ((k).middle.ψ_nonneg z)
  have hB : 0≤B := by
    have hl : 0<(k).middle.lam := (CanonicalFullCancelConsts.middleParameters_lam_pos
      (C:=⟨C,K⟩) hg hε hchart hlt)
    have hn := (k).middle.hν
    dsimp [B]
    exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hl.le
      (mul_nonneg ((k).middle.β'_nonneg z) ((k).middle.ψ'_nonneg z)))) (div_nonneg (by positivity) (by positivity))
  have hax : qAxialRate k y=θ*u-C.σ*push+
      (if z∈(k).middle.orientedTube then -2*A*θ*u-B*(v/(u^2+v))*u else 0) := by
    rw [qAxialRate,NativeQPositiveFaceCore.uq_qModel D F hp hq hg hε hchart hlt C K y]
    rw [CancelModel.norm_negPart_sq (D.chart q hq).hk C.data.hkq]
    dsimp [u,v,θ,push,z,A,B,NativeMiddleField.Parameters.ζ]
    split_ifs <;> ring
  have hrq : (k).rq=(D.chart q hq).r₀ := rfl
  have hpr : qPositiveRate k y= -θ+
      (if z∈(k).middle.orientedTube then 2*A*θ-B*(u^2/(u^2+v)) else 0) := by
    unfold qPositiveRate
    split_ifs
    · rw [NativeQPositiveCoefficientTargets.qPositiveCoefficient,CancelModel.norm_negPart_sq (D.chart q hq).hk C.data.hkq]
      dsimp [u,v,θ,push,z,A,B,NativeMiddleField.Parameters.ζ]
      simp only [hrq]
      ring
    · simp [θ]
  have hBdef : 2*((k).middle.lam*qTransverseWeight D F hg hp hq hε hchart hlt C K y)*
      qKappa D F hg hp hq hε hchart hlt C K y=
      if z∈(k).middle.orientedTube then B else 0 := by
    unfold qTransverseWeight qKappa
    split_ifs
    · rfl
    · simp only [mul_zero,zero_mul]
  rw [hBdef]
  change 2*u*qAxialRate (k) y*v+u^2*(2*qPositiveRate (k) y*v)=
    -2*(C.σ*u*push)*v-2*(if z∈(k).middle.orientedTube then B else 0)*u^2*v
  rw [hax,hpr]
  by_cases hz : z∈(k).middle.orientedTube
  · simp only [ite_eq_left hz]
    by_cases hd : u^2+v=0
    · have hu0 : u=0 := by nlinarith [sq_nonneg u]
      simp only [hu0,mul_zero,zero_mul,zero_pow (by decide : 2≠0),add_zero,sub_self]
    · field_simp
      ring
  · simp only [ite_eq_right hz]
    ring

theorem middle_sheet_deriv0 (Φ : Flow ℝ (CappedCylinder (U:Set P)))
    (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    {z : CappedCylinder (U:Set P)} (hzM : z∈middle C K hg hε hchart hlt) :
    HasDerivAt (fun t=>sheetAxialDefect C ((k).middle.ζ (Φ t z)))
      (-(2*((k).middle.lam*(k).middle.β' z))*fderiv ℝ (sheetAxialDefect C) ((k).middle.ζ z) ((k).middle.ζ z)) 0 := by
  have hT := (k).middle.carrier_subset_orientedTube hg hzM.1
  have hzmd := TransverseField.mdifferentiableAt_ζ F hq hg hT.1
  have key : ∀ y,Φ 0 z=y →
      MDifferentiableAt fiveModel 𝓘(ℝ,EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))) (k).middle.ζ y →
      HasDerivAt (fun t=>(k).middle.ζ (Φ t z))
        ((NormedSpace.fromTangentSpace ((k).middle.ζ y))
          (mfderiv fiveModel 𝓘(ℝ,EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)))
            (k).middle.ζ y ((k).field y))) 0 := by
    rintro y rfl hy
    exact TransverseVelocity.hasDerivAt_comp_integralCurve' (hΦ z) hy
  have hd := key z (Φ.map_zero_apply z) hzmd
  rw [NativeMiddleNewFlowDerivatives.dζ_field D F hp hq hg hε hchart hlt ⟨C,K⟩
    hT hzM.2.1 hzM.2.2] at hd
  have hv := (middle_norm D F hg hp hq hε hchart hlt C K G hzM).trans_lt G.hδ'δ''
  have hF : HasFDerivAt (sheetAxialDefect C)
      (fderiv ℝ (sheetAxialDefect C) ((k).middle.ζ z)) ((k).middle.ζ (Φ 0 z)) := by
    rw [Φ.map_zero_apply]
    exact (hasFDerivAt_sheetAxialDefect D F hg hp hq hε hchart hlt C K G hv).differentiableAt.hasFDerivAt
  have hs := hF.comp_hasDerivAt (0:ℝ) hd
  rw [map_smul,smul_eq_mul] at hs
  exact hs

theorem exists_lyapunov_lt_middle (Φ : Flow ℝ (CappedCylinder (U:Set P)))
    (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field) {ρs : ℝ}
    {z : CappedCylinder (U:Set P)} (hz : z∈middle C K hg hε hchart hlt)
    (hlo : (k).middle.lo₂<g z) (hhi : g z<(k).middle.hi₁)
    (h0 : (k).middle.ζ z≠0) (hn : ‖(k).middle.ζ z‖<K.δ')
    (hcon : ∀ t : ℝ,0≤t → Φ t z∈crossingRegion C K hg hε hchart hlt ρs) :
    ∃ t : ℝ,0<t ∧ lyapunovFunction C K hg hε hchart hlt (Φ t z)<lyapunovFunction C K hg hε hchart hlt z := by
  have hd := middle_sheet_deriv0 D F hg hp hq hε hchart hlt C K G Φ hΦ hz
  have hβ : 0<(k).middle.β' z := CancelModel.cut_pos_of_lt (k).middle.two_sq_lt_δ'
    ((pow_lt_pow_iff_left₀ (norm_nonneg _) K.hδ'.le two_ne_zero).mpr hn)
  have hlam : 0<(k).middle.lam := CanonicalFullCancelConsts.middleParameters_lam_pos (C:=⟨C,K⟩) hg hε hchart hlt
  have hneg : -(2*((k).middle.lam*(k).middle.β' z))*fderiv ℝ (sheetAxialDefect C) ((k).middle.ζ z) ((k).middle.ζ z)<0 :=
    mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (by norm_num) (mul_pos hlam hβ)))
      (fderiv_sheet_self_pos D F hg hp hq hε hchart hlt C K G h0 (hn.trans G.hδ'δ''))
  have hdec := PFirstAxialEntry.eventually_lt_of_hasDerivAt_neg hneg hd
  have hO : Φ 0 z∈(k).middle.orientedTube∩{w | (k).middle.lo₂<g w ∧ g w<(k).middle.hi₁} := by
    rw [Φ.map_zero_apply]
    exact ⟨(k).middle.carrier_subset_orientedTube hg hz.1,hlo,hhi⟩
  have hmem : ∀ᶠ t in 𝓝[>] (0:ℝ),Φ t z∈(k).middle.orientedTube∩{w | (k).middle.lo₂<g w ∧ g w<(k).middle.hi₁} :=
    nhdsWithin_le_nhds ((hΦ z).continuous.continuousAt.preimage_mem_nhds
      ((((k).middle.isOpen_orientedTube hg).inter ((isOpen_lt continuous_const hg.continuous).inter
        (isOpen_lt hg.continuous continuous_const))).mem_nhds hO))
  obtain ⟨t,⟨hdecrease,htO⟩,ht⟩ := ((hdec.and hmem).and self_mem_nhdsWithin).exists
  rw [Φ.map_zero_apply] at hdecrease
  have htM := middle_of_crossing_between D F hg hp hq hε hchart hlt C K G (hcon t ht.le) htO.2.1 htO.2.2
  refine ⟨t,ht,?_⟩
  rw [lyapunov_of_middle D F hg hp hq hε hchart hlt C K G htM,lyapunov_of_middle D F hg hp hq hε hchart hlt C K G hz]
  exact hdecrease

theorem qPushWeight_nonneg (y : Fin 5→ℝ) : 0≤ qPushWeight D F hg hp hq hε hchart hlt C K y :=
  mul_nonneg (CancelModel.βq_nonneg _ _ _) (CancelModel.ψq_nonneg _ _ _)

theorem qTransverseWeight_nonneg (y : Fin 5→ℝ) : 0≤ qTransverseWeight D F hg hp hq hε hchart hlt C K y := by
  unfold qTransverseWeight
  split_ifs
  · exact mul_nonneg ((k).middle.β'_nonneg _) ((k).middle.ψ'_nonneg _)
  · exact le_rfl

theorem qKappa_pos (y : Fin 5→ℝ) : 0<qKappa D F hg hp hq hε hchart hlt C K y := by
  have hν := C.data.hν
  unfold qKappa
  exact div_pos (by positivity) (by positivity)

theorem qProductRate_neg (y : Fin 5→ℝ)
    (hu : 0<C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y)
    (hQ : 0<NativeQPositiveFaceTargets.qNormProductSq C y)
    (hw : qPushWeight D F hg hp hq hε hchart hlt C K y≠0 ∨
      qTransverseWeight D F hg hp hq hε hchart hlt C K y≠0) :
    qProductRate D F hg hp hq hε hchart hlt C K y<0 := by
  have hQ' : 0<CancelModel.uq (D.chart q hq).hk C.data.hkq y^2*‖posPart (D.chart q hq).hk y‖^2 := by
    simpa only [NativeQPositiveFaceTargets.qNormProductSq,CancelModel.norm_negPart_sq (D.chart q hq).hk C.data.hkq] using hQ
  have hpair : 0<CancelModel.uq (D.chart q hq).hk C.data.hkq y^2 ∧ 0<‖posPart (D.chart q hq).hk y‖^2 :=
    (mul_pos_iff.mp hQ').resolve_right (fun h=>(not_lt_of_ge (sq_nonneg _)) h.1)
  have hmp : 0<(k).mprime := by
    have hp0 : 0<(k).rp := (D.chart p hp).hr₀
    have hq0 : 0<(k).rq := (D.chart q hq).hr₀
    dsimp [NativeCancelFieldAssembly.Parameters.mprime]
    positivity
  have hlam : 0<(k).middle.lam := CanonicalFullCancelConsts.middleParameters_lam_pos (C:=⟨C,K⟩) hg hε hchart hlt
  have hκ := qKappa_pos D F hg hp hq hε hchart hlt C K G y
  have hwp := qPushWeight_nonneg D F hg hp hq hε hchart hlt C K G y
  have hwt := qTransverseWeight_nonneg D F hg hp hq hε hchart hlt C K G y
  have hu2 := hpair.1
  have hv2 := hpair.2
  have htwo : (0:ℝ)<2 := by norm_num
  have h1 : 0≤2*(C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y*((k).mprime*qPushWeight D F hg hp hq hε hchart hlt C K y))*‖posPart (D.chart q hq).hk y‖^2 :=
    mul_nonneg (mul_nonneg htwo.le (mul_nonneg hu.le (mul_nonneg hmp.le hwp))) hv2.le
  have hcoef : 0≤2*(2*((k).middle.lam*qTransverseWeight D F hg hp hq hε hchart hlt C K y)*qKappa D F hg hp hq hε hchart hlt C K y) :=
    mul_nonneg htwo.le (mul_nonneg (mul_nonneg htwo.le (mul_nonneg hlam.le hwt)) hκ.le)
  have h2 : 0≤2*(2*((k).middle.lam*qTransverseWeight D F hg hp hq hε hchart hlt C K y)*qKappa D F hg hp hq hε hchart hlt C K y)*
      CancelModel.uq (D.chart q hq).hk C.data.hkq y^2*‖posPart (D.chart q hq).hk y‖^2 :=
    mul_nonneg (mul_nonneg hcoef hu2.le) hv2.le
  rw [qProductRate_eq D F hg hp hq hε hchart hlt C K G y]
  rcases hw with hw|hw
  · have hwp0 : 0<qPushWeight D F hg hp hq hε hchart hlt C K y := lt_of_le_of_ne hwp hw.symm
    have h1p : 0<2*(C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y*((k).mprime*qPushWeight D F hg hp hq hε hchart hlt C K y))*‖posPart (D.chart q hq).hk y‖^2 :=
      mul_pos (mul_pos htwo (mul_pos hu (mul_pos hmp hwp0))) hv2
    linarith only [h1p,h2]
  · have hwt0 : 0<qTransverseWeight D F hg hp hq hε hchart hlt C K y := lt_of_le_of_ne hwt hw.symm
    have hcoefpos : 0<2*(2*((k).middle.lam*qTransverseWeight D F hg hp hq hε hchart hlt C K y)*qKappa D F hg hp hq hε hchart hlt C K y) :=
      mul_pos htwo (mul_pos (mul_pos htwo (mul_pos hlam hwt0)) hκ)
    have h2p : 0<2*(2*((k).middle.lam*qTransverseWeight D F hg hp hq hε hchart hlt C K y)*qKappa D F hg hp hq hε hchart hlt C K y)*
        CancelModel.uq (D.chart q hq).hk C.data.hkq y^2*‖posPart (D.chart q hq).hk y‖^2 :=
      mul_pos (mul_pos hcoefpos hu2) hv2
    linarith only [h1,h2p]


theorem sheetAxialDefect_smul_lt {v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))}
    (hv0 : v≠0) (hv : ‖v‖<G.δ'') {scale : ℝ} (ha : 0<scale) (ha1 : scale<1) :
    sheetAxialDefect C (scale • v)<sheetAxialDefect C v := by
  have hd : ∀ r∈Icc scale 1,HasDerivAt (fun t : ℝ=>sheetAxialDefect C (t • v))
      (fderiv ℝ (sheetAxialDefect C) (r • v) v) r := by
    intro r hr
    have hrv : ‖r • v‖<G.δ'' := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ha.le.trans hr.1)]
      exact (mul_le_of_le_one_left (norm_nonneg v) hr.2).trans_lt hv
    have h := (hasFDerivAt_sheetAxialDefect D F hg hp hq hε hchart hlt C K G hrv).comp_hasDerivAt
      r ((hasDerivAt_id r).smul_const v)
    rw [←(hasFDerivAt_sheetAxialDefect D F hg hp hq hε hchart hlt C K G hrv).fderiv] at h
    convert! h using 1
    simp only [one_smul]
  have hm : StrictMonoOn (fun t : ℝ=>sheetAxialDefect C (t • v)) (Icc scale 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc scale 1)
      (fun t ht=>(hd t ht).continuousAt.continuousWithinAt) ?_
    intro r hr
    rw [interior_Icc] at hr
    rw [(hd r (Ioo_subset_Icc_self hr)).deriv]
    have hrv : ‖r • v‖<G.δ'' := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ha.le.trans hr.1.le)]
      exact (mul_le_of_le_one_left (norm_nonneg v) hr.2.le).trans_lt hv
    have h := fderiv_sheet_self_pos D F hg hp hq hε hchart hlt C K G
      (smul_ne_zero (ha.trans hr.1).ne' hv0) hrv
    rw [map_smul,smul_eq_mul] at h
    exact pos_of_mul_pos_right h (ha.le.trans hr.1.le)
  simpa only [one_smul] using hm (left_mem_Icc.2 ha1.le) (right_mem_Icc.2 ha1.le) ha1

theorem sheetAxialDefect_pos {v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))}
    (hv0 : v≠0) (hv : ‖v‖<G.δ'') : 0<sheetAxialDefect C v := by
  have h := sheetAxialDefect_smul_lt D F hg hp hq hε hchart hlt C K G hv0 hv
    (scale:=1/2) (by norm_num) (by norm_num)
  linarith [sheetAxialDefect_nonneg D F hg hp hq hε hchart hlt C K ((1/2:ℝ) • v)]

end Poincare4D.NativeRelativeCriticalSwap.CrossingRegion
