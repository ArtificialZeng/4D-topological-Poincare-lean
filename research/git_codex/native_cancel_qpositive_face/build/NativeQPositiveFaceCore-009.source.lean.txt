import NativeQPositiveFaceTarget
import NativeQHiFaceSignTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveFaceCore
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeCancelOutsideTargets
open NativeFullCancelConstsTargets NativeLevelTransitionTargets NativeCancelHdBTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance


open GoodCancelConsts NativeQRegionGeometryTargets NativeQPositiveFaceTargets
open NativeQChartFlowODETargets NativeQPositiveCoefficientTargets NativeTransverseFieldTargets NativeQChartZTargets

theorem antitoneOn_Icc_of_hasDerivAt_nonpos' {g g' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t) (hle : ∀ t ∈ Ioo a b, g' t ≤ 0) :
    AntitoneOn g (Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
  · intro t ht; exact (hd t ht).continuousAt.continuousWithinAt
  · intro t ht; exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hd t (Ioo_subset_Icc_self ht)).deriv]; exact hle t ht

theorem nonpos_of_deriv_le_mul {h h' : ℝ → ℝ} {K a b : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt h (h' t) t) (h0 : h a ≤ 0)
    (hK : ∀ t ∈ Icc a b, 0 ≤ h t → h' t ≤ K * h t) : ∀ t ∈ Icc a b, h t ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t₁, ht₁, hpos⟩ := hcon
  have hcont : ContinuousOn h (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  set S : Set ℝ := Icc a t₁ ∩ h ⁻¹' Iic 0 with hS
  have hScl : IsClosed S :=
    (hcont.mono (Icc_subset_Icc_right ht₁.2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset hScl inter_subset_left
  have haS : a ∈ S := ⟨left_mem_Icc.2 ht₁.1, h0⟩
  obtain ⟨hts, hts0⟩ := hSc.sSup_mem ⟨a, haS⟩
  set ts := sSup S with hts_def
  have hts0' : h ts ≤ 0 := hts0
  have hts1 : ts < t₁ := lt_of_le_of_ne hts.2 (fun h => by rw [h] at hts0'; linarith)
  have hgt : ∀ t ∈ Ioc ts t₁, 0 < h t := by
    intro t ht
    by_contra hle
    push Not at hle
    have hmem : t ∈ S := ⟨⟨hts.1.trans ht.1.le, ht.2⟩, hle⟩
    have := le_csSup hSc.bddAbove hmem
    linarith [ht.1]
  set φ : ℝ → ℝ := fun t => Real.exp (-K * t) * h t with hφ
  have hφd : ∀ t ∈ Icc ts t₁, HasDerivAt φ (Real.exp (-K * t) * (h' t - K * h t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => Real.exp (-K * t)) (Real.exp (-K * t) * (-K)) t := by
      have h0 : HasDerivAt (fun t : ℝ => -K * t) (-K) t := by
        simpa using (hasDerivAt_id t).const_mul (-K)
      exact (Real.hasDerivAt_exp (-K * t)).comp t h0
    have h2 := h1.mul (hd t ⟨hts.1.trans ht.1, ht.2.trans ht₁.2⟩)
    convert h2 using 1; ring
  have hanti : AntitoneOn φ (Icc ts t₁) := by
    refine antitoneOn_Icc_of_hasDerivAt_nonpos' hφd fun t ht => ?_
    have hpos' := hgt t ⟨ht.1, ht.2.le⟩
    have := hK t ⟨hts.1.trans ht.1.le, ht.2.le.trans ht₁.2⟩ hpos'.le
    have : 0 < Real.exp (-K * t) := Real.exp_pos _
    nlinarith
  have hle := hanti (left_mem_Icc.2 hts1.le) (right_mem_Icc.2 hts1.le) hts1.le
  simp only [hφ] at hle
  have e1 : 0 < Real.exp (-K * t₁) := Real.exp_pos _
  have e2 : 0 < Real.exp (-K * ts) := Real.exp_pos _
  nlinarith [mul_pos e1 hpos, mul_nonpos_iff.2 (Or.inl ⟨e2.le, hts0'⟩)]

section SameData
variable [T2Space P] {p q : CappedCylinder (U:Set P)}
  (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
  (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ} (hε : 0<ε)
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
  (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
  (K : NativeFullCancelConsts C.data C.σ ε)
local notation "k" => (GoodCancelConsts.parameters C K hg hε hchart hlt)

/-- The original q push, with the exact signed scalar and cutoff factors. -/
theorem uq_qModel (y : Fin 5→ℝ) :
    CancelModel.uq (D.chart q hq).hk C.data.hkq ((k).qModel y)=
      -(C.σ*(k).mprime*(CancelModel.βq (D.chart q hq).hk C.data.hkq K.δ K.τ C.σ y*
        CancelModel.ψq (D.chart q hq).hk C.data.hkq (k).uA (k).uB y)) := by
  exact CancelModel.uq_qPerturbationField _ _ _

/-- Both coefficients have the same theta/reversal part. Their transverse
parts cancel in the derivative of the norm product. -/
theorem rate_bounds (y : Fin 5→ℝ)
    (hu : 0≤C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y) :
    C.σ*qAxialRate k y≤ModelField.theta (k).rq y*(C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y) ∧
    2*CancelModel.uq (D.chart q hq).hk C.data.hkq y*qAxialRate k y*‖posPart (D.chart q hq).hk y‖^2+
      (CancelModel.uq (D.chart q hq).hk C.data.hkq y)^2*
        (2*qPositiveRate k y*‖posPart (D.chart q hq).hk y‖^2)≤0 := by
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
    rw [qAxialRate,uq_qModel D F hp hq hg hε hchart hlt C K y]
    rw [CancelModel.norm_negPart_sq (D.chart q hq).hk C.data.hkq]
    dsimp [u,v,θ,push,z,A,B,NativeMiddleField.Parameters.ζ]
    split_ifs <;> ring
  have hrq : (k).rq=(D.chart q hq).r₀ := rfl
  have hpr : qPositiveRate k y= -θ+
      (if z∈(k).middle.orientedTube then 2*A*θ-B*(u^2/(u^2+v)) else 0) := by
    unfold qPositiveRate
    split_ifs
    · rw [qPositiveCoefficient,CancelModel.norm_negPart_sq (D.chart q hq).hk C.data.hkq]
      dsimp [u,v,θ,push,z,A,B,NativeMiddleField.Parameters.ζ]
      simp only [hrq]
      ring
    · simp [θ]
  change C.σ*qAxialRate k y≤θ*(C.σ*u) ∧
    2*u*qAxialRate k y*v+u^2*(2*qPositiveRate k y*v)≤0
  rw [hax,hpr]
  have hpush : 0≤C.σ*u*push := mul_nonneg hu hp0
  by_cases hz : z∈(k).middle.orientedTube
  · simp only [ite_eq_left hz]
    have hden : 0≤u^2+v := add_nonneg (sq_nonneg _) hv
    have hdec : 0≤2*A*θ*(C.σ*u)+B*(v/(u^2+v))*(C.σ*u) := by positivity
    constructor
    · nlinarith [hσ]
    · by_cases hd : u^2+v=0
      · have hu0 : u=0 := by nlinarith [sq_nonneg u]
        simp [hu0]
      · have he : 2*u*(θ*u-C.σ*push+(-2*A*θ*u-B*(v/(u^2+v))*u))*v+
            u^2*(2*(-θ+(2*A*θ-B*(u^2/(u^2+v))))*v)=
            -2*(C.σ*u*push)*v-2*B*u^2*v := by field_simp; ring
        rw [he]
        have hbprod : 0≤B*u^2*v := by positivity
        nlinarith [mul_nonneg hpush hv]
  · simp only [ite_eq_right hz]
    constructor
    · nlinarith [hσ]
    · nlinarith [mul_nonneg hpush hv]

variable (G : NativeGood C K hg hε hchart hlt)

theorem positive_subset : qPositiveRegion C K hg hε hchart hlt⊆qRegion C K hg hε hchart hlt := by
  rintro x ⟨y,hy,rfl⟩
  exact ⟨y,⟨by linarith [hy.1,K.hδ],hy.2.1,hy.2.2.1⟩,rfl⟩

include G

theorem q_inverse {z : CappedCylinder (U:Set P)} (hz : z∈qRegion C K hg hε hchart hlt) :
    (D.chart q hq).χ.symm z∈qCoordinateRegion C K hg hε hchart hlt ∧
    morseNorm 5 ((D.chart q hq).χ.symm z)^2<3*ε ∧
    (D.chart q hq).χ ((D.chart q hq).χ.symm z)=z := by
  obtain ⟨y,hy,rfl⟩ := hz
  have geo := NativeQRegionGeometryRecovery.nativeQRegionGeometryTarget_proof D F hp hq hg hε hchart hlt C K G
  have hsq := geo.norm_sq_lt y hy
  have hR := ((k).norm_lt_rm_of_sq_lt_three_ε hq hsq).le.trans (D.hrm q hq).2
  rw [(D.chart q hq).χ.left_inv ((D.chart q hq).hsrc y hR)]
  exact ⟨hy,hsq,rfl⟩

/-- Actual interval estimate. The positive endpoint forces positive signed
axial coordinate on the whole segment; no sign or monotonicity certificate is
an input. The derivative is the real DS196/DS198 derivative of the given Φ. -/
theorem qNormProductSq_le_of_segment
    (Φ : Flow ℝ (CappedCylinder (U:Set P)))
    (hcurve : ∀ z, IsMIntegralCurve (fun t=>Φ t z) (k).field)
    {x : CappedCylinder (U:Set P)} {t : ℝ} (ht : 0≤t)
    (hall : ∀ s∈Icc 0 t, Φ s x∈qRegion C K hg hε hchart hlt)
    (hpos : 0<C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm (Φ t x))) :
    qNormProductSq C ((D.chart q hq).χ.symm (Φ t x))≤qNormProductSq C ((D.chart q hq).χ.symm x) := by
  let y := fun s : ℝ => (D.chart q hq).χ.symm (Φ s x)
  let u := fun s : ℝ => CancelModel.uq (D.chart q hq).hk C.data.hkq (y s)
  let v := fun s : ℝ => ‖posPart (D.chart q hq).hk (y s)‖^2
  have hb : ∀ s∈Icc 0 t, Φ s x∈(D.chart q hq).χ '' {z | morseNorm 5 z^2<3*ε} := by
    intro s hs
    obtain ⟨_,hsq,hχ⟩ := q_inverse D F hp hq hg hε hchart hlt C K G (hall s hs)
    exact ⟨y s,hsq,hχ⟩
  have hd := fun s hs => NativeQChartFlowODERecovery.nativeQChartFlowODETarget_holds
    D F hp hq hg hε hchart hlt ⟨C,K⟩ Φ hcurve x s (hb s hs)
  obtain ⟨M,hM⟩ := (isCompact_morseNorm_le (Real.sqrt (3*ε))).exists_bound_of_continuousOn
    (ModelField.continuous_theta (D.chart q hq).hr₀).continuousOn
  have hθ : ∀ s∈Icc 0 t, ModelField.theta (k).rq (y s)≤M := by
    intro s hs
    have hsq := (q_inverse D F hp hq hg hε hchart hlt C K G (hall s hs)).2.1
    have hm := hM (y s) (Real.le_sqrt_of_sq_le hsq.le)
    exact (le_abs_self _).trans hm
  have hsign : ∀ s∈Icc 0 t, 0<C.σ*u s := by
    intro s hs
    by_contra hn
    have h0 : C.σ*u s≤0 := not_lt.mp hn
    have hnpos := nonpos_of_deriv_le_mul (K:=M)
      (h:=fun r => C.σ*u r) (h':=fun r => C.σ*qAxialRate (k) (y r))
      (fun r hr => ((hd r ⟨hs.1.trans hr.1,hr.2⟩).2.2).const_mul C.σ) h0
      (fun r hr hu => ((rate_bounds D F hp hq hg hε hchart hlt C K (y r) hu).1).trans
        (mul_le_mul_of_nonneg_right (hθ r ⟨hs.1.trans hr.1,hr.2⟩) hu))
    exact not_le.mpr hpos (hnpos t ⟨hs.2,le_rfl⟩)
  have hder : ∀ s∈Icc 0 t, HasDerivAt (fun r => u r^2*v r)
      (2*u s*qAxialRate (k) (y s)*v s+u s^2*(2*qPositiveRate (k) (y s)*v s)) s := by
    intro s hs
    have H := ((hd s hs).2.2.fun_pow 2).mul (hd s hs).2.1
    convert H using 1
    dsimp [u,v,y]
    ring
  have hanti : AntitoneOn (fun r => u r^2*v r) (Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hder s (interior_subset hs)).hasDerivWithinAt) ?_
    intro s hs
    exact (rate_bounds D F hp hq hg hε hchart hlt C K (y s) (hsign s (interior_subset hs)).le).2
  have H := hanti ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht
  simpa only [u,v,y,qNormProductSq,CancelModel.norm_negPart_sq (D.chart q hq).hk C.data.hkq,
    Φ.map_zero_apply] using H


/-- The raw chart/gap buffers put the hi₁ face inside the real middle slab. -/
theorem lo₂_lt_hi₁ : (k).middle.lo₂<(k).middle.hi₁ := by
  have buf := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
  have h1 := buf.eta_left
  have h2 := buf.eta_right
  change bufferEta D hp hq ε<lowerEps D hp ε-(D.chart p hp).r₀^2/2 at h1
  change bufferEta D hp hq ε<upperEps D hq ε-(D.chart q hq).r₀^2/2 at h2
  change g p+C.data.γ+bufferEta D hp hq ε/4<g q-C.data.ν-bufferEta D hp hq ε/4
  rw [C.gamma_eq,C.nu_eq]
  dsimp only [lowerEps,upperEps] at h1 h2 ⊢
  have hη := buf.eta_pos
  change 0<bufferEta D hp hq ε at hη
  nlinarith only [h1,h2,hlt,hη]

/-- Actual old-flow q chart containment, derived only from raw height and
chart bounds. Used solely for the existing transverse-coordinate geometry. -/
theorem chart_segment_stay {y : Fin 5→ℝ} (hy : morseNorm 5 y^2<3*ε)
    (hband : g ((D.chart q hq).χ y)∈Ioo ((k).middle.c₁-(k).middle.η) ((k).middle.c₂+(k).middle.η)) :
    ∀ s∈uIcc 0 (g ((D.chart q hq).χ y)-(k).middle.c₂),
      F.flow s ((D.chart q hq).χ y)∈qChartBall D q hq := by
  have he₁ : ε/2<C.data.γ := by
    rw [C.gamma_eq]
    dsimp [lowerEps]
    nlinarith [sq_pos_of_pos (D.chart p hp).hr₀]
  have he₂ : ε/2<C.data.ν := by
    rw [C.nu_eq]
    dsimp [upperEps]
    nlinarith [sq_pos_of_pos (D.chart q hq).hr₀]
  have hηε : (k).middle.η<ε/2 := by
    have buf := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
    have hh := buf.eta_right
    change bufferEta D hp hq ε<upperEps D hq ε-(D.chart q hq).r₀^2/2 at hh
    change bufferEta D hp hq ε<ε/2
    dsimp only [upperEps] at hh
    nlinarith [sq_nonneg (D.chart q hq).r₀]
  exact NativeQChartZTargets.flow_segment_mem_qChartBall_of_raw
    (F:=F) (hq:=hq) hg hε (hchart q hq).2 he₁ he₂ hηε
    (show (k).middle.c₁=g p+C.data.γ from rfl)
    (show (k).middle.c₂=g q-C.data.ν from rfl) hlt hy hband

/-- Literal hi₁ face: sign supplied only by the explicit DS202 proposition;
the actual old-flow tube and orientation are proved here from raw geometry. -/
theorem hi₁_face
    (Hsign : NativeQHiFaceSignTargets.nativeQHiFaceSignTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b))
    {y : Fin 5→ℝ} (hy : y∈qCoordinateRegion C K hg hε hchart hlt)
    (hf : g ((D.chart q hq).χ y)=(k).middle.hi₁) :
    (k).uB≤C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y ∧
      (D.chart q hq).χ y∈(k).middle.orientedTube := by
  have hs := Hsign D F hp hq hg hε hchart hlt C K G
  have hsign := hs.2 y hy hf
  have hsq := (NativeQRegionGeometryRecovery.nativeQRegionGeometryTarget_proof
    D F hp hq hg hε hchart hlt C K G).norm_sq_lt y hy
  have hη := (k).middle.hη
  have hband : g ((D.chart q hq).χ y)∈Ioo ((k).middle.c₁-(k).middle.η) ((k).middle.c₂+(k).middle.η) := by
    rw [hf]
    have hl := lo₂_lt_hi₁ D F hp hq hg hε hchart hlt C K G
    change (k).middle.c₁+(k).middle.η/4<(k).middle.c₂-(k).middle.η/4 at hl
    constructor <;> dsimp only [NativeMiddleField.Parameters.hi₁] <;> linarith
  have hstay := chart_segment_stay D F hp hq hg hε hchart hlt C K G hsq hband
  have hT : (D.chart q hq).χ y∈nativeTransverseTube F hq
      ((k).middle.c₁-(k).middle.η) ((k).middle.c₂+(k).middle.η) (k).middle.c₂ :=
    ⟨hband,hstay _ right_mem_uIcc⟩
  have hσ0 : C.σ≠0 := by rcases C.sigma_cases with h|h <;> rw [h] <;> norm_num
  have hyR := ((k).norm_lt_rm_of_sq_lt_three_ε hq hsq).le.trans (D.hrm q hq).2
  have hsymm := (D.chart q hq).χ.left_inv ((D.chart q hq).hsrc y hyR)
  have hp : 0<C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y :=
    lt_of_lt_of_le (lt_trans (by linarith [K.hδ] : 0<2*K.δ) hs.1) hsign
  have hgq : g ((D.chart q hq).χ y)<g q := by
    rw [hf]
    change g q-C.data.ν-(k).middle.η/4<g q
    linarith [C.data.hν]
  have horient := (NativeQAxisGeometry.orientation_projection_iff F (hq:=hq) hg C.data.hkq hσ0
    ⟨(k).middle.hc₂ab.1.le,(k).middle.hc₂ab.2.le⟩ ((k).middle.hreg hband) hgq
    (by rw [(k).middle.hc₂]; linarith [(k).middle.hν]) hstay).1
      (by rwa [hsymm])
  exact ⟨hsign,hT,horient⟩

/-- On the actual transverse tube, coordinate-product transport identifies
the q norm product with the original ζ-normal quantity. -/
theorem qNormProductSq_eq_ζ {y : Fin 5→ℝ} (hy : morseNorm 5 y^2<3*ε)
    (hT : (D.chart q hq).χ y∈(k).middle.orientedTube) :
    ‖(k).middle.ζ ((D.chart q hq).χ y)‖^2*
      (2*C.data.ν+‖(k).middle.ζ ((D.chart q hq).χ y)‖^2)=qNormProductSq C y := by
  have hstay := chart_segment_stay D F hp hq hg hε hchart hlt C K G hy hT.1.1
  have hstayπ := NativeQScaleTargets.flow_segment_pi_mem_qChartBall F (hq:=hq) hstay
  have hyR := ((k).norm_lt_rm_of_sq_lt_three_ε hq hy).le.trans (D.hrm q hq).2
  have hsymm := (D.chart q hq).χ.left_inv ((D.chart q hq).hsrc y hyR)
  let w := nativeTransverseCoordinates F hq (k).middle.c₂ ((D.chart q hq).χ y)
  have hprod : ∀ i j, negPart (D.chart q hq).hk y i*posPart (D.chart q hq).hk y j=
      negPart (D.chart q hq).hk w i*posPart (D.chart q hq).hk w j := by
    intro i j
    have H := QChartTransport.product_w_eq F hq (k).middle.hν hT.1 hstayπ i j
    rwa [hsymm] at H
  have hQ : qNormProductSq C y=‖negPart (D.chart q hq).hk w‖^2*‖posPart (D.chart q hq).hk w‖^2 := by
    unfold qNormProductSq
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
      Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_pow,← mul_pow,hprod i j]
  have hw := TransverseField.normSq_negPart_w F hq hg (k).middle.hc₂ (k).middle.hreg (k).middle.hc₂ab hT.1
  rw [hQ,hw]
  change ‖(k).middle.ζ ((D.chart q hq).χ y)‖^2*(2*C.data.ν+‖(k).middle.ζ ((D.chart q hq).χ y)‖^2)=
    (‖(k).middle.ζ ((D.chart q hq).χ y)‖^2+2*C.data.ν)*‖(k).middle.ζ ((D.chart q hq).χ y)‖^2
  ring

end SameData

/-- Exact frozen raw q positive-region face consumer, with ONLY the DS202
pointwise sign proposition as an explicit temporary hypothesis. -/
theorem nativeQPositiveFaceTarget_of_hiFaceSign [T2Space P]
    (Hsign : NativeQHiFaceSignTargets.nativeQHiFaceSignTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
    nativeQPositiveFaceTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hp hq hg ε hε hchart hlt C K G
  dsimp only
  intro Φ hcurve x hx
  let k := GoodCancelConsts.parameters C K hg hε hchart hlt
  have hxQ := positive_subset D F hp hq hg hε hchart hlt C K hx
  obtain ⟨t,ht,hall,_hbefore,hface⟩ := NativeQRegionFirstFace.nativeQRegionFaceTarget_holds
    D F hp hq hg hε hchart hlt C K G Φ hcurve x hxQ
  refine ⟨t,ht,hall,?_⟩
  rcases hface with hface|hface
  · exact Or.inl hface
  · right
    obtain ⟨hy,hsq,hχ⟩ := q_inverse D F hp hq hg hε hchart hlt C K G (hall t ⟨ht,le_rfl⟩)
    obtain ⟨huB,hT⟩ := hi₁_face D F hp hq hg hε hchart hlt C K G Hsign hy (by rw [hχ];exact hface)
    rw [hχ] at hT
    have hpos : 0<C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm (Φ t x)) := by
      have hs := (Hsign D F hp hq hg hε hchart hlt C K G).1
      linarith [K.hδ]
    have hprod := qNormProductSq_le_of_segment D F hp hq hg hε hchart hlt C K G Φ hcurve ht hall hpos
    have hxbound : qNormProductSq C ((D.chart q hq).χ.symm x)≤qNormProductBound C K := by
      obtain ⟨y,hyp,rfl⟩ := hx
      have hyQ : y∈qCoordinateRegion C K hg hε hchart hlt :=
        ⟨by linarith [K.hδ,hyp.1],hyp.2.1,hyp.2.2.1⟩
      have hsq := (NativeQRegionGeometryRecovery.nativeQRegionGeometryTarget_proof
        D F hp hq hg hε hchart hlt C K G).norm_sq_lt y hyQ
      have hR := (k.norm_lt_rm_of_sq_lt_three_ε hq hsq).le.trans (D.hrm q hq).2
      rw [(D.chart q hq).χ.left_inv ((D.chart q hq).hsrc y hR)]
      exact hyp.2.2.2
    have hbound := hprod.trans hxbound
    have hid := qNormProductSq_eq_ζ D F hp hq hg hε hchart hlt C K G hsq (by rw [hχ];exact hT)
    rw [hχ] at hid
    have hζ : ‖k.middle.ζ (Φ t x)‖≤K.δ' := by
      by_contra hn
      have hlt : K.δ'<‖k.middle.ζ (Φ t x)‖ := not_le.mp hn
      have hs : K.δ'^2<‖k.middle.ζ (Φ t x)‖^2 :=
        (pow_lt_pow_iff_left₀ K.hδ'.le (norm_nonneg _) two_ne_zero).2 hlt
      have hm : 0<(‖k.middle.ζ (Φ t x)‖^2-K.δ'^2)*
          (2*C.data.ν+‖k.middle.ζ (Φ t x)‖^2+K.δ'^2) :=
        mul_pos (sub_pos.mpr hs) (by have := C.data.hν; positivity)
      dsimp only [qNormProductBound] at hbound
      nlinarith only [hid,hbound,hm]
    have hheight : g (Φ t x)∈Icc (k.middle.c₁-k.middle.η/2) (k.middle.c₂+k.middle.η/2) := by
      rw [hface]
      change k.middle.c₁-k.middle.η/2≤k.middle.c₂-k.middle.η/4 ∧
        k.middle.c₂-k.middle.η/4≤k.middle.c₂+k.middle.η/2
      have hLH := lo₂_lt_hi₁ D F hp hq hg hε hchart hlt C K G
      change k.middle.c₁+k.middle.η/4<k.middle.c₂-k.middle.η/4 at hLH
      constructor <;> linarith [k.middle.hη]
    have hcarrier : Φ t x∈k.middle.carrier :=
      (NativeMiddleCarrierCharacterization.mem_carrier_iff_of_mem_orientedTube
        D F hq k.middle hg (Φ t x) hT).2 ⟨hheight,hζ⟩
    refine ⟨hface,⟨hcarrier,?_,?_⟩,?_,hprod⟩
    · rw [hface]
      exact (lo₂_lt_hi₁ D F hp hq hg hε hchart hlt C K G).le
    · exact hface.le
    · exact ⟨(D.chart q hq).χ.symm (Φ t x),⟨hpos.le,hy.2.1,hy.2.2,hbound⟩,hχ⟩

#print axioms nativeQPositiveFaceTarget_of_hiFaceSign

end Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveFaceCore
