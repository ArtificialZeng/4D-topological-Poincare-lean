import NativeQAxisGeometry

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQAxisNonzero
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets NativeQChartZTargets NativeQAxisGeometry
open CanonicalCancelConsts CancelBufferCone CancelAxisTube NativeCancelOutsideTargets
open NativeQAxisNonzeroTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- The actual canonical field is nonzero on the WHOLE q-ball axis. -/
theorem nativeQAxisNonzeroTarget_holds [T2Space P] :
    nativeQAxisNonzeroTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  unfold nativeQAxisNonzeroTarget
  intro p q D F hp hq hg ε hε hchart hlt C
  dsimp only
  intro y hy hv
  let k := canonicalFieldParameters D F hp hq hg hε hchart hlt C
  let B := C.cone.data
  let η := bufferEta D hp hq ε
  let x := (D.chart q hq).χ y
  change k.field x≠0
  have buf := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
  dsimp only at buf
  have hνe : B.ν=upperEps D hq ε := C.cone.nu_eq
  have hγe : B.γ=lowerEps D hp ε := C.cone.gamma_eq
  have hν : 0<B.ν := B.hν
  have hγ : 0<B.γ := B.hγ
  have hη : 0<η := buf.eta_pos
  have hνε : B.ν<ε := by rw [hνe];exact buf.eps_right.2.1
  have hγε : B.γ<ε := by rw [hγe];exact buf.eps_left.2.1
  have hηr : η<B.ν-(D.chart q hq).r₀^2/2 := by rw [hνe];exact buf.eta_right
  have hηl : η<B.γ-(D.chart p hp).r₀^2/2 := by rw [hγe];exact buf.eta_left
  have hclt : g p+B.γ<g q-B.ν := B.levels
  have hsl : a<g p+B.γ-η := by rw [hγe];exact buf.strip_left
  have hsr : g q-B.ν+η<b := by rw [hνe];exact buf.strip_right
  have hlo : B.lo=g p+B.γ-η := by
    change C.cone.data.lo=g p+C.cone.data.γ-η
    rw [C.cone.lo_eq,C.cone.gamma_eq]
  have hhi : B.hi=g q-B.ν+η := by
    change C.cone.data.hi=g q-C.cone.data.ν+η
    rw [C.cone.hi_eq,C.cone.nu_eq]
  have hreg : g ⁻¹' Ioo (g p+B.γ-η) (g q-B.ν+η)⊆F.regularFlowDomain (g q-B.ν) :=
    k.middle.hreg
  have hab : g q-B.ν∈Ioo a b := ⟨by linarith,by linarith⟩
  have hlh : g q-B.ν∈Ioo (g p+B.γ-η) (g q-B.ν+η) := ⟨by linarith,by linarith⟩
  have hhiq : g q-B.ν+η<g q := by linarith [sq_nonneg (D.chart q hq).r₀]
  have hσ : C.cone.σ=1 ∨ C.cone.σ=-1 := C.cone.sigma_cases
  have hσne : C.cone.σ≠0 := by rcases hσ with h|h <;> rw [h] <;> norm_num
  have hσsq : C.cone.σ*C.cone.σ=1 := by rcases hσ with h|h <;> rw [h] <;> norm_num
  have hyrm : morseNorm 5 y<D.rm q hq := k.norm_lt_rm_of_sq_lt_three_ε hq hy
  have hyR := hyrm.le.trans (D.hrm q hq).2
  have hsymm : (D.chart q hq).χ.symm x=y := (D.chart q hq).χ.left_inv ((D.chart q hq).hsrc y hyR)
  have hfx : g x=g q-CancelModel.uq (D.chart q hq).hk B.hkq y^2/2 := by
    dsimp only [x]
    rw [(D.chart q hq).hnorm y hyR,morseNormalForm_split,hv,norm_zero,
      CancelModel.norm_negPart_sq (D.chart q hq).hk B.hkq]
    ring
  have hTiff : x∈k.middle.orientedTube ↔ x∈B.orientedTube C.cone.σ := by
    change (g x∈Ioo (g p+B.γ-η) (g q-B.ν+η) ∧
      F.π (g q-B.ν) x∈qChartBall D q hq) ∧
      0<C.cone.σ*CancelModel.uq (D.chart q hq).hk B.hkq (nativeTransverseCoordinates F hq (g q-B.ν) x) ↔ _
    unfold AxisData.orientedTube
    rw [hlo,hhi]
    rfl
  have hγhalf : ε/2<B.γ := by
    rw [hγe]
    dsimp [lowerEps]
    nlinarith [sq_pos_of_pos (D.chart p hp).hr₀]
  have hνhalf : ε/2<B.ν := by
    rw [hνe]
    dsimp [upperEps]
    nlinarith [sq_pos_of_pos (D.chart q hq).hr₀]
  have hηhalf : η<ε/2 := by
    have hm := min_le_right (lowerEps D hp ε-(D.chart p hp).r₀^2/2)
      (upperEps D hq ε-(D.chart q hq).r₀^2/2)
    dsimp [η,bufferEta,lowerEps,upperEps] at *
    nlinarith [sq_pos_of_pos (D.chart q hq).hr₀]
  have stay_of_band (hb : g x∈Ioo (g p+B.γ-η) (g q-B.ν+η)) :
      ∀ s∈uIcc 0 (g x-(g q-B.ν)), F.flow s x∈qChartBall D q hq :=
    flow_segment_mem_qChartBall_of_raw F hq hg hε (hchart q hq).2
      hγhalf hνhalf hηhalf rfl rfl hlt hy hb
  have horient (hb : g x∈Ioo (g p+B.γ-η) (g q-B.ν+η)) :
      (0<C.cone.σ*CancelModel.uq (D.chart q hq).hk B.hkq y) ↔
        0<C.cone.σ*CancelModel.uq (D.chart q hq).hk B.hkq (nativeTransverseCoordinates F hq (g q-B.ν) x) := by
    have H := orientation_projection_iff F hq hg B.hkq hσne ⟨hab.1.le,hab.2.le⟩
      (hreg hb) (hb.2.trans hhiq) (by linarith : g q-B.ν<g q) (stay_of_band hb)
    rwa [hsymm] at H
  have hUA : k.uA=Real.sqrt (2*B.ν-η/2) := by
    rw [hνe]
    rfl
  have hUB : k.uB=Real.sqrt (2*B.ν+η/2) := by
    rw [hνe]
    rfl
  have hUAarg : 0<2*B.ν-η/2 := by linarith [sq_nonneg (D.chart q hq).r₀]
  have hUA0 : 0<k.uA := by rw [hUA];exact Real.sqrt_pos.mpr hUAarg
  have hUB0 : 0≤k.uB := by rw [hUB];exact Real.sqrt_nonneg _
  have hUAsq : k.uA^2=2*B.ν-η/2 := by rw [hUA,Real.sq_sqrt hUAarg.le]
  have hUBsq : k.uB^2=2*B.ν+η/2 := by rw [hUB,Real.sq_sqrt (by linarith : 0≤2*B.ν+η/2)]
  have hUAB : k.uA<k.uB := by
    by_contra hn
    have hn' : k.uB≤k.uA := le_of_not_gt hn
    nlinarith [mul_le_mul hn' hn' hUB0 hUA0.le]
  have hm : ∀ z : Fin 5→ℝ, ModelField.theta (D.chart q hq).r₀ z*morseNorm 5 z<k.mprime := by
    apply CancelModel.theta_mul_morseNorm_lt (D.chart q hq).hr₀
    change 3/(D.chart q hq).r₀<3/(D.chart p hp).r₀+3/(D.chart q hq).r₀+1
    have hrp : 0<(D.chart p hp).r₀ := (D.chart p hp).hr₀
    have : 0<3/(D.chart p hp).r₀ := by positivity
    linarith
  have hρBeq : B.ρB=Real.sqrt (2*B.γ+η/2) := by
    change C.cone.data.ρB=Real.sqrt (2*C.cone.data.γ+η/2)
    rw [C.cone.rhoB_eq,C.cone.gamma_eq]
    rfl
  have hρBsq : B.ρB^2=2*B.γ+η/2 := by
    rw [hρBeq,Real.sq_sqrt (by linarith : 0≤2*B.γ+η/2)]
  have hformula :
      ModelField.modelField (D.chart q hq).k k.rq y+k.qModel y+
      (if x∈k.middle.orientedTube then
        (2*(k.middle.β x*k.middle.ψ x)) • (-ModelField.modelField (D.chart q hq).k k.rq y)+
        (2*(k.middle.lam*(k.middle.β' x*k.middle.ψ' x))) • k.qChartZ y else 0)≠0 := by
    by_cases hT : x∈k.middle.orientedTube
    · rw [ite_eq_left hT]
      have hb : g x∈Ioo (g p+B.γ-η) (g q-B.ν+η) := hT.1.1
      have htube : x∈nativeTransverseTube F hq (g p+B.γ-η) (g q-B.ν+η) (g q-B.ν) := hT.1
      have hσu : 0<C.cone.σ*CancelModel.uq (D.chart q hq).hk B.hkq y := (horient hb).mpr hT.2
      obtain ⟨μ,_,hμ⟩ := NativeQScaleTargets.exists_smul_posPart_of_stay F hg rfl hν hab hreg hyrm htube (stay_of_band hb)
      have hζ : nativeTransverseZeta F hq (g q-B.ν) x=0 := by rw [hμ,hv,smul_zero]
      have hZfield : nativeTransverseField F hq (g q-B.ν) B.ν x=0 :=
        (TransverseField.Z_eq_zero_iff F hq hg hν rfl hreg hab hlh htube).mpr hζ
      have hZ : k.qChartZ y=0 := by
        change mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (D.chart q hq).χ.symm x
          (nativeTransverseField F hq (g q-B.ν) B.ν x)=0
        rw [hZfield,map_zero]
      have hβm : k.middle.β x=1 := by
        change CancelModel.cut (C.consts.δ^2) ((2*C.consts.δ)^2)
          (‖nativeTransverseZeta F hq (g q-B.ν) x‖^2)=1
        rw [hζ,norm_zero]
        exact CancelModel.cut_eq_one (by nlinarith [C.consts.hδ]) (by nlinarith [sq_nonneg C.consts.δ])
      have hβq : CancelModel.βq (D.chart q hq).hk B.hkq k.middle.δ k.τ k.middle.σ y=1 :=
        CancelModel.βq_axis (D.chart q hq).hk B.hkq C.consts.hδ hv
          (by change -(C.consts.δ/2)≤C.cone.σ*CancelModel.uq (D.chart q hq).hk B.hkq y;linarith [C.consts.hδ])
      have hπ : F.π (g q-B.ν) x=(D.chart q hq).χ B.u₀ :=
        PBallNonzero.pb_pi_of_zeta_zero F hp hq hg B C.cone.sigma_forward
          (by rw [hlo,hhi];exact hreg) hab (hTiff.mp hT) hζ
      have hlevel : g p+B.γ+η/4≤g x := by
        have H := q_level_ge_axis_end F hp hq hg B k.p_ne_q hyrm hπ
        linarith [hρBsq]
      have hψsum := CancelModel.ψq_add_plateau (D.chart q hq).hk B.hkq
        (fq:=g q)
        (lo₁:=g p+B.γ-η/4) (lo₂:=g p+B.γ+η/4)
        (hi₁:=g q-B.ν-η/4) (hi₂:=g q-B.ν+η/4)
        (ua:=k.uA) (ub:=k.uB)
        (by linarith) (by linarith) (by linarith [hUAsq]) (by linarith [hUBsq])
        (y:=y) (by rw [←hfx];exact hlevel)
      have hψq : CancelModel.ψq (D.chart q hq).hk B.hkq k.uA k.uB y=1-k.middle.ψ x := by
        rw [←hfx] at hψsum
        change CancelModel.ψq (D.chart q hq).hk B.hkq k.uA k.uB y+k.middle.ψ x=1 at hψsum
        linarith
      have habs : C.cone.σ*CancelModel.uq (D.chart q hq).hk B.hkq y=morseNorm 5 y := by
        rw [CancelModel.morseNorm_eq_abs_uq (D.chart q hq).hk B.hkq hv]
        rcases hσ with hs|hs
        · rw [hs,one_mul];rw [hs,one_mul] at hσu;exact (abs_of_pos hσu).symm
        · rw [hs,neg_one_mul];rw [hs,neg_one_mul] at hσu;exact (abs_of_neg (by linarith)).symm
      have hθu : 0<ModelField.theta (D.chart q hq).r₀ y*morseNorm 5 y :=
        mul_pos (ModelField.theta_pos (D.chart q hq).hr₀ y) (by linarith [habs])
      have hineq := CancelModel.axis_ineq_q hθu (hm y)
        (CancelModel.ψq_nonneg (D.chart q hq).hk B.hkq (ua:=k.uA) (ub:=k.uB) y)
        (CancelModel.ψq_le_one (D.chart q hq).hk B.hkq (ua:=k.uA) (ub:=k.uB) y)
      rw [hψq] at hineq
      intro hzero
      have hu := congrArg (CancelModel.uq (D.chart q hq).hk B.hkq) hzero
      change CancelModel.uq (D.chart q hq).hk B.hkq
        (ModelField.modelField (D.chart q hq).k k.rq y+
          CancelModel.qPerturbationField (D.chart q hq).hk B.hkq k.middle.δ k.τ k.middle.σ k.mprime k.uA k.uB y+
          ((2*(k.middle.β x*k.middle.ψ x)) • (-ModelField.modelField (D.chart q hq).k k.rq y)+
            (2*(k.middle.lam*(k.middle.β' x*k.middle.ψ' x))) • k.qChartZ y))=0 at hu
      rw [hZ,hβm] at hu
      simp only [CancelModel.uq_add,CancelModel.uq_smul,CancelModel.uq_neg,
        CancelModel.uq_modelField,CancelModel.uq_qPerturbationField,hβq,one_mul,
        smul_zero,add_zero] at hu
      rw [hψq] at hu
      rw [show k.rq=(D.chart q hq).r₀ from rfl,
        show k.middle.σ=C.cone.σ from rfl] at hu
      have heq : ModelField.theta (D.chart q hq).r₀ y*morseNorm 5 y*
          (2*(1-k.middle.ψ x)-1)-k.mprime*(1-k.middle.ψ x)=0 := by
        have hu' : ModelField.theta (D.chart q hq).r₀ y*CancelModel.uq (D.chart q hq).hk B.hkq y-
          C.cone.σ*k.mprime*(1-k.middle.ψ x)+
          2*k.middle.ψ x*(-(ModelField.theta (D.chart q hq).r₀ y*CancelModel.uq (D.chart q hq).hk B.hkq y))=0 := by
          convert hu using 1 <;> ring
        linear_combination C.cone.σ*hu'-
          ModelField.theta (D.chart q hq).r₀ y*(1-2*k.middle.ψ x)*habs+
          k.mprime*(1-k.middle.ψ x)*hσsq
      linarith
    · rw [ite_eq_right hT,add_zero]
      by_cases hcase : k.middle.σ*CancelModel.uq (D.chart q hq).hk B.hkq y≤0 ∨
          CancelModel.ψq (D.chart q hq).hk B.hkq k.uA k.uB y=1
      · exact CancelModel.qPerturbationField_add_model_ne_zero_axis (D.chart q hq).hk B.hkq
          (D.chart q hq).hr₀ hσ C.consts.hδ hUA0.le hUAB hm hv hcase
      · push Not at hcase
        obtain ⟨hσu,hψne⟩ := hcase
        have hAsq : k.uA^2<CancelModel.uq (D.chart q hq).hk B.hkq y^2 := by
          by_contra hn
          exact hψne (CancelModel.ψq_eq_one (D.chart q hq).hk B.hkq hUA0.le hUAB (le_of_not_gt hn))
        have hfhi : g x<g q-B.ν+η := by linarith [hfx,hUAsq]
        by_cases hflo : g p+B.γ-η<g x
        · have hb : g x∈Ioo (g p+B.γ-η) (g q-B.ν+η) := ⟨hflo,hfhi⟩
          have hs := stay_of_band hb
          have htu : x∈nativeTransverseTube F hq (g p+B.γ-η) (g q-B.ν+η) (g q-B.ν) :=
            ⟨hb,hs _ right_mem_uIcc⟩
          exact (hT ⟨htu,(horient hb).mp hσu⟩).elim
        · have huB : k.uB^2≤CancelModel.uq (D.chart q hq).hk B.hkq y^2 := by
            have hflo' := le_of_not_gt hflo
            linarith [hfx,hUBsq]
          have hψzero := CancelModel.ψq_eq_zero (D.chart q hq).hk B.hkq hUA0.le hUAB huB
          have hqzero : k.qModel y=0 := by
            change -(k.middle.σ*k.mprime*(CancelModel.βq (D.chart q hq).hk B.hkq
              k.middle.δ k.τ k.middle.σ y*CancelModel.ψq (D.chart q hq).hk B.hkq k.uA k.uB y)) • _=0
            rw [hψzero,mul_zero,mul_zero,neg_zero,zero_smul]
          rw [hqzero,add_zero]
          intro hz
          have hu := congrArg (CancelModel.uq (D.chart q hq).hk B.hkq) hz
          rw [CancelModel.uq_modelField,CancelModel.uq_zero] at hu
          have hθ := ModelField.theta_pos (D.chart q hq).hr₀ y
          have hu0 : CancelModel.uq (D.chart q hq).hk B.hkq y≠0 := by
            intro h;rw [h,mul_zero] at hσu;exact lt_irrefl _ hσu
          exact (mul_ne_zero hθ.ne' hu0) hu
  intro hzero
  have hpull := k.pullback_field_q_of_sq_lt hy
  change _=ModelField.modelField (D.chart q hq).k k.rq y+k.qModel y+
    (if x∈k.middle.orientedTube then
      (2*(k.middle.β x*k.middle.ψ x)) • (-ModelField.modelField (D.chart q hq).k k.rq y)+
      (2*(k.middle.lam*(k.middle.β' x*k.middle.ψ' x))) • k.qChartZ y else 0) at hpull
  rw [hzero,map_zero] at hpull
  exact hformula hpull.symm

end Poincare4D.NativeRelativeCriticalSwap.NativeQAxisNonzero
