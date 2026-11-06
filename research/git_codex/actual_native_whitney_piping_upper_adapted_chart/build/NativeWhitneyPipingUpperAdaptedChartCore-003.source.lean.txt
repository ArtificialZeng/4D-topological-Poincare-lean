import NativeWhitneyPipingUpperAdaptedChartLiteral
import NativeWhitneyPipingEndpointNormalCore
import DifferentialGeometry.Analysis.Calculus.Inverse.LocalInverse

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyPipingUpperAdaptedChart
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualNativeWhitneyCompleteEdgeStrip (edgeBand)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyPipingEndpointNormal (nativeWhitneyPipingEndpointNormalTarget_holds)
open DifferentialGeometry.Analysis (exists_localInverse_of_hasFDerivAt_equiv)

/-- The two actual normal columns form a real plane basis. -/
private theorem piping_normal_columns_zero {w : ℂ} {a b : ℝ}
    (hw : w ≠ 0) (h : a • w + b • (Complex.I * w) = 0) : a = 0 ∧ b = 0 := by
  have hFact : (((a : ℂ) + (b : ℂ) * Complex.I) * w) = 0 := by
    rw [add_mul,mul_assoc,← Complex.real_smul,← Complex.real_smul]
    exact h
  have hSum := (mul_eq_zero.mp hFact).resolve_right hw
  exact ⟨by simpa [Complex.add_re,Complex.mul_re] using congrArg Complex.re hSum,
    by simpa [Complex.add_im,Complex.mul_im] using congrArg Complex.im hSum⟩

private theorem piping_time_derivative {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : ℝ → ℂ) (l : Z →L[ℝ] ℝ) (x : Z) (a : ℝ)
    (h : DifferentiableAt ℝ f a) (hx : l x = a) :
    HasFDerivAt (f ∘ l) (l.smulRight (deriv f a)) x := by
  have hDeriv : HasFDerivAt f ((ContinuousLinearMap.id ℝ ℝ).smulRight (deriv f a)) (l x) := by
    rw [hx]
    exact h.hasDerivAt.hasFDerivAt
  exact hDeriv.comp x l.hasFDerivAt

theorem nativePipingAdaptedReadTarget_holds : nativePipingAdaptedReadTarget := by
  intro A N a W U hW ha hA hN hNZero hNNe hU hUCenter
  let x : PipingParameters := (0,(a,0))
  let n := deriv N a
  let j := Complex.I * n
  let t := ContinuousLinearMap.fst ℝ ℝ ℝ
  let v := ContinuousLinearMap.snd ℝ ℝ ℝ
  let u := ContinuousLinearMap.fst ℝ ℂ (ℝ × ℝ)
  let b := ContinuousLinearMap.snd ℝ ℂ (ℝ × ℝ)
  let time := t.comp b
  let Q : ℝ × ℝ → ℂ := fun p => N (t p) + v p • j
  let G := pipingAdaptedRead A N a
  let Wn := t ⁻¹' W
  let Wg := time ⁻¹' W
  have hWn : IsOpen Wn := hW.preimage t.continuous
  have hWg : IsOpen Wg := hW.preimage time.continuous
  have hAn := (hA.contDiffAt (hW.mem_nhds ha)).differentiableAt (by simp)
  have hNn := (hN.contDiffAt (hW.mem_nhds ha)).differentiableAt (by simp)
  have hQ : ContDiffOn ℝ ∞ Q Wn :=
    (hN.comp t.contDiff.contDiffOn (fun _ h => h)).add
      (v.contDiff.smul contDiff_const).contDiffOn
  have hG : ContDiffOn ℝ ∞ G Wg := by
    have hA' : ContDiffOn ℝ ∞ (A ∘ time) Wg :=
      hA.comp time.contDiff.contDiffOn (fun _ h => h)
    have hQ' : ContDiffOn ℝ ∞ (Q ∘ b) Wg :=
      hQ.comp b.contDiff.contDiffOn (fun _ h => h)
    exact (hA'.add u.contDiff.contDiffOn).prodMk hQ'
  let dn := t.smulRight n + v.smulRight j
  let dg := ((time.smulRight (deriv A a)) + u).prod (dn.comp b)
  have hDN : HasFDerivAt Q dn (a,0) :=
    (piping_time_derivative N t (a,0) a hNn rfl).add
      (v.hasFDerivAt.smul_const j)
  have hDG : HasFDerivAt G dg x :=
    ((piping_time_derivative A time x a hAn rfl).add u.hasFDerivAt).prodMk
      (hDN.comp x b.hasFDerivAt)
  have hZeroN (q : ℝ × ℝ) (hq : dn q = 0) : q = 0 := by
    change q.1 • n + q.2 • (Complex.I*n) = 0 at hq
    obtain ⟨h₁,h₂⟩ := piping_normal_columns_zero hNNe hq
    exact Prod.ext h₁ h₂
  have hZeroG (q : PipingParameters) (hq : dg q = 0) : q = 0 := by
    have hb : b q = 0 := hZeroN _ (congrArg Prod.snd hq)
    have ht : q.2.1 = 0 := congrArg Prod.fst hb
    have hu := congrArg Prod.fst hq
    change q.2.1 • deriv A a + q.1 = 0 at hu
    rw [ht,zero_smul,zero_add] at hu
    exact Prod.ext hu hb
  have hInjN : Injective dn := fun p q hpq =>
    sub_eq_zero.mp (hZeroN (p-q) (by rw [map_sub,hpq,sub_self]))
  have hInjG : Injective dg := fun p q hpq =>
    sub_eq_zero.mp (hZeroG (p-q) (by rw [map_sub,hpq,sub_self]))
  let En : (ℝ × ℝ) ≃L[ℝ] ℂ := (dn.toLinearMap.linearEquivOfInjective hInjN
    (by simp [Module.finrank_prod,Complex.finrank_real_complex])).toContinuousLinearEquiv
  let Eg : PipingParameters ≃L[ℝ] (ℂ × ℂ) := (dg.toLinearMap.linearEquivOfInjective hInjG
    (by simp [Module.finrank_prod,Complex.finrank_real_complex])).toContinuousLinearEquiv
  obtain ⟨Cn,hCn,_,_,_,hCnRead⟩ := exists_localInverse_of_hasFDerivAt_equiv hQ hWn
    (show (a,0) ∈ Wn from ha) (show HasFDerivAt Q En.toContinuousLinearMap (a,0) from hDN)
  obtain ⟨Cg,hCg,_,hCgSmooth,hCgInvSmooth,hCgRead⟩ :=
    exists_localInverse_of_hasFDerivAt_equiv hG hWg
      (show x ∈ Wg from ha) (show HasFDerivAt G Eg.toContinuousLinearMap x from hDG)
  have hGCenter : G x = (A a,0) := by
    change (A a + 0,N a + (0 : ℝ) • j) = (A a,0)
    simp [hNZero]
  let Good := Cg.source ∩ (G ⁻¹' U ∩ (b ⁻¹' Cn.source ∩ Wg))
  have hGood : Good ∈ 𝓝 x := by
    refine inter_mem (Cg.open_source.mem_nhds hCg) (inter_mem ?_ (inter_mem ?_ ?_))
    · exact hDG.continuousAt (hU.mem_nhds (hGCenter.symm ▸ hUCenter))
    · exact b.continuous.continuousAt (Cn.open_source.mem_nhds hCn)
    · exact hWg.mem_nhds (show x ∈ Wg from ha)
  obtain ⟨r,hr,hrGood⟩ := Metric.mem_nhds_iff.mp hGood
  have hBoxBall : pipingEndpointBox a r = ball x r := by
    unfold pipingEndpointBox x
    rw [ball_prod_same,ball_prod_same]
  have hAll : pipingEndpointBox a r ⊆ Good := hBoxBall.symm ▸ hrGood
  have hBoxOpen : IsOpen (pipingEndpointBox a r) :=
    isOpen_ball.prod (isOpen_ball.prod isOpen_ball)
  let C := Cg.restrOpen (pipingEndpointBox a r) hBoxOpen
  have hCS : C.source = pipingEndpointBox a r :=
    inter_eq_right.mpr (fun _ hq => (hAll hq).1)
  have hCF : ContDiffOn ℝ ∞ C C.source := hCgSmooth.mono (fun _ hz => hz.1)
  have hCI : ContDiffOn ℝ ∞ C.symm C.target := hCgInvSmooth.mono (fun _ hz => hz.1)
  let e : PartialDiffeomorph PipingModel TubeModel PipingParameters (ℂ × ℂ) ∞ := {
    toPartialEquiv := C.toPartialEquiv
    open_source := C.open_source
    open_target := C.open_target
    contMDiffOn_toFun := by
      change ContMDiffOn PipingModel (IPlane.prod IPlane) ∞ C C.source
      rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
      exact hCF.contMDiffOn
    contMDiffOn_invFun := by
      change ContMDiffOn (IPlane.prod IPlane) PipingModel ∞ C.symm C.target
      rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
      exact hCI.contMDiffOn }
  have hRead (q : PipingParameters) : e q = G q := hCgRead q
  have hTarget : e.target ⊆ U := by
    intro z hz
    have hq : e.symm z ∈ pipingEndpointBox a r := hCS ▸ e.map_target hz
    have h := (hAll hq).2.1
    change G (e.symm z) ∈ U at h
    have heq : G (e.symm z) = z := (hRead (e.symm z)).symm.trans (e.right_inv hz)
    exact heq ▸ h
  have hTime : ball a r ⊆ W := by
    intro s hs
    have hq : ((0 : ℂ),(s,(0 : ℝ))) ∈ pipingEndpointBox a r :=
      ⟨mem_ball_self hr,hs,mem_ball_self hr⟩
    exact (hAll hq).2.2.2
  refine ⟨r,hr,hTime,e,hCS,hTarget,hRead,?_⟩
  intro q hq
  have hqBox : q ∈ pipingEndpointBox a r := hCS ▸ hq
  have hqN : b q ∈ Cn.source := (hAll hqBox).2.2.1
  have hQa : Q (a,0) = 0 := by change N a + (0 : ℝ) • j = 0; simp [hNZero]
  have hCoord : (e q).2 = Q (b q) := congrArg Prod.snd (hRead q)
  constructor
  · intro hqZero
    have hEq : b q = (a,0) := Cn.injOn hqN hCn
      ((hCnRead _).trans (hCoord.symm.trans (hqZero.trans (hQa.symm.trans (hCnRead _).symm))))
    exact ⟨congrArg Prod.fst hEq,congrArg Prod.snd hEq⟩
  · rintro ⟨ht,hv⟩
    have hb : b q = (a,0) := Prod.ext ht hv
    exact hCoord.trans ((congrArg Q hb).trans hQa)

theorem nativeWhitneyPipingUpperAdaptedChartTarget_holds :
    nativeWhitneyPipingUpperAdaptedChartTarget := by
  intro X ι _ _ _ _ S g R E i j D C β O d hSupport hOff hβ γ y t₀ h₀
    ht₀ hγ₁ hγ hReg hOut hRank hCompl cap A N
  obtain ⟨h₁,_,hNonzero,_,_⟩ := nativeWhitneyPipingEndpointNormalTarget_holds
    X ι S g R E i j D C β O hSupport hOff hβ γ y t₀ h₀ ht₀ hγ₁ hγ hReg hOut hRank hCompl
  have hTimeStrip : t₀ ∈ Ioo (D.η/2) (1-D.η/2) := by
    obtain ⟨hl,hu⟩ := ht₀
    unfold originalJetLower at hl
    unfold originalJetUpper at hu
    exact ⟨by linarith [D.etaPos],by linarith [D.etaPos]⟩
  have hBand : (t₀,0) ∈ edgeBand (originalJetLower D.η) (originalJetUpper D.η) D.δ :=
    ⟨ht₀,neg_lt_zero.mpr D.deltaPos,D.deltaPos⟩
  have hUpperAxis : D.Q (t₀,0) = g (D.Δ t₀) := D.upperRegular.axis t₀ hTimeStrip
  have hEnd : β (γ 1) = D.Q (t₀,0) := h₁.symm.trans hUpperAxis.symm
  have hEndChart : β (γ 1) ∈ D.ΦD.target :=
    hEnd.symm ▸ (D.upperJet.target_and_sheet _ hBand).1
  have hNZero : N 1 = 0 := by
    change (D.ΦD.symm (β (γ 1))).2 = 0
    rw [hEnd]
    exact congrArg Prod.snd (D.upperJet.axis_and_jet t₀ ht₀).1
  let arc := β ∘ γ
  have hArc : ContMDiff 𝓘(ℝ,ℝ) JFour ∞ arc := hβ.comp hγ.contMDiff
  let W := arc ⁻¹' D.ΦD.target
  have hW : IsOpen W := D.ΦD.open_target.preimage hArc.continuous
  have hOne : (1 : ℝ) ∈ W := hEndChart
  let c : ℝ → ℂ × ℂ := D.ΦD.symm ∘ arc
  have hΦAt (s : ℝ) (hs : s ∈ W) : ContMDiffAt JFour TubeModel ∞ D.ΦD.symm (arc s) :=
    D.ΦD.symm.contMDiffOn.contMDiffAt (D.ΦD.open_target.mem_nhds hs)
  have hc (s : ℝ) (hs : s ∈ W) : ContMDiffAt 𝓘(ℝ,ℝ) TubeModel ∞ c s :=
    (hΦAt s hs).comp s hArc.contMDiffAt
  have hA : ContDiffOn ℝ ∞ A W := fun s hs => ((hc s hs).fst.contDiffAt).contDiffWithinAt
  have hN : ContDiffOn ℝ ∞ N W := fun s hs => ((hc s hs).snd.contDiffAt).contDiffWithinAt
  have hNDeriv : deriv N 1 = (mfderiv JFour TubeModel D.ΦD.symm (arc 1)
      (mfderiv 𝓘(ℝ,ℝ) JFour arc 1 (1 : ℝ))).2 := by
    have hSndAt : MDifferentiableAt TubeModel IPlane (Prod.snd : ℂ × ℂ → ℂ) (c 1) :=
      mdifferentiableAt_snd
    have hChain := mfderiv_comp_apply (1 : ℝ) hSndAt ((hc 1 hOne).mdifferentiableAt (by simp)) (1 : ℝ)
    have hEq : mfderiv 𝓘(ℝ,ℝ) IPlane N 1 = fderiv ℝ N 1 := mfderiv_eq_fderiv
    have hSnd : mfderiv TubeModel IPlane (Prod.snd : ℂ × ℂ → ℂ) (c 1) =
        ContinuousLinearMap.snd ℝ ℂ ℂ := mfderiv_snd
    change mfderiv 𝓘(ℝ,ℝ) IPlane N 1 (1 : ℝ) =
      mfderiv TubeModel IPlane (Prod.snd : ℂ × ℂ → ℂ) (c 1)
        (mfderiv 𝓘(ℝ,ℝ) TubeModel c 1 (1 : ℝ)) at hChain
    rw [hEq,hSnd] at hChain
    change (fderiv ℝ N 1) (1 : ℝ) = (mfderiv 𝓘(ℝ,ℝ) TubeModel c 1 (1 : ℝ)).2 at hChain
    have hChainEnd : mfderiv 𝓘(ℝ,ℝ) TubeModel c 1 (1 : ℝ) =
        mfderiv JFour TubeModel D.ΦD.symm (arc 1) (mfderiv 𝓘(ℝ,ℝ) JFour arc 1 (1 : ℝ)) :=
      mfderiv_comp_apply (1 : ℝ) ((hΦAt 1 hOne).mdifferentiableAt (by simp))
        (hArc.mdifferentiableAt (by simp)) (1 : ℝ)
    exact (fderiv_apply_one_eq_deriv.symm.trans hChain).trans (congrArg Prod.snd hChainEnd)
  have hNNe : deriv N 1 ≠ 0 := hNDeriv.symm ▸ hNonzero
  have hIn : (A 1,0) ∈ D.ΦD.source := by
    rw [← hNZero]
    exact D.ΦD.map_target hEndChart
  obtain ⟨r,hr,hTime,e,hES,hET,hRead,hZero⟩ := nativePipingAdaptedReadTarget_holds
    A N 1 W D.ΦD.source hW hOne hA hN hNZero hNNe D.ΦD.open_source hIn
  let Ψ := e.trans D.ΦD
  have hΨS : Ψ.source = pipingEndpointBox 1 r := by
    ext q
    change (q ∈ e.source ∧ e q ∈ D.ΦD.source) ↔ _
    rw [← hES]
    exact ⟨And.left,fun h => ⟨h,hET (e.map_source h)⟩⟩
  have hΨT : Ψ.target ⊆ D.ΦD.target := fun _ h => h.1
  have hΨRead (q : PipingParameters) : Ψ q = D.ΦD (pipingAdaptedRead A N 1 q) :=
    congrArg D.ΦD (hRead q)
  have hAxis (s : ℝ) (hs : s ∈ ball (1 : ℝ) r) :
      Ψ (0,(s,0)) = β (γ s) ∧ Ψ.symm (β (γ s)) = (0,(s,0)) := by
    have hq : ((0 : ℂ),(s,(0 : ℝ))) ∈ Ψ.source := by
      rw [hΨS]
      exact ⟨mem_ball_self hr,hs,mem_ball_self hr⟩
    have hPoint : Ψ (0,(s,0)) = β (γ s) := by
      rw [hΨRead]
      change D.ΦD (A s + 0,N s + (0 : ℝ) • (Complex.I * deriv N 1)) = β (γ s)
      simp only [add_zero,zero_smul]
      exact D.ΦD.right_inv (hTime hs)
    exact ⟨hPoint,hPoint ▸ Ψ.left_inv hq⟩
  obtain ⟨_,_,_,_,hSheet,_,_,_,_⟩ := D.upperChart
  have hPhysical (q : PipingParameters) (hq : q ∈ Ψ.source) :
      Ψ q ∈ cap ↔ q.2.1 = 1 ∧ q.2.2 = 0 := by
    have hqE : q ∈ e.source := hES.symm ▸ (hΨS ▸ hq)
    change D.ΦD (e q) ∈ cap ↔ _
    exact (hSheet _ (hET (e.map_source hqE))).trans (hZero q hqE)
  refine ⟨r,hr,Ψ,hΨS,hΨT,hΨRead,hAxis,(hAxis 1 (mem_ball_self hr)).1.trans h₁.symm,hPhysical,?_⟩
  intro z hz
  have h := hPhysical (Ψ.symm z) (Ψ.map_target hz)
  have heq : Ψ (Ψ.symm z) = z := Ψ.right_inv hz
  constructor
  · intro hzCap
    exact h.mp (heq.symm ▸ hzCap)
  · intro hzCoord
    exact heq ▸ h.mpr hzCoord

end Poincare4D.ActualNativeWhitneyPipingUpperAdaptedChart
#print axioms Poincare4D.ActualNativeWhitneyPipingUpperAdaptedChart.nativePipingAdaptedReadTarget_holds
#print axioms Poincare4D.ActualNativeWhitneyPipingUpperAdaptedChart.nativeWhitneyPipingUpperAdaptedChartTarget_holds
