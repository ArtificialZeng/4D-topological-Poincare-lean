import NativeWhitneyLowerTwistChartLiteral
import NativeWhitneyLowerTwistChartCalculus
import NativeWhitneySelectedEdgeGermCore
import LensBoundaryFacts

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativeWhitneyLowerTwistChart
open WholeWhitneyCollar (Plane lens lensDiam planeModel)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyLensSeamCoordinates (seamEdgeChart)
open ActualNativeWhitneyCompleteEdgeStrip (edgeBand)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualNativeWhitneySelectedEdgeGerm (nativeWhitneySelectedEdgeGermTarget_holds)
open CollarFillingInsertion (lens_frontier_iff)

private theorem lowerTwistBox_eq_ball (ε : ℝ) :
    lowerTwistBox ε = ball lowerTwistCenter ε := by
  unfold lowerTwistBox lowerTwistCenter
  rw [ball_prod_same,ball_prod_same,ball_prod_same]

private theorem lowerTwistBaseline_mem {ε t s : ℝ} (hε : 0 < ε)
    (ht : t ∈ ball (1/2 : ℝ) ε) (hs : s ∈ ball (0 : ℝ) ε) :
    lowerTwistBaseline t s ∈ lowerTwistBox ε :=
  ⟨⟨ht,mem_ball_self hε⟩,⟨hs,mem_ball_self hε⟩⟩

theorem nativeWhitneyLowerTwistChartTarget_holds : nativeWhitneyLowerTwistChartTarget := by
  unfold nativeWhitneyLowerTwistChartTarget
  intro X _ _ _ _ S Γ e β H H₀ H₁ P K η δ Φ W A ρ l u ν
    hη hηmax hδ hl hu hβ hFront hβH hHP γ hReg hJet hArc U F
  rcases hArc with ⟨hρ,_hW,hΦSource,_hTarget,hSheet,hγ,_hγinj,hγne,hArc⟩
  let M := Ioo (originalJetLower η) (originalJetUpper η)
  let J := Ioo l u
  let D := edgeBand (originalJetLower η) (originalJetUpper η) δ
  have hMReg : M ⊆ Ioo (η/2) (1-η/2) := by
    apply Ioo_subset_Ioo
    · unfold originalJetLower
      linarith
    · unfold originalJetUpper
      linarith
  have hMJ : M ⊆ J := by
    apply Ioo_subset_Ioo
    · unfold originalJetLower
      linarith
    · unfold originalJetUpper
      linarith
  have hMid : (1/2 : ℝ) ∈ M := by
    change originalJetLower η < 1/2 ∧ 1/2 < originalJetUpper η
    unfold originalJetLower originalJetUpper
    exact ⟨by linarith,by linarith⟩
  have hAxisPoint (t : ℝ) (ht : t ∈ M) : (t,0) ∈ D := ⟨ht,neg_lt_zero.mpr hδ,hδ⟩
  have hDOpen : IsOpen D := isOpen_Ioo.prod isOpen_Ioo
  have hU : ContDiffOn ℝ ∞ U D := by
    intro z hz
    have hP : ContMDiffAt planeModel JFour ∞ P z :=
      hReg.smooth.contMDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hMReg hz.1,hz.2⟩)
    have hΦ : ContMDiffAt JFour TubeModel ∞ Φ.symm (P z) :=
      Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds (hJet.target_and_sheet z hz).1)
    have hR : ContMDiffAt planeModel TubeModel ∞ U z := hΦ.comp z hP
    exact (hR.fst.contDiffAt.prodMk hR.snd.contDiffAt).contDiffWithinAt
  have hAxis (t : ℝ) (ht : t ∈ M) : U (t,0) = (γ t,0) := (hJet.axis_and_jet t ht).1
  have hAxisJet (t : ℝ) (ht : t ∈ M) : (fderiv ℝ U (t,0) (0,1)).2 = ν t :=
    (hJet.axis_and_jet t ht).2
  have hUD (t : ℝ) (ht : t ∈ M) : DifferentiableAt ℝ U (t,0) :=
    (hU.contDiffAt (hDOpen.mem_nhds (hAxisPoint t ht))).differentiableAt (by simp)
  have hγD (t : ℝ) (ht : t ∈ M) : DifferentiableAt ℝ γ t :=
    (hγ.contDiffAt (isOpen_Ioo.mem_nhds (hMJ ht))).differentiableAt (by simp)
  have hT (t : ℝ) (ht : t ∈ M) :
      fderiv ℝ U (t,0) (1,0) = (fderiv ℝ γ t (1 : ℝ),0) :=
    lowerTwistAxis_deriv U γ isOpen_Ioo ht (hUD t ht) (hγD t ht) hAxis
  have hγV : ContDiffOn ℝ ∞ (fun t => Complex.I * fderiv ℝ γ t (1 : ℝ)) J :=
    contDiffOn_const.mul ((hγ.fderiv_of_isOpen isOpen_Ioo (by simp)).clm_apply contDiffOn_const)
  have hγVD (t : ℝ) (ht : t ∈ M) :
      DifferentiableAt ℝ (fun x => Complex.I * fderiv ℝ γ x (1 : ℝ)) t :=
    (hγV.contDiffAt (isOpen_Ioo.mem_nhds (hMJ ht))).differentiableAt (by simp)
  have hνD (t : ℝ) : DifferentiableAt ℝ (fun x => Complex.I * ν x) t :=
    (contDiff_const.mul hJet.normal_smooth).differentiable (by simp) t
  let G := lowerTwistRead U γ ν
  let D₄ := lowerTwistTS ⁻¹' D
  have hD₄ : IsOpen D₄ := hDOpen.preimage lowerTwistTS.continuous
  have hG : ContDiffOn ℝ ∞ G D₄ :=
    lowerTwistRead_contDiffOn U γ ν hU hγ isOpen_Ioo hJet.normal_smooth (fun _ hz => hMJ hz.1)
  have hAt₄ : lowerTwistCenter ∈ D₄ := hAxisPoint (1/2) hMid
  have hGAt : ContDiffAt ℝ ∞ G lowerTwistCenter := hG.contDiffAt (hD₄.mem_nhds hAt₄)
  obtain ⟨L₄,hL₄⟩ := lowerTwistRead_derivative_equiv U γ ν (hUD _ hMid) (hγVD _ hMid)
    (hνD _) (hT _ hMid) (hAxisJet _ hMid) (hγne _ (hMJ hMid)) (hJet.normal_ne_zero _)
  have hDeriv₄ : HasFDerivAt G (L₄ : LowerTwistSource →L[ℝ] (ℂ × ℂ)) lowerTwistCenter := by
    rw [hL₄]
    exact (hGAt.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨C₄,hC₄,_hC₄Sub,hC₄F,hC₄I,hC₄Eq⟩ :=
    DifferentialGeometry.Analysis.exists_localInverse_of_hasFDerivAt_equiv hG hD₄ hAt₄ hDeriv₄
  let Q := lowerTwistNormalRead G
  let D₃ := lowerTwistInsertSide ⁻¹' D₄
  let z₃ : LowerTwistNormalSource := (1/2,(0,0))
  have hD₃ : IsOpen D₃ := hD₄.preimage lowerTwistInsertSide.continuous
  have hAt₃ : z₃ ∈ D₃ := hAt₄
  have hQ : ContDiffOn ℝ ∞ Q D₃ := contDiffOn_fst.prodMk
    ((hG.comp lowerTwistInsertSide.contDiff.contDiffOn (fun _ hz => hz)).snd)
  obtain ⟨L₃,hDeriv₃⟩ := lowerTwistNormalRead_derivative_equiv U γ ν
    (hGAt.differentiableAt (by simp)) (hUD _ hMid) (hγVD _ hMid) (hνD _)
    (hT _ hMid) (hAxisJet _ hMid) (hJet.normal_ne_zero _)
  obtain ⟨C₃,hC₃,_hC₃Sub,_hC₃F,_hC₃I,hC₃Eq⟩ :=
    DifferentialGeometry.Analysis.exists_localInverse_of_hasFDerivAt_equiv hQ hD₃ hAt₃ hDeriv₃
  have hGCenter : G lowerTwistCenter = (γ (1/2),0) := by
    change lowerTwistRead U γ ν ((1/2,0),(0,0)) = _
    simp only [lowerTwistRead,zero_smul,add_zero]
    exact hAxis _ hMid
  have hCenterInTube : G lowerTwistCenter ∈ Φ.source := by
    rw [hGCenter,hΦSource]
    exact ⟨(hArc _ (hMJ hMid)).1,mem_ball_self hρ⟩
  have hSel := nativeWhitneySelectedEdgeGermTarget_holds X β H H₀ H₁ P (interior K)
    false η δ Φ (range S) γ ν hβ isOpen_interior hFront hβH hη hδ hHP hJet (1/2) hMid
  let V : Set Plane := {q | P q = β (F q)}
  have hV : V ∈ 𝓝 ((1/2,0) : Plane) := hSel.1.symm
  have hKCenter : ((1/2,0) : Plane) ∈ interior K := by
    apply hFront
    let t : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
    exact (lens_frontier_iff (lensDiam t)).mpr (Or.inl rfl)
  let Good : Set LowerTwistSource := C₄.source ∩ (G ⁻¹' Φ.source ∩
    (lowerTwistDropSide ⁻¹' C₃.source ∩ (lowerTwistDropAxis ⁻¹' C₃.source ∩
      (D₄ ∩ (lowerTwistTS ⁻¹' interior K ∩ lowerTwistTS ⁻¹' V)))))
  have hGood : Good ∈ 𝓝 lowerTwistCenter := by
    refine inter_mem (C₄.open_source.mem_nhds hC₄) (inter_mem ?_ (inter_mem ?_ (inter_mem ?_
      (inter_mem (hD₄.mem_nhds hAt₄) (inter_mem ?_ ?_)))))
    · exact hGAt.continuousAt (Φ.open_source.mem_nhds hCenterInTube)
    · exact lowerTwistDropSide.continuous.continuousAt (C₃.open_source.mem_nhds hC₃)
    · exact lowerTwistDropAxis.continuous.continuousAt (C₃.open_source.mem_nhds hC₃)
    · exact lowerTwistTS.continuous.continuousAt (isOpen_interior.mem_nhds hKCenter)
    · exact lowerTwistTS.continuous.continuousAt hV
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hGood
  have hAll : lowerTwistBox ε ⊆ Good := by
    rw [lowerTwistBox_eq_ball]
    exact hBall
  have hBoxOpen : IsOpen (lowerTwistBox ε) := by rw [lowerTwistBox_eq_ball]; exact isOpen_ball
  let C := C₄.restrOpen (lowerTwistBox ε) hBoxOpen
  have hCS : C.source = lowerTwistBox ε := by
    change C₄.source ∩ lowerTwistBox ε = _
    exact inter_eq_right.mpr (fun _ hq => (hAll hq).1)
  have hCF : ContDiffOn ℝ ∞ C C.source := hC₄F.mono (fun _ hz => hz.1)
  have hCI : ContDiffOn ℝ ∞ C.symm C.target := hC₄I.mono (fun _ hz => hz.1)
  let E : PartialDiffeomorph LowerTwistModel TubeModel LowerTwistSource (ℂ × ℂ) ∞ := {
    toPartialEquiv := C.toPartialEquiv
    open_source := C.open_source
    open_target := C.open_target
    contMDiffOn_toFun := by
      change ContMDiffOn LowerTwistModel (IPlane.prod IPlane) ∞ C C.source
      rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
      exact hCF.contMDiffOn
    contMDiffOn_invFun := by
      change ContMDiffOn (IPlane.prod IPlane) LowerTwistModel ∞ C.symm C.target
      rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
      exact hCI.contMDiffOn }
  have hE (q : LowerTwistSource) : E q = G q := hC₄Eq q
  let Ψ := E.trans Φ
  have hΨ (q : LowerTwistSource) : Ψ q = Φ (G q) := congrArg Φ (hE q)
  have hΨS : Ψ.source = lowerTwistBox ε := by
    ext q
    change (q ∈ C.source ∧ E q ∈ Φ.source) ↔ q ∈ lowerTwistBox ε
    rw [hCS,hE]
    exact ⟨And.left,fun hq => ⟨hq,(hAll hq).2.1⟩⟩
  have hΨT : Ψ.target ⊆ Φ.target := fun _ h => h.1
  have hCen : lowerTwistCenter ∈ Ψ.source := by
    rw [hΨS]
    exact lowerTwistBaseline_mem hε (mem_ball_self hε) (mem_ball_self hε)
  refine ⟨ε,Ψ,hε,hΨS,hΨT,hCen,hΨ,?_,?_,?_⟩
  · intro q hq
    have hqBox := hΨS ▸ hq
    obtain ⟨_,hTube,hDrop,hDropAxis,hqD,_,_⟩ := hAll hqBox
    refine ⟨hTube,?_⟩
    rw [hΨ,hSheet _ hTube]
    have ht : q.1.1 ∈ M := hqD.1
    have hAxisNormal : (Q (lowerTwistDropAxis q)).2 = 0 := by
      change (U (q.1.1,0)).2 + (0 : ℝ) • (Complex.I * ν q.1.1) = 0
      rw [hAxis q.1.1 ht]
      simp
    constructor
    · intro hN
      have hQEq : Q (lowerTwistDropSide q) = Q (lowerTwistDropAxis q) :=
        Prod.ext rfl (hN.trans hAxisNormal.symm)
      have hDropEq : lowerTwistDropSide q = lowerTwistDropAxis q := by
        apply C₃.injOn hDrop hDropAxis
        rw [hC₃Eq,hC₃Eq]
        exact hQEq
      exact ⟨congrArg (fun z : LowerTwistNormalSource => z.2.1) hDropEq,
        congrArg (fun z : LowerTwistNormalSource => z.2.2) hDropEq⟩
    · rintro ⟨hs,hw⟩
      change (U (q.1.1,q.2.1)).2 + q.2.2 • (Complex.I * ν q.1.1) = 0
      rw [hs,hw,hAxis q.1.1 ht]
      simp
  · intro t ht s hs
    let q := lowerTwistBaseline t s
    have hqBox : q ∈ lowerTwistBox ε := lowerTwistBaseline_mem hε ht hs
    obtain ⟨_,_,_,_,hBand,hK,hV⟩ := hAll hqBox
    have hBand' : (t,s) ∈ D := hBand
    have hP : Ψ q = P (t,s) := by
      rw [hΨ]
      change Φ (lowerTwistRead U γ ν ((t,0),(s,0))) = _
      simp only [lowerTwistRead,zero_smul,add_zero]
      exact Φ.right_inv (hJet.target_and_sheet (t,s) hBand').1
    have hInv : Ψ.symm (P (t,s)) = q := by
      rw [← hP]
      exact Ψ.left_inv (hΨS.symm ▸ hqBox)
    exact ⟨hBand',hK,hP,hV,hInv⟩
  · intro t ht
    let q := lowerTwistBaseline t 0
    have hq : q ∈ lowerTwistBox ε := lowerTwistBaseline_mem hε ht (mem_ball_self hε)
    obtain ⟨_,hTube,_,_,hBand,_,_⟩ := hAll hq
    have htM : t ∈ M := hBand.1
    have hGAxis : G q = (γ t,0) := by
      change lowerTwistRead U γ ν ((t,0),(0,0)) = _
      simp only [lowerTwistRead,zero_smul,add_zero]
      exact hAxis t htM
    refine ⟨(hΨ q).trans ((congrArg Φ hGAxis).trans (hArc t (hMJ htM)).2.1),?_⟩
    have hGM : MDifferentiableAt LowerTwistModel TubeModel G q := by
      change MDifferentiableAt LowerTwistModel (IPlane.prod IPlane) G q
      rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
      exact ((hG.contDiffAt (hD₄.mem_nhds hBand)).differentiableAt (by simp)).mdifferentiableAt
    have hΦM : MDifferentiableAt TubeModel JFour Φ (G q) := Φ.mdifferentiableAt (by simp) hTube
    have hDG : mfderiv LowerTwistModel TubeModel G q = fderiv ℝ G q := by
      change mfderiv LowerTwistModel (IPlane.prod IPlane) G q = _
      rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
      exact mfderiv_eq_fderiv
    have hEval : fderiv ℝ G q lowerTwistSheetVector =
        (Complex.I * fderiv ℝ γ t (1 : ℝ),0) := by
      rw [lowerTwistRead_fderiv U γ ν (hUD t htM) (hγVD t htM) (hνD t)]
      simp only [lowerTwistSheetVector,one_smul,zero_smul]
      change fderiv ℝ U (t,0) (0 : Plane) +
        (Complex.I * fderiv ℝ γ t (1 : ℝ),0) = _
      rw [map_zero,zero_add]
    let w : TangentSpace LowerTwistModel q := lowerTwistSheetVector
    have hInner : mfderiv LowerTwistModel TubeModel G q w =
        (Complex.I * fderiv ℝ γ t (1 : ℝ),0) :=
      (DFunLike.congr_fun hDG w).trans hEval
    have hFunction : (Ψ : LowerTwistSource → X) = Φ ∘ G := funext hΨ
    change mfderiv LowerTwistModel JFour Ψ q w = _
    rw [hFunction]
    exact (mfderiv_comp_apply q hΦM hGM w).trans (by rw [hInner,hGAxis])

end Poincare4D.ActualNativeWhitneyLowerTwistChart
#print axioms Poincare4D.ActualNativeWhitneyLowerTwistChart.nativeWhitneyLowerTwistChartTarget_holds
