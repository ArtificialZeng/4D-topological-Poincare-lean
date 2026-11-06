import NativeWhitneyMiddleSphereLiftLiteral
import NativeWhitneyEdgeNormalColumnsCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyMiddleSphereLift
open WholeWhitneyCollar (Plane planeModel)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyCompleteEdgeStrip (edgeBand)
open ActualNativeWhitneyEdgeNormalColumns (nativeWhitneyEdgeNormalColumnsTarget_holds)

theorem nativeWhitneyMiddleSphereLiftTarget_holds : nativeWhitneyMiddleSphereLiftTarget := by
  intro X _ _ _ _ S Γ e Φ W U ρ l u P ν s t a b r hS hSR heSource hΓ hUnit hr hOuter hMiddle
    d γ A hChart hP hTarget hν hRead w
  have hChartCopy := hChart
  obtain ⟨hρ,_,hSource,_,_,hγSmooth,_,hγReg,hData⟩ := hChartCopy
  let xAxis : ℝ → Plane := fun k => (k,0)
  let yAxis : ℝ → ℂ × ℂ := fun k => (γ k,0)
  let vAxis : ℝ → ℂ := fun k => fderiv ℝ γ k (1 : ℝ)
  have hSrc (k : ℝ) (hk : k ∈ Ioo a b) : yAxis k ∈ Φ.source := by
    rw [hSource]
    exact ⟨(hData k (hMiddle hk)).1,mem_ball_self hρ⟩
  have hBase (k : ℝ) (hk : k ∈ Ioo a b) : P (xAxis k) = Φ (yAxis k) :=
    (hP.axis k (hOuter hk)).trans (hData k (hMiddle hk)).2.1.symm
  have heΓ (k : ℝ) (hk : k ∈ Ioo a b) : Γ k ∈ e.source := by
    rw [heSource]
    simp only [mem_compl_iff,mem_singleton_iff]
    exact fun he => (ne_of_gt (hUnit (hMiddle hk)).1) (hΓ he)
  have heTar (k : ℝ) (hk : k ∈ Ioo a b) : γ k ∈ e.target := e.map_source (heΓ k hk)
  have heIso (k : ℝ) (hk : k ∈ Ioo a b) :
      (mfderiv IPlane SphereModel e.symm (γ k)).IsInvertible :=
    (e.symm.isLocalDiffeomorphAt IPlane SphereModel ∞ (heTar k hk)).isInvertible_mfderiv (by simp)
  have hSheetDeriv (k : ℝ) (hk : k ∈ Ioo a b) : mfderiv IPlane JFour d (γ k) =
      (mfderiv SphereModel JFour S (Γ k)).comp (mfderiv IPlane SphereModel e.symm (γ k)) := by
    have he : e.symm (γ k) = Γ k := e.left_inv (heΓ k hk)
    have h := mfderiv_comp (γ k) (hS.mdifferentiableAt (by simp))
      (e.symm.mdifferentiableAt (by simp) (heTar k hk))
    rw [he] at h
    exact h
  have hSheetRank (k : ℝ) (hk : k ∈ Ioo a b) : Injective (mfderiv IPlane JFour d (γ k)) := by
    rw [hSheetDeriv k hk]
    exact (hSR (Γ k)).comp (heIso k hk).injective
  have hRange (k : ℝ) (hk : k ∈ Ioo a b) :
      (mfderiv IPlane JFour d (γ k)).range = (mfderiv SphereModel JFour S (Γ k)).range := by
    rw [hSheetDeriv k hk]
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨mfderiv IPlane SphereModel e.symm (γ k) x,rfl⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨y,hy⟩ := (heIso k hk).surjective x
      exact ⟨y,congrArg (mfderiv SphereModel JFour S (Γ k)) hy⟩
  have hVelocity : ContinuousOn vAxis (Ioo a b) :=
    ((hγSmooth.continuousOn_fderiv_of_isOpen isOpen_Ioo (by simp)).clm_apply continuousOn_const).mono hMiddle
  let inp : ℝ → TangentBundle TubeModel (ℂ × ℂ) := fun k =>
    ⟨yAxis k,(Complex.I * vAxis k,0)⟩
  have hInput : ContinuousOn inp (Ioo a b) := by
    have hFirst : ContinuousOn (fun k => (⟨γ k,Complex.I * vAxis k⟩ : TangentBundle IPlane ℂ))
        (Ioo a b) :=
      (tangentBundleModelSpaceHomeomorph IPlane).symm.continuous.comp_continuousOn
        ((hγSmooth.continuousOn.mono hMiddle).prodMk (continuousOn_const.mul hVelocity))
    have hProd : Continuous (fun q : TangentBundle IPlane ℂ × TangentBundle IPlane ℂ =>
        (equivTangentBundleProd IPlane ℂ IPlane ℂ).symm q) :=
      (contMDiff_equivTangentBundleProd_symm (I := IPlane) (I' := IPlane) (n := ∞)).continuous
    exact hProd.comp_continuousOn (hFirst.prodMk
      (continuousOn_const (c := (⟨0,0⟩ : TangentBundle IPlane ℂ))))
  have hTangent : ContinuousOn (fun k => tangentMap TubeModel JFour Φ (inp k)) (Ioo a b) := by
    apply isOpen_Ioo.continuousOn_iff.mpr
    intro k hk
    have hΦ := Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds (hSrc k hk))
    exact (hΦ.continuousAt_tangentMap (x₀ := inp k) (by simp)).comp
      (hInput.continuousAt (isOpen_Ioo.mem_nhds hk))
  refine ⟨hTangent.congr ?_,?_⟩
  · intro k hk
    change (⟨P (xAxis k),mfderiv TubeModel JFour Φ (yAxis k) (Complex.I * vAxis k,0)⟩ :
      TangentBundle JFour X) = ⟨Φ (yAxis k),mfderiv TubeModel JFour Φ (yAxis k) (Complex.I * vAxis k,0)⟩
    rw [hBase k hk]
  · intro k hk D L V
    have hp : (k,0) ∈ edgeBand s t r := ⟨hOuter hk,neg_lt_zero.mpr hr,hr⟩
    have hBand : IsOpen (edgeBand s t r) := isOpen_Ioo.prod isOpen_Ioo
    have hPD : MDifferentiableAt planeModel JFour P (xAxis k) :=
      (hP.smooth.contMDiffAt (hBand.mem_nhds hp)).mdifferentiableAt (by simp)
    have hΦD : MDifferentiableAt TubeModel JFour Φ (yAxis k) := Φ.mdifferentiableAt (by simp) (hSrc k hk)
    have hxD : HasDerivAt xAxis ((1,0) : Plane) k :=
      (hasDerivAt_id k).prodMk (hasDerivAt_const k (0 : ℝ))
    have hxM : MDifferentiableAt 𝓘(ℝ,ℝ) planeModel xAxis k := hxD.differentiableAt.mdifferentiableAt
    have hxd : mfderiv 𝓘(ℝ,ℝ) planeModel xAxis k (1 : ℝ) = (1,0) := by
      rw [mfderiv_eq_fderiv,hxD.hasFDerivAt.fderiv]
      change (1 : ℝ) • ((1,0) : Plane) = (1,0)
      exact one_smul ℝ _
    have hγD : MDifferentiableAt 𝓘(ℝ,ℝ) IPlane γ k :=
      ((hγSmooth.contDiffAt (isOpen_Ioo.mem_nhds (hMiddle hk))).differentiableAt (by simp)).mdifferentiableAt
    have hcD : MDifferentiableAt 𝓘(ℝ,ℝ) IPlane (fun _ : ℝ => (0 : ℂ)) k := mdifferentiableAt_const
    have hyM : MDifferentiableAt 𝓘(ℝ,ℝ) TubeModel yAxis k := hγD.prodMk hcD
    have hyd : mfderiv 𝓘(ℝ,ℝ) TubeModel yAxis k (1 : ℝ) = (V,0) := by
      rw [mfderiv_prodMk hγD hcD]
      apply Prod.ext
      · change mfderiv 𝓘(ℝ,ℝ) IPlane γ k (1 : ℝ) = V
        rw [mfderiv_eq_fderiv]
        rfl
      · change mfderiv 𝓘(ℝ,ℝ) IPlane (fun _ : ℝ => (0 : ℂ)) k (1 : ℝ) = 0
        have hZero : mfderiv 𝓘(ℝ,ℝ) IPlane (fun _ : ℝ => (0 : ℂ)) k = 0 := mfderiv_const
        exact DFunLike.congr_fun hZero (1 : ℝ)
    have hAxis : P ∘ xAxis =ᶠ[𝓝 k] Φ ∘ yAxis := by
      filter_upwards [isOpen_Ioo.mem_nhds hk] with x hx
      exact hBase x hx
    have hAxisDeriv := hAxis.mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := JFour)
    rw [mfderiv_comp k hPD hxM,mfderiv_comp k hΦD hyM] at hAxisDeriv
    have hLong : D (1,0) = mfderiv TubeModel JFour Φ (γ k,0) (V,0) := by
      have he := DFunLike.congr_fun hAxisDeriv (1 : ℝ)
      change mfderiv planeModel JFour P (xAxis k) (mfderiv 𝓘(ℝ,ℝ) planeModel xAxis k 1) =
        mfderiv TubeModel JFour Φ (yAxis k) (mfderiv 𝓘(ℝ,ℝ) TubeModel yAxis k 1) at he
      exact (congrArg (mfderiv planeModel JFour P (xAxis k)) hxd).symm.trans
        (he.trans (congrArg (mfderiv TubeModel JFour Φ (yAxis k)) hyd))
    let E := mfderiv JFour TubeModel Φ.symm (P (k,0))
    let F := mfderiv TubeModel JFour Φ (γ k,0)
    have hReadAll (q : ℂ × ℂ) : E (F q) = q := by
      have hInv : Φ.symm ∘ Φ =ᶠ[𝓝 (yAxis k)] id := by
        filter_upwards [Φ.open_source.mem_nhds (hSrc k hk)] with p hp'
        exact Φ.left_inv hp'
      have hComp := mfderiv_comp (yAxis k)
        (Φ.symm.mdifferentiableAt (by simp) (Φ.map_source (hSrc k hk))) hΦD
      rw [hInv.mfderiv_eq,mfderiv_id] at hComp
      have he := DFunLike.congr_fun hComp q
      change q = mfderiv JFour TubeModel Φ.symm (Φ (yAxis k)) (F q) at he
      rw [← hBase k hk] at he
      exact he.symm
    have hReadW : E (w k) = (Complex.I * V,0) := hReadAll _
    have hLongRead : E (D (1,0)) = (V,0) := (congrArg E hLong).trans (hReadAll _)
    obtain ⟨_,hΦA,_,hdA,hOverlap⟩ := hData k (hMiddle hk)
    have hPd : P (k,0) = d (γ k) := (hP.axis k (hOuter hk)).trans hdA.symm
    have hwD : w k ∈ (mfderiv IPlane JFour d (γ k)).range := by
      apply (hOverlap.2.2.2.2.2 (w k)).mp
      rw [← hPd]
      change (E (w k)).2 = 0
      rw [hReadW]
    have hwL : w k ∈ L := by
      change w k ∈ (mfderiv SphereModel JFour S (Γ k)).range
      rw [← hRange k hk]
      exact hwD
    obtain ⟨_,_,hLine,hRank,_,_⟩ := nativeWhitneyEdgeNormalColumnsTarget_holds X Φ W U (range S)
      ρ l u d γ A P ν s t a b r hr hOuter hMiddle hChart hP hTarget hSheetRank hν hRead k hk
    rw [hRange k hk] at hLine hRank
    refine ⟨hLong,hReadW,hwL,hLine,hRank,?_⟩
    intro hZero
    have hwR : w k ∈ D.range := (Submodule.Quotient.mk_eq_zero D.range).mp hZero
    have hwInter : w k ∈ D.range ⊓ L := ⟨hwR,hwL⟩
    rw [hLine] at hwInter
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hwInter
    have hScale : E (c • D (1,0)) = c • (V,0) :=
      (map_smul E c (D (1,0))).trans (congrArg (fun q : ℂ × ℂ => c • q) hLongRead)
    have hPair : (Complex.I * V,(0 : ℂ)) = c • (V,0) :=
      hReadW.symm.trans ((congrArg E hc.symm).trans hScale)
    have hComplex : Complex.I * V = (c : ℂ) * V := by
      have he := congrArg Prod.fst hPair
      simpa only [Prod.smul_fst,Complex.real_smul] using he
    have hVne : V ≠ 0 := hγReg k (hMiddle hk)
    have hIm := congrArg Complex.im (mul_right_cancel₀ hVne hComplex)
    exact one_ne_zero (by simpa only [Complex.I_im,Complex.ofReal_im] using hIm)

end Poincare4D.ActualNativeWhitneyMiddleSphereLift
#print axioms Poincare4D.ActualNativeWhitneyMiddleSphereLift.nativeWhitneyMiddleSphereLiftTarget_holds
