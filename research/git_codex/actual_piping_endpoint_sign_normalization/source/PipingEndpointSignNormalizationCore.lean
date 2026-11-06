import PipingEndpointSignNormalizationLiteral
import NativeWhitneyPipingTransitionBlocksCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualPipingEndpointSignNormalization
open ManifoldRelativeImmersion (JFour)
open ManifoldArcRealization (ArcModel ArcParameters)
open ActualNativeWhitneyPipingUpperAdaptedChart (PipingModel PipingParameters pipingEndpointBox)
open ActualNativeWhitneyPipingTransitionBlocks
  (PipingNormal pipingToArcCoordinates arcToPipingCoordinates nativeWhitneyPipingTransitionBlocksTarget_holds)

private theorem normalSign_apply (flip : Bool) (v : PipingNormal) (i : Fin 3) :
    pipingNormalSignChange flip v i =
      if flip && decide (i = 2) then -v i else v i := by
  simp only [pipingNormalSignChange,ContinuousLinearEquiv.piCongrRight_apply]
  split <;> rfl

private theorem matrixSign_det (flip : Bool) :
    (pipingNormalMatrix (pipingNormalSignChange flip).toContinuousLinearMap).det =
      if flip then -1 else 1 := by
  let d : Fin 3 → ℝ := fun i => if flip && decide (i = 2) then -1 else 1
  have hMatrix : pipingNormalMatrix (pipingNormalSignChange flip).toContinuousLinearMap =
      Matrix.diagonal d := by
    ext i j
    rw [pipingNormalMatrix,LinearMap.toMatrix_apply,Pi.basisFun_repr]
    change pipingNormalSignChange flip (Pi.basisFun ℝ (Fin 3) j) i = Matrix.diagonal d i j
    rw [normalSign_apply,Matrix.diagonal_apply]
    by_cases h : i = j
    · subst j
      cases flip <;> simp [Pi.basisFun_apply,d]
    · cases flip <;> simp [Pi.basisFun_apply,d,h]
  rw [hMatrix,Matrix.det_diagonal,Fin.prod_univ_three]
  cases flip <;> norm_num [d]

private theorem normalMatrix_det_comp (A B : PipingNormal →L[ℝ] PipingNormal) :
    (pipingNormalMatrix (A.comp B)).det =
      (pipingNormalMatrix A).det * (pipingNormalMatrix B).det := by
  simp only [pipingNormalMatrix,ContinuousLinearMap.toLinearMap_comp]
  rw [LinearMap.toMatrix_comp (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3))
    (Pi.basisFun ℝ (Fin 3)),Matrix.det_mul]

theorem pipingExtraReflectionTarget_holds : pipingExtraReflectionTarget := by
  intro flip
  let D : Diffeomorph PipingModel PipingModel PipingParameters PipingParameters ∞ :=
    (pipingExtraSignChange flip).toDiffeomorph
  let J := D.toPartialDiffeomorph
  have hMap (q : PipingParameters) :
      J q = (q.1,(q.2.1,if flip then -q.2.2 else q.2.2)) := by
    change pipingExtraSignChange flip q = _
    cases flip <;> rfl
  refine ⟨J,rfl,rfl,?_,hMap,?_,?_,?_,?_,?_,matrixSign_det flip⟩
  · intro q
    refine ⟨rfl,?_⟩
    change (pipingExtraSignChange flip).symm q = pipingExtraSignChange flip q
    cases flip <;> rfl
  · intro c r q
    rw [hMap]
    cases flip <;> simp [pipingEndpointBox,Metric.mem_ball,Real.dist_eq]
  · intro t
    rw [hMap]
    cases flip <;> simp
  · intro c q
    rw [hMap]
    cases flip <;> simp
  · intro q
    rw [hMap]
  · intro z
    rw [hMap]
    apply Prod.ext
    · rfl
    · funext i
      change (![z.2 0,z.2 1,if flip then -(z.2 2) else z.2 2] : PipingNormal) i =
        pipingNormalSignChange flip z.2 i
      rw [normalSign_apply]
      fin_cases i <;> cases flip <;> rfl

/-- The change is derived from the actual two endpoint overlaps with the
same tube. Only the last upper coordinate may be reflected. -/
theorem nativePipingEndpointSignNormalizationTarget_holds :
    nativePipingEndpointSignNormalizationTarget := by
  intro X _ _ _ _ β g γ R Q T r hT ε₀ ε₁ E₀ E₁ hε₀ hε₁ hE₀ hE₁ hAxis₀ hAxis₁ cap disk _hCap₀ hCap₁ hDisk₀
  have hc₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hc₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨_,U₀,δ₀,_,_,hU₀,hU₀sym,hUSrc₀,hδ₀,hδ₀lt,hRoom₀,hUAxis₀,hBlocks₀⟩ :=
    nativeWhitneyPipingTransitionBlocksTarget_holds X β γ Q T r hT 0 ε₀ E₀
      hc₀ hε₀ hE₀ hAxis₀
  obtain ⟨L₁,U₁,δ₁,hL₁,hL₁sym,hU₁,hU₁sym,hUSrc₁,hδ₁,hδ₁lt,hRoom₁,hUAxis₁,hBlocks₁⟩ :=
    nativeWhitneyPipingTransitionBlocksTarget_holds X β γ Q T r hT 1 ε₁ E₁
      hc₁ hε₁ hE₁ hAxis₁
  rcases hBlocks₀ with ⟨a₀,B₀,hSmooth₀,hJoint₀,hBlock₀⟩
  rcases hBlocks₁ with ⟨a₁,B₁,hSmooth₁,hJoint₁,hBlock₁⟩
  let m₀ := (pipingNormalMatrix (B₀ 0)).det
  let m₁ := (pipingNormalMatrix (B₁ 1)).det
  obtain ⟨N₀,hN₀⟩ := (hBlock₀ 0 (mem_ball_self hδ₀)).1
  obtain ⟨N₁,hN₁⟩ := (hBlock₁ 1 (mem_ball_self hδ₁)).1
  have hm₀ : m₀ ≠ 0 := by
    change (pipingNormalMatrix (B₀ 0)).det ≠ 0
    rw [← hN₀]
    exact (N₀.toLinearEquiv.isUnit_det _ _).ne_zero
  have hm₁ : m₁ ≠ 0 := by
    change (pipingNormalMatrix (B₁ 1)).det ≠ 0
    rw [← hN₁]
    exact (N₁.toLinearEquiv.isUnit_det _ _).ne_zero
  let flip : Bool := decide (m₀*m₁ < 0)
  have hFlip : flip = true ↔ m₀*m₁ < 0 := by simp [flip]
  obtain ⟨J,hJSource,hJTarget,hJ,hJFormula,hJBox,hJAxis,hJCap,_,hJOrder,hJDet⟩ :=
    pipingExtraReflectionTarget_holds flip
  let E₁' := J.trans E₁
  have hE₁'Source : E₁'.source = E₁.source := by
    change J.source ∩ J ⁻¹' E₁.source = E₁.source
    ext q
    simp only [hJSource,hE₁,mem_inter_iff,mem_univ,true_and,mem_preimage,hJBox]
  have hE₁'Target : E₁'.target = E₁.target := by
    change E₁.target ∩ E₁.symm ⁻¹' J.target = E₁.target
    simp only [hJTarget,preimage_univ,inter_univ]
  have hE₁' (q : PipingParameters) : E₁' q = E₁ (pipingExtraSignChange flip q) :=
    congrArg E₁ (hJ q).1
  have hE₁'Inv (x : X) : E₁'.symm x = pipingExtraSignChange flip (E₁.symm x) :=
    (hJ (E₁.symm x)).2.trans (hJ (E₁.symm x)).1
  have hE₁'Point (q : PipingParameters) (_hTime : q.2.1 = 1) (hv : q.2.2 = 0) :
      E₁' q = E₁ q := by
    change E₁ (J q) = E₁ q
    apply congrArg E₁
    rw [hJFormula]
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · rw [hv]
        cases flip <;> simp
  have hE₁'Axis (t : ℝ) (ht : t ∈ ball (1 : ℝ) ε₁) : E₁' (0,(t,0)) = β (γ t) := by
    change E₁ (J (0,(t,0))) = β (γ t)
    rw [hJAxis]
    exact hAxis₁ t ht
  have hCap₁' : pipingEndpointCapRead E₁' 1 (g '' closedBall (0 : ℂ) R) := by
    constructor
    · intro q hq
      change E₁ (J q) ∈ g '' closedBall (0 : ℂ) R ↔ q.2.1 = 1 ∧ q.2.2 = 0
      have hJq : J q ∈ E₁.source := by
        have hqBox : q ∈ pipingEndpointBox 1 ε₁ := by rwa [hE₁'Source,hE₁] at hq
        rw [hE₁]
        exact (hJBox 1 ε₁ q).mpr hqBox
      exact (hCap₁.1 (J q) hJq).trans (hJCap 1 q)
    · intro x hx
      have hx₁ : x ∈ E₁.target := hE₁'Target ▸ hx
      change x ∈ g '' closedBall (0 : ℂ) R ↔
        (J.symm (E₁.symm x)).2.1 = 1 ∧ (J.symm (E₁.symm x)).2.2 = 0
      rw [(hJ (E₁.symm x)).2]
      exact (hCap₁.2 x hx₁).trans (hJCap 1 (E₁.symm x)).symm
  obtain ⟨_,U₁',δ₁',_,_,hU₁',hU₁'sym,hUSrc₁',hδ₁',hδ₁'lt,hRoom₁',hUAxis₁',hBlocks₁'⟩ :=
    nativeWhitneyPipingTransitionBlocksTarget_holds X β γ Q T r hT 1 ε₁ E₁'
      hc₁ hε₁ (hE₁'Source.trans hE₁) hE₁'Axis
  rcases hBlocks₁' with ⟨a₁',B₁',hSmooth₁',hJoint₁',hBlock₁'⟩
  let Jₐ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (pipingNormalSignChange flip)
  have hJₐAxis (t : ℝ) : Jₐ (t,0) = (t,0) := by simp [Jₐ]
  have hCoord (z : ArcParameters) :
      arcToPipingCoordinates (Jₐ z) = J (arcToPipingCoordinates z) := by
    apply L₁.injective
    calc
      L₁ (arcToPipingCoordinates (Jₐ z)) = Jₐ z := by
        rw [← hL₁sym,L₁.apply_symm_apply]
      _ = L₁ (J (arcToPipingCoordinates z)) := by
        rw [hL₁,hJOrder]
        rfl
  have hComp : (U₁' : ArcParameters → ArcParameters) = U₁ ∘ Jₐ := by
    funext z
    change U₁' z = U₁ (Jₐ z)
    rw [hU₁',hU₁,hCoord]
    rfl
  have hU₁Smooth : ContDiffOn ℝ ∞ (U₁ : ArcParameters → ArcParameters) U₁.source := by
    let f : ArcParameters → ArcParameters := U₁
    let S := U₁.source
    have h : ContMDiffOn ArcModel ArcModel ∞ f S := U₁.contMDiffOn
    dsimp only [ArcModel] at h
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod] at h
    exact contMDiffOn_iff_contDiffOn.mp h
  have hMF (f : ArcParameters → ArcParameters) (z : ArcParameters) :
      mfderiv ArcModel ArcModel f z = fderiv ℝ f z := by
    dsimp only [ArcModel]
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact mfderiv_eq_fderiv
  have hRead (t : ℝ) (ht : t ∈ ball (1 : ℝ) δ₁ ∩ ball 1 δ₁') :
      a₁' t = (a₁ t).comp (pipingNormalSignChange flip).toContinuousLinearMap ∧
      B₁' t = (B₁ t).comp (pipingNormalSignChange flip).toContinuousLinearMap ∧
      (pipingNormalMatrix (B₁' t)).det =
        if flip then -(pipingNormalMatrix (B₁ t)).det else (pipingNormalMatrix (B₁ t)).det := by
    have hAt : DifferentiableAt ℝ (U₁ : ArcParameters → ArcParameters) (Jₐ (t,0)) := by
      rw [hJₐAxis]
      exact (hU₁Smooth.contDiffAt (U₁.open_source.mem_nhds
        (hRoom₁ ⟨ht.1,mem_ball_self hδ₁⟩))).differentiableAt (by simp)
    have hDeriv := (hAt.hasFDerivAt.comp (t,0) Jₐ.toContinuousLinearMap.hasFDerivAt).fderiv
    rw [← hComp,hJₐAxis,← hMF,← hMF] at hDeriv
    have hPair (v : PipingNormal) : (a₁' t v,B₁' t v) =
        (a₁ t (pipingNormalSignChange flip v),B₁ t (pipingNormalSignChange flip v)) := by
      have he := DFunLike.congr_fun hDeriv ((0 : ℝ),v)
      change mfderiv ArcModel ArcModel U₁' (t,0) (0,v) =
        mfderiv ArcModel ArcModel U₁ (t,0) (0,pipingNormalSignChange flip v) at he
      rw [(hBlock₁' t ht.2).2,(hBlock₁ t ht.1).2,zero_add,zero_add] at he
      exact he
    have ha : a₁' t = (a₁ t).comp (pipingNormalSignChange flip).toContinuousLinearMap :=
      ContinuousLinearMap.ext (fun v => congrArg Prod.fst (hPair v))
    have hB : B₁' t = (B₁ t).comp (pipingNormalSignChange flip).toContinuousLinearMap :=
      ContinuousLinearMap.ext (fun v => congrArg Prod.snd (hPair v))
    refine ⟨ha,hB,?_⟩
    rw [hB,normalMatrix_det_comp,hJDet]
    cases flip <;> simp
  have hPositive : 0 < m₀ * (pipingNormalMatrix (B₁' 1)).det := by
    have hd := (hRead 1 ⟨mem_ball_self hδ₁,mem_ball_self hδ₁'⟩).2.2
    change (pipingNormalMatrix (B₁' 1)).det = (if flip then -m₁ else m₁) at hd
    by_cases hneg : m₀*m₁ < 0
    · rw [hd]
      simpa only [hFlip.mpr hneg,↓reduceIte,mul_neg] using neg_pos.mpr hneg
    · have hfalse : flip ≠ true := fun h => hneg (hFlip.mp h)
      have hIf : (if flip then -m₁ else m₁) = m₁ := by
        split
        · contradiction
        · rfl
      rw [hd,hIf]
      exact lt_of_le_of_ne (le_of_not_gt hneg) (mul_ne_zero hm₀ hm₁).symm
  exact ⟨flip,E₁',U₀,U₁,U₁',δ₀,δ₁,δ₁',a₀,a₁,a₁',B₀,B₁,B₁',
    hE₁'Source,hE₁'Target,hE₁',hE₁'Inv,hE₁'Point,hE₁'Axis,hCap₁',hDisk₀,
    ⟨hU₀,hU₀sym,hUSrc₀,hδ₀,hδ₀lt,hRoom₀,hUAxis₀,hSmooth₀,hJoint₀,hBlock₀⟩,
    ⟨hU₁,hU₁sym,hUSrc₁,hδ₁,hδ₁lt,hRoom₁,hUAxis₁,hSmooth₁,hJoint₁,hBlock₁⟩,
    ⟨hU₁',hU₁'sym,hUSrc₁',hδ₁',hδ₁'lt,hRoom₁',hUAxis₁',hSmooth₁',hJoint₁',hBlock₁'⟩,
    hFlip,hRead,hPositive⟩

end Poincare4D.ActualPipingEndpointSignNormalization
#print axioms Poincare4D.ActualPipingEndpointSignNormalization.pipingExtraReflectionTarget_holds
#print axioms Poincare4D.ActualPipingEndpointSignNormalization.nativePipingEndpointSignNormalizationTarget_holds
