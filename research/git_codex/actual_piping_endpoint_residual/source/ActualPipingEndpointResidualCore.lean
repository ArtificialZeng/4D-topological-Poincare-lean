import ActualPipingEndpointResidualLiteral
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualPipingEndpointResidual
open ManifoldArcRealization (ArcModel ArcParameters)
open ActualNativeWhitneyPipingTransitionBlocks (PipingNormal)

/-- At zero normal displacement the derivative of the base uses the current
normal block itself. Derivatives of the moving block multiply zero. -/
private theorem pipingNormalBase_derivative
    (B : ℝ → PipingNormal →L[ℝ] PipingNormal) (t : ℝ)
    (hB : DifferentiableAt ℝ B t) :
    HasFDerivAt (pipingEndpointNormalBase B)
      ((ContinuousLinearMap.fst ℝ ℝ PipingNormal).prod
        ((B t).comp (ContinuousLinearMap.snd ℝ ℝ PipingNormal))) (t,0) := by
  let π₁ := ContinuousLinearMap.fst ℝ ℝ PipingNormal
  let π₂ := ContinuousLinearMap.snd ℝ ℝ PipingNormal
  let M := (fderiv ℝ B t).comp π₁
  have hRead : HasFDerivAt (B ∘ π₁) M (t,0) :=
    hB.hasFDerivAt.comp (t,0) π₁.hasFDerivAt
  have hEval := hRead.clm_apply (π₂.hasFDerivAt (x := (t,0)))
  change HasFDerivAt (fun z : ArcParameters => B z.1 z.2)
    ((B t).comp π₂ + M.flip 0) (t,0) at hEval
  have hZero : M.flip (0 : PipingNormal) = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    change M z 0 = 0
    exact (M z).map_zero
  rw [hZero,add_zero] at hEval
  exact π₁.hasFDerivAt.prodMk hEval

theorem actualPipingEndpointResidualTarget_holds : actualPipingEndpointResidualTarget := by
  intro U c δ a B J box hδ hSource hAxis hCoefficients hBlock
  let x : ArcParameters := (c,0)
  let ε := δ/4
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεδ : ε < δ := by dsimp [ε]; linarith
  let b : ContDiffBump x :=
    { rIn := ε
      rOut := δ/2
      rIn_pos := hε
      rIn_lt_rOut := by dsimp [ε]; linarith }
  let χ : ArcParameters → ℝ := b
  let R := pipingEndpointResidual U B χ
  let σ := fun t : ℝ => χ (t,0) • a t
  let small := ball c ε ×ˢ ball (0 : PipingNormal) ε
  have hBox : box = ball x δ := by
    change ball c δ ×ˢ ball (0 : PipingNormal) δ = _
    rw [ball_prod_same]
  have hSmall : small = ball x ε := by
    change ball c ε ×ˢ ball (0 : PipingNormal) ε = _
    rw [ball_prod_same]
  have hSmallBox : small ⊆ box := by
    rw [hSmall,hBox]
    exact ball_subset_ball hεδ.le
  have hOpen : IsOpen box := isOpen_ball.prod isOpen_ball
  have hχ : ContDiff ℝ ∞ χ := b.contDiff
  have hχSupp : tsupport χ ⊆ box := by
    change tsupport (b : ArcParameters → ℝ) ⊆ box
    rw [b.tsupport_eq,hBox]
    exact closedBall_subset_ball (half_lt_self hδ)
  have hRSupp : tsupport R ⊆ box := by
    apply Subset.trans _ hχSupp
    apply closure_mono
    intro z hz
    change R z ≠ 0 at hz
    change χ z ≠ 0
    intro hZero
    apply hz
    change χ z • (U z - pipingEndpointNormalBase B z) = 0
    rw [hZero,zero_smul]
  let f : ArcParameters → ArcParameters := U
  let S := U.source
  have hMF : ContMDiffOn ArcModel ArcModel ∞ f S := U.contMDiffOn
  have hf : ContDiffOn ℝ ∞ f S := by
    dsimp only [ArcModel] at hMF
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod] at hMF
    exact contMDiffOn_iff_contDiffOn.mp hMF
  have ha : ContDiffOn ℝ ∞ a J := hCoefficients.fst
  have hB : ContDiffOn ℝ ∞ B J := hCoefficients.snd
  have hBT : ContDiffOn ℝ ∞ (B ∘ Prod.fst) box :=
    hB.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)
  have hBase : ContDiffOn ℝ ∞ (pipingEndpointNormalBase B) box :=
    contDiffOn_fst.prodMk (hBT.clm_apply contDiffOn_snd)
  have hRBox : ContDiffOn ℝ ∞ R box := hχ.contDiffOn.smul ((hf.mono hSource).sub hBase)
  have hZeroGerm (z : ArcParameters) (hz : z ∉ tsupport χ) :
      R =ᶠ[𝓝 z] (fun _ : ArcParameters => (0 : ArcParameters)) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with w hw
    change χ w = 0 at hw
    change χ w • (U w - pipingEndpointNormalBase B w) = 0
    rw [hw,zero_smul]
  have hR : ContDiff ℝ ∞ R := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport χ
    · exact hRBox.contDiffAt (hOpen.mem_nhds (hχSupp hz))
    · exact (contDiffAt_const (c := (0 : ArcParameters))).congr_of_eventuallyEq (hZeroGerm z hz)
  let axis : ℝ → ArcParameters := fun t => (t,0)
  have hAxisSmooth : ContDiff ℝ ∞ axis := contDiff_id.prodMk contDiff_const
  have hχAxis : ContDiff ℝ ∞ (χ ∘ axis) := hχ.comp hAxisSmooth
  have hσJ : ContDiffOn ℝ ∞ σ J := hχAxis.contDiffOn.smul ha
  have hOutside (t : ℝ) (ht : t ∉ J) : axis t ∉ tsupport χ := fun hs => ht (hχSupp hs).1
  have hσGerm (t : ℝ) (ht : t ∉ J) :
      σ =ᶠ[𝓝 t] (fun _ : ℝ => (0 : PipingNormal →L[ℝ] ℝ)) := by
    have hχGerm : χ =ᶠ[𝓝 (axis t)] 0 := notMem_tsupport_iff_eventuallyEq.mp (hOutside t ht)
    filter_upwards [hχGerm.comp_tendsto hAxisSmooth.continuous.continuousAt.tendsto] with s hs
    change χ (s,0) = 0 at hs
    change χ (s,0) • a s = 0
    rw [hs,zero_smul]
  have hσ : ContDiff ℝ ∞ σ := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t ∈ J
    · exact hσJ.contDiffAt (isOpen_ball.mem_nhds ht)
    · exact (contDiffAt_const (c := (0 : PipingNormal →L[ℝ] ℝ))).congr_of_eventuallyEq
        (hσGerm t ht)
  have hAxisDiff (t : ℝ) (ht : t ∈ J) :
      f (t,0) - pipingEndpointNormalBase B (t,0) = 0 := by
    change U (t,0) - (t,B t 0) = 0
    rw [hAxis t ht,map_zero,sub_self]
  have hRZero (t : ℝ) : R (t,0) = 0 := by
    by_cases ht : t ∈ J
    · change χ (t,0) • (f (t,0)-pipingEndpointNormalBase B (t,0)) = 0
      rw [hAxisDiff t ht,smul_zero]
    · exact (hZeroGerm (t,0) (hOutside t ht)).eq_of_nhds
  have hDerivative (t s : ℝ) (w : PipingNormal) :
      fderiv ℝ R (t,0) (s,w) = (σ t w,0) := by
    by_cases ht : t ∈ J
    · let z : ArcParameters := (t,0)
      have hz : z ∈ S := hSource ⟨ht,mem_ball_self hδ⟩
      have hUAt := ((hf.contDiffAt (U.open_source.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      have hBAt := (hB.contDiffAt (isOpen_ball.mem_nhds ht)).differentiableAt (by simp)
      have hBaseAt := pipingNormalBase_derivative B t hBAt
      have hχAt := (hχ.differentiable (by simp) z).hasFDerivAt
      have hProd := hχAt.smul (hUAt.sub hBaseAt)
      have hEval := DFunLike.congr_fun hProd.fderiv (s,w)
      change fderiv ℝ R z (s,w) = χ z • (fderiv ℝ f z (s,w) - (s,B t w)) +
        (fderiv ℝ χ z (s,w)) • (f z-pipingEndpointNormalBase B z) at hEval
      have hNative : mfderiv ArcModel ArcModel f z = fderiv ℝ f z := by
        dsimp only [ArcModel]
        rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
        exact mfderiv_eq_fderiv
      have hRead : fderiv ℝ f z (s,w) = (s+a t w,B t w) :=
        (DFunLike.congr_fun hNative (s,w)).symm.trans (hBlock t ht s w)
      rw [hRead,hAxisDiff t ht,smul_zero,add_zero] at hEval
      have hSub : ((s+a t w,B t w) : ArcParameters)-(s,B t w) = (a t w,0) :=
        Prod.ext (by simp) (sub_self _)
      rw [hSub] at hEval
      have hShear : σ t w = χ z • a t w := by
        change (χ z • a t) w = χ z • a t w
        rw [smul_apply]
      rw [hShear]
      change fderiv ℝ R z (s,w) = (χ z • a t w,0)
      simpa only [Prod.smul_mk,smul_zero] using hEval
    · have hD : HasFDerivAt R (0 : ArcParameters →L[ℝ] ArcParameters) (t,0) :=
        (hasFDerivAt_const (0 : ArcParameters) ((t,0) : ArcParameters)).congr_of_eventuallyEq
          (hZeroGerm (t,0) (hOutside t ht))
      have hσ0 : σ t = 0 := (hσGerm t ht).eq_of_nhds
      calc
        fderiv ℝ R (t,0) (s,w) = (0 : ArcParameters) := DFunLike.congr_fun hD.fderiv (s,w)
        _ = (σ t w,0) := Prod.ext (DFunLike.congr_fun hσ0 w).symm rfl
  refine ⟨χ,ε,hε,hεδ,hχ,hχSupp,hR,hRSupp,hσ,hRZero,hDerivative,?_⟩
  intro z hz
  have hχOne : χ z = 1 := b.one_of_mem_closedBall (ball_subset_closedBall (hSmall ▸ hz))
  refine ⟨hSource (hSmallBox hz),hχOne,?_⟩
  change pipingEndpointNormalBase B z + χ z • (U z-pipingEndpointNormalBase B z) = U z
  rw [hχOne,one_smul]
  abel

end Poincare4D.ActualPipingEndpointResidual
#print axioms Poincare4D.ActualPipingEndpointResidual.actualPipingEndpointResidualTarget_holds
