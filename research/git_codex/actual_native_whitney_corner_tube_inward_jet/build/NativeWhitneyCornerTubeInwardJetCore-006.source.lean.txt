import NativeWhitneyCornerTubeInwardJetLiteral

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyCornerTubeInwardJet
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualSmoothMorseNormalProducts (E2)

/-- A read that vanishes on the whole local sheet annihilates its actual
native tangent range. The tube normal kernel is precisely that range. -/
theorem nativeWhitneyProjectedInwardJetTarget_holds : nativeWhitneyProjectedInwardJetTarget := by
  intro X _ _ _ _ sheet d W z c Φ π hOverlap hc hAxis A hA hA0 hNonzero
  obtain ⟨hW,hd,hSheet,hz,hΦ,hKernel⟩ := hOverlap
  let read : X → E2 := fun x => π (c x)
  have hπ : ContMDiff CornerModel 𝓘(ℝ,E2) ∞ (π : E2 × E2 → E2) :=
    π.contDiff.contMDiff
  have hRead : ContMDiffAt JFour 𝓘(ℝ,E2) ∞ read (d z) :=
    hπ.contMDiffAt.comp (d z) (c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hc))
  have hGerm : read ∘ d =ᶠ[𝓝 z] (fun _ : ℂ => (0 : E2)) := by
    filter_upwards [hW.mem_nhds hz,
      hd.continuous.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hc)] with y hy hyc
    exact hAxis _ hyc (hSheet hy)
  have hDZero : mfderiv IPlane 𝓘(ℝ,E2) (read ∘ d) z = 0 := by
    rw [hGerm.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
  have hReadDiff := hRead.mdifferentiableAt (by simp)
  have hdDiff : MDifferentiableAt IPlane JFour d z := hd.mdifferentiableAt (by simp)
  have hKill (w : TangentSpace IPlane z) :
      mfderiv JFour 𝓘(ℝ,E2) read (d z) (mfderiv IPlane JFour d z w) = 0 := by
    have hComp := mfderiv_comp_apply z hReadDiff hdDiff w
    have hAt := congrArg (fun L => L w) hDZero
    exact hComp.symm.trans hAt
  have hReadNe : mfderiv RealLineModel 𝓘(ℝ,E2) (read ∘ A) 0 (1 : ℝ) ≠ 0 := by
    rw [mfderiv_eq_fderiv]
    exact hNonzero
  have hTubeInv : ContMDiffAt JFour TubeModel ∞ Φ.symm (d z) :=
    Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hΦ)
  have hTube : ContMDiffAt RealLineModel TubeModel ∞ (Φ.symm ∘ A) 0 :=
    hTubeInv.comp_of_eq hA hA0
  have hADiff := hA.mdifferentiableAt (by simp)
  let v₀ : TangentSpace RealLineModel (0 : ℝ) := (1 : ℝ)
  have hTubeJet : (mfderiv RealLineModel TubeModel (Φ.symm ∘ A) 0 (1 : ℝ)).2 ≠ 0 := by
    intro hZero
    have hComp : mfderiv RealLineModel TubeModel (Φ.symm ∘ A) 0 v₀ =
        mfderiv JFour TubeModel Φ.symm (d z) (mfderiv RealLineModel JFour A 0 v₀) :=
      mfderiv_comp_apply_of_eq (0 : ℝ) (hTubeInv.mdifferentiableAt (by simp)) hADiff hA0 v₀
    have hZero' : (mfderiv JFour TubeModel Φ.symm (d z) (mfderiv RealLineModel JFour A 0 v₀)).2 = 0 :=
      (congrArg (fun u : ℂ × ℂ => u.2) hComp).symm.trans hZero
    obtain ⟨w,hw⟩ := (hKernel _).mp hZero'
    change mfderiv IPlane JFour d z w = mfderiv RealLineModel JFour A 0 v₀ at hw
    have hReadComp : (show E2 from mfderiv RealLineModel 𝓘(ℝ,E2) (read ∘ A) 0 v₀) =
        mfderiv JFour 𝓘(ℝ,E2) read (d z) (mfderiv RealLineModel JFour A 0 v₀) :=
      mfderiv_comp_apply_of_eq (0 : ℝ) hReadDiff hADiff hA0 v₀
    have hRange := congrArg (fun u => mfderiv JFour 𝓘(ℝ,E2) read (d z) u) hw.symm
    exact hReadNe (hReadComp.trans (hRange.trans (hKill w)))
  refine ⟨hTube,hTubeJet,?_⟩
  have hSnd : mfderiv RealLineModel IPlane (Prod.snd ∘ (Φ.symm ∘ A)) 0 v₀ =
      (mfderiv RealLineModel TubeModel (Φ.symm ∘ A) 0 v₀).2 := by
    let q := (Φ.symm ∘ A) (0 : ℝ)
    let v := mfderiv RealLineModel TubeModel (Φ.symm ∘ A) 0 v₀
    have hProj : mfderiv TubeModel IPlane (@Prod.snd ℂ ℂ) q = ContinuousLinearMap.snd ℝ ℂ ℂ :=
      mfderiv_snd
    have hSndComp : (show ℂ from mfderiv RealLineModel IPlane (Prod.snd ∘ (Φ.symm ∘ A)) 0 v₀) =
        mfderiv TubeModel IPlane (@Prod.snd ℂ ℂ) q v :=
      mfderiv_comp_apply 0 (mdifferentiableAt_snd (I:=IPlane) (I':=IPlane))
        (hTube.mdifferentiableAt (by simp)) v₀
    have hEval := congrArg (fun L : (ℂ × ℂ) →L[ℝ] ℂ => L v) hProj
    exact hSndComp.trans hEval
  have hSndReal : mfderiv RealLineModel IPlane (Prod.snd ∘ (Φ.symm ∘ A)) 0 v₀ =
      fderiv ℝ (fun t => (Φ.symm (A t)).2) 0 (1 : ℝ) := by
    rw [mfderiv_eq_fderiv]
    rfl
  intro h
  exact hTubeJet (hSnd.symm.trans (hSndReal.trans h))

/-- Both actual strip curves use the same retained H, with the chosen
literal original or reversed parameter on each retained arc. -/
theorem nativeWhitneyCornerTubeInwardJetTarget_holds : nativeWhitneyCornerTubeInwardJetTarget := by
  intro X _ _ _ _ S g R Γ Δ rev c ε hε interval time α β H hAxes hEdges hH hRead hα hβ
  have h0 : (0 : ℝ) ∈ interval := mem_ball_self hε
  have hOpen : IsOpen (interval ×ˢ interval) := isOpen_ball.prod isOpen_ball
  have strip (p : ℝ → ℝ × ℝ) (hp : ContDiff ℝ ∞ p) (hp0 : p 0 ∈ interval ×ˢ interval) :
      ContMDiffAt RealLineModel JFour ∞ (H ∘ p) 0 ∧
      ∀ᶠ σ in 𝓝 (0 : ℝ), p σ ∈ interval ×ˢ interval :=
    ⟨(hH.contMDiffAt (hOpen.mem_nhds hp0)).comp 0 hp.contMDiff.contMDiffAt,
      hp.continuous.continuousAt.preimage_mem_nhds (hOpen.mem_nhds hp0)⟩
  constructor
  · intro d W z Φ t ht hTube hDz
    let p : ℝ → ℝ × ℝ := fun σ => (t - σ, σ)
    let π := ContinuousLinearMap.fst ℝ E2 E2
    have hp : ContDiff ℝ ∞ p := (contDiff_const.sub contDiff_id).prodMk contDiff_id
    have hp0 : p 0 ∈ interval ×ˢ interval := by
      change t - 0 ∈ interval ∧ (0 : ℝ) ∈ interval
      rw [sub_zero]
      exact ⟨ht,h0⟩
    obtain ⟨hpH,hpNear⟩ := strip p hp hp0
    have hP0 : (H ∘ p) 0 = d z := by
      simpa only [Function.comp_apply,p,sub_zero] using (hEdges t ht).1.trans hDz.symm
    have hc : d z ∈ c.source := by
      rw [← hP0]
      exact (hRead (p 0) hp0).1
    have hPr : (fun σ => π (c ((H ∘ p) σ))) =ᶠ[𝓝 (0 : ℝ)] β := by
      filter_upwards [hpNear] with σ hσ
      have hπ := congrArg (fun w : E2 × E2 => w.1) (hRead (p σ) hσ).2
      change (c (H (p σ))).1 = β σ
      exact hπ
    exact nativeWhitneyProjectedInwardJetTarget_holds X (range S) d W z c Φ π hTube hc
      (fun x hx hS => (hAxes x hx).1.mp hS) (H ∘ p) hpH hP0 (by rwa [hPr.fderiv_eq])
  · intro d W z Φ t ht hTube hDz
    let p : ℝ → ℝ × ℝ := fun σ => (σ, t - σ)
    let π := ContinuousLinearMap.snd ℝ E2 E2
    have hp : ContDiff ℝ ∞ p := contDiff_id.prodMk (contDiff_const.sub contDiff_id)
    have hp0 : p 0 ∈ interval ×ˢ interval := by
      change (0 : ℝ) ∈ interval ∧ t - 0 ∈ interval
      rw [sub_zero]
      exact ⟨h0,ht⟩
    obtain ⟨hpH,hpNear⟩ := strip p hp hp0
    have hP0 : (H ∘ p) 0 = d z := by
      simpa only [Function.comp_apply,p,sub_zero] using (hEdges t ht).2.trans hDz.symm
    have hc : d z ∈ c.source := by
      rw [← hP0]
      exact (hRead (p 0) hp0).1
    have hPr : (fun σ => π (c ((H ∘ p) σ))) =ᶠ[𝓝 (0 : ℝ)] α := by
      filter_upwards [hpNear] with σ hσ
      have hπ := congrArg (fun w : E2 × E2 => w.2) (hRead (p σ) hσ).2
      change (c (H (p σ))).2 = α σ
      exact hπ
    exact nativeWhitneyProjectedInwardJetTarget_holds X (g '' closedBall (0 : ℂ) R) d W z c Φ π hTube hc
      (fun x hx hD => (hAxes x hx).2.mp hD) (H ∘ p) hpH hP0 (by rwa [hPr.fderiv_eq])

end Poincare4D.ActualNativeWhitneyCornerTubeInwardJet
#print axioms Poincare4D.ActualNativeWhitneyCornerTubeInwardJet.nativeWhitneyProjectedInwardJetTarget_holds
#print axioms Poincare4D.ActualNativeWhitneyCornerTubeInwardJet.nativeWhitneyCornerTubeInwardJetTarget_holds
