import NativeWhitneySmoothInwardGermLiteral
import NativeWhitneyCornerTubeInwardJetCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology

namespace Poincare4D.ActualNativeWhitneySmoothInwardGerm
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel
  nativeWhitneyCornerTubeInwardJetTarget_holds)

private theorem nativeStripCoords_contDiff (diskSide : Bool) :
    ContDiff ℝ ∞ (nativeStripCoords diskSide) := by
  cases diskSide
  · exact (contDiff_fst.sub contDiff_snd).prodMk contDiff_snd
  · exact contDiff_snd.prodMk (contDiff_fst.sub contDiff_snd)

/-- Work on the actual open square-and-tube overlap, before differentiating
the jointly smooth normal read along the inward coordinate. -/
theorem nativeWhitneySmoothInwardGermTarget_holds : nativeWhitneySmoothInwardGermTarget := by
  intro X _ _ _ _ Φ H ε diskSide hH
  let p := nativeStripCoords diskSide
  let interval := ball (0 : ℝ) ε
  let U := p ⁻¹' (interval ×ˢ interval)
  let Ω := nativeStripRoom Φ H ε diskSide
  let J := nativeStripAxis Φ H ε diskSide
  let K := nativeStripNormalRead Φ H diskSide
  have hp : ContDiff ℝ ∞ p := nativeStripCoords_contDiff diskSide
  have hU : IsOpen U := (isOpen_ball.prod isOpen_ball).preimage hp.continuous
  have hHp : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) JFour ∞ (H ∘ p) U :=
    hH.comp hp.contMDiff.contMDiffOn (fun _ h => h)
  have hΩ : IsOpen Ω := hHp.continuousOn.isOpen_inter_preimage hU Φ.open_target
  have hInv : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) TubeModel ∞ (Φ.symm ∘ H ∘ p) Ω :=
    Φ.symm.contMDiffOn.comp (hHp.mono (fun _ h => h.1)) (fun _ h => h.2)
  have hK : ContDiffOn ℝ ∞ K Ω := (contMDiff_snd.comp_contMDiffOn hInv).contDiffOn
  let axis : ℝ → ℝ × ℝ := fun t => (t,0)
  have hAxis : ContDiff ℝ ∞ axis := contDiff_id.prodMk contDiff_const
  have hJ : IsOpen J := hΩ.preimage hAxis.continuous
  have hDerivative : ContDiffOn ℝ ∞ (fderiv ℝ K) Ω :=
    hK.fderiv_of_isOpen hΩ (by simp)
  have hEval : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => fderiv ℝ K q (0,1)) Ω :=
    hDerivative.clm_apply contDiffOn_const
  have hField : ContDiffOn ℝ ∞ (nativeStripInwardField Φ H diskSide) J :=
    hEval.comp hAxis.contDiffOn (fun _ h => h)
  refine ⟨hΩ,hJ,hK,hField,?_⟩
  intro t ht
  have hDiff := (hK.contDiffAt (hΩ.mem_nhds ht)).differentiableAt (by simp)
  let slice : ℝ → ℝ × ℝ := fun s => (t,s)
  have hs : HasFDerivAt slice
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) (0 : ℝ) :=
    (hasFDerivAt_const t (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ))
  have hChain := (hDiff.hasFDerivAt.comp (0 : ℝ) hs).fderiv
  change fderiv ℝ K (t,0) (0,1) = fderiv ℝ (K ∘ slice) 0 (1 : ℝ)
  exact congrArg (fun L : ℝ →L[ℝ] ℂ => L (1 : ℝ)) hChain.symm

/-- The accepted pointwise native inward jets are the same smooth fields on
both actual strips, in either retained orientation of the old corner. -/
theorem nativeWhitneyOriginalSmoothInwardGermTarget_holds :
    nativeWhitneyOriginalSmoothInwardGermTarget := by
  intro X _ _ _ _ S g R Γ Δ rev c ε hε interval time α β H hAxes hEdges hH hRead hα hβ Φ
  obtain ⟨hSJet,hDJet⟩ := nativeWhitneyCornerTubeInwardJetTarget_holds X S g R Γ Δ rev c ε
    hε hAxes hEdges hH hRead hα hβ
  have hS := nativeWhitneySmoothInwardGermTarget_holds X Φ H ε false hH
  have hD := nativeWhitneySmoothInwardGermTarget_holds X Φ H ε true hH
  refine ⟨hS,hD,?_,?_⟩
  · intro d W z t ht hOverlap hHit
    have hp : nativeStripCoords false (t,0) ∈ interval ×ˢ interval :=
      (show (t,0) ∈ nativeStripRoom Φ H ε false from ht).1
    have hti : t ∈ interval := by
      have hm := hp.1
      change t - 0 ∈ interval at hm
      simpa only [sub_zero] using hm
    rw [hS.2.2.2.2 t ht]
    exact (hSJet d W z Φ t hti hOverlap hHit).2.2
  · intro d W z t ht hOverlap hHit
    have hp : nativeStripCoords true (t,0) ∈ interval ×ˢ interval :=
      (show (t,0) ∈ nativeStripRoom Φ H ε true from ht).1
    have hti : t ∈ interval := by
      have hm := hp.2
      change t - 0 ∈ interval at hm
      simpa only [sub_zero] using hm
    rw [hD.2.2.2.2 t ht]
    exact (hDJet d W z Φ t hti hOverlap hHit).2.2

end Poincare4D.ActualNativeWhitneySmoothInwardGerm
#print axioms Poincare4D.ActualNativeWhitneySmoothInwardGerm.nativeWhitneySmoothInwardGermTarget_holds
#print axioms Poincare4D.ActualNativeWhitneySmoothInwardGerm.nativeWhitneyOriginalSmoothInwardGermTarget_holds
