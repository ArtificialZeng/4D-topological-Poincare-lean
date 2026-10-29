import OpenTimeZeroJetCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualZeroFixedSourceTimeJet
open Set Function Filter Metric Topology
open scoped ContDiff
variable {Phi : ℝ × (ℂ × ℂ) → ℂ × ℂ} {kappa : ℝ × ℂ → ℝ}
  {J : Set ℝ} {O : Set ℂ} {rho : ℝ}

lemma source_time_joint_smooth
    (hf : ContDiffOn ℝ ∞ Phi (J ×ˢ (O ×ˢ ball (0:ℂ) rho)))
    (hk : ContDiffOn ℝ ∞ kappa (univ ×ˢ O))
    (hmap : MapsTo kappa (univ ×ˢ O) J) :
    ContDiffOn ℝ ∞ (sourceTimeSubstitution Phi kappa)
      (univ ×ˢ (O ×ˢ ball (0:ℂ) rho)) := by
  have hk' : ContDiffOn ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => kappa (q.1,q.2.1))
      (univ ×ˢ (O ×ˢ ball (0:ℂ) rho)) :=
    hk.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
      (fun _ hq => ⟨mem_univ _,hq.2.1⟩)
  exact hf.comp (hk'.prodMk contDiff_snd.contDiffOn)
    (fun q hq => ⟨hmap ⟨mem_univ _,hq.2.1⟩,hq.2⟩)

lemma source_time_zero
    (htrace : ∀ t ∈ J, ∀ z ∈ O, Phi (t,(z,0)) = (z,0))
    (hmap : MapsTo kappa (univ ×ˢ O) J) (s : ℝ) {z : ℂ} (hz : z ∈ O) :
    sourceTimeSubstitution Phi kappa (s,(z,0)) = (z,0) :=
  htrace (kappa (s,z)) (hmap ⟨mem_univ _,hz⟩) z hz

lemma source_time_complete_zero_jet (hJ : IsOpen J) (hO : IsOpen O) (hr : 0 < rho)
    (hf : ContDiffOn ℝ ∞ Phi (J ×ˢ (O ×ˢ ball (0:ℂ) rho)))
    (htrace : ∀ t ∈ J, ∀ z ∈ O, Phi (t,(z,0)) = (z,0))
    (hk : ContDiffOn ℝ ∞ kappa (univ ×ˢ O))
    (hmap : MapsTo kappa (univ ×ˢ O) J) (s : ℝ) {z : ℂ} (hz : z ∈ O) :
    fderiv ℝ (fun p => sourceTimeSubstitution Phi kappa (s,p)) (z,0) =
      fderiv ℝ (fun p => Phi (kappa (s,z),p)) (z,0) := by
  have ht : kappa (s,z) ∈ J := hmap ⟨mem_univ _,hz⟩
  have hq : (kappa (s,z),(z,(0:ℂ))) ∈ J ×ˢ (O ×ˢ ball (0:ℂ) rho) :=
    ⟨ht,hz,mem_ball_self hr⟩
  have hPhi := (hf.contDiffAt ((hJ.prod (hO.prod isOpen_ball)).mem_nhds hq)).differentiableAt (by simp)
  have hk0 : ContDiffAt ℝ ∞ kappa (s,z) :=
    hk.contDiffAt ((isOpen_univ.prod hO).mem_nhds ⟨mem_univ _,hz⟩)
  have hkP : DifferentiableAt ℝ (fun p : ℂ × ℂ => kappa (s,p.1)) (z,0) :=
    (hk0.comp (f := fun p : ℂ × ℂ => (s,p.1)) (g := kappa)
      (z,(0:ℂ)) (contDiff_const.prodMk contDiff_fst).contDiffAt).differentiableAt (by simp)
  let A := fderiv ℝ (fun p : ℂ × ℂ => kappa (s,p.1)) (z,0)
  have hmapD : HasFDerivAt (fun p : ℂ × ℂ => (kappa (s,p.1),p))
      (A.prod (ContinuousLinearMap.id ℝ (ℂ × ℂ))) (z,0) :=
    hkP.hasFDerivAt.prodMk (hasFDerivAt_id (z,(0:ℂ)))
  have hd := hPhi.hasFDerivAt.comp
    (f := fun p : ℂ × ℂ => (kappa (s,p.1),p)) (g := Phi) (z,(0:ℂ)) hmapD
  have heq : (fderiv ℝ Phi (kappa (s,z),(z,0))).comp
      (A.prod (ContinuousLinearMap.id ℝ (ℂ × ℂ))) =
      fderiv ℝ (fun p => Phi (kappa (s,z),p)) (z,0) := by
    rw [open_time_joint_zero_fderiv hJ hO hr hf htrace ht hz]
    apply ContinuousLinearMap.ext
    intro v
    rfl
  rw [heq] at hd
  exact hd.fderiv

theorem sourceTimeZeroJetTarget_holds : sourceTimeZeroJetTarget := by
  intro J O rho Phi kappa hJ hO hr hf htrace hk hmap
  have hjet := source_time_complete_zero_jet hJ hO hr hf htrace hk hmap
  refine ⟨{
    joint_smooth := source_time_joint_smooth hf hk hmap
    zero := fun s _ hz => source_time_zero htrace hmap s hz
    complete_jet := fun s _ hz => hjet s hz
    derivative_invertible := ?_
    horizontal := ?_
  }⟩
  · intro hInv s z hz
    rw [hjet s hz]
    exact hInv (kappa (s,z)) (hmap ⟨mem_univ _,hz⟩) z hz
  · intro hHor s z hz a
    rw [hjet s hz]
    exact hHor (kappa (s,z)) (hmap ⟨mem_univ _,hz⟩) z hz a

end Poincare4D.ActualZeroFixedSourceTimeJet
#print axioms Poincare4D.ActualZeroFixedSourceTimeJet.sourceTimeZeroJetTarget_holds
