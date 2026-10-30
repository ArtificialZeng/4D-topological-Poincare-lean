import AnnularJetAlgebra

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualAnnularNormalJetIsotopy
open Set Function Filter Metric Topology
open scoped ContDiff
open ActualNativeNormalLinearization

variable {f : ℂ × ℂ → ℂ × ℂ} {O : Set ℂ} {rho : ℝ}

theorem fibreNormalJet_eq : fibreNormalJet f =
    fun p : ℂ × ℂ => (p.1,(nativeLinear f 0 p).2) := by
  funext p
  ext <;> simp [fibreNormalJet,normalBlock,nativeLinear,nativeAxis]

theorem fibreNormalJet_smooth (hO : IsOpen O) (hr : 0<rho)
    (hf : ContDiffOn ℝ ∞ f (O ×ˢ ball (0:ℂ) rho)) :
    ContDiffOn ℝ ∞ (fibreNormalJet f) (O ×ˢ ball (0:ℂ) rho) := by
  rw [fibreNormalJet_eq]
  exact contDiff_fst.contDiffOn.prodMk (native_linear_smooth (center:=0) hO hr hf).snd

theorem annular_joint_smooth (hO : IsOpen O) (hr : 0<rho)
    (hf : ContDiffOn ℝ ∞ f (O ×ˢ ball (0:ℂ) rho)) :
    ContDiffOn ℝ ∞ (annularJetFamily f) (univ ×ˢ (O ×ˢ ball (0:ℂ) rho)) := by
  have hjet : ContDiffOn ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => fibreNormalJet f q.2)
      (univ ×ˢ (O ×ˢ ball (0:ℂ) rho)) :=
    (fibreNormalJet_smooth hO hr hf).comp contDiff_snd.contDiffOn (fun _ hp => hp.2)
  have hmap : ContDiffOn ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => f q.2)
      (univ ×ˢ (O ×ˢ ball (0:ℂ) rho)) :=
    hf.comp contDiff_snd.contDiffOn (fun _ hp => hp.2)
  exact ((contDiff_const.sub contDiff_fst).contDiffOn.smul hjet).add
    (contDiff_fst.contDiffOn.smul hmap)

theorem annular_zero (htrace : ∀ z∈O,f (z,0)=(z,0)) (t : ℝ) {z : ℂ} (hz : z∈O) :
    annularJetFamily f (t,(z,0))=(z,0) := by
  unfold annularJetFamily fibreNormalJet
  rw [htrace z hz,map_zero,←add_smul]
  simp

theorem annular_initial (p : ℂ × ℂ) : annularJetFamily f (0,p)=fibreNormalJet f p := by
  simp [annularJetFamily]

theorem annular_terminal (p : ℂ × ℂ) : annularJetFamily f (1,p)=f p := by
  simp [annularJetFamily]

theorem annular_native_jet (hO : IsOpen O) (hr : 0<rho)
    (hf : ContDiffOn ℝ ∞ f (O ×ˢ ball (0:ℂ) rho))
    (htrace : ∀ z∈O,f (z,0)=(z,0)) (t : ℝ) {z : ℂ} (hz : z∈O) :
    fderiv ℝ (fun p => annularJetFamily f (t,p)) (z,0)=triangularJet f t z := by
  have ht : ∀ y∈O,f (y,0)=nativeAxis 0 y := by
    intro y hy
    simpa [nativeAxis] using htrace y hy
  have hn := native_linear_hasFDeriv hO hr hf ht hz
  have hj : HasFDerivAt (fibreNormalJet f)
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (fderiv ℝ f (z,0)))) (z,0) := by
    rw [fibreNormalJet_eq]
    exact (hasFDerivAt_fst (𝕜:=ℝ)).prodMk ((hasFDerivAt_snd (𝕜:=ℝ)).comp (z,0) hn)
  have hp : (z,(0:ℂ))∈O ×ˢ ball (0:ℂ) rho := ⟨hz,mem_ball_self hr⟩
  have hd := (hf.contDiffAt ((hO.prod isOpen_ball).mem_nhds hp)).differentiableAt (by simp)
  have hh := (hj.const_smul (1-t)).add (hd.hasFDerivAt.const_smul t)
  have hjet : (1-t) • ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (fderiv ℝ f (z,0))))+
      t • fderiv ℝ f (z,0)=triangularJet f t z := by
    apply ContinuousLinearMap.ext
    intro p
    change (1-t) • (p.1,((fderiv ℝ f (z,0)) p).2)+t • (fderiv ℝ f (z,0)) p=
      (p.1+t • tangentialBlock f z p.2,normalBlock f z p.2)
    rw [whole_derivative_apply hO hr hf htrace hz]
    apply Prod.ext
    · change (1-t) • p.1+t • (p.1+tangentialBlock f z p.2)=p.1+t • tangentialBlock f z p.2
      module
    · change (1-t) • normalBlock f z p.2+t • normalBlock f z p.2=normalBlock f z p.2
      module
  rw [hjet] at hh
  exact hh.fderiv

end Poincare4D.ActualAnnularNormalJetIsotopy
