import ZeroFamilyRoomTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUniformZeroFamilyRoom
open Set Function Filter Metric Topology
open scoped ContDiff
variable {Psi : ℝ × (ℂ × ℂ) → ℂ × ℂ} {O : Set ℂ} {rho : ℝ}

def zeroFamilySliceDerivative (Psi : ℝ × (ℂ × ℂ) → ℂ × ℂ)
    (q : ℝ × (ℂ × ℂ)) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  (fderiv ℝ Psi q).comp (ContinuousLinearMap.inr ℝ ℝ (ℂ × ℂ))

lemma zero_family_slice_derivative_eq (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ Psi (univ ×ˢ (O ×ˢ ball (0:ℂ) rho)))
    {q : ℝ × (ℂ × ℂ)} (hq : q ∈ univ ×ˢ (O ×ˢ ball (0:ℂ) rho)) :
    fderiv ℝ (fun p => Psi (q.1,p)) q.2 = zeroFamilySliceDerivative Psi q := by
  have h := hf.contDiffAt ((isOpen_univ.prod (hO.prod isOpen_ball)).mem_nhds hq)
  exact ((h.differentiableAt (by simp)).hasFDerivAt.comp q.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)).fderiv

lemma zero_family_slice_derivative_continuous (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ Psi (univ ×ˢ (O ×ˢ ball (0:ℂ) rho))) :
    ContinuousOn (zeroFamilySliceDerivative Psi) (univ ×ˢ (O ×ˢ ball (0:ℂ) rho)) := by
  have hd := hf.fderiv_of_isOpen (isOpen_univ.prod (hO.prod isOpen_ball))
    (m := ∞) (by simp)
  exact (hd.clm_comp contDiffOn_const).continuousOn

lemma zero_family_joint_zero_fderiv (hO : IsOpen O) (hr : 0 < rho)
    (hf : ContDiffOn ℝ ∞ Psi (univ ×ˢ (O ×ˢ ball (0:ℂ) rho)))
    (htrace : ∀ (t : ℝ), ∀ z ∈ O, Psi (t,(z,0)) = (z,0))
    (t : ℝ) {z : ℂ} (hz : z ∈ O) :
    fderiv ℝ Psi (t,(z,0)) =
      (fderiv ℝ (fun p => Psi (t,p)) (z,0)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℂ)) := by
  have hq : (t,(z,(0:ℂ))) ∈ univ ×ˢ (O ×ˢ ball (0:ℂ) rho) :=
    ⟨mem_univ _,hz,mem_ball_self hr⟩
  have hd := (hf.contDiffAt ((isOpen_univ.prod (hO.prod isOpen_ball)).mem_nhds hq)).differentiableAt (by simp)
  have hconst : (fun s : ℝ => Psi (s,(z,0))) = (fun _ : ℝ => (z,(0:ℂ))) :=
    funext (fun s => htrace s z hz)
  have ht := hd.hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t (z,(0:ℂ)))
  change HasFDerivAt (fun s : ℝ => Psi (s,(z,0))) _ t at ht
  rw [hconst] at ht
  have hleft : (fderiv ℝ Psi (t,(z,0))).comp
      (ContinuousLinearMap.inl ℝ ℝ (ℂ × ℂ)) = 0 :=
    ht.unique (hasFDerivAt_const (z,(0:ℂ)) t)
  have hright := zero_family_slice_derivative_eq hO hf hq
  apply ContinuousLinearMap.ext
  intro v
  change (fderiv ℝ Psi (t,(z,0))) v =
    (fderiv ℝ (fun p => Psi (t,p)) (z,0)) v.2
  have hl : (fderiv ℝ Psi (t,(z,0))) (v.1,0) = 0 := by
    have hh := congrArg (fun L : ℝ →L[ℝ] (ℂ × ℂ) => L v.1) hleft
    simpa using hh
  have hr' : (fderiv ℝ Psi (t,(z,0))) (0,v.2) =
      (fderiv ℝ (fun p => Psi (t,p)) (z,0)) v.2 := by
    have hh := congrArg (fun L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) => L v.2) hright
    exact hh.symm
  calc
    (fderiv ℝ Psi (t,(z,0))) v =
        (fderiv ℝ Psi (t,(z,0))) ((v.1,0)+(0,v.2)) := by congr 1; ext <;> simp
    _ = _ := by rw [map_add,hl,zero_add,hr']

lemma zero_family_augmented_smooth
    (hf : ContDiffOn ℝ ∞ Psi (univ ×ˢ (O ×ˢ ball (0:ℂ) rho))) :
    ContDiffOn ℝ ∞ (augmentedZeroFamily Psi) (univ ×ˢ (O ×ˢ ball (0:ℂ) rho)) :=
  contDiff_fst.contDiffOn.prodMk hf

lemma zero_family_augmented_zero_hasFDeriv (hO : IsOpen O) (hr : 0 < rho)
    (hf : ContDiffOn ℝ ∞ Psi (univ ×ˢ (O ×ˢ ball (0:ℂ) rho)))
    (htrace : ∀ (t : ℝ), ∀ z ∈ O, Psi (t,(z,0)) = (z,0))
    (t : ℝ) {z : ℂ} (hz : z ∈ O)
    (e : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ))
    (he : e.toContinuousLinearMap = fderiv ℝ (fun p => Psi (t,p)) (z,0)) :
    HasFDerivAt (augmentedZeroFamily Psi)
      (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr e).toContinuousLinearMap) (t,(z,0)) := by
  have hp : (t,(z,(0:ℂ))) ∈ univ ×ˢ (O ×ˢ ball (0:ℂ) rho) :=
    ⟨mem_univ _,hz,mem_ball_self hr⟩
  have hd := (hf.contDiffAt
    ((isOpen_univ.prod (hO.prod isOpen_ball)).mem_nhds hp)).differentiableAt (by simp)
  have hn := hd.hasFDerivAt
  rw [zero_family_joint_zero_fderiv hO hr hf htrace t hz,←he] at hn
  exact (hasFDerivAt_fst (𝕜 := ℝ)).prodMk hn

end Poincare4D.ActualUniformZeroFamilyRoom
#print axioms Poincare4D.ActualUniformZeroFamilyRoom.zero_family_augmented_zero_hasFDeriv
