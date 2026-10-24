import ThirdCoreRadialTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualThirdCoreTrack

def trackDerivative (x : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((-(1/8:ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((x.2-1/4) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (1+x.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem trackRadii_hasFDerivAt (x : ℝ × ℝ) :
    HasFDerivAt trackRadii (trackDerivative x) x := by
  have hf : HasFDerivAt (fun y : ℝ × ℝ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    hasFDerivAt_fst
  have hs : HasFDerivAt (fun y : ℝ × ℝ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    hasFDerivAt_snd
  have hc : HasFDerivAt (fun _ : ℝ × ℝ => (1:ℝ)) (0 : (ℝ × ℝ) →L[ℝ] ℝ) x :=
    hasFDerivAt_const 1 x
  have h := ((hc.sub hf).mul_const (1/8)).prodMk
    (((hc.add hf).mul hs).sub (hf.mul_const (1/4)))
  convert h using 1
  · ext p <;> dsimp [trackRadii] <;> ring
  · ext <;> simp [trackDerivative, smul_eq_mul]

theorem trackRadii_derivative (x v : ℝ × ℝ) :
    fderiv ℝ trackRadii x v = (-v.1/8,(x.2-1/4)*v.1+(1+x.1)*v.2) := by
  rw [(trackRadii_hasFDerivAt x).fderiv]
  ext <;> simp [trackDerivative,smul_eq_mul]; ring

/-- Full rank in the actual track's radial coordinates, without a rank premise. -/
theorem trackRadii_rank (x : ℝ × ℝ) (hx : -1 < x.1) :
    Function.Bijective (fderiv ℝ trackRadii x) := by
  have hi : Function.Injective (fderiv ℝ trackRadii x) := by
    intro a b he
    rw [trackRadii_derivative,trackRadii_derivative] at he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp at h1 h2
    have ha : a.1 = b.1 := by linarith
    have hb : a.2 = b.2 := by rw [ha] at h2; nlinarith
    exact Prod.ext ha hb
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ trackRadii x).toLinearMap) rfl).mp hi⟩

theorem trackRadii_at_crossing : trackRadii (1/8,7/36) = (7/64,3/16) := by
  norm_num [trackRadii]

theorem trackRadii_derivative_at_crossing (v : ℝ × ℝ) :
    fderiv ℝ trackRadii (1/8,7/36) v = (-v.1/8,-v.1/18+9*v.2/8) := by
  rw [trackRadii_derivative]
  ext <;> dsimp; ring

end Poincare4D.ActualThirdCoreTrack
