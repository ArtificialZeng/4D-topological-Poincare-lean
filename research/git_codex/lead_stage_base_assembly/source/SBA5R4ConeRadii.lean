import SBA5R4DiskInverse
noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.SBA5.R4
open ThreeStageSmoothAtlas SmoothStageLead ParentCollarLead
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

theorem cone_boundary_radii (P : ParentCollarR2 sign k N) (j : Bool) (q : Ambient)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε) (hz : q.1.im = 0)
    (hl : 0 ≤ jSide j*(q.1.re-jTau j)) (hu : jSide j*(q.1.re-jTau j) < P.η₀) :
    0 < (jPolarR2 (sign k) j P.lam P.η₀ q).1.re ∧
      0 < (jPolarR2 (sign k) j P.lam P.η₀ q).1.im := by
  have hrad₁ (σ : ℝ) : normalRadius ≤ collarRadius1 0 σ := by
    simp only [collarRadius1,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq_eq_abs,sub_zero]
    linarith [neg_abs_le σ]
  have hrad₂ (σ : ℝ) : normalRadius ≤ collarRadius2 0 σ := by
    simp only [collarRadius2,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq_eq_abs,sub_zero]
    linarith [le_abs_self σ]
  let c := jLocalR (sign k) j P.lam q
  have hc : normalRadius ≤ c.1.re ∧ normalRadius ≤ c.1.im := by
    cases j <;> simp only [c,jLocalR,hz,neg_zero,Bool.false_eq_true,↓reduceIte]
    · exact ⟨hrad₁ _,hrad₂ _⟩
    · exact ⟨hrad₂ _,hrad₁ _⟩
  have hlam : 0 < P.lam ‖q.2‖ :=
    P.lam_profile.2.2.1 _ (hq.2.resolve_left (by simp [hz]))
  have hd : regDepth P.lam (-q.1.im) q.2 = P.lam ‖q.2‖ := by
    simp [regDepth,hz,Real.sqrt_sq hlam.le]
  have hk : P.κ < 1/32 := by linarith [P.cone_fits,P.ε_pos,P.η₀_small]
  have hcut₀ : 0 ≤ jCut P.η₀ (q.1.re-jTau j) := Real.smoothTransition.nonneg _
  have hcut₁ : jCut P.η₀ (q.1.re-jTau j) ≤ 1 := Real.smoothTransition.le_one _
  have hcorr : jCut P.η₀ (q.1.re-jTau j)*(regDepth P.lam (-q.1.im) q.2- -q.1.im) ≤ P.κ := by
    rw [hd,hz,neg_zero,sub_zero]
    exact (mul_le_of_le_one_left hlam.le hcut₁).trans (P.lam_profile.2.2.2.2 _)
  let l := jLocalR2 (sign k) j P.lam P.η₀ q
  have hlr : 0 < l.1.re := by
    change 0 < c.1.re-jCut P.η₀ (q.1.re-jTau j)*(regDepth P.lam (-q.1.im) q.2- -q.1.im)
    norm_num [normalRadius] at hc
    linarith
  have hli : normalRadius ≤ l.1.im := hc.2
  let w := jWeightR j P.lam q
  have hw₀ : 0 ≤ w := by
    unfold w jWeightR
    split_ifs <;> linarith [Real.smoothTransition.le_one (2*jSide j*(q.1.re-jTau j)/regDepth P.lam (-q.1.im) q.2)]
  have hw₁ : w ≤ 1 := by
    unfold w jWeightR
    split_ifs <;> linarith [Real.smoothTransition.nonneg (2*jSide j*(q.1.re-jTau j)/regDepth P.lam (-q.1.im) q.2)]
  have hout₀ : 0 ≤ (jOut (sign k) j q).1.re := norm_nonneg _
  have houti : (jOut (sign k) j q).1.im = normalRadius := by simp [jOut,hz]
  let y := jPolarR2 (sign k) j P.lam P.η₀ q
  have hyr : 0 ≤ y.1.re := by
    simp only [y,jPolarR2,Prod.fst_add,Prod.smul_fst,Prod.fst_sub,Complex.add_re,Complex.sub_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change 0 ≤ l.1.re+w*((jOut (sign k) j q).1.re-l.1.re)
    nlinarith [mul_nonneg (sub_nonneg.mpr hw₁) hlr.le,mul_nonneg hw₀ hout₀]
  have hyi : normalRadius ≤ y.1.im := by
    simp only [y,jPolarR2,Prod.fst_add,Prod.smul_fst,Prod.fst_sub,Complex.add_im,Complex.sub_im,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    change normalRadius ≤ l.1.im+w*((jOut (sign k) j q).1.im-l.1.im)
    rw [houti]
    nlinarith [mul_nonneg (sub_nonneg.mpr hw₁) (sub_nonneg.mpr hli)]
  obtain ⟨hr,_⟩ := P.cone_formula j q ⟨hq.1,RevPC.parentPiece_im hq⟩ (parent_regular P hq) hl hu
  have hne : y.1.re ≠ 0 := by
    intro he
    have hbase : (jDisk (sign k) (FiniteKinkPorts.center (k,j)) y).1 = FiniteKinkPorts.center (k,j) := by
      simp [jDisk,he]
    have hrbase := hr.1
    change normalRadius < dist (jDisk (sign k) (FiniteKinkPorts.center (k,j)) y).1 (FiniteKinkPorts.center (k,j)) at hrbase
    rw [hbase,dist_self] at hrbase
    norm_num [normalRadius] at hrbase
  exact ⟨lt_of_le_of_ne hyr (Ne.symm hne),lt_of_lt_of_le (by norm_num [normalRadius]) hyi⟩
end Poincare4D.SBA5.R4
