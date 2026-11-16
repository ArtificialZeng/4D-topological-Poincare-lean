import CLRRadius

noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (gap leftParameter rightParameter)
namespace CLR

theorem positive_local_phase (j : Bool) (lam : ℝ → ℝ) (η : ℝ) (q : ℂ × ℂ) :
    jSide j*(PCA2.positiveLocalPhase j (jLocalR2 false j lam η q)-jTau j) =
      jSide j*(q.1.re-jTau j)+2*(jCut η (q.1.re-jTau j)*
        (regDepth lam (-q.1.im) q.2-(-q.1.im))) := by
  cases j <;>
    simp [PCA2.positiveLocalPhase,jLocalR2,jLocalR,collarBase,lineMap_real,
      collarRadius1,collarRadius2,jSide,jTau,leftParameter,rightParameter,gap,normalRadius,portRadius] <;> ring

theorem positive_outside_phase (j : Bool) (q : ℂ × ℂ) :
    jSide j*(PCA2.positiveLocalPhase j (jOut false j q)-jTau j) =
      2*(portRadius-(jOut false j q).1.re+q.1.im) := by
  cases j <;>
    simp [PCA2.positiveLocalPhase,jOut,jSide,jTau,gap,normalRadius,portRadius] <;> ring

theorem positive_phase_comb (j : Bool) (lam : ℝ → ℝ) (η : ℝ) (q : ℂ × ℂ) :
    jSide j*(PCA2.positiveLocalPhase j (jPolarR2 false j lam η q)-jTau j) =
      (1-jWeightR j lam q)*(jSide j*(PCA2.positiveLocalPhase j (jLocalR2 false j lam η q)-jTau j))+
      jWeightR j lam q*(jSide j*(PCA2.positiveLocalPhase j (jOut false j q)-jTau j)) := by
  cases j <;> simp [PCA2.positiveLocalPhase,jPolarR2,jSide,jTau] <;> ring

theorem positive_cone_order {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PCA2.PreparedTube sign k ε₀) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hlo : 0 ≤ jSide j*(q.1.re-jTau j)) (hhi : jSide j*(q.1.re-jTau j) < T.coordinates.η)
    (hd : 0 < regDepth T.coordinates.lam (-q.1.im) q.2) (hn : sign k = false) :
    jSide j*(PCA2.positiveLocalPhase j (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q)-jTau j) < T.coordinates.η := by
  by_cases hw : jWeightR j T.coordinates.lam q = 0
  · exact PCA2.positive_zero_weight_order T j q hq hlo hhi hn hw
  have hthin := active_cone_thin T j q hq hd hw
  have hη : 0 < T.coordinates.η := T.coordinates.η_pos
  have hηcap : T.coordinates.η ≤ 1/128 := T.small.eta_cap
  have hz : |q.2.re| ≤ 1/16 := (Complex.abs_re_le_norm _).trans (hq.1.2.1.le.trans T.coordinates.small)
  have hrad := outside_radius_lower false j q hlo (hhi.le.trans hηcap) hz
  have ho : jSide j*(PCA2.positiveLocalPhase j (jOut false j q)-jTau j) < T.coordinates.η := by
    rw [positive_outside_phase]
    have hi : q.1.im ≤ 0 := hq.2
    have hb : portRadius-(jOut false j q).1.re+q.1.im ≤ 4*(jSide j*(q.1.re-jTau j)) := by
      linarith only [hrad,hi]
    calc
      _ ≤ 2*(4*(jSide j*(q.1.re-jTau j))) := mul_le_mul_of_nonneg_left hb (by norm_num)
      _ < _ := by nlinarith only [hthin,hη]
  have hl : jSide j*(PCA2.positiveLocalPhase j (jLocalR2 false j T.coordinates.lam T.coordinates.η q)-jTau j) < T.coordinates.η := by
    rw [positive_local_phase]
    have hh := PCA2.cutGap_le_edge T j q hq hlo hhi
    change jCut T.coordinates.η (q.1.re-jTau j)*
      (regDepth T.coordinates.lam (-q.1.im) q.2-(-q.1.im)) ≤
      (T.coordinates.η-jSide j*(q.1.re-jTau j))/16 at hh
    linarith
  rw [hn,positive_phase_comb]
  obtain ⟨hw0,hw1⟩ := PCA2.jWeightR_bounds j T.coordinates.lam q
  have hwpos : 0 < jWeightR j T.coordinates.lam q := lt_of_le_of_ne hw0 (Ne.symm hw)
  have ht1 := mul_pos hwpos (sub_pos.mpr ho)
  have ht2 := mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr hl.le)
  nlinarith


end CLR
end Poincare4D.ParentCollarLead
