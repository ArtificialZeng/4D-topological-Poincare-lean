import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46B_MovingCoreBarrier4D

/-! A low-inner-radius graph push of the B core does not remove the
Case-B winding obstruction. The radial shear straightens that graph
without changing either angular winding. Arbitrary non-graph cores
are not claimed to satisfy the graph hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private lemma abs_sub_le_sum (x y : ℝ) : |x-y| ≤ |x|+|y| := by
  rw [sub_eq_add_neg]
  simpa only [abs_neg] using abs_add_le x (-y)

private def lowerClip (v : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![v 0, min (-1/4 : ℝ) (v 1)]

private lemma lowerClip_cont : Continuous lowerClip := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  · exact continuous_const.min (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous

private lemma lowerClip_nonzero (v : Euc 2) : lowerClip v ≠ 0 := by
  intro h
  have h' := congrArg (fun z : Euc 2 => z 1) h
  change min (-1/4 : ℝ) (v 1) = 0 at h'
  linarith [min_le_left (-1/4 : ℝ) (v 1)]

private def lowerAngle (v : Euc 2) : ℝ :=
  -Real.arccos ((lowerClip v) 0 / ‖lowerClip v‖)

private lemma lowerAngle_cont : Continuous lowerAngle :=
  (Real.continuous_arccos.comp
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp lowerClip_cont).div
      lowerClip_cont.norm (fun v => norm_ne_zero_iff.mpr (lowerClip_nonzero v)))).neg

private lemma lowerAngle_bound (v : Euc 2) : |lowerAngle v| ≤ Real.pi := by
  unfold lowerAngle
  rw [abs_neg, abs_of_nonneg (Real.arccos_nonneg _)]
  exact Real.arccos_le_pi _

private lemma lowerAngle_eq {v : Euc 2} (hv : v 1 ≤ -1/4) :
    v = ‖v‖ • outCorUnitVec (lowerAngle v) := by
  have hclip : lowerClip v = v := by
    ext i; fin_cases i
    · rfl
    · exact min_eq_right hv
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr (by
    intro h; rw [h] at hv; norm_num at hv)
  have habs : |v 0| ≤ ‖v‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)
  have hcos : Real.cos (lowerAngle v) = v 0 / ‖v‖ := by
    unfold lowerAngle
    rw [hclip, Real.cos_neg, Real.cos_arccos]
    · exact (le_div_iff₀ hv0).mpr (by linarith [(abs_le.mp habs).1])
    · exact (div_le_iff₀ hv0).mpr (by linarith [(abs_le.mp habs).2])
  have hsin : Real.sin (lowerAngle v) ≤ 0 := by
    unfold lowerAngle
    rw [Real.sin_neg]
    exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi
      (Real.arccos_nonneg _) (Real.arccos_le_pi _))
  have hnorm : ‖v‖ ^ 2 = (v 0)^2 + (v 1)^2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs,sq_abs]
  have hmul : ‖v‖ * Real.cos (lowerAngle v) = v 0 := by
    rw [hcos]; field_simp
  have hsin_sq : (‖v‖ * Real.sin (lowerAngle v))^2 = (v 1)^2 := by
    have heq := congrArg (fun t : ℝ => ‖v‖ ^ 2 * t) (Real.cos_sq_add_sin_sq (lowerAngle v))
    have hsq := congrArg (fun t : ℝ => t ^ 2) hmul
    nlinarith only [heq,hsq,hnorm]
  have hsm := mul_nonpos_of_nonneg_of_nonpos hv0.le hsin
  have hsin_eq : ‖v‖ * Real.sin (lowerAngle v) = v 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with h | h
    · exact h
    · linarith
  ext i; fin_cases i
  · exact hmul.symm
  · exact hsin_eq.symm

/-- Replacing only the first radius below a fixed radial band does not
change the winding type of a lifted radial profile. The lower angle is
regularized globally; no positivity of the second radius is required. -/
theorem cdxUltra25_low_profile_angle_transport
    (p q : Euc 2 → Euc 2) (c : Euc 2) (b : Euc 2 → ℝ)
    (hp : Continuous p) (hq : Continuous q) (hb : Continuous b)
    (hRad : ∀ x, p x-c = ‖p x-c‖ • outCorUnitVec (b x))
    (hBand : ∀ x, p x ≠ q x → (p x-c) 1 ≤ -1/4 ∧ (q x-c) 1 ≤ -1/4) :
    ∃ b' : Euc 2 → ℝ, Continuous b' ∧
      (∀ x, |b' x - b x| ≤ 2 * Real.pi) ∧
      ∀ x, q x-c = ‖q x-c‖ • outCorUnitVec (b' x) := by
  let b' : Euc 2 → ℝ := fun x => b x + lowerAngle (q x-c) - lowerAngle (p x-c)
  refine ⟨b', (hb.add (lowerAngle_cont.comp (hq.sub continuous_const))).sub
    (lowerAngle_cont.comp (hp.sub continuous_const)), ?_, ?_⟩
  · intro x
    have heq : b' x - b x = lowerAngle (q x-c) - lowerAngle (p x-c) := by dsimp [b']; ring
    rw [heq]
    exact (abs_sub_le_sum _ _).trans (by linarith [lowerAngle_bound (q x-c),lowerAngle_bound (p x-c)])
  · intro x
    by_cases h : p x = q x
    · dsimp only [b']; rw [← h,add_sub_cancel_right]; exact hRad x
    · obtain ⟨h1,h2⟩ := hBand x h
      have hvne : p x-c ≠ 0 := by
        intro heq; rw [heq] at h1; norm_num at h1
      have hn := norm_ne_zero_iff.mpr hvne
      have hu : outCorUnitVec (b x) = outCorUnitVec (lowerAngle (p x-c)) := by
        apply (smul_right_injective (Euc 2) hn)
        exact (hRad x).symm.trans (lowerAngle_eq h1)
      obtain ⟨k,hk⟩ := outCorUnitVec_eq_iff.mp hu
      have heq : outCorUnitVec (b' x) = outCorUnitVec (lowerAngle (q x-c)) := by
        apply outCorUnitVec_eq_iff.mpr
        refine ⟨k,?_⟩
        dsimp only [b']; linarith
      rw [heq]; exact lowerAngle_eq h2

/-- Any positive first-radius sweep with two bounded winding lifts must
hit the fixed upper barrier or an arbitrary inner graph with positive
first radius, bounded angle and radial correction, and exact outer collar.
It may descend to second radius zero; no lower cutoff is imposed. -/
theorem cdxUltra25_caseB_hits_low_graph
    {α : ℝ} (hα0 : 0 < α) (hα8 : α ≤ 1/8)
    (F : Euc 2 → Euc4) (hF : Continuous F)
    (a b : Euc 2 → ℝ) (ha : Continuous a) (hb : Continuous b)
    (E R : ℝ) (hE : 0 ≤ E)
    (ha_err : ∀ x, |a x-x 0| ≤ E) (hb_err : ∀ x, |b x-x 1| ≤ E)
    (hfirst_pos : ∀ x, 0 < ‖euc4FstCLM (F x)‖)
    (ha_eq : ∀ x, euc4FstCLM (F x) =
      ‖euc4FstCLM (F x)‖ • rotAngle2D (a x) torusBaseE0)
    (hb_eq : ∀ x, outCorRadialProfile (F x)-outCorT1Center α =
      ‖outCorRadialProfile (F x)-outCorT1Center α‖ • outCorUnitVec (b x))
    (hR : ∀ x, ‖outCorRadialProfile (F x)-outCorT1Center α‖ ≤ R)
    (g d : Euc 2 → ℝ) (hg : Continuous g) (hd : Continuous d)
    (gmin B : ℝ) (hgmin : 0 < gmin) (hg_ge : ∀ w, gmin ≤ g w)
    (hd_bound : ∀ w, |d w| ≤ B)
    (hOuter : ∀ w, (63/128 : ℝ) ≤ ‖w‖ → g w = 63/64 ∧ d w = 0) :
    ∃ x : Euc 2,
      (∃ s ∈ Icc (0 : ℝ) (5/2), F x ∈ outCorHalfHyperplaneB ∧
        outCorRadialProfile (F x) = outCorBarrierCurve α s) ∨
      (‖euc4SndCLM (F x)‖ ≤ 63/128 ∧
        euc4FstCLM (F x) = g (euc4SndCLM (F x)) •
          rotAngle2D (1/16+d (euc4SndCLM (F x))) torusBaseE0) := by
  let w : Euc 2 → Euc 2 := euc4SndCLM ∘ F
  have hw : Continuous w := euc4SndCLM.continuous.comp hF
  let a' : Euc 2 → ℝ := fun x => a x - d (w x)
  have ha' : Continuous a' := ha.sub (hd.comp hw)
  let rr : Euc 2 → ℝ := fun x => (63/64 : ℝ) / g (w x) * ‖euc4FstCLM (F x)‖
  have hgpos (x : Euc 2) : 0 < g (w x) := hgmin.trans_le (hg_ge _)
  have hrr_pos (x : Euc 2) : 0 < rr x :=
    mul_pos (div_pos (by norm_num) (hgpos x)) (hfirst_pos x)
  have hrr : Continuous rr := (continuous_const.div (hg.comp hw) (fun x => (hgpos x).ne')).mul
    (euc4FstCLM.continuous.comp hF).norm
  let F' : Euc 2 → Euc4 := fun x =>
    euc2ProdToEuc4 (rr x • rotAngle2D (a' x) torusBaseE0, w x)
  have hF' : Continuous F' := contDiff_euc2ProdToEuc4.continuous.comp
    ((hrr.smul (contDiff_rotAngle2D.continuous.comp (ha'.prodMk continuous_const))).prodMk hw)
  have hF'_first (x : Euc 2) : euc4FstCLM (F' x) = rr x • rotAngle2D (a' x) torusBaseE0 := by
    unfold F'; simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hF'_snd (x : Euc 2) : euc4SndCLM (F' x) = w x := by
    unfold F'; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hF'_norm (x : Euc 2) : ‖euc4FstCLM (F' x)‖ = rr x := by
    rw [hF'_first,norm_smul,Real.norm_of_nonneg (hrr_pos x).le,norm_rotAngle2D,norm_torusBaseE0,mul_one]
  have hF'_outer (x : Euc 2) (hx : (63/128 : ℝ) ≤ ‖w x‖) : F' x = F x := by
    obtain ⟨hg0,hd0⟩ := hOuter (w x) hx
    have hr0 : rr x = ‖euc4FstCLM (F x)‖ := by
      unfold rr; rw [hg0]; norm_num
    have ha0 : a' x = a x := by unfold a'; rw [hd0,sub_zero]
    unfold F'
    rw [hr0,ha0,← ha_eq]
    exact euc2ProdToEuc4_euc4ToEuc2Prod (F x)
  let p : Euc 2 → Euc 2 := outCorRadialProfile ∘ F
  let q : Euc 2 → Euc 2 := outCorRadialProfile ∘ F'
  obtain ⟨b',hb',hb'_err,hb'_eq⟩ := cdxUltra25_low_profile_angle_transport p q (outCorT1Center α) b
    (continuous_outCorRadialProfile.comp hF) (continuous_outCorRadialProfile.comp hF') hb hb_eq
    (fun x hx => by
      have hlo : ‖w x‖ < 63/128 := by
        by_contra! ht
        exact hx (by dsimp [p,q]; rw [hF'_outer x ht])
      have hval : (p x-outCorT1Center α) 1 = ‖w x‖ - (1 - Real.sin α/64) := rfl
      have hval' : (q x-outCorT1Center α) 1 = ‖w x‖ - (1 - Real.sin α/64) := by
        change ‖euc4SndCLM (F' x)‖ - (1 - Real.sin α/64) = _
        rw [hF'_snd]
      rw [hval,hval']; constructor <;> linarith [Real.sin_le_one α])
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hd_bound 0)
  have hE' : 0 ≤ E+B+2*Real.pi := by positivity
  have ha'_err (x : Euc 2) : |a' x - x 0| ≤ E+B+2*Real.pi := by
    have heq : a' x - x 0 = (a x-x 0)-d (w x) := by dsimp [a']; ring
    rw [heq]
    exact (abs_sub_le_sum _ _).trans (by linarith [ha_err x,hd_bound (w x),Real.pi_pos])
  have hb''_err (x : Euc 2) : |b' x-x 1| ≤ E+B+2*Real.pi := by
    have heq : b' x-x 1 = (b' x-b x)+(b x-x 1) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (by linarith [hb'_err x,hb_err x])
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  have hp1 (x : Euc 2) : ‖euc4FstCLM (F x)‖ ≤ R+2 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le
      (outCorRadialProfile (F x)-outCorT1Center α) (0 : Fin 2)).trans (hR x)
    change |‖euc4FstCLM (F x)‖-(1+Real.sin α/64)| ≤ R at h
    linarith [(abs_le.mp h).2,Real.sin_le_one α]
  have hp2 (x : Euc 2) : ‖w x‖ ≤ R+2 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le
      (outCorRadialProfile (F x)-outCorT1Center α) (1 : Fin 2)).trans (hR x)
    change |‖w x‖-(1-Real.sin α/64)| ≤ R at h
    linarith [(abs_le.mp h).2,Real.neg_one_le_sin α]
  have hrr_bound (x : Euc 2) : rr x ≤ (R+2)/gmin := by
    have hratio : (63/64 : ℝ)/g (w x) ≤ 1/gmin := by
      apply (div_le_div_iff₀ (hgpos x) hgmin).mpr
      linarith [hg_ge (w x)]
    unfold rr
    calc _ ≤ 1/gmin * (R+2) :=
            mul_le_mul hratio (hp1 x) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hqbound (x : Euc 2) :
      ‖q x-outCorT1Center α‖ ≤ (R+2)/gmin + R + 6 := by
    let v := q x-outCorT1Center α
    have hnorm : ‖v‖ ≤ |v 0| + |v 1| := by
      have hs : ‖v‖ ^ 2 = (v 0)^2 + (v 1)^2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs,sq_abs]
      nlinarith [sq_abs (v 0),sq_abs (v 1),mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1)),
        norm_nonneg v,abs_nonneg (v 0),abs_nonneg (v 1)]
    have hv0 : |v 0| ≤ (R+2)/gmin + 2 := by
      change |‖euc4FstCLM (F' x)‖-(1+Real.sin α/64)| ≤ _
      rw [hF'_norm]
      exact (abs_sub_le_sum _ _).trans (by
        rw [abs_of_pos (hrr_pos x)]
        have hh : |1+Real.sin α/64| ≤ 2 :=
          abs_le.mpr ⟨by linarith [Real.neg_one_le_sin α],by linarith [Real.sin_le_one α]⟩
        linarith [hrr_bound x])
    have hv1 : |v 1| ≤ R+4 := by
      change |‖euc4SndCLM (F' x)‖-(1-Real.sin α/64)| ≤ _
      rw [hF'_snd]
      exact (abs_sub_le_sum _ _).trans (by
        rw [abs_of_nonneg (norm_nonneg _)]
        have hh : |1-Real.sin α/64| ≤ 2 :=
          abs_le.mpr ⟨by linarith [Real.sin_le_one α],by linarith [Real.neg_one_le_sin α]⟩
        linarith [hp2 x])
    change ‖v‖ ≤ _
    linarith
  obtain ⟨x,s,hs,hH,hp⟩ := cdxUltra25_global35_general_caseB_profile_hit hα0 hα8 F' hF'
    a' b' ha' hb' (E+B+2*Real.pi) ((R+2)/gmin + R+6) hE' ha'_err hb''_err
    (fun x => hF'_norm x ▸ hrr_pos x)
    (fun x => by rw [hF'_norm,hF'_first]) hb'_eq hqbound
  have hsnd : ‖w x‖ = (outCorBarrierCurve α s) 1 := by
    have h := congrArg (fun v : Euc 2 => v 1) hp
    change ‖euc4SndCLM (F' x)‖ = _ at h
    rwa [hF'_snd] at h
  have hfst : rr x = (outCorBarrierCurve α s) 0 := by
    have h := congrArg (fun v : Euc 2 => v 0) hp
    change ‖euc4FstCLM (F' x)‖ = _ at h
    rwa [hF'_norm] at h
  refine ⟨x,?_⟩
  by_cases hs25 : s ≤ 5/2
  · have hz : (63/128 : ℝ) ≤ ‖w x‖ := by
      rw [hsnd]
      unfold outCorBarrierCurve
      split_ifs with h1 h2 h3
      · change _ ≤ 1+(-s*Real.cos α-Real.sin α)/64
        have hh := mul_le_mul_of_nonneg_left (Real.cos_le_one α) hs.1
        linarith [Real.sin_le_one α]
      · change _ ≤ 1+(-Real.cos ((2-s)*α)-Real.sin ((2-s)*α))/64
        linarith [Real.cos_le_one ((2-s)*α),Real.sin_le_one ((2-s)*α)]
      · change _ ≤ (3-s)*(63/64)
        linarith
      · exact (h3 (by linarith)).elim
    have heq := hF'_outer x hz
    rw [heq] at hH hp
    exact Or.inl ⟨s,⟨hs.1,hs25⟩,hH,hp⟩
  · have hbar : outCorBarrierCurve α s = WithLp.toLp 2 ![(63/64 : ℝ),(3-s)*(63/64)] := by
      unfold outCorBarrierCurve
      rw [ite_eq_right (by linarith : ¬ s ≤ 1),ite_eq_right (by linarith : ¬ s ≤ 2),ite_eq_left hs.2]
    rw [hbar] at hsnd hfst
    change rr x = 63/64 at hfst
    change ‖w x‖ = (3-s)*(63/64) at hsnd
    have hr_eq : ‖euc4FstCLM (F x)‖ = g (w x) := by
      unfold rr at hfst
      field_simp [(hgpos x).ne'] at hfst
      linarith
    have hdir := (outCor_halfHyperplaneB_fst hH).2
    rw [hF'_norm,hF'_first,hfst] at hdir
    have hrot : rotAngle2D (a' x) torusBaseE0 = rotAngle2D (1/16) torusBaseE0 :=
      smul_right_injective (Euc 2) (by norm_num : (63/64 : ℝ) ≠ 0) hdir
    have hrot' : rotAngle2D (a x) torusBaseE0 = rotAngle2D (1/16+d (w x)) torusBaseE0 := by
      have h := congrArg (rotAngle2D (d (w x))) hrot
      rw [← rotAngle2D_add,← rotAngle2D_add] at h
      have heq : d (w x)+a' x = a x := by unfold a'; ring
      rw [heq,add_comm (d (w x))] at h
      exact h
    refine Or.inr ⟨?_,?_⟩
    · change ‖w x‖ ≤ _
      linarith only [hsnd,hs25]
    · rw [ha_eq,hr_eq,hrot']; rfl

#print axioms cdxUltra25_low_profile_angle_transport
#print axioms cdxUltra25_caseB_hits_low_graph

end Poincare4DModern.Core
