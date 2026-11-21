import A9XOrdinaryBounds5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Topology
open scoped ContDiff
namespace Poincare4D.A9X
open Thm51Rows34.R2 (FourSpace)
open GlobalSelfPlumbing (normalRadius portRadius)
open FiniteKinkPorts (Label center)

abbrev ordinaryTerminalRaw {n : ℕ} (a : Label n) (b : Bool) (p : ℝ × ℝ) : FourSpace :=
  ordinaryJoinRaw a b 1 p.1 p.2

private theorem joinLongitudinal_deriv_pos (b : Bool) (u : unitInterval)
    (hu₀ : 0 < u.val) (hu₁ : u.val < 1) (s : ℝ) (hs : |s| ≤ joinBandWidth b) :
    ∃ d > 0, HasDerivAt
      (fun y => joinLongitudinal (joinGeneratorWidth b) u.val y
        (joinHinge (joinTaperWidth b u.val) y)) d s := by
  let w := joinTaperWidth b u.val
  let P := joinHinge w
  let J := joinStep (s/w)
  let A := (2-u.val)*(2*joinGeneratorWidth b)
  let D := 6*portRadius-24*portRadius*P s
  have hw : 0 < w := joinTaperWidth_pos b hu₀ hu₁
  have hd : HasDerivAt P J s := joinHinge_deriv hw s
  have hx := (((hasDerivAt_id s).sub hd).const_mul A).const_add portRadius
  have hy := (hd.const_mul (6*portRadius)).sub ((hd.pow 2).const_mul (12*portRadius))
  have hsum := hx.add hy
  let d := A*(1-J)+D*J
  refine ⟨d,?_,?_⟩
  · have ha : 0 < A := mul_pos (by linarith) (mul_pos (by norm_num) (joinGeneratorWidth_pos b))
    have hj0 : 0 ≤ J := (joinStep_bounds _).1
    have hj1 : J ≤ 1 := (joinStep_bounds _).2
    have hp := (joinHingeMove_bounds b 1 u hs).2
    change joinHingeMove b 1 u.val s ≤ joinBandWidth b at hp
    rw [joinHingeMove_one] at hp
    have hD : 0 < D := by
      have hq : P s ≤ 1/256 := hp.trans (joinBandWidth_bounds b).2.1
      dsimp [D]
      norm_num [portRadius]
      linarith
    rcases eq_or_lt_of_le hj0 with he | hpj
    · dsimp [d]
      rw [← he,sub_zero,mul_one,mul_zero,add_zero]
      exact ha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sub_nonneg.mpr hj1)) (mul_pos hD hpj)
  · have hcoef : A * (1 - J) + (6 * portRadius * J - 12 * portRadius * (2 * P s ^ 1 * J)) = d := by
      dsimp [d,D]; ring
    change HasDerivAt _ (A * (1 - J) +
      (6 * portRadius * J - 12 * portRadius * (2 * P s ^ 1 * J))) s at hsum
    rw [hcoef] at hsum
    convert hsum using 1
    funext y
    change joinLongitudinal (joinGeneratorWidth b) u.val y (P y) =
      portRadius + A*(y-P y) + (6*portRadius*P y-12*portRadius*(P y)^2)
    unfold joinLongitudinal
    dsimp [A]
    ring

theorem ordinaryTerminalRaw_regular {n : ℕ} (a : Label n) (b : Bool) (u : unitInterval)
    (hu₀ : 0 < u.val) (hu₁ : u.val < 1) (s : ℝ) (hs : |s| ≤ joinBandWidth b) :
    ContDiffAt ℝ ∞ (ordinaryTerminalRaw a b) (u.val,s) ∧
      Function.Injective (fderiv ℝ (ordinaryTerminalRaw a b) (u.val,s)) := by
  let p := (u.val,s)
  let F := ordinaryTerminalRaw a b
  let P := fun q : ℝ × ℝ => joinHinge (joinTaperWidth b q.1) q.2
  have hW : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (joinTaperWidth b q.1,q.2)) := by
    unfold joinTaperWidth; fun_prop
  have hP : ContDiffAt ℝ ∞ P p := by
    have h : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => joinHinge x.1 x.2)
        ((fun q : ℝ × ℝ => (joinTaperWidth b q.1,q.2)) p) :=
      joinHinge_smooth (joinTaperWidth_pos b hu₀ hu₁)
    exact h.comp p hW.contDiffAt
  have hX : ContDiffAt ℝ ∞ (fun q => joinHorizontal (P q)) p := by
    unfold joinHorizontal; fun_prop
  have hY : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ =>
      joinLongitudinal (joinGeneratorWidth b) q.1 q.2 (P q)) p := by
    unfold joinLongitudinal; fun_prop
  have hX' : ContDiffAt ℝ ∞ (fun q =>
      if a.2 then joinHorizontal (P q) else -joinHorizontal (P q)) p := by
    split
    · exact hX
    · exact hX.neg
  have hF : ContDiffAt ℝ ∞ F p := by
    have he : F = fun q : ℝ × ℝ =>
        (center a + (Complex.ofRealCLM
          (if a.2 then joinHorizontal (P q) else -joinHorizontal (P q))) +
          (joinLongitudinal (joinGeneratorWidth b) q.1 q.2 (P q)) • Complex.I,
         (q.1*normalRadius) • Complex.I) := by
      funext q
      simp only [F,ordinaryJoinRaw,joinHingeMove_one,P,
        Complex.ofRealCLM_apply]
    rw [he]
    exact ((contDiffAt_const.add (Complex.ofRealCLM.contDiff.contDiffAt.comp p hX')).add
      (hY.smul contDiffAt_const)).prodMk ((contDiffAt_fst.mul contDiffAt_const).smul contDiffAt_const)
  refine ⟨hF, (injective_iff_map_eq_zero _).mpr ?_⟩
  intro v hv
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L₂ := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  let L₁ := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  have df := (hF.differentiableAt (by simp)).hasFDerivAt
  have h₁ : HasFDerivAt (L₂ ∘ F) (normalRadius • A) p := by
    have eqf : L₂ ∘ F = fun q : ℝ × ℝ => q.1*normalRadius := by
      funext q
      change (ordinaryJoinRaw a b 1 q.1 q.2).2.im = _
      rw [ordinaryJoinRaw_normal,Complex.smul_im,Complex.I_im,smul_eq_mul,mul_one]
    rw [eqf]
    exact A.hasFDerivAt.mul_const normalRadius
  have he := h₁.unique (L₂.hasFDerivAt.comp p df)
  have hv₁ := congrArg (fun M : (ℝ × ℝ) →L[ℝ] ℝ => M v) he
  change normalRadius*v.1 = L₂ (fderiv ℝ F p v) at hv₁
  rw [hv,map_zero] at hv₁
  have hz : v.1 = 0 := (mul_eq_zero.mp hv₁).resolve_left (by norm_num [normalRadius])
  obtain ⟨d,hd,hdY⟩ := joinLongitudinal_deriv_pos b u hu₀ hu₁ s hs
  have hline : HasDerivAt (fun y : ℝ => (u.val,y)) (0,1) s :=
    (hasDerivAt_const s u.val).prodMk (hasDerivAt_id s)
  have heq : (L₁ ∘ F) ∘ (fun y : ℝ => (u.val,y)) =
      fun y => joinLongitudinal (joinGeneratorWidth b) u.val y (P (u.val,y)) := by
    funext y
    change (ordinaryJoinRaw a b 1 u.val y).1.im = _
    rw [ordinaryJoinRaw_im,joinHingeMove_one]
  have hd' : HasDerivAt ((L₁ ∘ F) ∘ fun y : ℝ => (u.val,y)) d s := heq.symm ▸ hdY
  have hvd := hd'.unique ((L₁.hasFDerivAt.comp p df).comp_hasDerivAt s hline)
  change d = L₁ (fderiv ℝ F p (0,1)) at hvd
  have hvEq : v = v.2 • ((0,1) : ℝ × ℝ) := by
    apply Prod.ext <;> simp [hz]
  have hz' : L₁ (fderiv ℝ F p v) = 0 := by rw [hv,map_zero]
  rw [hvEq,map_smul,map_smul,← hvd,smul_eq_mul] at hz'
  exact Prod.ext hz ((mul_eq_zero.mp hz').resolve_right hd.ne')

end Poincare4D.A9X
