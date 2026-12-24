import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalDirectedConnector5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_CancelLocalPart4A

set_option maxSynthPendingDepth 3

noncomputable section


/-! An exact transverse upper-level arc in an index-one Morse chart:
only its central point has backward limit the designated critical point.
All other points have actual backward trajectories to the lower sublevel. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

/-- Upper-level arc at offset `d²` in an exact index-one chart, with an
arbitrary unit direction in the positive four-plane. The signed negative
coordinate is the arc parameter. -/
def w2TradeCrossVec (d : ℝ) (v : Euc4) (s : ℝ) : Euc5 :=
  insertCoord (0 : Fin 5) (Real.sqrt (d^2+s^2) • v,s)

theorem w2_trade_cross_vec_norm (d : ℝ) (hd : 0 < d) (v : Euc4) (hv : ‖v‖=1)
    (s : ℝ) (hs : |s| ≤ d) : ‖w2TradeCrossVec d v s‖ ≤ 3*d := by
  have hs' : s^2 ≤ d^2 := by
    have h1 := (abs_le.mp hs).1
    have h2 := (abs_le.mp hs).2
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith [h1] : 0 ≤ d+s)]
  have hsq := Real.sq_sqrt (show 0 ≤ d^2+s^2 by positivity)
  have hn : Real.sqrt (d^2+s^2) ≤ 2*d := by nlinarith [Real.sqrt_nonneg (d^2+s^2)]
  calc ‖w2TradeCrossVec d v s‖ ≤ ‖Real.sqrt (d^2+s^2) • v‖ + |s| := norm_insertCoord_le _ _ _
    _ = Real.sqrt (d^2+s^2) + |s| := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),hv,mul_one]
    _ ≤ 3*d := by linarith

theorem w2_trade_cross_vec_quad (d : ℝ) (v : Euc4) (hv : ‖v‖=1) (s : ℝ) :
    morseQuad 1 5 (w2TradeCrossVec d v s) = d^2 := by
  unfold w2TradeCrossVec
  rw [w2_morseQuad_one_eq_drop,dropCoord_insertCoord,insertCoord_apply_same,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),hv,mul_one,
    Real.sq_sqrt (by positivity : 0 ≤ d^2+s^2)]
  ring

section ExactChart
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc5 M]
  [IsManifold (𝓘(ℝ,Euc5)) ∞ M]

/-- Actual backward-flow behavior of the transverse crossing arc in a
genuine Morse chart. Its central positive-axis point converges backward
to the chosen critical, while every off-axis point reaches strictly
below the critical value before leaving the chart. -/
theorem w2_trade_crossing_arc_5d
    (X Y : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s+t) x)
    (hΦcont : Continuous (Function.uncurry Φ))
    (hΦcurve : ∀ x, Y.IsIntegralCurve (fun t => Φ t x) Set.univ)
    (F : M → ℝ) (p : M) (φ : OpenPartialHomeomorph M Euc5)
    (hφma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ M)
    (hp : φ.symm 0 = p) {R d : ℝ} (hd : 0 < d) (hdR : 4*d ≤ R)
    (hcb : Metric.closedBall (0:Euc5) R ⊆ φ.target)
    (hF : ∀ y ∈ Metric.closedBall (0:Euc5) R,
      F (φ.symm y) = F p + morseQuad 1 5 y)
    (hmodel : ∀ y ∈ Metric.closedBall (0:Euc5) R,
      chartVec φ X.toFun y = morseGrad2 1 y)
    (hY : ∀ x ∈ φ.symm '' Metric.closedBall (0:Euc5) R, Y.toFun x = X.toFun x)
    (v : Euc4) (hv : ‖v‖=1) :
    let γ : ℝ → M := fun s => φ.symm (w2TradeCrossVec d v s)
    ContMDiffOn 𝓘(ℝ,ℝ) (𝓘(ℝ,Euc5)) ∞ γ (Set.Icc (-d) d) ∧
    Set.InjOn γ (Set.Icc (-d) d) ∧
    (∀ s ∈ Set.Icc (-d) d, F (γ s) = F p+d^2 ∧ φ (γ s) (0:Fin 5) = s) ∧
    Tendsto (fun t : ℝ => Φ (-t) (γ 0)) atTop (𝓝 p) ∧
    (∀ s ∈ Set.Icc (-d) d, s ≠ 0 → ∃ T < 0,
      Φ T (γ s) ∈ φ.symm '' Metric.closedBall (0:Euc5) R ∧ F (Φ T (γ s)) < F p) := by
  intro γ
  have hR : 0 < R := by linarith
  have hnorm (s : ℝ) (hs : s ∈ Set.Icc (-d) d) :
      w2TradeCrossVec d v s ∈ Metric.closedBall (0:Euc5) R := by
    rw [mem_closedBall_zero_iff]
    exact (w2_trade_cross_vec_norm d hd v hv s (abs_le.mpr hs)).trans (by linarith)
  have hγφ (s : ℝ) (hs : s ∈ Set.Icc (-d) d) : φ (γ s) = w2TradeCrossVec d v s :=
    φ.right_inv (hcb (hnorm s hs))
  have hγsmooth : ContMDiffOn 𝓘(ℝ,ℝ) (𝓘(ℝ,Euc5)) ∞ γ (Set.Icc (-d) d) := by
    have hcd : ContDiff ℝ ∞ (fun s : ℝ => Real.sqrt (d^2+s^2)) := by
      apply ContDiff.sqrt (contDiff_const.add (contDiff_id.pow 2))
      intro s
      exact ne_of_gt (by positivity)
    have hvec : ContDiff ℝ ∞ (fun s : ℝ => w2TradeCrossVec d v s) :=
      (insertCoord (0:Fin 5)).contDiff.comp ((hcd.smul contDiff_const).prodMk contDiff_id)
    exact (contMDiffOn_symm_of_mem_maximalAtlas hφma).comp hvec.contMDiff.contMDiffOn
      (fun s hs => hcb (hnorm s hs))
  have hγheight (s : ℝ) (hs : s ∈ Set.Icc (-d) d) : F (γ s) = F p+d^2 := by
    exact (hF _ (hnorm s hs)).trans (by rw [w2_trade_cross_vec_quad d v hv])
  have hx0 (s : ℝ) (hs : s ∈ Set.Icc (-d) d) : φ (γ s) (0:Fin 5) = s := by
    rw [hγφ s hs,w2TradeCrossVec,insertCoord_apply_same]
  have hflowFormula (s t : ℝ) :
      (WithLp.toLp 2 fun i : Fin 5 => if i.1 < 1 then
        Real.exp (-2*t) * w2TradeCrossVec d v s i
        else Real.exp (2*t) * w2TradeCrossVec d v s i : Euc5) =
      insertCoord (0:Fin 5) (Real.exp (2*t) • (Real.sqrt (d^2+s^2) • v),
        Real.exp (-2*t)*s) := by
    ext i
    by_cases hi : i = 0
    · subst i
      simp [w2TradeCrossVec,insertCoord_apply_same]
    · have hi' : ¬ i.1 < 1 := by
        intro h
        apply hi
        exact Fin.ext (by omega)
      change (if i.1 < 1 then Real.exp (-2*t) * w2TradeCrossVec d v s i
        else Real.exp (2*t) * w2TradeCrossVec d v s i) = _
      rw [if_neg hi']
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
      rw [w2TradeCrossVec,insertCoord_apply_succAbove,insertCoord_apply_succAbove]
      simp [PiLp.smul_apply,smul_eq_mul]
  refine ⟨hγsmooth,fun s hs t ht h => by rw [← hx0 s hs,← hx0 t ht,h],
    fun s hs => ⟨hγheight s hs,hx0 s hs⟩,?_,?_⟩
  · have hγ0 (t : ℝ) (ht : 0 ≤ t) :
        Φ (-t) (γ 0) = φ.symm (insertCoord (0:Fin 5) (Real.exp (-2*t) • (d • v),0)) := by
      have hTstay : ∀ u ∈ Set.Icc (-t) 0,
          (WithLp.toLp 2 fun i : Fin 5 => if i.1 < 1 then
            Real.exp (-2*u) * w2TradeCrossVec d v 0 i
            else Real.exp (2*u) * w2TradeCrossVec d v 0 i : Euc5) ∈
              Metric.closedBall (0:Euc5) R := by
        intro u hu
        rw [hflowFormula,mem_closedBall_zero_iff,zero_pow (by norm_num : (2:ℕ) ≠ 0),
          add_zero,Real.sqrt_sq hd.le,mul_zero]
        have hexp := Real.exp_le_one_iff.mpr (by linarith [hu.2] : 2*u≤0)
        calc ‖insertCoord (0:Fin 5) (Real.exp (2*u) • (d • v),0)‖
            ≤ ‖Real.exp (2*u) • (d • v)‖ + |(0:ℝ)| := norm_insertCoord_le _ _ _
          _ = Real.exp (2*u)*d := by
            rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
              abs_of_pos hd,hv,mul_one,abs_zero,add_zero]
          _ ≤ R := by nlinarith
      have hfl := flow_morseGrad2_chart_5d (W₀ := φ.symm '' Metric.closedBall (0:Euc5) R)
        hY hΦ0 hΦadd hΦcont hΦcurve hR hφma hcb Subset.rfl hmodel
        (neg_nonpos.mpr ht) le_rfl hTstay (-t) ⟨le_rfl,neg_nonpos.mpr ht⟩
      rw [hfl.1,hflowFormula]
      simp [γ,Real.sqrt_sq hd.le,show 2 * -t = -2*t by ring]
    have he : Tendsto (fun t : ℝ => Real.exp (-2*t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num : (-2:ℝ)<0) tendsto_id)
    have hvec := ((insertCoord (0:Fin 5)).continuous.continuousAt (x := ((0:ℝ) • (d • v),0))).tendsto.comp
      ((he.smul (tendsto_const_nhds (x := d • v))).prodMk_nhds (tendsto_const_nhds (x:= (0:ℝ))))
    have hto0 : Tendsto (fun t : ℝ => insertCoord (0:Fin 5) (Real.exp (-2*t) • (d • v),0))
        atTop (𝓝 (0:Euc5)) := by
      have hz : insertCoord (0:Fin 5) ((0:ℝ) • (d • v), (0:ℝ)) = (0:Euc5) := by
        rw [zero_smul]
        exact (insertCoord (0:Fin 5)).map_zero
      rw [hz] at hvec
      exact hvec
    have hsymm := (φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds
      (hcb (Metric.mem_closedBall_self hR.le)))).tendsto.comp hto0
    rw [hp] at hsymm
    exact hsymm.congr' ((eventually_ge_atTop 0).mono fun t ht => (hγ0 t ht).symm)
  · intro s hs hne
    let A := 2*d/|s|
    have hspos : 0 < |s| := abs_pos.mpr hne
    have hsd : |s| ≤ d := abs_le.mpr hs
    have hA2 : 2 ≤ A := (le_div_iff₀ hspos).mpr (by linarith)
    have hA : 0 < A := by linarith
    let T := -Real.log A/2
    have hlog : 0 < Real.log A := Real.log_pos (by linarith)
    have hT : T < 0 := by dsimp [T]; linarith
    have heT : Real.exp (-2*T) = A := by
      rw [show -2*T = Real.log A by dsimp [T]; ring,Real.exp_log hA]
    have hposT : Real.exp (2*T) = A⁻¹ := by
      rw [show 2*T = -(-2*T) by ring,Real.exp_neg,heT]
    have hsSq : s^2 ≤ d^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.1] : 0 ≤ d+s)]
    have hsq : Real.sqrt (d^2+s^2)^2 = d^2+s^2 := Real.sq_sqrt (by positivity)
    have hsqrt : Real.sqrt (d^2+s^2) ≤ 2*d := by
      nlinarith [Real.sqrt_nonneg (d^2+s^2)]
    have hstay : ∀ u ∈ Set.Icc T 0,
        (WithLp.toLp 2 fun i : Fin 5 => if i.1 < 1 then
          Real.exp (-2*u) * w2TradeCrossVec d v s i
          else Real.exp (2*u) * w2TradeCrossVec d v s i : Euc5)
          ∈ Metric.closedBall (0:Euc5) R := by
      intro u hu
      rw [hflowFormula,mem_closedBall_zero_iff]
      have he1 : Real.exp (-2*u) ≤ A := by rw [←heT]; exact Real.exp_le_exp.mpr (by linarith [hu.1])
      have he2 : Real.exp (2*u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.2])
      have hprod : Real.exp (-2*u)*|s| ≤ 2*d := by
        calc _ ≤ A*|s| := mul_le_mul_of_nonneg_right he1 hspos.le
            _ = 2*d := div_mul_cancel₀ _ hspos.ne'
      calc ‖insertCoord (0:Fin 5) (Real.exp (2*u) • (Real.sqrt (d^2+s^2) • v),
                Real.exp (-2*u)*s)‖
          ≤ ‖Real.exp (2*u) • (Real.sqrt (d^2+s^2) • v)‖ + |Real.exp (-2*u)*s| :=
              norm_insertCoord_le _ _ _
        _ = Real.exp (2*u)*Real.sqrt (d^2+s^2) + Real.exp (-2*u)*|s| := by
          rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _),abs_of_nonneg (Real.sqrt_nonneg _),hv,mul_one,
            abs_mul,abs_of_pos (Real.exp_pos _)]
        _ ≤ R := by nlinarith [mul_le_mul_of_nonneg_right he2 (Real.sqrt_nonneg (d^2+s^2))]
    have hfl := flow_morseGrad2_chart_5d (W₀ := φ.symm '' Metric.closedBall (0:Euc5) R)
      hY hΦ0 hΦadd hΦcont hΦcurve hR hφma hcb Subset.rfl hmodel
      hT.le le_rfl hstay T ⟨le_rfl,hT.le⟩
    refine ⟨T,hT,hfl.2,?_⟩
    let y := insertCoord (0:Fin 5) (Real.exp (2*T) • (Real.sqrt (d^2+s^2) • v),Real.exp (-2*T)*s)
    have hy : y ∈ Metric.closedBall (0:Euc5) R := by
      simpa only [hflowFormula] using hstay T ⟨le_rfl,hT.le⟩
    change F (Φ T (φ.symm (w2TradeCrossVec d v s))) < F p
    rw [hfl.1,hflowFormula,hF y hy,w2_morseQuad_one_eq_drop,dropCoord_insertCoord,insertCoord_apply_same]
    have hnorm : ‖Real.exp (2*T) • (Real.sqrt (d^2+s^2) • v)‖ ≤ d := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _),abs_of_nonneg (Real.sqrt_nonneg _),hv,mul_one,hposT]
      rw [←div_eq_inv_mul]
      exact (div_le_iff₀ hA).mpr (by nlinarith)
    have habs : |Real.exp (-2*T)*s| = 2*d := by
      rw [abs_mul,abs_of_pos (Real.exp_pos _),heT]; exact div_mul_cancel₀ _ hspos.ne'
    have hsqNeg : (Real.exp (-2*T)*s)^2 = (2*d)^2 := by
      rw [←sq_abs,habs]
    nlinarith [norm_nonneg (Real.exp (2*T) • (Real.sqrt (d^2+s^2) • v))]

end ExactChart

#print axioms w2_trade_cross_vec_norm
#print axioms w2_trade_cross_vec_quad
#print axioms w2_trade_crossing_arc_5d
end Poincare4DModern.Outer
