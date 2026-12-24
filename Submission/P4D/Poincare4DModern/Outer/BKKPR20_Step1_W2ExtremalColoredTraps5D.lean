import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalColoredAxes5D
import Submission.P4D.Poincare4DModern.DiffTop.MilnorCollarTwist5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Opposite lower-sublevel colors force an isolated connecting trajectory
from the marked minimum and a lower transit for the other saddle branch. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Euc 5

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc5 M]
  [IsManifold (𝓘(ℝ, Euc5)) ∞ M]

/-- Reversing time gives the genuine integral curves of the pointwise
negated smooth vector field. -/
theorem w2_negated_integral_curve_5d
    (X : SmoothVectorField 5 M) (γ : ℝ → M) (hγ : X.IsIntegralCurve γ Set.univ) :
    X.neg.IsIntegralCurve (fun t => γ (-t)) Set.univ := by
  refine ⟨((continuousOn_univ.mp hγ.1).comp continuous_neg).continuousOn,?_⟩
  intro t _ e he hes
  have hd := (hγ.2 (-t) (Set.mem_univ _) e he hes).scomp t (hasDerivAt_neg t)
  change HasDerivAt (fun τ => e (γ (-τ))) _ t at hd
  convert hd using 1
  unfold chartVec SmoothVectorField.neg SmoothVectorField.smul
  rw [map_smul]
  simp

/-- Compact backwards trajectories of a genuine gradient-like flow converge
to an actual critical point. -/
theorem w2_backward_tendsto_critical_of_finite_compact_trap_5d
    (X : SmoothVectorField 5 M) (F : M → ℝ)
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hXnn : ∀ z, 0 ≤ X.lieDeriv F z)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s+t) x)
    (hΦcont : ∀ t, Continuous (Φ t))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    (x : M) {a : ℝ} (hbd : ∀ t ≥ 0, a ≤ F (Φ (-t) x))
    {K : Set M} (hK : IsCompact K) (htrap : ∀ t ≥ 0, Φ (-t) x ∈ K)
    (hpos : ∀ z ∈ K, ¬ IsCriticalPt 5 F z → 0 < X.lieDeriv F z)
    (hfinite : {z ∈ K | IsCriticalPt 5 F z}.Finite) :
    ∃ z ∈ K, IsCriticalPt 5 F z ∧ Tendsto (fun t => Φ (-t) x) atTop (𝓝 z) := by
  let Ψ : ℝ → M → M := fun t z => Φ (-t) z
  have hΨ0 (z : M) : Ψ 0 z = z := by simp [Ψ,hΦ0]
  have hΨadd (s t : ℝ) (z : M) : Ψ s (Ψ t z) = Ψ (s+t) z := by
    simp only [Ψ,hΦadd,neg_add]
  have hΨcont (t : ℝ) : Continuous (Ψ t) := hΦcont _
  have hΨcurve (z : M) : X.neg.IsIntegralCurve (fun t => Ψ t z) Set.univ :=
    w2_negated_integral_curve_5d X (fun t => Φ t z) (hΦcurve z)
  have hYnn (z : M) : 0 ≤ X.neg.lieDeriv (fun y => -F y) z := by
    rw [neg_vf_lieDeriv_neg (m := 4) X hF]
    exact hXnn z
  have hγcont : Continuous (fun t => Ψ t x) := continuousOn_univ.mp (hΨcurve x).1
  obtain ⟨z,hz,hlim⟩ := w2_tendsto_unique_limit_of_finite_trap_5d
    (fun t => Ψ t x) hγcont hK htrap hfinite (fun z hzK hzcl => by
      refine ⟨hzK,?_⟩
      by_contra hn
      have hz := w2_flow_cluster_lieDeriv_zero_5d X.neg (fun y => -F y) hF.neg hYnn
        Ψ hΨ0 hΨadd hΨcont hΨcurve x (-a) (fun t ht => neg_le_neg (hbd t ht)) z hzcl
      rw [neg_vf_lieDeriv_neg (m := 4) X hF] at hz
      linarith [hpos z hzK hn])
  exact ⟨z,hz.1,hz.2.2,hlim⟩

/-- A two-critical compact strip traps the positively colored incoming branch
at the marked minimum. Its negatively colored counterpart must cross a
prescribed lower regular level: the color obstructs convergence to p and
monotonicity obstructs convergence to the upper saddle. -/
theorem w2_backward_pair_of_opposite_colors_5d
    (X : SmoothVectorField 5 M) (F : M → ℝ)
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hXnn : ∀ z, 0 ≤ X.lieDeriv F z)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s+t) x)
    (hΦcont : ∀ t, Continuous (Φ t))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {K W : Set M} (hK : IsCompact K) (hKW : K ⊆ W)
    (hpos : ∀ z ∈ K, ¬ IsCriticalPt 5 F z → 0 < X.lieDeriv F z)
    (p q x y : M) {a c : ℝ} (hqheight : F q = c)
    (honly : ∀ z ∈ K, IsCriticalPt 5 F z → z = p ∨ z = q)
    (hxa : a < F x) (hya : a < F y)
    (htrap : ∀ z ∈ ({x,y} : Set M), ∀ t ≥ 0, a ≤ F (Φ (-t) z) → Φ (-t) z ∈ K)
    (hp : p ∈ {z | z ∈ W ∧ F z < c})
    (hx : x ∈ {z | z ∈ W ∧ F z < c})
    (hy : y ∈ {z | z ∈ W ∧ F z < c})
    (C : Set {z | z ∈ W ∧ F z < c}) (hC : IsClopen C)
    (hpC : ⟨p,hp⟩ ∈ C) (hxC : ⟨x,hx⟩ ∈ C) (hyC : ⟨y,hy⟩ ∉ C)
    (hCb : ∀ z ∈ C, a < F z.1) :
    Tendsto (fun t => Φ (-t) x) atTop (𝓝 p) ∧
    ∃ T > 0, (∀ t ∈ Set.Icc 0 T, Φ (-t) y ∈ W) ∧ F (Φ (-T) y) = a := by
  let B := {z | z ∈ W ∧ F z < c}
  have hmono (z : M) : Antitone (fun t => F (Φ (-t) z)) := by
    have hd (t : ℝ) : HasDerivAt (fun u => F (Φ u z)) (X.lieDeriv F (Φ t z)) t :=
      (hΦcurve z).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)
    have hm : Monotone (fun t => F (Φ t z)) :=
      monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
        (fun t => by rw [(hd t).deriv]; exact hXnn _)
    intro s t hst
    exact hm (neg_le_neg hst)
  have hheight (z : M) (hz : z ∈ B) {t : ℝ} (ht : 0 ≤ t) : F (Φ (-t) z) < c := by
    have hh := hmono z ht
    change F (Φ (-t) z) ≤ F (Φ (-0) z) at hh
    rw [neg_zero,hΦ0] at hh
    exact hh.trans_lt hz.2
  have hFcont (z : M) : Continuous (fun t => F (Φ (-t) z)) :=
    hF.continuous.comp ((continuousOn_univ.mp (hΦcurve z).1).comp continuous_neg)
  have hhit (z : M) (hza : a < F z) (t : ℝ) (ht : 0 ≤ t) (hzt : F (Φ (-t) z) ≤ a) :
      ∃ T > 0, F (Φ (-T) z) = a := by
    obtain ⟨T,hT,hEq⟩ := intermediate_value_Icc' ht (hFcont z).continuousOn
      ⟨hzt,by simpa [hΦ0] using hza.le⟩
    have hTp : 0 < T := by
      refine lt_of_le_of_ne hT.1 ?_
      intro he
      change F (Φ (-T) z) = a at hEq
      rw [←he,neg_zero,hΦ0] at hEq
      exact hza.ne' hEq
    exact ⟨T,hTp,hEq⟩
  have hpathcolor (z : M) (hzy : z ∈ ({x,y} : Set M)) (hzB : z ∈ B) (T : ℝ) (hT : 0 ≤ T)
      (hTa : a ≤ F (Φ (-T) z)) :
      ∃ (hzT : Φ (-T) z ∈ B), (⟨Φ (-T) z,hzT⟩ : B) ∈ C ↔ (⟨z,hzB⟩ : B) ∈ C := by
    have hmem (t : ℝ) (ht : t ∈ Set.Icc 0 T) : Φ (-t) z ∈ B :=
      ⟨hKW (htrap z hzy t ht.1 (hTa.trans (hmono z ht.2))),hheight z hzB ht.1⟩
    let g : Set.Icc (0 : ℝ) T → B := fun t => ⟨Φ (-t.1) z,hmem t.1 t.2⟩
    have hg : Continuous g := (((continuousOn_univ.mp (hΦcurve z).1).comp continuous_neg).comp continuous_subtype_val).subtype_mk _
    letI : PreconnectedSpace (Set.Icc (0 : ℝ) T) := Subtype.preconnectedSpace isPreconnected_Icc
    have h := w2_clopen_color_iff_along_preconnected C hC g hg ⟨T,⟨hT,le_rfl⟩⟩ ⟨0,⟨le_rfl,hT⟩⟩
    have he : g ⟨0,⟨le_rfl,hT⟩⟩ = ⟨z,hzB⟩ := Subtype.ext (by simp [g,hΦ0])
    rw [he] at h
    exact ⟨hmem T ⟨hT,le_rfl⟩,h⟩
  have hxm : x ∈ ({x,y} : Set M) := by simp
  have hym : y ∈ ({x,y} : Set M) := by simp
  have hxalways : ∀ t ≥ 0, a < F (Φ (-t) x) := by
    intro t ht
    by_contra hn
    obtain ⟨T,hT,hEq⟩ := hhit x hxa t ht (le_of_not_gt hn)
    obtain ⟨hTB,hTC⟩ := hpathcolor x hxm hx T hT.le hEq.ge
    have hh := hCb ⟨Φ (-T) x,hTB⟩ (hTC.mpr hxC)
    exact hh.ne' hEq
  have hlim (z : M) (hzy : z ∈ ({x,y} : Set M)) (hzB : z ∈ B)
      (halways : ∀ t ≥ 0, a ≤ F (Φ (-t) z)) : Tendsto (fun t => Φ (-t) z) atTop (𝓝 p) := by
    have hfin : {r ∈ K | IsCriticalPt 5 F r}.Finite :=
      ((Set.finite_singleton q).insert p).subset fun r hr => by simpa using honly r hr.1 hr.2
    obtain ⟨r,hrK,hr,hlim⟩ := w2_backward_tendsto_critical_of_finite_compact_trap_5d X F hF hXnn
      Φ hΦ0 hΦadd hΦcont hΦcurve z halways hK (fun t ht => htrap z hzy t ht (halways t ht)) hpos hfin
    rcases honly r hrK hr with h | h
    · simpa [h] using hlim
    · subst r
      have hclosed : IsClosed {w : M | F w ≤ F z} := isClosed_le hF.continuous continuous_const
      have hev : ∀ᶠ t : ℝ in atTop, Φ (-t) z ∈ {w : M | F w ≤ F z} := by
        filter_upwards [eventually_ge_atTop 0] with t ht
        have hh := hmono z ht
        simpa [hΦ0] using hh
      have hle : F q ≤ F z := hclosed.mem_of_tendsto hlim hev
      rw [hqheight] at hle
      exact False.elim (hzB.2.not_ge hle)
  refine ⟨hlim x hxm hx (fun t ht => (hxalways t ht).le),?_⟩
  have hcross : ∃ t ≥ 0, F (Φ (-t) y) ≤ a := by
    by_contra hn
    have hyalways : ∀ t ≥ 0, a < F (Φ (-t) y) :=
      fun t ht => lt_of_not_ge fun hh => hn ⟨t,ht,hh⟩
    have hyl := hlim y hym hy (fun t ht => (hyalways t ht).le)
    obtain ⟨L,hL,hLC⟩ := isClosed_induced_iff.mp hC.2.isClosed_compl
    have hnotC : ∀ᶠ t : ℝ in atTop, Φ (-t) y ∈ L := by
      filter_upwards [eventually_ge_atTop 0] with t ht
      obtain ⟨hTB,hTC⟩ := hpathcolor y hym hy t ht (hyalways t ht).le
      have hh : (⟨Φ (-t) y,hTB⟩ : B) ∈ Cᶜ := fun h => hyC (hTC.mp h)
      rw [←hLC] at hh
      exact hh
    have hpL := hL.mem_of_tendsto hyl hnotC
    have hpnot : (⟨p,hp⟩ : B) ∈ Cᶜ := by rw [←hLC]; exact hpL
    exact hpnot hpC
  obtain ⟨t,ht,hta⟩ := hcross
  obtain ⟨T,hT,hEq⟩ := hhit y hya t ht hta
  exact ⟨T,hT,fun u hu => hKW (htrap y hym u hu.1 (hEq.ge.trans (hmono y hu.2))),hEq⟩

/-- Any backward-convergent nonstationary orbit at an exact minimum meets
*every* sufficiently small prescribed outgoing sphere. The meeting time is
positive when the target lies above that sphere's height. This gives the
finite minimum-to-saddle connector, not merely an asymptotic path. -/
theorem w2_backward_min_limit_meets_outgoing_sphere_5d
    (X : SmoothVectorField 5 M) (F : M → ℝ)
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hXnn : ∀ z, 0 ≤ X.lieDeriv F z)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s+t) x)
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {p x : M} (hlim : Tendsto (fun t => Φ (-t) x) atTop (𝓝 p))
    {φ : OpenPartialHomeomorph M Euc5} (hφma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {R s : ℝ} (hs : 0 < s) (hsR : s < R)
    (hcb : Metric.closedBall (0 : Euc5) R ⊆ φ.target)
    (hp : φ.symm 0 = p)
    (hquad : ∀ y ∈ Metric.closedBall (0 : Euc5) R, F (φ.symm y) = F p + morseQuad 0 5 y)
    (hmodel : ∀ y ∈ Metric.closedBall (0 : Euc5) R, chartVec φ X.toFun y = morseGrad2 0 y)
    (hxf : F p + s ^ 2 < F x) {a : ℝ} (ha : a ≤ F p + s ^ 2)
    (W : Set M) (htrap : ∀ t ≥ 0, a ≤ F (Φ (-t) x) → Φ (-t) x ∈ W) :
    ∃ (u : Euc5) (T : ℝ), ‖u‖ = s ∧ 0 < T ∧ Φ T (φ.symm u) = x ∧
      (∀ t ∈ Set.Icc 0 T, Φ t (φ.symm u) ∈ W) := by
  have hR := hs.trans hsR
  have h0t := hcb (Metric.mem_closedBall_self hR.le)
  let V := φ.source ∩ φ ⁻¹' Metric.ball (0 : Euc5) s
  have hV : IsOpen V := φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
  have hpV : p ∈ V := ⟨hp ▸ φ.map_target h0t,by
    rw [Set.mem_preimage,←hp,φ.right_inv h0t]
    exact Metric.mem_ball_self hs⟩
  have hev : ∀ᶠ t : ℝ in atTop, Φ (-t) x ∈ V := hlim (hV.mem_nhds hpV)
  obtain ⟨t,htV,ht⟩ := (hev.and (eventually_ge_atTop (0 : ℝ))).exists
  let z := φ (Φ (-t) x)
  have hzlt : ‖z‖ < s := mem_ball_zero_iff.mp htV.2
  have hz := φ.left_inv htV.1
  have hzne : z ≠ 0 := by
    intro h
    have hpx : Φ (-t) x = p := by rw [←hz,show φ (Φ (-t) x) = z from rfl,h,hp]
    have hfix : Φ (-t) p = p := by
      have hzero := w2_exact_indexZero_backward_ray_5d X Φ hΦ0 hΦcurve hφma hR hcb hmodel
        (0 : Euc5) (Metric.mem_ball_self hR) (-t) (neg_nonpos.mpr ht)
      simpa [hp] using hzero
    have he := congrArg (Φ t) (hpx.trans hfix.symm)
    rw [hΦadd,hΦadd,add_neg_cancel,hΦ0,hΦ0] at he
    rw [he] at hxf
    nlinarith [sq_nonneg s]
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hzne
  let u := (s / ‖z‖) • z
  have hu : ‖u‖ = s := by
    simp only [u,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hs hzn)]
    field_simp
  have huR : u ∈ Metric.ball (0 : Euc5) R := mem_ball_zero_iff.mpr (by rwa [hu])
  let τ := Real.log (‖z‖ / s) / 2
  have hdivp : 0 < ‖z‖ / s := div_pos hzn hs
  have hdivlt : ‖z‖ / s < 1 := (div_lt_iff₀ hs).mpr (by simpa using hzlt)
  have hτ : τ ≤ 0 := by dsimp [τ]; linarith [Real.log_neg hdivp hdivlt]
  have hexp : Real.exp (2 * τ) = ‖z‖ / s := by
    rw [show 2 * τ = Real.log (‖z‖ / s) by dsimp [τ]; ring,Real.exp_log hdivp]
  have hsmul : Real.exp (2 * τ) • u = z := by
    rw [hexp,show u = (s/‖z‖) • z from rfl,smul_smul]
    rw [show (‖z‖ / s) * (s / ‖z‖) = 1 by field_simp,one_smul]
  have hconn : Φ τ (φ.symm u) = Φ (-t) x := by
    rw [w2_exact_indexZero_backward_ray_5d X Φ hΦ0 hΦcurve hφma hR hcb hmodel u huR τ hτ,hsmul]
    exact hz
  let T := t+τ
  have hT : Φ T (φ.symm u) = x := by
    rw [show T=t+τ from rfl,←hΦadd,hconn,hΦadd,add_neg_cancel,hΦ0]
  have hmono : Monotone (fun t => F (Φ t (φ.symm u))) := by
    have hd (t : ℝ) : HasDerivAt (fun v => F (Φ v (φ.symm u))) (X.lieDeriv F (Φ t (φ.symm u))) t :=
      (hΦcurve (φ.symm u)).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)
    exact monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
      (fun t => by rw [(hd t).deriv]; exact hXnn _)
  have hminquad : morseQuad 0 5 u = ‖u‖ ^ 2 := by
    unfold morseQuad; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs,sq_abs]
  have hFu : F (φ.symm u) = F p + s^2 := by rw [hquad _ (Metric.ball_subset_closedBall huR),hminquad,hu]
  have hTp : 0 < T := by
    by_contra hn
    have hh := hmono (le_of_not_gt hn)
    change F (Φ T (φ.symm u)) ≤ F (Φ 0 (φ.symm u)) at hh
    rw [hT,hΦ0,hFu] at hh
    exact hxf.not_ge hh
  refine ⟨u,T,hu,hTp,hT,?_⟩
  intro v hv
  have he : Φ (-(T-v)) x = Φ v (φ.symm u) := by rw [←hT,hΦadd,show -(T-v)+T=v by ring]
  have hh := hmono hv.1
  change F (Φ 0 (φ.symm u)) ≤ F (Φ v (φ.symm u)) at hh
  rw [hΦ0,hFu] at hh
  rw [←he]
  exact htrap (T-v) (sub_nonneg.mpr hv.2) (by rw [he]; exact ha.trans hh)

#print axioms w2_negated_integral_curve_5d
#print axioms w2_backward_tendsto_critical_of_finite_compact_trap_5d
#print axioms w2_backward_pair_of_opposite_colors_5d
#print axioms w2_backward_min_limit_meets_outgoing_sphere_5d

end Poincare4DModern.Outer
