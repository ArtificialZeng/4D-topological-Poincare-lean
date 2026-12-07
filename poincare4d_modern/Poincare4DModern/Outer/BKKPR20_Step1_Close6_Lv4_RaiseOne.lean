import Poincare4DModern.Outer.BKKPR20_Step1_Close6_Lv3c_CleanNudge
import Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade02A_BirthAdapted5D
import Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade02B_HeightShift5D
import Poincare4DModern.Outer.WallTrappedSelfIndex5D
import Batteries.Tactic.OpenPrivate

/-!
# Close6 Lv4 — moving one clean surviving index-three point to an exact height

After the clean nudge of Lv3c, the local ascending circle of the survivor `x` reaches the level
`b` through regular points.  Reflecting (`G = -f`, field `-X'`, chart index `3 ↦ 2`), this is
exactly the attaching-circle escape hypothesis of the invariant tube builder
`w2_swarm_exists_invariant_tube_bump_5d`, and the height shift
`w2_swarm_simultaneous_height_shift_5d` moves `x` to any prescribed height `c ∈ (f x, b)`.

`close6Lv_raise_one` returns `(f', X')` with the same critical points, `f' x = c`, the germ of
`f'` at `x` equal to `f + (c - f x)`, unchanged germs at every other critical point, `f' = f`
off a compact tube inside `{f x - 1 ≤ f ≤ b}`, and `X'` gradient-like for `f'` with the spread
bound of Lv3c.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function MeasureTheory
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold

open private isCriticalPt_and_isMorse_affine_5d from Poincare4DModern.Outer.WallTrappedSelfIndex5D

section Close6LvRaise

variable {M : Type*} [MetricSpace M] [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]

/-- Reversed-time trajectories of a complete flow are integral curves of the negated field. -/
lemma close6Lv_neg_flow_curve {Y : SmoothVectorField 5 M} {Φ : ℝ → M → M}
    (hΦcurve : ∀ p, Y.IsIntegralCurve (fun t => Φ t p) Set.univ) (p : M) :
    Y.neg.IsIntegralCurve (fun t => Φ (-t) p) Set.univ := by
  refine ⟨?_, fun t _ e he hs => ?_⟩
  · exact (continuousOn_univ.mp (hΦcurve p).1).comp continuous_neg |>.continuousOn
  · have h1 := (hΦcurve p).2 (-t) (Set.mem_univ _) e he hs
    have h2 := h1.scomp t (hasDerivAt_neg t)
    have hc : chartVec e Y.neg.toFun (e (Φ (-t) p)) = -chartVec e Y.toFun (e (Φ (-t) p)) := by
      show (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e (e.symm (e (Φ (-t) p)))
          (Y.neg.toFun (e.symm (e (Φ (-t) p)))) : Euc 5) =
        -(mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e (e.symm (e (Φ (-t) p)))
          (Y.toFun (e.symm (e (Φ (-t) p)))) : Euc 5)
      change (mfderiv (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) e (e.symm (e (Φ (-t) p)))
          ((-1 : ℝ) • Y.toFun (e.symm (e (Φ (-t) p)))) : Euc 5) = _
      rw [map_smul, neg_one_smul]
    rw [hc]
    convert h2 using 1
    · rfl
    · rw [neg_one_smul]

/-- **Raise one clean survivor to an exact height.** -/
theorem close6Lv_raise_one
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ f) (hMorse : IsMorse 5 f)
    (X : SmoothVectorField 5 M)
    (hXnn : ∀ p, 0 ≤ X.lieDeriv f p)
    (hXpos : ∀ p, 0 < X.lieDeriv f p ↔ ¬ IsCriticalPt 5 f p)
    (r_sm : M → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ R)
    {x : M} {φ : OpenPartialHomeomorph M (Euc 5)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ M) (hx0 : φ x = 0) (hxs : x ∈ φ.source)
    {r : ℝ} (hr : 0 < r) (hcb : Metric.closedBall (0 : Euc 5) r ⊆ φ.target)
    (hF : ∀ y ∈ Metric.closedBall (0 : Euc 5) r, f (φ.symm y) = f x + morseQuad 3 5 y)
    (hXm : ∀ y ∈ Metric.closedBall (0 : Euc 5) r, chartVec φ X.toFun y = morseGrad2 3 y)
    (hφr : ∀ y ∈ Metric.closedBall (0 : Euc 5) r, |r_sm (φ.symm y) - r_sm x| ≤ 1)
    {b c : ℝ} (hb : f x + r ^ 2 / 8 < b) (hxc : f x < c) (hcb' : c < b)
    (hKT : IsCompact (close6LvTrap f r_sm x b R))
    (hcritfin : {p | p ∈ close6LvTrap f r_sm x b R ∧ IsCriticalPt 5 f p}.Finite)
    (hobst : ∀ z, z ∈ close6LvTrap f r_sm x b R → IsCriticalPt 5 f z → f x < f z →
      ∃ o : Close6LvObstacle X, o.z = z) :
    ∃ (f' : M → ℝ) (X' : SmoothVectorField 5 M) (T : Set M),
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ f' ∧ IsMorse 5 f' ∧
      (∀ p, IsCriticalPt 5 f' p ↔ IsCriticalPt 5 f p) ∧
      f' x = c ∧ (f' =ᶠ[𝓝 x] fun z => f z + (c - f x)) ∧
      (∀ z, IsCriticalPt 5 f z → z ≠ x → f' =ᶠ[𝓝 z] f) ∧
      IsCompact T ∧ T ⊆ {p | f x - r ^ 2 / 512 ≤ f p ∧ f p ≤ b} ∧ (∀ p ∉ T, f' p = f p) ∧
      (∀ p, 0 ≤ X'.lieDeriv f' p) ∧ (∀ p, 0 < X'.lieDeriv f' p ↔ ¬ IsCriticalPt 5 f' p) ∧
      (∀ y ∈ Metric.closedBall (0 : Euc 5) (r / 8), chartVec φ X'.toFun y = morseGrad2 3 y) ∧
      (∀ p ∉ φ.symm '' Metric.closedBall (0 : Euc 5) (3 * r / 4), X'.toFun p = X.toFun p) ∧
      (∀ p, f x + r ^ 2 / 32 ≤ f p → X'.toFun p = X.toFun p) ∧
      (∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X' γ a b →
        |r_sm (γ b) - r_sm (γ a)| ≤ 2 + 2 * R) := by
  classical
  obtain ⟨X', η₀, hη₀, hη₀s, hX'in, hX'out, habove, hX'nn, hX'pos, hX'spread, hclean⟩ :=
    close6Lv_exists_clean_nudge hf X hXnn hXpos r_sm hR hspread hφ hx0 hxs hr hcb hF hXm hφr hb
      hKT hcritfin hobst
  have hKch : IsCompact (φ.symm '' Metric.closedBall (0 : Euc 5) r) :=
    (isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono hcb)
  -- a complete cutoff flow of the nudged field
  obtain ⟨Y', W', _, Φ', hW'o, hKW', _, _, _, hY'X', _, ⟨η', _, hη'I, hY'η⟩, hΦ'0, hΦ'add, hΦ'sm,
      hΦ'curve⟩ := exists_w2_compact_cutoff_flow_5d X' (hKT.union hKch) isOpen_univ (Set.subset_univ _)
  have hcl := hclean Y' W' Φ' hW'o hY'X' hKW' hΦ'0 hΦ'add hΦ'curve
  -- reflected height, field and flow
  set G : M → ℝ := fun z => -1 * f z + 0 with hGdef
  have hGneg : G = fun z => -(f z) := by funext z; simp [hGdef]
  have haff := isCriticalPt_and_isMorse_affine_5d hf (a := -1) (b := 0) (by norm_num)
  have hGsm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ G :=
    (contMDiff_const.mul hf).add contMDiff_const
  have hGcrit : ∀ p, IsCriticalPt 5 G p ↔ IsCriticalPt 5 f p := haff.1
  have hGmorse : IsMorse 5 G := haff.2 hMorse
  have hlieG : ∀ p, X'.neg.lieDeriv G p = X'.lieDeriv f p := fun p => by
    rw [hGneg]; exact neg_vf_lieDeriv_neg X' hf p
  have hXn_nn : ∀ p, 0 ≤ X'.neg.lieDeriv G p := fun p => by rw [hlieG]; exact hX'nn p
  have hXn_pos : ∀ p, 0 < X'.neg.lieDeriv G p ↔ ¬ IsCriticalPt 5 G p := fun p => by
    rw [hlieG, hGcrit]; exact hX'pos p
  let Φn : ℝ → M → M := fun t p => Φ' (-t) p
  have hΦn0 : ∀ p, Φn 0 p = p := fun p => by simp [Φn, hΦ'0]
  have hΦnadd : ∀ s t p, Φn s (Φn t p) = Φn (s + t) p := fun s t p => by
    simp only [Φn]; rw [hΦ'add]; ring_nf
  have hΦnsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc 5))) (𝓘(ℝ, Euc 5)) ∞ (Function.uncurry Φn) :=
    hΦ'sm.comp ((contMDiff_fst.neg).prodMk contMDiff_snd)
  have hΦncurve : ∀ p, Y'.neg.IsIntegralCurve (fun t => Φn t p) Set.univ := fun p =>
    close6Lv_neg_flow_curve hΦ'curve p
  have hY'nn : ∀ p, 0 ≤ Y'.lieDeriv f p := fun p => by
    unfold SmoothVectorField.lieDeriv
    rw [hY'η p, map_smul, smul_eq_mul]
    exact mul_nonneg (hη'I p).1 (hX'nn p)
  have hmono' : ∀ p, Monotone (fun t => f (Φ' t p)) := fun p =>
    monotone_of_deriv_nonneg
      (fun t => ((hΦ'curve p).hasDerivAt_comp isOpen_univ hf (Set.mem_univ t)).differentiableAt)
      (fun t => by
        rw [((hΦ'curve p).hasDerivAt_comp isOpen_univ hf (Set.mem_univ t)).deriv]; exact hY'nn _)
  have hmonoG : ∀ p, Monotone (fun t => G (Φn t p)) := fun p s t hst => by
    simp only [hGdef, Φn]
    have := hmono' p (neg_le_neg hst)
    simp only at this
    linarith
  -- the reflected adapted chart
  have hr8 : (0 : ℝ) < r / 8 := by linarith
  have hcb8 : Metric.closedBall (0 : Euc 5) (r / 8) ⊆ φ.target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hcb
  have hF8 : ∀ y ∈ Metric.closedBall (0 : Euc 5) (r / 8), f (φ.symm y) = f x + morseQuad 3 5 y :=
    fun y hy => hF y (Metric.closedBall_subset_closedBall (by linarith) hy)
  obtain ⟨φ₂, hφ₂, hxs₂, hx0₂, hcb₂, _, hφ₂F, hφ₂X, hφ₂circ⟩ :=
    w2_swarm_reverse_morseGrad2_3_to_2_5d (F_rev := f) (X_rev := X') (c₀ := 0) hr8 hφ hxs hx0
      hcb8 hF8 hX'in
  have hφ₂G : ∀ z ∈ Metric.closedBall (0 : Euc 5) (r / 8), G (φ₂.symm z) = G x + morseQuad 2 5 z :=
    fun z hz => by have := hφ₂F z hz; simp only [hGdef]; linarith
  have hxcrit : IsCriticalPt 5 f x := by
    by_contra hnc
    have h1 := (hX'pos x).mpr hnc
    have h0 : X'.lieDeriv f x = 0 := by
      have hx' : φ.symm 0 = x := by rw [← hx0, φ.left_inv hxs]
      have h0t : (0 : Euc 5) ∈ φ.target := hcb8 (Metric.mem_closedBall_self hr8.le)
      rw [← hx', X'.lieDeriv_chart hf hφ h0t, hX'in 0 (Metric.mem_closedBall_self hr8.le)]
      have : morseGrad2 3 (0 : Euc 5) = 0 := by ext i; simp [morseGrad2, morseGradVec]
      rw [this, map_zero]
    linarith
  have hqG : IsCriticalPt 5 G x := (hGcrit x).mpr hxcrit
  -- the regular corridor
  set Ω : Set M := W' ∩ {p | ¬ IsCriticalPt 5 f p} with hΩdef
  have hΩo : IsOpen Ω := hW'o.inter (isClosed_criticalPoints (hf.of_le (by norm_num))).isOpen_compl
  have hΩeq : ∀ p ∈ Ω, Y'.neg.toFun p = X'.neg.toFun p := fun p hp => by
    unfold SmoothVectorField.neg SmoothVectorField.smul
    simp only
    rw [hY'X' p hp.1]
  have hΩpos : ∀ p ∈ Ω, 0 < X'.neg.lieDeriv G p := fun p hp => by
    rw [hlieG]; exact (hX'pos p).mpr hp.2
  -- window parameters
  set a : ℝ := -1 * ((c + b) / 2) + 0 with hadef
  have ha_ext : -1 * b + 0 < a := by rw [hadef]; linarith
  have hη_small : 4 * η₀ < (r / 8) ^ 2 / 4 := hη₀s
  have hGx : G x = -1 * f x + 0 := rfl
  have hr2 : 0 < r ^ 2 := by positivity
  have hη₀le : η₀ < r ^ 2 / 1024 := by nlinarith
  have ha_lo : a < G x - 2 * η₀ := by rw [hadef, hGx]; nlinarith
  have hS_down : ∀ θ : ℝ, ∃ T < 0,
      G (Φn T (φ₂.symm (mkEuc5 (Real.sqrt η₀ * Real.cos θ) (Real.sqrt η₀ * Real.sin θ) 0 0 0))) =
        -1 * b + 0 ∧
      ∀ t ∈ Set.Icc T 0,
        Φn t (φ₂.symm (mkEuc5 (Real.sqrt η₀ * Real.cos θ) (Real.sqrt η₀ * Real.sin θ) 0 0 0)) ∈ Ω := by
    intro θ
    obtain ⟨T₀, hT₀, hfb, hseg⟩ := hcl θ
    refine ⟨-T₀, by linarith, ?_, fun t ht => ?_⟩
    · simp only [Φn, neg_neg, hφ₂circ, hGdef]; rw [hfb]
    · simp only [Φn, hφ₂circ]
      exact hseg (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨Tt, ρ, hTcpt, hxT, _, hTband, hTcrit, hρsm, hρI, hρvan, hρone, hρinv⟩ :=
    w2_swarm_exists_invariant_tube_bump_5d hGsm hXn_nn hXn_pos hqG hφ₂ hxs₂ hx0₂ hr8 hcb₂ hφ₂G hφ₂X
      ha_ext hη₀ hη_small ha_lo (Y := Y'.neg) (Φ := Φn) hΦn0 hΦnadd hΦnsm hΦncurve hmonoG hΩo hΩeq
      hΩpos hS_down
  -- the height shift
  have hfp : G x ∈ Set.Ioo a (G x + η₀) := ⟨by linarith, by linarith⟩
  have hcwin : -1 * c + 0 ∈ Set.Ioo a (G x + η₀) := ⟨by rw [hadef]; linarith, by rw [hGx]; linarith⟩
  obtain ⟨g, hgsm, hgmorse, hgout, hgx, hgev, hgcrit, hgother, hgnn, hgpos, _⟩ :=
    w2_swarm_simultaneous_height_shift_5d (ι := Unit) hGsm hGmorse X'.neg hXn_nn hXn_pos
      (fun _ => x) (fun _ => hqG) (fun _ => a) (fun _ => G x + η₀) (fun _ => -1 * c + 0)
      (fun _ => hfp) (fun _ => hcwin) (fun _ => Tt) (fun _ => hTcpt) (fun _ => hxT)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) (locallyFinite_of_finite _)
      (fun _ => hTcrit) (fun _ => ρ) (fun _ => hρsm) (fun _ => hρI) (fun _ => hρvan)
      (fun _ => hρone) (fun _ w hw hwin => hρinv w hw hwin)
  -- back to the original orientation
  have haff' := isCriticalPt_and_isMorse_affine_5d hgsm (a := -1) (b := 0) (by norm_num)
  set f' : M → ℝ := fun z => -1 * g z + 0 with hf'def
  have hf'sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ f' := (contMDiff_const.mul hgsm).add contMDiff_const
  have hf'crit : ∀ p, IsCriticalPt 5 f' p ↔ IsCriticalPt 5 f p := fun p => by
    rw [haff'.1 p, hgcrit p, hGcrit p]
  have hf'neg : f' = fun z => -(g z) := by funext z; simp [hf'def]
  have hlief' : ∀ p, X'.lieDeriv f' p = X'.neg.lieDeriv g p := fun p => by
    have := neg_vf_lieDeriv_neg X'.neg hgsm p
    rw [hf'neg, ← this]
    unfold SmoothVectorField.lieDeriv SmoothVectorField.neg SmoothVectorField.smul
    simp only [neg_one_smul, neg_neg]
  refine ⟨f', X', Tt, hf'sm, haff'.2 hgmorse, hf'crit, ?_, ?_, ?_, hTcpt, ?_, ?_, ?_, ?_, hX'in,
    hX'out, habove, hX'spread⟩
  · simp only [hf'def, hgx ()]; ring
  · filter_upwards [hgev ()] with z hz
    simp only [hf'def, hz, hGdef]; ring
  · intro z hz hzx
    filter_upwards [hgother z ((hGcrit z).mpr hz) (fun _ => hzx)] with w hw
    simp only [hf'def, hw, hGdef]; ring
  · intro p hp
    have := hTband hp
    simp only [hGdef, Set.mem_ofPred_eq] at this ⊢
    constructor <;> nlinarith [this.1, this.2]
  · intro p hp
    simp only [hf'def, hgout p (fun _ => hp), hGdef]; ring
  · intro p; rw [hlief']; exact hgnn p
  · intro p; rw [hlief', hgpos p, ← haff'.1 p]
end Close6LvRaise

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.close6Lv_raise_one
