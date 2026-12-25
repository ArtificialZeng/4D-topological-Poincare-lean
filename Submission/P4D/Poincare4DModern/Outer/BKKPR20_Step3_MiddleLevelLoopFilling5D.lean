import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_ActiveEndToEndBridge5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_SlabConnectivityAndPasting5D
import Mathlib.Topology.MetricSpace.HausdorffDimension

set_option maxSynthPendingDepth 3

noncomputable section


/-! Proper rescaling and controlled fillings for the regular middle level. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators NNReal

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContinuousMap Manifold ContDiff

private def controlGridInterpolation (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  let n := ⌊x⌋₊
  a n + (x - n) * (a (n + 1) - a n)

private theorem controlGridInterpolation_eq (a : ℕ → ℝ) {x : ℝ} {n : ℕ}
    (hx : (n : ℝ) ≤ x) (hx' : x ≤ (n : ℝ) + 1) :
    controlGridInterpolation a x = a n + (x - n) * (a (n + 1) - a n) := by
  have hx0 : 0 ≤ x := (Nat.cast_nonneg n).trans hx
  by_cases h : x < (n : ℝ) + 1
  · have hn : ⌊x⌋₊ = n := Nat.floor_eq_iff (by positivity : 0 ≤ x) |>.2 ⟨hx, h⟩
    simp [controlGridInterpolation, hn]
  · have he : x = ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [he, controlGridInterpolation, Nat.floor_natCast]
    push_cast
    ring

private theorem controlGridInterpolation_bounds {a : ℕ → ℝ} (ha : Monotone a)
    {x : ℝ} {n : ℕ} (hx : (n : ℝ) ≤ x) (hx' : x ≤ (n : ℝ) + 1) :
    a n ≤ controlGridInterpolation a x ∧ controlGridInterpolation a x ≤ a (n + 1) := by
  rw [controlGridInterpolation_eq a hx hx']
  have hd := sub_nonneg.mpr (ha (Nat.le_succ n))
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hx) hd)
  · have hm := mul_le_mul_of_nonneg_right (show x - n ≤ 1 by linarith) hd
    linarith

private theorem continuous_controlGridInterpolation (a : ℕ → ℝ) :
    Continuous (fun x : HalfLine => controlGridInterpolation a x.1) := by
  let I : ℕ → Set HalfLine := fun n => Subtype.val ⁻¹' Icc (n : ℝ) ((n : ℝ) + 1)
  have hf : LocallyFinite I := by
    intro x
    let U : Set HalfLine := {y | y.1 < x.1 + 1}
    refine ⟨U, (isOpen_lt continuous_subtype_val continuous_const).mem_nhds
      (show x ∈ U from lt_add_one x.1), ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (x.1 + 1)
    apply (finite_lt_nat N).subset
    rintro n ⟨y, hy, hy'⟩
    exact_mod_cast hy.1.trans_lt (hy'.trans hN)
  have hcov : ⋃ n, I n = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨⌊x.1⌋₊, Nat.floor_le x.2, (Nat.lt_floor_add_one x.1).le⟩
  apply hf.continuous hcov (fun _ => isClosed_Icc.preimage continuous_subtype_val)
  intro n
  have hc : Continuous (fun x : HalfLine => a n + (x.1 - n) * (a (n + 1) - a n)) := by
    fun_prop
  refine hc.continuousOn.congr ?_
  intro x hx
  exact controlGridInterpolation_eq a hx.1 hx.2

private theorem strictMono_controlGridInterpolation {a : ℕ → ℝ} (ha : StrictMono a) :
    StrictMono (fun x : HalfLine => controlGridInterpolation a x.1) := by
  intro x y hxy
  let n := ⌊x.1⌋₊
  let m := ⌊y.1⌋₊
  have hx := Nat.floor_le x.2
  have hy := Nat.floor_le y.2
  have hx' := Nat.lt_floor_add_one x.1
  have hy' := Nat.lt_floor_add_one y.1
  have hxy' : x.1 < y.1 := hxy
  have hnm : n ≤ m := Nat.floor_mono hxy'.le
  change controlGridInterpolation a x.1 < controlGridInterpolation a y.1
  rcases hnm.eq_or_lt with he | hl
  · change n = m at he
    rw [controlGridInterpolation_eq a hx hx'.le, controlGridInterpolation_eq a hy hy'.le]
    change a n + (x.1 - n) * (a (n + 1) - a n) <
      a m + (y.1 - m) * (a (m + 1) - a m)
    rw [← he]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (sub_lt_sub_right hxy' _)
      (sub_pos.mpr (ha (Nat.lt_succ_self n)))) _
  · calc
      controlGridInterpolation a x.1 < a (n + 1) := by
        rw [controlGridInterpolation_eq a hx hx'.le]
        have h := mul_lt_mul_of_pos_right (show x.1 - n < 1 by
          change x.1 < (n : ℝ) + 1 at hx'
          linarith) (sub_pos.mpr (ha (Nat.lt_succ_self n)))
        change a n + (x.1 - n) * (a (n + 1) - a n) < a (n + 1)
        linarith
      _ ≤ a m := ha.monotone hl
      _ ≤ controlGridInterpolation a y.1 :=
        (controlGridInterpolation_bounds ha.monotone hy hy'.le).1

/-- Interpolating a two-step control grid slows every input interval of length at most
`C` to less than either endpoint's prescribed radius. -/
theorem exists_proper_controlRescaling_of_const_bound (C : ℝ) (hC : 0 < C)
    (ρ : ControlRadius) :
    ∃ σ : HalfLine → HalfLine,
      Continuous σ ∧ StrictMono σ ∧ Tendsto σ (cocompact HalfLine) (cocompact HalfLine) ∧
      Tendsto (fun t : ℝ => (σ ⟨max 0 t, le_max_left _ _⟩).1) atTop atTop ∧
      ∀ s t : HalfLine, |s.1 - t.1| ≤ C →
        dist (σ s) (σ t) < min (ρ (σ s)) (ρ (σ t)) := by
  obtain ⟨a, ha0, ha, haTop, haGap⟩ := exists_control_grid ρ 2 (by omega)
  let scale : HalfLine → HalfLine := fun x => ⟨x.1 / C, div_nonneg x.2 hC.le⟩
  have hscale : Continuous scale :=
    (continuous_subtype_val.div_const C).subtype_mk _
  let σ : HalfLine → HalfLine := fun x =>
    ⟨controlGridInterpolation a (scale x).1, by
      let y := scale x
      have h := (controlGridInterpolation_bounds ha.monotone (Nat.floor_le y.2)
        (Nat.lt_floor_add_one y.1).le).1
      exact (show 0 ≤ a ⌊y.1⌋₊ from ha0.ge.trans (ha.monotone (Nat.zero_le _))).trans h⟩
  have hs : StrictMono σ := fun _ _ hxy =>
    strictMono_controlGridInterpolation ha (show scale _ < scale _ from
      (div_lt_div_iff_of_pos_right hC).mpr hxy)
  have hnode (n : ℕ) : (σ ⟨(n : ℝ) * C, mul_nonneg (Nat.cast_nonneg _) hC.le⟩).1 = a n := by
    change controlGridInterpolation a ((n : ℝ) * C / C) = a n
    rw [mul_div_cancel_right₀ _ hC.ne', controlGridInterpolation_eq a le_rfl (le_add_of_nonneg_right zero_le_one)]
    ring
  have htop : Tendsto σ atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.1 haTop b.1).exists
    let q : HalfLine := ⟨(n : ℝ) * C, mul_nonneg (Nat.cast_nonneg _) hC.le⟩
    refine (eventually_ge_atTop q).mono fun x hx => le_trans ?_ (hs.monotone hx)
    change b.1 ≤ (σ q).1
    rwa [hnode]
  refine ⟨σ, ((continuous_controlGridInterpolation a).comp hscale).subtype_mk _, hs, ?_, ?_, ?_⟩
  · apply (hasBasis_cocompact.tendsto_right_iff).2
    intro K hK
    obtain ⟨b, hb⟩ := (hK.image continuous_subtype_val).bddAbove
    have he := Filter.tendsto_atTop.1 htop (⟨max 0 (b + 1), le_max_left _ _⟩ : HalfLine)
    have hf' : cocompact HalfLine ≤ atTop := by
      suffices Tendsto (id : HalfLine → HalfLine) (cocompact HalfLine) atTop by
        simpa [Filter.Tendsto] using this
      apply Filter.tendsto_atTop.2
      intro x
      have hc : IsCompact (Icc (⟨0, le_rfl⟩ : HalfLine) x) := by
        apply Topology.IsInducing.subtypeVal'.isCompact_iff.mpr
        have he : (Subtype.val : HalfLine → ℝ) '' Icc (⟨0, le_rfl⟩ : HalfLine) x = Icc 0 x.1 := by
          ext y
          constructor
          · rintro ⟨z, hz, rfl⟩
            exact hz
          · intro hy
            exact ⟨⟨y, hy.1⟩, hy, rfl⟩
        exact he.symm ▸ isCompact_Icc
      exact mem_cocompact.mpr ⟨_, hc, fun y hy => le_of_not_ge
        (fun h => hy ⟨y.2, h⟩)⟩
    filter_upwards [hf' he] with x hx hxK
    have h₁ := hb (mem_image_of_mem Subtype.val hxK)
    have h₂ := (le_max_right 0 (b + 1)).trans (show max 0 (b + 1) ≤ (σ x).1 from hx)
    linarith
  · apply Filter.tendsto_atTop.2
    intro b
    obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.1 haTop b).exists
    let q : HalfLine := ⟨(n : ℝ) * C, mul_nonneg (Nat.cast_nonneg _) hC.le⟩
    refine (eventually_ge_atTop q.1).mono fun x hx => ?_
    have hq : q ≤ (⟨max 0 x, le_max_left _ _⟩ : HalfLine) := hx.trans (le_max_right 0 x)
    exact le_trans (show b ≤ (σ q).1 by rwa [hnode]) (hs.monotone hq)
  · have hordered (s t : HalfLine) (hst : s ≤ t) (hd : |s.1 - t.1| ≤ C) :
        dist (σ s) (σ t) < min (ρ (σ s)) (ρ (σ t)) := by
      let n := ⌊(scale s).1⌋₊
      have hn : (n : ℝ) ≤ (scale s).1 := Nat.floor_le (scale s).2
      have hn' : (scale s).1 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      have hts : (scale t).1 ≤ (scale s).1 + 1 := by
        change t.1 / C ≤ s.1 / C + 1
        have h := (abs_le.mp hd).1
        have ht : t.1 ≤ s.1 + C := by linarith
        simpa only [add_div, div_self hC.ne'] using
          (div_le_div_iff_of_pos_right hC).2 ht
      have hleft : (⟨(n : ℝ) * C, mul_nonneg (Nat.cast_nonneg _) hC.le⟩ : HalfLine) ≤ s :=
        (le_div_iff₀ hC).mp hn
      have hright : t ≤ (⟨((n + 2 : ℕ) : ℝ) * C, mul_nonneg (Nat.cast_nonneg _) hC.le⟩ : HalfLine) := by
        apply (div_le_iff₀ hC).mp
        push_cast
        linarith
      have hlow : a n ≤ (σ s).1 := by
        simpa only [hnode] using (show (σ _).1 ≤ (σ s).1 from hs.monotone hleft)
      have hupp : (σ t).1 ≤ a (n + 2) := by
        simpa only [hnode] using (show (σ t).1 ≤ (σ _).1 from hs.monotone hright)
      have hm : (σ s).1 ≤ (σ t).1 := hs.monotone hst
      have hdist : dist (σ s) (σ t) ≤ a (n + 2) - a n := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hm)]
        linarith
      exact lt_min (hdist.trans_lt (haGap n _ hlow (hm.trans hupp)))
        (hdist.trans_lt (haGap n _ (hlow.trans hm) hupp))
    intro s t hd
    rcases le_total s t with h | h
    · exact hordered s t h hd
    · rw [dist_comm, min_comm]
      exact hordered t s h (by simpa only [abs_sub_comm t.1 s.1] using hd)

/-- The two Step 3 chain radii and the collar radius can be imposed simultaneously
on every pair whose base radii differ by at most `C`. -/
theorem exists_proper_controlRescaling_for_step3 {M : Type*} [TopologicalSpace M]
    (r_base : M → HalfLine) (hr : Continuous r_base)
    (hp : Tendsto r_base (cocompact M) (cocompact HalfLine))
    (C : ℝ) (hC : 0 < C) (δ_det : ControlRadius) :
    ∃ r : M → HalfLine,
      (∃ σ : HalfLine → HalfLine, StrictMono σ ∧ r = σ ∘ r_base) ∧
      Continuous r ∧ Tendsto r (cocompact M) (cocompact HalfLine) ∧
      ∀ x y : M, |(r_base x).1 - (r_base y).1| ≤ C →
        (dist (r x) (r y) <
          min (chainControlRadius δ_det 4 (by omega) (r x))
            (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r x))) ∧
        dist (r x) (r y) < step3CollarRadius δ_det (r x) := by
  let d₁ := chainControlRadius δ_det 4 (by omega)
  let d₂ := chainControlRadius (step3CollarRadius δ_det) 4 (by omega)
  let d := step3CollarRadius δ_det
  let ρ : ControlRadius :=
    ⟨fun x => min (min (d₁ x) (d₂ x)) (d x),
      (d₁.continuous_toFun.min d₂.continuous_toFun).min d.continuous_toFun,
      fun x => lt_min (lt_min (d₁.pos x) (d₂.pos x)) (d.pos x)⟩
  obtain ⟨σ, hσ, hs, hpσ, -, hb⟩ := exists_proper_controlRescaling_of_const_bound C hC ρ
  refine ⟨σ ∘ r_base, ⟨σ, hs, rfl⟩, hσ.comp hr, hpσ.comp hp, fun x y h => ?_⟩
  have hh := (hb (r_base x) (r_base y) h).trans_le (min_le_left _ _)
  exact ⟨hh.trans_le (min_le_left _ _), hh.trans_le (min_le_right _ _)⟩

private theorem exists_approximation_small_dim {X E : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : X → E) (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → E, Continuous g ∧ (∀ x, ‖g x - f x‖ < ε) ∧
      dimH (range g) ≤ dimH (univ : Set X) := by
  classical
  obtain ⟨d, hd, hclose⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hf)
    (ε / 2) (by positivity)
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => ball x d) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self hd⟩)
  let w (i x : X) : ℝ := max 0 (d - dist x i)
  let V (x : X) : ℝ × E := ∑ i ∈ S, (w i x, w i x • f i)
  have hw (i : X) : LipschitzWith 1 (w i) :=
    LipschitzWith.const_max (LipschitzWith.mk_one (fun x y => by
      simp only [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm (dist y i)]
      exact abs_dist_sub_le x y i)) 0
  have hV : ∃ K : ℝ≥0, LipschitzWith K V := by
    have hterm (i : X) : ∃ K : ℝ≥0, LipschitzWith K (fun x => (w i x, w i x • f i)) := by
      let T := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f i)
      refine ⟨max 1 (‖T‖₊ * 1), (hw i).prodMk ?_⟩
      exact T.lipschitzWith.comp (hw i)
    choose K hK using hterm
    refine ⟨∑ i ∈ S, K i, lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_⟩
    simp only [V, dist_eq_norm, ← Finset.sum_sub_distrib, NNReal.coe_sum, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      by simpa only [dist_eq_norm] using (hK i).dist_le_mul x y)
  have hw0 (i x : X) : 0 ≤ w i x := le_max_left _ _
  have hv (x : X) : 0 < (V x).1 := by
    change 0 < (∑ i ∈ S, (w i x, w i x • f i)).1
    rw [Prod.fst_sum]
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (hS (mem_univ x))
    exact Finset.sum_pos' (fun j _ => hw0 j x)
      ⟨i, hi, (sub_pos.mpr (mem_ball.mp hx)).trans_le (le_max_right _ _)⟩
  let normalize : ℝ × E → E := fun p => p.1⁻¹ • p.2
  let g : X → E := normalize ∘ V
  obtain ⟨K, hK⟩ := hV
  have hg : Continuous g := (hK.continuous.fst.inv₀ (fun x => (hv x).ne')).smul hK.continuous.snd
  refine ⟨g, hg, fun x => ?_, ?_⟩
  · let a := (V x).1
    have ha : 0 < a := hv x
    have hsum : (∑ i ∈ S, w i x) = a := by simp [a, V, Prod.fst_sum]
    have he : g x - f x = a⁻¹ • ∑ i ∈ S, w i x • (f i - f x) := by
      simp only [g, normalize, Function.comp_apply, V, Prod.snd_sum, smul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_smul]
      rw [hsum, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    have hb (i : X) : ‖w i x • (f i - f x)‖ ≤ w i x * (ε / 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 i x)]
      by_cases h : dist x i < d
      · exact mul_le_mul_of_nonneg_left ((show ‖f i - f x‖ < ε / 2 from
          by simpa only [dist_eq_norm] using hclose (by rwa [dist_comm] : dist i x < d)).le) (hw0 i x)
      · simp [w, max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]
    have hsum_le : ‖∑ i ∈ S, w i x • (f i - f x)‖ ≤ a * (ε / 2) := by
      refine (norm_sum_le _ _).trans ?_
      rw [← hsum, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => hb i
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
    calc
      a⁻¹ * ‖∑ i ∈ S, w i x • (f i - f x)‖ ≤ a⁻¹ * (a * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr ha.le)
      _ = ε / 2 := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
      _ < ε := by linarith
  · have hdif : DifferentiableOn ℝ normalize (range V) := by
      rintro _ ⟨x, rfl⟩
      exact ((differentiableAt_fst.inv (hv x).ne').smul differentiableAt_snd).differentiableWithinAt
    rw [show range g = normalize '' range V from range_comp _ _]
    exact hdif.dimH_image_le.trans (hK.dimH_range_le)

private theorem exists_radial_normal_push {X : Type*} [MetricSpace X] [CompactSpace X]
    {n : ℕ} (hdim : dimH (univ : Set X) < n)
    (f : X → Euc n) (hf : Continuous f)
    {R : ℝ} (hR : 1 ≤ R) :
    ∃ g : X → Euc n, Continuous g ∧
      (∀ x, R ≤ ‖g x‖) ∧ (∀ x, R ≤ ‖f x‖ → g x = f x) ∧
      (∀ x, ‖g x‖ = max R ‖f x‖) := by
  obtain ⟨a, ha, hclose, hdim_a⟩ := exists_approximation_small_dim f hf (by norm_num : (0 : ℝ) < 1 / 8)
  have hdense : Dense (range a)ᶜ := by
    apply dense_compl_of_dimH_lt_finrank
    rw [finrank_euclideanSpace_fin]
    exact hdim_a.trans_lt hdim
  obtain ⟨v, hv, hva⟩ := hdense.inter_open_nonempty (ball (0 : Euc n) (1 / 8))
    isOpen_ball ⟨0, mem_ball_self (by norm_num)⟩
  have hv' : ‖v‖ < 1 / 8 := mem_ball_zero_iff.mp hv
  let w (x : X) := max (0 : ℝ) (min 1 (2 - 4 * ‖f x‖))
  let p (x : X) := f x + w x • (a x - v - f x)
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hp : Continuous p := hf.add (hw.smul ((ha.sub continuous_const).sub hf))
  have hw₀ (x : X) : 0 ≤ w x := le_max_left _ _
  have hw₁ (x : X) : w x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hp_fixed (x : X) (hx : (1 / 2 : ℝ) ≤ ‖f x‖) : p x = f x := by
    have hwz : w x = 0 := max_eq_left (le_trans (min_le_right _ _) (by linarith))
    simp [p, hwz]
  have hp_small (x : X) : ‖p x - f x‖ < 1 / 4 := by
    have hh : ‖a x - v - f x‖ < 1 / 4 := by
      rw [sub_right_comm]
      have h := norm_sub_le (a x - f x) v
      linarith [hclose x]
    change ‖f x + w x • (a x - v - f x) - f x‖ < _
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw₀ x)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw₁ x)).trans_lt hh
  have hp_ne (x : X) : p x ≠ 0 := by
    by_cases hx : ‖f x‖ ≤ 1 / 4
    · have hwo : w x = 1 := by dsimp [w]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      have he : p x = a x - v := by simp [p, hwo, sub_eq_add_neg]
      rw [he, sub_ne_zero]
      exact fun h => hva ⟨x, h⟩
    · intro hz
      have h := hp_small x
      rw [hz, zero_sub, norm_neg] at h
      exact hx h.le
  let g (x : X) := max 1 (R / ‖p x‖) • p x
  have hg : Continuous g :=
    (continuous_const.max (continuous_const.div hp.norm (fun x => norm_ne_zero_iff.mpr (hp_ne x)))).smul hp
  have hn (x : X) : ‖g x‖ = max R ‖p x‖ := by
    have hpos : 0 < ‖p x‖ := norm_pos_iff.mpr (hp_ne x)
    dsimp [g]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (le_max_left _ _)),
      max_mul_of_nonneg _ _ hpos.le, one_mul, div_mul_cancel₀ _ hpos.ne', max_comm]
  refine ⟨g, hg, fun x => hn x ▸ le_max_left _ _, ?_, ?_⟩
  · intro x hx
    have hfix := hp_fixed x (by linarith)
    have hpos : 0 < ‖p x‖ := norm_pos_iff.mpr (hp_ne x)
    dsimp [g]
    rw [max_eq_left ((div_le_one hpos).2 (hfix.symm ▸ hx)), one_smul, hfix]
  · intro x
    rw [hn]
    by_cases h : (1 / 2 : ℝ) ≤ ‖f x‖
    · rw [hp_fixed x h]
    · have hh := norm_le_norm_sub_add (p x) (f x)
      have hs := hp_small x
      rw [max_eq_left (by linarith : ‖p x‖ ≤ R), max_eq_left (by linarith : ‖f x‖ ≤ R)]

private theorem dimH_closedD2_le :
    dimH (univ : Set ClosedD2) ≤ 2 := by
  rw [← (isometry_subtype_coe : Isometry (Subtype.val : ClosedD2 → Euc 2)).dimH_image]
  exact (dimH_mono (subset_univ _)).trans_eq (by
    rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]; norm_num)

private theorem dimH_boundaryS1_le :
    dimH (univ : Set BoundaryS1) ≤ 1 := by
  let curve (t : ℝ) : Euc 2 := Real.cos t • EuclideanSpace.single 0 1 +
    Real.sin t • EuclideanSpace.single 1 1
  have he : range (Subtype.val : BoundaryS1 → Euc 2) ⊆ range curve := by
    rintro _ ⟨z, rfl⟩
    let w : ℂ := ⟨z.1 0, z.1 1⟩
    have hz : ‖z.1‖ ^ 2 = 1 := by rw [norm_eq_one_of_boundaryS1 z, one_pow]
    have hw : ‖w‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hz
      simp only [Real.norm_eq_abs, sq_abs] at hz
      have hh : w.re * w.re + w.im * w.im = 1 := by dsimp [w]; nlinarith
      rw [hh, Real.sqrt_one]
    have hw₀ : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; norm_num at hw
    refine ⟨Complex.arg w, ?_⟩
    have hcos := Complex.cos_arg hw₀
    have hsin := Complex.sin_arg w
    rw [hw, div_one] at hcos hsin
    ext i
    fin_cases i
    · simpa [curve, w] using hcos
    · simpa [curve, w] using hsin
  rw [← (isometry_subtype_coe : Isometry (Subtype.val : BoundaryS1 → Euc 2)).dimH_image,
    image_univ]
  refine (dimH_mono he).trans ?_
  rw [← Real.dimH_univ]
  have hd : Differentiable ℝ curve := by dsimp [curve]; fun_prop
  rw [Real.dimH_univ_eq_finrank]
  exact hd.dimH_range_le

private theorem push_off_tubes {X Y L ι : Type*} [MetricSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace L] [CompactSpace L]
    {n : ℕ} (hdim : dimH (univ : Set X) < n) {R : ℝ} (hR : 1 ≤ R) (hR₂ : R ≤ 2)
    (T : ι → (closedBall (0 : Euc n) 2 × L) → Y)
    (hT : ∀ j, Continuous (T j)) (hi : ∀ j, Injective (T j))
    (hdisj : Pairwise (Disjoint on fun j => range (T j)))
    (hlf : LocallyFinite (fun j => range (T j)))
    (hopen : ∀ j, IsOpen (T j '' {p | ‖p.1.1‖ < 2})) (f : C(X, Y)) :
    ∃ H : C(unitInterval × X, Y),
      (∀ x, H (0, x) = f x) ∧
      (∀ x j, H (1, x) ∉ T j '' {p | ‖p.1.1‖ < R}) ∧
      (∀ t x, (∀ j, f x ∉ T j '' {p | ‖p.1.1‖ < R}) → H (t, x) = f x) ∧
      (∀ t x, H (t, x) = f x ∨ ∃ j,
        f x ∈ T j '' {p | ‖p.1.1‖ ≤ R} ∧ H (t, x) ∈ T j '' {p | ‖p.1.1‖ ≤ R}) := by
  classical
  let : CompactSpace (closedBall (0 : Euc n) 2) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let A (j : ι) := f ⁻¹' range (T j)
  have hA (j : ι) : IsClosed (A j) := (isCompact_range (hT j)).isClosed.preimage f.continuous
  let e (j : ι) := ((hT j).isClosedEmbedding (hi j)).isEmbedding.toHomeomorph
  let c (j : ι) (x : A j) := (e j).symm ⟨f x.1, x.2⟩
  have hc (j : ι) : Continuous (c j) := (e j).symm.continuous.comp
    ((f.continuous.comp continuous_subtype_val).subtype_mk _)
  have hTc (j : ι) (x : A j) : T j (c j x) = f x.1 :=
    congrArg Subtype.val ((e j).apply_symm_apply ⟨f x.1, x.2⟩)
  let (j : ι) : CompactSpace (A j) := isCompact_iff_compactSpace.mp (hA j).isCompact
  have haDim (j : ι) : dimH (univ : Set (A j)) < n := by
    rw [← (isometry_subtype_coe : Isometry (Subtype.val : A j → X)).dimH_image]
    exact (dimH_mono (subset_univ _)).trans_lt hdim
  let q (j : ι) (x : A j) : Euc n := (c j x).1.1
  have hq (j : ι) : Continuous (q j) := continuous_subtype_val.comp (hc j).fst
  choose g hg hg_ge hg_fix hg_norm using fun j => exists_radial_normal_push (haDim j) (q j) (hq j) hR
  let segment (j : ι) (t : unitInterval) (x : A j) : Euc n :=
    (1 - t.1) • q j x + t.1 • g j x
  have hseg (j : ι) (t : unitInterval) (x : A j) {b : ℝ} (hx : ‖q j x‖ ≤ b) (hb : R ≤ b) :
      ‖segment j t x‖ ≤ b := by
    have hgy : ‖g j x‖ ≤ b := (hg_norm j x).trans_le (max_le hb hx)
    exact mem_closedBall_zero_iff.mp <| (convex_closedBall (0 : Euc n) b)
      (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr hgy)
      (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 t.1)
  let p (j : ι) (t : unitInterval) (x : A j) : closedBall (0 : Euc n) 2 × L :=
    (⟨segment j t x, mem_closedBall_zero_iff.mpr
      (hseg j t x (mem_closedBall_zero_iff.mp (c j x).1.2) hR₂)⟩, (c j x).2)
  have hp (j : ι) : Continuous (fun z : unitInterval × A j => p j z.1 z.2) := by
    have ht : Continuous (fun z : unitInterval × A j => z.1.1) :=
      continuous_subtype_val.comp continuous_fst
    exact (((continuous_const.sub ht).smul ((hq j).comp continuous_snd)).add
      (ht.smul ((hg j).comp continuous_snd))).subtype_mk _ |>.prodMk ((hc j).snd.comp continuous_snd)
  have hp₀ (j : ι) (x : A j) : p j 0 x = c j x := by
    apply Prod.ext
    · apply Subtype.ext
      simp [p, segment, q]
    · rfl
  have hp₁ (j : ι) (x : A j) : (p j 1 x).1.1 = g j x := by simp [p, segment]
  have hp_eq (j : ι) (t : unitInterval) (x : A j) (hx : R ≤ ‖q j x‖) : p j t x = c j x := by
    apply Prod.ext
    · apply Subtype.ext
      change (1 - t.1) • q j x + t.1 • g j x = q j x
      rw [hg_fix j x hx, ← add_smul, sub_add_cancel, one_smul]
    · rfl
  let V : unitInterval × X → Y := fun z =>
    if h : ∃ j, z.2 ∈ A j then T h.choose (p h.choose z.1 ⟨z.2, h.choose_spec⟩) else f z.2
  have hV (j : ι) (t : unitInterval) (x : A j) : V (t, x.1) = T j (p j t x) := by
    unfold V
    split
    · rename_i h
      have he : h.choose = j := by
        by_contra hn
        exact Set.disjoint_left.mp (hdisj hn) h.choose_spec x.2
      have hsub : (⟨h.choose, h.choose_spec⟩ : {k // x.1 ∈ A k}) = ⟨j, x.2⟩ :=
        Subtype.ext (show h.choose = j from he)
      exact congrArg (fun k : {k // x.1 ∈ A k} => T k.1 (p k.1 t ⟨x.1, k.2⟩)) hsub
    · rename_i h
      exact (h ⟨j, x.2⟩).elim
  have houtside (t : unitInterval) (x : X) (hx : ∀ j, f x ∉ T j '' {p | ‖p.1.1‖ < R}) :
      V (t, x) = f x := by
    by_cases h : ∃ j, x ∈ A j
    · obtain ⟨j, hj⟩ := h
      rw [hV j t ⟨x, hj⟩, hp_eq j t _ (le_of_not_gt fun hc' =>
        hx j ⟨c j ⟨x, hj⟩, hc', hTc j ⟨x, hj⟩⟩), hTc]
    · simp [V, h]
  have hcont : Continuous V := by
    let D (j : ι) : Set (unitInterval × X) := Prod.snd ⁻¹' A j
    let B : Set (unitInterval × X) := (⋃ j, (f ∘ Prod.snd) ⁻¹' (T j '' {p | ‖p.1.1‖ < 2}))ᶜ
    have hD (j : ι) : IsClosed (D j) := (hA j).preimage continuous_snd
    have hB : IsClosed B := (isOpen_iUnion fun j => (hopen j).preimage
      (f.continuous.comp continuous_snd)).isClosed_compl
    have hlfD : LocallyFinite D := (hlf.preimage_continuous f.continuous).preimage_continuous continuous_snd
    have hVB : ContinuousOn V B := (f.continuous.comp continuous_snd).continuousOn.congr fun z hz =>
      houtside z.1 z.2 (fun j h => hz (mem_iUnion.mpr ⟨j, by
        obtain ⟨a, ha, hea⟩ := h
        exact ⟨a, ha.trans_le hR₂, hea⟩⟩))
    have hVD (j : ι) : ContinuousOn V (D j) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hm : Continuous (fun z : D j => (z.1.1, (⟨z.1.2, z.2⟩ : A j))) :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      exact ((hT j).comp ((hp j).comp hm)).congr (fun z => (hV j z.1.1 ⟨z.1.2, z.2⟩).symm)
    have hcov : (⋃ j, D j) ∪ B = univ := by
      apply eq_univ_of_forall
      intro z
      by_cases hz : z ∈ B
      · exact Or.inr hz
      · obtain ⟨j, a, _, he⟩ := mem_iUnion.mp (not_not.mp hz)
        exact Or.inl (mem_iUnion.mpr ⟨j, a, he⟩)
    exact continuousOn_univ.mp (hcov ▸
      (hlfD.continuousOn_iUnion hD hVD).union_of_isClosed hVB (hlfD.isClosed_iUnion hD) hB)
  refine ⟨⟨V, hcont⟩, ?_, ?_, houtside, ?_⟩
  · intro x
    by_cases h : ∃ j, x ∈ A j
    · obtain ⟨j, hj⟩ := h
      change V (0, x) = _
      rw [hV j 0 ⟨x, hj⟩, hp₀, hTc]
    · simp [V, h]
  · intro x j hx
    by_cases h : ∃ k, x ∈ A k
    · obtain ⟨k, hk⟩ := h
      obtain ⟨u, hu, he⟩ := hx
      change T j u = V (1, x) at he
      rw [hV k 1 ⟨x, hk⟩] at he
      have hkj : k = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne) (mem_range_self _) ⟨u, he⟩
      subst k
      have hp' := hi j he
      exact (not_lt_of_ge (hg_ge j ⟨x, hk⟩))
        (by rw [← hp₁ j ⟨x, hk⟩, ← hp']; exact hu)
    · exact h ⟨j, by
        obtain ⟨a, _, he⟩ := hx
        exact ⟨a, by simpa [V, h] using he⟩⟩
  · intro t x
    by_cases h : ∃ j, x ∈ A j
    · obtain ⟨j, hj⟩ := h
      let z : A j := ⟨x, hj⟩
      by_cases hz : R ≤ ‖q j z‖
      · exact Or.inl ((hV j t z).trans (congrArg (T j) (hp_eq j t z hz) |>.trans (hTc j z)))
      · refine Or.inr ⟨j, ⟨c j z, (le_of_not_ge hz), hTc j z⟩,
          ⟨p j t z, hseg j t z (le_of_not_ge hz) le_rfl, (hV j t z).symm⟩⟩
    · exact Or.inl (by simp [V, h])

private theorem isOpen_disk_sphere_tube {n m : ℕ} (hd : n + m = 4)
    {r : ℝ} (_hr : 0 < r) {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M]
    (f : closedBall (0 : Euc n) r × unitSphere (m + 1) → M) (hf : Continuous f) (hi : Injective f) :
    IsOpen (f '' {p | ‖p.1.1‖ < r}) := by
  let e : Euc4 ≃ₜ (Euc n × Euc m) :=
    (LinearEquiv.ofFinrankEq (R := ℝ) (M := Euc4) (M' := Euc n × Euc m)
      (by simp [Euc, Module.finrank_prod, hd])).toContinuousLinearEquiv.toHomeomorph
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨⟨x, u⟩, hx, rfl⟩
  let : Fact (Module.finrank ℝ (Euc (m + 1)) = m + 1) := ⟨by simp [Euc]⟩
  let : ChartedSpace (Euc m) (unitSphere (m + 1)) :=
    EuclideanSpace.instChartedSpaceSphere (n := m) (E := Euc (m + 1))
  let c := chartAt (Euc m) u
  let V := e ⁻¹' (ball (0 : Euc n) r ×ˢ c.target)
  have hV : IsOpen V := (isOpen_ball.prod c.open_target).preimage e.continuous
  let g : V → closedBall (0 : Euc n) r × unitSphere (m + 1) := fun p =>
    (⟨(e p.1).1, ball_subset_closedBall p.2.1⟩, c.symm (e p.1).2)
  have hproj₁ : Continuous (fun p : V => (e p.1).1) :=
    continuous_fst.comp (e.continuous.comp continuous_subtype_val)
  have hproj₂ : Continuous (fun p : V => (e p.1).2) :=
    continuous_snd.comp (e.continuous.comp continuous_subtype_val)
  have hg : Continuous g := (hproj₁.subtype_mk _).prodMk
    (c.continuousOn_symm.comp_continuous hproj₂ (fun p => p.2.2))
  have hgi : Injective g := by
    intro p q hpq
    apply Subtype.ext
    apply e.injective
    exact Prod.ext (congrArg (fun z : closedBall (0 : Euc n) r × unitSphere (m + 1) => z.1.1) hpq)
      (c.symm.injOn p.2.2 q.2.2 (congrArg Prod.snd hpq))
  refine ⟨Set.range (f ∘ g), ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨g p, mem_ball_zero_iff.mp p.2.1, rfl⟩
  · exact isOpen_range_of_continuous_injective_manifold hV (hf.comp hg) (hi.comp hgi)
  · have hcu : u ∈ c.source := mem_chart_source (Euc m) u
    let p : V := ⟨e.symm (x.1, c u), by
      change e (e.symm (x.1, c u)) ∈ ball (0 : Euc n) r ×ˢ c.target
      rw [e.apply_symm_apply]
      exact ⟨mem_ball_zero_iff.mpr hx, c.map_source hcu⟩⟩
    refine ⟨p, congrArg f ?_⟩
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst (e.apply_symm_apply (x.1, c u))
    · change c.symm (e (e.symm (x.1, c u))).2 = u
      rw [e.apply_symm_apply, c.left_inv hcu]

section UpperHalf

variable {W M₀ M N ι κ : Type*}
  [TopologicalSpace W] [T2Space W]
  [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
  [TopologicalSpace M] [T2Space M] [ChartedSpace Euc4 M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace Euc4 N]
  (H : Regular23HandleCobordism5D W M₀ M N ι κ)

-- Construct the top tube directly from the closed belt chart and the exterior flow.
-- The two formulas agree along the handle corner.
private lemma hiTube_eq_attach3_of_le_one (H : Regular23HandleCobordism5D W M₀ M N ι κ)
    (j : κ) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) (hw : ‖q.2.1‖ ≤ 1) :
    let d3 : unitDisk 3 := ⟨q.1.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp q.1.2))⟩
    let d2 : unitDisk 2 := ⟨q.2.1, mem_closedBall_zero_iff.mpr hw⟩
    let pH3 : ModelH3 := (modelH3ToDiskCap (H.hi_r₀_pos j)).symm (d3, d2)
    have hA : pH3.1 ∈ ModelAttach3 := by
      rw [← modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j)]
      rw [(modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]
      exact q.1.2
    H.hiTube j q = (H.hi.attach3 j ⟨pH3.1, hA⟩).1 := by
  intro d3 d2 pH3 hA
  rw [H.hiAtt_eq_hiTube j ⟨pH3.1, hA⟩]
  have hsub : (⟨pH3.1, hA.1⟩ : ModelH3) = pH3 := Subtype.ext rfl
  congr 1
  apply Prod.ext <;> apply Subtype.ext <;>
    simp only [hsub, pH3, Homeomorph.apply_symm_apply, d3, d2]

private lemma hiTube_mem_hiFlowDom_iff (H : Regular23HandleCobordism5D W M₀ M N ι κ)
    (j : κ) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) :
    H.hiTube j q ∈ (⋃ k, (fun r : ModelAttach3 => (H.hi.attach3 k r).1) ''
      {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ ↔ 1 ≤ ‖q.2.1‖ := by
  constructor
  · intro hmem
    by_contra hlt; push Not at hlt
    have hw : ‖q.2.1‖ ≤ 1 := le_of_lt hlt
    let d3 : unitDisk 3 := ⟨q.1.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp q.1.2))⟩
    let d2 : unitDisk 2 := ⟨q.2.1, mem_closedBall_zero_iff.mpr hw⟩
    let pH3 : ModelH3 := (modelH3ToDiskCap (H.hi_r₀_pos j)).symm (d3, d2)
    have hA : pH3.1 ∈ ModelAttach3 := by
      rw [← modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j),
        (modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]
      exact q.1.2
    have hnotB : pH3.1 ∉ ModelBelt3 := by
      rw [← modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j),
        (modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]
      intro h; exact ne_of_lt hlt (mem_sphere_zero_iff_norm.mp h)
    exact hmem (mem_iUnion.mpr ⟨j, ⟨pH3.1, hA⟩, hnotB, (hiTube_eq_attach3_of_le_one H j q hw).symm⟩)
  · intro hge hmem
    rcases mem_iUnion.mp hmem with ⟨k, r, hrnotB, hrEq⟩
    dsimp only at hrEq
    rw [H.hiAtt_eq_hiTube k r] at hrEq
    have hkj : k = j := by
      by_contra hne
      exact Set.disjoint_left.mp (H.disjoint_hiTube hne) ⟨_, rfl⟩ ⟨q, hrEq.symm⟩
    subst hkj
    have hq := H.injective_hiTube k hrEq
    have hw : (modelH3ToDiskCap (H.hi_r₀_pos k) ⟨r.1, r.2.1⟩).2.1 = q.2.1 :=
      congrArg (fun p : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 => p.2.1) hq
    have hle1 : ‖q.2.1‖ ≤ 1 := hw ▸ mem_closedBall_zero_iff.mp (modelH3ToDiskCap (H.hi_r₀_pos k) ⟨r.1, r.2.1⟩).2.2
    have heq1 : (modelH3ToDiskCap (H.hi_r₀_pos k) ⟨r.1, r.2.1⟩).2.1 ∈ unitSphere 2 := by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, hw]; exact le_antisymm hle1 hge
    exact hrnotB ((modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos k) ⟨r.1, r.2.1⟩).mp heq1)

/-- Belt chart `unitDisk 3 × unitSphere 2 → N` for handle `j` in disk-cap coordinates. -/
private def hiBelt3DiskCap (H : Regular23HandleCobordism5D W M₀ M N ι κ) (j : κ)
    (p : unitDisk 3 × unitSphere 2) : N :=
  let d2 : unitDisk 2 := ⟨p.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p.2.2))⟩
  let qH3 : ModelH3 := (modelH3ToDiskCap (H.hi_r₀_pos j)).symm (p.1, d2)
  have hB : qH3.1 ∈ ModelBelt3 := by
    rw [← modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j),
      (modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]
    exact p.2.2
  H.hiBelt3 j ⟨qH3.1, hB⟩

private lemma continuous_hiBelt3DiskCap (H : Regular23HandleCobordism5D W M₀ M N ι κ) (j : κ) :
    Continuous (hiBelt3DiskCap H j) := by
  unfold hiBelt3DiskCap
  refine (H.continuous_hiBelt3 j).comp ?_
  refine (continuous_subtype_val.comp ((modelH3ToDiskCap (H.hi_r₀_pos j)).symm.continuous.comp
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))).subtype_mk _

private lemma injective_hiBelt3DiskCap (H : Regular23HandleCobordism5D W M₀ M N ι κ) (j : κ) :
    Function.Injective (hiBelt3DiskCap H j) := fun p₁ p₂ hEq => by
  have h1 := H.injective_hiBelt3 j hEq
  have h2 : (modelH3ToDiskCap (H.hi_r₀_pos j)).symm
      (p₁.1, ⟨p₁.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p₁.2.2))⟩) =
      (modelH3ToDiskCap (H.hi_r₀_pos j)).symm
      (p₂.1, ⟨p₂.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p₂.2.2))⟩) :=
    Subtype.ext (congrArg (fun z : ModelBelt3 => z.1) h1)
  have h3 := (modelH3ToDiskCap (H.hi_r₀_pos j)).symm.injective h2
  exact Prod.ext (congrArg (fun z : unitDisk 3 × unitDisk 2 => z.1) h3)
    (Subtype.ext (congrArg (fun z : unitDisk 3 × unitDisk 2 => z.2.1) h3))

private lemma hiBelt3DiskCap_mem_range (H : Regular23HandleCobordism5D W M₀ M N ι κ) (j : κ)
    (p : unitDisk 3 × unitSphere 2) : hiBelt3DiskCap H j p ∈ Set.range (H.hiBelt3 j) := ⟨_, rfl⟩

private lemma range_hiBelt3DiskCap (H : Regular23HandleCobordism5D W M₀ M N ι κ) (j : κ) :
    Set.range (hiBelt3DiskCap H j) = Set.range (H.hiBelt3 j) := by
  ext m; constructor
  · rintro ⟨p, rfl⟩; exact hiBelt3DiskCap_mem_range H j p
  · rintro ⟨q, rfl⟩
    let d := modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩
    have hu : d.2.1 ∈ unitSphere 2 :=
      (modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).mpr q.2
    refine ⟨(d.1, ⟨d.2.1, hu⟩), ?_⟩
    unfold hiBelt3DiskCap; dsimp only
    congr 1; apply Subtype.ext; dsimp only
    have hd : (d.1, (⟨d.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp hu))⟩ : unitDisk 2)) = d :=
      Prod.ext rfl (Subtype.ext rfl)
    rw [hd]
    exact congrArg Subtype.val ((modelH3ToDiskCap (H.hi_r₀_pos j)).symm_apply_apply ⟨q.1, q.2.1⟩)

private lemma hiBelt3DiskCap_eq_hiFlow_of_norm_eq_one (H : Regular23HandleCobordism5D W M₀ M N ι κ) (j : κ)
    (x : unitDisk 3) (hx : ‖x.1‖ = 1) (u : unitSphere 2)
    (hm : H.hiTube j (⟨x.1, mem_sphere_zero_iff_norm.mpr hx⟩,
      ⟨u.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp u.2]; norm_num)⟩) ∈
      (⋃ k, (fun r : ModelAttach3 => (H.hi.attach3 k r).1) '' {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ) :
    (H.hiFlow ⟨H.hiTube j (⟨x.1, mem_sphere_zero_iff_norm.mpr hx⟩,
      ⟨u.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp u.2]; norm_num)⟩), hm⟩).1 =
    hiBelt3DiskCap H j (x, u) := by
  let d2 : unitDisk 2 := ⟨u.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp u.2))⟩
  let qH3 : ModelH3 := (modelH3ToDiskCap (H.hi_r₀_pos j)).symm (x, d2)
  have hA : qH3.1 ∈ ModelAttach3 := by
    rw [← modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j),
      (modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]
    change _ ∈ Metric.sphere _ _; exact mem_sphere_zero_iff_norm.mpr hx
  have hB : qH3.1 ∈ ModelBelt3 := by
    rw [← modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j),
      (modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]
    exact u.2
  have hatt : (H.hi.attach3 j ⟨qH3.1, hA⟩).1 =
      H.hiTube j (⟨x.1, mem_sphere_zero_iff_norm.mpr hx⟩,
        ⟨u.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp u.2]; norm_num)⟩) := by
    rw [H.hiAtt_eq_hiTube j ⟨qH3.1, hA⟩]
    have hsub : (⟨qH3.1, hA.1⟩ : ModelH3) = qH3 := Subtype.ext rfl
    congr 1; apply Prod.ext <;> apply Subtype.ext <;>
      simp only [hsub, qH3, Homeomorph.apply_symm_apply, d2]
  have hm' : (H.hi.attach3 j ⟨qH3.1, hA⟩).1 ∈ _ := hatt.symm ▸ hm
  have hcor := H.hiFlow_corner j ⟨qH3.1, hA⟩ hB hm'
  have hsub : (⟨H.hiTube j (⟨x.1, mem_sphere_zero_iff_norm.mpr hx⟩,
      ⟨u.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp u.2]; norm_num)⟩), hm⟩ :
      ((⋃ k, (fun r : ModelAttach3 => (H.hi.attach3 k r).1) '' {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ : Set M)) =
      ⟨(H.hi.attach3 j ⟨qH3.1, hA⟩).1, hm'⟩ := Subtype.ext hatt.symm
  rw [hsub, hcor]; rfl

private lemma hiBelt3DiskCap_not_mem_hiFlowCodom_of_norm_lt_one (H : Regular23HandleCobordism5D W M₀ M N ι κ) (j : κ)
    (x : unitDisk 3) (hx : ‖x.1‖ < 1) (u : unitSphere 2) :
    hiBelt3DiskCap H j (x, u) ∉
      (⋃ k, H.hiBelt3 k '' {r : ModelBelt3 | r.1 ∉ ModelAttach3})ᶜ := by
  intro hmem
  let d2 : unitDisk 2 := ⟨u.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp u.2))⟩
  let qH3 : ModelH3 := (modelH3ToDiskCap (H.hi_r₀_pos j)).symm (x, d2)
  have hB : qH3.1 ∈ ModelBelt3 := by
    rw [← modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j),
      (modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]; exact u.2
  have hnotA : qH3.1 ∉ ModelAttach3 := by
    rw [← modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j),
      (modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]
    intro h; exact ne_of_lt hx (mem_sphere_zero_iff_norm.mp h)
  exact hmem (mem_iUnion.mpr ⟨j, ⟨qH3.1, hB⟩, hnotA, rfl⟩)

/-- **Top-level belt + collar slice map `middleLevelBeltTube5D H j : closedBall (0 : Euc 3) 2 × unitSphere 2 → N`**:
Maps `{‖x‖ ≤ 1}` via `hiBelt3DiskCap H j` and `{1 ≤ ‖x‖ ≤ 2}` via `H.hiFlow ∘ H.hiTube j`. -/
def middleLevelBeltTube5D (H : Regular23HandleCobordism5D W M₀ M N ι κ) (j : κ)
    (p : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2) : N :=
  if hx : ‖p.1.1‖ ≤ 1 then
    hiBelt3DiskCap H j (⟨p.1.1, mem_closedBall_zero_iff.mpr hx⟩, p.2)
  else
    have hx_pos : 0 < ‖p.1.1‖ := by linarith [not_le.mp hx]
    have hx2 : ‖p.1.1‖ ≤ 2 := mem_closedBall_zero_iff.mp p.1.2
    have hu1 : ‖p.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.2
    let θ : unitSphere 3 := ⟨‖p.1.1‖⁻¹ • p.1.1, by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']⟩
    let w : Metric.closedBall (0 : Euc 2) 2 := ⟨‖p.1.1‖ • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos, hu1, mul_one]; exact hx2⟩
    have hw_ge1 : 1 ≤ ‖w.1‖ := by
      change 1 ≤ ‖‖p.1.1‖ • p.2.1‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos, hu1, mul_one]; linarith [not_le.mp hx]
    (H.hiFlow ⟨H.hiTube j (θ, w), (hiTube_mem_hiFlowDom_iff H j (θ, w)).mpr hw_ge1⟩).1

private lemma middleLevelBeltTube5D_le_one (H : Regular23HandleCobordism5D W M₀ M N ι κ) (j : κ)
    (p : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2) (hx : ‖p.1.1‖ ≤ 1) :
    middleLevelBeltTube5D H j p = hiBelt3DiskCap H j (⟨p.1.1, mem_closedBall_zero_iff.mpr hx⟩, p.2) := by
  unfold middleLevelBeltTube5D; rw [dite_eq_left hx]

private lemma middleLevelBeltTube5D_ge_one (H : Regular23HandleCobordism5D W M₀ M N ι κ) (j : κ)
    (p : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2) (hx : 1 ≤ ‖p.1.1‖) :
    have hx_pos : 0 < ‖p.1.1‖ := by linarith
    have hx2 : ‖p.1.1‖ ≤ 2 := mem_closedBall_zero_iff.mp p.1.2
    have hu1 : ‖p.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.2
    let θ : unitSphere 3 := ⟨‖p.1.1‖⁻¹ • p.1.1, by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']⟩
    let w : Metric.closedBall (0 : Euc 2) 2 := ⟨‖p.1.1‖ • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos, hu1, mul_one]; exact hx2⟩
    have hw_ge1 : 1 ≤ ‖w.1‖ := by
      change 1 ≤ ‖‖p.1.1‖ • p.2.1‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos, hu1, mul_one]; exact hx
    middleLevelBeltTube5D H j p =
      (H.hiFlow ⟨H.hiTube j (θ, w), (hiTube_mem_hiFlowDom_iff H j (θ, w)).mpr hw_ge1⟩).1 := by
  intro hx_pos hx2 hu1 θ w hw_ge1
  unfold middleLevelBeltTube5D
  split_ifs with hle
  · have h1 : ‖p.1.1‖ = 1 := le_antisymm hle hx
    have hθ : θ = ⟨p.1.1, mem_sphere_zero_iff_norm.mpr h1⟩ := by
      apply Subtype.ext; change ‖p.1.1‖⁻¹ • p.1.1 = p.1.1; rw [h1, inv_one, one_smul]
    have hw : w = ⟨p.2.1, mem_closedBall_zero_iff.mpr (by rw [hu1]; norm_num)⟩ := by
      apply Subtype.ext; change ‖p.1.1‖ • p.2.1 = p.2.1; rw [h1, one_smul]
    have hq : (θ, w) = (⟨p.1.1, mem_sphere_zero_iff_norm.mpr h1⟩,
        ⟨p.2.1, mem_closedBall_zero_iff.mpr (by rw [hu1]; norm_num)⟩) := Prod.ext hθ hw
    have hm : H.hiTube j (⟨p.1.1, mem_sphere_zero_iff_norm.mpr h1⟩,
        ⟨p.2.1, mem_closedBall_zero_iff.mpr (by rw [hu1]; norm_num)⟩) ∈
        (⋃ k, (fun r : ModelAttach3 => (H.hi.attach3 k r).1) '' {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ :=
      hq ▸ (hiTube_mem_hiFlowDom_iff H j (θ, w)).mpr hw_ge1
    rw [← hiBelt3DiskCap_eq_hiFlow_of_norm_eq_one H j ⟨p.1.1, mem_closedBall_zero_iff.mpr hle⟩ h1 p.2 hm]
    congr 1; apply congrArg H.hiFlow; apply Subtype.ext; exact congrArg (H.hiTube j) hq.symm
  · rfl

private lemma middleLevelBeltTube5D_ge_one_mem_hiFlowCodom (H : Regular23HandleCobordism5D W M₀ M N ι κ) (j : κ)
    (p : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2) (hp : 1 ≤ ‖p.1.1‖) :
    middleLevelBeltTube5D H j p ∈ (⋃ k, H.hiBelt3 k '' {r : ModelBelt3 | r.1 ∉ ModelAttach3})ᶜ := by
  rw [middleLevelBeltTube5D_ge_one H j p hp]
  exact (H.hiFlow _).2

private lemma continuous_middleLevelBeltTube5D (H : Regular23HandleCobordism5D W M₀ M N ι κ) (j : κ) :
    Continuous (middleLevelBeltTube5D H j) := by
  let S1 : Set (Metric.closedBall (0 : Euc 3) 2 × unitSphere 2) := {p | ‖p.1.1‖ ≤ 1}
  let S2 : Set (Metric.closedBall (0 : Euc 3) 2 × unitSphere 2) := {p | 1 ≤ ‖p.1.1‖}
  have hcl1 : IsClosed S1 := isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const
  have hcl2 : IsClosed S2 := isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
  have hcov : S1 ∪ S2 = Set.univ := by
    ext p; simp only [S1, S2, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hcl1 hcl2
  · rw [continuousOn_iff_continuous_domRestrict]
    have hcont : Continuous (fun p : S1 =>
        hiBelt3DiskCap H j (⟨p.1.1.1, mem_closedBall_zero_iff.mpr p.2⟩, p.1.2)) :=
      (continuous_hiBelt3DiskCap H j).comp
        (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val))
    exact hcont.congr fun p => (middleLevelBeltTube5D_le_one H j p.1 p.2).symm
  · rw [continuousOn_iff_continuous_domRestrict]
    let mapOut : S2 → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) := fun p =>
      have hx_pos : 0 < ‖p.1.1.1‖ := by linarith [show (1 : ℝ) ≤ ‖p.1.1.1‖ from p.2]
      (⟨‖p.1.1.1‖⁻¹ • p.1.1.1, by
        change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']⟩,
       ⟨‖p.1.1.1‖ • p.1.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos,
          mem_sphere_zero_iff_norm.mp p.1.2.2, mul_one]
        exact mem_closedBall_zero_iff.mp p.1.1.2⟩)
    have hmapOut_cont : Continuous mapOut := by
      have hx : Continuous (fun p : S2 => p.1.1.1) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      have hu : Continuous (fun p : S2 => p.1.2.1) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
      have hne : ∀ p : S2, ‖p.1.1.1‖ ≠ 0 := fun p => by linarith [show (1 : ℝ) ≤ ‖p.1.1.1‖ from p.2]
      exact ((hx.norm.inv₀ hne).smul hx).subtype_mk _ |>.prodMk ((hx.norm.smul hu).subtype_mk _)
    have hdom : ∀ p : S2, H.hiTube j (mapOut p) ∈
        (⋃ k, (fun r : ModelAttach3 => (H.hi.attach3 k r).1) '' {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ := fun p => by
      refine (hiTube_mem_hiFlowDom_iff H j (mapOut p)).mpr ?_
      have hx_pos : 0 < ‖p.1.1.1‖ := by linarith [show (1 : ℝ) ≤ ‖p.1.1.1‖ from p.2]
      change 1 ≤ ‖‖p.1.1.1‖ • p.1.2.1‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos, mem_sphere_zero_iff_norm.mp p.1.2.2, mul_one]
      exact p.2
    have hcont : Continuous (fun p : S2 => (H.hiFlow ⟨H.hiTube j (mapOut p), hdom p⟩).1) :=
      continuous_subtype_val.comp (H.hiFlow.continuous.comp (((H.continuous_hiTube j).comp hmapOut_cont).subtype_mk hdom))
    exact hcont.congr fun p => (middleLevelBeltTube5D_ge_one H j p.1 p.2).symm

private lemma injective_middleLevelBeltTube5D (H : Regular23HandleCobordism5D W M₀ M N ι κ) (j : κ) :
    Function.Injective (middleLevelBeltTube5D H j) := by
  intro p₁ p₂ hEq
  by_cases h1 : ‖p₁.1.1‖ < 1
  · by_cases h2 : ‖p₂.1.1‖ < 1
    · rw [middleLevelBeltTube5D_le_one H j p₁ h1.le, middleLevelBeltTube5D_le_one H j p₂ h2.le] at hEq
      have h := injective_hiBelt3DiskCap H j hEq
      exact Prod.ext (Subtype.ext (congrArg (fun z : unitDisk 3 × unitSphere 2 => z.1.1) h))
        (congrArg (fun z : unitDisk 3 × unitSphere 2 => z.2) h)
    · push Not at h2
      have hmem : hiBelt3DiskCap H j (⟨p₁.1.1, mem_closedBall_zero_iff.mpr h1.le⟩, p₁.2) ∈
          (⋃ k, H.hiBelt3 k '' {r : ModelBelt3 | r.1 ∉ ModelAttach3})ᶜ := by
        rw [← middleLevelBeltTube5D_le_one H j p₁ h1.le, hEq]
        exact middleLevelBeltTube5D_ge_one_mem_hiFlowCodom H j p₂ h2
      exact absurd hmem (hiBelt3DiskCap_not_mem_hiFlowCodom_of_norm_lt_one H j
        ⟨p₁.1.1, mem_closedBall_zero_iff.mpr h1.le⟩ h1 p₁.2)
  · push Not at h1
    by_cases h2 : ‖p₂.1.1‖ < 1
    · have hmem : hiBelt3DiskCap H j (⟨p₂.1.1, mem_closedBall_zero_iff.mpr h2.le⟩, p₂.2) ∈
          (⋃ k, H.hiBelt3 k '' {r : ModelBelt3 | r.1 ∉ ModelAttach3})ᶜ := by
        rw [← middleLevelBeltTube5D_le_one H j p₂ h2.le, ← hEq]
        exact middleLevelBeltTube5D_ge_one_mem_hiFlowCodom H j p₁ h1
      exact absurd hmem (hiBelt3DiskCap_not_mem_hiFlowCodom_of_norm_lt_one H j
        ⟨p₂.1.1, mem_closedBall_zero_iff.mpr h2.le⟩ h2 p₂.2)
    · push Not at h2
      rw [middleLevelBeltTube5D_ge_one H j p₁ h1, middleLevelBeltTube5D_ge_one H j p₂ h2] at hEq
      have hfl := H.hiFlow.injective (Subtype.ext hEq)
      have ht := H.injective_hiTube j (congrArg Subtype.val hfl)
      have hθ : ‖p₁.1.1‖⁻¹ • p₁.1.1 = ‖p₂.1.1‖⁻¹ • p₂.1.1 := congrArg (fun z => z.1.1) ht
      have hw : ‖p₁.1.1‖ • p₁.2.1 = ‖p₂.1.1‖ • p₂.2.1 := congrArg (fun z => z.2.1) ht
      have hx1_pos : 0 < ‖p₁.1.1‖ := by linarith
      have hx2_pos : 0 < ‖p₂.1.1‖ := by linarith
      have hnorm_eq : ‖p₁.1.1‖ = ‖p₂.1.1‖ := by
        have := congrArg norm hw
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx1_pos, abs_of_pos hx2_pos,
          mem_sphere_zero_iff_norm.mp p₁.2.2, mem_sphere_zero_iff_norm.mp p₂.2.2, mul_one, mul_one] at this
        exact this
      apply Prod.ext <;> apply Subtype.ext
      · have := congrArg (fun z => ‖p₁.1.1‖ • z) hθ
        rw [smul_smul, mul_inv_cancel₀ hx1_pos.ne', one_smul, hnorm_eq, smul_smul,
          mul_inv_cancel₀ hx2_pos.ne', one_smul] at this
        exact this
      · have := congrArg (fun z => ‖p₁.1.1‖⁻¹ • z) hw
        rw [smul_smul, inv_mul_cancel₀ hx1_pos.ne', one_smul, hnorm_eq, smul_smul,
          inv_mul_cancel₀ hx2_pos.ne', one_smul] at this
        exact this

private lemma disjoint_middleLevelBeltTube5D (H : Regular23HandleCobordism5D W M₀ M N ι κ) :
    Pairwise (Disjoint on fun j => Set.range (middleLevelBeltTube5D H j)) := by
  intro j₁ j₂ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  rintro m ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
  by_cases h1 : ‖p₁.1.1‖ ≤ 1
  · by_cases h2 : ‖p₂.1.1‖ ≤ 1
    · rw [middleLevelBeltTube5D_le_one H j₁ p₁ h1, middleLevelBeltTube5D_le_one H j₂ p₂ h2] at hEq
      exact Set.disjoint_left.mp (H.disjoint_hiBelt3 hne)
        (hiBelt3DiskCap_mem_range H j₁ _) (hEq.symm ▸ hiBelt3DiskCap_mem_range H j₂ _)
    · push Not at h2
      by_cases h1lt : ‖p₁.1.1‖ < 1
      · have hmem : hiBelt3DiskCap H j₁ (⟨p₁.1.1, mem_closedBall_zero_iff.mpr h1⟩, p₁.2) ∈
            (⋃ k, H.hiBelt3 k '' {r : ModelBelt3 | r.1 ∉ ModelAttach3})ᶜ := by
          rw [← middleLevelBeltTube5D_le_one H j₁ p₁ h1, ← hEq]
          exact middleLevelBeltTube5D_ge_one_mem_hiFlowCodom H j₂ p₂ h2.le
        exact hiBelt3DiskCap_not_mem_hiFlowCodom_of_norm_lt_one H j₁
          ⟨p₁.1.1, mem_closedBall_zero_iff.mpr h1⟩ h1lt p₁.2 hmem
      · push Not at h1lt
        rw [middleLevelBeltTube5D_ge_one H j₁ p₁ h1lt, middleLevelBeltTube5D_ge_one H j₂ p₂ h2.le] at hEq
        have hfl := H.hiFlow.injective (Subtype.ext hEq)
        exact Set.disjoint_left.mp (H.disjoint_hiTube hne) ⟨_, rfl⟩ ⟨_, congrArg Subtype.val hfl⟩
  · push Not at h1
    by_cases h2lt : ‖p₂.1.1‖ < 1
    · have hmem : hiBelt3DiskCap H j₂ (⟨p₂.1.1, mem_closedBall_zero_iff.mpr h2lt.le⟩, p₂.2) ∈
          (⋃ k, H.hiBelt3 k '' {r : ModelBelt3 | r.1 ∉ ModelAttach3})ᶜ := by
        rw [← middleLevelBeltTube5D_le_one H j₂ p₂ h2lt.le, hEq]
        exact middleLevelBeltTube5D_ge_one_mem_hiFlowCodom H j₁ p₁ h1.le
      exact hiBelt3DiskCap_not_mem_hiFlowCodom_of_norm_lt_one H j₂
        ⟨p₂.1.1, mem_closedBall_zero_iff.mpr h2lt.le⟩ h2lt p₂.2 hmem
    · push Not at h2lt
      rw [middleLevelBeltTube5D_ge_one H j₁ p₁ h1.le, middleLevelBeltTube5D_ge_one H j₂ p₂ h2lt] at hEq
      have hfl := H.hiFlow.injective (Subtype.ext hEq)
      exact Set.disjoint_left.mp (H.disjoint_hiTube hne) ⟨_, rfl⟩ ⟨_, congrArg Subtype.val hfl⟩

private lemma locallyFinite_middleLevelBeltTube5D (H : Regular23HandleCobordism5D W M₀ M N ι κ) :
    LocallyFinite (fun j => Set.range (middleLevelBeltTube5D H j)) := by
  intro m₁
  by_cases hm : m₁ ∈ (⋃ k, H.hiBelt3 k '' {r : ModelBelt3 | r.1 ∉ ModelAttach3})ᶜ
  · set m := (H.hiFlow.symm ⟨m₁, hm⟩).1
    obtain ⟨O_mid, hO_mid_nhds, hO_mid_fin⟩ := H.locallyFinite_hiTube m
    obtain ⟨G₂, hG₂_nhds, hG₂_fin⟩ := H.locallyFinite_hiBelt3 m₁
    have hnhds_sub : (H.hiFlow '' {z | z.1 ∈ O_mid}) ∈ 𝓝 (⟨m₁, hm⟩ :
        ((⋃ k, H.hiBelt3 k '' {r : ModelBelt3 | r.1 ∉ ModelAttach3})ᶜ : Set N)) := by
      rw [← Homeomorph.preimage_symm]
      exact (continuous_subtype_val.comp H.hiFlow.symm.continuous).continuousAt.preimage_mem_nhds hO_mid_nhds
    rw [nhds_induced] at hnhds_sub
    rcases hnhds_sub with ⟨G₁, hG₁_nhds, hG₁_sub⟩
    refine ⟨G₁ ∩ G₂, Filter.inter_mem hG₁_nhds hG₂_nhds, (hO_mid_fin.union hG₂_fin).subset ?_⟩
    rintro j ⟨y, ⟨p, rfl⟩, hy1, hy2⟩
    by_cases hp : ‖p.1.1‖ < 1
    · right
      rw [middleLevelBeltTube5D_le_one H j p hp.le] at hy2
      exact ⟨_, hiBelt3DiskCap_mem_range H j _, hy2⟩
    · push Not at hp
      left
      have hge := middleLevelBeltTube5D_ge_one H j p hp
      have hy_cod : middleLevelBeltTube5D H j p ∈
          (⋃ k, H.hiBelt3 k '' {r : ModelBelt3 | r.1 ∉ ModelAttach3})ᶜ := by
        rw [hge]; exact (H.hiFlow _).2
      have hy_img := hG₁_sub (show (⟨middleLevelBeltTube5D H j p, hy_cod⟩ :
        ((⋃ k, H.hiBelt3 k '' {r : ModelBelt3 | r.1 ∉ ModelAttach3})ᶜ : Set N)).1 ∈ G₁ from hy1)
      rcases hy_img with ⟨z, hzO, hzEq⟩
      have hfl : H.hiFlow z = H.hiFlow _ := hzEq.trans (Subtype.ext hge)
      have hzTube : z.1 ∈ Set.range (H.hiTube j) := ⟨_, (congrArg Subtype.val (H.hiFlow.injective hfl)).symm⟩
      exact ⟨z.1, hzTube, hzO⟩
  · rw [Set.mem_compl_iff, not_not] at hm
    rcases mem_iUnion.mp hm with ⟨k, q, hnotA, hqEq⟩
    have hopen : IsOpen (hiBelt3DiskCap H k '' {p : unitDisk 3 × unitSphere 2 | ‖p.1.1‖ < 1}) :=
      isOpen_disk_sphere_tube (n := 3) (m := 1) (by decide) zero_lt_one (hiBelt3DiskCap H k)
        (continuous_hiBelt3DiskCap H k) (injective_hiBelt3DiskCap H k)
    let d := modelH3ToDiskCap (H.hi_r₀_pos k) ⟨q.1, q.2.1⟩
    have hu : d.2.1 ∈ unitSphere 2 :=
      (modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos k) ⟨q.1, q.2.1⟩).mpr q.2
    have hlt1 : ‖d.1.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp d.1.2) fun h =>
      hnotA ((modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos k) ⟨q.1, q.2.1⟩).mp (mem_sphere_zero_iff_norm.mpr h))
    have hm₁_mem : m₁ ∈ hiBelt3DiskCap H k '' {p : unitDisk 3 × unitSphere 2 | ‖p.1.1‖ < 1} := by
      refine ⟨(d.1, ⟨d.2.1, hu⟩), hlt1, ?_⟩
      rw [← hqEq]; unfold hiBelt3DiskCap; dsimp only
      congr 1; apply Subtype.ext; dsimp only
      have hd : (d.1, (⟨d.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp hu))⟩ : unitDisk 2)) = d :=
        Prod.ext rfl (Subtype.ext rfl)
      rw [hd]
      exact congrArg Subtype.val ((modelH3ToDiskCap (H.hi_r₀_pos k)).symm_apply_apply ⟨q.1, q.2.1⟩)
    refine ⟨hiBelt3DiskCap H k '' {p | ‖p.1.1‖ < 1}, hopen.mem_nhds hm₁_mem, (Set.finite_singleton k).subset ?_⟩
    rintro j ⟨y, hyj, ⟨p, _, rfl⟩⟩
    by_contra hne
    have hp1 : ‖p.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    have hyk : hiBelt3DiskCap H k p ∈ Set.range (middleLevelBeltTube5D H k) :=
      ⟨(⟨p.1.1, mem_closedBall_zero_iff.mpr (by linarith)⟩, p.2),
        middleLevelBeltTube5D_le_one H k (⟨p.1.1, mem_closedBall_zero_iff.mpr (by linarith)⟩, p.2) hp1⟩
    exact Set.disjoint_left.mp (disjoint_middleLevelBeltTube5D H hne) hyj hyk

/-- Open interior `U_top H j ⊆ N` of `middleLevelBeltTube5D H j`. -/
private def U_top (H : Regular23HandleCobordism5D W M₀ M N ι κ) (j : κ) : Set N :=
  middleLevelBeltTube5D H j '' {p | ‖p.1.1‖ < 2}

private lemma isOpen_U_top (H : Regular23HandleCobordism5D W M₀ M N ι κ) (j : κ) : IsOpen (U_top H j) :=
  isOpen_disk_sphere_tube (n := 3) (m := 1) (by decide) (by norm_num) (middleLevelBeltTube5D H j)
    (continuous_middleLevelBeltTube5D H j) (injective_middleLevelBeltTube5D H j)

private abbrev middleTube (j : κ) (p : closedBall (0 : Euc 2) 2 × unitSphere 3) : M :=
  H.hiTube j p.swap

private theorem push_middle_loop (γ : C(BoundaryS1, M)) {R : ℝ} (hR : 1 ≤ R) (hR₂ : R ≤ 2) :
    ∃ F : C(unitInterval × BoundaryS1, M),
      (∀ z, F (0, z) = γ z) ∧
      (∀ z j, F (1, z) ∉ middleTube H j '' {p | ‖p.1.1‖ < R}) ∧
      (∀ t z, F (t, z) = γ z ∨ ∃ j,
        γ z ∈ middleTube H j '' {p | ‖p.1.1‖ ≤ R} ∧
        F (t, z) ∈ middleTube H j '' {p | ‖p.1.1‖ ≤ R}) := by
  let : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : CompactSpace (unitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hr (j : κ) : range (middleTube H j) = range (H.hiTube j) :=
    Prod.swap_surjective.range_comp _
  obtain ⟨F, h₀, h₁, -, htrack⟩ :=
    push_off_tubes (dimH_boundaryS1_le.trans_lt (by norm_num : (1 : ENNReal) < 2)) hR hR₂
      (middleTube H) (fun j => (H.continuous_hiTube j).comp continuous_swap)
      (fun j => (H.injective_hiTube j).comp Prod.swap_injective)
      (by simpa [hr] using H.disjoint_hiTube) (by simpa [hr] using H.locallyFinite_hiTube)
      (fun j => isOpen_disk_sphere_tube (n := 2) (m := 2) (by decide) (by norm_num)
        (middleTube H j) ((H.continuous_hiTube j).comp continuous_swap)
        ((H.injective_hiTube j).comp Prod.swap_injective)) γ
  exact ⟨F, h₀, h₁, htrack⟩

/-- A continuous middle-level loop can be homotoped past all radius-one attaching
tubes. Every moving point remains in its original radius-two tube. -/
theorem exists_loop_push_off_attach_tubes_5d (γ : C(BoundaryS1, M)) :
    ∃ F : C(unitInterval × BoundaryS1, M),
      (∀ z, F (0, z) = γ z) ∧
      (∀ z j q, F (1, z) ≠ (H.hi.attach3 j q).1) ∧
      (∀ t z, F (t, z) = γ z ∨ ∃ j,
        γ z ∈ range (H.hiTube j) ∧ F (t, z) ∈ range (H.hiTube j)) := by
  obtain ⟨F, h₀, h₁, htrack⟩ := push_middle_loop H γ (R := 3 / 2) (by norm_num) (by norm_num)
  refine ⟨F, h₀, ?_, ?_⟩
  · intro z j q h
    let a := modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩
    have hd : ‖a.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp a.2.2
    let p : closedBall (0 : Euc 2) 2 × unitSphere 3 :=
      (⟨a.2.1, mem_closedBall_zero_iff.mpr (hd.trans (by norm_num))⟩,
        ⟨a.1.1, (modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).mpr q.2⟩)
    have hp : (H.hi.attach3 j q).1 = middleTube H j p := H.hiAtt_eq_hiTube j q
    exact h₁ z j ⟨p, hd.trans_lt (by norm_num : (1 : ℝ) < 3 / 2), hp.symm.trans h.symm⟩
  · intro t z
    rcases htrack t z with h | ⟨j, h₁, h₂⟩
    · exact Or.inl h
    · obtain ⟨p, _, hp⟩ := h₁
      obtain ⟨q, _, hq⟩ := h₂
      exact Or.inr ⟨j, ⟨p.swap, hp⟩, ⟨q.swap, hq⟩⟩

private theorem push_top_disc (G : C(ClosedD2, N)) {R : ℝ} (hR : 1 ≤ R) (hR₂ : R ≤ 2) :
    ∃ F : C(unitInterval × ClosedD2, N),
      (∀ x, F (0, x) = G x) ∧
      (∀ x j, F (1, x) ∉ middleLevelBeltTube5D H j '' {p | ‖p.1.1‖ < R}) ∧
      (∀ t x, (∀ j, G x ∉ middleLevelBeltTube5D H j '' {p | ‖p.1.1‖ < R}) → F (t, x) = G x) ∧
      (∀ t x, F (t, x) = G x ∨ ∃ j,
        G x ∈ middleLevelBeltTube5D H j '' {p | ‖p.1.1‖ ≤ R} ∧
        F (t, x) ∈ middleLevelBeltTube5D H j '' {p | ‖p.1.1‖ ≤ R}) := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace (unitSphere 2) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact push_off_tubes (dimH_closedD2_le.trans_lt (by norm_num : (2 : ENNReal) < 3)) hR hR₂
    (middleLevelBeltTube5D H) (continuous_middleLevelBeltTube5D H) (injective_middleLevelBeltTube5D H)
    (disjoint_middleLevelBeltTube5D H) (locallyFinite_middleLevelBeltTube5D H) (isOpen_U_top H) G

private theorem top_closed_unit_image (j : κ) :
    middleLevelBeltTube5D H j '' {p | ‖p.1.1‖ ≤ 1} = range (H.hiBelt3 j) := by
  rw [← range_hiBelt3DiskCap H j]
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' : ‖p.1.1‖ ≤ 1 := hp
    let q : unitDisk 3 × unitSphere 2 := (⟨p.1.1, mem_closedBall_zero_iff.mpr hp'⟩, p.2)
    exact ⟨q, (middleLevelBeltTube5D_le_one H j p hp').symm⟩
  · rintro ⟨q, rfl⟩
    have hq : ‖q.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2
    let p : closedBall (0 : Euc 3) 2 × unitSphere 2 :=
      (⟨q.1.1, mem_closedBall_zero_iff.mpr (hq.trans (by norm_num))⟩, q.2)
    have hp : ‖p.1.1‖ ≤ 1 := hq
    exact ⟨p, hp, middleLevelBeltTube5D_le_one H j p hp⟩

/-- A continuous disc whose boundary misses the open radius-`3/2` belt tubes can
be homotoped relative to its boundary to miss every closed radius-one belt. -/
theorem exists_disc_push_off_belt_tubes_5d (G : C(ClosedD2, N))
    (hb : ∀ z j, G (boundaryS1ToD2 z) ∉ middleLevelBeltTube5D H j '' {p | ‖p.1.1‖ < 3 / 2}) :
    ∃ F : C(unitInterval × ClosedD2, N),
      (∀ x, F (0, x) = G x) ∧
      (∀ t z, F (t, boundaryS1ToD2 z) = G (boundaryS1ToD2 z)) ∧
      (∀ x j, F (1, x) ∉ range (H.hiBelt3 j)) ∧
      (∀ t x, F (t, x) = G x ∨ ∃ j, G x ∈ range (middleLevelBeltTube5D H j) ∧
        F (t, x) ∈ range (middleLevelBeltTube5D H j)) := by
  obtain ⟨F, h₀, h₁, hfix, htrack⟩ := push_top_disc H G (R := 3 / 2) (by norm_num) (by norm_num)
  refine ⟨F, h₀, fun t z => hfix t _ (hb z), ?_, ?_⟩
  · intro x j hx
    rw [← top_closed_unit_image H j] at hx
    obtain ⟨p, hp, he⟩ := hx
    have hp' : ‖p.1.1‖ ≤ 1 := hp
    exact h₁ x j ⟨p, hp'.trans_lt (by norm_num : (1 : ℝ) < 3 / 2), he⟩
  · intro t x
    rcases htrack t x with h | ⟨j, h₁, h₂⟩
    · exact Or.inl h
    · exact Or.inr ⟨j, image_subset_range _ _ h₁, image_subset_range _ _ h₂⟩

end UpperHalf

private theorem paste_loop_homotopy {M : Type*} [TopologicalSpace M]
    (H : C(unitInterval × BoundaryS1, M)) (G : C(ClosedD2, M))
    (hboundary : ∀ z, G (boundaryS1ToD2 z) = H (1, z)) :
    ∃ F : C(ClosedD2, M),
      (∀ z, F (boundaryS1ToD2 z) = H (0, z)) ∧
      range F ⊆ range G ∪ range H := by
  classical
  let A : Set ClosedD2 := {x | ‖x.1‖ ≤ 1 / 2}
  let B : Set ClosedD2 := {x | 1 / 2 ≤ ‖x.1‖}
  let disk (x : A) : ClosedD2 := ⟨(2 : ℝ) • x.1.1, mem_closedBall_zero_iff.mpr (by
    have hx : ‖x.1.1‖ ≤ 1 / 2 := x.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith)⟩
  have hn (x : B) : 0 < ‖x.1.1‖ := lt_of_lt_of_le (by norm_num) x.2
  let dir (x : B) : BoundaryS1 := ⟨‖x.1.1‖⁻¹ • x.1.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hn x)),
      inv_mul_cancel₀ (hn x).ne']⟩
  let time (x : B) : unitInterval := ⟨2 - 2 * ‖x.1.1‖, by
    have hx : 1 / 2 ≤ ‖x.1.1‖ := x.2
    exact ⟨by linarith [norm_le_one_of_closedD2 x.1], by linarith⟩⟩
  have hAB' (x : ClosedD2) (hx : x ∉ A) : x ∈ B :=
    le_of_lt (lt_of_not_ge (show ¬ ‖x.1‖ ≤ 1 / 2 from hx))
  let f (x : ClosedD2) : M :=
    if hx : x ∈ A then G (disk ⟨x, hx⟩)
    else H (time ⟨x, hAB' x hx⟩, dir ⟨x, hAB' x hx⟩)
  have hfA (x : A) : f x.1 = G (disk x) := dite_eq_left x.2
  have hfB (x : B) : f x.1 = H (time x, dir x) := by
    by_cases hx : x.1 ∈ A
    · have he : ‖x.1.1‖ = 1 / 2 := le_antisymm hx x.2
      have hd : disk ⟨x.1, hx⟩ = boundaryS1ToD2 (dir x) := by
        apply Subtype.ext
        change (2 : ℝ) • x.1.1 = ‖x.1.1‖⁻¹ • x.1.1
        rw [he]
        norm_num
      have ht : time x = 1 := by
        apply Subtype.ext
        change 2 - 2 * ‖x.1.1‖ = 1
        rw [he]
        norm_num
      rw [hfA ⟨x.1, hx⟩, hd, hboundary, ht]
    · exact dite_eq_right hx
  have hf : Continuous f := by
    have hAB : A ∪ B = univ := eq_univ_of_forall fun x => le_total ‖x.1‖ (1 / 2)
    have hd : Continuous disk := ((continuous_subtype_val.comp continuous_subtype_val).const_smul
      (2 : ℝ)).subtype_mk _
    have hval : Continuous (fun x : B => x.1.1) := continuous_subtype_val.comp continuous_subtype_val
    have hu : Continuous dir := ((hval.norm.inv₀ (fun x => (hn x).ne')).smul hval).subtype_mk _
    have ht : Continuous time := by
      apply Continuous.subtype_mk
      exact continuous_const.sub (continuous_const.mul hval.norm)
    have hA : ContinuousOn f A := continuousOn_iff_continuous_domRestrict.2
      ((G.continuous.comp hd).congr (fun x => (hfA x).symm))
    have hB : ContinuousOn f B := continuousOn_iff_continuous_domRestrict.2
      ((H.continuous.comp (ht.prodMk hu)).congr (fun x => (hfB x).symm))
    exact continuousOn_univ.1 (hAB ▸ hA.union_of_isClosed hB
      (isClosed_le continuous_subtype_val.norm continuous_const)
      (isClosed_le continuous_const continuous_subtype_val.norm))
  refine ⟨⟨f, hf⟩, ?_, ?_⟩
  · intro z
    have hz : ‖(boundaryS1ToD2 z).1‖ = 1 := norm_eq_one_of_boundaryS1 z
    let x : B := ⟨boundaryS1ToD2 z, by change 1 / 2 ≤ ‖(boundaryS1ToD2 z).1‖; rw [hz]; norm_num⟩
    have ht : time x = 0 := by
      apply Subtype.ext
      change 2 - 2 * ‖(boundaryS1ToD2 z).1‖ = 0
      rw [hz]
      norm_num
    have hd : dir x = z := by
      apply Subtype.ext
      change ‖(boundaryS1ToD2 z).1‖⁻¹ • z.1 = z.1
      rw [hz, inv_one, one_smul]
    change f x.1 = _
    rw [hfB, ht, hd]
  · rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ A
    · exact Or.inl ⟨disk ⟨x, hx⟩, (hfA ⟨x, hx⟩).symm⟩
    · let y : B := ⟨x, hAB' x hx⟩
      exact Or.inr ⟨(time y, dir y), (hfB y).symm⟩

private theorem exists_radial_control_coarsening {N : Type*} [TopologicalSpace N]
    (e : N ≃ₜ Euc4) (b : N → HalfLine) (hb : IsProperMap b) :
    ∃ τ : HalfLine → HalfLine, LipschitzWith 1 τ ∧ IsProperMap τ ∧
      ∀ x y, ‖e x‖ ≤ ‖e y‖ → (τ (b x)).1 ≤ (τ (b y)).1 + 2 := by
  classical
  let I (t : ℝ) : Set HalfLine := {x | x.1 ≤ t}
  have hI (t : ℝ) : IsCompact (I t) := by
    have he : (Subtype.val : HalfLine → ℝ) '' I t = Icc 0 t := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, hy⟩
      · intro hx
        exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
    exact Topology.IsInducing.subtypeVal'.isCompact_iff.mpr (he.symm ▸ isCompact_Icc)
  have hex (t : ℝ) : ∃ B : ℝ, ∀ x y, (b y).1 ≤ t → ‖e x‖ ≤ ‖e y‖ → (b x).1 ≤ B := by
    obtain ⟨m, hm⟩ := ((hb.isCompact_preimage (hI t)).image e.continuous.norm).bddAbove
    have hc := ((isCompact_closedBall (0 : Euc4) m).image e.symm.continuous).image
      (continuous_subtype_val.comp hb.continuous)
    obtain ⟨B, hB⟩ := hc.bddAbove
    exact ⟨B, fun x y hy hxy => hB (mem_image_of_mem _ ⟨e x,
      mem_closedBall_zero_iff.mpr (hxy.trans (hm (mem_image_of_mem _ hy))), e.symm_apply_apply x⟩)⟩
  choose B hB using hex
  let a : ℕ → ℝ := Nat.rec 0 (fun n u => max (u + 1) (B (n + u)))
  have ha0 : a 0 = 0 := rfl
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun n =>
    lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  let F (x : HalfLine) : HalfLine := ⟨x.1 + controlGridInterpolation a x.1, by
    have ha0' : 0 ≤ a ⌊x.1⌋₊ := ha0.ge.trans (ha.monotone (Nat.zero_le _))
    have h := controlGridInterpolation_bounds ha.monotone (Nat.floor_le x.2) (Nat.lt_floor_add_one x.1).le
    exact add_nonneg x.2 (ha0'.trans h.1)⟩
  have hF : Continuous F := (continuous_subtype_val.add (continuous_controlGridInterpolation a)).subtype_mk _
  have hFm := strictMono_controlGridInterpolation ha
  have hFs : StrictMono F := fun x y h =>
    (show (F x).1 < (F y).1 from add_lt_add (show x.1 < y.1 from h) (hFm h))
  let natPoint (n : ℕ) : HalfLine := ⟨n, Nat.cast_nonneg _⟩
  have hnode (n : ℕ) : (F (natPoint n)).1 = n + a n := by
    change (n : ℝ) + controlGridInterpolation a n = _
    rw [controlGridInterpolation_eq a le_rfl (le_add_of_nonneg_right zero_le_one)]
    ring
  have hsurj : Surjective F := by
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt x.1
    have hpre : IsPreconnected (range fun s : HalfLine => (F s).1) := by
      let : PreconnectedSpace HalfLine := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
      rw [← image_univ]
      exact isPreconnected_univ.image _ (continuous_subtype_val.comp hF).continuousOn
    have hlo : (F (natPoint 0)).1 ≤ x.1 := by rw [hnode, ha0, Nat.cast_zero, add_zero]; exact x.2
    have hhi : x.1 ≤ (F (natPoint n)).1 := by
      rw [hnode]
      exact hn.le.trans (le_add_of_nonneg_right (ha0.ge.trans (ha.monotone (Nat.zero_le _))))
    obtain ⟨y, hy⟩ := hpre.Icc_subset (mem_range_self (natPoint 0)) (mem_range_self (natPoint n)) ⟨hlo, hhi⟩
    exact ⟨y, Subtype.ext hy⟩
  let o : HalfLine ≃o HalfLine := StrictMono.orderIsoOfSurjective F hFs hsurj
  let τ : HalfLine → HalfLine := o.symm
  have hl (x y : HalfLine) (hxy : x ≤ y) : (τ y).1 - (τ x).1 ≤ y.1 - x.1 := by
    have h := hFm.monotone (o.symm.monotone hxy)
    have hx : (τ x).1 + controlGridInterpolation a (τ x).1 = x.1 :=
      congrArg Subtype.val (o.apply_symm_apply x)
    have hy : (τ y).1 + controlGridInterpolation a (τ y).1 = y.1 :=
      congrArg Subtype.val (o.apply_symm_apply y)
    change controlGridInterpolation a (τ x).1 ≤ controlGridInterpolation a (τ y).1 at h
    linarith
  have hτ : LipschitzWith 1 τ := LipschitzWith.mk_one fun x y => by
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    rcases le_total x y with h | h
    · have h' : (τ x).1 ≤ (τ y).1 := o.symm.monotone h
      rw [abs_of_nonpos (sub_nonpos.mpr h'), abs_of_nonpos (sub_nonpos.mpr (show x.1 ≤ y.1 from h))]
      linarith [hl x y h]
    · have h' : (τ y).1 ≤ (τ x).1 := o.symm.monotone h
      rw [abs_of_nonneg (sub_nonneg.mpr h'), abs_of_nonneg (sub_nonneg.mpr (show y.1 ≤ x.1 from h))]
      exact hl y x h
  have hτp : IsProperMap τ := isProperMap_iff_isCompact_preimage.2 ⟨hτ.continuous, fun K hK => by
    have he : τ ⁻¹' K = F '' K := by
      ext x
      constructor
      · intro hx
        exact ⟨τ x, hx, o.apply_symm_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        change o.symm (o y) ∈ K
        rwa [o.symm_apply_apply]
    rw [he]
    exact hK.image hF⟩
  refine ⟨τ, hτ, hτp, fun x y hxy => ?_⟩
  let n := ⌊(τ (b y)).1⌋₊
  have hn : (n : ℝ) ≤ (τ (b y)).1 := Nat.floor_le (τ (b y)).2
  have hn' : (τ (b y)).1 ≤ ((n + 1 : ℕ) : ℝ) := by
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hy : (b y).1 ≤ ((n + 1 : ℕ) : ℝ) + a (n + 1) := by
    rw [← hnode]
    exact show b y ≤ o (natPoint (n + 1)) from
      (o.symm_apply_le.mp (show τ (b y) ≤ natPoint (n + 1) from hn'))
  have hx := hB _ x y hy hxy
  have hax : B (((n + 1 : ℕ) : ℝ) + a (n + 1)) ≤ a (n + 2) := le_max_right _ _
  have hxn : (τ (b x)).1 ≤ ((n + 2 : ℕ) : ℝ) := by
    change o.symm (b x) ≤ natPoint (n + 2)
    apply o.symm_apply_le.mpr
    change (b x).1 ≤ (F (natPoint (n + 2))).1
    rw [hnode]
    exact (hx.trans hax).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  push_cast at hxn
  linarith

private theorem exists_controlled_shell_disc {N : Type*} [TopologicalSpace N]
    (e : N ≃ₜ Euc4) (b : N → HalfLine)
    (hrad : ∀ x y, ‖e x‖ ≤ ‖e y‖ → (b x).1 ≤ (b y).1 + 2)
    (β : C(BoundaryS1, N)) :
    ∃ J : C(ClosedD2, N), (∀ z, J (boundaryS1ToD2 z) = β z) ∧
      ∀ u : ClosedD2, ∃ z : BoundaryS1, |(b (J u)).1 - (b (β z)).1| ≤ 2 := by
  let γE : C(BoundaryS1, Euc4) := ⟨fun z => e (β z), e.continuous.comp β.continuous⟩
  let : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hrank : 1 < Module.rank ℝ (Euc 2) := by
    rw [← Module.finrank_eq_rank (R := ℝ) (M := Euc 2), finrank_euclideanSpace_fin]
    norm_num
  have hpc : IsPathConnected (sphere (0 : Euc 2) 1) :=
    isPathConnected_sphere hrank 0 zero_le_one
  let : PathConnectedSpace BoundaryS1 := isPathConnected_iff_pathConnectedSpace.mp hpc
  let f (z : BoundaryS1) := ‖γE z‖
  have hf : Continuous f := γE.continuous.norm
  have hcomp : IsCompact (range f) := isCompact_range hf
  obtain ⟨z₀, hz₀⟩ := hpc.nonempty
  have hne : (range f).Nonempty :=
    ⟨f ⟨z₀, hz₀⟩, mem_range_self (⟨z₀, hz₀⟩ : BoundaryS1)⟩
  have hpre : IsPreconnected (range f) := by
    rw [← image_univ]
    exact isPreconnected_univ.image f hf.continuousOn
  obtain ⟨_, ⟨zmin, rfl⟩, hmin⟩ := hcomp.exists_isMinOn hne continuousOn_id
  obtain ⟨_, ⟨zmax, rfl⟩, hmax⟩ := hcomp.exists_isMaxOn hne continuousOn_id
  obtain ⟨Ge, he, hshell⟩ := euc4_shell_loop_extends γE
    (fun z => hmin (mem_range_self z)) (fun z => hmax (mem_range_self z))
  let J : C(ClosedD2, N) := ⟨fun u => e.symm (Ge u), e.symm.continuous.comp Ge.continuous⟩
  refine ⟨J, fun z => ?_, fun u => ?_⟩
  · change e.symm (Ge (boundaryS1ToD2 z)) = _
    rw [he]
    exact e.symm_apply_apply (β z)
  · have hu : ‖Ge u‖ ∈ Icc (f zmin) (f zmax) := hshell u
    obtain ⟨z, hz⟩ := hpre.Icc_subset (mem_range_self zmin) (mem_range_self zmax) hu
    have hrel : ‖e (β z)‖ = ‖e (J u)‖ := by
      change ‖γE z‖ = ‖e (e.symm (Ge u))‖
      rw [e.apply_symm_apply]
      exact hz
    have h₁ := hrad (β z) (J u) hrel.le
    have h₂ := hrad (J u) (β z) hrel.ge
    exact ⟨z, abs_le.mpr ⟨by linarith, by linarith⟩⟩

section ControlledMiddle

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius} (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ)
  {M N : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc4 M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace Euc4 N]
  {c₂ c₃ : ℕ → ℕ}
  (R : Regular23HandleCobordism5D (CappedCylinder U) P M N (Σ n, Fin (c₂ n)) (Σ n, Fin (c₃ n)))

private abbrev midBase (x : M) : HalfLine := Wctrl.r (R.hi.botEmb x).1

private abbrev topBase (x : N) : HalfLine := Wctrl.r (R.hi.collarHiHomeo.symm (x, 0)).1.1

private theorem proper_zero_slice (X : Type*) [TopologicalSpace X] :
    IsProperMap (fun x : X => (x, (0 : unitInterval))) := by
  refine Topology.IsClosedEmbedding.isProperMap ⟨isEmbedding_prodMkLeft _, ?_⟩
  have h : range (fun x : X => (x, (0 : unitInterval))) = Prod.snd ⁻¹' {0} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      rfl
    · intro hy
      exact ⟨y.1, Prod.ext rfl (mem_singleton_iff.mp hy).symm⟩
  rw [h]
  exact isClosed_singleton.preimage continuous_snd

omit [SecondCountableTopology P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
private theorem proper_midBase : IsProperMap (midBase Wctrl R) := by
  have hW := isProperMap_iff_tendsto_cocompact.2 ⟨Wctrl.continuous_r, Wctrl.proper_r⟩
  have hslice : IsProperMap (fun x : M => (x, (0 : unitInterval))) :=
    proper_zero_slice M
  have h := R.C.isClosed_upper.isClosedEmbedding_subtypeVal.isProperMap.comp
    (R.U_bot.isClosed_uCol.isClosedEmbedding_subtypeVal.isProperMap.comp
      (R.U_bot.uColHomeo.symm.isProperMap.comp hslice))
  have he : (fun x : M => (R.hi.botEmb x).1) =
      fun x => (R.U_bot.uColHomeo.symm (x, 0)).1.1 := funext fun x =>
    congrArg Subtype.val (R.hi_bot_eq x)
  exact hW.comp (he.symm ▸ h)

omit [SecondCountableTopology P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
private theorem proper_topBase : IsProperMap (topBase Wctrl R) := by
  have hW := isProperMap_iff_tendsto_cocompact.2 ⟨Wctrl.continuous_r, Wctrl.proper_r⟩
  have hslice : IsProperMap (fun x : N => (x, (0 : unitInterval))) :=
    proper_zero_slice N
  exact hW.comp (R.C.isClosed_upper.isClosedEmbedding_subtypeVal.isProperMap.comp
    (R.hi.isClosed_collarHi.isClosedEmbedding_subtypeVal.isProperMap.comp
      (R.hi.collarHiHomeo.symm.isProperMap.comp hslice)))

omit [SecondCountableTopology P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [LocallyCompactSpace P] in
private theorem middle_image_unit (j : Σ n, Fin (c₃ n)) {x : M}
    (hx : x ∈ middleTube R j '' {p | ‖p.1.1‖ ≤ 1}) :
    ∃ q : ModelAttach3, x = (R.hi.attach3 j q).1 := by
  obtain ⟨p, hp, rfl⟩ := hx
  let cap := modelH3ToDiskCap (R.hi_r₀_pos j)
  let a : unitDisk 3 × unitDisk 2 :=
    (⟨p.2.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp p.2.2).le⟩,
      ⟨p.1.1, mem_closedBall_zero_iff.mpr hp⟩)
  let h := cap.symm a
  have hA : h.1 ∈ ModelAttach3 := by
    rw [← modelH3ToDiskCap_mem_ModelAttach3 (R.hi_r₀_pos j) h]
    exact (congrArg (fun z : unitDisk 3 × unitDisk 2 => z.1.1) (cap.apply_symm_apply a)).symm ▸ p.2.2
  refine ⟨⟨h.1, hA⟩, ?_⟩
  rw [R.hiAtt_eq_hiTube]
  apply congrArg (R.hiTube j)
  apply Prod.ext <;> apply Subtype.ext
  · exact (congrArg (fun z : unitDisk 3 × unitDisk 2 => z.1.1) (cap.apply_symm_apply a)).symm
  · exact (congrArg (fun z : unitDisk 3 × unitDisk 2 => z.2.1) (cap.apply_symm_apply a)).symm

omit [SecondCountableTopology P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [LocallyCompactSpace P] in
private theorem middle_interior_contains_attach (j : Σ n, Fin (c₃ n)) (q : ModelAttach3)
    (hq : q.1 ∉ ModelBelt3) :
    (R.hi.attach3 j q).1 ∈ middleTube R j '' {p | ‖p.1.1‖ < 1} := by
  let a := modelH3ToDiskCap (R.hi_r₀_pos j) ⟨q.1, q.2.1⟩
  have hn : ‖a.2.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp a.2.2) fun he =>
    hq ((modelH3ToDiskCap_mem_ModelBelt3 (R.hi_r₀_pos j) ⟨q.1, q.2.1⟩).mp
      (mem_sphere_zero_iff_norm.mpr he))
  let p : closedBall (0 : Euc 2) 2 × unitSphere 3 :=
    (⟨a.2.1, mem_closedBall_zero_iff.mpr (hn.le.trans (by norm_num))⟩,
      ⟨a.1.1, (modelH3ToDiskCap_mem_ModelAttach3 (R.hi_r₀_pos j) ⟨q.1, q.2.1⟩).mpr q.2⟩)
  exact ⟨p, hn, (R.hiAtt_eq_hiTube j q).symm⟩

omit [SecondCountableTopology P] [LocallyCompactSpace P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
private theorem top_interior_image (j : Σ n, Fin (c₃ n)) :
    middleLevelBeltTube5D R j '' {p | ‖p.1.1‖ < 1} =
      R.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [middleLevelBeltTube5D_le_one R j p hp.le]
    let a : unitDisk 3 × unitDisk 2 :=
      (⟨p.1.1, mem_closedBall_zero_iff.mpr hp.le⟩,
        ⟨p.2.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp p.2.2).le⟩)
    let cap := modelH3ToDiskCap (R.hi_r₀_pos j)
    let q := cap.symm a
    have hq : q.1 ∈ ModelBelt3 := by
      rw [← modelH3ToDiskCap_mem_ModelBelt3 (R.hi_r₀_pos j) q, cap.apply_symm_apply]
      exact p.2.2
    refine ⟨⟨q.1, hq⟩, ?_, rfl⟩
    intro h
    have he := (modelH3ToDiskCap_mem_ModelAttach3 (R.hi_r₀_pos j) q).mpr h
    change (cap q).1.1 ∈ unitSphere 3 at he
    rw [cap.apply_symm_apply] at he
    exact (ne_of_lt hp) (mem_sphere_zero_iff_norm.mp he)
  · rintro ⟨q, hq, rfl⟩
    let h : ModelH3 := ⟨q.1, q.2.1⟩
    let cap := modelH3ToDiskCap (R.hi_r₀_pos j)
    let d := cap h
    have hu : d.2.1 ∈ unitSphere 2 :=
      (modelH3ToDiskCap_mem_ModelBelt3 (R.hi_r₀_pos j) h).mpr q.2
    have hn : ‖d.1.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp d.1.2) fun he =>
      hq ((modelH3ToDiskCap_mem_ModelAttach3 (R.hi_r₀_pos j) h).mp (mem_sphere_zero_iff_norm.mpr he))
    let p : closedBall (0 : Euc 3) 2 × unitSphere 2 :=
      (⟨d.1.1, mem_closedBall_zero_iff.mpr (hn.le.trans (by norm_num))⟩, ⟨d.2.1, hu⟩)
    have hp : ‖p.1.1‖ < 1 := hn
    refine ⟨p, hp, (middleLevelBeltTube5D_le_one R j p hp.le).trans ?_⟩
    have he : (cap.symm d).1 = q.1 := congrArg Subtype.val (cap.symm_apply_apply h)
    exact congrArg (R.hiBelt3 j) (Subtype.ext he)

set_option maxHeartbeats 1000000 in
/-- A proper base control obtained by monotonically coarsening the slab radius admits
a uniform loop-filling bound. The coarsening is nonexpanding on all slab radii. -/
theorem exists_middleLevel_const_loop_filling_5d (ctrl : Regular23SlabControl5D Wctrl R)
    (eTop : N ≃ₜ Euc4) :
    ∃ r_base : M → HalfLine,
      Continuous r_base ∧ Tendsto r_base (cocompact M) (cocompact HalfLine) ∧
      (∀ x y, dist (r_base x) (r_base y) ≤ dist (midBase Wctrl R x) (midBase Wctrl R y)) ∧
      ∀ γ : C(BoundaryS1, M), ∃ G : C(ClosedD2, M),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1,
          |(r_base (G u)).1 - (r_base (γ z)).1| ≤ 4 * (ctrl.K : ℝ) + 2 := by
  classical
  let H := R
  obtain ⟨τ, hτ, hτp, hrad⟩ := exists_radial_control_coarsening eTop (topBase Wctrl R)
    (proper_topBase Wctrl R)
  let r := τ ∘ midBase Wctrl R
  let b := τ ∘ topBase Wctrl R
  let K : ℝ := ctrl.K
  have hK : 0 ≤ K := Nat.cast_nonneg ctrl.K
  have hp := isProperMap_iff_tendsto_cocompact.1 (hτp.comp (proper_midBase Wctrl R))
  have hτle (x y : HalfLine) : |(τ x).1 - (τ y).1| ≤ |x.1 - y.1| := by
    simpa only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] using hτ.dist_le_mul x y
  refine ⟨r, hp.1, hp.2, fun x y => ?_, ?_⟩
  · change dist (τ (midBase Wctrl R x)) (τ (midBase Wctrl R y)) ≤ _
    simpa only [NNReal.coe_one, one_mul] using hτ.dist_le_mul (midBase Wctrl R x) (midBase Wctrl R y)
  have hflow (v : _) : b (R.hiFlow v).1 = r v.1 :=
    congrArg (fun w : R.C.upper => τ (Wctrl.r w.1)) (R.hiFlow_collar v)
  have hmid (j : Σ n, Fin (c₃ n)) {x : M}
      (hx : x ∈ middleTube H j '' {p | ‖p.1.1‖ ≤ 1}) :
      |(midBase Wctrl R x).1 - (j.1 : ℝ)| ≤ K := by
    obtain ⟨q, rfl⟩ := middle_image_unit R j hx
    change |(Wctrl.r (R.hi.botEmb (R.hi.attach3 j q).1).1).1 - (j.1 : ℝ)| ≤ K
    rw [R.hi.botEmb_attach3]
    exact ctrl.h3_ctrl j ⟨q.1, q.2.1⟩
  have htop (j : Σ n, Fin (c₃ n)) {x : N}
      (hx : x ∈ range (R.hiBelt3 j)) : |(topBase Wctrl R x).1 - (j.1 : ℝ)| ≤ K := by
    obtain ⟨q, rfl⟩ := hx
    change |(Wctrl.r (R.hi.collarHiHomeo.symm (R.hiBelt3 j q, 0)).1.1).1 - (j.1 : ℝ)| ≤ K
    rw [R.hiBelt3_collar]
    exact ctrl.h3_ctrl j ⟨q.1, q.2.1⟩
  have hdiam (x y v : ℝ) (hx : |x - v| ≤ K) (hy : |y - v| ≤ K) : |x - y| ≤ 2 * K := by
    rw [abs_le] at hx hy ⊢
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  intro γ
  obtain ⟨L, hL₀, hL₁, hLtrack⟩ := push_middle_loop H γ (R := 1) le_rfl (by norm_num)
  have hLclose (t : unitInterval) (z : BoundaryS1) :
      |(r (L (t, z))).1 - (r (γ z)).1| ≤ 2 * K := by
    rcases hLtrack t z with h | ⟨j, h₁, h₂⟩
    · rw [h, sub_self, abs_zero]
      positivity
    · exact (hτle _ _).trans (hdiam _ _ _ (hmid j h₂) (hmid j h₁))
  let A : Set M :=
    (⋃ j, (fun q : ModelAttach3 => (R.hi.attach3 j q).1) '' {q | q.1 ∉ ModelBelt3})ᶜ
  let B : Set N := (⋃ j, R.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ
  have hA (z : BoundaryS1) : L (1, z) ∈ A := by
    intro h
    obtain ⟨j, q, hq, he⟩ := mem_iUnion.mp h
    exact hL₁ z j (he ▸ middle_interior_contains_attach R j q hq)
  let v (z : BoundaryS1) : A := ⟨L (1, z), hA z⟩
  let β : C(BoundaryS1, N) :=
    ⟨fun z => (R.hiFlow (v z)).1,
      continuous_subtype_val.comp (R.hiFlow.continuous.comp
        ((L.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _))⟩
  obtain ⟨J, hJ, hJclose⟩ := exists_controlled_shell_disc eTop b hrad β
  obtain ⟨Q, -, hQ₁, hQfix, hQtrack⟩ := push_top_disc H J (R := 1) le_rfl (by norm_num)
  have hQdom (u : ClosedD2) : Q (1, u) ∈ B := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact hQ₁ u j ((top_interior_image R j).symm ▸ hj)
  let q (u : ClosedD2) : B := ⟨Q (1, u), hQdom u⟩
  have hQb (z : BoundaryS1) : q (boundaryS1ToD2 z) = R.hiFlow (v z) := by
    apply Subtype.ext
    change Q (1, boundaryS1ToD2 z) = β z
    have hfix (j) : J (boundaryS1ToD2 z) ∉ middleLevelBeltTube5D H j '' {p | ‖p.1.1‖ < 1} := by
      intro hj
      rw [hJ z] at hj
      exact (R.hiFlow (v z)).2 (mem_iUnion.mpr ⟨j, top_interior_image R j ▸ hj⟩)
    rw [hQfix 1 _ hfix, hJ]
  let F₀ : C(ClosedD2, M) := ⟨fun u => (R.hiFlow.symm (q u)).1,
    continuous_subtype_val.comp (R.hiFlow.symm.continuous.comp
      ((Q.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _))⟩
  have hF₀ (z : BoundaryS1) : F₀ (boundaryS1ToD2 z) = L (1, z) := by
    change (R.hiFlow.symm (q (boundaryS1ToD2 z))).1 = _
    rw [hQb, R.hiFlow.symm_apply_apply]
  have hQclose (u : ClosedD2) : |(b (Q (1, u))).1 - (b (J u)).1| ≤ 2 * K := by
    rcases hQtrack 1 u with h | ⟨j, h₁, h₂⟩
    · rw [h, sub_self, abs_zero]
      positivity
    · exact (hτle _ _).trans (hdiam _ _ _
        (htop j (top_closed_unit_image H j ▸ h₂)) (htop j (top_closed_unit_image H j ▸ h₁)))
  obtain ⟨F, hF, hFr⟩ := paste_loop_homotopy L F₀ hF₀
  refine ⟨F, fun z => (hF z).trans (hL₀ z), fun u => ?_⟩
  rcases hFr (mem_range_self u) with ⟨w, hw⟩ | ⟨⟨t, z⟩, hz⟩
  · obtain ⟨z, hz⟩ := hJclose w
    have h₁ := hQclose w
    have h₂ := hLclose 1 z
    have hFcontrol : r (F u) = b (Q (1, w)) := by
      rw [← hw]
      change r (R.hiFlow.symm (q w)).1 = b (q w).1
      rw [← hflow (R.hiFlow.symm (q w)), R.hiFlow.apply_symm_apply]
    have hbcontrol : b (β z) = r (L (1, z)) := hflow (v z)
    rw [← hbcontrol] at h₂
    rw [hFcontrol]
    refine ⟨z, ?_⟩
    rw [abs_le] at h₁ h₂ hz ⊢
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, hz.1, hz.2]
  · exact ⟨z, hz ▸ (hLclose t z).trans (by linarith)⟩

/-- Arbitrary DET scales with the exact Step 3 filling clause and both chain
diameter bounds on all sets of bounded original slab-control diameter. -/
theorem exists_rescaled_middleLevel_loop_filling_for_step3_5d
    (ctrl : Regular23SlabControl5D Wctrl R) (eTop : N ≃ₜ Euc4)
    (C_extra : ℝ) (δ_det : ControlRadius) :
    ∃ r : M → HalfLine, Continuous r ∧ Tendsto r (cocompact M) (cocompact HalfLine) ∧
      (∀ γ : C(BoundaryS1, M), ∃ G : C(ClosedD2, M),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1,
          dist (r (G u)) (r (γ z)) <
            min (chainControlRadius δ_det 4 (by omega) (r (G u)))
              (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r (G u)))) ∧
      ∀ x y : M, |regular23UpperMiddleRadius (Wctrl := Wctrl) R x -
        regular23UpperMiddleRadius (Wctrl := Wctrl) R y| ≤ C_extra →
        (dist (r x) (r y) < min (chainControlRadius δ_det 4 (by omega) (r x))
          (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r x))) ∧
        dist (r x) (r y) < step3CollarRadius δ_det (r x) := by
  obtain ⟨r_base, hr, hp, hnonexp, hfill⟩ :=
    exists_middleLevel_const_loop_filling_5d Wctrl R ctrl eTop
  let C := max C_extra (4 * (ctrl.K : ℝ) + 2)
  have hC : 0 < C := lt_of_lt_of_le
    (show (0 : ℝ) < 4 * (ctrl.K : ℝ) + 2 by positivity) (le_max_right _ _)
  obtain ⟨r, -, hrc, hrp, hpair⟩ := exists_proper_controlRescaling_for_step3 r_base hr hp C hC δ_det
  refine ⟨r, hrc, hrp, ?_, ?_⟩
  · intro γ
    obtain ⟨G, hG, hnear⟩ := hfill γ
    refine ⟨G, hG, fun u => ?_⟩
    obtain ⟨z, hz⟩ := hnear u
    exact ⟨z, (hpair _ _ (hz.trans (le_max_right _ _))).1⟩
  · intro x y h
    apply hpair
    have hb := hnonexp x y
    rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq] at hb
    exact hb.trans (h.trans (le_max_left _ _))

end ControlledMiddle

#print axioms exists_proper_controlRescaling_of_const_bound
#print axioms exists_proper_controlRescaling_for_step3
#print axioms middleLevelBeltTube5D
#print axioms exists_loop_push_off_attach_tubes_5d
#print axioms exists_disc_push_off_belt_tubes_5d
#print axioms exists_middleLevel_const_loop_filling_5d
#print axioms exists_rescaled_middleLevel_loop_filling_for_step3_5d

end Poincare4DModern.Outer
