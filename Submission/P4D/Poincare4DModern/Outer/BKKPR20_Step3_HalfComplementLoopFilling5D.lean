import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_FingerMoveDuals5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Chapter 20 Step 3 — Simultaneous Controlled Loop Filling in BOTH Half-Complements
`M_mid \ T` and `M_mid \ S` (`BKKPR20_Step3_HalfComplementLoopFilling5D`)

This module formalizes **Part 3 of Seam 4 P0 #7** (BKKPR Ch. 20 pp. 285–286 / FQ §7.3.1):
for a 5D regular 2/3-handle cobordism `R` on `CappedCylinder U` with slab control `ctrl`
and bottom homotopy control `hL₀_track`, constructs a single proper continuous control map
`r : M_mid → HalfLine` at arbitrary DET scale `δ_det : ControlRadius` that simultaneously
provides controlled loop filling in:
1. the full middle level `M_mid`,
2. the upper half-complement `M_mid \ T` (avoiding all 3-handle attaching 2-spheres `R.hiTube j (θ, 0)`),
3. the lower half-complement `M_mid \ S` (avoiding all 2-handle belt 2-spheres `R.loTube i (0, θ)`),
while shrinking all sets of bounded original `regular23UpperMiddleRadius` diameter below both
`min (chainControlRadius δ_det 4) (chainControlRadius (step3CollarRadius δ_det) 4)` and
`step3CollarRadius δ_det`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology BigOperators Manifold ContDiff

/-! ## Section 1 — General Topological Helpers (Radial Core-Complement Pushout, Tube Push-Off, Pasting) -/

section Helpers

private theorem exists_approx_small_dim {X E : Type*} [MetricSpace X] [CompactSpace X]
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

private theorem exists_radial_push_out {X : Type*} [MetricSpace X] [CompactSpace X]
    {n : ℕ} (hdim : dimH (univ : Set X) < n)
    (f : X → Euc n) (hf : Continuous f)
    {R : ℝ} (hR : 1 ≤ R) :
    ∃ g : X → Euc n, Continuous g ∧
      (∀ x, R ≤ ‖g x‖) ∧ (∀ x, R ≤ ‖f x‖ → g x = f x) ∧
      (∀ x, ‖g x‖ = max R ‖f x‖) := by
  obtain ⟨a, ha, hclose, hdim_a⟩ := exists_approx_small_dim f hf (by norm_num : (0 : ℝ) < 1 / 8)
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

private theorem dimH_closedD2_le' : dimH (univ : Set ClosedD2) ≤ 2 := by
  rw [← (isometry_subtype_coe : Isometry (Subtype.val : ClosedD2 → Euc 2)).dimH_image]
  exact (dimH_mono (subset_univ _)).trans_eq (by
    rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]; norm_num)

private theorem push_off_tubes_general {X Y L ι : Type*} [MetricSpace X] [CompactSpace X]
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
  choose g hg hg_ge hg_fix hg_norm using fun j => exists_radial_push_out (haDim j) (q j) (hq j) hR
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
    · apply Subtype.ext; simp [p, segment, q]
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

private theorem isOpen_disk_sphere_tube' {n m : ℕ} (hd : n + m = 4)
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
      change (e (e.symm (x.1, c u))).1 = x.1
      rw [e.apply_symm_apply]
    · change c.symm (e (e.symm (x.1, c u))).2 = u
      rw [e.apply_symm_apply]
      exact c.left_inv hcu

private theorem paste_loop_homotopy' {M : Type*} [TopologicalSpace M]
    (H : C(unitInterval × BoundaryS1, M)) (G : C(ClosedD2, M))
    (hboundary : ∀ z, G (boundaryS1ToD2 z) = H (1, z)) :
    ∃ F : C(ClosedD2, M),
      (∀ z, F (boundaryS1ToD2 z) = H (0, z)) ∧
      range F ⊆ range G ∪ range H := by
  classical
  let A : Set ClosedD2 := {x | ‖x.1‖ ≤ 1 / 2}
  let B : Set ClosedD2 := {x | 1 / 2 ≤ ‖x.1‖}
  have hA : IsClosed A := isClosed_le continuous_subtype_val.norm continuous_const
  have hB : IsClosed B := isClosed_le continuous_const continuous_subtype_val.norm
  have hAB : A ∪ B = univ := by
    ext x; simp only [A, B, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
  let F : ClosedD2 → M := fun x =>
    if hx : ‖x.1‖ ≤ 1 / 2 then
      G ⟨(2 : ℝ) • x.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
        linarith⟩
    else
      have hpos : 0 < ‖x.1‖ := by linarith [not_le.mp hx]
      H (⟨2 - 2 * ‖x.1‖, by linarith [mem_closedBall_zero_iff.mp x.2], by linarith [not_le.mp hx]⟩,
        ⟨‖x.1‖⁻¹ • x.1, by
          change _ ∈ Metric.sphere _ _
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
            inv_mul_cancel₀ hpos.ne']⟩)
  have hFA (x : ClosedD2) (hx : ‖x.1‖ ≤ 1 / 2) :
      F x = G ⟨(2 : ℝ) • x.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
        linarith⟩ := dite_eq_left hx
  have hFB (x : ClosedD2) (hx : 1 / 2 ≤ ‖x.1‖) :
      F x = H (⟨2 - 2 * ‖x.1‖, by linarith [mem_closedBall_zero_iff.mp x.2], by linarith⟩,
        ⟨‖x.1‖⁻¹ • x.1, by
          change _ ∈ Metric.sphere _ _
          have hpos : 0 < ‖x.1‖ := by linarith
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
            inv_mul_cancel₀ hpos.ne']⟩) := by
    unfold F
    split_ifs with hle
    · have hhalf : ‖x.1‖ = 1 / 2 := le_antisymm hle hx
      have ht : (⟨2 - 2 * ‖x.1‖, by linarith [mem_closedBall_zero_iff.mp x.2], by linarith⟩ : unitInterval) = 1 :=
        Subtype.ext (show 2 - 2 * ‖x.1‖ = 1 by linarith)
      have hz : (⟨(2 : ℝ) • x.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
          linarith⟩ : ClosedD2) =
          boundaryS1ToD2 ⟨‖x.1‖⁻¹ • x.1, by
            change _ ∈ Metric.sphere _ _
            have hpos : 0 < ‖x.1‖ := by linarith
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
              inv_mul_cancel₀ hpos.ne']⟩ := by
        apply Subtype.ext
        change (2 : ℝ) • x.1 = ‖x.1‖⁻¹ • x.1
        rw [hhalf]; norm_num
      rw [ht, hz, hboundary]
    · rfl
  have hcont : Continuous F := by
    rw [← continuousOn_univ, ← hAB]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
    · rw [continuousOn_iff_continuous_domRestrict]
      have hg : Continuous (fun x : A =>
          G ⟨(2 : ℝ) • x.1.1, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
            linarith [show ‖x.1.1‖ ≤ 1 / 2 from x.2]⟩) := by
        have h1 : Continuous (fun x : A => x.1.1) := continuous_subtype_val.comp continuous_subtype_val
        have h2 : Continuous (fun x : A => (⟨(2 : ℝ) • x.1.1, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
            linarith [show ‖x.1.1‖ ≤ 1 / 2 from x.2]⟩ : ClosedD2)) :=
          ((continuous_const (y := (2 : ℝ))).smul h1).subtype_mk _
        exact G.continuous.comp h2
      exact hg.congr fun x => (hFA x.1 x.2).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      have hx_cont : Continuous (fun x : B => x.1.1) := continuous_subtype_val.comp continuous_subtype_val
      have hne : ∀ x : B, ‖x.1.1‖ ≠ 0 := fun x => by linarith [show (1 / 2 : ℝ) ≤ ‖x.1.1‖ from x.2]
      have hh : Continuous (fun x : B =>
          H (⟨2 - 2 * ‖x.1.1‖, by linarith [mem_closedBall_zero_iff.mp x.1.2], by linarith [show (1 / 2 : ℝ) ≤ ‖x.1.1‖ from x.2]⟩,
            ⟨‖x.1.1‖⁻¹ • x.1.1, by
              change _ ∈ Metric.sphere _ _
              have hpos : 0 < ‖x.1.1‖ := by linarith [show (1 / 2 : ℝ) ≤ ‖x.1.1‖ from x.2]
              rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
                inv_mul_cancel₀ hpos.ne']⟩)) :=
        H.continuous.comp
          (((continuous_const.sub (continuous_const.mul hx_cont.norm)).subtype_mk _).prodMk
            (((hx_cont.norm.inv₀ hne).smul hx_cont).subtype_mk _))
      exact hh.congr fun x => (hFB x.1 x.2).symm
  refine ⟨⟨F, hcont⟩, fun z => ?_, ?_⟩
  · have h1 : ‖(boundaryS1ToD2 z).1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    have hhalf : (1 / 2 : ℝ) ≤ ‖(boundaryS1ToD2 z).1‖ := by linarith
    change F (boundaryS1ToD2 z) = H (0, z)
    rw [hFB (boundaryS1ToD2 z) hhalf]
    congr 1; apply Prod.ext <;> apply Subtype.ext
    · change 2 - 2 * ‖(boundaryS1ToD2 z).1‖ = 0; linarith
    · change ‖(boundaryS1ToD2 z).1‖⁻¹ • z.1 = z.1; rw [h1, inv_one, one_smul]
  · rintro _ ⟨x, rfl⟩
    by_cases hx : ‖x.1‖ ≤ 1 / 2
    · exact Or.inl ⟨_, (hFA x hx).symm⟩
    · exact Or.inr ⟨_, (hFB x (le_of_not_ge hx)).symm⟩

/-- **Radial Push-Off Homotopy Strictly Inside the Core Complement (`radial_push_off_core_tubes_4d`)**:
Given a pairwise-disjoint locally finite family of radius-2 tubes `T j : closedBall (0 : Euc 2) 2 × L → Y`
with open interiors `T j '' {‖u‖ < 2}`, and ANY continuous loop `γ : C(BoundaryS1, Y)` avoiding all cores
`T j (0, l)`, produces a homotopy `H : C(unitInterval × BoundaryS1, Y)` that:
1. starts at `γ`,
2. NEVER touches any core `T j (0, l)` at ANY time `t ∈ [0, 1]`,
3. ends completely outside ALL open radius-1 tubes `T j '' {‖u‖ < 1}`, and
4. keeps every moving point inside its own closed radius-1 tube `T j '' {‖u‖ ≤ 1}`! -/
theorem radial_push_off_core_tubes_4d
    {Y L ι : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace L] [CompactSpace L]
    (T : ι → (closedBall (0 : Euc 2) 2 × L) → Y)
    (hT : ∀ j, Continuous (T j)) (hi : ∀ j, Injective (T j))
    (hdisj : Pairwise (Disjoint on fun j => range (T j)))
    (hlf : LocallyFinite (fun j => range (T j)))
    (hopen : ∀ j, IsOpen (T j '' {p | ‖p.1.1‖ < 2}))
    (γ : C(BoundaryS1, Y))
    (havoid : ∀ (z : BoundaryS1) (j : ι) (l : L), γ z ≠ T j (⟨0, by simp⟩, l)) :
    ∃ H : C(unitInterval × BoundaryS1, Y),
      (∀ z, H (0, z) = γ z) ∧
      (∀ t z j l, H (t, z) ≠ T j (⟨0, by simp⟩, l)) ∧
      (∀ z j, H (1, z) ∉ T j '' {p | ‖p.1.1‖ < 1}) ∧
      (∀ t z, H (t, z) = γ z ∨ ∃ j,
        γ z ∈ T j '' {p | ‖p.1.1‖ ≤ 1} ∧ H (t, z) ∈ T j '' {p | ‖p.1.1‖ ≤ 1}) := by
  classical
  let : CompactSpace (closedBall (0 : Euc 2) 2) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let A (j : ι) : Set BoundaryS1 := γ ⁻¹' range (T j)
  have hA (j : ι) : IsClosed (A j) := (isCompact_range (hT j)).isClosed.preimage γ.continuous
  let e (j : ι) := ((hT j).isClosedEmbedding (hi j)).isEmbedding.toHomeomorph
  let c (j : ι) (z : A j) := (e j).symm ⟨γ z.1, z.2⟩
  have hc (j : ι) : Continuous (c j) := (e j).symm.continuous.comp
    ((γ.continuous.comp continuous_subtype_val).subtype_mk _)
  have hTc (j : ι) (z : A j) : T j (c j z) = γ z.1 :=
    congrArg Subtype.val ((e j).apply_symm_apply ⟨γ z.1, z.2⟩)
  have hq_ne (j : ι) (z : A j) : (c j z).1.1 ≠ 0 := by
    intro h0
    have hEq : c j z = (⟨0, by simp⟩, (c j z).2) := Prod.ext (Subtype.ext h0) rfl
    exact havoid z.1 j (c j z).2 ((hTc j z).symm.trans (congrArg (T j) hEq))
  have hq_pos (j : ι) (z : A j) : 0 < ‖(c j z).1.1‖ := norm_pos_iff.mpr (hq_ne j z)
  let scale (j : ι) (t : unitInterval) (z : A j) : ℝ :=
    (1 - t.1) + t.1 * max 1 (1 / ‖(c j z).1.1‖)
  have hscale_ge1 (j : ι) (t : unitInterval) (z : A j) : 1 ≤ scale j t z := by
    have h1 : (1 : ℝ) ≤ max 1 (1 / ‖(c j z).1.1‖) := le_max_left _ _
    dsimp only [scale]; nlinarith [t.2.1, t.2.2]
  have hscale_norm (j : ι) (t : unitInterval) (z : A j) :
      ‖scale j t z • (c j z).1.1‖ = (1 - t.1) * ‖(c j z).1.1‖ + t.1 * max ‖(c j z).1.1‖ 1 := by
    have hp := hq_pos j z
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hscale_ge1 j t z])]
    dsimp only [scale]
    rw [add_mul, mul_assoc, max_mul_of_nonneg _ _ hp.le, one_mul, one_div_mul_cancel hp.ne']
  have hscale_le2 (j : ι) (t : unitInterval) (z : A j) : ‖scale j t z • (c j z).1.1‖ ≤ 2 := by
    rw [hscale_norm]
    have h2 : ‖(c j z).1.1‖ ≤ 2 := mem_closedBall_zero_iff.mp (c j z).1.2
    have hm : max ‖(c j z).1.1‖ 1 ≤ 2 := max_le h2 (by norm_num)
    nlinarith [t.2.1, t.2.2]
  let p (j : ι) (t : unitInterval) (z : A j) : closedBall (0 : Euc 2) 2 × L :=
    (⟨scale j t z • (c j z).1.1, mem_closedBall_zero_iff.mpr (hscale_le2 j t z)⟩, (c j z).2)
  have hp (j : ι) : Continuous (fun w : unitInterval × A j => p j w.1 w.2) := by
    have ht : Continuous (fun w : unitInterval × A j => w.1.1) :=
      continuous_subtype_val.comp continuous_fst
    have hq : Continuous (fun w : unitInterval × A j => (c j w.2).1.1) :=
      continuous_subtype_val.comp ((hc j).fst.comp continuous_snd)
    have hsc : Continuous (fun w : unitInterval × A j => scale j w.1 w.2) :=
      (continuous_const.sub ht).add (ht.mul (continuous_const.max
        (continuous_const.div hq.norm fun w => (hq_pos j w.2).ne')))
    exact (hsc.smul hq).subtype_mk _ |>.prodMk ((hc j).snd.comp continuous_snd)
  have hp₀ (j : ι) (z : A j) : p j 0 z = c j z := by
    apply Prod.ext
    · apply Subtype.ext; simp [p, scale]
    · rfl
  have hp_ge1 (j : ι) (t : unitInterval) (z : A j) (hz : 1 ≤ ‖(c j z).1.1‖) : p j t z = c j z := by
    have hdiv : 1 / ‖(c j z).1.1‖ ≤ 1 := (div_le_one (hq_pos j z)).mpr hz
    have hsc : scale j t z = 1 := by
      dsimp only [scale]; rw [max_eq_left hdiv]; ring
    apply Prod.ext
    · apply Subtype.ext; change scale j t z • (c j z).1.1 = (c j z).1.1; rw [hsc, one_smul]
    · rfl
  let V : unitInterval × BoundaryS1 → Y := fun w =>
    if h : ∃ j, w.2 ∈ A j then T h.choose (p h.choose w.1 ⟨w.2, h.choose_spec⟩) else γ w.2
  have hV (j : ι) (t : unitInterval) (z : A j) : V (t, z.1) = T j (p j t z) := by
    unfold V
    split
    · rename_i h
      have he : h.choose = j := by
        by_contra hn
        exact Set.disjoint_left.mp (hdisj hn) h.choose_spec z.2
      have hsub : (⟨h.choose, h.choose_spec⟩ : {k // z.1 ∈ A k}) = ⟨j, z.2⟩ :=
        Subtype.ext (show h.choose = j from he)
      exact congrArg (fun k : {k // z.1 ∈ A k} => T k.1 (p k.1 t ⟨z.1, k.2⟩)) hsub
    · rename_i h; exact (h ⟨j, z.2⟩).elim
  have houtside (t : unitInterval) (z : BoundaryS1) (hz : ∀ j, γ z ∉ T j '' {p | ‖p.1.1‖ < 1}) :
      V (t, z) = γ z := by
    by_cases h : ∃ j, z ∈ A j
    · obtain ⟨j, hj⟩ := h
      rw [hV j t ⟨z, hj⟩, hp_ge1 j t _ (le_of_not_gt fun hlt =>
        hz j ⟨c j ⟨z, hj⟩, hlt, hTc j ⟨z, hj⟩⟩), hTc]
    · simp [V, h]
  have hcont : Continuous V := by
    let D (j : ι) : Set (unitInterval × BoundaryS1) := Prod.snd ⁻¹' A j
    let B : Set (unitInterval × BoundaryS1) := (⋃ j, (γ ∘ Prod.snd) ⁻¹' (T j '' {p | ‖p.1.1‖ < 2}))ᶜ
    have hD (j : ι) : IsClosed (D j) := (hA j).preimage continuous_snd
    have hB : IsClosed B := (isOpen_iUnion fun j => (hopen j).preimage
      (γ.continuous.comp continuous_snd)).isClosed_compl
    have hlfD : LocallyFinite D := (hlf.preimage_continuous γ.continuous).preimage_continuous continuous_snd
    have hVB : ContinuousOn V B := (γ.continuous.comp continuous_snd).continuousOn.congr fun w hw =>
      houtside w.1 w.2 (fun j h => hw (mem_iUnion.mpr ⟨j, by
        obtain ⟨a, ha, hea⟩ := h
        exact ⟨a, ha.trans (by norm_num : (1 : ℝ) < 2), hea⟩⟩))
    have hVD (j : ι) : ContinuousOn V (D j) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hm : Continuous (fun w : D j => (w.1.1, (⟨w.1.2, w.2⟩ : A j))) :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      exact ((hT j).comp ((hp j).comp hm)).congr (fun w => (hV j w.1.1 ⟨w.1.2, w.2⟩).symm)
    have hcov : (⋃ j, D j) ∪ B = univ := by
      apply eq_univ_of_forall; intro w
      by_cases hw : w ∈ B
      · exact Or.inr hw
      · obtain ⟨j, a, _, he⟩ := mem_iUnion.mp (not_not.mp hw)
        exact Or.inl (mem_iUnion.mpr ⟨j, a, he⟩)
    exact continuousOn_univ.mp (hcov ▸
      (hlfD.continuousOn_iUnion hD hVD).union_of_isClosed hVB (hlfD.isClosed_iUnion hD) hB)
  refine ⟨⟨V, hcont⟩, ?_, ?_, ?_, ?_⟩
  · intro z
    by_cases h : ∃ j, z ∈ A j
    · obtain ⟨j, hj⟩ := h; change V (0, z) = _; rw [hV j 0 ⟨z, hj⟩, hp₀, hTc]
    · simp [V, h]
  · intro t z j l hEq
    by_cases h : ∃ k, z ∈ A k
    · obtain ⟨k, hk⟩ := h
      change V (t, z) = _ at hEq
      rw [hV k t ⟨z, hk⟩] at hEq
      have hkj : k = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne) (mem_range_self _) ⟨_, hEq.symm⟩
      subst k
      have hpinj := congrArg (fun q : closedBall (0 : Euc 2) 2 × L => ‖q.1.1‖) (hi j hEq)
      change ‖scale j t ⟨z, hk⟩ • (c j ⟨z, hk⟩).1.1‖ = ‖(0 : Euc 2)‖ at hpinj
      rw [norm_zero, hscale_norm] at hpinj
      have hpos := hq_pos j ⟨z, hk⟩
      have hm_pos : 0 < max ‖(c j ⟨z, hk⟩).1.1‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hterm1 : 0 ≤ (1 - t.1) * ‖(c j ⟨z, hk⟩).1.1‖ := mul_nonneg (sub_nonneg.mpr t.2.2) hpos.le
      have hterm2 : 0 ≤ t.1 * max ‖(c j ⟨z, hk⟩).1.1‖ 1 := mul_nonneg t.2.1 hm_pos.le
      rcases eq_or_lt_of_le t.2.1 with ht0 | htpos
      · rw [← ht0] at hpinj; linarith
      · have hgt : 0 < t.1 * max ‖(c j ⟨z, hk⟩).1.1‖ 1 := mul_pos htpos hm_pos
        linarith
    · change V (t, z) = _ at hEq; simp only [V, dite_eq_right h] at hEq
      exact havoid z j l hEq
  · intro z j hx
    rcases hx with ⟨u, hu, he⟩
    by_cases h : ∃ k, z ∈ A k
    · obtain ⟨k, hk⟩ := h
      change T j u = V (1, z) at he
      rw [hV k 1 ⟨z, hk⟩] at he
      have hkj : k = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne) (mem_range_self _) ⟨u, he⟩
      subst k
      have hpinj := congrArg (fun q : closedBall (0 : Euc 2) 2 × L => ‖q.1.1‖) (hi j he)
      change ‖u.1.1‖ = ‖scale j (1 : unitInterval) ⟨z, hk⟩ • (c j ⟨z, hk⟩).1.1‖ at hpinj
      rw [hscale_norm] at hpinj
      have h1 : (1 : ℝ) ≤ max ‖(c j ⟨z, hk⟩).1.1‖ 1 := le_max_right _ _
      change ‖u.1.1‖ < 1 at hu
      have : (1 : unitInterval).1 = 1 := rfl
      rw [this] at hpinj; linarith
    · change T j u = V (1, z) at he; simp only [V, dite_eq_right h] at he
      exact h ⟨j, u, he⟩
  · intro t z
    by_cases h : ∃ j, z ∈ A j
    · obtain ⟨j, hj⟩ := h
      let w : A j := ⟨z, hj⟩
      by_cases hz : 1 ≤ ‖(c j w).1.1‖
      · exact Or.inl ((hV j t w).trans (congrArg (T j) (hp_ge1 j t w hz) |>.trans (hTc j w)))
      · have hle : ‖(c j w).1.1‖ ≤ 1 := le_of_not_ge hz
        have hple : ‖(p j t w).1.1‖ ≤ 1 := by
          change ‖scale j t w • (c j w).1.1‖ ≤ 1
          rw [hscale_norm, max_eq_right hle]
          nlinarith [t.2.1, t.2.2]
        exact Or.inr ⟨j, ⟨c j w, hle, hTc j w⟩, ⟨p j t w, hple, (hV j t w).symm⟩⟩
    · exact Or.inl (by simp [V, h])

end Helpers

/-! ## Section 2 — Bottom-Level 2-Handle Attaching Tubes `bottomAttachTube5D` (Mirror of `middleLevelBeltTube5D`) -/

section LowerHalf

variable {W M₀ M N ι κ : Type*} [TopologicalSpace W] [T2Space W]
  [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
  [TopologicalSpace M] [T2Space M] [ChartedSpace Euc4 M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace Euc4 N]

private lemma loTube_mem_loFlowCodom_iff (H : Regular23HandleCobordism5D W M₀ M N ι κ) (i : ι)
    (p : Metric.closedBall (0 : Euc 2) 2 × unitSphere 3) :
    H.loTube i p ∈
      (⋃ k, H.lo.belt2 k '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ ↔ 1 ≤ ‖p.1.1‖ := by
  constructor
  · intro hmem
    by_contra hlt
    push Not at hlt
    let d1 : unitDisk 2 := ⟨p.1.1, mem_closedBall_zero_iff.mpr hlt.le⟩
    let d2 : unitDisk 3 := ⟨p.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p.2.2))⟩
    let qH2 : ModelH2 := (modelH2ToDiskCap (H.lo_r₀_pos i)).symm (d1, d2)
    have hB : qH2.1 ∈ ModelBelt2 := by
      rw [← modelH2ToDiskCap_mem_ModelBelt2 (H.lo_r₀_pos i),
        (modelH2ToDiskCap (H.lo_r₀_pos i)).apply_symm_apply]
      exact p.2.2
    have hnotA : qH2.1 ∉ ModelA2 := by
      rw [← modelH2ToDiskCap_mem_ModelA2 (H.lo_r₀_pos i),
        (modelH2ToDiskCap (H.lo_r₀_pos i)).apply_symm_apply]
      intro h; exact ne_of_lt hlt (mem_sphere_zero_iff_norm.mp h)
    have hEq : H.lo.belt2 i ⟨qH2.1, hB⟩ = H.loTube i p := by
      rw [H.loBelt_eq_loTube i ⟨qH2.1, hB⟩]
      have hsub : (⟨qH2.1, hB.1⟩ : ModelH2) = qH2 := Subtype.ext rfl
      congr 1; apply Prod.ext <;> apply Subtype.ext <;>
        simp only [hsub, qH2, Homeomorph.apply_symm_apply, d1, d2]
    exact hmem (mem_iUnion.mpr ⟨i, ⟨qH2.1, hB⟩, hnotA, hEq⟩)
  · intro hge hmem
    rcases mem_iUnion.mp hmem with ⟨k, q, hnotA, hqEq⟩
    rw [H.loBelt_eq_loTube k q] at hqEq
    have hki : k = i := by
      by_contra hne
      exact Set.disjoint_left.mp (H.disjoint_loTube hne) ⟨_, hqEq⟩ ⟨p, rfl⟩
    subst hki
    have hp := H.injective_loTube k hqEq
    have h1 : ‖(modelH2ToDiskCap (H.lo_r₀_pos k) ⟨q.1, q.2.1⟩).1.1‖ = ‖p.1.1‖ := by
      have hp' := congrArg (fun z : Metric.closedBall (0 : Euc 2) 2 × unitSphere 3 => z.1.1) hp
      exact congrArg norm hp'
    have hle : ‖(modelH2ToDiskCap (H.lo_r₀_pos k) ⟨q.1, q.2.1⟩).1.1‖ ≤ 1 :=
      mem_closedBall_zero_iff.mp (modelH2ToDiskCap (H.lo_r₀_pos k) ⟨q.1, q.2.1⟩).1.2
    have heq1 : ‖(modelH2ToDiskCap (H.lo_r₀_pos k) ⟨q.1, q.2.1⟩).1.1‖ = 1 := le_antisymm hle (h1.symm ▸ hge)
    exact hnotA ((modelH2ToDiskCap_mem_ModelA2 (H.lo_r₀_pos k) ⟨q.1, q.2.1⟩).mp
      (mem_sphere_zero_iff_norm.mpr heq1))

private def loAttach2DiskCap (H : Regular23HandleCobordism5D W M₀ M N ι κ) (i : ι)
    (p : unitDisk 3 × unitSphere 2) : M₀ :=
  let d1 : unitDisk 2 := ⟨p.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p.2.2))⟩
  let qH2 : ModelH2 := (modelH2ToDiskCap (H.lo_r₀_pos i)).symm (d1, p.1)
  have hA : qH2.1 ∈ ModelA2 := by
    rw [← modelH2ToDiskCap_mem_ModelA2 (H.lo_r₀_pos i),
      (modelH2ToDiskCap (H.lo_r₀_pos i)).apply_symm_apply]
    exact p.2.2
  (H.lo.attach2 i ⟨qH2.1, hA⟩).1

private lemma continuous_loAttach2DiskCap (H : Regular23HandleCobordism5D W M₀ M N ι κ) (i : ι) :
    Continuous (loAttach2DiskCap H i) := by
  unfold loAttach2DiskCap
  refine continuous_subtype_val.comp ((H.lo.attach2 i).continuous.comp ?_)
  refine (continuous_subtype_val.comp ((modelH2ToDiskCap (H.lo_r₀_pos i)).symm.continuous.comp
    (((continuous_subtype_val.comp continuous_snd).subtype_mk _).prodMk continuous_fst))).subtype_mk _

private lemma injective_loAttach2DiskCap (H : Regular23HandleCobordism5D W M₀ M N ι κ) (i : ι) :
    Function.Injective (loAttach2DiskCap H i) := fun p₁ p₂ hEq => by
  have h1 := (H.lo.attach2 i).injective (Subtype.ext hEq)
  have h2 : (modelH2ToDiskCap (H.lo_r₀_pos i)).symm
      (⟨p₁.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p₁.2.2))⟩, p₁.1) =
      (modelH2ToDiskCap (H.lo_r₀_pos i)).symm
      (⟨p₂.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p₂.2.2))⟩, p₂.1) :=
    Subtype.ext (congrArg (fun z : ModelA2 => z.1) h1)
  have h3 := (modelH2ToDiskCap (H.lo_r₀_pos i)).symm.injective h2
  exact Prod.ext (congrArg (fun z : unitDisk 2 × unitDisk 3 => z.2) h3)
    (Subtype.ext (congrArg (fun z : unitDisk 2 × unitDisk 3 => z.1.1) h3))

private lemma loAttach2DiskCap_mem_A (H : Regular23HandleCobordism5D W M₀ M N ι κ) (i : ι)
    (p : unitDisk 3 × unitSphere 2) : loAttach2DiskCap H i p ∈ H.lo.A i :=
  (H.lo.attach2 i _).2

private lemma range_loAttach2DiskCap (H : Regular23HandleCobordism5D W M₀ M N ι κ) (i : ι) :
    Set.range (loAttach2DiskCap H i) = H.lo.A i := by
  ext m; constructor
  · rintro ⟨p, rfl⟩; exact loAttach2DiskCap_mem_A H i p
  · intro hm
    let q : ModelA2 := (H.lo.attach2 i).symm ⟨m, hm⟩
    let d := modelH2ToDiskCap (H.lo_r₀_pos i) ⟨q.1, q.2.1⟩
    have hu : d.1.1 ∈ unitSphere 2 :=
      (modelH2ToDiskCap_mem_ModelA2 (H.lo_r₀_pos i) ⟨q.1, q.2.1⟩).mpr q.2
    refine ⟨(d.2, ⟨d.1.1, hu⟩), ?_⟩
    unfold loAttach2DiskCap; dsimp only
    have hd : ((⟨d.1.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp hu))⟩ : unitDisk 2), d.2) = d :=
      Prod.ext (Subtype.ext rfl) rfl
    have hq_eq : (⟨((modelH2ToDiskCap (H.lo_r₀_pos i)).symm
        (⟨d.1.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp hu))⟩, d.2)).1,
        by rw [← modelH2ToDiskCap_mem_ModelA2 (H.lo_r₀_pos i), (modelH2ToDiskCap (H.lo_r₀_pos i)).apply_symm_apply]; exact hu⟩ : ModelA2) = q := by
      apply Subtype.ext; dsimp only; rw [hd]
      exact congrArg Subtype.val ((modelH2ToDiskCap (H.lo_r₀_pos i)).symm_apply_apply ⟨q.1, q.2.1⟩)
    rw [hq_eq]
    exact congrArg Subtype.val ((H.lo.attach2 i).apply_symm_apply ⟨m, hm⟩)

private lemma loAttach2DiskCap_eq_loFlow_symm_of_norm_eq_one
    (H : Regular23HandleCobordism5D W M₀ M N ι κ) (i : ι)
    (x : unitDisk 3) (hx : ‖x.1‖ = 1) (u : unitSphere 2)
    (hm : H.loTube i (⟨u.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp u.2]; norm_num)⟩,
      ⟨x.1, mem_sphere_zero_iff_norm.mpr hx⟩) ∈
      (⋃ k, H.lo.belt2 k '' {r : ModelBelt2 | r.1 ∉ ModelA2})ᶜ) :
    (H.loFlow.symm ⟨H.loTube i (⟨u.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp u.2]; norm_num)⟩,
      ⟨x.1, mem_sphere_zero_iff_norm.mpr hx⟩), hm⟩).1 =
    loAttach2DiskCap H i (x, u) := by
  let d1 : unitDisk 2 := ⟨u.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp u.2))⟩
  let qH2 : ModelH2 := (modelH2ToDiskCap (H.lo_r₀_pos i)).symm (d1, x)
  have hA : qH2.1 ∈ ModelA2 := by
    rw [← modelH2ToDiskCap_mem_ModelA2 (H.lo_r₀_pos i),
      (modelH2ToDiskCap (H.lo_r₀_pos i)).apply_symm_apply]; exact u.2
  have hB : qH2.1 ∈ ModelBelt2 := by
    rw [← modelH2ToDiskCap_mem_ModelBelt2 (H.lo_r₀_pos i),
      (modelH2ToDiskCap (H.lo_r₀_pos i)).apply_symm_apply]
    change _ ∈ Metric.sphere _ _; exact mem_sphere_zero_iff_norm.mpr hx
  have hdom : (H.lo.attach2 i ⟨qH2.1, hA⟩).1 ∈
      (⋃ k, (fun r : ModelA2 => (H.lo.attach2 k r).1) '' {r : ModelA2 | r.1 ∉ ModelBelt2})ᶜ := by
    intro hmem
    rcases mem_iUnion.mp hmem with ⟨k, r, hnotB, hrEq⟩
    have hki : k = i := by
      by_contra hne
      dsimp only at hrEq
      have hk_mem : (H.lo.attach2 k r).1 ∈ H.lo.A k := (H.lo.attach2 k r).2
      have hi_mem : (H.lo.attach2 k r).1 ∈ H.lo.A i := hrEq.symm ▸ (H.lo.attach2 i ⟨qH2.1, hA⟩).2
      exact Set.disjoint_left.mp (H.lo.disjoint_A hne) hk_mem hi_mem
    subst hki
    have hr := (H.lo.attach2 k).injective (Subtype.ext hrEq)
    exact hnotB (by rw [congrArg Subtype.val hr]; exact hB)
  have hcor := H.loFlow_corner i ⟨qH2.1, hA⟩ hB hdom
  have hbelt : H.lo.belt2 i ⟨qH2.1, hB⟩ =
      H.loTube i (⟨u.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp u.2]; norm_num)⟩,
        ⟨x.1, mem_sphere_zero_iff_norm.mpr hx⟩) := by
    rw [H.loBelt_eq_loTube i ⟨qH2.1, hB⟩]
    have hsub : (⟨qH2.1, hB.1⟩ : ModelH2) = qH2 := Subtype.ext rfl
    congr 1; apply Prod.ext <;> apply Subtype.ext <;>
      simp only [hsub, qH2, Homeomorph.apply_symm_apply, d1]
  have hfl : H.loFlow ⟨(H.lo.attach2 i ⟨qH2.1, hA⟩).1, hdom⟩ =
      ⟨H.loTube i (⟨u.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp u.2]; norm_num)⟩,
        ⟨x.1, mem_sphere_zero_iff_norm.mpr hx⟩), hm⟩ := Subtype.ext (hcor.trans hbelt)
  have hsym := congrArg (fun z => (H.loFlow.symm z).1) hfl.symm
  rw [H.loFlow.symm_apply_apply] at hsym
  exact hsym

private lemma loAttach2DiskCap_not_mem_loFlowDom_of_norm_lt_one
    (H : Regular23HandleCobordism5D W M₀ M N ι κ) (i : ι)
    (x : unitDisk 3) (hx : ‖x.1‖ < 1) (u : unitSphere 2) :
    loAttach2DiskCap H i (x, u) ∉
      (⋃ k, (fun r : ModelA2 => (H.lo.attach2 k r).1) '' {r : ModelA2 | r.1 ∉ ModelBelt2})ᶜ := by
  intro hmem
  let d1 : unitDisk 2 := ⟨u.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp u.2))⟩
  let qH2 : ModelH2 := (modelH2ToDiskCap (H.lo_r₀_pos i)).symm (d1, x)
  have hA : qH2.1 ∈ ModelA2 := by
    rw [← modelH2ToDiskCap_mem_ModelA2 (H.lo_r₀_pos i),
      (modelH2ToDiskCap (H.lo_r₀_pos i)).apply_symm_apply]; exact u.2
  have hnotB : qH2.1 ∉ ModelBelt2 := by
    rw [← modelH2ToDiskCap_mem_ModelBelt2 (H.lo_r₀_pos i),
      (modelH2ToDiskCap (H.lo_r₀_pos i)).apply_symm_apply]
    intro h; exact ne_of_lt hx (mem_sphere_zero_iff_norm.mp h)
  exact hmem (mem_iUnion.mpr ⟨i, ⟨qH2.1, hA⟩, hnotB, rfl⟩)

/-- **Bottom-level 2-handle attaching + collar tube `bottomAttachTube5D H i : closedBall (0 : Euc 3) 2 × unitSphere 2 → M₀`**:
Maps `{‖x‖ ≤ 1}` via `loAttach2DiskCap H i` (`R.lo.attach2 i`) and `{1 ≤ ‖x‖ ≤ 2}` via `H.loFlow.symm ∘ H.loTube i`. -/
def bottomAttachTube5D (H : Regular23HandleCobordism5D W M₀ M N ι κ) (i : ι)
    (p : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2) : M₀ :=
  if hx : ‖p.1.1‖ ≤ 1 then
    loAttach2DiskCap H i (⟨p.1.1, mem_closedBall_zero_iff.mpr hx⟩, p.2)
  else
    have hx_pos : 0 < ‖p.1.1‖ := by linarith [not_le.mp hx]
    have hx2 : ‖p.1.1‖ ≤ 2 := mem_closedBall_zero_iff.mp p.1.2
    have hu1 : ‖p.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.2
    let w : Metric.closedBall (0 : Euc 2) 2 := ⟨‖p.1.1‖ • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos, hu1, mul_one]; exact hx2⟩
    let θ : unitSphere 3 := ⟨‖p.1.1‖⁻¹ • p.1.1, by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']⟩
    have hw_ge1 : 1 ≤ ‖w.1‖ := by
      change 1 ≤ ‖‖p.1.1‖ • p.2.1‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos, hu1, mul_one]; linarith [not_le.mp hx]
    (H.loFlow.symm ⟨H.loTube i (w, θ), (loTube_mem_loFlowCodom_iff H i (w, θ)).mpr hw_ge1⟩).1

private lemma bottomAttachTube5D_le_one (H : Regular23HandleCobordism5D W M₀ M N ι κ) (i : ι)
    (p : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2) (hx : ‖p.1.1‖ ≤ 1) :
    bottomAttachTube5D H i p = loAttach2DiskCap H i (⟨p.1.1, mem_closedBall_zero_iff.mpr hx⟩, p.2) := by
  unfold bottomAttachTube5D; rw [dite_eq_left hx]

private lemma bottomAttachTube5D_ge_one (H : Regular23HandleCobordism5D W M₀ M N ι κ) (i : ι)
    (p : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2) (hx : 1 ≤ ‖p.1.1‖) :
    have hx_pos : 0 < ‖p.1.1‖ := by linarith
    have hx2 : ‖p.1.1‖ ≤ 2 := mem_closedBall_zero_iff.mp p.1.2
    have hu1 : ‖p.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.2
    let w : Metric.closedBall (0 : Euc 2) 2 := ⟨‖p.1.1‖ • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos, hu1, mul_one]; exact hx2⟩
    let θ : unitSphere 3 := ⟨‖p.1.1‖⁻¹ • p.1.1, by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']⟩
    have hw_ge1 : 1 ≤ ‖w.1‖ := by
      change 1 ≤ ‖‖p.1.1‖ • p.2.1‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos, hu1, mul_one]; exact hx
    bottomAttachTube5D H i p =
      (H.loFlow.symm ⟨H.loTube i (w, θ), (loTube_mem_loFlowCodom_iff H i (w, θ)).mpr hw_ge1⟩).1 := by
  intro hx_pos hx2 hu1 w θ hw_ge1
  unfold bottomAttachTube5D
  split_ifs with hle
  · have h1 : ‖p.1.1‖ = 1 := le_antisymm hle hx
    have hθ : θ = ⟨p.1.1, mem_sphere_zero_iff_norm.mpr h1⟩ := by
      apply Subtype.ext; change ‖p.1.1‖⁻¹ • p.1.1 = p.1.1; rw [h1, inv_one, one_smul]
    have hw : w = ⟨p.2.1, mem_closedBall_zero_iff.mpr (by rw [hu1]; norm_num)⟩ := by
      apply Subtype.ext; change ‖p.1.1‖ • p.2.1 = p.2.1; rw [h1, one_smul]
    have hq : (w, θ) = (⟨p.2.1, mem_closedBall_zero_iff.mpr (by rw [hu1]; norm_num)⟩,
        ⟨p.1.1, mem_sphere_zero_iff_norm.mpr h1⟩) := Prod.ext hw hθ
    have hm : H.loTube i (⟨p.2.1, mem_closedBall_zero_iff.mpr (by rw [hu1]; norm_num)⟩,
        ⟨p.1.1, mem_sphere_zero_iff_norm.mpr h1⟩) ∈
        (⋃ k, H.lo.belt2 k '' {r : ModelBelt2 | r.1 ∉ ModelA2})ᶜ :=
      hq ▸ (loTube_mem_loFlowCodom_iff H i (w, θ)).mpr hw_ge1
    rw [← loAttach2DiskCap_eq_loFlow_symm_of_norm_eq_one H i ⟨p.1.1, mem_closedBall_zero_iff.mpr hle⟩ h1 p.2 hm]
    congr 1; apply congrArg H.loFlow.symm; apply Subtype.ext; exact congrArg (H.loTube i) hq.symm
  · rfl

private lemma bottomAttachTube5D_ge_one_mem_loFlowDom (H : Regular23HandleCobordism5D W M₀ M N ι κ) (i : ι)
    (p : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2) (hp : 1 ≤ ‖p.1.1‖) :
    bottomAttachTube5D H i p ∈
      (⋃ k, (fun r : ModelA2 => (H.lo.attach2 k r).1) '' {r : ModelA2 | r.1 ∉ ModelBelt2})ᶜ := by
  rw [bottomAttachTube5D_ge_one H i p hp]
  exact (H.loFlow.symm _).2

private lemma continuous_bottomAttachTube5D (H : Regular23HandleCobordism5D W M₀ M N ι κ) (i : ι) :
    Continuous (bottomAttachTube5D H i) := by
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
        loAttach2DiskCap H i (⟨p.1.1.1, mem_closedBall_zero_iff.mpr p.2⟩, p.1.2)) :=
      (continuous_loAttach2DiskCap H i).comp
        (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val))
    exact hcont.congr fun p => (bottomAttachTube5D_le_one H i p.1 p.2).symm
  · rw [continuousOn_iff_continuous_domRestrict]
    let mapOut : S2 → (Metric.closedBall (0 : Euc 2) 2 × unitSphere 3) := fun p =>
      have hx_pos : 0 < ‖p.1.1.1‖ := by linarith [show (1 : ℝ) ≤ ‖p.1.1.1‖ from p.2]
      (⟨‖p.1.1.1‖ • p.1.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos,
          mem_sphere_zero_iff_norm.mp p.1.2.2, mul_one]
        exact mem_closedBall_zero_iff.mp p.1.1.2⟩,
       ⟨‖p.1.1.1‖⁻¹ • p.1.1.1, by
        change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']⟩)
    have hmapOut_cont : Continuous mapOut := by
      have hx : Continuous (fun p : S2 => p.1.1.1) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      have hu : Continuous (fun p : S2 => p.1.2.1) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
      have hne : ∀ p : S2, ‖p.1.1.1‖ ≠ 0 := fun p => by linarith [show (1 : ℝ) ≤ ‖p.1.1.1‖ from p.2]
      exact ((hx.norm.smul hu).subtype_mk _).prodMk (((hx.norm.inv₀ hne).smul hx).subtype_mk _)
    have hdom : ∀ p : S2, H.loTube i (mapOut p) ∈
        (⋃ k, H.lo.belt2 k '' {r : ModelBelt2 | r.1 ∉ ModelA2})ᶜ := fun p => by
      refine (loTube_mem_loFlowCodom_iff H i (mapOut p)).mpr ?_
      have hx_pos : 0 < ‖p.1.1.1‖ := by linarith [show (1 : ℝ) ≤ ‖p.1.1.1‖ from p.2]
      change 1 ≤ ‖‖p.1.1.1‖ • p.1.2.1‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos, mem_sphere_zero_iff_norm.mp p.1.2.2, mul_one]
      exact p.2
    have hcont : Continuous (fun p : S2 => (H.loFlow.symm ⟨H.loTube i (mapOut p), hdom p⟩).1) :=
      continuous_subtype_val.comp (H.loFlow.symm.continuous.comp (((H.continuous_loTube i).comp hmapOut_cont).subtype_mk hdom))
    exact hcont.congr fun p => (bottomAttachTube5D_ge_one H i p.1 p.2).symm

private lemma injective_bottomAttachTube5D (H : Regular23HandleCobordism5D W M₀ M N ι κ) (i : ι) :
    Function.Injective (bottomAttachTube5D H i) := by
  intro p₁ p₂ hEq
  by_cases h1 : ‖p₁.1.1‖ < 1
  · by_cases h2 : ‖p₂.1.1‖ < 1
    · rw [bottomAttachTube5D_le_one H i p₁ h1.le, bottomAttachTube5D_le_one H i p₂ h2.le] at hEq
      have h := injective_loAttach2DiskCap H i hEq
      exact Prod.ext (Subtype.ext (congrArg (fun z : unitDisk 3 × unitSphere 2 => z.1.1) h))
        (congrArg (fun z : unitDisk 3 × unitSphere 2 => z.2) h)
    · push Not at h2
      have hmem : loAttach2DiskCap H i (⟨p₁.1.1, mem_closedBall_zero_iff.mpr h1.le⟩, p₁.2) ∈
          (⋃ k, (fun r : ModelA2 => (H.lo.attach2 k r).1) '' {r : ModelA2 | r.1 ∉ ModelBelt2})ᶜ := by
        rw [← bottomAttachTube5D_le_one H i p₁ h1.le, hEq]
        exact bottomAttachTube5D_ge_one_mem_loFlowDom H i p₂ h2
      exact absurd hmem (loAttach2DiskCap_not_mem_loFlowDom_of_norm_lt_one H i
        ⟨p₁.1.1, mem_closedBall_zero_iff.mpr h1.le⟩ h1 p₁.2)
  · push Not at h1
    by_cases h2 : ‖p₂.1.1‖ < 1
    · have hmem : loAttach2DiskCap H i (⟨p₂.1.1, mem_closedBall_zero_iff.mpr h2.le⟩, p₂.2) ∈
          (⋃ k, (fun r : ModelA2 => (H.lo.attach2 k r).1) '' {r : ModelA2 | r.1 ∉ ModelBelt2})ᶜ := by
        rw [← bottomAttachTube5D_le_one H i p₂ h2.le, ← hEq]
        exact bottomAttachTube5D_ge_one_mem_loFlowDom H i p₁ h1
      exact absurd hmem (loAttach2DiskCap_not_mem_loFlowDom_of_norm_lt_one H i
        ⟨p₂.1.1, mem_closedBall_zero_iff.mpr h2.le⟩ h2 p₂.2)
    · push Not at h2
      rw [bottomAttachTube5D_ge_one H i p₁ h1, bottomAttachTube5D_ge_one H i p₂ h2] at hEq
      have hfl := H.loFlow.symm.injective (Subtype.ext hEq)
      have ht := H.injective_loTube i (congrArg Subtype.val hfl)
      have hw : ‖p₁.1.1‖ • p₁.2.1 = ‖p₂.1.1‖ • p₂.2.1 := congrArg (fun z => z.1.1) ht
      have hθ : ‖p₁.1.1‖⁻¹ • p₁.1.1 = ‖p₂.1.1‖⁻¹ • p₂.1.1 := congrArg (fun z => z.2.1) ht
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

private lemma disjoint_bottomAttachTube5D (H : Regular23HandleCobordism5D W M₀ M N ι κ) :
    Pairwise (Disjoint on fun i => Set.range (bottomAttachTube5D H i)) := by
  intro i₁ i₂ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  rintro m ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
  by_cases h1 : ‖p₁.1.1‖ ≤ 1
  · by_cases h2 : ‖p₂.1.1‖ ≤ 1
    · rw [bottomAttachTube5D_le_one H i₁ p₁ h1, bottomAttachTube5D_le_one H i₂ p₂ h2] at hEq
      exact Set.disjoint_left.mp (H.lo.disjoint_A hne)
        (loAttach2DiskCap_mem_A H i₁ _) (hEq.symm ▸ loAttach2DiskCap_mem_A H i₂ _)
    · push Not at h2
      by_cases h1lt : ‖p₁.1.1‖ < 1
      · have hmem : loAttach2DiskCap H i₁ (⟨p₁.1.1, mem_closedBall_zero_iff.mpr h1⟩, p₁.2) ∈
            (⋃ k, (fun r : ModelA2 => (H.lo.attach2 k r).1) '' {r : ModelA2 | r.1 ∉ ModelBelt2})ᶜ := by
          rw [← bottomAttachTube5D_le_one H i₁ p₁ h1, ← hEq]
          exact bottomAttachTube5D_ge_one_mem_loFlowDom H i₂ p₂ h2.le
        exact loAttach2DiskCap_not_mem_loFlowDom_of_norm_lt_one H i₁
          ⟨p₁.1.1, mem_closedBall_zero_iff.mpr h1⟩ h1lt p₁.2 hmem
      · push Not at h1lt
        rw [bottomAttachTube5D_ge_one H i₁ p₁ h1lt, bottomAttachTube5D_ge_one H i₂ p₂ h2.le] at hEq
        have hfl := H.loFlow.symm.injective (Subtype.ext hEq)
        exact Set.disjoint_left.mp (H.disjoint_loTube hne) ⟨_, rfl⟩ ⟨_, congrArg Subtype.val hfl⟩
  · push Not at h1
    by_cases h2lt : ‖p₂.1.1‖ < 1
    · have hmem : loAttach2DiskCap H i₂ (⟨p₂.1.1, mem_closedBall_zero_iff.mpr h2lt.le⟩, p₂.2) ∈
          (⋃ k, (fun r : ModelA2 => (H.lo.attach2 k r).1) '' {r : ModelA2 | r.1 ∉ ModelBelt2})ᶜ := by
        rw [← bottomAttachTube5D_le_one H i₂ p₂ h2lt.le, hEq]
        exact bottomAttachTube5D_ge_one_mem_loFlowDom H i₁ p₁ h1.le
      exact loAttach2DiskCap_not_mem_loFlowDom_of_norm_lt_one H i₂
        ⟨p₂.1.1, mem_closedBall_zero_iff.mpr h2lt.le⟩ h2lt p₂.2 hmem
    · push Not at h2lt
      rw [bottomAttachTube5D_ge_one H i₁ p₁ h1.le, bottomAttachTube5D_ge_one H i₂ p₂ h2lt] at hEq
      have hfl := H.loFlow.symm.injective (Subtype.ext hEq)
      exact Set.disjoint_left.mp (H.disjoint_loTube hne) ⟨_, rfl⟩ ⟨_, congrArg Subtype.val hfl⟩

private lemma locallyFinite_bottomAttachTube5D (H : Regular23HandleCobordism5D W M₀ M N ι κ) :
    LocallyFinite (fun i => Set.range (bottomAttachTube5D H i)) := by
  intro m₀
  by_cases hm : m₀ ∈ (⋃ k, (fun r : ModelA2 => (H.lo.attach2 k r).1) '' {r : ModelA2 | r.1 ∉ ModelBelt2})ᶜ
  · set m := (H.loFlow ⟨m₀, hm⟩).1
    obtain ⟨O_mid, hO_mid_nhds, hO_mid_fin⟩ := H.locallyFinite_loTube m
    obtain ⟨G₂, hG₂_nhds, hG₂_fin⟩ := H.lo.locallyFinite_A m₀
    have hnhds_sub : (H.loFlow.symm '' {z | z.1 ∈ O_mid}) ∈ 𝓝 (⟨m₀, hm⟩ :
        ((⋃ k, (fun r : ModelA2 => (H.lo.attach2 k r).1) '' {r : ModelA2 | r.1 ∉ ModelBelt2})ᶜ : Set M₀)) := by
      rw [← Homeomorph.preimage_symm, Homeomorph.symm_symm]
      exact (continuous_subtype_val.comp H.loFlow.continuous).continuousAt.preimage_mem_nhds hO_mid_nhds
    rw [nhds_induced] at hnhds_sub
    rcases hnhds_sub with ⟨G₁, hG₁_nhds, hG₁_sub⟩
    refine ⟨G₁ ∩ G₂, Filter.inter_mem hG₁_nhds hG₂_nhds, (hO_mid_fin.union hG₂_fin).subset ?_⟩
    rintro i ⟨y, ⟨p, rfl⟩, hy1, hy2⟩
    by_cases hp : ‖p.1.1‖ < 1
    · right
      rw [bottomAttachTube5D_le_one H i p hp.le] at hy2
      exact ⟨_, loAttach2DiskCap_mem_A H i _, hy2⟩
    · push Not at hp
      left
      have hge := bottomAttachTube5D_ge_one H i p hp
      have hy_dom : bottomAttachTube5D H i p ∈
          (⋃ k, (fun r : ModelA2 => (H.lo.attach2 k r).1) '' {r : ModelA2 | r.1 ∉ ModelBelt2})ᶜ := by
        rw [hge]; exact (H.loFlow.symm _).2
      have hy_img := hG₁_sub (show (⟨bottomAttachTube5D H i p, hy_dom⟩ :
        ((⋃ k, (fun r : ModelA2 => (H.lo.attach2 k r).1) '' {r : ModelA2 | r.1 ∉ ModelBelt2})ᶜ : Set M₀)).1 ∈ G₁ from hy1)
      rcases hy_img with ⟨z, hzO, hzEq⟩
      have hfl : H.loFlow.symm z = H.loFlow.symm _ := hzEq.trans (Subtype.ext hge)
      have hzTube : z.1 ∈ Set.range (H.loTube i) := ⟨_, (congrArg Subtype.val (H.loFlow.symm.injective hfl)).symm⟩
      exact ⟨z.1, hzTube, hzO⟩
  · rw [Set.mem_compl_iff, not_not] at hm
    rcases mem_iUnion.mp hm with ⟨k, q, hnotB, hqEq⟩
    have hopen : IsOpen (loAttach2DiskCap H k '' {p : unitDisk 3 × unitSphere 2 | ‖p.1.1‖ < 1}) :=
      isOpen_disk_sphere_tube' (n := 3) (m := 1) (by decide) zero_lt_one (loAttach2DiskCap H k)
        (continuous_loAttach2DiskCap H k) (injective_loAttach2DiskCap H k)
    let d := modelH2ToDiskCap (H.lo_r₀_pos k) ⟨q.1, q.2.1⟩
    have hu : d.1.1 ∈ unitSphere 2 :=
      (modelH2ToDiskCap_mem_ModelA2 (H.lo_r₀_pos k) ⟨q.1, q.2.1⟩).mpr q.2
    have hlt1 : ‖d.2.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp d.2.2) fun h =>
      hnotB ((modelH2ToDiskCap_mem_ModelBelt2 (H.lo_r₀_pos k) ⟨q.1, q.2.1⟩).mp (mem_sphere_zero_iff_norm.mpr h))
    have hm₀_mem : m₀ ∈ loAttach2DiskCap H k '' {p : unitDisk 3 × unitSphere 2 | ‖p.1.1‖ < 1} := by
      refine ⟨(d.2, ⟨d.1.1, hu⟩), hlt1, ?_⟩
      rw [← hqEq]; unfold loAttach2DiskCap; dsimp only
      have hd : ((⟨d.1.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp hu))⟩ : unitDisk 2), d.2) = d :=
        Prod.ext (Subtype.ext rfl) rfl
      congr 1; congr 1; apply Subtype.ext; dsimp only; rw [hd]
      exact congrArg Subtype.val ((modelH2ToDiskCap (H.lo_r₀_pos k)).symm_apply_apply ⟨q.1, q.2.1⟩)
    refine ⟨loAttach2DiskCap H k '' {p | ‖p.1.1‖ < 1}, hopen.mem_nhds hm₀_mem, (Set.finite_singleton k).subset ?_⟩
    rintro i ⟨y, hyi, ⟨p, _, rfl⟩⟩
    by_contra hne
    have hp1 : ‖p.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    have hyk : loAttach2DiskCap H k p ∈ Set.range (bottomAttachTube5D H k) :=
      ⟨(⟨p.1.1, mem_closedBall_zero_iff.mpr (by linarith)⟩, p.2),
        bottomAttachTube5D_le_one H k (⟨p.1.1, mem_closedBall_zero_iff.mpr (by linarith)⟩, p.2) hp1⟩
    exact Set.disjoint_left.mp (disjoint_bottomAttachTube5D H hne) hyi hyk

private lemma isOpen_bottomAttachTube5D_open (H : Regular23HandleCobordism5D W M₀ M N ι κ) (i : ι) :
    IsOpen (bottomAttachTube5D H i '' {p | ‖p.1.1‖ < 2}) :=
  isOpen_disk_sphere_tube' (n := 3) (m := 1) (by decide) (by norm_num) (bottomAttachTube5D H i)
    (continuous_bottomAttachTube5D H i) (injective_bottomAttachTube5D H i)

private lemma bottom_closed_unit_image (H : Regular23HandleCobordism5D W M₀ M N ι κ) (i : ι) :
    bottomAttachTube5D H i '' {p | ‖p.1.1‖ ≤ 1} = H.lo.A i := by
  rw [← range_loAttach2DiskCap H i]
  ext x; constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' : ‖p.1.1‖ ≤ 1 := hp
    exact ⟨(⟨p.1.1, mem_closedBall_zero_iff.mpr hp'⟩, p.2), (bottomAttachTube5D_le_one H i p hp').symm⟩
  · rintro ⟨q, rfl⟩
    have hq : ‖q.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2
    let p : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2 :=
      (⟨q.1.1, mem_closedBall_zero_iff.mpr (hq.trans (by norm_num))⟩, q.2)
    exact ⟨p, hq, bottomAttachTube5D_le_one H i p hq⟩

private lemma bottom_open_unit_image (H : Regular23HandleCobordism5D W M₀ M N ι κ) (i : ι) :
    bottomAttachTube5D H i '' {p | ‖p.1.1‖ < 1} =
      (fun r : ModelA2 => (H.lo.attach2 i r).1) '' {r : ModelA2 | r.1 ∉ ModelBelt2} := by
  ext x; constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' : ‖p.1.1‖ < 1 := hp
    rw [bottomAttachTube5D_le_one H i p hp'.le]
    let d1 : unitDisk 2 := ⟨p.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p.2.2))⟩
    let d2 : unitDisk 3 := ⟨p.1.1, mem_closedBall_zero_iff.mpr hp'.le⟩
    let qH2 : ModelH2 := (modelH2ToDiskCap (H.lo_r₀_pos i)).symm (d1, d2)
    have hA : qH2.1 ∈ ModelA2 := by
      rw [← modelH2ToDiskCap_mem_ModelA2 (H.lo_r₀_pos i), (modelH2ToDiskCap (H.lo_r₀_pos i)).apply_symm_apply]
      exact p.2.2
    have hnotB : qH2.1 ∉ ModelBelt2 := by
      rw [← modelH2ToDiskCap_mem_ModelBelt2 (H.lo_r₀_pos i), (modelH2ToDiskCap (H.lo_r₀_pos i)).apply_symm_apply]
      intro h; exact ne_of_lt hp' (mem_sphere_zero_iff_norm.mp h)
    exact ⟨⟨qH2.1, hA⟩, hnotB, rfl⟩
  · rintro ⟨q, hnotB, rfl⟩
    let d := modelH2ToDiskCap (H.lo_r₀_pos i) ⟨q.1, q.2.1⟩
    have hu : d.1.1 ∈ unitSphere 2 :=
      (modelH2ToDiskCap_mem_ModelA2 (H.lo_r₀_pos i) ⟨q.1, q.2.1⟩).mpr q.2
    have hlt1 : ‖d.2.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp d.2.2) fun h =>
      hnotB ((modelH2ToDiskCap_mem_ModelBelt2 (H.lo_r₀_pos i) ⟨q.1, q.2.1⟩).mp (mem_sphere_zero_iff_norm.mpr h))
    let p : closedBall (0 : Euc 3) 2 × unitSphere 2 :=
      (⟨d.2.1, mem_closedBall_zero_iff.mpr (hlt1.le.trans (by norm_num))⟩, ⟨d.1.1, hu⟩)
    refine ⟨p, hlt1, ?_⟩
    rw [bottomAttachTube5D_le_one H i p hlt1.le]
    unfold loAttach2DiskCap; dsimp only
    have hd : ((⟨d.1.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp hu))⟩ : unitDisk 2), d.2) = d :=
      Prod.ext (Subtype.ext rfl) rfl
    congr 1; congr 1; apply Subtype.ext; dsimp only; rw [hd]
    exact congrArg Subtype.val ((modelH2ToDiskCap (H.lo_r₀_pos i)).symm_apply_apply ⟨q.1, q.2.1⟩)

/-- A continuous 2-disc in `M₀` whose boundary misses all open attaching tubes `ModelA2 \ ModelBelt2`
can be homotoped relative to its boundary to miss them everywhere, staying inside `H.lo.A i`. -/
theorem exists_disc_push_off_attach2_open_tubes_5d
    (H : Regular23HandleCobordism5D W M₀ M N ι κ) (G : C(ClosedD2, M₀))
    (hb : ∀ z i, G (boundaryS1ToD2 z) ∉
      (fun r : ModelA2 => (H.lo.attach2 i r).1) '' {r : ModelA2 | r.1 ∉ ModelBelt2}) :
    ∃ F : C(unitInterval × ClosedD2, M₀),
      (∀ x, F (0, x) = G x) ∧
      (∀ t z, F (t, boundaryS1ToD2 z) = G (boundaryS1ToD2 z)) ∧
      (∀ x i, F (1, x) ∉
        (fun r : ModelA2 => (H.lo.attach2 i r).1) '' {r : ModelA2 | r.1 ∉ ModelBelt2}) ∧
      (∀ t x, F (t, x) = G x ∨ ∃ i, G x ∈ H.lo.A i ∧ F (t, x) ∈ H.lo.A i) := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace (unitSphere 2) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨F, h₀, h₁, hfix, htrack⟩ := push_off_tubes_general
    (dimH_closedD2_le'.trans_lt (by norm_num : (2 : ENNReal) < 3)) (R := 1) le_rfl (by norm_num)
    (bottomAttachTube5D H) (continuous_bottomAttachTube5D H) (injective_bottomAttachTube5D H)
    (disjoint_bottomAttachTube5D H) (locallyFinite_bottomAttachTube5D H)
    (isOpen_bottomAttachTube5D_open H) G
  refine ⟨F, h₀, fun t z => hfix t _ (fun i h => hb z i (bottom_open_unit_image H i ▸ h)),
    fun x i h => h₁ x i (bottom_open_unit_image H i ▸ h), fun t x => ?_⟩
  rcases htrack t x with h | ⟨i, h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨i, bottom_closed_unit_image H i ▸ h1, bottom_closed_unit_image H i ▸ h2⟩

set_option maxHeartbeats 800000 in
/-- Push a continuous disc in `N` whose boundary misses every open 3-handle belt tube
`H.hiBelt3 j '' {q | q.1 ∉ ModelAttach3}` off all open 3-handle belt tubes rel boundary. -/
private theorem exists_disc_push_off_hiBelt_open_tubes_5d
    (H : Regular23HandleCobordism5D W M₀ M N ι κ) (J : C(ClosedD2, N))
    (hJ_not_open : ∀ z j, J (boundaryS1ToD2 z) ∉ H.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3}) :
    ∃ Q : C(unitInterval × ClosedD2, N),
      (∀ u, Q (0, u) = J u) ∧
      (∀ t z, Q (t, boundaryS1ToD2 z) = J (boundaryS1ToD2 z)) ∧
      (∀ u j, Q (1, u) ∉ H.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3}) ∧
      (∀ t u, Q (t, u) = J u ∨ ∃ j, J u ∈ range (H.hiBelt3 j) ∧ Q (t, u) ∈ range (H.hiBelt3 j)) := by
  classical
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace (unitSphere 2) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let A_mid : Set M := (⋃ j, (fun q : ModelAttach3 => (H.hi.attach3 j q).1) '' {q | q.1 ∉ ModelBelt3})ᶜ
  let B_top : Set N := (⋃ j, H.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ
  let cap (j : κ) (p : unitDisk 3 × unitSphere 2) : N :=
    let d2 : unitDisk 2 := ⟨p.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p.2.2))⟩
    let qH3 : ModelH3 := (modelH3ToDiskCap (H.hi_r₀_pos j)).symm (p.1, d2)
    have hB : qH3.1 ∈ ModelBelt3 := by
      rw [← modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j), (modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]
      exact p.2.2
    H.hiBelt3 j ⟨qH3.1, hB⟩
  have hcap_cont (j : κ) : Continuous (cap j) := by
    refine (H.continuous_hiBelt3 j).comp ?_
    refine (continuous_subtype_val.comp ((modelH3ToDiskCap (H.hi_r₀_pos j)).symm.continuous.comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))).subtype_mk _
  have hcap_inj (j : κ) : Function.Injective (cap j) := fun p₁ p₂ hEq => by
    have h1 := H.injective_hiBelt3 j hEq
    have h2 : (modelH3ToDiskCap (H.hi_r₀_pos j)).symm
        (p₁.1, ⟨p₁.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p₁.2.2))⟩) =
        (modelH3ToDiskCap (H.hi_r₀_pos j)).symm
        (p₂.1, ⟨p₂.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p₂.2.2))⟩) :=
      Subtype.ext (congrArg (fun z : ModelBelt3 => z.1) h1)
    have h3 := (modelH3ToDiskCap (H.hi_r₀_pos j)).symm.injective h2
    exact Prod.ext (congrArg (fun z : unitDisk 3 × unitDisk 2 => z.1) h3)
      (Subtype.ext (congrArg (fun z : unitDisk 3 × unitDisk 2 => z.2.1) h3))
  have hcap_range (j : κ) : Set.range (cap j) = Set.range (H.hiBelt3 j) := by
    ext m; constructor
    · rintro ⟨p, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨q, rfl⟩
      let d := modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩
      have hu : d.2.1 ∈ unitSphere 2 :=
        (modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).mpr q.2
      refine ⟨(d.1, ⟨d.2.1, hu⟩), ?_⟩
      dsimp only [cap]; congr 1; apply Subtype.ext; dsimp only
      have hd : (d.1, (⟨d.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp hu))⟩ : unitDisk 2)) = d :=
        Prod.ext rfl (Subtype.ext rfl)
      rw [hd]; exact congrArg Subtype.val ((modelH3ToDiskCap (H.hi_r₀_pos j)).symm_apply_apply ⟨q.1, q.2.1⟩)
  have hhi_dom (j : κ) (p : unitSphere 3 × closedBall (0 : Euc 2) 2) :
      H.hiTube j p ∈ A_mid ↔ 1 ≤ ‖p.2.1‖ := by
    constructor
    · intro hmem; by_contra hlt; push Not at hlt
      let d1 : unitDisk 3 := ⟨p.1.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p.1.2))⟩
      let d2 : unitDisk 2 := ⟨p.2.1, mem_closedBall_zero_iff.mpr hlt.le⟩
      let qH3 : ModelH3 := (modelH3ToDiskCap (H.hi_r₀_pos j)).symm (d1, d2)
      have hA : qH3.1 ∈ ModelAttach3 := by
        rw [← modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j), (modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]; exact p.1.2
      have hnotB : qH3.1 ∉ ModelBelt3 := by
        rw [← modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j), (modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]
        intro h; exact ne_of_lt hlt (mem_sphere_zero_iff_norm.mp h)
      have hEq : (H.hi.attach3 j ⟨qH3.1, hA⟩).1 = H.hiTube j p := by
        rw [H.hiAtt_eq_hiTube j ⟨qH3.1, hA⟩]
        have hsub : (⟨qH3.1, hA.1⟩ : ModelH3) = qH3 := Subtype.ext rfl
        congr 1; apply Prod.ext <;> apply Subtype.ext <;> simp only [hsub, qH3, Homeomorph.apply_symm_apply, d1, d2]
      exact hmem (mem_iUnion.mpr ⟨j, ⟨qH3.1, hA⟩, hnotB, hEq⟩)
    · intro hge hmem
      rcases mem_iUnion.mp hmem with ⟨k, q, hnotB, hqEq⟩
      dsimp only at hqEq
      rw [H.hiAtt_eq_hiTube k q] at hqEq
      have hkj : k = j := by
        by_contra hne; exact Set.disjoint_left.mp (H.disjoint_hiTube hne) ⟨_, hqEq⟩ ⟨p, rfl⟩
      subst hkj
      have hp := H.injective_hiTube k hqEq
      have h1 : ‖(modelH3ToDiskCap (H.hi_r₀_pos k) ⟨q.1, q.2.1⟩).2.1‖ = ‖p.2.1‖ := by
        have h2 := congrArg (fun z : unitSphere 3 × closedBall (0 : Euc 2) 2 => ‖z.2.1‖) hp
        simpa using h2
      have hle : ‖(modelH3ToDiskCap (H.hi_r₀_pos k) ⟨q.1, q.2.1⟩).2.1‖ ≤ 1 :=
        mem_closedBall_zero_iff.mp (modelH3ToDiskCap (H.hi_r₀_pos k) ⟨q.1, q.2.1⟩).2.2
      exact hnotB ((modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos k) ⟨q.1, q.2.1⟩).mp
        (mem_sphere_zero_iff_norm.mpr (le_antisymm hle (h1.symm ▸ hge))))
  have hcap_not_cod (j : κ) (x : unitDisk 3) (hx : ‖x.1‖ < 1) (u : unitSphere 2) :
      cap j (x, u) ∉ B_top := by
    intro hmem
    let d2 : unitDisk 2 := ⟨u.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp u.2))⟩
    let qH3 : ModelH3 := (modelH3ToDiskCap (H.hi_r₀_pos j)).symm (x, d2)
    have hB : qH3.1 ∈ ModelBelt3 := by
      rw [← modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j), (modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]; exact u.2
    have hnotA : qH3.1 ∉ ModelAttach3 := by
      rw [← modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j), (modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]
      intro h; exact ne_of_lt hx (mem_sphere_zero_iff_norm.mp h)
    exact hmem (mem_iUnion.mpr ⟨j, ⟨qH3.1, hB⟩, hnotA, rfl⟩)
  have htube_le (j : κ) (p : closedBall (0 : Euc 3) 2 × unitSphere 2) (hx : ‖p.1.1‖ ≤ 1) :
      middleLevelBeltTube5D H j p = cap j (⟨p.1.1, mem_closedBall_zero_iff.mpr hx⟩, p.2) := by
    unfold middleLevelBeltTube5D; rw [dite_eq_left hx]; rfl
  have htube_ge (j : κ) (p : closedBall (0 : Euc 3) 2 × unitSphere 2) (hx : 1 ≤ ‖p.1.1‖) :
      have hx_pos : 0 < ‖p.1.1‖ := by linarith
      have hx2 : ‖p.1.1‖ ≤ 2 := mem_closedBall_zero_iff.mp p.1.2
      have hu1 : ‖p.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.2
      let θ : unitSphere 3 := ⟨‖p.1.1‖⁻¹ • p.1.1, by
        change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']⟩
      let w : closedBall (0 : Euc 2) 2 := ⟨‖p.1.1‖ • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos, hu1, mul_one]; exact hx2⟩
      have hw_ge1 : 1 ≤ ‖w.1‖ := by
        change 1 ≤ ‖‖p.1.1‖ • p.2.1‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos, hu1, mul_one]; exact hx
      middleLevelBeltTube5D H j p =
        (H.hiFlow ⟨H.hiTube j (θ, w), (hhi_dom j (θ, w)).mpr hw_ge1⟩).1 := by
    intro hx_pos hx2 hu1 θ w hw_ge1
    unfold middleLevelBeltTube5D
    split_ifs with hle
    · have h1 : ‖p.1.1‖ = 1 := le_antisymm hle hx
      let d2 : unitDisk 2 := ⟨p.2.1, mem_closedBall_zero_iff.mpr (le_of_eq hu1)⟩
      let qH3 : ModelH3 := (modelH3ToDiskCap (H.hi_r₀_pos j)).symm (⟨p.1.1, mem_closedBall_zero_iff.mpr hle⟩, d2)
      have hA : qH3.1 ∈ ModelAttach3 := by
        rw [← modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j), (modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]
        change _ ∈ Metric.sphere _ _; exact mem_sphere_zero_iff_norm.mpr h1
      have hB : qH3.1 ∈ ModelBelt3 := by
        rw [← modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j), (modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]
        exact p.2.2
      have hatt : (H.hi.attach3 j ⟨qH3.1, hA⟩).1 = H.hiTube j (θ, w) := by
        rw [H.hiAtt_eq_hiTube j ⟨qH3.1, hA⟩]
        have hsub : (⟨qH3.1, hA.1⟩ : ModelH3) = qH3 := Subtype.ext rfl
        congr 1; apply Prod.ext <;> apply Subtype.ext
        · simp only [hsub, qH3, Homeomorph.apply_symm_apply, θ, h1, inv_one, one_smul]
        · simp only [hsub, qH3, Homeomorph.apply_symm_apply, d2, w, h1, one_smul]
      have hm' : (H.hi.attach3 j ⟨qH3.1, hA⟩).1 ∈ A_mid := hatt.symm ▸ (hhi_dom j (θ, w)).mpr hw_ge1
      have hcor := H.hiFlow_corner j ⟨qH3.1, hA⟩ hB hm'
      have hsub' : (⟨H.hiTube j (θ, w), (hhi_dom j (θ, w)).mpr hw_ge1⟩ : A_mid) =
          ⟨(H.hi.attach3 j ⟨qH3.1, hA⟩).1, hm'⟩ := Subtype.ext hatt.symm
      rw [hsub', hcor]; rfl
    · rfl
  have htube_cont (j : κ) : Continuous (middleLevelBeltTube5D H j) := by
    let S1 : Set (closedBall (0 : Euc 3) 2 × unitSphere 2) := {p | ‖p.1.1‖ ≤ 1}
    let S2 : Set (closedBall (0 : Euc 3) 2 × unitSphere 2) := {p | 1 ≤ ‖p.1.1‖}
    have hcl1 : IsClosed S1 := isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const
    have hcl2 : IsClosed S2 := isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
    have hcov : S1 ∪ S2 = Set.univ := by ext p; simp only [S1, S2, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hcl1 hcl2
    · rw [continuousOn_iff_continuous_domRestrict]
      exact ((hcap_cont j).comp (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val))).congr fun p => (htube_le j p.1 p.2).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      let mapOut : S2 → (unitSphere 3 × closedBall (0 : Euc 2) 2) := fun p =>
        have hx_pos : 0 < ‖p.1.1.1‖ := by linarith [show (1 : ℝ) ≤ ‖p.1.1.1‖ from p.2]
        (⟨‖p.1.1.1‖⁻¹ • p.1.1.1, by change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']⟩,
         ⟨‖p.1.1.1‖ • p.1.2.1, by rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos, mem_sphere_zero_iff_norm.mp p.1.2.2, mul_one]; exact mem_closedBall_zero_iff.mp p.1.1.2⟩)
      have hmapOut : Continuous mapOut := by
        have hx : Continuous (fun p : S2 => p.1.1.1) := continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
        have hu : Continuous (fun p : S2 => p.1.2.1) := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
        have hne : ∀ p : S2, ‖p.1.1.1‖ ≠ 0 := fun p => by linarith [show (1 : ℝ) ≤ ‖p.1.1.1‖ from p.2]
        exact (((hx.norm.inv₀ hne).smul hx).subtype_mk _).prodMk ((hx.norm.smul hu).subtype_mk _)
      have hdom : ∀ p : S2, H.hiTube j (mapOut p) ∈ A_mid := fun p => by
        refine (hhi_dom j (mapOut p)).mpr ?_
        have hx_pos : 0 < ‖p.1.1.1‖ := by linarith [show (1 : ℝ) ≤ ‖p.1.1.1‖ from p.2]
        change 1 ≤ ‖‖p.1.1.1‖ • p.1.2.1‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos, mem_sphere_zero_iff_norm.mp p.1.2.2, mul_one]; exact p.2
      exact (continuous_subtype_val.comp (H.hiFlow.continuous.comp (((H.continuous_hiTube j).comp hmapOut).subtype_mk hdom))).congr
        fun p => (htube_ge j p.1 p.2).symm
  have htube_inj (j : κ) : Function.Injective (middleLevelBeltTube5D H j) := by
    intro p₁ p₂ hEq
    by_cases h1 : ‖p₁.1.1‖ < 1
    · by_cases h2 : ‖p₂.1.1‖ < 1
      · rw [htube_le j p₁ h1.le, htube_le j p₂ h2.le] at hEq
        have h := hcap_inj j hEq
        exact Prod.ext (Subtype.ext (congrArg (fun z : unitDisk 3 × unitSphere 2 => z.1.1) h))
          (congrArg (fun z : unitDisk 3 × unitSphere 2 => z.2) h)
      · push Not at h2
        have hmem : cap j (⟨p₁.1.1, mem_closedBall_zero_iff.mpr h1.le⟩, p₁.2) ∈ B_top := by
          rw [← htube_le j p₁ h1.le, hEq, htube_ge j p₂ h2]; exact (H.hiFlow _).2
        exact absurd hmem (hcap_not_cod j ⟨p₁.1.1, mem_closedBall_zero_iff.mpr h1.le⟩ h1 p₁.2)
    · push Not at h1
      by_cases h2 : ‖p₂.1.1‖ < 1
      · have hmem : cap j (⟨p₂.1.1, mem_closedBall_zero_iff.mpr h2.le⟩, p₂.2) ∈ B_top := by
          rw [← htube_le j p₂ h2.le, ← hEq, htube_ge j p₁ h1]; exact (H.hiFlow _).2
        exact absurd hmem (hcap_not_cod j ⟨p₂.1.1, mem_closedBall_zero_iff.mpr h2.le⟩ h2 p₂.2)
      · push Not at h2
        rw [htube_ge j p₁ h1, htube_ge j p₂ h2] at hEq
        have ht := H.injective_hiTube j (congrArg Subtype.val (H.hiFlow.injective (Subtype.ext hEq)))
        have hθ : ‖p₁.1.1‖⁻¹ • p₁.1.1 = ‖p₂.1.1‖⁻¹ • p₂.1.1 := congrArg (fun z => z.1.1) ht
        have hw : ‖p₁.1.1‖ • p₁.2.1 = ‖p₂.1.1‖ • p₂.2.1 := congrArg (fun z => z.2.1) ht
        have hx1 : 0 < ‖p₁.1.1‖ := by linarith
        have hx2 : 0 < ‖p₂.1.1‖ := by linarith
        have hnorm : ‖p₁.1.1‖ = ‖p₂.1.1‖ := by
          have := congrArg norm hw
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx1, abs_of_pos hx2,
            mem_sphere_zero_iff_norm.mp p₁.2.2, mem_sphere_zero_iff_norm.mp p₂.2.2, mul_one, mul_one] at this; exact this
        apply Prod.ext <;> apply Subtype.ext
        · have := congrArg (fun z => ‖p₁.1.1‖ • z) hθ
          rw [smul_smul, mul_inv_cancel₀ hx1.ne', one_smul, hnorm, smul_smul, mul_inv_cancel₀ hx2.ne', one_smul] at this; exact this
        · have := congrArg (fun z => ‖p₁.1.1‖⁻¹ • z) hw
          rw [smul_smul, inv_mul_cancel₀ hx1.ne', one_smul, hnorm, smul_smul, inv_mul_cancel₀ hx2.ne', one_smul] at this; exact this
  have htube_disj : Pairwise (Disjoint on fun j => Set.range (middleLevelBeltTube5D H j)) := by
    intro j₁ j₂ hne; change Disjoint _ _; rw [Set.disjoint_left]
    rintro m ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
    by_cases h1 : ‖p₁.1.1‖ < 1
    · let x₁ : unitDisk 3 := ⟨p₁.1.1, mem_closedBall_zero_iff.mpr h1.le⟩
      by_cases h2 : ‖p₂.1.1‖ < 1
      · let x₂ : unitDisk 3 := ⟨p₂.1.1, mem_closedBall_zero_iff.mpr h2.le⟩
        have hEq' : cap j₂ (x₂, p₂.2) = cap j₁ (x₁, p₁.2) := by
          simpa only [htube_le j₁ p₁ h1.le, htube_le j₂ p₂ h2.le] using hEq
        have h1m : cap j₁ (x₁, p₁.2) ∈ Set.range (H.hiBelt3 j₁) := hcap_range j₁ ▸ ⟨(x₁, p₁.2), rfl⟩
        have h2m : cap j₁ (x₁, p₁.2) ∈ Set.range (H.hiBelt3 j₂) := hcap_range j₂ ▸ ⟨(x₂, p₂.2), hEq'⟩
        exact Set.disjoint_left.mp (H.disjoint_hiBelt3 hne) h1m h2m
      · push Not at h2
        have hmem : cap j₁ (x₁, p₁.2) ∈ B_top := by
          rw [← htube_le j₁ p₁ h1.le, ← hEq, htube_ge j₂ p₂ h2]; exact (H.hiFlow _).2
        exact hcap_not_cod j₁ x₁ h1 p₁.2 hmem
    · push Not at h1
      by_cases h2 : ‖p₂.1.1‖ < 1
      · let x₂ : unitDisk 3 := ⟨p₂.1.1, mem_closedBall_zero_iff.mpr h2.le⟩
        have hmem : cap j₂ (x₂, p₂.2) ∈ B_top := by
          rw [← htube_le j₂ p₂ h2.le, hEq, htube_ge j₁ p₁ h1]; exact (H.hiFlow _).2
        exact hcap_not_cod j₂ x₂ h2 p₂.2 hmem
      · push Not at h2
        rw [htube_ge j₁ p₁ h1, htube_ge j₂ p₂ h2] at hEq
        have hfl := H.hiFlow.injective (Subtype.ext hEq)
        exact Set.disjoint_left.mp (H.disjoint_hiTube hne) ⟨_, rfl⟩ ⟨_, congrArg Subtype.val hfl⟩
  have htube_lf : LocallyFinite (fun j => Set.range (middleLevelBeltTube5D H j)) := by
    intro m₁
    by_cases hm : m₁ ∈ B_top
    · set m := (H.hiFlow.symm ⟨m₁, hm⟩).1
      obtain ⟨O_mid, hO_nhds, hO_fin⟩ := H.locallyFinite_hiTube m
      obtain ⟨G₂, hG₂_nhds, hG₂_fin⟩ := H.locallyFinite_hiBelt3 m₁
      have hnhds : (H.hiFlow '' {z | z.1 ∈ O_mid}) ∈ 𝓝 (⟨m₁, hm⟩ : B_top) := by
        rw [← Homeomorph.preimage_symm]
        exact (continuous_subtype_val.comp H.hiFlow.symm.continuous).continuousAt.preimage_mem_nhds hO_nhds
      rw [nhds_induced] at hnhds
      rcases hnhds with ⟨G₁, hG₁_nhds, hG₁_sub⟩
      refine ⟨G₁ ∩ G₂, Filter.inter_mem hG₁_nhds hG₂_nhds, (hO_fin.union hG₂_fin).subset ?_⟩
      rintro j ⟨y, ⟨p, rfl⟩, hy1, hy2⟩
      by_cases hp : ‖p.1.1‖ < 1
      · right; rw [htube_le j p hp.le] at hy2; exact ⟨_, ⟨_, rfl⟩, hy2⟩
      · push Not at hp; left
        have hge := htube_ge j p hp
        have hcod : middleLevelBeltTube5D H j p ∈ B_top := by rw [hge]; exact (H.hiFlow _).2
        rcases hG₁_sub (show (⟨middleLevelBeltTube5D H j p, hcod⟩ : B_top).1 ∈ G₁ from hy1) with ⟨z, hzO, hzEq⟩
        exact ⟨z.1, ⟨_, (congrArg Subtype.val (H.hiFlow.injective (hzEq.trans (Subtype.ext hge)))).symm⟩, hzO⟩
    · rw [Set.mem_compl_iff, not_not] at hm
      rcases mem_iUnion.mp hm with ⟨k, q, hnotA, hqEq⟩
      have hopen : IsOpen (cap k '' {p : unitDisk 3 × unitSphere 2 | ‖p.1.1‖ < 1}) :=
        isOpen_disk_sphere_tube' (n := 3) (m := 1) (by decide) zero_lt_one (cap k) (hcap_cont k) (hcap_inj k)
      let d := modelH3ToDiskCap (H.hi_r₀_pos k) ⟨q.1, q.2.1⟩
      have hu : d.2.1 ∈ unitSphere 2 := (modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos k) ⟨q.1, q.2.1⟩).mpr q.2
      have hlt1 : ‖d.1.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp d.1.2) fun h =>
        hnotA ((modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos k) ⟨q.1, q.2.1⟩).mp (mem_sphere_zero_iff_norm.mpr h))
      have hm₁_mem : m₁ ∈ cap k '' {p : unitDisk 3 × unitSphere 2 | ‖p.1.1‖ < 1} := by
        refine ⟨(d.1, ⟨d.2.1, hu⟩), hlt1, ?_⟩
        rw [← hqEq]; dsimp only [cap]; congr 1; apply Subtype.ext; dsimp only
        have hd : (d.1, (⟨d.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp hu))⟩ : unitDisk 2)) = d :=
          Prod.ext rfl (Subtype.ext rfl)
        rw [hd]; exact congrArg Subtype.val ((modelH3ToDiskCap (H.hi_r₀_pos k)).symm_apply_apply ⟨q.1, q.2.1⟩)
      refine ⟨cap k '' {p | ‖p.1.1‖ < 1}, hopen.mem_nhds hm₁_mem, (Set.finite_singleton k).subset ?_⟩
      rintro j ⟨y, hyj, ⟨p, _, rfl⟩⟩; by_contra hne
      have hp1 : ‖p.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
      let p' : closedBall (0 : Euc 3) 2 × unitSphere 2 :=
        (⟨p.1.1, mem_closedBall_zero_iff.mpr (hp1.trans (by norm_num))⟩, p.2)
      exact Set.disjoint_left.mp (htube_disj hne) hyj ⟨p', htube_le k p' hp1⟩
  have htube_open (j : κ) : IsOpen (middleLevelBeltTube5D H j '' {p | ‖p.1.1‖ < 2}) :=
    isOpen_disk_sphere_tube' (n := 3) (m := 1) (by decide) (by norm_num) (middleLevelBeltTube5D H j)
      (htube_cont j) (htube_inj j)
  have htube_cl (j : κ) : middleLevelBeltTube5D H j '' {p | ‖p.1.1‖ ≤ 1} = range (H.hiBelt3 j) := by
    rw [← hcap_range j]; ext x; constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨(⟨p.1.1, mem_closedBall_zero_iff.mpr hp⟩, p.2), (htube_le j p hp).symm⟩
    · rintro ⟨q, rfl⟩
      have hq : ‖q.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2
      let q' : closedBall (0 : Euc 3) 2 × unitSphere 2 :=
        (⟨q.1.1, mem_closedBall_zero_iff.mpr (hq.trans (by norm_num))⟩, q.2)
      exact ⟨q', hq, htube_le j q' hq⟩
  have htube_op (j : κ) :
      middleLevelBeltTube5D H j '' {p | ‖p.1.1‖ < 1} = H.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3} := by
    ext x; constructor
    · rintro ⟨p, hp, rfl⟩; have hp' : ‖p.1.1‖ < 1 := hp; rw [htube_le j p hp'.le]
      let d2 : unitDisk 2 := ⟨p.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p.2.2))⟩
      let qH3 : ModelH3 := (modelH3ToDiskCap (H.hi_r₀_pos j)).symm (⟨p.1.1, mem_closedBall_zero_iff.mpr hp'.le⟩, d2)
      have hB : qH3.1 ∈ ModelBelt3 := by
        rw [← modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j), (modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]; exact p.2.2
      have hnotA : qH3.1 ∉ ModelAttach3 := by
        rw [← modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j), (modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]
        intro h; exact ne_of_lt hp' (mem_sphere_zero_iff_norm.mp h)
      exact ⟨⟨qH3.1, hB⟩, hnotA, rfl⟩
    · rintro ⟨q, hnotA, rfl⟩
      let d := modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩
      have hu : d.2.1 ∈ unitSphere 2 := (modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).mpr q.2
      have hlt1 : ‖d.1.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp d.1.2) fun h =>
        hnotA ((modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).mp (mem_sphere_zero_iff_norm.mpr h))
      let d' : closedBall (0 : Euc 3) 2 × unitSphere 2 :=
        (⟨d.1.1, mem_closedBall_zero_iff.mpr (hlt1.le.trans (by norm_num))⟩, ⟨d.2.1, hu⟩)
      refine ⟨d', hlt1, ?_⟩
      rw [htube_le j d' hlt1.le]; dsimp only [d', cap]; congr 1; apply Subtype.ext; dsimp only
      have hd : (d.1, (⟨d.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp hu))⟩ : unitDisk 2)) = d :=
        Prod.ext rfl (Subtype.ext rfl)
      rw [hd]; exact congrArg Subtype.val ((modelH3ToDiskCap (H.hi_r₀_pos j)).symm_apply_apply ⟨q.1, q.2.1⟩)
  obtain ⟨Q, hQ0, hQ1, hQfix, hQtr⟩ := push_off_tubes_general
    (dimH_closedD2_le'.trans_lt (by norm_num : (2 : ENNReal) < 3)) (R := 1) le_rfl (by norm_num)
    (middleLevelBeltTube5D H) htube_cont htube_inj htube_disj htube_lf htube_open J
  refine ⟨Q, hQ0, fun t z => hQfix t _ fun j h => hJ_not_open z j (htube_op j ▸ h),
    fun u j h => hQ1 u j (htube_op j ▸ h), fun t u => ?_⟩
  rcases hQtr t u with h | ⟨j, h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, htube_cl j ▸ h1, htube_cl j ▸ h2⟩

end LowerHalf

/-! ## Section 3 — Simultaneous Controlled Loop Filling in `M_mid`, `M_mid \ T`, and `M_mid \ S` -/

section SimultaneousHalfComplements

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius} (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ)
  {M N : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc4 M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace Euc4 N]
  {c₂ c₃ : ℕ → ℕ}
  (R : Regular23HandleCobordism5D (CappedCylinder U) P M N (Σ n, Fin (c₂ n)) (Σ n, Fin (c₃ n)))

private abbrev midBase' (x : M) : HalfLine := Wctrl.r (R.hi.botEmb x).1
private abbrev topBase' (x : N) : HalfLine := Wctrl.r (R.hi.collarHiHomeo.symm (x, 0)).1.1
private abbrev botBase' (x : P) : HalfLine := Wctrl.r (cappedBottom U x)

private lemma proper_zero_slice' (X : Type*) [TopologicalSpace X] :
    IsProperMap (fun x : X => (x, (0 : unitInterval))) := by
  refine Topology.IsClosedEmbedding.isProperMap ⟨isEmbedding_prodMkLeft _, ?_⟩
  have h : range (fun x : X => (x, (0 : unitInterval))) = Prod.snd ⁻¹' {0} := by
    ext ⟨x, t⟩; simp [eq_comm]
  rw [h]; exact isClosed_singleton.preimage continuous_snd

private lemma proper_midBase' : IsProperMap (midBase' Wctrl R) := by
  have hbot : IsProperMap (fun x : M => (R.hi.botEmb x).1) := by
    have heq : (fun x : M => (R.hi.botEmb x).1) =
        Subtype.val ∘ Subtype.val ∘ R.U_bot.uColHomeo.symm ∘ fun x : M => (x, (0 : unitInterval)) := by
      funext x; exact congrArg Subtype.val (R.hi_bot_eq x)
    rw [heq]
    exact R.C.isClosed_upper.isClosedEmbedding_subtypeVal.isProperMap.comp
      (R.U_bot.isClosed_uCol.isClosedEmbedding_subtypeVal.isProperMap.comp
        (R.U_bot.uColHomeo.symm.isProperMap.comp (proper_zero_slice' M)))
  exact (isProperMap_iff_tendsto_cocompact.2 ⟨Wctrl.continuous_r, Wctrl.proper_r⟩).comp hbot

private lemma proper_topBase' : IsProperMap (topBase' Wctrl R) := by
  have htop : IsProperMap (fun x : N => (R.hi.collarHiHomeo.symm (x, 0)).1.1) :=
    R.C.isClosed_upper.isClosedEmbedding_subtypeVal.isProperMap.comp
      (R.hi.isClosed_collarHi.isClosedEmbedding_subtypeVal.isProperMap.comp
        (R.hi.collarHiHomeo.symm.isProperMap.comp (proper_zero_slice' N)))
  exact (isProperMap_iff_tendsto_cocompact.2 ⟨Wctrl.continuous_r, Wctrl.proper_r⟩).comp htop

private lemma hi_unit_image (j : Σ n, Fin (c₃ n)) {x : M}
    (hx : x ∈ (fun p : closedBall (0 : Euc 2) 2 × unitSphere 3 => R.hiTube j p.swap) '' {p | ‖p.1.1‖ ≤ 1}) :
    x ∈ range (fun q : ModelAttach3 => (R.hi.attach3 j q).1) := by
  rcases hx with ⟨p, hp, rfl⟩
  let d1 : unitDisk 3 := ⟨p.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p.2.2))⟩
  let d2 : unitDisk 2 := ⟨p.1.1, mem_closedBall_zero_iff.mpr hp⟩
  let qH : ModelH3 := (modelH3ToDiskCap (R.hi_r₀_pos j)).symm (d1, d2)
  have hA : qH.1 ∈ ModelAttach3 := by
    rw [← modelH3ToDiskCap_mem_ModelAttach3 (R.hi_r₀_pos j), (modelH3ToDiskCap (R.hi_r₀_pos j)).apply_symm_apply]
    exact p.2.2
  refine ⟨⟨qH.1, hA⟩, ?_⟩
  dsimp only
  rw [R.hiAtt_eq_hiTube j ⟨qH.1, hA⟩]
  have hsub : (⟨qH.1, hA.1⟩ : ModelH3) = qH := Subtype.ext rfl
  congr 1; apply Prod.ext <;> apply Subtype.ext <;>
    simp only [hsub, qH, Homeomorph.apply_symm_apply, d1, d2, Prod.swap]

private lemma lo_unit_image (i : Σ n, Fin (c₂ n)) {x : M}
    (hx : x ∈ R.loTube i '' {p : closedBall (0 : Euc 2) 2 × unitSphere 3 | ‖p.1.1‖ ≤ 1}) :
    x ∈ range (R.lo.belt2 i) := by
  rcases hx with ⟨p, hp, rfl⟩
  let d1 : unitDisk 2 := ⟨p.1.1, mem_closedBall_zero_iff.mpr hp⟩
  let d2 : unitDisk 3 := ⟨p.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p.2.2))⟩
  let qH : ModelH2 := (modelH2ToDiskCap (R.lo_r₀_pos i)).symm (d1, d2)
  have hB : qH.1 ∈ ModelBelt2 := by
    rw [← modelH2ToDiskCap_mem_ModelBelt2 (R.lo_r₀_pos i), (modelH2ToDiskCap (R.lo_r₀_pos i)).apply_symm_apply]
    exact p.2.2
  refine ⟨⟨qH.1, hB⟩, ?_⟩
  rw [R.loBelt_eq_loTube i ⟨qH.1, hB⟩]
  have hsub : (⟨qH.1, hB.1⟩ : ModelH2) = qH := Subtype.ext rfl
  congr 1; apply Prod.ext <;> apply Subtype.ext <;>
    simp only [hsub, qH, Homeomorph.apply_symm_apply, d1, d2]

private lemma hi_open_contains_attach (j : Σ n, Fin (c₃ n)) (q : ModelAttach3) (hq : q.1 ∉ ModelBelt3) :
    (R.hi.attach3 j q).1 ∈
      (fun p : closedBall (0 : Euc 2) 2 × unitSphere 3 => R.hiTube j p.swap) '' {p | ‖p.1.1‖ < 1} := by
  let d := modelH3ToDiskCap (R.hi_r₀_pos j) ⟨q.1, q.2.1⟩
  have hA : d.1.1 ∈ unitSphere 3 := (modelH3ToDiskCap_mem_ModelAttach3 (R.hi_r₀_pos j) ⟨q.1, q.2.1⟩).mpr q.2
  have hlt : ‖d.2.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp d.2.2) fun he =>
    hq ((modelH3ToDiskCap_mem_ModelBelt3 (R.hi_r₀_pos j) ⟨q.1, q.2.1⟩).mp (mem_sphere_zero_iff_norm.mpr he))
  refine ⟨(⟨d.2.1, mem_closedBall_zero_iff.mpr (hlt.le.trans (by norm_num))⟩, ⟨d.1.1, hA⟩), hlt, ?_⟩
  exact (R.hiAtt_eq_hiTube j q).symm

private lemma lo_open_contains_belt (i : Σ n, Fin (c₂ n)) (q : ModelBelt2) (hq : q.1 ∉ ModelA2) :
    R.lo.belt2 i q ∈ R.loTube i '' {p : closedBall (0 : Euc 2) 2 × unitSphere 3 | ‖p.1.1‖ < 1} := by
  let d := modelH2ToDiskCap (R.lo_r₀_pos i) ⟨q.1, q.2.1⟩
  have hB : d.2.1 ∈ unitSphere 3 := (modelH2ToDiskCap_mem_ModelBelt2 (R.lo_r₀_pos i) ⟨q.1, q.2.1⟩).mpr q.2
  have hlt : ‖d.1.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp d.1.2) fun he =>
    hq ((modelH2ToDiskCap_mem_ModelA2 (R.lo_r₀_pos i) ⟨q.1, q.2.1⟩).mp (mem_sphere_zero_iff_norm.mpr he))
  refine ⟨(⟨d.1.1, mem_closedBall_zero_iff.mpr (hlt.le.trans (by norm_num))⟩, ⟨d.2.1, hB⟩), hlt, ?_⟩
  exact (R.loBelt_eq_loTube i q).symm

/-- Controlled loop filling on the bottom 4-manifold `P` directly from `Wctrl`, `D.r₀`, and `L₀`. -/
theorem exists_controlled_loop_filling_bottom_P_5d
    (hδ_small : ∀ t : HalfLine, δ t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (Wctrl.r (cappedBottom U (L₀ (t, x)))) (Wctrl.r (cappedBottom U x)) <
        δ (Wctrl.r (cappedBottom U (L₀ (t, x)))))
    (α : C(BoundaryS1, P)) :
    ∃ J : C(ClosedD2, P),
      (∀ z : BoundaryS1, J (boundaryS1ToD2 z) = α z) ∧
      ∀ u : ClosedD2, ∃ z : BoundaryS1,
        |(botBase' Wctrl (J u)).1 - (botBase' Wctrl (α z)).1| ≤ 1 / 4 := by
  let αW : C(BoundaryS1, CappedCylinder U) := (cappedBottom U).comp α
  obtain ⟨GW, hGW_bdry, hGW_near⟩ := Wctrl.loop_fill αW
  let G₀ : C(ClosedD2, P) := D.r₀.comp GW
  let Hrev : C(unitInterval × BoundaryS1, P) :=
    ⟨fun p => L₀ (unitInterval.symm p.1, α p.2),
      L₀.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        (α.continuous.comp continuous_snd))⟩
  have hG₀_bdry : ∀ z : BoundaryS1, G₀ (boundaryS1ToD2 z) = Hrev (1, z) := fun z => by
    change D.r₀ (GW (boundaryS1ToD2 z)) = L₀ (unitInterval.symm 1, α z)
    rw [hGW_bdry z, unitInterval.symm_one, L₀.apply_zero]; rfl
  obtain ⟨J, hJ_bdry, hJ_range⟩ := paste_loop_homotopy' Hrev G₀ hG₀_bdry
  refine ⟨J, fun z => ?_, fun u => ?_⟩
  · rw [hJ_bdry z]
    change L₀ (unitInterval.symm 0, α z) = α z
    rw [unitInterval.symm_zero, L₀.apply_one]; rfl
  · rcases hJ_range (mem_range_self u) with ⟨w, hw⟩ | ⟨⟨t, z⟩, hz⟩
    · obtain ⟨z, hz_near⟩ := hGW_near w
      have hH0 := Wctrl.track_H₀ (GW w) 0 1
      have h0 : (singleEndProperHCobordismOfCapped hU D eU).H₀ (GW w, 0) = GW w :=
        (singleEndProperHCobordismOfCapped hU D eU).H₀_zero (GW w)
      have h1 : (singleEndProperHCobordismOfCapped hU D eU).H₀ (GW w, 1) = cappedBottom U (G₀ w) := by
        change D.R₀ (unitInterval.symm 1, GW w) = cappedBottom U (D.r₀ (GW w))
        rw [unitInterval.symm_one, D.R₀.apply_zero]; rfl
      rw [h0, h1, Subtype.dist_eq, Real.dist_eq] at hH0
      rw [Subtype.dist_eq, Real.dist_eq] at hz_near
      change |(Wctrl.r (GW w)).1 - (Wctrl.r (cappedBottom U (α z))).1| < δ (Wctrl.r (GW w)) at hz_near
      have hd1 : δ (Wctrl.r (GW w)) ≤ 1 / 8 := hδ_small _
      refine ⟨z, ?_⟩
      rw [← hw]
      change |(Wctrl.r (cappedBottom U (G₀ w))).1 - (Wctrl.r (cappedBottom U (α z))).1| ≤ 1 / 4
      rw [abs_lt] at hH0 hz_near
      rw [abs_le]
      constructor <;> linarith [hH0.1, hH0.2, hz_near.1, hz_near.2, hd1]
    · have htr := hL₀_track (α z) (unitInterval.symm t)
      rw [Subtype.dist_eq, Real.dist_eq] at htr
      have hd1 : δ (Wctrl.r (cappedBottom U (L₀ (unitInterval.symm t, α z)))) ≤ 1 / 8 := hδ_small _
      refine ⟨z, ?_⟩
      rw [← hz]
      change |(Wctrl.r (cappedBottom U (L₀ (unitInterval.symm t, α z)))).1 - (Wctrl.r (cappedBottom U (α z))).1| ≤ 1 / 4
      linarith

/-- **Controlled Loop Filling in the Lower Half-Complement `M_mid \ S` (`exists_controlled_loop_filling_compl_belt_const_5d`)**:
For ANY continuous loop `γ : C(BoundaryS1, M)` disjoint from ALL 2-handle belt 2-spheres
`⋃ i θ, R.loTube i (0, θ)`, produces a filling disc `G : C(ClosedD2, M)` strictly inside
`M \ ⋃ i θ, R.loTube i (0, θ)` with uniform `midBase`-deviation `≤ 12 * ctrl.K + 1`! -/
theorem exists_controlled_loop_filling_compl_belt_const_5d
    (ctrl : Regular23SlabControl5D Wctrl R)
    (hδ_small : ∀ t : HalfLine, δ t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (Wctrl.r (cappedBottom U (L₀ (t, x)))) (Wctrl.r (cappedBottom U x)) <
        δ (Wctrl.r (cappedBottom U (L₀ (t, x)))))
    (γ : C(BoundaryS1, M))
    (havoid : ∀ (z : BoundaryS1) (i : Σ n, Fin (c₂ n)) (θ : unitSphere 3),
      γ z ≠ R.loTube i (⟨0, by simp⟩, θ)) :
    ∃ G : C(ClosedD2, M),
      (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
      (∀ (u : ClosedD2) (i : Σ n, Fin (c₂ n)) (θ : unitSphere 3),
        G u ≠ R.loTube i (⟨0, by simp⟩, θ)) ∧
      ∀ u : ClosedD2, ∃ z : BoundaryS1,
        |(midBase' Wctrl R (G u)).1 - (midBase' Wctrl R (γ z)).1| ≤ 12 * (ctrl.K : ℝ) + 1 := by
  classical
  let K : ℝ := ctrl.K
  have hK : 0 ≤ K := Nat.cast_nonneg ctrl.K
  let : CompactSpace (unitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hopen_lo (i : Σ n, Fin (c₂ n)) : IsOpen (R.loTube i '' {p | ‖p.1.1‖ < 2}) :=
    isOpen_disk_sphere_tube' (n := 2) (m := 2) (by decide) (by norm_num) (R.loTube i)
      (R.continuous_loTube i) (R.injective_loTube i)
  obtain ⟨L, hL₀, hL_avoid, hL₁, hLtrack⟩ := radial_push_off_core_tubes_4d
    R.loTube R.continuous_loTube R.injective_loTube R.disjoint_loTube R.locallyFinite_loTube
    hopen_lo γ havoid
  -- Control relation across `R.C` + `R.U_bot`: `|midBase m - Wctrl.r (R.lo.topEmb m)| ≤ K`
  have hmid_loTop (m : M) :
      |(midBase' Wctrl R m).1 - (Wctrl.r (R.lo.topEmb m).1).1| ≤ K := by
    have hhi_eq : (R.hi.botEmb m).1 = (R.C.collarHomeo.symm (m, 1)).1 := by
      rw [R.hi_bot_eq m]; exact R.U_bot.uCol_zero_mem_collar m
    simpa only [midBase', hhi_eq] using ctrl.collarMid_ctrl m 1
  -- Control relation on `R.lo.belt2 i`: `|midBase x - i.1| ≤ 2 * K`
  have hmid_belt (i : Σ n, Fin (c₂ n)) {x : M} (hx : x ∈ range (R.lo.belt2 i)) :
      |(midBase' Wctrl R x).1 - (i.1 : ℝ)| ≤ 2 * K := by
    rcases hx with ⟨q, rfl⟩
    have h1 := hmid_loTop (R.lo.belt2 i q)
    have h2 : |(Wctrl.r (R.lo.topEmb (R.lo.belt2 i q)).1).1 - (i.1 : ℝ)| ≤ K := by
      rw [R.lo.topEmb_belt2 i q]; exact ctrl.h2_ctrl i ⟨q.1, q.2.1⟩
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- Control relation on `R.lo.A i`: `|botBase x - i.1| ≤ 2 * K`
  have hbot_A (i : Σ n, Fin (c₂ n)) {x : P} (hx : x ∈ R.lo.A i) :
      |(botBase' Wctrl x).1 - (i.1 : ℝ)| ≤ 2 * K := by
    let q := (R.lo.attach2 i).symm ⟨x, hx⟩
    have hxq : (R.lo.attach2 i q).1 = x := congrArg Subtype.val ((R.lo.attach2 i).apply_symm_apply ⟨x, hx⟩)
    have h1 := ctrl.collarLo_ctrl x ⟨1 / 3, by norm_num, le_rfl⟩
    have h2 : (R.lo.collarLoHomeo.symm (x, ⟨1 / 3, by norm_num, le_rfl⟩)).1.1 =
        ((R.lo.h2Chart i).symm ⟨q.1, q.2.1⟩).1.1 := by
      rw [← hxq]; exact (congrArg Subtype.val (R.lo.h2_attach_eq i q)).symm
    have h3 := ctrl.h2_ctrl i ⟨q.1, q.2.1⟩
    rw [h2] at h1
    change |(Wctrl.r (cappedBottom U x)).1 - (i.1 : ℝ)| ≤ 2 * K
    rw [abs_le] at h1 h3 ⊢; constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
  -- Control relation along `R.loFlow`: `|midBase (R.loFlow m) - botBase m| ≤ 2 * K`
  have hloFlow_ctrl (m : ((⋃ i, (fun q : ModelA2 => (R.lo.attach2 i q).1) '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set P)) :
      |(midBase' Wctrl R (R.loFlow m).1).1 - (botBase' Wctrl m.1).1| ≤ 2 * K := by
    have h1 := hmid_loTop (R.loFlow m).1
    have h2 : (R.lo.topEmb (R.loFlow m).1).1 = (R.lo.collarLoHomeo.symm (m.1, ⟨1 / 3, by norm_num, le_rfl⟩)).1.1 :=
      R.loFlow_collar m
    have h3 := ctrl.collarLo_ctrl m.1 ⟨1 / 3, by norm_num, le_rfl⟩
    rw [← h2] at h3
    rw [abs_le] at h1 h3 ⊢; constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
  have hLclose (t : unitInterval) (z : BoundaryS1) :
      |(midBase' Wctrl R (L (t, z))).1 - (midBase' Wctrl R (γ z)).1| ≤ 4 * K := by
    rcases hLtrack t z with h | ⟨i, h1, h2⟩
    · rw [h, sub_self, abs_zero]; positivity
    · have ha := hmid_belt i (lo_unit_image R i h1)
      have hb := hmid_belt i (lo_unit_image R i h2)
      rw [abs_le] at ha hb ⊢; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  -- Map `L (1, ·)` down to `P` via `R.loFlow.symm`
  let B_mid : Set M := (⋃ i, R.lo.belt2 i '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ
  have hB_mem (z : BoundaryS1) : L (1, z) ∈ B_mid := by
    intro hmem
    rcases mem_iUnion.mp hmem with ⟨i, q, hnotA, hqEq⟩
    exact hL₁ z i (hqEq ▸ lo_open_contains_belt R i q hnotA)
  let v (z : BoundaryS1) : B_mid := ⟨L (1, z), hB_mem z⟩
  let α : C(BoundaryS1, P) :=
    ⟨fun z => (R.loFlow.symm (v z)).1,
      continuous_subtype_val.comp (R.loFlow.symm.continuous.comp
        ((L.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _))⟩
  obtain ⟨J, hJ_bdry, hJ_close⟩ := exists_controlled_loop_filling_bottom_P_5d Wctrl hδ_small L₀ hL₀_track α
  have hJ_avoid_bdry (z : BoundaryS1) (i : Σ n, Fin (c₂ n)) :
      J (boundaryS1ToD2 z) ∉ (fun r : ModelA2 => (R.lo.attach2 i r).1) '' {r : ModelA2 | r.1 ∉ ModelBelt2} := by
    rw [hJ_bdry z]
    intro hmem
    exact (R.loFlow.symm (v z)).2 (mem_iUnion.mpr ⟨i, hmem⟩)
  obtain ⟨Q, -, hQ_bdry, hQ₁, hQtrack⟩ := exists_disc_push_off_attach2_open_tubes_5d R J hJ_avoid_bdry
  let A_bot : Set P := (⋃ i, (fun r : ModelA2 => (R.lo.attach2 i r).1) '' {r : ModelA2 | r.1 ∉ ModelBelt2})ᶜ
  have hQ_dom (u : ClosedD2) : Q (1, u) ∈ A_bot := by
    intro hmem
    rcases mem_iUnion.mp hmem with ⟨i, hi⟩
    exact hQ₁ u i hi
  let q (u : ClosedD2) : A_bot := ⟨Q (1, u), hQ_dom u⟩
  have hQ_close (u : ClosedD2) :
      |(botBase' Wctrl (Q (1, u))).1 - (botBase' Wctrl (J u)).1| ≤ 4 * K := by
    rcases hQtrack 1 u with h | ⟨i, h1, h2⟩
    · rw [h, sub_self, abs_zero]; positivity
    · have ha := hbot_A i h1; have hb := hbot_A i h2
      rw [abs_le] at ha hb ⊢; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  let F₀ : C(ClosedD2, M) :=
    ⟨fun u => (R.loFlow (q u)).1,
      continuous_subtype_val.comp (R.loFlow.continuous.comp
        ((Q.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _))⟩
  have hF₀_bdry (z : BoundaryS1) : F₀ (boundaryS1ToD2 z) = L (1, z) := by
    change (R.loFlow (q (boundaryS1ToD2 z))).1 = L (1, z)
    have hq_eq : q (boundaryS1ToD2 z) = R.loFlow.symm (v z) := by
      apply Subtype.ext; change Q (1, boundaryS1ToD2 z) = (R.loFlow.symm (v z)).1
      rw [hQ_bdry 1 z, hJ_bdry z]; rfl
    rw [hq_eq, R.loFlow.apply_symm_apply]
  have hF₀_avoid (u : ClosedD2) (i : Σ n, Fin (c₂ n)) (θ : unitSphere 3) :
      F₀ u ≠ R.loTube i (⟨0, by simp⟩, θ) := by
    intro hEq
    have hmem : R.loTube i (⟨0, by simp⟩, θ) ∈ B_mid := hEq ▸ (R.loFlow (q u)).2
    have h1 : 1 ≤ ‖(0 : Euc 2)‖ := (loTube_mem_loFlowCodom_iff R i (⟨0, by simp⟩, θ)).mp hmem
    rw [norm_zero] at h1; linarith
  obtain ⟨G, hG_bdry, hG_range⟩ := paste_loop_homotopy' L F₀ hF₀_bdry
  refine ⟨G, fun z => (hG_bdry z).trans (hL₀ z), fun u i θ => ?_, fun u => ?_⟩
  · rcases hG_range (mem_range_self u) with ⟨w, hw⟩ | ⟨⟨t, z⟩, hz⟩
    · exact hw ▸ hF₀_avoid w i θ
    · exact hz ▸ hL_avoid t z i θ
  · rcases hG_range (mem_range_self u) with ⟨w, hw⟩ | ⟨⟨t, z⟩, hz⟩
    · obtain ⟨z, hz_J⟩ := hJ_close w
      have h1 := hloFlow_ctrl (q w)
      have h2 := hQ_close w
      have h3 := hloFlow_ctrl (R.loFlow.symm (v z))
      rw [R.loFlow.apply_symm_apply] at h3
      have h4 := hLclose 1 z
      refine ⟨z, ?_⟩
      rw [← hw]
      change |(midBase' Wctrl R (R.loFlow (q w)).1).1 - (midBase' Wctrl R (γ z)).1| ≤ 12 * K + 1
      change |(botBase' Wctrl (J w)).1 - (botBase' Wctrl (R.loFlow.symm (v z)).1).1| ≤ 1 / 4 at hz_J
      rw [abs_le] at h1 h2 h3 h4 hz_J ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, hz_J.1, hz_J.2]
    · exact ⟨z, hz ▸ (hLclose t z).trans (by linarith)⟩

set_option maxHeartbeats 1200000 in
/-- **Controlled Loop Filling in the Upper Half-Complement `M_mid \ T` (`exists_controlled_loop_filling_compl_att_const_5d`)**:
Given a radial coarsening `τ` on `topBase`, for ANY continuous loop `γ : C(BoundaryS1, M)` disjoint
from ALL 3-handle attaching 2-spheres `⋃ j θ, R.hiTube j (θ, 0)`, produces a filling disc
`G : C(ClosedD2, M)` strictly inside `M \ ⋃ j θ, R.hiTube j (θ, 0)` with uniform `τ ∘ midBase`-deviation
`≤ 4 * ctrl.K + 2`! -/
theorem exists_controlled_loop_filling_compl_att_const_5d
    (ctrl : Regular23SlabControl5D Wctrl R) (eTop : N ≃ₜ Euc4)
    {τ : HalfLine → HalfLine} (hτ : LipschitzWith 1 τ)
    (hrad : ∀ x y : N, ‖eTop x‖ ≤ ‖eTop y‖ → (τ (topBase' Wctrl R x)).1 ≤ (τ (topBase' Wctrl R y)).1 + 2)
    (γ : C(BoundaryS1, M))
    (havoid : ∀ (z : BoundaryS1) (j : Σ n, Fin (c₃ n)) (θ : unitSphere 3),
      γ z ≠ R.hiTube j (θ, ⟨0, by simp⟩)) :
    ∃ G : C(ClosedD2, M),
      (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
      (∀ (u : ClosedD2) (j : Σ n, Fin (c₃ n)) (θ : unitSphere 3),
        G u ≠ R.hiTube j (θ, ⟨0, by simp⟩)) ∧
      ∀ u : ClosedD2, ∃ z : BoundaryS1,
        |(τ (midBase' Wctrl R (G u))).1 - (τ (midBase' Wctrl R (γ z))).1| ≤ 4 * (ctrl.K : ℝ) + 2 := by
  classical
  let K : ℝ := ctrl.K
  have hK : 0 ≤ K := Nat.cast_nonneg ctrl.K
  let r := τ ∘ midBase' Wctrl R
  let b := τ ∘ topBase' Wctrl R
  have hτle (x y : HalfLine) : |(τ x).1 - (τ y).1| ≤ |x.1 - y.1| := by
    simpa only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] using hτ.dist_le_mul x y
  let : CompactSpace (unitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let midT (j : Σ n, Fin (c₃ n)) (p : closedBall (0 : Euc 2) 2 × unitSphere 3) : M := R.hiTube j p.swap
  have hmidT_range (j : Σ n, Fin (c₃ n)) : range (midT j) = range (R.hiTube j) :=
    Prod.swap_surjective.range_comp _
  have hopen_hi (j : Σ n, Fin (c₃ n)) : IsOpen (midT j '' {p | ‖p.1.1‖ < 2}) :=
    isOpen_disk_sphere_tube' (n := 2) (m := 2) (by decide) (by norm_num) (midT j)
      ((R.continuous_hiTube j).comp continuous_swap) ((R.injective_hiTube j).comp Prod.swap_injective)
  obtain ⟨L, hL₀, hL_avoid, hL₁, hLtrack⟩ := radial_push_off_core_tubes_4d
    midT (fun j => (R.continuous_hiTube j).comp continuous_swap)
    (fun j => (R.injective_hiTube j).comp Prod.swap_injective)
    (by intro a b hne; simpa [hmidT_range] using R.disjoint_hiTube hne)
    (by simpa [hmidT_range] using R.locallyFinite_hiTube)
    hopen_hi γ havoid
  have hmid_att (j : Σ n, Fin (c₃ n)) {x : M}
      (hx : x ∈ midT j '' {p | ‖p.1.1‖ ≤ 1}) : |(midBase' Wctrl R x).1 - (j.1 : ℝ)| ≤ K := by
    obtain ⟨q, rfl⟩ := hi_unit_image R j hx
    change |(Wctrl.r (R.hi.botEmb (R.hi.attach3 j q).1).1).1 - (j.1 : ℝ)| ≤ K
    rw [R.hi.botEmb_attach3]
    exact ctrl.h3_ctrl j ⟨q.1, q.2.1⟩
  have htop_belt (j : Σ n, Fin (c₃ n)) {x : N}
      (hx : x ∈ range (R.hiBelt3 j)) : |(topBase' Wctrl R x).1 - (j.1 : ℝ)| ≤ K := by
    obtain ⟨q, rfl⟩ := hx
    change |(Wctrl.r (R.hi.collarHiHomeo.symm (R.hiBelt3 j q, 0)).1.1).1 - (j.1 : ℝ)| ≤ K
    rw [R.hiBelt3_collar]
    exact ctrl.h3_ctrl j ⟨q.1, q.2.1⟩
  have hLclose (t : unitInterval) (z : BoundaryS1) :
      |(r (L (t, z))).1 - (r (γ z)).1| ≤ 2 * K := by
    rcases hLtrack t z with h | ⟨j, h1, h2⟩
    · rw [h, sub_self, abs_zero]; positivity
    · have ha := hmid_att j h1; have hb := hmid_att j h2
      refine (hτle _ _).trans ?_
      rw [abs_le] at ha hb ⊢; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hflow (v : _) : b (R.hiFlow v).1 = r v.1 :=
    congrArg (fun w : R.C.upper => τ (Wctrl.r w.1)) (R.hiFlow_collar v)
  let A_mid : Set M := (⋃ j, (fun q : ModelAttach3 => (R.hi.attach3 j q).1) '' {q | q.1 ∉ ModelBelt3})ᶜ
  let B_top : Set N := (⋃ j, R.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ
  have hA_mem (z : BoundaryS1) : L (1, z) ∈ A_mid := by
    intro hmem
    rcases mem_iUnion.mp hmem with ⟨j, q, hnotB, hqEq⟩
    exact hL₁ z j (hqEq ▸ hi_open_contains_attach R j q hnotB)
  let v (z : BoundaryS1) : A_mid := ⟨L (1, z), hA_mem z⟩
  let β : C(BoundaryS1, N) :=
    ⟨fun z => (R.hiFlow (v z)).1,
      continuous_subtype_val.comp (R.hiFlow.continuous.comp
        ((L.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _))⟩
  -- Fill `β` in `N ≃ₜ Euc4` by shell disc
  let γE : C(BoundaryS1, Euc4) := ⟨fun z => eTop (β z), eTop.continuous.comp β.continuous⟩
  let : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hrank : 1 < Module.rank ℝ (Euc 2) := by
    rw [← Module.finrank_eq_rank (R := ℝ) (M := Euc 2), finrank_euclideanSpace_fin]; norm_num
  have hpc : IsPathConnected (sphere (0 : Euc 2) 1) := isPathConnected_sphere hrank 0 zero_le_one
  let f (z : BoundaryS1) := ‖γE z‖
  have hf : Continuous f := γE.continuous.norm
  obtain ⟨z₀, hz₀⟩ := hpc.nonempty
  have hne : (range f).Nonempty := ⟨f ⟨z₀, hz₀⟩, mem_range_self _⟩
  have hpre : IsPreconnected (range f) := by
    let : PathConnectedSpace BoundaryS1 := isPathConnected_iff_pathConnectedSpace.mp hpc
    rw [← image_univ]; exact isPreconnected_univ.image f hf.continuousOn
  obtain ⟨_, ⟨zmin, rfl⟩, hmin⟩ := (isCompact_range hf).exists_isMinOn hne continuousOn_id
  obtain ⟨_, ⟨zmax, rfl⟩, hmax⟩ := (isCompact_range hf).exists_isMaxOn hne continuousOn_id
  obtain ⟨Ge, hGe, hshell⟩ := euc4_shell_loop_extends γE
    (fun z => hmin (mem_range_self z)) (fun z => hmax (mem_range_self z))
  let J : C(ClosedD2, N) := ⟨fun u => eTop.symm (Ge u), eTop.symm.continuous.comp Ge.continuous⟩
  have hJ_bdry (z : BoundaryS1) : J (boundaryS1ToD2 z) = β z := by
    change eTop.symm (Ge (boundaryS1ToD2 z)) = β z
    rw [hGe]; exact eTop.symm_apply_apply (β z)
  have hJ_close (u : ClosedD2) : ∃ z : BoundaryS1, |(b (J u)).1 - (b (β z)).1| ≤ 2 := by
    obtain ⟨z, hz⟩ := hpre.Icc_subset (mem_range_self zmin) (mem_range_self zmax) (hshell u)
    have hrel : ‖eTop (β z)‖ = ‖eTop (J u)‖ := by
      change ‖γE z‖ = ‖eTop (eTop.symm (Ge u))‖; rw [eTop.apply_symm_apply]; exact hz
    have h1 := hrad (β z) (J u) hrel.le
    have h2 := hrad (J u) (β z) hrel.ge
    refine ⟨z, abs_le.mpr ?_⟩
    dsimp only [b, Function.comp_apply]
    constructor <;> linarith
  -- Push `J` off open 3-handle belt tubes in `N` via `exists_disc_push_off_hiBelt_open_tubes_5d`!
  obtain ⟨Q, -, hQ_bdry, hQ₁, hQtrack⟩ := exists_disc_push_off_hiBelt_open_tubes_5d R J fun z j h => by
    rw [hJ_bdry z] at h
    exact (R.hiFlow (v z)).2 (mem_iUnion.mpr ⟨j, h⟩)
  have hQ_dom (u : ClosedD2) : Q (1, u) ∈ B_top := by
    intro hmem; rcases mem_iUnion.mp hmem with ⟨j, hj⟩; exact hQ₁ u j hj
  let q (u : ClosedD2) : B_top := ⟨Q (1, u), hQ_dom u⟩
  have hQ_close (u : ClosedD2) : |(b (Q (1, u))).1 - (b (J u)).1| ≤ 2 * K := by
    rcases hQtrack 1 u with h | ⟨j, h1, h2⟩
    · rw [h, sub_self, abs_zero]; positivity
    · have ha := htop_belt j h1; have hb := htop_belt j h2
      refine (hτle _ _).trans ?_
      rw [abs_le] at ha hb ⊢; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  let F₀ : C(ClosedD2, M) :=
    ⟨fun u => (R.hiFlow.symm (q u)).1,
      continuous_subtype_val.comp (R.hiFlow.symm.continuous.comp
        ((Q.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _))⟩
  have hF₀_bdry (z : BoundaryS1) : F₀ (boundaryS1ToD2 z) = L (1, z) := by
    change (R.hiFlow.symm (q (boundaryS1ToD2 z))).1 = L (1, z)
    have hq_eq : q (boundaryS1ToD2 z) = R.hiFlow (v z) := by
      apply Subtype.ext; change Q (1, boundaryS1ToD2 z) = (R.hiFlow (v z)).1
      rw [hQ_bdry 1 z, hJ_bdry z]; rfl
    rw [hq_eq, R.hiFlow.symm_apply_apply]
  have hF₀_avoid (u : ClosedD2) (j : Σ n, Fin (c₃ n)) (θ : unitSphere 3) :
      F₀ u ≠ R.hiTube j (θ, ⟨0, by simp⟩) := by
    intro hEq
    have hmem : R.hiTube j (θ, ⟨0, by simp⟩) ∈ A_mid := hEq ▸ (R.hiFlow.symm (q u)).2
    have hzero : R.hiTube j (θ, ⟨0, by simp⟩) ∈
        (fun r : ModelAttach3 => (R.hi.attach3 j r).1) '' {r : ModelAttach3 | r.1 ∉ ModelBelt3} := by
      let d1 : unitDisk 3 := ⟨θ.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp θ.2))⟩
      let qH3 : ModelH3 := (modelH3ToDiskCap (R.hi_r₀_pos j)).symm (d1, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hA : qH3.1 ∈ ModelAttach3 := by
        rw [← modelH3ToDiskCap_mem_ModelAttach3 (R.hi_r₀_pos j), (modelH3ToDiskCap (R.hi_r₀_pos j)).apply_symm_apply]; exact θ.2
      have hnotB : qH3.1 ∉ ModelBelt3 := by
        rw [← modelH3ToDiskCap_mem_ModelBelt3 (R.hi_r₀_pos j), (modelH3ToDiskCap (R.hi_r₀_pos j)).apply_symm_apply]
        intro h; have h1 := mem_sphere_zero_iff_norm.mp h; rw [norm_zero] at h1; linarith
      refine ⟨⟨qH3.1, hA⟩, hnotB, ?_⟩
      dsimp only
      rw [R.hiAtt_eq_hiTube j ⟨qH3.1, hA⟩]
      have hsub : (⟨qH3.1, hA.1⟩ : ModelH3) = qH3 := Subtype.ext rfl
      congr 1; apply Prod.ext <;> apply Subtype.ext <;> simp only [hsub, qH3, Homeomorph.apply_symm_apply, d1]
    exact hmem (mem_iUnion.mpr ⟨j, hzero⟩)
  obtain ⟨G, hG_bdry, hG_range⟩ := paste_loop_homotopy' L F₀ hF₀_bdry
  refine ⟨G, fun z => (hG_bdry z).trans (hL₀ z), fun u j θ => ?_, fun u => ?_⟩
  · rcases hG_range (mem_range_self u) with ⟨w, hw⟩ | ⟨⟨t, z⟩, hz⟩
    · exact hw ▸ hF₀_avoid w j θ
    · exact hz ▸ hL_avoid t z j θ
  · rcases hG_range (mem_range_self u) with ⟨w, hw⟩ | ⟨⟨t, z⟩, hz⟩
    · obtain ⟨z, hz_J⟩ := hJ_close w
      have h1 := hQ_close w
      have h2 := hLclose 1 z
      have hFctrl : r (G u) = b (Q (1, w)) := by
        rw [← hw]; change r (R.hiFlow.symm (q w)).1 = b (q w).1
        rw [← hflow (R.hiFlow.symm (q w)), R.hiFlow.apply_symm_apply]
      have hbctrl : b (β z) = r (L (1, z)) := hflow (v z)
      rw [← hbctrl] at h2
      refine ⟨z, ?_⟩
      change |(r (G u)).1 - (r (γ z)).1| ≤ 4 * K + 2
      rw [hFctrl]
      rw [abs_le] at h1 h2 hz_J ⊢; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hz_J.1, hz_J.2]
    · exact ⟨z, hz ▸ (hLclose t z).trans (by linarith)⟩

private def gridInterp' (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  let n := ⌊x⌋₊
  (1 - (x - n)) * a n + (x - n) * a (n + 1)

private theorem exists_radial_coarsening' {N : Type*} [TopologicalSpace N]
    (e : N ≃ₜ Euc4) (b : N → HalfLine) (hb : IsProperMap b) :
    ∃ τ : HalfLine → HalfLine, LipschitzWith 1 τ ∧ IsProperMap τ ∧
      ∀ x y, ‖e x‖ ≤ ‖e y‖ → (τ (b x)).1 ≤ (τ (b y)).1 + 2 := by
  classical
  let I (t : ℝ) : Set HalfLine := {x | x.1 ≤ t}
  have hI (t : ℝ) : IsCompact (I t) := by
    have he : (Subtype.val : HalfLine → ℝ) '' I t = Icc 0 t := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
      · intro hx; exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
    exact Topology.IsInducing.subtypeVal'.isCompact_iff.mpr (he.symm ▸ isCompact_Icc)
  have hex (t : ℝ) : ∃ B : ℝ, ∀ x y, (b y).1 ≤ t → ‖e x‖ ≤ ‖e y‖ → (b x).1 ≤ B := by
    obtain ⟨m, hm⟩ := ((hb.isCompact_preimage (hI t)).image e.continuous.norm).bddAbove
    obtain ⟨B, hB⟩ := (((isCompact_closedBall (0 : Euc4) m).image e.symm.continuous).image
      (continuous_subtype_val.comp hb.continuous)).bddAbove
    exact ⟨B, fun x y hy hxy => hB (mem_image_of_mem _ ⟨e x,
      mem_closedBall_zero_iff.mpr (hxy.trans (hm (mem_image_of_mem _ hy))), e.symm_apply_apply x⟩)⟩
  choose B hB using hex
  let a : ℕ → ℝ := Nat.rec 0 (fun n u => max (u + 1) (B (n + u)))
  have ha0 : a 0 = 0 := rfl
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun n => lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have hge (x : ℝ) (n : ℕ) (h₁ : (n : ℝ) ≤ x) (h₂ : x ≤ n + 1) :
      gridInterp' a x = (1 - (x - n)) * a n + (x - n) * a (n + 1) := by
    rcases lt_or_eq_of_le h₂ with hlt | rfl
    · have hfl : ⌊x⌋₊ = n := Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) n]) |>.2 ⟨h₁, hlt⟩
      simp [gridInterp', hfl]
    · have hfl : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by exact_mod_cast Nat.floor_natCast (n + 1)
      simp [gridInterp', hfl]
  have hbd {x : ℝ} {n : ℕ} (h₁ : (n : ℝ) ≤ x) (h₂ : x ≤ n + 1) :
      a n ≤ gridInterp' a x ∧ gridInterp' a x ≤ a (n + 1) := by
    rw [hge x n h₁ h₂]; have hmono := ha.monotone (Nat.le_succ n)
    constructor <;> nlinarith
  have hcont_g : Continuous (gridInterp' a) := by
    have hIcc (n : ℕ) : ContinuousOn (gridInterp' a) (Icc (n : ℝ) (n + 1)) := by
      have hlin : Continuous (fun x : ℝ => (1 - (x - (n : ℝ))) * a n + (x - (n : ℝ)) * a (n + 1)) := by fun_prop
      exact hlin.continuousOn.congr fun x hx => hge x n hx.1 hx.2
    rw [continuous_iff_continuousAt]; intro x
    by_cases hx : x < 0
    · have hev : gridInterp' a =ᶠ[𝓝 x] fun y => (1 - y) * a 0 + y * a 1 := by
        filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
        have hy' : y < 0 := hy
        have hfl0 : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        simp [gridInterp', hfl0]
      exact (Continuous.continuousAt (by fun_prop)).congr hev.symm
    · push Not at hx
      rcases lt_or_eq_of_le (Nat.floor_le hx) with hlt | heq
      · exact (hIcc ⌊x⌋₊).continuousAt (Icc_mem_nhds hlt (Nat.lt_floor_add_one x))
      · cases hfl : ⌊x⌋₊ with
        | zero =>
          have hx0 : x = 0 := by rw [hfl] at heq; simpa using heq.symm
          subst hx0
          have hneg : ContinuousOn (gridInterp' a) (Iic (0 : ℝ)) := by
            have hlin : Continuous (fun y : ℝ => (1 - y) * a 0 + y * a 1) := by fun_prop
            exact hlin.continuousOn.congr fun y hy => by
              have hy' : y ≤ 0 := hy
              have hfl0 : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_of_le_of_lt hy' zero_lt_one)
              simp [gridInterp', hfl0]
          have hcov : Iic (0 : ℝ) ∪ Icc (0 : ℝ) 1 = Iic (1 : ℝ) := by
            ext y; simp only [mem_union, mem_Iic, mem_Icc]; constructor
            · rintro (h | ⟨_, h⟩) <;> linarith
            · intro h; rcases le_total y 0 with hy | hy; exact Or.inl hy; exact Or.inr ⟨hy, h⟩
          exact (hcov ▸ hneg.union_of_isClosed (by simpa using hIcc 0) isClosed_Iic isClosed_Icc).continuousAt
            (Iic_mem_nhds zero_lt_one)
        | succ m =>
          have hcov : Icc (m : ℝ) (m + 1) ∪ Icc ((m + 1 : ℕ) : ℝ) ((m + 1 : ℕ) + 1) = Icc (m : ℝ) ((m + 1 : ℕ) + 1) := by
            ext y; simp only [mem_union, mem_Icc, Nat.cast_add, Nat.cast_one]; constructor
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
            · rintro ⟨h1, h2⟩; rcases le_total y (m + 1) with hy | hy; exact Or.inl ⟨h1, hy⟩; exact Or.inr ⟨hy, h2⟩
          have hx_mem : x ∈ Ioo (m : ℝ) ((m + 1 : ℕ) + 1) := by
            rw [hfl] at heq; push_cast at heq ⊢; constructor <;> linarith
          exact (hcov ▸ (hIcc m).union_of_isClosed (hIcc (m + 1)) isClosed_Icc isClosed_Icc).continuousAt
            (Icc_mem_nhds hx_mem.1 hx_mem.2)
  have hsm_g : StrictMonoOn (gridInterp' a) (Ici (0 : ℝ)) := by
    intro x hx y hy hxy
    let nx := ⌊x⌋₊; let ny := ⌊y⌋₊
    have hnx : nx ≤ ny := Nat.floor_mono hxy.le
    rcases lt_or_eq_of_le hnx with hlt | heq
    · have h1 := (hbd (Nat.floor_le hx) (Nat.lt_floor_add_one x).le).2
      have h2 := (hbd (Nat.floor_le hy) (Nat.lt_floor_add_one y).le).1
      have h3 : a (nx + 1) ≤ a ny := ha.monotone hlt
      have hxlt : gridInterp' a x < a (nx + 1) := by
        rw [hge x nx (Nat.floor_le hx) (Nat.lt_floor_add_one x).le]
        have hlt_a : a nx < a (nx + 1) := ha (Nat.lt_succ_self nx)
        have hlt_x : x < (nx : ℝ) + 1 := Nat.lt_floor_add_one x
        nlinarith
      linarith
    · rw [hge x nx (Nat.floor_le hx) (Nat.lt_floor_add_one x).le,
        hge y nx (heq ▸ Nat.floor_le hy) (heq ▸ (Nat.lt_floor_add_one y).le)]
      have hlt_a : a nx < a (nx + 1) := ha (Nat.lt_succ_self nx)
      nlinarith
  let F (x : HalfLine) : HalfLine := ⟨x.1 + gridInterp' a x.1, by
    have ha0' : 0 ≤ a ⌊x.1⌋₊ := ha0.ge.trans (ha.monotone (Nat.zero_le _))
    exact add_nonneg x.2 (ha0'.trans (hbd (Nat.floor_le x.2) (Nat.lt_floor_add_one x.1).le).1)⟩
  have hF : Continuous F := (continuous_subtype_val.add (hcont_g.comp continuous_subtype_val)).subtype_mk _
  have hFs : StrictMono F := fun x y h =>
    show (F x).1 < (F y).1 from add_lt_add (show x.1 < y.1 from h) (hsm_g x.2 y.2 h)
  let natPt (n : ℕ) : HalfLine := ⟨n, Nat.cast_nonneg _⟩
  have hnode (n : ℕ) : (F (natPt n)).1 = n + a n := by
    change (n : ℝ) + gridInterp' a n = _; rw [hge n n le_rfl (le_add_of_nonneg_right zero_le_one)]; ring
  have hsurj : Surjective F := fun x => by
    obtain ⟨n, hn⟩ := exists_nat_gt x.1
    have hpre : IsPreconnected (range fun s : HalfLine => (F s).1) := by
      let : PreconnectedSpace HalfLine := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
      rw [← image_univ]; exact isPreconnected_univ.image _ (continuous_subtype_val.comp hF).continuousOn
    have hlo : (F (natPt 0)).1 ≤ x.1 := by rw [hnode, ha0, Nat.cast_zero, add_zero]; exact x.2
    have hhi : x.1 ≤ (F (natPt n)).1 := by rw [hnode]; exact hn.le.trans (le_add_of_nonneg_right (ha0.ge.trans (ha.monotone (Nat.zero_le _))))
    obtain ⟨y, hy⟩ := hpre.Icc_subset (mem_range_self (natPt 0)) (mem_range_self (natPt n)) ⟨hlo, hhi⟩
    exact ⟨y, Subtype.ext hy⟩
  let o : HalfLine ≃o HalfLine := StrictMono.orderIsoOfSurjective F hFs hsurj
  let τ : HalfLine → HalfLine := o.symm
  have hl (x y : HalfLine) (hxy : x ≤ y) : (τ y).1 - (τ x).1 ≤ y.1 - x.1 := by
    have h := hsm_g.monotoneOn (τ x).2 (τ y).2 (o.symm.monotone hxy)
    have hx : (τ x).1 + gridInterp' a (τ x).1 = x.1 := congrArg Subtype.val (o.apply_symm_apply x)
    have hy : (τ y).1 + gridInterp' a (τ y).1 = y.1 := congrArg Subtype.val (o.apply_symm_apply y)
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
      ext x; constructor
      · intro hx; exact ⟨τ x, hx, o.apply_symm_apply x⟩
      · rintro ⟨y, hy, rfl⟩; change o.symm (o y) ∈ K; rwa [o.symm_apply_apply]
    rw [he]; exact hK.image hF⟩
  refine ⟨τ, hτ, hτp, fun x y hxy => ?_⟩
  let n := ⌊(τ (b y)).1⌋₊
  have hn : (n : ℝ) ≤ (τ (b y)).1 := Nat.floor_le (τ (b y)).2
  have hn' : (τ (b y)).1 ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one _).le
  have hy : (b y).1 ≤ ((n + 1 : ℕ) : ℝ) + a (n + 1) := by
    rw [← hnode]; exact show b y ≤ o (natPt (n + 1)) from o.symm_apply_le.mp (show τ (b y) ≤ natPt (n + 1) from hn')
  have hx := hB _ x y hy hxy
  have hxn : (τ (b x)).1 ≤ ((n + 2 : ℕ) : ℝ) := by
    change o.symm (b x) ≤ natPt (n + 2); apply o.symm_apply_le.mpr
    change (b x).1 ≤ (F (natPt (n + 2))).1; rw [hnode]
    exact (hx.trans (le_max_right _ _)).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  push_cast at hxn; linarith

/-- **Master Step 3 Half-Complement Loop-Filling Theorem (`exists_rescaled_middleLevel_both_halfComplement_loop_filling_5d`)**:
Produces ONE single proper continuous map `r : M → HalfLine` at arbitrary DET scale `δ_det` satisfying:
1. Full `M` controlled loop filling (matching `BKKPR20Step3Obligation5D`),
2. **Upper half-complement `M \ T` controlled loop filling** (avoiding all `R.hiTube j (θ, 0)`),
3. **Lower half-complement `M \ S` controlled loop filling** (avoiding all `R.loTube i (0, θ)`), AND
4. Control-diameter preservation on all sets of original `regular23UpperMiddleRadius` diameter `≤ C_extra`! -/
theorem exists_rescaled_middleLevel_both_halfComplement_loop_filling_5d
    (ctrl : Regular23SlabControl5D Wctrl R) (eTop : N ≃ₜ Euc4)
    (hδ_small : ∀ t : HalfLine, δ t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (Wctrl.r (cappedBottom U (L₀ (t, x)))) (Wctrl.r (cappedBottom U x)) <
        δ (Wctrl.r (cappedBottom U (L₀ (t, x)))))
    (C_extra : ℝ) (δ_det : ControlRadius) :
    ∃ r : M → HalfLine, Continuous r ∧ Tendsto r (cocompact M) (cocompact HalfLine) ∧
      -- (1) Full `M` loop filling
      (∀ γ : C(BoundaryS1, M), ∃ G : C(ClosedD2, M),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1,
          dist (r (G u)) (r (γ z)) <
            min (chainControlRadius δ_det 4 (by omega) (r (G u)))
              (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r (G u)))) ∧
      -- (2) Upper half-complement `M \ T` loop filling
      (∀ γ : C(BoundaryS1, M),
        (∀ (z : BoundaryS1) (j : Σ n, Fin (c₃ n)) (θ : unitSphere 3),
          γ z ≠ R.hiTube j (θ, ⟨0, by simp⟩)) →
        ∃ G : C(ClosedD2, M),
          (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
          (∀ (u : ClosedD2) (j : Σ n, Fin (c₃ n)) (θ : unitSphere 3),
            G u ≠ R.hiTube j (θ, ⟨0, by simp⟩)) ∧
          ∀ u : ClosedD2, ∃ z : BoundaryS1,
            dist (r (G u)) (r (γ z)) <
              min (chainControlRadius δ_det 4 (by omega) (r (G u)))
                (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r (G u)))) ∧
      -- (3) Lower half-complement `M \ S` loop filling
      (∀ γ : C(BoundaryS1, M),
        (∀ (z : BoundaryS1) (i : Σ n, Fin (c₂ n)) (θ : unitSphere 3),
          γ z ≠ R.loTube i (⟨0, by simp⟩, θ)) →
        ∃ G : C(ClosedD2, M),
          (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
          (∀ (u : ClosedD2) (i : Σ n, Fin (c₂ n)) (θ : unitSphere 3),
            G u ≠ R.loTube i (⟨0, by simp⟩, θ)) ∧
          ∀ u : ClosedD2, ∃ z : BoundaryS1,
            dist (r (G u)) (r (γ z)) <
              min (chainControlRadius δ_det 4 (by omega) (r (G u)))
                (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r (G u)))) ∧
      -- (4) Original slab-radius control preservation
      ∀ x y : M, |regular23UpperMiddleRadius (Wctrl := Wctrl) R x -
        regular23UpperMiddleRadius (Wctrl := Wctrl) R y| ≤ C_extra →
        (dist (r x) (r y) < min (chainControlRadius δ_det 4 (by omega) (r x))
          (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r x))) ∧
        dist (r x) (r y) < step3CollarRadius δ_det (r x) := by
  obtain ⟨τ, hτ, hτp, hrad⟩ := exists_radial_coarsening' eTop (topBase' Wctrl R) (proper_topBase' Wctrl R)
  let r_base : M → HalfLine := τ ∘ midBase' Wctrl R
  have hp := isProperMap_iff_tendsto_cocompact.1 (hτp.comp (proper_midBase' Wctrl R))
  have hτle (x y : HalfLine) : |(τ x).1 - (τ y).1| ≤ |x.1 - y.1| := by
    simpa only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] using hτ.dist_le_mul x y
  let K : ℝ := ctrl.K
  have hK : 0 ≤ K := Nat.cast_nonneg ctrl.K
  let C : ℝ := max C_extra (12 * K + 4)
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  obtain ⟨r, -, hrc, hrp, hpair⟩ := exists_proper_controlRescaling_for_step3 r_base hp.1 hp.2 C hC δ_det
  refine ⟨r, hrc, hrp, ?_, ?_, ?_, ?_⟩
  · -- (1) Full `M` loop filling: push loop off radius-1 attach tubes, then fill in `M \ T`!
    intro γ
    let : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    let : CompactSpace (unitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    let midT (j : Σ n, Fin (c₃ n)) (p : closedBall (0 : Euc 2) 2 × unitSphere 3) : M := R.hiTube j p.swap
    have hmidT_range (j : Σ n, Fin (c₃ n)) : range (midT j) = range (R.hiTube j) := Prod.swap_surjective.range_comp _
    have hopen_hi (j : Σ n, Fin (c₃ n)) : IsOpen (midT j '' {p | ‖p.1.1‖ < 2}) :=
      isOpen_disk_sphere_tube' (n := 2) (m := 2) (by decide) (by norm_num) (midT j)
        ((R.continuous_hiTube j).comp continuous_swap) ((R.injective_hiTube j).comp Prod.swap_injective)
    have hdimS1 : dimH (univ : Set BoundaryS1) < (2 : ℕ) := by
      let curve (t : ℝ) : Euc 2 := Real.cos t • EuclideanSpace.single 0 1 + Real.sin t • EuclideanSpace.single 1 1
      have he : range (Subtype.val : BoundaryS1 → Euc 2) ⊆ range curve := by
        rintro _ ⟨z, rfl⟩
        let w : ℂ := ⟨z.1 0, z.1 1⟩
        have hz : ‖z.1‖ ^ 2 = 1 := by rw [norm_eq_one_of_boundaryS1 z, one_pow]
        have hw : ‖w‖ = 1 := by
          rw [Complex.norm_def, Complex.normSq_apply]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hz
          simp only [Real.norm_eq_abs, sq_abs] at hz
          have hh : w.re * w.re + w.im * w.im = 1 := by dsimp [w]; nlinarith
          rw [hh, Real.sqrt_one]
        have hw₀ : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; norm_num at hw
        refine ⟨Complex.arg w, ?_⟩
        have hcos := Complex.cos_arg hw₀; have hsin := Complex.sin_arg w
        rw [hw, div_one] at hcos hsin
        ext i; fin_cases i
        · simpa [curve, w] using hcos
        · simpa [curve, w] using hsin
      have h1 : dimH (univ : Set BoundaryS1) ≤ 1 := by
        rw [← (isometry_subtype_coe : Isometry (Subtype.val : BoundaryS1 → Euc 2)).dimH_image, image_univ]
        refine (dimH_mono he).trans ?_
        rw [← Real.dimH_univ]; have hd : Differentiable ℝ curve := by dsimp [curve]; fun_prop
        rw [Real.dimH_univ_eq_finrank]; exact hd.dimH_range_le
      exact h1.trans_lt (by norm_num)
    obtain ⟨L', hL'0, hL'1, -, hL'tr⟩ := push_off_tubes_general hdimS1 (R := 1) le_rfl (by norm_num) midT
      (fun j => (R.continuous_hiTube j).comp continuous_swap)
      (fun j => (R.injective_hiTube j).comp Prod.swap_injective)
      (by intro a b hne; simpa [hmidT_range] using R.disjoint_hiTube hne)
      (by simpa [hmidT_range] using R.locallyFinite_hiTube) hopen_hi γ
    let γ₁ : C(BoundaryS1, M) := ⟨fun z => L' (1, z), L'.continuous.comp (continuous_const.prodMk continuous_id)⟩
    have hγ₁_avoid (z : BoundaryS1) (j : Σ n, Fin (c₃ n)) (θ : unitSphere 3) :
        γ₁ z ≠ R.hiTube j (θ, ⟨0, by simp⟩) := fun hEq =>
      hL'1 z j ⟨(⟨0, by simp⟩, θ), by simp, hEq.symm⟩
    obtain ⟨G₁, hG₁_bdry, _, hG₁_near⟩ :=
      exists_controlled_loop_filling_compl_att_const_5d Wctrl R ctrl eTop hτ hrad γ₁ hγ₁_avoid
    obtain ⟨G, hG_bdry, hG_range⟩ := paste_loop_homotopy' L' G₁ hG₁_bdry
    have hL'close (t : unitInterval) (z : BoundaryS1) : |(r_base (L' (t, z))).1 - (r_base (γ z)).1| ≤ 2 * K := by
      rcases hL'tr t z with h | ⟨j, h1, h2⟩
      · rw [h, sub_self, abs_zero]; positivity
      · obtain ⟨q1, hq1⟩ := hi_unit_image R j h1; obtain ⟨q2, hq2⟩ := hi_unit_image R j h2
        have ha : |(midBase' Wctrl R (γ z)).1 - (j.1 : ℝ)| ≤ K := by
          rw [← hq1]; change |(Wctrl.r (R.hi.botEmb (R.hi.attach3 j q1).1).1).1 - (j.1 : ℝ)| ≤ K
          rw [R.hi.botEmb_attach3]; exact ctrl.h3_ctrl j ⟨q1.1, q1.2.1⟩
        have hb : |(midBase' Wctrl R (L' (t, z))).1 - (j.1 : ℝ)| ≤ K := by
          rw [← hq2]; change |(Wctrl.r (R.hi.botEmb (R.hi.attach3 j q2).1).1).1 - (j.1 : ℝ)| ≤ K
          rw [R.hi.botEmb_attach3]; exact ctrl.h3_ctrl j ⟨q2.1, q2.2.1⟩
        refine (hτle _ _).trans ?_
        rw [abs_le] at ha hb ⊢; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    refine ⟨G, fun z => (hG_bdry z).trans (hL'0 z), fun u => ?_⟩
    rcases hG_range (mem_range_self u) with ⟨w, hw⟩ | ⟨⟨t, z⟩, hz⟩
    · obtain ⟨z, hz_near⟩ := hG₁_near w
      have h1 := hL'close 1 z
      refine ⟨z, (hpair _ _ ?_).1⟩
      rw [← hw]
      dsimp only [r_base, Function.comp_apply, γ₁, ContinuousMap.coe_mk] at h1 hz_near ⊢
      rw [abs_le] at hz_near h1 ⊢
      have hC_ge : 6 * K + 2 ≤ C := (by linarith : 6 * K + 2 ≤ 12 * K + 4).trans (le_max_right _ _)
      constructor <;> linarith [hz_near.1, hz_near.2, h1.1, h1.2, hC_ge]
    · refine ⟨z, (hpair _ _ ?_).1⟩
      rw [← hz]; exact (hL'close t z).trans ((by linarith : 2 * K ≤ 12 * K + 4).trans (le_max_right _ _))
  · -- (2) Upper half-complement `M \ T` loop filling
    intro γ havoid
    obtain ⟨G, hG_bdry, hG_avoid, hG_near⟩ :=
      exists_controlled_loop_filling_compl_att_const_5d Wctrl R ctrl eTop hτ hrad γ havoid
    refine ⟨G, hG_bdry, hG_avoid, fun u => ?_⟩
    obtain ⟨z, hz⟩ := hG_near u
    exact ⟨z, (hpair _ _ (hz.trans ((by linarith : 4 * K + 2 ≤ 12 * K + 4).trans (le_max_right _ _)))).1⟩
  · -- (3) Lower half-complement `M \ S` loop filling
    intro γ havoid
    obtain ⟨G, hG_bdry, hG_avoid, hG_near⟩ :=
      exists_controlled_loop_filling_compl_belt_const_5d Wctrl R ctrl hδ_small L₀ hL₀_track γ havoid
    refine ⟨G, hG_bdry, hG_avoid, fun u => ?_⟩
    obtain ⟨z, hz⟩ := hG_near u
    exact ⟨z, (hpair _ _ ((hτle _ _).trans (hz.trans ((by linarith : 12 * K + 1 ≤ 12 * K + 4).trans (le_max_right _ _))))).1⟩
  · -- (4) Original slab-radius control preservation
    intro x y hxy
    apply hpair
    exact (hτle _ _).trans (hxy.trans (le_max_left _ _))

end SimultaneousHalfComplements

#print axioms radial_push_off_core_tubes_4d
#print axioms bottomAttachTube5D
#print axioms exists_disc_push_off_attach2_open_tubes_5d
#print axioms exists_controlled_loop_filling_bottom_P_5d
#print axioms exists_controlled_loop_filling_compl_belt_const_5d
#print axioms exists_controlled_loop_filling_compl_att_const_5d
#print axioms exists_rescaled_middleLevel_both_halfComplement_loop_filling_5d

end Poincare4DModern.Outer
