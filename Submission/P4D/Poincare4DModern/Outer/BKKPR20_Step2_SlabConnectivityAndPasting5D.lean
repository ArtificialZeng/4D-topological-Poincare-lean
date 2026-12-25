import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.Regular23HandleHomologyToSlides5D
import Submission.P4D.Poincare4DModern.Outer.SimplyConnectedOrientationAndL0Control5D
import Mathlib.Topology.Subpath
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere

set_option maxSynthPendingDepth 3

noncomputable section


/-! Controlled paths through the regular upper cobordism and unit-step block operations. -/

noncomputable section

open Set Metric Topology Function
open Poincare4DModern.Core Poincare4DModern.DiffTop Poincare4DModern.Algebra
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4DModern.Outer

/-- The radius varies by at most `C` outside the interval spanned by the endpoints. -/
def HasControlledPaths {X : Type*} [TopologicalSpace X] (r : X → ℝ) (C : ℝ) : Prop :=
  ∀ x y : X, ∃ γ : Path x y, Set.range γ ⊆ r ⁻¹' Icc (min (r x) (r y) - C) (max (r x) (r y) + C)

private theorem isPathConnected_eucSphere {n : ℕ} (hn : 1 < n) {r : ℝ} (hr : 0 ≤ r) :
    IsPathConnected (sphere (0 : Euc n) r) := by
  apply isPathConnected_sphere _ _ hr
  rw [← Module.finrank_eq_rank (R := ℝ) (M := Euc n), finrank_euclideanSpace_fin]
  exact_mod_cast hn

theorem isPathConnected_sphereS2_prod_sphereS1 :
    IsPathConnected (unitSphere 3 ×ˢ unitSphere 2) :=
  (isPathConnected_eucSphere (by decide : 1 < 3) zero_le_one).prod
    (isPathConnected_eucSphere (by decide : 1 < 2) zero_le_one)

private theorem isPathConnected_eucShell {n : ℕ} (hn : 1 < n)
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hle : lo ≤ hi) :
    IsPathConnected {x : Euc n | lo ≤ ‖x‖ ∧ ‖x‖ ≤ hi} := by
  have hs := isPathConnected_eucSphere hn (r := 1) zero_le_one
  let f : ℝ × Euc n → Euc n := fun p => p.1 • p.2
  have hset : f '' (Icc lo hi ×ˢ sphere (0 : Euc n) 1) =
      {x : Euc n | lo ≤ ‖x‖ ∧ ‖x‖ ≤ hi} := by
    ext x
    constructor
    · rintro ⟨⟨s, u⟩, ⟨hs', hu⟩, rfl⟩
      change lo ≤ ‖s • u‖ ∧ ‖s • u‖ ≤ hi
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hlo.trans hs'.1),
        mem_sphere_zero_iff_norm.mp hu, mul_one]
      exact hs'
    · intro hx
      change lo ≤ ‖x‖ ∧ ‖x‖ ≤ hi at hx
      by_cases h : x = 0
      · obtain ⟨u, hu⟩ := hs.nonempty
        refine ⟨(‖x‖, u), ⟨hx, hu⟩, ?_⟩
        simp [f, h]
      · refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨hx, ?_⟩, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_nonneg (norm_nonneg x), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
        · simp [f, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h)]
  rw [← hset]
  exact ((convex_Icc lo hi).isPathConnected ⟨lo, le_rfl, hle⟩ |>.prod hs).image
    (continuous_fst.smul continuous_snd)

-- The construction follows `exists_proper_control_map_with_extra_homotopy`. Its
-- compact exhaustion is also used to control the change of radius on the top end.
private theorem exists_proper_control_map_with_extra_homotopy_and_shellPath
    {W B : Type*} [TopologicalSpace W] [T2Space W] [LocallyCompactSpace W]
    [SigmaCompactSpace W] [NormalSpace W]
    [TopologicalSpace B]
    (P : SingleEndProperHCobordism W)
    (ι : C(B, W)) (hι : Topology.IsClosedEmbedding ι)
    (G : C(B × unitInterval, W)) (hG_proper : ∀ K : Set W, IsCompact K → IsCompact (G ⁻¹' K))
    (δ : ControlRadius) (hδ : ∀ x : HalfLine, δ x ≤ 1 / 8) :
    ∃ r : W → HalfLine,
      Continuous r ∧
      Filter.Tendsto r (Filter.cocompact W) (Filter.cocompact HalfLine) ∧
      (∀ (x : W) (s₁ s₂ : unitInterval),
        dist (r (P.H₀ (x, s₁))) (r (P.H₀ (x, s₂))) < δ (r (P.H₀ (x, s₁)))) ∧
      (∀ (x : W) (s₁ s₂ : unitInterval),
        dist (r (P.H₁ (x, s₁))) (r (P.H₁ (x, s₂))) < δ (r (P.H₁ (x, s₁)))) ∧
      (∀ (b : B) (s₁ s₂ : unitInterval),
        dist (r (G (b, s₁))) (r (G (b, s₂))) < δ (r (G (b, s₁)))) ∧
      (∀ γ : C(BoundaryS1, W),
        ∃ F : C(ClosedD2, W),
          (∀ z : BoundaryS1, F (boundaryS1ToD2 z) = γ z) ∧
          ∀ x : ClosedD2, ∃ z : BoundaryS1, dist (r (F x)) (r (γ z)) < δ (r (F x))) ∧
      HasControlledPaths (fun u : P.M₁ => (r u.1).1) 1 := by
  classical
  obtain ⟨t, ht0, ht_strict, ht_tendsto, ht_gap⟩ := exists_control_grid δ 4 (by norm_num)
  have ht_nonneg : ∀ n, 0 ≤ t n := fun n => by rw [← ht0]; exact ht_strict.monotone (Nat.zero_le n)
  let E : CompactExhaustion W := CompactExhaustion.choice W
  have hcover_E : ∀ S : Set W, IsCompact S → ∃ m : ℕ, S ⊆ interior (E m) := by
    intro S hS
    have hcov : S ⊆ ⋃ m, interior (E m) := by
      intro x _
      obtain ⟨m, hm⟩ := mem_iUnion.mp (by rw [E.iUnion_eq]; trivial : x ∈ ⋃ m, E m)
      exact mem_iUnion.mpr ⟨m + 1, E.subset_interior_succ m hm⟩
    obtain ⟨F, hF⟩ := hS.elim_finite_subcover _ (fun _ => isOpen_interior) hcov
    let m₀ : ℕ := F.sup id
    refine ⟨m₀, fun x hx => ?_⟩
    rcases mem_iUnion₂.mp (hF hx) with ⟨m, hmF, hxm⟩
    exact interior_mono (E.subset (Finset.le_sup (f := id) hmF)) hxm
  have hM1_emb : ∀ R : ℝ, IsCompact ((Subtype.val : P.M₁ → W) '' (P.endHomeo ⁻¹' Metric.closedBall 0 R)) := by
    intro R
    have hpre : P.endHomeo ⁻¹' Metric.closedBall 0 R = P.endHomeo.symm '' Metric.closedBall 0 R := by
      ext u; constructor
      · intro hu; exact ⟨P.endHomeo u, hu, P.endHomeo.symm_apply_apply u⟩
      · rintro ⟨x, hx, rfl⟩; simpa using hx
    rw [hpre]
    exact ((isCompact_closedBall (0 : Euc4) R).image P.endHomeo.symm.continuous).image continuous_subtype_val
  have hM1_rad : ∀ K : Set W, IsCompact K → ∀ R : ℝ, ∃ R' : ℝ, R + 1 ≤ R' ∧
      ∀ u : P.M₁, u.1 ∈ K → ‖P.endHomeo u‖ < R' := by
    intro K hK R
    have hK1 : IsCompact ((Subtype.val : P.M₁ → W) ⁻¹' K) :=
      P.isClosed_M₁.isClosedEmbedding_subtypeVal.isCompact_preimage hK
    have himg : IsCompact (P.endHomeo '' ((Subtype.val : P.M₁ → W) ⁻¹' K)) :=
      hK1.image P.endHomeo.continuous
    obtain ⟨C, hC⟩ := himg.isBounded.subset_closedBall (0 : Euc4)
    refine ⟨max (R + 1) (C + 1), le_max_left _ _, fun u hu => ?_⟩
    have hle : ‖P.endHomeo u‖ ≤ C := mem_closedBall_zero_iff.mp (hC ⟨u, hu, rfl⟩)
    exact lt_of_le_of_lt hle (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  -- Include BOTH `G '' ((ι ⁻¹' Kprev) ×ˢ univ)` AND `ι '' (Prod.fst '' (G ⁻¹' Kprev))` in `Sfun`!
  let Sfun : ℕ → Set W → ℝ → Set W := fun n Kprev Rprev =>
    E n ∪ Kprev ∪
    (P.H₀ '' (Kprev ×ˢ Set.univ)) ∪
    (P.H₁ '' (Kprev ×ˢ Set.univ)) ∪
    (Prod.fst '' (P.H₀ ⁻¹' Kprev)) ∪
    (Prod.fst '' (P.H₁ ⁻¹' Kprev)) ∪
    ((Subtype.val : P.M₁ → W) '' (P.endHomeo ⁻¹' Metric.closedBall 0 Rprev)) ∪
    (G '' ((ι ⁻¹' Kprev) ×ˢ Set.univ)) ∪
    (ι '' (Prod.fst '' (G ⁻¹' Kprev)))
  have hSfun : ∀ n Kprev, IsCompact Kprev → ∀ Rprev, IsCompact (Sfun n Kprev Rprev) := by
    intro n Kprev hKprev Rprev
    have hB_cpt : IsCompact (ι ⁻¹' Kprev) := hι.isCompact_preimage hKprev
    exact ((((((((E.isCompact n).union hKprev).union
      ((hKprev.prod isCompact_univ).image P.H₀.continuous)).union
      ((hKprev.prod isCompact_univ).image P.H₁.continuous)).union
      ((P.H₀_proper Kprev hKprev).image continuous_fst)).union
      ((P.H₁_proper Kprev hKprev).image continuous_fst)).union
      (hM1_emb Rprev)).union
      ((hB_cpt.prod isCompact_univ).image G.continuous)).union
      (((hG_proper Kprev hKprev).image continuous_fst).image ι.continuous)
  let step : ℕ → {p : Set W × ℝ // IsCompact p.1} → {p : Set W × ℝ // IsCompact p.1} := fun n prev =>
    let m := (hcover_E (Sfun n prev.1.1 prev.1.2) (hSfun n prev.1.1 prev.2 prev.1.2)).choose
    let Knext := E m
    have hKnext : IsCompact Knext := E.isCompact m
    let Rnext := (hM1_rad Knext hKnext prev.1.2).choose
    ⟨(Knext, Rnext), hKnext⟩
  let seq : ℕ → {p : Set W × ℝ // IsCompact p.1} :=
    Nat.rec ⟨(∅, 0), isCompact_empty⟩ step
  let K : ℕ → Set W := fun n => (seq n).1.1
  let R : ℕ → ℝ := fun n => (seq n).1.2
  have hK_cpt : ∀ n, IsCompact (K n) := fun n => (seq n).2
  have hK_closed : ∀ n, IsClosed (K n) := fun n => (hK_cpt n).isClosed
  have hK0 : K 0 = ∅ := rfl
  have hR0 : R 0 = 0 := rfl
  have hstep_sub : ∀ n, Sfun n (K n) (R n) ⊆ interior (K (n + 1)) := fun n =>
    (hcover_E (Sfun n (K n) (R n)) (hSfun n (K n) (hK_cpt n) (R n))).choose_spec
  have hR_succ : ∀ n, R n + 1 ≤ R (n + 1) ∧ ∀ u : P.M₁, u.1 ∈ K (n + 1) → ‖P.endHomeo u‖ < R (n + 1) :=
    fun n => (hM1_rad (K (n + 1)) (hK_cpt (n + 1)) (R n)).choose_spec
  have hK_mono_int : ∀ n, K n ⊆ interior (K (n + 1)) := fun n x hx =>
    hstep_sub n (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))))))
  have hK_mono : Monotone K := monotone_nat_of_le_succ fun n =>
    (hK_mono_int n).trans interior_subset
  have hK_cover : (⋃ n, K n) = Set.univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := mem_iUnion.mp (by rw [E.iUnion_eq]; trivial : x ∈ ⋃ n, E n)
    exact ⟨n + 1, interior_subset
      (hstep_sub n (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hn)))))))))⟩
  have hH0_fwd : ∀ n x s, x ∈ K n → P.H₀ (x, s) ∈ interior (K (n + 1)) := fun n x s hx =>
    hstep_sub n (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(x, s), ⟨hx, trivial⟩, rfl⟩)))))))
  have hH1_fwd : ∀ n x s, x ∈ K n → P.H₁ (x, s) ∈ interior (K (n + 1)) := fun n x s hx =>
    hstep_sub n (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(x, s), ⟨hx, trivial⟩, rfl⟩))))))
  have hH0_bwd : ∀ n x s, x ∉ interior (K (n + 1)) → P.H₀ (x, s) ∉ K n := fun n x s hx hmem =>
    hx (hstep_sub n (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(x, s), hmem, rfl⟩))))))
  have hH1_bwd : ∀ n x s, x ∉ interior (K (n + 1)) → P.H₁ (x, s) ∉ K n := fun n x s hx hmem =>
    hx (hstep_sub n (Or.inl (Or.inl (Or.inl (Or.inr ⟨(x, s), hmem, rfl⟩)))))
  have hM1_ball_in : ∀ n (u : P.M₁), ‖P.endHomeo u‖ ≤ R n → u.1 ∈ interior (K (n + 1)) := fun n u hu =>
    hstep_sub n (Or.inl (Or.inl (Or.inr ⟨u, mem_closedBall_zero_iff.mpr hu, rfl⟩)))
  have hG_fwd : ∀ n (b : B) s, ι b ∈ K n → G (b, s) ∈ interior (K (n + 1)) := fun n b s hb =>
    hstep_sub n (Or.inl (Or.inr ⟨(b, s), ⟨hb, trivial⟩, rfl⟩))
  have hG_bwd : ∀ n (b : B) s, ι b ∉ interior (K (n + 1)) → G (b, s) ∉ K n := fun n b s hb hmem =>
    hb (hstep_sub n (Or.inr ⟨b, ⟨(b, s), hmem, rfl⟩, rfl⟩))
  have hM1_in_ball : ∀ n (u : P.M₁), u.1 ∈ K n → ‖P.endHomeo u‖ ≤ R n := by
    intro n u hu
    cases n with
    | zero => exact False.elim (by simp [hK0] at hu)
    | succ n => exact ((hR_succ n).2 u hu).le
  -- Urysohn telescoping control map `r : W → HalfLine` (exact FQ Lemma 7.7.1 construction):
  have hurysohn : ∀ n, ∃ φ : C(W, ℝ),
      (∀ x ∈ K n, φ x = 0) ∧
      (∀ x ∈ (interior (K (n + 1)))ᶜ, φ x = 1) ∧
      (∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) := fun n =>
    exists_continuous_zero_one_of_isClosed (hK_closed n) isOpen_interior.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr (hK_mono_int n))
  let φ : ℕ → C(W, ℝ) := fun n => (hurysohn n).choose
  have hφ0 : ∀ n x, x ∈ K n → φ n x = 0 := fun n => (hurysohn n).choose_spec.1
  have hφ1 : ∀ n x, x ∉ interior (K (n + 1)) → φ n x = 1 := fun n => (hurysohn n).choose_spec.2.1
  have hφI : ∀ n x, φ n x ∈ Set.Icc (0 : ℝ) 1 := fun n => (hurysohn n).choose_spec.2.2
  let term : ℕ → W → ℝ := fun n x => (t (n + 1) - t n) * φ n x
  have hterm_zero : ∀ m x, x ∈ K m → ∀ n, m ≤ n → term n x = 0 := fun m x hx n hmn => by
    simp only [term, hφ0 n x (hK_mono hmn hx), mul_zero]
  have hterm_nonneg : ∀ n x, 0 ≤ term n x := fun n x =>
    mul_nonneg (sub_nonneg.mpr (ht_strict.monotone (Nat.le_succ n))) (hφI n x).1
  let rVal : W → ℝ := fun x => ∑' n, term n x
  have hrVal_eq_sum : ∀ m x, x ∈ K m → rVal x = ∑ n ∈ Finset.range m, term n x := fun m x hx =>
    tsum_eq_sum fun n hn => hterm_zero m x hx n (not_lt.mp (Finset.mem_range.not.mp hn))
  have hrVal_nonneg : ∀ x, 0 ≤ rVal x := fun x => by
    obtain ⟨m, hm⟩ := mem_iUnion.mp (by rw [hK_cover]; trivial : x ∈ ⋃ n, K n)
    rw [hrVal_eq_sum m x hm]
    exact Finset.sum_nonneg fun n _ => hterm_nonneg n x
  let r : W → HalfLine := fun x => ⟨rVal x, hrVal_nonneg x⟩
  have hr_le : ∀ m x, x ∈ K m → (r x).1 ≤ t m := by
    intro m x hx; change rVal x ≤ t m; rw [hrVal_eq_sum m x hx]
    calc ∑ n ∈ Finset.range m, (t (n + 1) - t n) * φ n x
        ≤ ∑ n ∈ Finset.range m, (t (n + 1) - t n) * 1 :=
          Finset.sum_le_sum fun n _ =>
            mul_le_mul_of_nonneg_left (hφI n x).2 (sub_nonneg.mpr (ht_strict.monotone (Nat.le_succ n)))
      _ = ∑ n ∈ Finset.range m, (t (n + 1) - t n) := by simp
      _ = t m - t 0 := Finset.sum_range_sub t m
      _ = t m := by rw [ht0, sub_zero]
  have hr_ge : ∀ m x, x ∉ interior (K m) → t m ≤ (r x).1 := by
    intro m x hx; change t m ≤ rVal x
    obtain ⟨M, hM⟩ := mem_iUnion.mp (by rw [hK_cover]; trivial : x ∈ ⋃ n, K n)
    have hleM : m ≤ M := by
      by_contra hlt; push Not at hlt
      exact hx (((hK_mono_int M).trans (interior_mono (hK_mono hlt))) hM)
    rw [hrVal_eq_sum M x hM]
    calc t m = t m - t 0 := by rw [ht0, sub_zero]
      _ = ∑ n ∈ Finset.range m, (t (n + 1) - t n) := (Finset.sum_range_sub t m).symm
      _ = ∑ n ∈ Finset.range m, term n x := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hlt : n + 1 ≤ m := Finset.mem_range.mp hn
          simp only [term, hφ1 n x (fun hmem => hx (interior_mono (hK_mono hlt) hmem)), mul_one]
      _ ≤ ∑ n ∈ Finset.range M, term n x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hleM) fun n _ _ => hterm_nonneg n x
  have hr_cont : Continuous r := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨m, hm⟩ := mem_iUnion.mp (by rw [hK_cover]; trivial : x ∈ ⋃ n, K n)
    have heq : rVal =ᶠ[𝓝 x] fun y => ∑ n ∈ Finset.range (m + 1), term n y := by
      filter_upwards [isOpen_interior.mem_nhds (hK_mono_int m hm)] with y hy
      exact hrVal_eq_sum (m + 1) y (interior_subset hy)
    rw [continuousAt_congr heq]
    exact (continuous_finsetSum _ fun n _ => continuous_const.mul (φ n).continuous).continuousAt
  have hr_proper : Filter.Tendsto r (Filter.cocompact W) (Filter.cocompact HalfLine) := by
    rw [Filter.hasBasis_cocompact.tendsto_right_iff]
    intro C hC
    change r ⁻¹' Cᶜ ∈ Filter.cocompact W
    rw [Filter.mem_cocompact]
    obtain ⟨B, hB⟩ := hC.isBounded.subset_closedBall (⟨0, le_rfl⟩ : HalfLine)
    obtain ⟨m, hm⟩ := (Filter.tendsto_atTop.mp ht_tendsto (B + 1)).exists
    refine ⟨K m, hK_cpt m, fun x hx hmem => ?_⟩
    have hge : t m ≤ (r x).1 := hr_ge m x (fun hi => hx (interior_subset hi))
    have hle : (r x).1 ≤ B := by
      have h1 : dist (r x) ⟨0, le_rfl⟩ ≤ B := hB hmem
      rw [Subtype.dist_eq, Real.dist_eq] at h1
      simpa [abs_of_nonneg (r x).2] using (show |(r x).1 - 0| ≤ B from h1)
    linarith
  -- Uniform `< δ` track helper for ANY curve `f : unitInterval → W` controlled by a reference point `x₀ : W`:
  have htrack_pair : ∀ (x₀ : W) (f : unitInterval → W),
      (∀ n s, x₀ ∈ K n → f s ∈ interior (K (n + 1))) →
      (∀ n s, x₀ ∉ interior (K (n + 1)) → f s ∉ K n) →
      ∀ (s₁ s₂ : unitInterval),
        dist (r (f s₁)) (r (f s₂)) < δ (r (f s₁)) := by
    intro x₀ f hfwd hbwd s₁ s₂
    have hex : ∃ n, x₀ ∈ K n := mem_iUnion.mp (by rw [hK_cover]; trivial : x₀ ∈ ⋃ n, K n)
    let n₀ := Nat.find hex
    have hn₀_mem : x₀ ∈ K n₀ := Nat.find_spec hex
    have hn₀_pos : 0 < n₀ := by
      by_contra h0; have : n₀ = 0 := Nat.eq_zero_of_not_pos h0
      rw [this, hK0] at hn₀_mem; exact hn₀_mem
    let lo : ℕ := n₀ - 2
    have hhi_idx : n₀ + 1 ≤ lo + 4 := by omega
    have hbounds : ∀ s : unitInterval, t lo ≤ (r (f s)).1 ∧ (r (f s)).1 ≤ t (lo + 4) := by
      intro s; constructor
      · by_cases h2 : 2 ≤ n₀
        · have hnotK : x₀ ∉ K (n₀ - 1) := Nat.find_min hex (by omega)
          have hnotInt : x₀ ∉ interior (K (lo + 1)) := by
            have heq : lo + 1 = n₀ - 1 := by omega
            rw [heq]; exact fun hi => hnotK (interior_subset hi)
          exact hr_ge lo (f s) (fun hi => hbwd lo s hnotInt (interior_subset hi))
        · have hlo0 : lo = 0 := by omega
          rw [hlo0, ht0]; exact (r _).2
      · exact le_trans (hr_le (n₀ + 1) (f s) (interior_subset (hfwd n₀ s hn₀_mem)))
          (ht_strict.monotone hhi_idx)
    have hb1 := hbounds s₁
    have hb2 := hbounds s₂
    have hgap := ht_gap lo (r (f s₁)) hb1.1 hb1.2
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hradial : ∀ u v : P.M₁, ‖P.endHomeo u‖ ≤ ‖P.endHomeo v‖ →
      (r u.1).1 ≤ (r v.1).1 + 1 := by
    intro u v huv
    have hex : ∃ n, v.1 ∈ K n := mem_iUnion.mp (by rw [hK_cover]; trivial : v.1 ∈ ⋃ n, K n)
    let n := Nat.find hex
    have hv : v.1 ∈ K n := Nat.find_spec hex
    have hn : 0 < n := by
      by_contra! h
      have he : n = 0 := by omega
      simp [he, hK0] at hv
    have hlow : t (n - 1) ≤ (r v.1).1 :=
      hr_ge _ _ (fun h => Nat.find_min hex (by omega : n - 1 < n) (interior_subset h))
    have hu := hr_le (n + 1) u.1 (interior_subset (hM1_ball_in n u (huv.trans (hM1_in_ball n v hv))))
    have hg := ht_gap (n - 1) ⟨t (n - 1), ht_nonneg _⟩ le_rfl
      (ht_strict.monotone (Nat.le_add_right _ _))
    have hsmall := hδ ⟨t (n - 1), ht_nonneg _⟩
    have hh := ht_strict.monotone (show n + 1 ≤ n - 1 + 4 by omega)
    linarith
  have hshell : HasControlledPaths (fun u : P.M₁ => (r u.1).1) 1 := by
    intro u v
    let a := ‖P.endHomeo u‖
    let b := ‖P.endHomeo v‖
    have hpc := isPathConnected_eucShell (by decide : 1 < 4)
      (le_min (norm_nonneg (P.endHomeo u)) (norm_nonneg (P.endHomeo v))) (min_le_max : min a b ≤ max a b)
    obtain ⟨γ, hγ⟩ := hpc.joinedIn (P.endHomeo u) ⟨min_le_left a b, le_max_left a b⟩
      (P.endHomeo v) ⟨min_le_right a b, le_max_right a b⟩
    refine ⟨(γ.map P.endHomeo.symm.continuous).cast
      (P.endHomeo.symm_apply_apply u).symm (P.endHomeo.symm_apply_apply v).symm, ?_⟩
    rintro _ ⟨s, rfl⟩
    change min (r u.1).1 (r v.1).1 - 1 ≤ (r (P.endHomeo.symm (γ s)).1).1 ∧
      (r (P.endHomeo.symm (γ s)).1).1 ≤ max (r u.1).1 (r v.1).1 + 1
    have hs : min a b ≤ ‖γ s‖ ∧ ‖γ s‖ ≤ max a b := hγ s
    by_cases hab : a ≤ b
    · rw [min_eq_left hab, max_eq_right hab] at hs
      have h₁ := hradial u (P.endHomeo.symm (γ s)) (by simpa using hs.1)
      have h₂ := hradial (P.endHomeo.symm (γ s)) v (by simpa using hs.2)
      constructor <;> linarith [min_le_left (r u.1).1 (r v.1).1, le_max_right (r u.1).1 (r v.1).1]
    · have hba := le_of_not_ge hab
      rw [min_eq_right hba, max_eq_left hba] at hs
      have h₁ := hradial v (P.endHomeo.symm (γ s)) (by simpa using hs.1)
      have h₂ := hradial (P.endHomeo.symm (γ s)) u (by simpa using hs.2)
      constructor <;> linarith [min_le_right (r u.1).1 (r v.1).1, le_max_left (r u.1).1 (r v.1).1]
  refine ⟨r, hr_cont, hr_proper,
    fun x s₁ s₂ => htrack_pair x (fun s => P.H₀ (x, s)) (fun n s => hH0_fwd n x s) (fun n s => hH0_bwd n x s) s₁ s₂,
    fun x s₁ s₂ => htrack_pair x (fun s => P.H₁ (x, s)) (fun n s => hH1_fwd n x s) (fun n s => hH1_bwd n x s) s₁ s₂,
    fun b s₁ s₂ => htrack_pair (ι b) (fun s => G (b, s)) (fun n s => hG_fwd n b s) (fun n s => hG_bwd n b s) s₁ s₂, ?_, hshell⟩
  -- Loop filling (reusing the exact verified `ProperControlMap.exists_proper_control_map` argument):
  intro γ
  let z₀ : BoundaryS1 := ⟨EuclideanSpace.single 0 (1 : ℝ), by rw [mem_sphere_zero_iff_norm]; simp⟩
  have hcomp_r : IsCompact (Set.range fun z : BoundaryS1 => (r (γ z)).1) :=
    isCompact_range (continuous_subtype_val.comp (hr_cont.comp γ.continuous))
  have hne_r : (Set.range fun z : BoundaryS1 => (r (γ z)).1).Nonempty := ⟨(r (γ z₀)).1, mem_range_self z₀⟩
  obtain ⟨_, ⟨zm, rfl⟩, hmin_γ⟩ := hcomp_r.exists_isMinOn hne_r continuousOn_id
  obtain ⟨_, ⟨zM, rfl⟩, hmax_γ⟩ := hcomp_r.exists_isMaxOn hne_r continuousOn_id
  have hex_hi : ∃ n, (r (γ zM)).1 < t n := (Filter.tendsto_atTop.mp ht_tendsto ((r (γ zM)).1 + 1)).exists.imp
    fun n hn => by linarith
  let n_hi := Nat.find hex_hi
  have hnhi_gt : (r (γ zM)).1 < t n_hi := Nat.find_spec hex_hi
  have hnhi_pos : 0 < n_hi := by
    by_contra h0
    have heq : n_hi = 0 := Nat.eq_zero_of_not_pos h0
    rw [heq, ht0] at hnhi_gt
    linarith [(r (γ zM)).2]
  have hnhi_prev : t (n_hi - 1) ≤ (r (γ zM)).1 := not_lt.mp (Nat.find_min hex_hi (by omega))
  have hγ_in_hi : ∀ z : BoundaryS1, γ z ∈ K n_hi := by
    intro z
    by_contra hnot
    have hge := hr_ge n_hi (γ z) (fun hi => hnot (interior_subset hi))
    have hle : (r (γ z)).1 ≤ (r (γ zM)).1 := hmax_γ (mem_range_self z)
    linarith
  have hex_lo : ∃ n, (r (γ zm)).1 < t (n + 1) := by
    obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp ht_tendsto ((r (γ zm)).1 + 1)).exists
    exact ⟨n, lt_of_lt_of_le (by linarith) (ht_strict.monotone (Nat.le_succ n))⟩
  let n_lo := Nat.find hex_lo
  have hnlo_lt : (r (γ zm)).1 < t (n_lo + 1) := Nat.find_spec hex_lo
  have hnlo_ge : t n_lo ≤ (r (γ zm)).1 := by
    by_cases h0 : n_lo = 0
    · rw [h0, ht0]; exact (r (γ zm)).2
    · have hlt : n_lo - 1 < n_lo := by omega
      have hmin' : ¬ (r (γ zm)).1 < t ((n_lo - 1) + 1) := Nat.find_min hex_lo hlt
      have heq : (n_lo - 1) + 1 = n_lo := by omega
      rw [heq] at hmin'
      exact not_lt.mp hmin'
  have hγ_out_lo : ∀ z : BoundaryS1, 1 ≤ n_lo → γ z ∉ K (n_lo - 1) := by
    intro z h1 hmem
    have hle1 : (r (γ z)).1 ≤ t (n_lo - 1) := hr_le (n_lo - 1) (γ z) hmem
    have hlt2 : t (n_lo - 1) < t n_lo := ht_strict (by omega)
    have hle3 : (r (γ zm)).1 ≤ (r (γ z)).1 := hmin_γ (mem_range_self z)
    linarith
  let γ₁ : C(BoundaryS1, P.M₁) :=
    ⟨fun z => ⟨P.H₁ (γ z, 1), P.H₁_one_mem (γ z)⟩,
     Continuous.subtype_mk (P.H₁.continuous.comp (γ.continuous.prodMk continuous_const)) _⟩
  let γEuc : C(BoundaryS1, Euc4) :=
    ⟨fun z => P.endHomeo (γ₁ z), P.endHomeo.continuous.comp γ₁.continuous⟩
  have hγEuc_hi : ∀ z : BoundaryS1, ‖γEuc z‖ ≤ R (n_hi + 1) := fun z =>
    hM1_in_ball (n_hi + 1) (γ₁ z) (interior_subset (hH1_fwd n_hi (γ z) 1 (hγ_in_hi z)))
  let R_lo : ℝ := if 3 ≤ n_lo then R (n_lo - 3) else 0
  have hγEuc_lo : ∀ z : BoundaryS1, R_lo ≤ ‖γEuc z‖ := by
    intro z
    by_cases h3 : 3 ≤ n_lo
    · simp only [R_lo, h3, ↓reduceIte]
      by_contra hlt
      push Not at hlt
      have hin : (γ₁ z).1 ∈ interior (K (n_lo - 2)) := by
        have heq : (n_lo - 3) + 1 = n_lo - 2 := by omega
        rw [← heq]; exact hM1_ball_in (n_lo - 3) (γ₁ z) hlt.le
      have hnotK : γ z ∉ K (n_lo - 1) := hγ_out_lo z (by omega)
      have hnotInt : γ z ∉ interior (K ((n_lo - 2) + 1)) := by
        have heq : (n_lo - 2) + 1 = n_lo - 1 := by omega
        rw [heq]; exact fun hi => hnotK (interior_subset hi)
      exact hH1_bwd (n_lo - 2) (γ z) 1 hnotInt (interior_subset hin)
    · simp only [R_lo, h3, ↓reduceIte]; exact norm_nonneg _
  obtain ⟨Gdisc, hG_bdry, hG_shell⟩ := euc4_shell_loop_extends γEuc hγEuc_lo hγEuc_hi
  let Ffun : ClosedD2 → W := fun x =>
    if hle : ‖(x : Euc2)‖ ≤ 1 / 2 then
      (P.endHomeo.symm (Gdisc ⟨(2 : ℝ) • (x : Euc2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        linarith⟩)).1
    else
      let r0 := ‖(x : Euc2)‖
      have hr0 : (x : Euc2) ≠ 0 := by intro h0; rw [h0, norm_zero] at hle; linarith
      let u : BoundaryS1 := ⟨r0⁻¹ • (x : Euc2), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (norm_pos_iff.mpr hr0), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr0)]⟩
      let s : unitInterval := ⟨2 - 2 * r0, ⟨by linarith [norm_le_one_of_closedD2 x], by linarith⟩⟩
      P.H₁ (γ u, s)
  have hFcont : Continuous Ffun := by
    let SA : Set ClosedD2 := {x | ‖(x : Euc2)‖ ≤ 1 / 2}
    let SB : Set ClosedD2 := {x | 1 / 2 ≤ ‖(x : Euc2)‖}
    have hA : IsClosed SA := isClosed_le continuous_subtype_val.norm continuous_const
    have hB : IsClosed SB := isClosed_le continuous_const continuous_subtype_val.norm
    have hAB : SA ∪ SB = Set.univ := by
      ext x; simp only [mem_union, mem_univ, iff_true, SA, SB, mem_ofPred_eq]; exact le_total _ _
    let fA : ClosedD2 → W := fun x =>
      (P.endHomeo.symm (Gdisc ⟨if h : ‖(x : Euc2)‖ ≤ 1 / 2 then (2 : ℝ) • (x : Euc2) else 0, by
        by_cases h : ‖(x : Euc2)‖ ≤ 1 / 2
        · simp only [h, ↓reduceDIte, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        · simp only [h, ↓reduceDIte]; exact mem_closedBall_self zero_le_one⟩)).1
    have hfA_cont : ContinuousOn fA SA := by
      refine (continuous_subtype_val.comp (P.endHomeo.symm.continuous.comp Gdisc.continuous)).comp_continuousOn ?_
      rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
      refine (continuous_subtype_val.const_smul (2 : ℝ)).continuousOn.congr ?_
      intro x hx
      have hle : ‖(x : Euc2)‖ ≤ 1 / 2 := hx
      change (if h : ‖(x : Euc2)‖ ≤ 1 / 2 then (2 : ℝ) • (x : Euc2) else 0) = (2 : ℝ) • (x : Euc2)
      simp only [hle, ↓reduceDIte]
    have hfA_eq : Set.EqOn Ffun fA SA := fun x hx => by
      have hle : ‖(x : Euc2)‖ ≤ 1 / 2 := hx
      simp only [Ffun, fA, hle, ↓reduceDIte]
    let uB : ClosedD2 → BoundaryS1 := fun x =>
      ⟨if h : (x : Euc2) = 0 then z₀.1 else ‖(x : Euc2)‖⁻¹ • (x : Euc2), by
        by_cases h : (x : Euc2) = 0
        · simp [h]
        · simp only [h, ↓reduceDIte, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_inv, abs_of_pos (norm_pos_iff.mpr h), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
    let sB : ClosedD2 → unitInterval := fun x =>
      ⟨max 0 (min 1 (2 - 2 * ‖(x : Euc2)‖)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
    let fB : ClosedD2 → W := fun x => P.H₁ (γ (uB x), sB x)
    have huB_cont : ContinuousOn uB SB := by
      rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
      have hneB : ∀ x ∈ SB, (x : Euc2) ≠ 0 := fun x hx h0 => by
        have : (1 / 2 : ℝ) ≤ ‖(x : Euc2)‖ := hx
        rw [h0, norm_zero] at this; linarith
      exact ((continuous_subtype_val.norm.continuousOn.inv₀
        fun x hx => norm_ne_zero_iff.mpr (hneB x hx)).smul continuous_subtype_val.continuousOn).congr
        fun x hx => by
          change (if h : (x : Euc2) = 0 then (z₀ : Euc2) else ‖(x : Euc2)‖⁻¹ • (x : Euc2)) = ‖(x : Euc2)‖⁻¹ • (x : Euc2)
          rw [dite_eq_right (hneB x hx)]
    have hsB_cont : Continuous sB := by
      refine Continuous.subtype_mk ?_ _
      exact continuous_const.max (continuous_const.min
        (continuous_const.sub (continuous_const.mul continuous_subtype_val.norm)))
    have hfB_cont : ContinuousOn fB SB :=
      P.H₁.continuous.comp_continuousOn ((γ.continuous.comp_continuousOn huB_cont).prodMk hsB_cont.continuousOn)
    have hfB_eq : Set.EqOn Ffun fB SB := by
      intro x hx
      have hr_ge : (1 / 2 : ℝ) ≤ ‖(x : Euc2)‖ := hx
      have hr_le : ‖(x : Euc2)‖ ≤ 1 := norm_le_one_of_closedD2 x
      have hr0 : (x : Euc2) ≠ 0 := by intro h0; rw [h0, norm_zero] at hr_ge; linarith
      by_cases hle : ‖(x : Euc2)‖ ≤ 1 / 2
      · have heq12 : ‖(x : Euc2)‖ = 1 / 2 := le_antisymm hle hr_ge
        have h2x : (⟨(2 : ℝ) • (x : Euc2), by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith⟩ : ClosedD2) =
            boundaryS1ToD2 (uB x) := by
          ext1; simp [boundaryS1ToD2, uB, hr0, heq12]
        have hs1 : sB x = 1 := by
          ext1; change max 0 (min 1 (2 - 2 * ‖(x : Euc2)‖)) = 1
          rw [heq12]; norm_num
        simp only [Ffun, hle, ↓reduceDIte, fB, hs1]
        rw [h2x, hG_bdry (uB x)]
        change (P.endHomeo.symm (P.endHomeo (γ₁ (uB x)))).1 = P.H₁ (γ (uB x), 1)
        rw [Homeomorph.symm_apply_apply]
        rfl
      · have hs_eq : sB x = ⟨2 - 2 * ‖(x : Euc2)‖, ⟨by linarith, by linarith⟩⟩ := by
          ext1
          change max 0 (min 1 (2 - 2 * ‖(x : Euc2)‖)) = 2 - 2 * ‖(x : Euc2)‖
          have h1 : 2 - 2 * ‖(x : Euc2)‖ ≤ 1 := by linarith
          have h0 : 0 ≤ 2 - 2 * ‖(x : Euc2)‖ := by linarith
          rw [min_eq_right h1, max_eq_right h0]
        simp only [Ffun, hle, ↓reduceDIte, fB, hs_eq, uB, hr0]
    rw [← continuousOn_univ, ← hAB]
    exact (hfA_cont.congr hfA_eq).union_of_isClosed (hfB_cont.congr hfB_eq) hA hB
  refine ⟨⟨Ffun, hFcont⟩, ?_, ?_⟩
  · intro z
    have hz1 : ‖(z : Euc2)‖ = 1 := norm_eq_one_of_boundaryS1 z
    have hnotle : ¬ ‖(boundaryS1ToD2 z : Euc2)‖ ≤ 1 / 2 := by
      change ¬ ‖(z : Euc2)‖ ≤ 1 / 2; linarith
    change Ffun (boundaryS1ToD2 z) = γ z
    simp only [Ffun, hnotle, ↓reduceDIte]
    have hr1 : ‖(boundaryS1ToD2 z : Euc2)‖ = 1 := hz1
    have hu_eq : (⟨‖(boundaryS1ToD2 z : Euc2)‖⁻¹ • (boundaryS1ToD2 z : Euc2), by
        have h0 : (boundaryS1ToD2 z : Euc2) ≠ 0 := by
          intro h; rw [h, norm_zero] at hr1; exact zero_ne_one hr1
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (norm_pos_iff.mpr h0), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]⟩ : BoundaryS1) = z := by
      ext1; change ‖(z : Euc2)‖⁻¹ • (z : Euc2) = (z : Euc2); rw [hz1, inv_one, one_smul]
    have hs0 : (⟨2 - 2 * ‖(boundaryS1ToD2 z : Euc2)‖, by
        constructor <;> linarith [hr1]⟩ : unitInterval) = 0 := by
      ext1; change 2 - 2 * ‖(z : Euc2)‖ = 0; linarith
    rw [hu_eq, hs0, P.H₁_zero]
  · intro x
    have hF_hi : (r (Ffun x)).1 ≤ t (n_hi + 2) := by
      by_cases hle : ‖(x : Euc2)‖ ≤ 1 / 2
      · simp only [Ffun, hle, ↓reduceDIte]
        set y := Gdisc ⟨(2 : ℝ) • (x : Euc2), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith⟩
        have hy_le : ‖P.endHomeo (P.endHomeo.symm y)‖ ≤ R (n_hi + 1) := by
          rw [Homeomorph.apply_symm_apply]; exact (hG_shell _).2
        have hin : (P.endHomeo.symm y).1 ∈ K (n_hi + 2) :=
          interior_subset (hM1_ball_in (n_hi + 1) (P.endHomeo.symm y) hy_le)
        exact hr_le (n_hi + 2) _ hin
      · simp only [Ffun, hle, ↓reduceDIte]
        exact le_trans (hr_le (n_hi + 1) _ (interior_subset (hH1_fwd n_hi _ _ (hγ_in_hi _))))
          (ht_strict.monotone (Nat.le_succ _))
    have hF_lo : t (n_lo - 3) ≤ (r (Ffun x)).1 := by
      by_cases h3 : 3 ≤ n_lo
      · by_cases hle : ‖(x : Euc2)‖ ≤ 1 / 2
        · simp only [Ffun, hle, ↓reduceDIte]
          set x2 : ClosedD2 := ⟨(2 : ℝ) • (x : Euc2), by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith⟩
          set y := Gdisc x2
          have hy_ge : R (n_lo - 3) ≤ ‖P.endHomeo (P.endHomeo.symm y)‖ := by
            rw [Homeomorph.apply_symm_apply]
            have h1 := (hG_shell x2).1
            simpa [R_lo, h3] using h1
          by_cases h4 : 4 ≤ n_lo
          · have hnotK : (P.endHomeo.symm y).1 ∉ K (n_lo - 3) := by
              intro hmem
              have heq : (n_lo - 4) + 1 = n_lo - 3 := by omega
              rw [← heq] at hmem
              have hlt := (hR_succ (n_lo - 4)).2 (P.endHomeo.symm y) hmem
              rw [heq] at hlt
              linarith
            exact hr_ge (n_lo - 3) _ (fun hi => hnotK (interior_subset hi))
          · have h0 : n_lo - 3 = 0 := by omega
            rw [h0, ht0]; exact (r _).2
        · simp only [Ffun, hle, ↓reduceDIte]
          refine le_trans (ht_strict.monotone (by omega : n_lo - 3 ≤ n_lo - 2)) ?_
          refine hr_ge (n_lo - 2) _ fun hi => ?_
          refine hH1_bwd (n_lo - 2) _ _ ?_ (interior_subset hi)
          intro hInt
          have heq : (n_lo - 2) + 1 = n_lo - 1 := by omega
          rw [heq] at hInt
          exact hγ_out_lo _ (by omega) (interior_subset hInt)
      · have h0 : n_lo - 3 = 0 := by omega
        rw [h0, ht0]; exact (r _).2
    by_cases hlt_m : (r (Ffun x)).1 < (r (γ zm)).1
    · refine ⟨zm, ?_⟩
      change dist (r (Ffun x)) (r (γ zm)) < δ (r (Ffun x))
      have hidx : n_lo + 1 ≤ (n_lo - 3) + 4 := by omega
      have hF_hi' : (r (Ffun x)).1 ≤ t ((n_lo - 3) + 4) :=
        le_trans (le_trans hlt_m.le hnlo_lt.le) (ht_strict.monotone hidx)
      have hgap := ht_gap (n_lo - 3) (r (Ffun x)) hF_lo hF_hi'
      have hzm_le : (r (γ zm)).1 ≤ t ((n_lo - 3) + 4) :=
        le_trans hnlo_lt.le (ht_strict.monotone hidx)
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    · by_cases hgt_M : (r (γ zM)).1 < (r (Ffun x)).1
      · refine ⟨zM, ?_⟩
        change dist (r (Ffun x)) (r (γ zM)) < δ (r (Ffun x))
        have hidx : n_hi + 2 ≤ (n_hi - 1) + 4 := by omega
        have hF_lo' : t (n_hi - 1) ≤ (r (Ffun x)).1 := le_trans hnhi_prev hgt_M.le
        have hF_hi' : (r (Ffun x)).1 ≤ t ((n_hi - 1) + 4) :=
          le_trans hF_hi (ht_strict.monotone hidx)
        have hgap := ht_gap (n_hi - 1) (r (Ffun x)) hF_lo' hF_hi'
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      · have hmem_Icc : (r (Ffun x)).1 ∈ Set.Icc (r (γ zm)).1 (r (γ zM)).1 :=
          ⟨not_lt.mp hlt_m, not_lt.mp hgt_M⟩
        have hS1_conn : IsPreconnected (Set.univ : Set BoundaryS1) := by
          let cp : unitInterval → BoundaryS1 := fun u =>
            ⟨WithLp.toLp 2 ![Real.cos (2 * Real.pi * u.1), Real.sin (2 * Real.pi * u.1)], by
              rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
              simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]⟩
          have hcp_cont : Continuous cp := by
            refine Continuous.subtype_mk ?_ _
            refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
            fin_cases i
            · exact Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)
            · exact Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)
          have hcp_surj : Set.range cp = Set.univ := by
            ext z; simp only [mem_range, mem_univ, iff_true]
            have hz1 : (z.1 0) ^ 2 + (z.1 1) ^ 2 = 1 := by
              have hsq : ‖z.1‖ ^ 2 = 1 := by rw [norm_eq_one_of_boundaryS1 z, one_pow]
              rw [EuclideanSpace.norm_sq_eq] at hsq
              simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hsq
            let w : ℂ := ⟨z.1 0, z.1 1⟩
            have hw : ‖w‖ = 1 := by
              rw [Complex.norm_def, Complex.normSq_apply]
              have : w.re * w.re + w.im * w.im = 1 := by simpa [w, sq] using hz1
              rw [this, Real.sqrt_one]
            let θ := Complex.arg w
            have h2pi : 0 < 2 * Real.pi := by positivity
            let t0 : ℝ := if 0 ≤ θ then θ / (2 * Real.pi) else (θ + 2 * Real.pi) / (2 * Real.pi)
            have ht0 : t0 ∈ Set.Icc (0 : ℝ) 1 := by
              by_cases h : 0 ≤ θ
              · simp only [t0, h, ↓reduceIte, mem_Icc]
                exact ⟨div_nonneg h h2pi.le, (div_le_one h2pi).mpr (by linarith [Complex.arg_le_pi w, Real.pi_pos])⟩
              · simp only [t0, h, ↓reduceIte, mem_Icc]
                exact ⟨div_nonneg (by linarith [Complex.neg_pi_lt_arg w]) h2pi.le,
                  (div_le_one h2pi).mpr (by linarith)⟩
            refine ⟨⟨t0, ht0⟩, ?_⟩
            have hcos : Real.cos (2 * Real.pi * t0) = z.1 0 := by
              have h1 : Real.cos θ = z.1 0 := by
                have := Complex.cos_arg (show w ≠ 0 by intro h; rw [h, norm_zero] at hw; exact zero_ne_one hw)
                simpa [w, hw] using this
              by_cases h : 0 ≤ θ
              · simp only [t0, h, ↓reduceIte]; rw [mul_div_cancel₀ _ h2pi.ne', h1]
              · simp only [t0, h, ↓reduceIte]; rw [mul_div_cancel₀ _ h2pi.ne', Real.cos_add_two_pi, h1]
            have hsin : Real.sin (2 * Real.pi * t0) = z.1 1 := by
              have h1 : Real.sin θ = z.1 1 := by
                have := Complex.sin_arg w
                simpa [w, hw] using this
              by_cases h : 0 ≤ θ
              · simp only [t0, h, ↓reduceIte]; rw [mul_div_cancel₀ _ h2pi.ne', h1]
              · simp only [t0, h, ↓reduceIte]; rw [mul_div_cancel₀ _ h2pi.ne', Real.sin_add_two_pi, h1]
            ext i; fin_cases i
            · simpa [cp] using hcos
            · simpa [cp] using hsin
          rw [← hcp_surj, ← Set.image_univ]
          exact isPreconnected_univ.image cp hcp_cont.continuousOn
        have hIVT := hS1_conn.intermediate_value (mem_univ zm) (mem_univ zM)
          (continuous_subtype_val.comp (hr_cont.comp γ.continuous)).continuousOn hmem_Icc
        rcases hIVT with ⟨z, _, hz⟩
        refine ⟨z, ?_⟩
        change dist (r (Ffun x)) (r (γ z)) < δ (r (Ffun x))
        have hrz : r (γ z) = r (Ffun x) := Subtype.ext hz
        rw [hrz, dist_self]
        exact δ.pos _

/-- A proper control witness with bottom homotopy control and top shell paths. -/
theorem exists_proper_control_map_cappedCylinder_with_L0_and_shellPath
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    {U : Set P} (hU : IsOpen U)
    (D : CappedProperEndData U)
    (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀)
    (δ : ControlRadius) (hδ : ∀ x : HalfLine, δ x ≤ 1 / 8) :
    ∃ Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ,
      (∀ (x : P) (t : unitInterval),
        dist (Wctrl.r (cappedBottom U (L₀ (t, x)))) (Wctrl.r (cappedBottom U x)) <
          δ (Wctrl.r (cappedBottom U (L₀ (t, x))))) ∧
      HasControlledPaths (fun u : U => (Wctrl.r (cappedTop U u)).1) 1 := by
  let : LocallyCompactSpace (CappedCylinder U) := (isOpen_cappedCylinder hU).locallyCompactSpace
  have : RegularSpace (CappedCylinder U) := inferInstance
  have : NormalSpace (CappedCylinder U) := inferInstance
  let swap : C(P × unitInterval, unitInterval × P) :=
    ⟨fun p => (p.2, p.1), continuous_snd.prodMk continuous_fst⟩
  let hswap_homeo : (P × unitInterval) ≃ₜ (unitInterval × P) :=
    { toFun := swap
      invFun := fun q => (q.2, q.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := swap.continuous
      continuous_invFun := continuous_snd.prodMk continuous_fst }
  let G : C(P × unitInterval, CappedCylinder U) :=
    (cappedBottom U).comp (L₀.toContinuousMap.comp swap)
  have hbot_cl : Topology.IsClosedEmbedding (cappedBottom U) := by
    have hlinv : Function.LeftInverse (fun w : CappedCylinder U => w.1.1) (cappedBottom U) :=
      fun _ => rfl
    have hind : Topology.IsInducing (cappedBottom U) := by
      refine ⟨le_antisymm (continuous_iff_le_induced.mp (cappedBottom U).continuous) ?_⟩
      intro s hs
      refine ⟨(fun w : CappedCylinder U => w.1.1) ⁻¹' s,
        hs.preimage (continuous_fst.comp continuous_subtype_val), ?_⟩
      ext x; rfl
    exact ⟨⟨hind, hlinv.injective⟩, isClosed_range_cappedBottom U⟩
  have hG_proper : ∀ K : Set (CappedCylinder U), IsCompact K → IsCompact (G ⁻¹' K) := fun K hK =>
    ((hbot_cl.isProperMap.comp hL₀_proper).comp hswap_homeo.isProperMap).isCompact_preimage hK
  obtain ⟨r, hr_cont, hr_prop, hH0, hH1, hG, hloop, hpaths⟩ :=
    exists_proper_control_map_with_extra_homotopy_and_shellPath
      (singleEndProperHCobordismOfCapped hU D eU) (cappedBottom U) hbot_cl G hG_proper δ hδ
  refine ⟨{
    r := r
    continuous_r := hr_cont
    proper_r := hr_prop
    track_H₀ := hH0
    track_H₁ := hH1
    loop_fill := hloop }, ?_, ?_⟩
  · intro x t
    have hG1 : G (x, 1) = cappedBottom U x := by
      change cappedBottom U (L₀ (1, x)) = cappedBottom U x
      rw [L₀.apply_one]; rfl
    simpa [G, swap, hG1] using hG x t 1
  · intro x y
    let e := cappedTopHomeoRange U
    obtain ⟨γ, hγ⟩ := hpaths (e x) (e y)
    refine ⟨(γ.map e.symm.continuous).cast (e.symm_apply_apply x).symm
      (e.symm_apply_apply y).symm, ?_⟩
    rintro _ ⟨t, rfl⟩
    let z : Set.range (cappedTop U) := γ.toContinuousMap t
    have hz : cappedTop U (e.symm z) = z.1 :=
      congrArg Subtype.val (e.apply_symm_apply z)
    change min (r (cappedTop U x)).1 (r (cappedTop U y)).1 - 1 ≤ (r (cappedTop U (e.symm z))).1 ∧
      (r (cappedTop U (e.symm z))).1 ≤ max (r (cappedTop U x)).1 (r (cappedTop U y)).1 + 1
    rw [hz]
    exact hγ (mem_range_self t)

end Poincare4DModern.Outer

namespace Poincare4DModern.Algebra

/-- One signed unit transvection or one coordinate sign reversal. -/
inductive ElemUnitStep (n : ℕ)
  | slide (a b : Fin n) (hab : a ≠ b) (pos : Bool)
  | neg (k : Fin n)

def ElemUnitStep.toMatrix {n : ℕ} : ElemUnitStep n → Matrix (Fin n) (Fin n) ℤ
  | .slide a b _ pos => Matrix.transvection a b (if pos then 1 else -1)
  | .neg k => Matrix.diagonal (fun i => if i = k then -1 else 1)

private theorem prod_replicate_slide {n : ℕ} (a b : Fin n) (hab : a ≠ b) (pos : Bool)
    (m : ℕ) :
    ((List.replicate m (ElemUnitStep.slide a b hab pos)).map ElemUnitStep.toMatrix).prod =
      Matrix.transvection a b ((m : ℤ) * (if pos then 1 else -1)) := by
  induction m with
  | zero => simp [Matrix.transvection_zero]
  | succ m ih =>
    rw [List.replicate_succ, List.map_cons, List.prod_cons, ih, ElemUnitStep.toMatrix,
      Matrix.transvection_mul_transvection_same _ _ hab]
    congr 1
    push_cast
    ring

theorem exists_elemUnitStep_list_of_isElemOrSign {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsElemOrSign A) :
    ∃ L : List (ElemUnitStep n), A = (L.map ElemUnitStep.toMatrix).prod := by
  induction hA with
  | one => exact ⟨[], rfl⟩
  | transvection a b hab c =>
    cases c with
    | ofNat m =>
      exact ⟨List.replicate m (.slide a b hab true), by rw [prod_replicate_slide]; simp⟩
    | negSucc m =>
      refine ⟨List.replicate (m + 1) (.slide a b hab false), ?_⟩
      rw [prod_replicate_slide]
      congr 1
      simp only [Bool.false_eq_true, ite_false, Int.negSucc_eq, Nat.cast_add, Nat.cast_one]
      ring
  | negDiag k => exact ⟨[.neg k], by simp [ElemUnitStep.toMatrix]⟩
  | mul _ _ ihA ihB =>
    obtain ⟨L, hL⟩ := ihA
    obtain ⟨T, hT⟩ := ihB
    exact ⟨L ++ T, by rw [List.map_append, List.prod_append, ← hL, ← hT]⟩

theorem ElemUnitStep.mul_toMatrix_apply {n : ℕ} {ι : Type*}
    (M : Matrix ι (Fin n) ℤ) (s : ElemUnitStep n) (i : ι) (j : Fin n) :
    (M * s.toMatrix) i j =
      match s with
      | .slide a b _ pos => if j = b then M i j + (if pos then 1 else -1) * M i a else M i j
      | .neg k => if j = k then -M i j else M i j := by
  cases s with
  | slide a b h pos =>
    by_cases hj : j = b
    · subst j
      simp [toMatrix]
    · simp [toMatrix, hj]
  | neg k => by_cases h : j = k <;> simp [toMatrix, Matrix.mul_diagonal, h]

theorem ElemUnitStep.toMatrix_mul_apply {n : ℕ} {ι : Type*}
    (s : ElemUnitStep n) (M : Matrix (Fin n) ι ℤ) (i : Fin n) (j : ι) :
    (s.toMatrix * M) i j =
      match s with
      | .slide a b _ pos => if i = a then M i j + (if pos then 1 else -1) * M b j else M i j
      | .neg k => if i = k then -M i j else M i j := by
  cases s with
  | slide a b h pos =>
    by_cases hi : i = a
    · subst i
      simp [toMatrix]
    · simp [toMatrix, hi]
  | neg k => by_cases h : i = k <;> simp [toMatrix, Matrix.diagonal_mul, h]

theorem ElemUnitStep.foldl_mul_toMatrix {n : ℕ} {ι : Type*}
    (L : List (ElemUnitStep n)) (M : Matrix ι (Fin n) ℤ) :
    L.foldl (fun X s => X * s.toMatrix) M = M * (L.map toMatrix).prod := by
  induction L generalizing M with
  | nil => simp
  | cons s L ih => simp [ih, Matrix.mul_assoc]

theorem ElemUnitStep.foldr_toMatrix_mul {n : ℕ} {ι : Type*}
    (L : List (ElemUnitStep n)) (M : Matrix (Fin n) ι ℤ) :
    L.foldr (fun s X => s.toMatrix * X) M = (L.map toMatrix).prod * M := by
  induction L with
  | nil => simp
  | cons s L ih => simp [ih, Matrix.mul_assoc]

theorem ElemUnitStep.foldr_mulVec {n : ℕ} (L : List (ElemUnitStep n)) (v : Fin n → ℤ) :
    L.foldr (fun s w => s.toMatrix.mulVec w) v = (L.map toMatrix).prod.mulVec v := by
  induction L with
  | nil => simp
  | cons s L ih => simp [ih, Matrix.mulVec_mulVec]

theorem BlockElementaryG.exists_elemUnitStep_list {b : ℕ → ℕ} (U : BlockElementaryG b) (k : ℕ) :
    ∃ L : List (ElemUnitStep (b (2 * k) + b (2 * k + 1))),
      LinearMap.toMatrix' (U.blockEquiv k).toLinearMap = (L.map ElemUnitStep.toMatrix).prod ∧
      ∀ v, U.toLinearEquiv (outBlockG b k v) =
        outBlockG b k (L.foldr (fun s w => s.toMatrix.mulVec w) v) := by
  obtain ⟨L, hL⟩ := exists_elemUnitStep_list_of_isElemOrSign (U.isElem k)
  refine ⟨L, hL, fun v => ?_⟩
  change U.toLinearMap _ = _
  rw [U.toLinearMap_outBlockG, ElemUnitStep.foldr_mulVec, ← hL, LinearMap.toMatrix'_mulVec]
  rfl

theorem BlockElementaryF.exists_zero_elemUnitStep_list {a : ℕ → ℕ} (V : BlockElementaryF a) :
    ∃ L : List (ElemUnitStep (a 0)),
      LinearMap.toMatrix' V.zeroEquiv.toLinearMap = (L.map ElemUnitStep.toMatrix).prod ∧
      ∀ v, V.toLinearEquiv (DirectSum.of _ 0 v) =
        DirectSum.of _ 0 (L.foldr (fun s w => s.toMatrix.mulVec w) v) := by
  obtain ⟨L, hL⟩ := exists_elemUnitStep_list_of_isElemOrSign V.zeroIsElem
  refine ⟨L, hL, fun v => ?_⟩
  change V.toLinearMap _ = _
  rw [V.toLinearMap_of_zero, ElemUnitStep.foldr_mulVec, ← hL, LinearMap.toMatrix'_mulVec]
  rfl

theorem BlockElementaryF.exists_step_elemUnitStep_list {a : ℕ → ℕ} (V : BlockElementaryF a) (k : ℕ) :
    ∃ L : List (ElemUnitStep (a (2 * k + 1) + a (2 * k + 2))),
      LinearMap.toMatrix' (V.stepEquiv k).toLinearMap = (L.map ElemUnitStep.toMatrix).prod ∧
      ∀ v, V.toLinearEquiv (outBlockF a k v) =
        outBlockF a k (L.foldr (fun s w => s.toMatrix.mulVec w) v) := by
  obtain ⟨L, hL⟩ := exists_elemUnitStep_list_of_isElemOrSign (V.stepIsElem k)
  refine ⟨L, hL, fun v => ?_⟩
  change V.toLinearMap _ = _
  rw [V.toLinearMap_outBlockF, ElemUnitStep.foldr_mulVec, ← hL, LinearMap.toMatrix'_mulVec]
  rfl

end Poincare4DModern.Algebra

namespace Poincare4DModern.Outer

private theorem detour_path_around_closed_set {X : Type*} [TopologicalSpace X]
    {x y : X} (p : Path x y) {K O : Set X}
    (hK : IsClosed K) (hO : IsOpen O) (hOK : O ⊆ K)
    (hbd : IsPathConnected (K \ O)) (hx : x ∉ O) (hy : y ∉ O) :
    ∃ q : Path x y, Set.range q ⊆ (Set.range p ∪ K) \ O := by
  let S := p ⁻¹' K
  have hS : IsCompact S := (hK.preimage p.continuous).isCompact
  by_cases hne : S.Nonempty
  · obtain ⟨l, hl, hmin⟩ := hS.exists_isMinOn hne continuousOn_id
    obtain ⟨r, hr, hmax⟩ := hS.exists_isMaxOn hne continuousOn_id
    have hleft : p l ∉ O := by
      by_cases h0 : l = 0
      · simpa [h0] using hx
      · intro h
        have hc : l ∈ closure (Iio l) := by
          rw [closure_Iio' (show (Iio l).Nonempty from ⟨0, lt_of_le_of_ne (by exact l.2.1) (Ne.symm h0)⟩)]
          exact self_mem_Iic
        obtain ⟨t, ht, htl⟩ := (mem_closure_iff_nhds.mp hc) (p ⁻¹' O)
          ((hO.preimage p.continuous).mem_nhds h)
        exact (not_lt_of_ge (show l ≤ t from hmin (hOK ht))) (show t < l from htl)
    have hright : p r ∉ O := by
      by_cases h1 : r = 1
      · simpa [h1] using hy
      · intro h
        have hc : r ∈ closure (Ioi r) := by
          rw [closure_Ioi' (show (Ioi r).Nonempty from ⟨1, lt_of_le_of_ne (by exact r.2.2) h1⟩)]
          exact self_mem_Ici
        obtain ⟨t, ht, hrt⟩ := (mem_closure_iff_nhds.mp hc) (p ⁻¹' O)
          ((hO.preimage p.continuous).mem_nhds h)
        exact (not_lt_of_ge (show t ≤ r from hmax (hOK ht))) (show r < t from hrt)
    obtain ⟨b, hb⟩ := hbd.joinedIn (p l) ⟨hl, hleft⟩ (p r) ⟨hr, hright⟩
    have hp₁ : Set.range (p.subpath 0 l) ⊆ (Set.range p ∪ K) \ O := by
      rw [Path.range_subpath_of_le _ _ _ l.2.1]
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨Or.inl (mem_range_self _), fun ho => ?_⟩
      have he := le_antisymm ht.2 (hmin (hOK ho))
      exact hleft (he ▸ ho)
    have hp₂ : Set.range (p.subpath r 1) ⊆ (Set.range p ∪ K) \ O := by
      rw [Path.range_subpath_of_le _ _ _ r.2.2]
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨Or.inl (mem_range_self _), fun ho => ?_⟩
      have he := le_antisymm (hmax (hOK ho)) ht.1
      exact hright (he.symm ▸ ho)
    refine ⟨(((p.subpath 0 l).trans b).trans (p.subpath r 1)).cast p.source.symm p.target.symm, ?_⟩
    change Set.range (((p.subpath 0 l).trans b).trans (p.subpath r 1)) ⊆ _
    rw [Path.trans_range, Path.trans_range]
    exact union_subset (union_subset hp₁ (by
      rintro _ ⟨t, rfl⟩
      exact ⟨Or.inr (hb t).1, (hb t).2⟩)) hp₂
  · refine ⟨p, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact ⟨Or.inl (mem_range_self _), fun h => hne ⟨t, hOK h⟩⟩

/-- Replace the portions of a path inside finitely many disjoint closed sets by
paths in their respective complements of the forbidden open subsets. -/
theorem detour_path_around_finset_disjoint_closed_sets
    {X ι : Type*} [TopologicalSpace X] {x y : X} (p : Path x y)
    (s : Finset ι) (K O : ι → Set X) (hdisj : Pairwise (Disjoint on K))
    (hK : ∀ i, IsClosed (K i)) (hO : ∀ i, IsOpen (O i))
    (hOK : ∀ i, O i ⊆ K i) (hbd : ∀ i, IsPathConnected (K i \ O i))
    (hx : ∀ i ∈ s, x ∉ O i) (hy : ∀ i ∈ s, y ∉ O i) :
    ∃ q : Path x y,
      Set.range q ⊆ Set.range p ∪ ⋃ i ∈ s, K i ∧
      ∀ i ∈ s, Disjoint (Set.range q) (O i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨p, subset_union_left, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨p', hp', ha⟩ := ih
      (fun i hi => hx i (Finset.mem_insert_of_mem hi))
      (fun i hi => hy i (Finset.mem_insert_of_mem hi))
    obtain ⟨q, hq⟩ := detour_path_around_closed_set p' (hK j) (hO j) (hOK j) (hbd j)
      (hx j (Finset.mem_insert_self _ _)) (hy j (Finset.mem_insert_self _ _))
    refine ⟨q, ?_, ?_⟩
    · intro z hz
      rcases (hq hz).1 with h | h
      · rcases hp' h with h | h
        · exact Or.inl h
        · obtain ⟨i, hi⟩ := mem_iUnion.mp h
          obtain ⟨his, hiK⟩ := mem_iUnion.mp hi
          exact Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_insert_of_mem his, hiK⟩⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨Finset.mem_insert_self _ _, h⟩⟩)
    · intro i hi
      refine Set.disjoint_left.mpr fun z hz hzi => ?_
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (hq hz).2 hzi
      · rcases (hq hz).1 with h | h
        · exact Set.disjoint_left.mp (ha i hi) h hzi
        · exact Set.disjoint_left.mp (hdisj (i := j) (j := i) (fun e => hj (e.symm ▸ hi))) h (hOK i hzi)

private theorem detour_path_around_locallyFinite_disjoint_closed_sets
    {X ι : Type*} [TopologicalSpace X] {x y : X} (p : Path x y)
    (K O : ι → Set X) (hdisj : Pairwise (Disjoint on K))
    (hK : ∀ i, IsClosed (K i)) (hO : ∀ i, IsOpen (O i))
    (hOK : ∀ i, O i ⊆ K i) (hbd : ∀ i, IsPathConnected (K i \ O i))
    (hlf : LocallyFinite K) (hx : ∀ i, x ∉ O i) (hy : ∀ i, y ∉ O i) :
    ∃ q : Path x y,
      Set.range q ⊆ Set.range p ∪ ⋃ i : {i // (K i ∩ Set.range p).Nonempty}, K i ∧
      ∀ i, Disjoint (Set.range q) (O i) := by
  classical
  let s := (hlf.finite_nonempty_inter_compact (isCompact_range p.continuous)).toFinset
  have hs (i : ι) : i ∈ s ↔ (K i ∩ Set.range p).Nonempty := Set.Finite.mem_toFinset _
  obtain ⟨q, hq, ha⟩ := detour_path_around_finset_disjoint_closed_sets p s K O hdisj hK hO hOK hbd
    (fun i _ => hx i) (fun i _ => hy i)
  refine ⟨q, ?_, ?_⟩
  · intro z hz
    rcases hq hz with h | h
    · exact Or.inl h
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      obtain ⟨his, hiK⟩ := mem_iUnion.mp hi
      exact Or.inr (mem_iUnion.mpr ⟨⟨i, (hs i).mp his⟩, hiK⟩)
  · intro i
    by_cases hi : i ∈ s
    · exact ha i hi
    · refine Set.disjoint_left.mpr fun z hz hzi => ?_
      rcases hq hz with h | h
      · exact hi ((hs i).mpr ⟨z, hOK i hzi, h⟩)
      · obtain ⟨j, hj⟩ := mem_iUnion.mp h
        obtain ⟨hjs, hjK⟩ := mem_iUnion.mp hj
        exact Set.disjoint_left.mp (hdisj (i := j) (j := i) (fun e => hi (e ▸ hjs))) hjK (hOK i hzi)

end Poincare4DModern.Outer

namespace Poincare4DModern.Outer

private abbrev SlabTubeDomain := unitSphere 3 × Metric.closedBall (0 : Euc 2) 2

/-- The tube obtained by halving each normal coordinate of the radius-two tube. -/
def slabShrunkTube {M : Type*} (T : SlabTubeDomain → M) : SlabTubeDomain → M := fun p =>
  T (p.1, ⟨(1 / 2 : ℝ) • p.2.1, by
    have h := mem_closedBall_zero_iff.mp p.2.2
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    linarith⟩)

private theorem range_slabShrunkTube {M : Type*} (T : SlabTubeDomain → M) :
    Set.range (slabShrunkTube T) = T '' {p | ‖p.2.1‖ ≤ 1} := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨_, ?_, rfl⟩
    change ‖(1 / 2 : ℝ) • p.2.1‖ ≤ 1
    have h := mem_closedBall_zero_iff.mp p.2.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    linarith
  · rintro ⟨p, hp, rfl⟩
    have h : ‖p.2.1‖ ≤ 1 := hp
    refine ⟨(p.1, ⟨(2 : ℝ) • p.2.1, ?_⟩), ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      linarith
    · apply congrArg T
      refine Prod.ext rfl (Subtype.ext ?_)
      change (1 / 2 : ℝ) • ((2 : ℝ) • p.2.1) = p.2.1
      rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

set_option maxHeartbeats 600000 in
/-- An open path component containing the active shrunk tubes and excluding all
inactive shrunk tubes. An inactive tube whose range meets the original slab
enlarges the required radial allowance by at most its oscillation bound `2*K`. -/
theorem exists_pathConnected_openSlab_avoiding_shrunk_tubes_4d
    {M κ : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc4 M]
    (r : M → ℝ) (hr : Continuous r) (Cₚ K a b : ℝ) (hC : 0 ≤ Cₚ) (hK : 0 ≤ K)
    (hpaths : HasControlledPaths r Cₚ)
    (T : κ → SlabTubeDomain → M)
    (hT_cont : ∀ k, Continuous (T k)) (hT_inj : ∀ k, Injective (T k))
    (hT_open : ∀ k, IsOpen (T k '' {p | ‖p.2.1‖ < 2}))
    (hT_disj : Pairwise (Disjoint on fun k => Set.range (T k)))
    (hT_lf : LocallyFinite (fun k => Set.range (T k)))
    (S : Finset κ) (hS : S.Nonempty)
    (hactive : ∀ k ∈ S, Set.range (T k) ⊆ r ⁻¹' Ioo a b)
    (hosc : ∀ k ∉ S, ∀ p q, |r (T k p) - r (T k q)| ≤ 2 * K) :
    ∃ U_blk : Set M, IsOpen U_blk ∧ IsPathConnected U_blk ∧
      (∀ k ∈ S, Set.range (slabShrunkTube (T k)) ⊆ U_blk) ∧
      (∀ k ∉ S, Disjoint U_blk (Set.range (slabShrunkTube (T k)))) ∧
      U_blk ⊆ r ⁻¹' Ioo (a - (Cₚ + 2 * K + 1)) (b + (Cₚ + 2 * K + 1)) := by
  classical
  let : CompactSpace (unitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : CompactSpace (Metric.closedBall (0 : Euc 2) 2) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let I := {k : κ // k ∉ S}
  let tube : I → Set M := fun k => Set.range (T k.1)
  let cut : I → Set M := fun k => Set.range (slabShrunkTube (T k.1))
  let guard : I → Set M := fun k => T k.1 '' {p | ‖p.2.1‖ ≤ 3 / 2}
  let inner : I → Set M := fun k => T k.1 '' {p | ‖p.2.1‖ < 3 / 2}
  have hnorm : Continuous (fun p : SlabTubeDomain => ‖p.2.1‖) :=
    (continuous_subtype_val.comp continuous_snd).norm
  have hguard (k : I) : guard k ⊆ tube k := image_subset_range _ _
  have hinner (k : I) : inner k ⊆ guard k := image_mono fun p hp => show ‖p.2.1‖ ≤ (3 / 2 : ℝ) from le_of_lt (show ‖p.2.1‖ < (3 / 2 : ℝ) from hp)
  have hcut (k : I) : cut k ⊆ inner k := by
    rw [show cut k = Set.range (slabShrunkTube (T k.1)) by rfl, range_slabShrunkTube]
    exact image_mono fun p hp => show ‖p.2.1‖ < (3 / 2 : ℝ) from
      lt_of_le_of_lt (show ‖p.2.1‖ ≤ (1 : ℝ) from hp) (by norm_num)
  have hcutclosed (k : I) : IsClosed (cut k) := by
    change IsClosed (Set.range (slabShrunkTube (T k.1)))
    rw [range_slabShrunkTube]
    exact ((isClosed_le hnorm continuous_const).isCompact.image (hT_cont k.1)).isClosed
  have hguardclosed (k : I) : IsClosed (guard k) :=
    ((isClosed_le hnorm continuous_const).isCompact.image (hT_cont k.1)).isClosed
  have hopen (k : I) : IsOpen (inner k) := by
    have heq : inner k = T k.1 '' {p | ‖p.2.1‖ < 2} \ T k.1 '' {p | 3 / 2 ≤ ‖p.2.1‖} := by
      change T k.1 '' {p | ‖p.2.1‖ < 3 / 2} = _
      rw [← Set.image_sdiff (hT_inj k.1)]
      apply congrArg (fun s : Set SlabTubeDomain => T k.1 '' s)
      ext p
      change ‖p.2.1‖ < 3 / 2 ↔ ‖p.2.1‖ < 2 ∧ ¬3 / 2 ≤ ‖p.2.1‖
      exact ⟨fun h => ⟨h.trans (by norm_num), not_le_of_gt h⟩, fun h => lt_of_not_ge h.2⟩
    rw [heq]
    exact (hT_open k.1).sdiff (((isClosed_le continuous_const hnorm).isCompact.image
      (hT_cont k.1)).isClosed)
  have hboundary (k : I) : IsPathConnected (guard k \ inner k) := by
    let f : unitSphere 3 × sphere (0 : Euc 2) (3 / 2) → M := fun p =>
      T k.1 (p.1, ⟨p.2.1, mem_closedBall_zero_iff.mpr (by
        have h := mem_sphere_zero_iff_norm.mp p.2.2
        linarith)⟩)
    have hf : Continuous f :=
      (hT_cont k.1).comp (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
    let : PathConnectedSpace (unitSphere 3) :=
      isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_eucSphere (by decide : 1 < 3) zero_le_one)
    let : PathConnectedSpace (sphere (0 : Euc 2) (3 / 2)) :=
      isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_eucSphere (by decide : 1 < 2) (by norm_num))
    have heq : guard k \ inner k = Set.range f := by
      change T k.1 '' {p | ‖p.2.1‖ ≤ 3 / 2} \ T k.1 '' {p | ‖p.2.1‖ < 3 / 2} = _
      rw [← Set.image_sdiff (hT_inj k.1)]
      ext z
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hn : ‖p.2.1‖ = 3 / 2 := le_antisymm hp.1 (le_of_not_gt hp.2)
        exact ⟨(p.1, ⟨p.2.1, mem_sphere_zero_iff_norm.mpr hn⟩), rfl⟩
      · rintro ⟨p, hp⟩
        have hn := mem_sphere_zero_iff_norm.mp p.2.2
        let d : SlabTubeDomain := (p.1, ⟨p.2.1, mem_closedBall_zero_iff.mpr (by linarith)⟩)
        refine ⟨d, ⟨?_, ?_⟩, hp⟩
        · exact show ‖p.2.1‖ ≤ (3 / 2 : ℝ) from hn.le
        · exact show ¬‖p.2.1‖ < (3 / 2 : ℝ) from not_lt_of_ge hn.ge
    rw [heq]
    exact isPathConnected_range hf
  have htubelf : LocallyFinite tube := hT_lf.comp_injective Subtype.val_injective
  have hdisj : Pairwise (Disjoint on guard) := fun i j hij =>
    (hT_disj (fun e => hij (Subtype.ext e))).mono (hguard i) (hguard j)
  let B := r ⁻¹' Ioo (a - Cₚ - 1) (b + Cₚ + 1)
  let A := B ∪ ⋃ k : {k : I // (tube k ∩ B).Nonempty}, T k.1.1 '' {p | ‖p.2.1‖ < 2}
  let V := A \ ⋃ k : I, cut k
  have hA : IsOpen A := (isOpen_Ioo.preimage hr).union
    (isOpen_iUnion fun (k : {k : I // (tube k ∩ B).Nonempty}) => hT_open k.1.1)
  have hV : IsOpen V := hA.sdiff
    ((htubelf.subset (fun k => (hcut k).trans ((hinner k).trans (hguard k)))).isClosed_iUnion hcutclosed)
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace Euc4 M
  have hAslab : A ⊆ r ⁻¹' Ioo (a - (Cₚ + 2 * K + 1)) (b + (Cₚ + 2 * K + 1)) := by
    intro z hz
    change _ < r z ∧ r z < _
    rcases hz with hz | hz
    · change a - Cₚ - 1 < r z ∧ r z < b + Cₚ + 1 at hz
      constructor <;> linarith [hz.1, hz.2]
    · obtain ⟨k, u, _, rfl⟩ := mem_iUnion.mp hz
      obtain ⟨w, ⟨v, rfl⟩, hw⟩ := k.2
      change a - Cₚ - 1 < r (T k.1.1 v) ∧ r (T k.1.1 v) < b + Cₚ + 1 at hw
      obtain ⟨hl, hu⟩ := abs_le.mp (hosc k.1.1 k.1.2 u v)
      constructor <;> linarith [hw.1, hw.2]
  obtain ⟨k₀, hk₀⟩ := hS
  obtain ⟨θ, hθ⟩ := (isPathConnected_eucSphere (by decide : 1 < 3) zero_le_one).nonempty
  let base := T k₀ (⟨θ, hθ⟩, ⟨0, by simp⟩)
  have hbase : base ∈ r ⁻¹' Ioo a b := hactive k₀ hk₀ (mem_range_self _)
  have havoid {k : κ} (hk : k ∈ S) {x : M} (hx : x ∈ Set.range (T k)) (j : I) :
      x ∉ tube j := fun hj => Set.disjoint_left.mp
        (hT_disj (i := k) (j := j.1) (fun e => j.2 (e ▸ hk))) hx hj
  have hbaseV : base ∈ V := by
    refine ⟨Or.inl ?_, fun h => ?_⟩
    · change a - Cₚ - 1 < r base ∧ r base < b + Cₚ + 1
      exact ⟨by linarith [hbase.1], by linarith [hbase.2]⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact havoid hk₀ (mem_range_self _) j ((hguard j) (hinner j (hcut j hj)))
  refine ⟨pathComponentIn V base, hV.pathComponentIn _, isPathConnected_pathComponentIn hbaseV,
    ?_, ?_, pathComponentIn_subset.trans (sdiff_subset.trans hAslab)⟩
  · intro k hk x hx
    have hxt : x ∈ Set.range (T k) := by
      rw [range_slabShrunkTube] at hx
      exact image_subset_range _ _ hx
    have hxslab := hactive k hk hxt
    obtain ⟨p, hp⟩ := hpaths base x
    have hpB : Set.range p ⊆ B := by
      intro z hz
      have hz' := hp hz
      change min (r base) (r x) - Cₚ ≤ r z ∧ r z ≤ max (r base) (r x) + Cₚ at hz'
      change a - Cₚ - 1 < r z ∧ r z < b + Cₚ + 1
      constructor
      · linarith [lt_min hbase.1 hxslab.1, hz'.1]
      · linarith [max_lt hbase.2 hxslab.2, hz'.2]
    obtain ⟨q, hq, hqa⟩ := detour_path_around_locallyFinite_disjoint_closed_sets p guard inner
      hdisj hguardclosed hopen hinner hboundary (htubelf.subset hguard)
      (fun j h => havoid hk₀ (mem_range_self _) j (hguard j (hinner j h)))
      (fun j h => havoid hk hxt j (hguard j (hinner j h)))
    refine ⟨q, fun t => ⟨?_, ?_⟩⟩
    · rcases hq (mem_range_self t) with hp | hp
      · exact Or.inl (hpB hp)
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hp
        obtain ⟨z, hz₁, hz₂⟩ := j.2
        have hmeet : (tube j.1 ∩ B).Nonempty := ⟨z, hguard j.1 hz₁, hpB hz₂⟩
        rcases hj with ⟨u, hu, he⟩
        have hu' : ‖u.2.1‖ < (2 : ℝ) :=
          lt_of_le_of_lt (show ‖u.2.1‖ ≤ (3 / 2 : ℝ) from hu) (by norm_num)
        exact Or.inr (mem_iUnion.mpr ⟨⟨j.1, hmeet⟩, u, hu', he⟩)
    · intro h
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact Set.disjoint_left.mp (hqa j) (mem_range_self t) (hcut j hj)
  · intro k hk
    exact Set.disjoint_left.mpr fun x hx hxk =>
      (pathComponentIn_subset hx).2 (mem_iUnion.mpr ⟨⟨k, hk⟩, hxk⟩)

end Poincare4DModern.Outer

namespace Poincare4DModern.Outer

private def sphereToUnitDisk {n : ℕ} (u : unitSphere n) : unitDisk n :=
  ⟨u.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp u.2).le⟩

private def modelBelt3DiskCap {r : ℝ} (hr : 0 < r) (p : unitDisk 3 × unitSphere 2) :
    ModelBelt3 :=
  let q := (modelH3ToDiskCap hr).symm (p.1, sphereToUnitDisk p.2)
  ⟨q.1, (modelH3ToDiskCap_mem_ModelBelt3 hr q).mp (by
    simp only [q, Homeomorph.apply_symm_apply]
    exact p.2.2)⟩

private theorem continuous_modelBelt3DiskCap {r : ℝ} (hr : 0 < r) :
    Continuous (modelBelt3DiskCap hr) :=
  (continuous_subtype_val.comp ((modelH3ToDiskCap hr).symm.continuous.comp
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))).subtype_mk _

private theorem modelBelt3DiskCap_bijective {r : ℝ} (hr : 0 < r) :
    Bijective (modelBelt3DiskCap hr) := by
  constructor
  · intro p q hpq
    have he : ((modelH3ToDiskCap hr).symm (p.1, sphereToUnitDisk p.2)).1 =
        ((modelH3ToDiskCap hr).symm (q.1, sphereToUnitDisk q.2)).1 :=
      congrArg (fun q : ModelBelt3 => q.1) hpq
    have h := (modelH3ToDiskCap hr).symm.injective (Subtype.ext he)
    exact Prod.ext (congrArg (fun z : unitDisk 3 × unitDisk 2 => z.1) h)
      (Subtype.ext (congrArg (fun z : unitDisk 3 × unitDisk 2 => z.2.1) h))
  · intro q
    let d := modelH3ToDiskCap hr ⟨q.1, q.2.1⟩
    let p : unitDisk 3 × unitSphere 2 := (d.1, ⟨d.2.1,
      (modelH3ToDiskCap_mem_ModelBelt3 hr ⟨q.1, q.2.1⟩).mpr q.2⟩)
    refine ⟨p, Subtype.ext ?_⟩
    change ((modelH3ToDiskCap hr).symm (p.1, sphereToUnitDisk p.2)).1 = q.1
    have hp : (p.1, sphereToUnitDisk p.2) = d := Prod.ext rfl (Subtype.ext rfl)
    rw [hp]
    exact congrArg Subtype.val ((modelH3ToDiskCap hr).symm_apply_apply ⟨q.1, q.2.1⟩)

private theorem modelBelt3DiskCap_mem_attach {r : ℝ} (hr : 0 < r)
    (p : unitDisk 3 × unitSphere 2) :
    (modelBelt3DiskCap hr p).1 ∈ ModelAttach3 ↔ ‖p.1.1‖ = 1 := by
  let q := (modelH3ToDiskCap hr).symm (p.1, sphereToUnitDisk p.2)
  change q.1 ∈ ModelAttach3 ↔ _
  rw [← modelH3ToDiskCap_mem_ModelAttach3 hr q, show modelH3ToDiskCap hr q =
    (p.1, sphereToUnitDisk p.2) from (modelH3ToDiskCap hr).apply_symm_apply _]
  exact mem_sphere_zero_iff_norm

private def modelAttach3DiskCap {r : ℝ} (hr : 0 < r) (p : unitSphere 3 × unitDisk 2) :
    ModelAttach3 :=
  let q := (modelH3ToDiskCap hr).symm (sphereToUnitDisk p.1, p.2)
  ⟨q.1, (modelH3ToDiskCap_mem_ModelAttach3 hr q).mp (by
    simp only [q, Homeomorph.apply_symm_apply]
    exact p.1.2)⟩

private theorem continuous_modelAttach3DiskCap {r : ℝ} (hr : 0 < r) :
    Continuous (modelAttach3DiskCap hr) :=
  (continuous_subtype_val.comp ((modelH3ToDiskCap hr).symm.continuous.comp
    (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd))).subtype_mk _

private theorem modelAttach3DiskCap_surjective {r : ℝ} (hr : 0 < r) :
    Surjective (modelAttach3DiskCap hr) := by
  intro q
  let d := modelH3ToDiskCap hr ⟨q.1, q.2.1⟩
  let p : unitSphere 3 × unitDisk 2 := (⟨d.1.1,
    (modelH3ToDiskCap_mem_ModelAttach3 hr ⟨q.1, q.2.1⟩).mpr q.2⟩, d.2)
  refine ⟨p, Subtype.ext ?_⟩
  change ((modelH3ToDiskCap hr).symm (sphereToUnitDisk p.1, p.2)).1 = q.1
  have hp : (sphereToUnitDisk p.1, p.2) = d := Prod.ext (Subtype.ext rfl) rfl
  rw [hp]
  exact congrArg Subtype.val ((modelH3ToDiskCap hr).symm_apply_apply ⟨q.1, q.2.1⟩)

private theorem modelAttach3DiskCap_corner {r : ℝ} (hr : 0 < r) (p : unitSphere 3 × unitSphere 2) :
    (modelAttach3DiskCap hr (p.1, sphereToUnitDisk p.2)).1 ∈ ModelBelt3 := by
  let q := (modelH3ToDiskCap hr).symm (sphereToUnitDisk p.1, sphereToUnitDisk p.2)
  change q.1 ∈ ModelBelt3
  rw [← modelH3ToDiskCap_mem_ModelBelt3 hr q, show modelH3ToDiskCap hr q =
    (sphereToUnitDisk p.1, sphereToUnitDisk p.2) from (modelH3ToDiskCap hr).apply_symm_apply _]
  exact p.2.2

private theorem isOpen_belt3_interior {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M]
    (f : unitDisk 3 × unitSphere 2 → M) (hf : Continuous f) (hi : Injective f) :
    IsOpen (f '' {p | ‖p.1.1‖ < 1}) := by
  let e : Euc4 ≃ₜ (Euc 3 × Euc 1) :=
    (LinearEquiv.ofFinrankEq (R := ℝ) (M := Euc4) (M' := Euc 3 × Euc 1)
      (by simp [Euc, Module.finrank_prod])).toContinuousLinearEquiv.toHomeomorph
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨⟨x, u⟩, hx, rfl⟩
  let : Fact (Module.finrank ℝ (Euc 2) = 1 + 1) := ⟨by simp [Euc]⟩
  let : ChartedSpace (Euc 1) (unitSphere 2) :=
    EuclideanSpace.instChartedSpaceSphere (n := 1) (E := Euc 2)
  let c := chartAt (Euc 1) u
  let V := e ⁻¹' (ball (0 : Euc 3) 1 ×ˢ c.target)
  have hV : IsOpen V := (isOpen_ball.prod c.open_target).preimage e.continuous
  let g : V → unitDisk 3 × unitSphere 2 := fun p =>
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
    exact Prod.ext (congrArg (fun z : unitDisk 3 × unitSphere 2 => z.1.1) hpq)
      (c.symm.injOn p.2.2 q.2.2 (congrArg Prod.snd hpq))
  refine ⟨Set.range (f ∘ g), ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨g p, mem_ball_zero_iff.mp p.2.1, rfl⟩
  · exact isOpen_range_of_continuous_injective_manifold hV (hf.comp hg) (hi.comp hgi)
  · have hcu : u ∈ c.source := mem_chart_source (Euc 1) u
    let p : V := ⟨e.symm (x.1, c u), by
      change e (e.symm (x.1, c u)) ∈ ball (0 : Euc 3) 1 ×ˢ c.target
      rw [e.apply_symm_apply]
      exact ⟨mem_ball_zero_iff.mpr hx, c.map_source hcu⟩⟩
    refine ⟨p, congrArg f ?_⟩
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst (e.apply_symm_apply (x.1, c u))
    · change c.symm (e (e.symm (x.1, c u))).2 = u
      rw [e.apply_symm_apply, c.left_inv hcu]

section MiddleLevel

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius} {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ}
  {M_mid M₁ : Type}
  [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
  {c₂ c₃ : ℕ → ℕ}
  {R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁
    (Σ n : ℕ, Fin (c₂ n)) (Σ m : ℕ, Fin (c₃ m))}

private abbrev upperFlowDomain (R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁
    (Σ n : ℕ, Fin (c₂ n)) (Σ m : ℕ, Fin (c₃ m))) : Set M_mid :=
  (⋃ j, (fun q : ModelAttach3 => (R.hi.attach3 j q).1) '' {q | q.1 ∉ ModelBelt3})ᶜ

private abbrev upperBeltInterior (R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁
    (Σ n : ℕ, Fin (c₂ n)) (Σ m : ℕ, Fin (c₃ m))) (j : Σ m : ℕ, Fin (c₃ m)) : Set M₁ :=
  R.hiBelt3 j '' {q | q.1 ∉ ModelAttach3}

omit [SecondCountableTopology P] [LocallyCompactSpace P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
private theorem upperBelt_geometry (j : Σ m : ℕ, Fin (c₃ m)) :
    IsClosed (Set.range (R.hiBelt3 j)) ∧ IsOpen (upperBeltInterior R j) ∧
    IsPathConnected (Set.range (R.hiBelt3 j) \ upperBeltInterior R j) := by
  let h := R.hi_r₀_pos j
  let f := R.hiBelt3 j ∘ modelBelt3DiskCap h
  have hf : Continuous f := (R.continuous_hiBelt3 j).comp (continuous_modelBelt3DiskCap h)
  have hfi : Injective f := (R.injective_hiBelt3 j).comp (modelBelt3DiskCap_bijective h).1
  have hf_range : Set.range f = Set.range (R.hiBelt3 j) :=
    (modelBelt3DiskCap_bijective h).2.range_comp _
  have hinner : upperBeltInterior R j = f '' {p | ‖p.1.1‖ < 1} := by
    ext m
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, rfl⟩ := (modelBelt3DiskCap_bijective h).2 q
      exact ⟨p, lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) (fun he =>
        hq ((modelBelt3DiskCap_mem_attach h p).mpr he)), rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, fun hq => (ne_of_lt hp) ((modelBelt3DiskCap_mem_attach h p).mp hq), rfl⟩
  let : CompactSpace (unitDisk 3) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace (unitSphere 2) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  refine ⟨hf_range ▸ (isCompact_range hf).isClosed, hinner.symm ▸ isOpen_belt3_interior f hf hfi, ?_⟩
  let g : unitSphere 3 × unitSphere 2 → M₁ := fun p => f (sphereToUnitDisk p.1, p.2)
  have hg : Continuous g := hf.comp
    (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd)
  let : PathConnectedSpace (unitSphere 3) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_eucSphere (by decide : 1 < 3) zero_le_one)
  let : PathConnectedSpace (unitSphere 2) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_eucSphere (by decide : 1 < 2) zero_le_one)
  have heq : Set.range (R.hiBelt3 j) \ upperBeltInterior R j = Set.range g := by
    rw [← hf_range, hinner, ← image_univ, ← Set.image_sdiff hfi]
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hn : ‖p.1.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (le_of_not_gt hp.2)
      exact ⟨(⟨p.1.1, mem_sphere_zero_iff_norm.mpr hn⟩, p.2), rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨(sphereToUnitDisk p.1, p.2), ⟨mem_univ _, not_lt_of_ge (mem_sphere_zero_iff_norm.mp p.1.2).ge⟩, rfl⟩
  rw [heq]
  exact isPathConnected_range hg

/-- The middle-level radius at the upper end of the middle collar. -/
def regular23UpperMiddleRadius (R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁
    (Σ n : ℕ, Fin (c₂ n)) (Σ m : ℕ, Fin (c₃ m))) (m : M_mid) : ℝ :=
  (Wctrl.r (R.hi.botEmb m).1).1

/-- The top-level radius evaluated at the inner edge of the upper collar. -/
def regular23TopSeamRadius (R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁
    (Σ n : ℕ, Fin (c₂ n)) (Σ m : ℕ, Fin (c₃ m))) (m : M₁) : ℝ :=
  (Wctrl.r (R.hi.collarHiHomeo.symm (m, 0)).1.1).1

private theorem upperMiddle_path_to_flowDomain (ctrl : Regular23SlabControl5D Wctrl R)
    (m : M_mid) :
    ∃ v : upperFlowDomain R, ∃ p : Path m v.1,
      ∀ z ∈ Set.range p, |regular23UpperMiddleRadius (Wctrl := Wctrl) R z -
        regular23UpperMiddleRadius (Wctrl := Wctrl) R m| ≤ 2 * (ctrl.K : ℝ) := by
  classical
  by_cases hm : m ∈ upperFlowDomain R
  · refine ⟨⟨m, hm⟩, Path.refl m, ?_⟩
    rintro _ ⟨t, rfl⟩
    simp
  · obtain ⟨j, q, _, hq⟩ := mem_iUnion.mp (not_not.mp hm)
    let ha := R.hi_r₀_pos j
    obtain ⟨p, rfl⟩ := modelAttach3DiskCap_surjective ha q
    obtain ⟨w, hw⟩ := (isPathConnected_eucSphere (by decide : 1 < 2) zero_le_one).nonempty
    let w' : unitSphere 2 := ⟨w, hw⟩
    let f : unitDisk 2 → M_mid := fun d => (R.hi.attach3 j (modelAttach3DiskCap ha (p.1, d))).1
    have hf : Continuous f := continuous_subtype_val.comp
      ((R.hi.attach3 j).continuous.comp ((continuous_modelAttach3DiskCap ha).comp
        (continuous_const.prodMk continuous_id)))
    let v := f (sphereToUnitDisk w')
    have hv : v ∈ upperFlowDomain R := by
      intro hv
      obtain ⟨i, qi, hqi, hei⟩ := mem_iUnion.mp hv
      let qj := modelAttach3DiskCap ha (p.1, sphereToUnitDisk w')
      have hmemj : v ∈ R.hi.C j := (R.hi.attach3 j qj).2
      have hmemi : v ∈ R.hi.C i := hei ▸ (R.hi.attach3 i qi).2
      have hij : i = j := by
        by_contra hne
        exact Set.disjoint_left.mp (R.hi.disjoint_C hne) hmemi hmemj
      subst i
      have hqeq : qi = qj := (R.hi.attach3 j).injective (Subtype.ext hei)
      exact hqi (hqeq ▸ modelAttach3DiskCap_corner ha (p.1, w'))
    let : PathConnectedSpace (unitDisk 2) := isPathConnected_iff_pathConnectedSpace.mp
      ((convex_closedBall (0 : Euc 2) 1).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩)
    let path : Path p.2 (sphereToUnitDisk w') := PathConnectedSpace.somePath _ _
    refine ⟨⟨v, hv⟩, (path.map hf).cast hq.symm rfl, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hcontrol (d : unitDisk 2) : |regular23UpperMiddleRadius (Wctrl := Wctrl) R (f d) -
        (j.1 : ℝ)| ≤ (ctrl.K : ℝ) := by
      let a := modelAttach3DiskCap ha (p.1, d)
      unfold regular23UpperMiddleRadius
      change |(Wctrl.r (R.hi.botEmb (R.hi.attach3 j a).1).1).1 - (j.1 : ℝ)| ≤ _
      rw [R.hi.botEmb_attach3]
      exact ctrl.h3_ctrl j ⟨a.1, a.2.1⟩
    change |regular23UpperMiddleRadius (Wctrl := Wctrl) R (f (path t)) -
      regular23UpperMiddleRadius (Wctrl := Wctrl) R m| ≤ _
    have hm_r := hcontrol p.2
    change |regular23UpperMiddleRadius (Wctrl := Wctrl) R
      (R.hi.attach3 j (modelAttach3DiskCap ha p)).1 - (j.1 : ℝ)| ≤ _ at hm_r
    change (R.hi.attach3 j (modelAttach3DiskCap ha p)).1 = m at hq
    rw [hq] at hm_r
    have ht := hcontrol (path t)
    rw [abs_le] at hm_r ht ⊢
    constructor <;> linarith

/-- Controlled paths on the upper face of the middle collar, with top control
measured at the inner edge of the upper collar. -/
theorem exists_controlled_path_middleLevel_of_regular23_5d
    (ctrl : Regular23SlabControl5D Wctrl R) (C₁ : ℝ) (hC₁ : 0 ≤ C₁)
    (hpaths : HasControlledPaths (regular23TopSeamRadius (Wctrl := Wctrl) R) C₁) :
    HasControlledPaths (regular23UpperMiddleRadius (Wctrl := Wctrl) R)
      (4 * (ctrl.K : ℝ) + C₁ + 2) := by
  let r := regular23UpperMiddleRadius (Wctrl := Wctrl) R
  let top := regular23TopSeamRadius (Wctrl := Wctrl) R
  let K : ℝ := ctrl.K
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hflow (v : upperFlowDomain R) : top (R.hiFlow v).1 = r v.1 :=
    congrArg (fun w : R.C.upper => (Wctrl.r w.1).1) (R.hiFlow_collar v)
  intro x y
  obtain ⟨v, p, hp⟩ := upperMiddle_path_to_flowDomain ctrl x
  obtain ⟨w, q, hq⟩ := upperMiddle_path_to_flowDomain ctrl y
  obtain ⟨η, hη⟩ := hpaths (R.hiFlow v).1 (R.hiFlow w).1
  have hnear₁ : |top (R.hiFlow v).1 - r x| ≤ 2 * K := by
    rw [hflow]
    exact hp _ ⟨1, p.target⟩
  have hnear₂ : |top (R.hiFlow w).1 - r y| ≤ 2 * K := by
    rw [hflow]
    exact hq _ ⟨1, q.target⟩
  let lo := min (r x) (r y)
  let hi := max (r x) (r y)
  have hηbounds (z : M₁) (hz : z ∈ Set.range η) :
      lo - (2 * K + C₁) ≤ top z ∧ top z ≤ hi + (2 * K + C₁) := by
    have h := hη hz
    change _ - C₁ ≤ top z ∧ top z ≤ _ + C₁ at h
    obtain ⟨hx₁, hx₂⟩ := abs_le.mp hnear₁
    obtain ⟨hy₁, hy₂⟩ := abs_le.mp hnear₂
    have hl : lo - 2 * K ≤ min (top (R.hiFlow v).1) (top (R.hiFlow w).1) :=
      le_min (by dsimp [lo]; linarith [min_le_left (r x) (r y)])
        (by dsimp [lo]; linarith [min_le_right (r x) (r y)])
    have hu : max (top (R.hiFlow v).1) (top (R.hiFlow w).1) ≤ hi + 2 * K :=
      max_le (by dsimp [hi]; linarith [le_max_left (r x) (r y)])
        (by dsimp [hi]; linarith [le_max_right (r x) (r y)])
    constructor <;> linarith [h.1, h.2]
  let belt := fun j => Set.range (R.hiBelt3 j)
  let inner := upperBeltInterior R
  have hinner (j : Σ m : ℕ, Fin (c₃ m)) : inner j ⊆ belt j := image_subset_range _ _
  obtain ⟨η', hη', hηavoid⟩ := detour_path_around_locallyFinite_disjoint_closed_sets η belt inner
    R.disjoint_hiBelt3 (fun j => (upperBelt_geometry (R := R) j).1)
    (fun j => (upperBelt_geometry (R := R) j).2.1) hinner
    (fun j => (upperBelt_geometry (R := R) j).2.2) R.locallyFinite_hiBelt3
    (fun j hj => (R.hiFlow v).2 (mem_iUnion.mpr ⟨j, hj⟩))
    (fun j hj => (R.hiFlow w).2 (mem_iUnion.mpr ⟨j, hj⟩))
  have hbelt (j : Σ m : ℕ, Fin (c₃ m)) {z : M₁} (hz : z ∈ belt j) :
      |top z - (j.1 : ℝ)| ≤ K := by
    obtain ⟨a, rfl⟩ := hz
    unfold top regular23TopSeamRadius
    rw [R.hiBelt3_collar]
    exact ctrl.h3_ctrl j ⟨a.1, a.2.1⟩
  let S : Set M₁ := (⋃ j, inner j)ᶜ
  have hη'S (t : unitInterval) : η' t ∈ S := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact Set.disjoint_left.mp (hηavoid j) (mem_range_self t) hj
  let ηS : Path (R.hiFlow v) (R.hiFlow w) :=
    { toFun := fun t => (⟨η' t, hη'S t⟩ : S)
      continuous_toFun := η'.continuous.subtype_mk _
      source' := Subtype.ext η'.source
      target' := Subtype.ext η'.target }
  let mid : Path v.1 w.1 :=
    (ηS.map (continuous_subtype_val.comp R.hiFlow.symm.continuous)).cast
      (congrArg Subtype.val (R.hiFlow.symm_apply_apply v)).symm
      (congrArg Subtype.val (R.hiFlow.symm_apply_apply w)).symm
  refine ⟨(p.trans mid).trans q.symm, ?_⟩
  rw [Path.trans_range, Path.trans_range, Path.symm_range]
  intro z hz
  change lo - (4 * K + C₁ + 2) ≤ r z ∧ r z ≤ hi + (4 * K + C₁ + 2)
  rcases hz with (hz | ⟨t, rfl⟩) | hz
  · obtain ⟨h₁, h₂⟩ := abs_le.mp (hp _ hz)
    dsimp [lo, hi]
    constructor <;> linarith [min_le_left (r x) (r y), le_max_left (r x) (r y)]
  · change lo - _ ≤ r (R.hiFlow.symm (ηS t)).1 ∧ r (R.hiFlow.symm (ηS t)).1 ≤ hi + _
    rw [← hflow (R.hiFlow.symm (ηS t)), R.hiFlow.apply_symm_apply]
    change lo - _ ≤ top (η' t) ∧ top (η' t) ≤ hi + _
    rcases hη' (mem_range_self t) with hz | hz
    · have h := hηbounds _ hz
      constructor <;> linarith [h.1, h.2]
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hz
      obtain ⟨u, hu, hu'⟩ := j.2
      obtain ⟨h₁, h₂⟩ := abs_le.mp (hbelt j.1 hj)
      obtain ⟨h₃, h₄⟩ := abs_le.mp (hbelt j.1 hu)
      have h := hηbounds u hu'
      constructor <;> linarith [h.1, h.2]
  · obtain ⟨h₁, h₂⟩ := abs_le.mp (hq _ hz)
    dsimp [lo, hi]
    constructor <;> linarith [min_le_right (r x) (r y), le_max_right (r x) (r y)]

/-- Measuring the same paths at the lower face adds two middle-collar errors. -/
theorem exists_controlled_path_middleLevel_lowerRadius_of_regular23_5d
    (ctrl : Regular23SlabControl5D Wctrl R) (C₁ : ℝ) (hC₁ : 0 ≤ C₁)
    (hpaths : HasControlledPaths (regular23TopSeamRadius (Wctrl := Wctrl) R) C₁) :
    HasControlledPaths (fun m => (Wctrl.r (R.lo.topEmb m).1).1)
      (6 * (ctrl.K : ℝ) + C₁ + 2) := by
  let low : M_mid → ℝ := fun m => (Wctrl.r (R.lo.topEmb m).1).1
  let up := regular23UpperMiddleRadius (Wctrl := Wctrl) R
  let K : ℝ := ctrl.K
  have hclose (x : M_mid) : |up x - low x| ≤ K := by
    unfold up regular23UpperMiddleRadius
    rw [R.hi_bot_eq x, R.U_bot.uCol_zero_mem_collar x]
    exact ctrl.collarMid_ctrl x 1
  intro x y
  obtain ⟨p, hp⟩ := exists_controlled_path_middleLevel_of_regular23_5d ctrl C₁ hC₁ hpaths x y
  refine ⟨p, fun z hz => ?_⟩
  have h := hp hz
  change min (up x) (up y) - (4 * K + C₁ + 2) ≤ up z ∧ up z ≤ max (up x) (up y) + (4 * K + C₁ + 2) at h
  change min (low x) (low y) - (6 * K + C₁ + 2) ≤ low z ∧ low z ≤ max (low x) (low y) + (6 * K + C₁ + 2)
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp (hclose x)
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp (hclose y)
  obtain ⟨hz₁, hz₂⟩ := abs_le.mp (hclose z)
  have hl : min (low x) (low y) - K ≤ min (up x) (up y) :=
    le_min (by linarith [min_le_left (low x) (low y)])
      (by linarith [min_le_right (low x) (low y)])
  have hu : max (up x) (up y) ≤ max (low x) (low y) + K :=
    max_le (by linarith [le_max_left (low x) (low y)])
      (by linarith [le_max_right (low x) (low y)])
  constructor <;> linarith [h.1, h.2]

end MiddleLevel

#print axioms isPathConnected_sphereS2_prod_sphereS1
#print axioms exists_proper_control_map_cappedCylinder_with_L0_and_shellPath
#print axioms detour_path_around_finset_disjoint_closed_sets
#print axioms exists_controlled_path_middleLevel_of_regular23_5d
#print axioms exists_controlled_path_middleLevel_lowerRadius_of_regular23_5d
#print axioms exists_pathConnected_openSlab_avoiding_shrunk_tubes_4d
#print axioms exists_elemUnitStep_list_of_isElemOrSign
#print axioms ElemUnitStep.mul_toMatrix_apply
#print axioms ElemUnitStep.toMatrix_mul_apply
#print axioms ElemUnitStep.foldl_mul_toMatrix
#print axioms ElemUnitStep.foldr_toMatrix_mul
#print axioms ElemUnitStep.foldr_mulVec
#print axioms BlockElementaryG.exists_elemUnitStep_list
#print axioms BlockElementaryF.exists_zero_elemUnitStep_list
#print axioms BlockElementaryF.exists_step_elemUnitStep_list

end Poincare4DModern.Outer
