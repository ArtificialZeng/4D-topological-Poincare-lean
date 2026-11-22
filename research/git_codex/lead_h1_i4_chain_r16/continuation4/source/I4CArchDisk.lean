import I4CArchPoly

/-!
# Explicit mixed relative 2-disk on `archTail n Φ` (`I4CArchDisk`)

Constructs the continuous relative 2-disk `D : (D², S¹) → (archTail n Φ, ∂⁻_n (archTail n Φ))`
crossing `archUFun = 0` and `archUFun = 1` at `archEPlus, archEMinus`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical

namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private lemma arch_r0_props :
    let r0 : ℝ := Real.sqrt (3 / 4)
    0 < r0 ∧ r0 ^ 2 = 3 / 4 ∧ r0 < 1 ∧ 1 / 2 < r0 := by
  intro r0
  have hpos : 0 < r0 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : r0 ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  exact ⟨hpos, hsq, by nlinarith, by nlinarith⟩

private lemma arch_dq_le_one (z : CXDiskTwo) :
    (1 / 2) * Real.sqrt (3 / 4) * max 0 (-z.val 1) ≤ 1 := by
  have ⟨hpos, _, hlt1, _⟩ := arch_r0_props
  have hz1 : |z.val 1| ≤ 1 := by
    have h := arch_disk2_coord_norm_sq z.val
    have hn : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z.val 0), norm_nonneg z.val]
  have hmax : max 0 (-z.val 1) ≤ 1 := max_le zero_le_one (by linarith [(abs_le.mp hz1).1])
  nlinarith

private lemma arch_seq_nonneg (z : ArchS1) (hz : z.val 1 ≤ 0) (k : ℕ) :
    0 ≤ (1 + 1 / (8 * ((k : ℝ) + 1))) * ((1 / 2) * Real.sqrt (3 / 4) * (-z.val 1)) := by
  have hneg0 : 0 ≤ -z.val 1 := by linarith
  positivity

private lemma arch_seq_le_one (z : ArchS1) (hz : z.val 1 ≤ 0) (k : ℕ) :
    (1 + 1 / (8 * ((k : ℝ) + 1))) * ((1 / 2) * Real.sqrt (3 / 4) * (-z.val 1)) ≤ 1 := by
  have ⟨hpos, _, hlt1, _⟩ := arch_r0_props
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hc : 1 + 1 / (8 * ((k : ℝ) + 1)) ≤ 9 / 8 := by
    have h1 : (8 : ℝ) ≤ 8 * ((k : ℝ) + 1) := by linarith
    have h2 : 1 / (8 * ((k : ℝ) + 1)) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h1
    linarith
  have hneg : -z.val 1 ≤ 1 := by
    have h := arch_disk2_coord_norm_sq z.val
    rw [mem_sphere_zero_iff_norm.mp z.property] at h
    nlinarith [sq_nonneg (z.val 0)]
  have hneg0 : 0 ≤ -z.val 1 := by linarith
  have hc0 : 0 ≤ 1 + 1 / (8 * ((k : ℝ) + 1)) := by positivity
  have h12 : (1 / 2) * Real.sqrt (3 / 4) * (-z.val 1) ≤ 1 / 2 := by nlinarith
  nlinarith

private lemma arch_seq_poly_neg (n : ℕ) (z : ArchS1) (hz : z.val 1 ≤ 0) (k : ℕ) :
    let r0 : ℝ := Real.sqrt (3 / 4)
    let c : ℝ := 1 + 1 / (8 * ((k : ℝ) + 1))
    archPoly n (EuclideanSpace.single (0 : Fin 4) (c * r0 * z.val 0),
      archTOfST n (c * ((1 / 2) * r0 * (-z.val 1)))
        (arch_seq_nonneg z hz k) (arch_seq_le_one z hz k)) < 0 := by
  intro r0 c
  have ⟨_, hsq, _, _⟩ := arch_r0_props
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hc1 : 1 < c := lt_add_of_pos_right 1 (by positivity)
  have hc2 : c ≤ 9 / 8 := by
    have h1 : (8 : ℝ) ≤ 8 * ((k : ℝ) + 1) := by linarith
    have h2 : 1 / (8 * ((k : ℝ) + 1)) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h1
    dsimp [c]; linarith
  have hst := archST_tOfST n (c * ((1 / 2) * r0 * (-z.val 1)))
    (arch_seq_nonneg z hz k) (arch_seq_le_one z hz k)
  have hzsq : (z.val 0) ^ 2 + (z.val 1) ^ 2 = 1 := by
    rw [arch_disk2_coord_norm_sq, mem_sphere_zero_iff_norm.mp z.property]; norm_num
  have hsum : (c * r0 * z.val 0) ^ 2 + 4 * (c * ((1 / 2) * r0 * (-z.val 1))) ^ 2 = c ^ 2 * (3 / 4) := by
    have : (c * r0 * z.val 0) ^ 2 + 4 * (c * (1 / 2 * r0 * -z.val 1)) ^ 2 =
        c ^ 2 * r0 ^ 2 * ((z.val 0) ^ 2 + (z.val 1) ^ 2) := by ring
    rw [this, hsq, hzsq, mul_one]
  unfold archPoly; dsimp only; rw [hst]
  have h0 : (EuclideanSpace.single (0 : Fin 4) (c * r0 * z.val 0)) 0 = c * r0 * z.val 0 := by simp
  have h1 : (EuclideanSpace.single (0 : Fin 4) (c * r0 * z.val 0)) 1 = 0 := by simp
  have h2 : (EuclideanSpace.single (0 : Fin 4) (c * r0 * z.val 0)) 2 = 0 := by simp
  have h3 : (EuclideanSpace.single (0 : Fin 4) (c * r0 * z.val 0)) 3 = 0 := by simp
  rw [h0, h1, h2, h3, hsum]
  have hcsq1 : 1 < c ^ 2 := by nlinarith
  have hcsq2 : c ^ 2 ≤ 81 / 64 := by nlinarith
  nlinarith

private def archDq (n : ℕ) (z : CXDiskTwo) : Euclidean4 × unitInterval :=
  let r0 : ℝ := Real.sqrt (3 / 4)
  (EuclideanSpace.single (0 : Fin 4) (r0 * z.val 0),
    archTOfST n ((1 / 2) * r0 * max 0 (-z.val 1)) (by positivity) (arch_dq_le_one z))

private lemma archDq_ball (n : ℕ) (z : CXDiskTwo) :
    archDq n z ∈ closedBall (0 : Euclidean4) 5 ×ˢ univ := by
  have ⟨hr0_pos, _, hr0_lt_one, _⟩ := arch_r0_props
  refine ⟨?_, trivial⟩; rw [mem_closedBall_zero_iff]
  change ‖EuclideanSpace.single (0 : Fin 4) (Real.sqrt (3 / 4) * z.val 0)‖ ≤ 5
  rw [PiLp.norm_single, Real.norm_eq_abs, abs_mul, abs_of_pos hr0_pos]
  have h0 : |z.val 0| ≤ 1 := by
    have h := arch_disk2_coord_norm_sq z.val
    have hn : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z.val 1), norm_nonneg z.val]
  nlinarith

private lemma archDq_poly_nonneg (n : ℕ) (z : CXDiskTwo) : 0 ≤ archPoly n (archDq n z) := by
  have ⟨_, hr0_sq, _, _⟩ := arch_r0_props
  let r0 : ℝ := Real.sqrt (3 / 4)
  have hst : archST n (archDq n z).2 = (1 / 2) * r0 * max 0 (-z.val 1) := by
    dsimp only [archDq, r0]; exact archST_tOfST n _ _ _
  have h0 : (archDq n z).1 0 = r0 * z.val 0 := by simp [archDq, r0]
  have h1 : (archDq n z).1 1 = 0 := by simp [archDq]
  have h2 : (archDq n z).1 2 = 0 := by simp [archDq]
  have h3 : (archDq n z).1 3 = 0 := by simp [archDq]
  have hle : (z.val 0) ^ 2 + (max 0 (-z.val 1)) ^ 2 ≤ 1 := by
    have h := arch_disk2_coord_norm_sq z.val
    have hn : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
    have hnn : 0 ≤ ‖z.val‖ := norm_nonneg z.val
    rcases le_or_gt 0 (-z.val 1) with hm | hm
    · rw [max_eq_right hm, neg_sq]; nlinarith
    · rw [max_eq_left hm.le]; nlinarith [sq_nonneg (z.val 1)]
  have hsum : (archDq n z).1 0 ^ 2 + 4 * archST n (archDq n z).2 ^ 2 ≤ 3 / 4 := by
    rw [h0, hst]
    have : (r0 * z.val 0) ^ 2 + 4 * (1 / 2 * r0 * max 0 (-z.val 1)) ^ 2 =
        r0 ^ 2 * ((z.val 0) ^ 2 + (max 0 (-z.val 1)) ^ 2) := by ring
    rw [this, hr0_sq]; nlinarith
  unfold archPoly; rw [h1, h2, h3]; nlinarith

private lemma continuous_archDq (n : ℕ) : Continuous (archDq n) := by
  let r0 : ℝ := Real.sqrt (3 / 4)
  refine Continuous.prodMk ?_ ?_
  · have h1 : (fun z : CXDiskTwo => (archDq n z).1) =
        fun z => (r0 * z.val 0) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := by
      ext z i; fin_cases i <;> simp [archDq, r0, EuclideanSpace.single]
    change Continuous (fun z => (archDq n z).1); rw [h1]
    exact (continuous_const.mul ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)).smul continuous_const
  · have hs : Continuous (fun z : CXDiskTwo => (1 / 2 : ℝ) * r0 * max 0 (-z.val 1)) :=
      continuous_const.mul (continuous_const.max
        (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val).neg))
    change Continuous (fun z => (archDq n z).2)
    by_cases ho : n % 2 = 1
    · have h2 : (Subtype.val ∘ fun z : CXDiskTwo => (archDq n z).2) =
          fun z => 1 - (1 / 2 : ℝ) * r0 * max 0 (-z.val 1) :=
        funext fun z => by simp [archDq, archTOfST, ho, r0]
      exact continuous_induced_rng.mpr (h2.symm ▸ continuous_const.sub hs)
    · have h2 : (Subtype.val ∘ fun z : CXDiskTwo => (archDq n z).2) =
          fun z => (1 / 2 : ℝ) * r0 * max 0 (-z.val 1) :=
        funext fun z => by simp [archDq, archTOfST, ho, r0]
      exact continuous_induced_rng.mpr (h2.symm ▸ hs)

private lemma archDq_mem_tail (n : ℕ) {X_init : Set (W U)} (Φ : ProductChartInTail U X_init)
    (z : CXDiskTwo) : Φ.toFun (archDq n z) ∈ archTail n Φ := by
  refine ⟨Φ.subset_tail ⟨archDq n z, archDq_ball n z, rfl⟩, fun ⟨q', hq', heq⟩ => ?_⟩
  have hq5' : q' ∈ closedBall (0 : Euclidean4) 5 ×ˢ univ :=
    ⟨by rw [mem_closedBall_zero_iff]; linarith [archPoly_le_zero_norm_lt_two (le_of_lt hq')], trivial⟩
  have := Φ.injOn hq5' (archDq_ball n z) heq; rw [this] at hq'; exact not_lt_of_ge (archDq_poly_nonneg n z) hq'

private lemma archDq_frontier_of_nonpos (n : ℕ) {X_init : Set (W U)} (Φ : ProductChartInTail U X_init)
    (z : ArchS1) (hz : z.val 1 ≤ 0) :
    Φ.toFun (archDq n ⟨z.val, sphere_subset_closedBall z.property⟩) ∈ frontier (archTail n Φ) := by
  let r0 : ℝ := Real.sqrt (3 / 4)
  have ⟨hr0_pos, _, hr0_lt_one, _⟩ := arch_r0_props
  let zD : CXDiskTwo := ⟨z.val, sphere_subset_closedBall z.property⟩
  refine ⟨subset_closure (archDq_mem_tail n Φ zD), fun hi => ?_⟩
  let seq : ℕ → Euclidean4 × unitInterval := fun k =>
    let c : ℝ := 1 + 1 / (8 * ((k : ℝ) + 1))
    (EuclideanSpace.single (0 : Fin 4) (c * r0 * z.val 0),
      archTOfST n (c * ((1 / 2) * r0 * (-z.val 1))) (arch_seq_nonneg z hz k) (arch_seq_le_one z hz k))
  have hc_tend : Filter.Tendsto (fun k : ℕ => 1 + 1 / (8 * ((k : ℝ) + 1))) Filter.atTop (𝓝 1) := by
    have h1 : Filter.Tendsto (fun k : ℕ => (8 : ℝ) * ((k : ℝ) + 1)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add (h1.inv_tendsto_atTop.congr fun k => by simp)
  have hseq_tend : Filter.Tendsto seq Filter.atTop (𝓝 (archDq n zD)) := by
    refine Filter.Tendsto.prodMk_nhds ?_ ?_
    · have h1 : (fun k : ℕ => (seq k).1) = fun k : ℕ =>
          ((1 + 1 / (8 * ((k : ℝ) + 1))) * r0 * z.val 0) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := by
        ext k i; fin_cases i <;> simp [seq, EuclideanSpace.single]
      have h2 : (archDq n zD).1 = (1 * r0 * z.val 0) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := by
        ext i; fin_cases i <;> simp [archDq, zD, r0, EuclideanSpace.single]
      have hgoal : Filter.Tendsto (fun k : ℕ => (seq k).1) Filter.atTop (𝓝 (archDq n zD).1) := by
        rw [h1, h2]; exact ((hc_tend.mul_const r0).mul_const (z.val 0)).smul_const _
      exact hgoal
    · change Filter.Tendsto (fun k : ℕ => (seq k).2) _ _; rw [tendsto_subtype_rng]
      have hm : max 0 (-z.val 1) = -z.val 1 := max_eq_right (by linarith)
      by_cases ho : n % 2 = 1
      · have hf1 : (fun k : ℕ => ((seq k).2 : ℝ)) = fun k : ℕ =>
            1 - (1 + 1 / (8 * ((k : ℝ) + 1))) * ((1 / 2) * r0 * -z.val 1) :=
          funext fun k => by simp [seq, archTOfST, ho]
        have hf2 : ((archDq n zD).2 : ℝ) = 1 - 1 * ((1 / 2) * r0 * -z.val 1) := by
          simp [archDq, archTOfST, ho, zD, hm, r0]
        have hgoal : Filter.Tendsto (fun k : ℕ => ((seq k).2 : ℝ)) Filter.atTop (𝓝 ((archDq n zD).2 : ℝ)) := by
          rw [hf1, hf2]; exact tendsto_const_nhds.sub (hc_tend.mul_const _)
        exact hgoal
      · have hf1 : (fun k : ℕ => ((seq k).2 : ℝ)) = fun k : ℕ =>
            (1 + 1 / (8 * ((k : ℝ) + 1))) * ((1 / 2) * r0 * -z.val 1) :=
          funext fun k => by simp [seq, archTOfST, ho]
        have hf2 : ((archDq n zD).2 : ℝ) = 1 * ((1 / 2) * r0 * -z.val 1) := by
          simp [archDq, archTOfST, ho, zD, hm, r0]
        have hgoal : Filter.Tendsto (fun k : ℕ => ((seq k).2 : ℝ)) Filter.atTop (𝓝 ((archDq n zD).2 : ℝ)) := by
          rw [hf1, hf2]; exact hc_tend.mul_const _
        exact hgoal
  have hcont_at : ContinuousAt Φ.toFun (archDq n zD) :=
    (Φ.continuous_toFun.mono (prod_mono ball_subset_closedBall Subset.rfl)).continuousAt
      ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨by
        rw [mem_ball_zero_iff]; change ‖EuclideanSpace.single (0 : Fin 4) (r0 * z.val 0)‖ < 5
        rw [PiLp.norm_single, Real.norm_eq_abs, abs_mul, abs_of_pos hr0_pos]
        have h0 : |z.val 0| ≤ 1 := by
          have h := arch_disk2_coord_norm_sq z.val; rw [mem_sphere_zero_iff_norm.mp z.property] at h
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z.val 1)]
        nlinarith, trivial⟩)
  obtain ⟨k, hk⟩ := (hcont_at.tendsto.comp hseq_tend).eventually (isOpen_interior.mem_nhds hi) |>.exists
  exact (interior_subset hk).2 ⟨seq k, arch_seq_poly_neg n z hz k, rfl⟩

private lemma archDq_ePlus (n : ℕ) {X_init : Set (W U)} (Φ : ProductChartInTail U X_init) :
    archUFun Φ (Φ.toFun (archDq n ⟨archEPlus.val, sphere_subset_closedBall archEPlus.property⟩)) = 0 := by
  let r0 : ℝ := Real.sqrt (3 / 4)
  have ⟨hr0_pos, _, hr0_lt_one, hr0_gt_half⟩ := arch_r0_props
  let zP : CXDiskTwo := ⟨archEPlus.val, sphere_subset_closedBall archEPlus.property⟩
  have hq4 : archDq n zP ∈ closedBall (0 : Euclidean4) 4 ×ˢ univ := by
    refine ⟨?_, trivial⟩; rw [mem_closedBall_zero_iff]
    change ‖EuclideanSpace.single (0 : Fin 4) (r0 * Real.cos 0)‖ ≤ 4
    rw [Real.cos_zero, mul_one, PiLp.norm_single, Real.norm_of_nonneg hr0_pos.le]; linarith
  unfold archUFun; rw [ite_eq_left ⟨archDq n zP, hq4, rfl⟩, Φ.left_inv _ (archDq_ball n zP)]
  have hp0 : (archDq n zP).1 0 = r0 := by change (EuclideanSpace.single (0 : Fin 4) (r0 * Real.cos 0)) 0 = r0; simp
  have hpn : ‖(archDq n zP).1‖ = r0 := by
    change ‖EuclideanSpace.single (0 : Fin 4) (r0 * Real.cos 0)‖ = r0
    rw [Real.cos_zero, mul_one, PiLp.norm_single, Real.norm_of_nonneg hr0_pos.le]
  have hle0 : max (‖(archDq n zP).1‖ - 2) (1 / 2 - (archDq n zP).1 0) ≤ 0 := by
    rw [hp0, hpn]; exact max_le (by linarith) (by linarith)
  unfold archURaw; rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]

private lemma archDq_eMinus (n : ℕ) {X_init : Set (W U)} (Φ : ProductChartInTail U X_init) :
    archUFun Φ (Φ.toFun (archDq n ⟨archEMinus.val, sphere_subset_closedBall archEMinus.property⟩)) = 1 := by
  let r0 : ℝ := Real.sqrt (3 / 4)
  have ⟨hr0_pos, _, hr0_lt_one, hr0_gt_half⟩ := arch_r0_props
  let zM : CXDiskTwo := ⟨archEMinus.val, sphere_subset_closedBall archEMinus.property⟩
  have hq4 : archDq n zM ∈ closedBall (0 : Euclidean4) 4 ×ˢ univ := by
    refine ⟨?_, trivial⟩; rw [mem_closedBall_zero_iff]
    change ‖EuclideanSpace.single (0 : Fin 4) (r0 * Real.cos Real.pi)‖ ≤ 4
    rw [Real.cos_pi, mul_neg_one, PiLp.norm_single, norm_neg, Real.norm_of_nonneg hr0_pos.le]; linarith
  unfold archUFun; rw [ite_eq_left ⟨archDq n zM, hq4, rfl⟩, Φ.left_inv _ (archDq_ball n zM)]
  have hp0 : (archDq n zM).1 0 = -r0 := by change (EuclideanSpace.single (0 : Fin 4) (r0 * Real.cos Real.pi)) 0 = -r0; simp
  have hge1 : 1 ≤ max (‖(archDq n zM).1‖ - 2) (1 / 2 - (archDq n zM).1 0) := by
    rw [hp0]; exact le_trans (by linarith) (le_max_right _ _)
  unfold archURaw; rw [min_eq_left hge1, max_eq_right zero_le_one]

/-- Explicit mixed relative 2-disk `(D², S¹) → (archTail n Φ, ∂⁻_n (archTail n Φ))`. -/
theorem archTail_exists_mixed_disk (n : ℕ) {X_init : Set (W U)} (Φ : ProductChartInTail U X_init) :
    ∃ (D : C(CXDiskTwo, archTail n Φ)) (hD_maps : MapsTo D cxDiskTwoBoundary (minusBoundary n (archTail n Φ))),
      (D ⟨archEPlus.val, sphere_subset_closedBall archEPlus.property⟩).val ∈ {w | archUFun Φ w = 0} ∧
      (D ⟨archEMinus.val, sphere_subset_closedBall archEMinus.property⟩).val ∈ {w | archUFun Φ w = 1} ∧
      (∀ z : ArchS1, 0 ≤ z.val 1 →
        (D ⟨z.val, sphere_subset_closedBall z.property⟩).val ∈ archTail n Φ ∩ sideSet U (minusSide n)) ∧
      (∀ z : ArchS1, z.val 1 ≤ 0 →
        (D ⟨z.val, sphere_subset_closedBall z.property⟩).val ∈ frontier (archTail n Φ)) := by
  let D : C(CXDiskTwo, archTail n Φ) :=
    ⟨fun z => ⟨Φ.toFun (archDq n z), archDq_mem_tail n Φ z⟩,
      (Φ.continuous_toFun.comp_continuous (continuous_archDq n) (archDq_ball n)).subtype_mk _⟩
  have hD_up : ∀ z : ArchS1, 0 ≤ z.val 1 →
      (D ⟨z.val, sphere_subset_closedBall z.property⟩).val ∈ archTail n Φ ∩ sideSet U (minusSide n) := by
    intro z hz; refine ⟨(D _).property, ?_⟩
    have hm : max 0 (-z.val 1) = 0 := max_eq_left (by linarith)
    have hq5 := (archDq_ball n ⟨z.val, sphere_subset_closedBall z.property⟩).1
    change Φ.toFun (archDq n ⟨z.val, sphere_subset_closedBall z.property⟩) ∈ sideSet U (minusSide n)
    by_cases ho : n % 2 = 1
    · have ht1 : (archDq n ⟨z.val, sphere_subset_closedBall z.property⟩).2 = 1 :=
        Subtype.ext (by simp [archDq, archTOfST, ho, hm])
      rw [← Prod.eta (archDq n _), ht1]; simpa [minusSide, ho] using Φ.top_maps _ hq5
    · have ht0 : (archDq n ⟨z.val, sphere_subset_closedBall z.property⟩).2 = 0 :=
        Subtype.ext (by simp [archDq, archTOfST, ho, hm])
      rw [← Prod.eta (archDq n _), ht0]; simpa [minusSide, ho] using Φ.bottom_maps _ hq5
  have hD_down : ∀ z : ArchS1, z.val 1 ≤ 0 →
      (D ⟨z.val, sphere_subset_closedBall z.property⟩).val ∈ frontier (archTail n Φ) :=
    fun z hz => archDq_frontier_of_nonpos n Φ z hz
  have hD_maps : MapsTo D cxDiskTwoBoundary (minusBoundary n (archTail n Φ)) := fun z hz =>
    (le_total 0 ((⟨z.val, hz⟩ : ArchS1).val 1)).elim (fun h => Or.inr (hD_up ⟨z.val, hz⟩ h)) (fun h => Or.inl (hD_down ⟨z.val, hz⟩ h))
  exact ⟨D, hD_maps, archDq_ePlus n Φ, archDq_eMinus n Φ, hD_up, hD_down⟩

end Poincare4D.H1.Handle.I4C
