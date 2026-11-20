import I4CWitnessGeom
import I4CAdjudicateCX

/-!
# Witness obstruction class & compiled refutations of `i4GeometryWR21 R` and paired run (`I4CWitness`)

Proves unconditionally:
- `witnessTail_clopenObstruction_ne_zero`: explicit annulus `S¹ × I → witnessTail Φ` plus
  `witnessRetMap Φ` yield a nonzero class under `clopenObstructionMap` on `witnessC0 Φ`.
- `not_i4GeometryWR21_of_witness`: T1 compiled refutation of frozen `i4GeometryWR21 R` from the
  explicit named geometric regularity & Inv1–3 input `WitnessRegularityAndInv3 R`.
- `not_cxConnectingDiskImageLeaf_of_witness` & `not_cxDiskGenerationLeaf_of_witness`: T2 compiled
  refutations of the paired run's `ConnectingDiskImageLeaf` and `DiskGenerationLeaf`.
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

/-- UNCONDITIONAL: `witnessTail Φ` carries a nonzero `clopenObstructionMap` class on `witnessC0 Φ`. -/
theorem witnessTail_clopenObstruction_ne_zero (R : OriginalRealization U) {n : ℕ}
    {X_init : Set (W U)} (hX : IsClosed X_init) (Φ : ProductChartInTail U X_init) :
    ∃ x : integralRelativeHomology 2 (minusBoundary n (witnessTail Φ)),
      clopenObstructionMap (clopen_in_minusBoundary (n := n) R (isClosed_witnessTail hX Φ)
        (witnessC0_props hX Φ).1 (witnessC0_props hX Φ).2.1 (witnessC0_props hX Φ).2.2) x ≠ 0 := by
  let S1 := sphere (0 : Disk 2) 1
  let tFun : unitInterval → unitInterval := fun τ =>
    if n % 2 = 1 then ⟨5 / 8 + (3 / 8 : ℝ) * (τ : ℝ), by linarith [τ.2.1, τ.2.2], by linarith [τ.2.1, τ.2.2]⟩
    else ⟨3 / 8 - (3 / 8 : ℝ) * (τ : ℝ), by linarith [τ.2.1, τ.2.2], by linarith [τ.2.1, τ.2.2]⟩
  have ht_cont : Continuous tFun := by
    by_cases ho : n % 2 = 1
    · simp only [tFun, ho, ite_true]
      exact (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
    · simp only [tFun, ho, ite_false]
      exact (continuous_const.sub (continuous_const.mul continuous_subtype_val)).subtype_mk _
  have ht_dist : ∀ τ : unitInterval, (1 / 8 : ℝ) ≤ |((tFun τ : unitInterval) : ℝ) - 1 / 2| := fun τ => by
    by_cases ho : n % 2 = 1
    · simp only [tFun, ho, ite_true]; rw [abs_of_nonneg (by linarith [τ.2.1])]; linarith [τ.2.1]
    · simp only [tFun, ho, ite_false]; rw [abs_of_nonpos (by linarith [τ.2.1])]; linarith [τ.2.1]
  have hann_mem : ∀ q : S1 × unitInterval, Φ.toFun (meridian4 q.1, tFun q.2) ∈ witnessTail Φ := by
    rintro ⟨s, τ⟩
    have hm := meridian4_props s
    have hq5 : (meridian4 s, tFun τ) ∈ closedBall (0 : Euclidean4) 5 ×ˢ univ :=
      ⟨by rw [mem_closedBall_zero_iff]; linarith [hm.2.1], trivial⟩
    refine ⟨Φ.subset_tail ⟨_, hq5, rfl⟩, ?_⟩
    rintro (⟨q', hq', heq⟩ | ⟨q', hq', heq⟩)
    · have hqeq := Φ.injOn ⟨ball_subset_closedBall (witnessD1Cl_sub_ball5 (witnessD1_subset_witnessD1Cl hq')).1, trivial⟩ hq5 heq
      rw [hqeq] at hq'; have : witnessPhi1 (meridian4 s) < 1 := hq'; linarith [hm.2.2.1]
    · have hqeq := Φ.injOn ⟨ball_subset_closedBall (witnessN2Cl_sub_ball5 (witnessN2_subset_witnessN2Cl hq')).1, trivial⟩ hq5 heq
      rw [hqeq] at hq'; have hpsi : witnessPsi2 (meridian4 s, tFun τ) < 1 / 4 := hq'.2
      have htd := ht_dist τ
      have htsq : (1 / 8 : ℝ) ^ 2 ≤ ((tFun τ : ℝ) - 1 / 2) ^ 2 := by
        rw [← sq_abs ((tFun τ : ℝ) - 1 / 2)]; nlinarith
      unfold witnessPsi2 at hpsi
      linarith [sq_nonneg (meridian4 s 1), sq_nonneg (meridian4 s 2), sq_nonneg (witnessPhi1 (meridian4 s) - 4)]
  let ann : C(S1 × unitInterval, witnessTail Φ) :=
    ⟨fun q => ⟨Φ.toFun (meridian4 q.1, tFun q.2), hann_mem q⟩,
      (Φ.continuous_toFun.comp_continuous (continuous_meridian4.comp continuous_fst |>.prodMk
        (ht_cont.comp continuous_snd)) (fun q => ⟨by
          dsimp only [Function.comp_apply]; rw [mem_closedBall_zero_iff]
          linarith [(meridian4_props q.1).2.1], trivial⟩)).subtype_mk _⟩
  have h0C : ∀ s : S1, (ann (s, 0)).val ∈ witnessC0 Φ := by
    intro s
    have hm := meridian4_props s
    have hq0_not : (ann (s, 0)).val ∉ Φ.toFun '' witnessN2 := fun h => (ann (s, 0)).property.2 (Or.inr h)
    refine ⟨?_, by rw [(isOpen_image_witnessN2 Φ).interior_eq]; exact hq0_not⟩
    let seq : ℕ → Euclidean4 × unitInterval := fun k =>
      (meridian4 s, if n % 2 = 1 then
        ⟨5 / 8 - 1 / (16 * (k + 1 : ℝ)), by
          have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
          have : 1 / (16 * (k + 1 : ℝ)) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith, by
          have : (0 : ℝ) < 1 / (16 * (k + 1 : ℝ)) := by positivity
          linarith⟩
      else ⟨3 / 8 + 1 / (16 * (k + 1 : ℝ)), by positivity, by
          have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
          have : 1 / (16 * (k + 1 : ℝ)) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith⟩)
    have hseq_mem : ∀ k, Φ.toFun (seq k) ∈ Φ.toFun '' witnessN2 := by
      intro k; refine ⟨seq k, ⟨hm.1, ?_⟩, rfl⟩
      unfold witnessPsi2
      have hm1 : meridian4 s 1 = 0 := by simp [meridian4]
      have hm2 : meridian4 s 2 = 0 := by simp [meridian4]
      set ε : ℝ := 1 / (16 * (k + 1 : ℝ))
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      have hε_pos : 0 < ε := by positivity
      have hε_le : ε ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      have hsq : (1 / 8 - ε) ^ 2 < (1 / 8 : ℝ) ^ 2 := by nlinarith
      by_cases ho : n % 2 = 1
      · have hval : ((seq k).2 : ℝ) - 1 / 2 = 1 / 8 - ε := by simp [seq, ho, ε]; ring
        simp only [seq, hm1, hm2, hm.2.2.1]; rw [show ((seq k).2 : ℝ) - 1 / 2 = 1 / 8 - ε from hval]; linarith
      · have hval : ((seq k).2 : ℝ) - 1 / 2 = -(1 / 8 - ε) := by simp [seq, ho, ε]; ring
        simp only [seq, hm1, hm2, hm.2.2.1]; rw [show ((seq k).2 : ℝ) - 1 / 2 = -(1 / 8 - ε) from hval, neg_sq]; linarith
    have ht_tend : Filter.Tendsto (fun k => (seq k).2) Filter.atTop (𝓝 (tFun 0)) := by
      rw [tendsto_subtype_rng]
      have hzero : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (16 * (k + 1 : ℝ))) Filter.atTop (𝓝 0) := by
        have h1 : Filter.Tendsto (fun k : ℕ => (16 : ℝ) * ((k : ℝ) + 1)) Filter.atTop Filter.atTop :=
          Filter.Tendsto.const_mul_atTop (by norm_num)
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h2 := h1.inv_tendsto_atTop
        refine h2.congr fun k => by simp [one_div]
      by_cases ho : n % 2 = 1
      · simpa [seq, tFun, ho] using tendsto_const_nhds.sub hzero
      · simpa [seq, tFun, ho] using tendsto_const_nhds.add hzero
    have hq_tend : Filter.Tendsto seq Filter.atTop (𝓝 (meridian4 s, tFun 0)) :=
      tendsto_const_nhds.prodMk_nhds ht_tend
    have hcont_at : ContinuousAt Φ.toFun (meridian4 s, tFun 0) :=
      (Φ.continuous_toFun.mono (Set.prod_mono ball_subset_closedBall Subset.rfl)).continuousAt
        ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨by rw [mem_ball_zero_iff]; linarith [hm.2.1], trivial⟩)
    exact mem_closure_of_tendsto (hcont_at.tendsto.comp hq_tend) (Filter.Eventually.of_forall hseq_mem)
  have h1S : ∀ s : S1, (ann (s, 1)).val ∈ sideSet U (minusSide n) := by
    intro s
    have hm5 : meridian4 s ∈ closedBall (0 : Euclidean4) 5 := by
      rw [mem_closedBall_zero_iff]; linarith [(meridian4_props s).2.1]
    by_cases ho : n % 2 = 1
    · have ht1 : tFun 1 = 1 := Subtype.ext (by simp [tFun, ho]; norm_num)
      simpa [ann, minusSide, ho, ht1] using Φ.top_maps (meridian4 s) hm5
    · have ht0 : tFun 1 = 0 := Subtype.ext (by simp [tFun, ho])
      simpa [ann, minusSide, ho, ht0] using Φ.bottom_maps (meridian4 s) hm5
  apply clopenObstructionMap_ne_zero_of_annulus_retract
    (clopen_in_minusBoundary (n := n) R (isClosed_witnessTail hX Φ)
      (witnessC0_props hX Φ).1 (witnessC0_props hX Φ).2.1 (witnessC0_props hX Φ).2.2)
    ann (fun s => Or.inl ((witnessC0_props hX Φ).1 (h0C s))) (fun s => h0C s)
    (fun s => Or.inr ⟨(ann (s, 1)).property, h1S s⟩)
    (fun s hc => (sideSet_disjoint_interiorStratum (minusSide n)).le_bot
      ⟨h1S s, (witnessC0_props hX Φ).2.2 hc⟩)
    (witnessRetMap Φ)
  intro s
  apply Subtype.ext
  have hm := meridian4_props s
  have hq4 : (meridian4 s, tFun 0) ∈ closedBall (0 : Euclidean4) 4 ×ˢ univ :=
    ⟨by rw [mem_closedBall_zero_iff]; linarith [hm.2.1], trivial⟩
  have hq5 : (meridian4 s, tFun 0) ∈ closedBall (0 : Euclidean4) 5 ×ˢ univ :=
    ⟨by rw [mem_closedBall_zero_iff]; linarith [hm.2.1], trivial⟩
  change (if (Φ.toFun (meridian4 s, tFun 0)) ∈ Φ.toFun '' (closedBall 0 4 ×ˢ univ)
    then witnessRetVec (Φ.inv (Φ.toFun (meridian4 s, tFun 0))).1 else witnessE0) = s.val
  rw [ite_eq_left ⟨_, hq4, rfl⟩, Φ.left_inv _ hq5, hm.2.2.2]

/-- Explicit named geometric regularity & Inv1–3 fact for the carved polynomial witness `witnessTail`. -/
def WitnessRegularityAndInv3 (R : OriginalRealization U) : Prop :=
  ∀ d : ℕ, ∃ (m n h : ℕ) (X_init : Set (W U)) (Φ : ProductChartInTail U X_init),
    0 < n ∧ IsClosed X_init ∧
    X_init ⊆ {x | R.inputs.level (m + d) < R.function x} ∧
    {x | R.inputs.level h ≤ R.function x} ⊆ X_init ∧
    Nonempty (NeatFrontier U (witnessTail Φ)) ∧
    InvUpTo 3 n (witnessTail Φ) ∧
    ComponentsMeetFrontier U (minusSide n) (witnessTail Φ)

/-- T1 COMPILED REFUTATION: frozen `i4GeometryWR21 R` is FALSE whenever `WitnessRegularityAndInv3 R` holds. -/
theorem not_i4GeometryWR21_of_witness (R : OriginalRealization U)
    (hw : WitnessRegularityAndInv3 R) : ¬ i4GeometryWR21 R := by
  rintro ⟨d, hd⟩
  obtain ⟨m, n, h, X_init, Φ, hn, hX, hab, hdeep, ⟨Nbad⟩, hInv3, hQ4⟩ := hw d
  obtain ⟨h', -, hdeep'⟩ := exists_deep_witnessTail R hdeep Φ
  obtain ⟨b, hb, hprog⟩ := hd m n hn (witnessTail Φ) Nbad (isClosed_witnessTail hX Φ)
    hInv3 hQ4 (witnessTail_subset_above R hab Φ) h' hdeep'
  have hmono : StrictMono R.inputs.level :=
    strictMono_nat_of_lt_succ (fun j => (R.inputs.lower j).trans (R.inputs.upper j))
  have hdeepb : {x | R.inputs.level b ≤ R.function x} ⊆ witnessTail Φ :=
    fun x hx => hdeep' (le_trans (hmono.monotone hb) hx)
  exact not_seqProg_i4Allowed_of_clopen_obstruction R hn Nbad hdeepb
    (witnessC0_props hX Φ).1 (witnessC0_props hX Φ).2.1 (witnessC0_props hX Φ).2.2
    (witnessTail_clopenObstruction_ne_zero R hX Φ) hprog

/-- T2 COMPILED REFUTATION: paired run's `ConnectingDiskImageLeaf R` is FALSE on the same witness. -/
theorem not_cxConnectingDiskImageLeaf_of_witness (R : OriginalRealization U)
    (hw : WitnessRegularityAndInv3 R) : ¬ CXConnectingDiskImageLeaf R := by
  intro hconn
  obtain ⟨m, n, h, X_init, Φ, hn, hX, hab, hdeep, ⟨Nbad⟩, hInv3, hQ4⟩ := hw 0
  obtain ⟨h', -, hdeep'⟩ := exists_deep_witnessTail R hdeep Φ
  obtain ⟨a, ha_ker, hno⟩ := not_cxConnectingDiskImage_of_clopen_obstruction
    (clopen_in_minusBoundary (n := n) R (isClosed_witnessTail hX Φ)
      (witnessC0_props hX Φ).1 (witnessC0_props hX Φ).2.1 (witnessC0_props hX Φ).2.2)
    (witnessTail_clopenObstruction_ne_zero R hX Φ)
  exact hno (hconn 0 m n h' (witnessTail Φ) Nbad
    ⟨hn, isClosed_witnessTail hX Φ, hInv3, hQ4, witnessTail_subset_above R hab Φ, hdeep'⟩ a ha_ker)

/-- T2 COMPILED REFUTATION: paired run's `DiskGenerationLeaf R` is FALSE on the same witness. -/
theorem not_cxDiskGenerationLeaf_of_witness (R : OriginalRealization U)
    (hw : WitnessRegularityAndInv3 R) : ¬ CXDiskGenerationLeaf R := by
  intro hgen
  obtain ⟨m, n, h, X_init, Φ, hn, hX, hab, hdeep, ⟨Nbad⟩, hInv3, hQ4⟩ := hw 0
  obtain ⟨h', -, hdeep'⟩ := exists_deep_witnessTail R hdeep Φ
  exact not_cxDiskGeneration_of_clopen_obstruction
    (clopen_in_minusBoundary (n := n) R (isClosed_witnessTail hX Φ)
      (witnessC0_props hX Φ).1 (witnessC0_props hX Φ).2.1 (witnessC0_props hX Φ).2.2)
    (witnessTail_clopenObstruction_ne_zero R hX Φ)
    (hgen 0 m n h' (witnessTail Φ) Nbad
      ⟨hn, isClosed_witnessTail hX Φ, hInv3, hQ4, witnessTail_subset_above R hab Φ, hdeep'⟩)

end Poincare4D.H1.Handle.I4C
