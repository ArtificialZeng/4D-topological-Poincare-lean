import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.HandleExcisionAndMorseSmaleUnconditional5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Recover geometric core attachment from the wall-trapped Milnor
critical-level construction. The homology proof in the imported module
constructed intermediate deformation retractions but discarded them in
its conclusion. Keep the geometric retraction onto the union of the
lower sublevel and the actual embedded cores, with the exact attaching
height on each core. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.Algebra Poincare4DModern.DiffTop
open scoped Manifold ContDiff

private abbrev Euc (n : ℕ) := Poincare4DModern.DiffTop.Euc n

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

private lemma not_isCriticalPt_of_mem_morse_chart_ne
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {k : ℕ} {p : CappedInterior U} {φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5)}
    (hp_src : p ∈ φ.source) (hφp : φ p = 0)
    (_hφ_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source)
    (hφs_sm : ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target)
    (hquad : ∀ y ∈ φ.target, S.F_self (φ.symm y).1 = S.F_self p.1 + morseQuad k 5 y)
    {w : CappedInterior U} (hw : w ∈ φ.source) (hne : w ≠ p) :
    ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w := by
  intro hcrit
  have hφw_ne : φ w ≠ 0 := fun h0 => hne (by
    have h1 := φ.left_inv hw; rw [h0, ← hφp, φ.left_inv hp_src] at h1; exact h1.symm)
  have hfd_zero : fderiv ℝ ((S.F_self ∘ Subtype.val) ∘ φ.symm) (φ w) = 0 := by
    have h1 := (S.F_self_smooth_int (φ.symm (φ w))).mdifferentiableAt (by simp)
    have h2 := (hφs_sm.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hw))).mdifferentiableAt (by simp)
    have hd : MDifferentiableAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ((S.F_self ∘ Subtype.val) ∘ φ.symm) (φ w) :=
      h1.comp (φ w) h2
    have hmfd : mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ((S.F_self ∘ Subtype.val) ∘ φ.symm) (φ w) = 0 := by
      rw [mfderiv_comp (φ w) h1 h2]
      have hcrit_mf : mfderiv (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) (S.F_self ∘ Subtype.val) (φ.symm (φ w)) = 0 := by
        rw [φ.left_inv hw]; exact hcrit
      rw [hcrit_mf, ContinuousLinearMap.zero_comp]
    rw [mfderiv] at hmfd
    simp only [hd, ↓reduceIte, writtenInExtChartAt, extChartAt_self_apply, modelWithCornersSelf_coe,
      Set.range_id, fderivWithin_univ] at hmfd
    ext v
    have hv := congrArg (fun L => (tangentSpaceCastModel 𝓘(ℝ, ℝ) (((S.F_self ∘ Subtype.val) ∘ φ.symm) (φ w)))
      (L ((tangentSpaceCastModel (𝓘(ℝ, Euc 5)) (φ w)).symm v))) hmfd
    simpa [Function.comp_def] using hv
  have hev : ((S.F_self ∘ Subtype.val) ∘ φ.symm) =ᶠ[𝓝 (φ w)] fun z => S.F_self p.1 + morseQuad k 5 z := by
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hw)] with z hz; exact hquad z hz
  rw [hev.fderiv_eq] at hfd_zero
  have hq_diff : DifferentiableAt ℝ (morseQuad k 5) (φ w) := by
    have hEq : morseQuad k 5 = fun z => posNormSq k 5 z - negNormSq k 5 z := funext (morseQuad_eq_pos_sub_neg k 5)
    rw [hEq]
    exact ((hasFDerivAt_posNormSq k 5 (φ w)).sub (hasFDerivAt_negNormSq k 5 (φ w))).differentiableAt
  rw [(hq_diff.hasFDerivAt.const_add (S.F_self p.1)).fderiv] at hfd_zero
  have hval := congrArg (fun L : Euc 5 →L[ℝ] ℝ => L (morseGradVec k 5 (φ w))) hfd_zero
  rw [fderiv_morseQuad_morseGradVec, zero_apply] at hval
  have hpos : 0 < 2 * ‖φ w‖ ^ 2 := by have := norm_pos_iff.mpr hφw_ne; positivity
  linarith

/-- Continuity of finite closed-cover piecewise maps on any topological space. -/
private lemma continuous_of_fin_closed_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {N : ℕ} {C : Fin N → Set X}
    (hclosed : ∀ i, IsClosed (C i))
    (hcov : (⋃ i : Fin N, C i) = Set.univ)
    (hcont : ∀ i, ContinuousOn f (C i)) :
    Continuous f := by
  rw [← continuousOn_univ, ← hcov]
  have haux : ∀ (s : Finset (Fin N)), ContinuousOn f (⋃ i ∈ s, C i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hEq : (⋃ i ∈ insert a s, C i) = C a ∪ (⋃ i ∈ s, C i) := by
        ext x; simp
      rw [hEq]
      exact ContinuousOn.union_of_isClosed (hcont a) ih (hclosed a)
        (isClosed_biUnion_finset fun i _ => hclosed i)
  have huniv : (⋃ i : Fin N, C i) = (⋃ i ∈ (Finset.univ : Finset (Fin N)), C i) := by
    ext x; simp
  rw [huniv]
  exact haux Finset.univ

set_option maxHeartbeats 1600000 in
/-- The actual embedded core disks at a critical level, and a continuous
retraction to their union with the lower sublevel; the height formula
identifies the entire attaching boundary of each disk. -/
theorem exists_w2_singleLevel_core_attachment
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {n R : ℕ} (heven : Even (n + R))
    (k : Fin 6) {v a b : ℝ}
    (hv_band : v ∈ Set.Ioo ((k.1 : ℝ) - 1 / 4) ((k.1 : ℝ) + 1 / 4))
    (ha : -(1 / 2 : ℝ) < a) (hav : a < v) (hvb : v < b) (hb : b < 11 / 2)
    (hsingle : ∀ p : CappedInterior U,
      IsCriticalPt 5 (S.F_self ∘ Subtype.val) p → p.1 ∈ slabWindow S n R →
      a ≤ S.F_self p.1 → S.F_self p.1 ≤ b → S.F_self p.1 = v) :
    let Crit : Set (CappedInterior U) :=
      {p | IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧ p.1 ∈ slabWindow S n R ∧
        a ≤ S.F_self p.1 ∧ S.F_self p.1 ≤ b}
    let X_hi : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ b}
    Crit.Nonempty →
    ∃ (N : ℕ) (ε : ℝ) (e : Fin N → DiffTop.unitDisk k.1 × DiffTop.unitDisk (5 - k.1) → CappedInterior U),
      0 < ε ∧ a < v - ε ∧ v + ε < b ∧
      (∀ i, Topology.IsEmbedding (e i)) ∧
      (Pairwise fun i j => Disjoint (Set.range (e i)) (Set.range (e j))) ∧
      (∀ i p, (e i p).1 ∈ slabWindow S n R) ∧
      (Set.range (fun i => e i (⟨0, Metric.mem_closedBall_self zero_le_one⟩,
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩)) = Crit) ∧
      (∀ i (u : DiffTop.unitDisk k.1),
        S.F_self (e i (u, ⟨0, Metric.mem_closedBall_self zero_le_one⟩)).1 = v - ε * ‖u.1‖ ^ 2) ∧
      let B : Set (CappedCylinder U) :=
        {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ v - ε} ∪
          ⋃ i, Set.range (fun u : DiffTop.unitDisk k.1 =>
            (e i (u, ⟨0, Metric.mem_closedBall_self zero_le_one⟩)).1)
      B ⊆ X_hi ∧ ∃ π : X_hi → B, Continuous π ∧
        ∀ x : X_hi, x.1 ∈ B → (π x).1 = x.1 := by
  classical
  intro Crit X_hi hnonempty
  have hCrit_fin : Crit.Finite :=
    (S.crit_in_sublevel_finite (n + R)).subset fun _ hp => ⟨hp.1, hp.2.1.2⟩
  let N : ℕ := hCrit_fin.toFinset.card
  have hN0 : N ≠ 0 := by
    intro hN
    have hCrit_empty : Crit = ∅ := by
      rw [← Set.Finite.toFinset_eq_empty (h := hCrit_fin), ← Finset.card_eq_zero]
      exact hN
    rw [hCrit_empty] at hnonempty
    exact hnonempty.elim (fun _ h => h)
  -- Now `N ≥ 1`: enumerate `Crit` by `p : Fin N → CappedInterior U`!
  let eCrit : Fin N ≃ hCrit_fin.toFinset := (Fintype.equivFinOfCardEq (by simp [N])).symm
  let p : Fin N → CappedInterior U := fun i => (eCrit i).1
  have hp_mem : ∀ i : Fin N, p i ∈ Crit := fun i => hCrit_fin.mem_toFinset.mp (eCrit i).2
  have hp_inj : Function.Injective p := fun i j h => eCrit.injective (Subtype.ext h)
  have hp_range : Set.range p = Crit := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact hp_mem i
    · intro hx; exact ⟨eCrit.symm ⟨x, hCrit_fin.mem_toFinset.mpr hx⟩, by simp [p]⟩
  have hp_val : ∀ i : Fin N, S.F_self (p i).1 = v := fun i =>
    hsingle (p i) (hp_mem i).1 (hp_mem i).2.1 (hp_mem i).2.2.1 (hp_mem i).2.2.2
  have hp_idx : ∀ i : Fin N, (S.critIdx (p i)).1 = k.1 := fun i => by
    have hband := S.self_indexed (p i) (hp_mem i).1
    rw [hp_val i] at hband
    have h1 : ((S.critIdx (p i)).1 : ℝ) - 1 / 4 < (k.1 : ℝ) + 1 / 4 := lt_trans hband.1 hv_band.2
    have h2 : (k.1 : ℝ) - 1 / 4 < ((S.critIdx (p i)).1 : ℝ) + 1 / 4 := lt_trans hv_band.1 hband.2
    have hlt1 : (S.critIdx (p i)).1 < k.1 + 1 := by exact_mod_cast (by linarith : ((S.critIdx (p i)).1 : ℝ) < (k.1 : ℝ) + 1)
    have hlt2 : k.1 < (S.critIdx (p i)).1 + 1 := by exact_mod_cast (by linarith : (k.1 : ℝ) < ((S.critIdx (p i)).1 : ℝ) + 1)
    omega
  -- Step 1: Extract smooth Morse charts `φ i` at each `p i` with exact index `k.1`!
  have hchart_ex : ∀ i : Fin N,
      ∃ φ : OpenPartialHomeomorph (CappedInterior U) (Euc 5),
        p i ∈ φ.source ∧ φ (p i) = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) ∞ φ.symm φ.target ∧
        (∀ z ∈ φ.target, S.F_self (φ.symm z).1 = v + morseQuad k.1 5 z) := fun i => by
    obtain ⟨k', hk', φ, hps, hφp, hφ_sm, hφs_sm, hquad⟩ :=
      exists_smooth_morse_chart S.F_self_smooth_int S.F_self_isMorse (p i) (hp_mem i).1
    have hk'_eq : k' = k.1 := by
      have h1 := S.critIdx_unique (p i) (hp_mem i).1 k' hk' φ hps hφp
        (hφ_sm.of_le (by simp)) (hφs_sm.of_le (by simp)) hquad
      exact h1.trans (hp_idx i)
    subst hk'_eq
    exact ⟨φ, hps, hφp, hφ_sm, hφs_sm, fun z hz => by
      have hq : S.F_self (φ.symm z).1 = S.F_self (p i).1 + morseQuad k.1 5 z := hquad z hz
      rw [hq, hp_val i]⟩
  choose φ hφ_src hφ_zero hφ_sm hφs_sm hφ_quad using hchart_ex
  -- Step 2: Choose pairwise disjoint open neighborhoods `V_i` of `p i` staying inside `openWallWindow`,
  -- away from ALL walls `n + R` and `slabWindowLo n R`, and inside `{a < F_self < b}`!
  have hopen_win : IsOpen (openWallWindow S.r_sm S.slabCut (slabWindowLo n R) (n + R)) :=
    isOpen_openWallWindow S.r_sm_continuous S.slabCut _ _
  let W_safe : Set (CappedInterior U) :=
    openWallWindow S.r_sm S.slabCut (slabWindowLo n R) (n + R) ∩
    (⋂ m : Fin (n + R + 1), {w | S.δ_wall m.1 < |S.r_sm w.1 - S.slabCut m.1|}) ∩
    {w | a < S.F_self w.1 ∧ S.F_self w.1 < b}
  have hW_safe_open : IsOpen W_safe := by
    have h1 : IsOpen (⋂ m : Fin (n + R + 1), {w : CappedInterior U | S.δ_wall m.1 < |S.r_sm w.1 - S.slabCut m.1|}) :=
      isOpen_iInter_of_finite fun m =>
        isOpen_lt continuous_const (((S.r_sm_continuous.comp continuous_subtype_val).sub continuous_const).abs)
    have h3 : IsOpen {w : CappedInterior U | a < S.F_self w.1 ∧ S.F_self w.1 < b} :=
      (isOpen_lt continuous_const (S.F_self_continuous.comp continuous_subtype_val)).inter
        (isOpen_lt (S.F_self_continuous.comp continuous_subtype_val) continuous_const)
    exact (hopen_win.inter h1).inter h3
  have hW_safe_no_wall : ∀ w ∈ W_safe, ∀ m : ℕ, S.δ_wall m < |S.r_sm w.1 - S.slabCut m| := fun w hw m => by
    by_cases hm : m < n + R + 1
    · exact Set.mem_iInter.mp hw.1.2 ⟨m, hm⟩
    · have hlt : S.r_sm w.1 < S.slabCut (n + R) := by
        have hopen := hw.1.1
        cases hlo : slabWindowLo n R with
        | none => rw [hlo] at hopen; exact hopen
        | some l => rw [hlo] at hopen; exact hopen.2
      have hstep : S.slabCut (n + R) + 1 / 4 ≤ S.slabCut m :=
        (S.slabCut_step (n + R)).trans (S.slabCut_strictMono.monotone (by omega))
      have hδ : S.δ_wall m ≤ 1 / 16 := (S.δ_wall_bounds m).2
      rw [abs_of_neg (by linarith)]
      linarith
  have hp_safe : ∀ i : Fin N, p i ∈ W_safe := fun i => by
    have hcl := (mem_slabWindow_iff_mem_closedWallWindow S n R (p i)).mp (hp_mem i).2.1
    have hno_hi := S.crit_no_wall (p i) (hp_mem i).1 (n + R)
    have hne_hi : S.r_sm (p i).1 ≠ S.slabCut (n + R) := fun h => by
      rw [h, sub_self, abs_zero] at hno_hi; linarith [(S.δ_wall_bounds (n + R)).1]
    have hopen_p : p i ∈ openWallWindow S.r_sm S.slabCut (slabWindowLo n R) (n + R) := by
      cases hlo : slabWindowLo n R with
      | none =>
        rw [hlo] at hcl; exact lt_of_le_of_ne hcl hne_hi
      | some l =>
        rw [hlo] at hcl
        have hno_l := S.crit_no_wall (p i) (hp_mem i).1 l
        have hne_l : S.r_sm (p i).1 ≠ S.slabCut l := fun h => by
          rw [h, sub_self, abs_zero] at hno_l; linarith [(S.δ_wall_bounds l).1]
        exact ⟨lt_of_le_of_ne hcl.1 hne_l.symm, lt_of_le_of_ne hcl.2 hne_hi⟩
    exact ⟨⟨hopen_p, Set.mem_iInter.mpr fun m => S.crit_no_wall (p i) (hp_mem i).1 m.1⟩,
      by change a < S.F_self (p i).1 ∧ S.F_self (p i).1 < b; rw [hp_val i]; exact ⟨hav, hvb⟩⟩
  -- Pairwise Hausdorff separation of the `N` points `p i` inside `W_safe ∩ (φ i).source`:
  have hpair_disj_ex : ∃ V : Fin N → Set (CappedInterior U),
      (∀ i, IsOpen (V i) ∧ p i ∈ V i ∧ V i ⊆ W_safe ∩ (φ i).source) ∧
      Pairwise (Disjoint on V) := by
    have hstep : ∀ q : {q : Fin N × Fin N // q.1 < q.2},
        ∃ (O₁ O₂ : Set (CappedInterior U)), IsOpen O₁ ∧ IsOpen O₂ ∧
          p q.1.1 ∈ O₁ ∧ p q.1.2 ∈ O₂ ∧ Disjoint O₁ O₂ :=
      fun q => t2_separation (fun h => (ne_of_lt q.2) (hp_inj h))
    choose O₁ O₂ hO₁_open hO₂_open hO₁_mem hO₂_mem hO_disj using hstep
    let V : Fin N → Set (CappedInterior U) := fun i =>
      (W_safe ∩ (φ i).source) ∩
      (⋂ j : {j : Fin N // i < j}, O₁ ⟨(i, j.1), j.2⟩) ∩
      (⋂ j : {j : Fin N // j < i}, O₂ ⟨(j.1, i), j.2⟩)
    refine ⟨V, fun i => ?_, fun i j hij => ?_⟩
    · refine ⟨((hW_safe_open.inter (φ i).open_source).inter
          (isOpen_iInter_of_finite fun j : {j : Fin N // i < j} => hO₁_open ⟨(i, j.1), j.2⟩)).inter
          (isOpen_iInter_of_finite fun j : {j : Fin N // j < i} => hO₂_open ⟨(j.1, i), j.2⟩),
        ⟨⟨⟨hp_safe i, hφ_src i⟩,
          Set.mem_iInter.mpr fun j => hO₁_mem ⟨(i, j.1), j.2⟩⟩,
          Set.mem_iInter.mpr fun j => hO₂_mem ⟨(j.1, i), j.2⟩⟩,
        Set.inter_subset_left.trans Set.inter_subset_left⟩
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact (hO_disj ⟨(i, j), hlt⟩).mono
          (Set.inter_subset_left.trans (Set.inter_subset_right.trans (Set.iInter_subset _ ⟨j, hlt⟩)))
          (Set.inter_subset_right.trans (Set.iInter_subset _ ⟨i, hlt⟩))
      · exact (hO_disj ⟨(j, i), hgt⟩).symm.mono
          (Set.inter_subset_right.trans (Set.iInter_subset _ ⟨j, hgt⟩))
          (Set.inter_subset_left.trans (Set.inter_subset_right.trans (Set.iInter_subset _ ⟨i, hgt⟩)))
  obtain ⟨V, hV_props, hV_disj⟩ := hpair_disj_ex
  -- For each `i`, pick `r_i > 0` with `Metric.closedBall 0 r_i ⊆ (φ i).target ∩ (φ i).symm ⁻¹' (V i)`:
  have hr_i_ex : ∀ i : Fin N, ∃ r_i > 0,
      Metric.closedBall (0 : Euc 5) r_i ⊆ (φ i).target ∧
      (φ i).symm '' Metric.closedBall (0 : Euc 5) r_i ⊆ V i := fun i => by
    have hO_open : IsOpen ((φ i).target ∩ (φ i).symm ⁻¹' (V i)) :=
      (φ i).continuousOn_symm.isOpen_inter_preimage (φ i).open_target (hV_props i).1
    have h0_mem : (0 : Euc 5) ∈ (φ i).target ∩ (φ i).symm ⁻¹' (V i) :=
      ⟨hφ_zero i ▸ (φ i).map_source (hφ_src i), by
        rw [Set.mem_preimage, ← hφ_zero i, (φ i).left_inv (hφ_src i)]; exact (hV_props i).2.1⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hO_open 0 h0_mem
    refine ⟨ρ / 2, by positivity, ?_, ?_⟩
    · exact (Metric.closedBall_subset_ball (by linarith)).trans (hball.trans Set.inter_subset_left)
    · rintro _ ⟨z, hz, rfl⟩
      exact (hball (Metric.closedBall_subset_ball (by linarith) hz)).2
  choose r_i hr_i_pos hr_i_tgt hr_i_V using hr_i_ex
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN0
  let i₀ : Fin N := ⟨0, hN_pos⟩
  let r₀ : ℝ := Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ r_i
  have hr₀_pos : 0 < r₀ := (Finset.lt_inf'_iff _).mpr fun i _ => hr_i_pos i
  have hr₀_le : ∀ i : Fin N, r₀ ≤ r_i i := fun i => Finset.inf'_le r_i (Finset.mem_univ i)
  have hcb_tgt : ∀ i : Fin N, Metric.closedBall (0 : Euc 5) r₀ ⊆ (φ i).target := fun i =>
    (Metric.closedBall_subset_closedBall (hr₀_le i)).trans (hr_i_tgt i)
  have hcb_V : ∀ i : Fin N, (φ i).symm '' Metric.closedBall (0 : Euc 5) r₀ ⊆ V i := fun i =>
    (Set.image_mono (Metric.closedBall_subset_closedBall (hr₀_le i))).trans (hr_i_V i)
  have hcb_disj : Pairwise fun i j : Fin N =>
      Disjoint ((φ i).symm '' Metric.closedBall (0 : Euc 5) r₀)
        ((φ j).symm '' Metric.closedBall (0 : Euc 5) r₀) := fun i j hij =>
    (hV_disj hij).mono (hcb_V i) (hcb_V j)
  have hcb_src : ∀ i : Fin N, (φ i).symm '' Metric.closedBall (0 : Euc 5) r₀ ⊆ (φ i).source := fun i =>
    (hcb_V i).trans ((hV_props i).2.2.trans Set.inter_subset_right)
  have hcb_safe : ∀ i : Fin N, (φ i).symm '' Metric.closedBall (0 : Euc 5) r₀ ⊆ W_safe := fun i =>
    (hcb_V i).trans ((hV_props i).2.2.trans Set.inter_subset_left)
  -- Step 3: Pick `r₁ = r₀ / 2`, `ε > 0` with `4 * ε < r₁ ^ 2` and `2 * ε < min (v - a) (b - v)`!
  let r₁ : ℝ := r₀ / 2
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_lt : r₁ < r₀ := by dsimp only [r₁]; linarith
  let ε : ℝ := min (r₁ ^ 2 / 8) (min (v - a) (b - v) / 4)
  have hε_pos : 0 < ε := lt_min (by positivity) (by
    have : 0 < min (v - a) (b - v) := lt_min (by linarith) (by linarith); positivity)
  have h2ε_lt_r₁sq : 2 * ε < r₁ ^ 2 := by
    have h1 : ε ≤ r₁ ^ 2 / 8 := min_le_left _ _
    nlinarith
  have h2ε_lt_va : 2 * ε < v - a := by
    have h1 : ε ≤ min (v - a) (b - v) / 4 := min_le_right _ _
    have h2 : min (v - a) (b - v) ≤ v - a := min_le_left _ _
    linarith
  have h2ε_lt_bv : 2 * ε < b - v := by
    have h1 : ε ≤ min (v - a) (b - v) / 4 := min_le_right _ _
    have h2 : min (v - a) (b - v) ≤ b - v := min_le_right _ _
    linarith
  have hk5 : k.1 ≤ 5 := by omega
  -- Construct the `N` pairwise disjoint compact Morse handle embeddings `e_i : D^k × D^{5-k} → CappedInterior U`!
  let eSplit := euc5SplitEquiv k.1 hk5
  let sε : ℝ := Real.sqrt ε
  have hsε_pos : 0 < sε := Real.sqrt_pos.mpr hε_pos
  have hsε_sq : sε ^ 2 = ε := Real.sq_sqrt hε_pos.le
  let handleMap (i : Fin N) (q : DiffTop.unitDisk k.1 × DiffTop.unitDisk (5 - k.1)) : CappedInterior U :=
    (φ i).symm (eSplit.symm (sε • q.1.1, sε • q.2.1))
  have hhandle_norm : ∀ q : DiffTop.unitDisk k.1 × DiffTop.unitDisk (5 - k.1),
      ‖eSplit.symm (sε • q.1.1, sε • q.2.1)‖ ≤ r₁ := fun q => by
    have hq1 : ‖q.1.1‖ ≤ 1 := by
      have h : q.1.1 ∈ Metric.closedBall (0 : Euc k.1) 1 := q.1.2
      rwa [Metric.mem_closedBall, dist_zero_right] at h
    have hq2 : ‖q.2.1‖ ≤ 1 := by
      have h : q.2.1 ∈ Metric.closedBall (0 : Euc (5 - k.1)) 1 := q.2.2
      rwa [Metric.mem_closedBall, dist_zero_right] at h
    have hsq : ‖eSplit.symm (sε • q.1.1, sε • q.2.1)‖ ^ 2 ≤ r₁ ^ 2 := by
      rw [euc5SplitEquiv_norm_sq hk5, eSplit.apply_symm_apply]
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hsε_pos, mul_pow, hsε_sq]
      have hq1sq : ‖q.1.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q.1.1]
      have hq2sq : ‖q.2.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q.2.1]
      nlinarith [hε_pos, h2ε_lt_r₁sq]
    nlinarith [norm_nonneg (eSplit.symm (sε • q.1.1, sε • q.2.1))]
  have hhandle_mem_cb : ∀ i q, handleMap i q ∈ (φ i).symm '' Metric.closedBall (0 : Euc 5) r₀ := fun i q =>
    ⟨eSplit.symm (sε • q.1.1, sε • q.2.1), by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hhandle_norm q).trans hr₁_lt.le, rfl⟩
  have hhandle_emb : ∀ i : Fin N, Topology.IsEmbedding (handleMap i) := fun i => by
    have hcont : Continuous (handleMap i) := by
      have harg : Continuous (fun q : DiffTop.unitDisk k.1 × DiffTop.unitDisk (5 - k.1) =>
          eSplit.symm (sε • q.1.1, sε • q.2.1)) :=
        eSplit.symm.continuous.comp
          (((continuous_const_smul sε).comp (continuous_subtype_val.comp continuous_fst)).prodMk
            ((continuous_const_smul sε).comp (continuous_subtype_val.comp continuous_snd)))
      exact (φ i).continuousOn_symm.comp_continuous harg fun q =>
        hcb_tgt i (by rw [Metric.mem_closedBall, dist_zero_right]; exact (hhandle_norm q).trans hr₁_lt.le)
    have hinj : Function.Injective (handleMap i) := fun q₁ q₂ hEq => by
      have h1 := (φ i).symm.injOn
        (hcb_tgt i (by rw [Metric.mem_closedBall, dist_zero_right]; exact (hhandle_norm q₁).trans hr₁_lt.le))
        (hcb_tgt i (by rw [Metric.mem_closedBall, dist_zero_right]; exact (hhandle_norm q₂).trans hr₁_lt.le)) hEq
      have h2 := eSplit.symm.injective h1
      have h3 := congrArg Prod.fst h2
      have h4 := congrArg Prod.snd h2
      exact Prod.ext (Subtype.ext (smul_right_injective _ hsε_pos.ne' h3))
        (Subtype.ext (smul_right_injective _ hsε_pos.ne' h4))
    have hcpt : CompactSpace (DiffTop.unitDisk k.1 × DiffTop.unitDisk (5 - k.1)) := by
      have : CompactSpace (DiffTop.unitDisk k.1) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      have : CompactSpace (DiffTop.unitDisk (5 - k.1)) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      infer_instance
    exact hcont.isClosedEmbedding hinj |>.isEmbedding
  have hhandle_disj : Pairwise fun i j : Fin N => Disjoint (Set.range (handleMap i)) (Set.range (handleMap j)) :=
    fun i j hij => (hcb_disj hij).mono (by rintro _ ⟨q, rfl⟩; exact hhandle_mem_cb i q)
      (by rintro _ ⟨q, rfl⟩; exact hhandle_mem_cb j q)
  have hhandle_win : ∀ i q, (handleMap i q).1 ∈ slabWindow S n R := fun i q =>
    (mem_slabWindow_iff_mem_closedWallWindow S n R _).mpr
      (openWallWindow_subset_closed S.r_sm S.slabCut _ _ (hcb_safe i (hhandle_mem_cb i q)).1.1)
  have hhandle_centers : Set.range (fun i => handleMap i
      (⟨0, Metric.mem_closedBall_self zero_le_one⟩, ⟨0, Metric.mem_closedBall_self zero_le_one⟩)) = Crit := by
    rw [← hp_range]
    congr 1; funext i
    change (φ i).symm (eSplit.symm (sε • 0, sε • 0)) = p i
    rw [smul_zero, smul_zero, show ((0 : Euc k.1), (0 : Euc (5 - k.1))) = 0 from rfl,
      map_zero, ← hφ_zero i, (φ i).left_inv (hφ_src i)]
  -- Step 4: Build Milnor's modified function `F_mod` and gradient-like vector field `X_mod`!
  obtain ⟨μ, hμ_sm, hμ_le0, hμ_ge2, hμ_bounds, hμ_deriv⟩ := exists_milnor_smooth_cutoff hε_pos
  let lamFn : Euc 5 → ℝ := fun z => negNormSq k.1 5 z + 2 * posNormSq k.1 5 z
  have hlam_sm : ContDiff ℝ ∞ lamFn := (contDiff_negNormSq k.1 5).add (contDiff_const.mul (contDiff_posNormSq k.1 5))
  let bumpInt (i : Fin N) (w : CappedInterior U) : ℝ :=
    if w ∈ (φ i).source then μ (lamFn (φ i w)) else 0
  have hbumpInt_van : ∀ i : Fin N, ∀ w ∉ (φ i).symm '' Metric.closedBall (0 : Euc 5) r₁, bumpInt i w = 0 := by
    intro i w hw
    dsimp only [bumpInt]
    split_ifs with hsrc
    · apply hμ_ge2
      have hgt : r₁ < ‖φ i w‖ := by
        by_contra hle; push Not at hle
        exact hw ⟨φ i w, by rw [Metric.mem_closedBall, dist_zero_right]; exact hle, (φ i).left_inv hsrc⟩
      have hsq : r₁ ^ 2 < ‖φ i w‖ ^ 2 := by nlinarith
      have hpos_nn : 0 ≤ posNormSq k.1 5 (φ i w) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsum : ‖φ i w‖ ^ 2 = negNormSq k.1 5 (φ i w) + posNormSq k.1 5 (φ i w) :=
        (negNormSq_add_posNormSq k.1 5 (φ i w)).symm
      dsimp only [lamFn]; linarith
    · rfl
  have hcb1_cpt : ∀ i : Fin N, IsCompact ((φ i).symm '' Metric.closedBall (0 : Euc 5) r₁) := fun i =>
    (isCompact_closedBall (0 : Euc 5) r₁).image_of_continuousOn
      ((φ i).continuousOn_symm.mono ((Metric.closedBall_subset_closedBall hr₁_lt.le).trans (hcb_tgt i)))
  have hbumpInt_sm : ∀ i : Fin N, ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (bumpInt i) := fun i w => by
    by_cases hw : w ∈ (φ i).symm '' Metric.closedBall (0 : Euc 5) r₁
    · have hsrc : w ∈ (φ i).source := hcb_src i (Set.image_mono (Metric.closedBall_subset_closedBall hr₁_lt.le) hw)
      have hloc : ContMDiffAt (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (fun z => μ (lamFn (φ i z))) w :=
        ((hμ_sm.comp hlam_sm).contMDiff.contMDiffAt).comp w
          ((hφ_sm i).contMDiffAt ((φ i).open_source.mem_nhds hsrc))
      exact hloc.congr_of_eventuallyEq (by
        filter_upwards [(φ i).open_source.mem_nhds hsrc] with z hz
        simp [bumpInt, hz])
    · exact contMDiffAt_const.congr_of_eventuallyEq (by
        filter_upwards [(hcb1_cpt i).isClosed.isOpen_compl.mem_nhds hw] with z hz
        exact hbumpInt_van i z hz)
  let bumpCyl (i : Fin N) (w : CappedCylinder U) : ℝ :=
    if hw : w ∈ CappedInterior U then bumpInt i ⟨w, hw⟩ else 0
  have hbumpCyl_cont : ∀ i : Fin N, Continuous (bumpCyl i) := fun i => by
    let K_i : Set (CappedCylinder U) := Subtype.val '' ((φ i).symm '' Metric.closedBall (0 : Euc 5) r₁)
    have hK_cpt : IsCompact K_i := (hcb1_cpt i).image continuous_subtype_val
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hw : w ∈ CappedInterior U
    · have hcontOn : ContinuousOn (bumpCyl i) (CappedInterior U) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact (hbumpInt_sm i).continuous.congr fun z => by simp [bumpCyl, z.2]
      exact hcontOn.continuousAt ((isOpen_cappedInterior U).mem_nhds hw)
    · have hnotK : w ∉ K_i := fun ⟨x, _, hEq⟩ => hw (hEq ▸ x.2)
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hK_cpt.isClosed.isOpen_compl.mem_nhds hnotK] with z hz
      dsimp only [bumpCyl]
      split_ifs with hzint
      · exact (hbumpInt_van i ⟨z, hzint⟩ fun hmem => hz ⟨⟨z, hzint⟩, hmem, rfl⟩).symm
      · rfl
  let F_mod : CappedCylinder U → ℝ := fun w => S.F_self w - ∑ i : Fin N, bumpCyl i w
  have hF_mod_cont : Continuous F_mod :=
    S.F_self_continuous.sub (continuous_finsetSum _ fun i _ => hbumpCyl_cont i)
  have hF_mod_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (F_mod ∘ Subtype.val : CappedInterior U → ℝ) := by
    have hEq : (F_mod ∘ Subtype.val : CappedInterior U → ℝ) =
        fun w => S.F_self w.1 - ∑ i : Fin N, bumpInt i w := by
      ext w; simp [F_mod, bumpCyl, w.2]
    rw [hEq]
    exact S.F_self_smooth_int.sub (ContMDiff.sum fun i _ => hbumpInt_sm i)
  have hF_mod_bot : ∀ x : P, F_mod (cappedBottom U x) = -(1 / 2 : ℝ) := fun x => by
    have hnot : cappedBottom U x ∉ CappedInterior U := by
      rw [cappedInterior_eq_compl_ends]; simp
    simp [F_mod, bumpCyl, hnot, S.F_self_bot]
  have hF_mod_top : ∀ u : U, F_mod (cappedTop U u) = 11 / 2 := fun u => by
    have hnot : cappedTop U u ∉ CappedInterior U := by
      rw [cappedInterior_eq_compl_ends]; simp
    simp [F_mod, bumpCyl, hnot, S.F_self_top]
  have hF_mod_le : ∀ w : CappedCylinder U, F_mod w ≤ S.F_self w := fun w => by
    dsimp only [F_mod]
    have hnn : 0 ≤ ∑ i : Fin N, bumpCyl i w := Finset.sum_nonneg fun i _ => by
      dsimp only [bumpCyl]; split_ifs with h
      · dsimp only [bumpInt]; split_ifs; exact (hμ_bounds _).1; exact le_rfl
      · exact le_rfl
    linarith
  have hF_mod_in_chart : ∀ (i : Fin N) (z : Euc 5), z ∈ Metric.closedBall (0 : Euc 5) r₀ →
      F_mod ((φ i).symm z).1 = v + morseQuad k.1 5 z - μ (lamFn z) := fun i z hz => by
    have hmem_cb : (φ i).symm z ∈ (φ i).symm '' Metric.closedBall (0 : Euc 5) r₀ := ⟨z, hz, rfl⟩
    have hsum : (∑ j : Fin N, bumpCyl j ((φ i).symm z).1) = μ (lamFn z) := by
      rw [Finset.sum_eq_single i]
      · simp only [bumpCyl, ((φ i).symm z).2, ↓reduceDIte, bumpInt,
          hcb_src i hmem_cb, ↓reduceIte, (φ i).right_inv (hcb_tgt i hz)]
      · intro j _ hji
        simp only [bumpCyl, ((φ i).symm z).2, ↓reduceDIte]
        refine hbumpInt_van j _ fun hmemj => ?_
        have hmemj0 : (φ i).symm z ∈ (φ j).symm '' Metric.closedBall (0 : Euc 5) r₀ :=
          Set.image_mono (Metric.closedBall_subset_closedBall hr₁_lt.le) hmemj
        exact Set.disjoint_left.mp (hcb_disj hji.symm) hmem_cb hmemj0
      · intro h; exact (h (Finset.mem_univ i)).elim
    change S.F_self ((φ i).symm z).1 - ∑ j : Fin N, bumpCyl j ((φ i).symm z).1 = _
    rw [hφ_quad i z (hcb_tgt i hz), hsum]
  -- Crucial: `{w ∈ slabWindow S n R | F_mod w ≤ b} = X_hi` EXACTLY!
  have hF_mod_eq_b : ∀ w : CappedCylinder U, F_mod w ≤ b ↔ S.F_self w ≤ b := fun w => by
    constructor
    · intro hle
      by_contra hgt; push Not at hgt
      -- If `S.F_self w > b`, could `F_mod w ≤ b`? Only if `w ∈ φ_i.symm '' closedBall 0 r₁` for some `i`,
      -- where `S.F_self w < b` (since `closedBall 0 r₀ ⊆ W_safe ⊆ {F_self < b}`!) — contradiction!
      have hEq : F_mod w = S.F_self w := by
        dsimp only [F_mod]
        have h0 : ∑ i : Fin N, bumpCyl i w = 0 := Finset.sum_eq_zero fun i _ => by
          dsimp only [bumpCyl]; split_ifs with hint
          · refine hbumpInt_van i ⟨w, hint⟩ fun hmem => ?_
            have hlt_b : S.F_self w < b :=
              (hcb_safe i (Set.image_mono (Metric.closedBall_subset_closedBall hr₁_lt.le) hmem)).2.2
            linarith
          · rfl
        rw [h0, sub_zero]
      linarith
    · intro hle; exact (hF_mod_le w).trans hle
  -- Now construct `X_mod` agreeing with `S.X_self` outside `⋃_i φ_i.symm '' closedBall 0 r₀`
  -- and with `morseGradVec k.1 5` on each `φ_i.symm '' closedBall 0 r₁`!
  let r₂ : ℝ := (r₁ + r₀) / 2
  have hr₁_lt₂ : r₁ < r₂ := by dsimp only [r₂]; linarith
  have hr₂_lt₀ : r₂ < r₀ := by dsimp only [r₂]; linarith
  have hψ_data : ∀ i : Fin N, { ψ : CappedInterior U → ℝ //
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ ψ ∧
      (∀ w, ψ w ∈ Set.Icc 0 1) ∧
      (∀ w ∈ (φ i).symm '' Metric.closedBall (0 : Euc 5) r₁, ψ w = 1) ∧
      (∀ w ∉ (φ i).symm '' Metric.closedBall (0 : Euc 5) r₂, ψ w = 0) ∧
      IsCompact ((φ i).symm '' Metric.closedBall (0 : Euc 5) r₂) ∧
      (φ i).symm '' Metric.closedBall (0 : Euc 5) r₂ ⊆ (φ i).source } := fun i =>
    chartBump (φ i) (hφ_sm i) (0 : Euc 5) hr₁_pos hr₁_lt₂
      ((Metric.closedBall_subset_closedBall hr₂_lt₀.le).trans (hcb_tgt i))
  let ψ : Fin N → CappedInterior U → ℝ := fun i => (hψ_data i).1
  have hmorseGrad_sm : ContDiff ℝ ∞ (morseGradVec k.1 5) := by
    let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc 5 :=
      (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
    refine toEuc.contDiff.comp (contDiff_pi.mpr fun j => ?_)
    by_cases hj : j.1 < k.1
    · simpa [hj] using (EuclideanSpace.proj (𝕜 := ℝ) j : Euc 5 →L[ℝ] ℝ).contDiff.neg
    · simpa [hj] using (EuclideanSpace.proj (𝕜 := ℝ) j : Euc 5 →L[ℝ] ℝ).contDiff
  let X_morse : Fin N → SmoothVectorField 5 (CappedInterior U) := fun i =>
    SmoothVectorField.pushforwardChart (φ i) (hφ_sm i) (hφs_sm i) (morseGradVec k.1 5) hmorseGrad_sm
      (ψ i) (hψ_data i).2.1 ((φ i).symm '' Metric.closedBall (0 : Euc 5) r₂)
      (hψ_data i).2.2.2.2.2.1.isClosed (hψ_data i).2.2.2.2.2.2 (hψ_data i).2.2.2.2.1
  let coeff0 : CappedInterior U → ℝ := fun w => 1 - ∑ i : Fin N, ψ i w
  have hcoeff0_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ coeff0 :=
    contMDiff_const.sub (ContMDiff.sum fun i _ => (hψ_data i).2.1)
  let X_mod : SmoothVectorField 5 (CappedInterior U) :=
    (S.X_self.smul coeff0 hcoeff0_sm).add (smoothVectorFieldFinSum X_morse)
  -- Wall signs of `X_mod` are IDENTICAL to `S.X_self` (because `closedBall 0 r₂ ⊆ W_safe` avoids walls!)!
  have hX_mod_outside : ∀ w : CappedInterior U,
      (∀ i : Fin N, w ∉ (φ i).symm '' Metric.closedBall (0 : Euc 5) r₂) →
      ∀ f : CappedInterior U → ℝ, X_mod.lieDeriv f w = S.X_self.lieDeriv f w := by
    intro w hout f
    rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul, smoothVectorFieldFinSum_lieDeriv]
    have hψ0 : ∑ i : Fin N, ψ i w = 0 := Finset.sum_eq_zero fun i _ => (hψ_data i).2.2.2.2.1 w (hout i)
    have hXm0 : ∑ i : Fin N, (X_morse i).lieDeriv f w = 0 := Finset.sum_eq_zero fun i _ => by
      change mfderivReal 5 f w ((X_morse i).toFun w) = 0
      rw [SmoothVectorField.pushforwardChart_eq_zero_of_not_mem _ _ _ _ _ _ _ _ _ _ _ (hout i), map_zero]
    rw [hXm0, add_zero]; dsimp only [coeff0]; rw [hψ0, sub_zero, one_mul]
  have hX_mod_walls : HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true X_mod := by
    have hout_wall : ∀ (m : ℕ) (w : CappedInterior U),
        |S.r_sm w.1 - S.slabCut m| ≤ S.δ_wall m →
        ∀ i : Fin N, w ∉ (φ i).symm '' Metric.closedBall (0 : Euc 5) r₂ := fun m w habs i hmem => by
      have hs := hW_safe_no_wall w (hcb_safe i (Set.image_mono (Metric.closedBall_subset_closedBall hr₂_lt₀.le) hmem)) m
      linarith
    exact ⟨fun j w habs => by simpa [hX_mod_outside w (hout_wall (2 * j) w habs)] using S.X_self_walls.1 j w habs,
      fun j w habs => by simpa [hX_mod_outside w (hout_wall (2 * j + 1) w habs)] using S.X_self_walls.2 j w habs⟩
  -- Compute `X_mod.lieDeriv (F_mod ∘ Subtype.val) w > 0` for all `w ∈ slabWindow S n R` with `v - ε ≤ F_mod w ≤ b`!
  have hX_mod_pos : ∀ w : CappedInterior U, w.1 ∈ slabWindow S n R →
      v - ε ≤ F_mod w.1 → F_mod w.1 ≤ b →
      0 < X_mod.lieDeriv (F_mod ∘ Subtype.val) w := by
    intro w hwin hlo_w hhi_w
    by_cases hhit : ∃ i : Fin N, w ∈ (φ i).symm '' Metric.closedBall (0 : Euc 5) r₂
    · rcases hhit with ⟨i, hmem2⟩
      have hmem0 : w ∈ (φ i).symm '' Metric.closedBall (0 : Euc 5) r₀ :=
        Set.image_mono (Metric.closedBall_subset_closedBall hr₂_lt₀.le) hmem2
      have hsrc : w ∈ (φ i).source := hcb_src i hmem0
      have hout_other : ∀ j : Fin N, j ≠ i → w ∉ (φ j).symm '' Metric.closedBall (0 : Euc 5) r₂ := fun j hji hmemj =>
        Set.disjoint_left.mp (hcb_disj hji.symm) hmem0
          (Set.image_mono (Metric.closedBall_subset_closedBall hr₂_lt₀.le) hmemj)
      -- Simplify `X_mod.lieDeriv (F_mod ∘ Subtype.val) w` to `(1 - ψ i w) * S.X_self.lieDeriv + (X_morse i).lieDeriv`!
      have hψ_sum : ∑ j : Fin N, ψ j w = ψ i w :=
        Finset.sum_eq_single i (fun j _ hji => (hψ_data j).2.2.2.2.1 w (hout_other j hji))
          (fun h => (h (Finset.mem_univ i)).elim)
      have hXm_sum : ∑ j : Fin N, (X_morse j).lieDeriv (F_mod ∘ Subtype.val) w =
          (X_morse i).lieDeriv (F_mod ∘ Subtype.val) w :=
        Finset.sum_eq_single i (fun j _ hji => by
          change mfderivReal 5 (F_mod ∘ Subtype.val) w ((X_morse j).toFun w) = 0
          rw [SmoothVectorField.pushforwardChart_eq_zero_of_not_mem _ _ _ _ _ _ _ _ _ _ _ (hout_other j hji), map_zero])
          (fun h => (h (Finset.mem_univ i)).elim)
      rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul, smoothVectorFieldFinSum_lieDeriv,
        hXm_sum]
      change (1 - ∑ j : Fin N, ψ j w) * S.X_self.lieDeriv (F_mod ∘ Subtype.val) w +
          (X_morse i).lieDeriv (F_mod ∘ Subtype.val) w > 0
      rw [hψ_sum]
      -- Compute `(X_morse i).lieDeriv (F_mod ∘ Subtype.val) w` in the chart `φ i`!
      let z : Euc 5 := φ i w
      have hz_mem2 : z ∈ Metric.closedBall (0 : Euc 5) r₂ := by
        rcases hmem2 with ⟨u, hu, rfl⟩
        simpa [z, (φ i).right_inv (hcb_tgt i (Metric.closedBall_subset_closedBall hr₂_lt₀.le hu))] using hu
      have hz_ball0 : z ∈ Metric.ball (0 : Euc 5) r₀ :=
        Metric.closedBall_subset_ball hr₂_lt₀ hz_mem2
      have hFmod_ev : ((F_mod ∘ Subtype.val) ∘ (φ i).symm) =ᶠ[𝓝 z]
          fun u => v + morseQuad k.1 5 u - μ (lamFn u) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball0] with u hu
        exact hF_mod_in_chart i u (Metric.ball_subset_closedBall hu)
      have hXm_val : (X_morse i).lieDeriv (F_mod ∘ Subtype.val) w =
          ψ i w * (2 * (1 + deriv μ (lamFn z)) * negNormSq k.1 5 z +
            2 * (1 - 2 * deriv μ (lamFn z)) * posNormSq k.1 5 z) := by
        dsimp only [X_morse]
        rw [SmoothVectorField.lieDeriv_pushforwardChart _ _ _ _ _ _ _ _ _ _ _ hF_mod_sm hsrc]
        change ψ i w * fderiv ℝ ((F_mod ∘ Subtype.val) ∘ (φ i).symm) z (morseGradVec k.1 5 z) = _
        rw [hFmod_ev.fderiv_eq]
        have hq_hd : HasFDerivAt (fun u => v + morseQuad k.1 5 u)
            (fderiv ℝ (posNormSq k.1 5) z - fderiv ℝ (negNormSq k.1 5) z) z := by
          have hEq : (fun u => v + morseQuad k.1 5 u) = fun u => v + (posNormSq k.1 5 u - negNormSq k.1 5 u) :=
            funext fun u => by rw [morseQuad_eq_pos_sub_neg]
          rw [hEq]
          have h1 := (hasFDerivAt_posNormSq k.1 5 z).sub (hasFDerivAt_negNormSq k.1 5 z)
          rw [← (hasFDerivAt_posNormSq k.1 5 z).fderiv, ← (hasFDerivAt_negNormSq k.1 5 z).fderiv] at h1
          exact h1.const_add v
        have hlam_hd : HasFDerivAt lamFn (fderiv ℝ (negNormSq k.1 5) z + (2 : ℝ) • fderiv ℝ (posNormSq k.1 5) z) z := by
          have h1 := (hasFDerivAt_negNormSq k.1 5 z).add ((hasFDerivAt_posNormSq k.1 5 z).const_mul 2)
          rw [← (hasFDerivAt_negNormSq k.1 5 z).fderiv, ← (hasFDerivAt_posNormSq k.1 5 z).fderiv] at h1
          exact h1
        have hμ_hd : HasDerivAt μ (deriv μ (lamFn z)) (lamFn z) :=
          ((hμ_sm.differentiable (by simp)).differentiableAt).hasDerivAt
        have hμlam_hd : HasFDerivAt (fun u => μ (lamFn u))
            ((deriv μ (lamFn z)) • (fderiv ℝ (negNormSq k.1 5) z + (2 : ℝ) • fderiv ℝ (posNormSq k.1 5) z)) z :=
          hμ_hd.comp_hasFDerivAt z hlam_hd
        have hsub_hd : HasFDerivAt (fun u => v + morseQuad k.1 5 u - μ (lamFn u))
            ((fderiv ℝ (posNormSq k.1 5) z - fderiv ℝ (negNormSq k.1 5) z) -
              (deriv μ (lamFn z)) • (fderiv ℝ (negNormSq k.1 5) z + (2 : ℝ) • fderiv ℝ (posNormSq k.1 5) z)) z :=
          hq_hd.sub hμlam_hd
        rw [hsub_hd.fderiv]
        simp only [sub_apply, add_apply, smul_apply, smul_eq_mul,
          fderiv_posNormSq_morseGradVec, fderiv_negNormSq_morseGradVec]
        ring
      have hz_ne0 : z ≠ 0 := fun h0 => by
        have hF0 : F_mod w.1 = v - 3 * ε / 2 := by
          have hw_eq : w = (φ i).symm z := ((φ i).left_inv hsrc).symm
          rw [hw_eq, hF_mod_in_chart i z (Metric.ball_subset_closedBall hz_ball0), h0]
          have hq0 : morseQuad k.1 5 0 = 0 := by simp [morseQuad]
          have hlam0 : lamFn 0 = 0 := by simp [lamFn, negNormSq, posNormSq]
          rw [hq0, hlam0, add_zero, hμ_le0 0 le_rfl]
        linarith
      have hnorm_pos : 0 < ‖z‖ ^ 2 := by have := norm_pos_iff.mpr hz_ne0; positivity
      have hXm_coeff_pos : 0 < 2 * (1 + deriv μ (lamFn z)) * negNormSq k.1 5 z +
          2 * (1 - 2 * deriv μ (lamFn z)) * posNormSq k.1 5 z := by
        have hd1 : 0 < 1 + deriv μ (lamFn z) := by linarith [(hμ_deriv (lamFn z)).1]
        have hd2 : 1 ≤ 1 - 2 * deriv μ (lamFn z) := by linarith [(hμ_deriv (lamFn z)).2]
        have hnn1 : 0 ≤ negNormSq k.1 5 z := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hnn2 : 0 ≤ posNormSq k.1 5 z := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hsum : negNormSq k.1 5 z + posNormSq k.1 5 z = ‖z‖ ^ 2 := negNormSq_add_posNormSq k.1 5 z
        rcases eq_or_lt_of_le hnn1 with h1 | h1
        · have h2 : 0 < posNormSq k.1 5 z := by linarith
          nlinarith
        · nlinarith
      rw [hXm_val]
      by_cases hmem1 : w ∈ (φ i).symm '' Metric.closedBall (0 : Euc 5) r₁
      · have hψ1 : ψ i w = 1 := (hψ_data i).2.2.2.1 w hmem1
        rw [hψ1]; linarith
      · -- Outside `closedBall 0 r₁`, `F_mod = F_self` on a neighborhood of `w`, and `w ≠ p i`, so
        -- `S.X_self.lieDeriv (F_mod ∘ Subtype.val) w = S.X_self.lieDeriv (S.F_self ∘ Subtype.val) w > 0`!
        have hw_ne_pi : w ≠ p i := fun h => hz_ne0 (by dsimp only [z]; rw [h, hφ_zero i])
        have hFmod_eq_ev : (F_mod ∘ Subtype.val : CappedInterior U → ℝ) =ᶠ[𝓝 w] (S.F_self ∘ Subtype.val) := by
          have hnot_all : ∀ j : Fin N, w ∉ (φ j).symm '' Metric.closedBall (0 : Euc 5) r₁ := fun j =>
            if hji : j = i then hji ▸ hmem1
            else fun hmj => hout_other j hji (Set.image_mono (Metric.closedBall_subset_closedBall hr₁_lt₂.le) hmj)
          have hopen_out : IsOpen (⋂ j : Fin N, ((φ j).symm '' Metric.closedBall (0 : Euc 5) r₁)ᶜ) :=
            isOpen_iInter_of_finite fun j => (hcb1_cpt j).isClosed.isOpen_compl
          filter_upwards [hopen_out.mem_nhds (Set.mem_iInter.mpr hnot_all)] with u hu
          change S.F_self u.1 - ∑ j : Fin N, bumpCyl j u.1 = S.F_self u.1
          have h0 : ∑ j : Fin N, bumpCyl j u.1 = 0 := Finset.sum_eq_zero fun j _ => by
            simp only [bumpCyl, u.2, ↓reduceDIte]
            exact hbumpInt_van j u (Set.mem_iInter.mp hu j)
          rw [h0, sub_zero]
        have hXself_eq : S.X_self.lieDeriv (F_mod ∘ Subtype.val) w = S.X_self.lieDeriv (S.F_self ∘ Subtype.val) w :=
          congrArg (fun L => L (S.X_self.toFun w)) (mfderivReal_congr_of_eventuallyEq hFmod_eq_ev)
        have hXself_pos : 0 < S.X_self.lieDeriv (S.F_self ∘ Subtype.val) w :=
          (S.X_self_pos w).mpr (not_isCriticalPt_of_mem_morse_chart_ne S (hφ_src i) (hφ_zero i)
            (hφ_sm i) (hφs_sm i) (by intro y hy; rw [hp_val i]; exact hφ_quad i y hy) hsrc hw_ne_pi)
        rw [hXself_eq]
        have hψ_Icc : ψ i w ∈ Set.Icc 0 1 := (hψ_data i).2.2.1 w
        rcases eq_or_lt_of_le hψ_Icc.1 with h0 | hpos
        · rw [← h0]; linarith
        · nlinarith [hψ_Icc.2, hXself_pos, hXm_coeff_pos]
    · push Not at hhit
      -- Outside ALL `closedBall 0 r₂`: `X_mod = S.X_self` and `F_mod = F_self` on a neighborhood of `w`!
      rw [hX_mod_outside w hhit]
      have hnot_all1 : ∀ j : Fin N, w ∉ (φ j).symm '' Metric.closedBall (0 : Euc 5) r₁ := fun j hmem =>
        hhit j (Set.image_mono (Metric.closedBall_subset_closedBall hr₁_lt₂.le) hmem)
      have hFmod_eq_ev : (F_mod ∘ Subtype.val : CappedInterior U → ℝ) =ᶠ[𝓝 w] (S.F_self ∘ Subtype.val) := by
        have hopen_out : IsOpen (⋂ j : Fin N, ((φ j).symm '' Metric.closedBall (0 : Euc 5) r₁)ᶜ) :=
          isOpen_iInter_of_finite fun j => (hcb1_cpt j).isClosed.isOpen_compl
        filter_upwards [hopen_out.mem_nhds (Set.mem_iInter.mpr hnot_all1)] with u hu
        change S.F_self u.1 - ∑ j : Fin N, bumpCyl j u.1 = S.F_self u.1
        have h0 : ∑ j : Fin N, bumpCyl j u.1 = 0 := Finset.sum_eq_zero fun j _ => by
          simp only [bumpCyl, u.2, ↓reduceDIte]
          exact hbumpInt_van j u (Set.mem_iInter.mp hu j)
        rw [h0, sub_zero]
      have hFmod_eq_w : F_mod w.1 = S.F_self w.1 := hFmod_eq_ev.eq_of_nhds
      have hXself_eq : S.X_self.lieDeriv (F_mod ∘ Subtype.val) w = S.X_self.lieDeriv (S.F_self ∘ Subtype.val) w :=
        congrArg (fun L => L (S.X_self.toFun w)) (mfderivReal_congr_of_eventuallyEq hFmod_eq_ev)
      rw [hXself_eq]
      refine (S.X_self_pos w).mpr fun hcrit => ?_
      have hw_crit : w ∈ Crit := ⟨hcrit, hwin, by linarith, by linarith⟩
      rw [← hp_range] at hw_crit
      rcases hw_crit with ⟨i, rfl⟩
      exact hhit i ⟨0, Metric.mem_closedBall_self (by positivity), by rw [← hφ_zero i, (φ i).left_inv (hφ_src i)]⟩
  -- Step 5: Define the intermediate subsets `A ⊆ A' ⊆ B_core ⊆ M_mod ⊆ X_hi`!
  let A : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ v - ε}
  let M_mod : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ F_mod w ≤ v - ε}
  let Core : Fin N → Set (CappedCylinder U) := fun i =>
    Subtype.val '' ((φ i).symm '' {z : Euc 5 | ‖(eSplit z).1‖ ≤ sε ∧ (eSplit z).2 = 0})
  let B_core : Set (CappedCylinder U) := A ∪ ⋃ i : Fin N, Core i
  have hCore_in_cb1 : ∀ i : Fin N, ∀ z : Euc 5, ‖(eSplit z).1‖ ≤ sε → (eSplit z).2 = 0 →
      z ∈ Metric.closedBall (0 : Euc 5) r₁ := fun i z hx hy => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 ≤ r₁ ^ 2 := by
      rw [euc5SplitEquiv_norm_sq hk5, hy, norm_zero, zero_pow two_ne_zero, add_zero]
      have h1 : ‖(eSplit z).1‖ ^ 2 ≤ sε ^ 2 := sq_le_sq' (by linarith [norm_nonneg (eSplit z).1]) hx
      rw [hsε_sq] at h1; linarith
    nlinarith [norm_nonneg z]
  -- Check `Core i ⊆ M_mod`: for `(x, 0)`, `F_mod(x, 0) = v - (‖x‖² + μ(‖x‖²)) ≤ v - 3ε/2 < v - ε`!
  have hMono_t_plus_μ : Monotone (fun t : ℝ => t + μ t) :=
    monotone_of_deriv_nonneg (fun t => (differentiableAt_id.add ((hμ_sm.differentiable (by simp)).differentiableAt)))
      fun t => by
        have h1 : HasDerivAt (fun u => u + μ u) (1 + deriv μ t) t :=
          (hasDerivAt_id t).add ((hμ_sm.differentiable (by simp)).differentiableAt.hasDerivAt)
        rw [h1.deriv]; linarith [(hμ_deriv t).1]
  have hB_M : B_core ⊆ M_mod := by
    rintro w (hwA | hwC)
    · exact ⟨hwA.1, (hF_mod_le w).trans hwA.2⟩
    · rcases Set.mem_iUnion.mp hwC with ⟨i, _, ⟨z, ⟨hx, hy⟩, rfl⟩, rfl⟩
      have hz1 : z ∈ Metric.closedBall (0 : Euc 5) r₁ := hCore_in_cb1 i z hx hy
      have hz0 : z ∈ Metric.closedBall (0 : Euc 5) r₀ := Metric.closedBall_subset_closedBall hr₁_lt.le hz1
      refine ⟨(mem_slabWindow_iff_mem_closedWallWindow S n R _).mpr
        (openWallWindow_subset_closed S.r_sm S.slabCut _ _ (hcb_safe i ⟨z, hz0, rfl⟩).1.1), ?_⟩
      rw [hF_mod_in_chart i z hz0, morseQuad_eq_pos_sub_neg]
      have hp0 : posNormSq k.1 5 z = 0 := by rw [← euc5SplitEquiv_snd_norm_sq hk5, hy, norm_zero, zero_pow two_ne_zero]
      have hn_nn : 0 ≤ negNormSq k.1 5 z := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hge := hMono_t_plus_μ hn_nn
      dsimp only [lamFn]; rw [hp0, mul_zero, add_zero, zero_sub]
      dsimp only at hge
      rw [zero_add, hμ_le0 0 le_rfl] at hge
      linarith
  have hM_Xhi : M_mod ⊆ X_hi := fun w hw => ⟨hw.1, (hF_mod_eq_b w).mp (by linarith [hw.2])⟩
  -- Retain the actual modified-height deformation, rather than its homology consequence.
  have hRetrM : ∃ ρ : X_hi → M_mod, Continuous ρ ∧
      ∀ x : X_hi, x.1 ∈ M_mod → (ρ x).1 = x.1 := by
    have hEqXhi : X_hi = {w | w ∈ slabWindow S n R ∧ F_mod w ≤ b} := by
      ext w; simp only [X_hi, Set.mem_ofPred_eq, hF_mod_eq_b]
    rw [hEqXhi]
    obtain ⟨H, _, hH₁, hHfix⟩ := (exists_wallTrapped_regular_sublevel_deformationRetract_general S heven
      hF_mod_cont hF_mod_sm hF_mod_bot hF_mod_top X_mod hX_mod_walls
      (by linarith : -(1 / 2 : ℝ) < v - ε) (by linarith : v - ε ≤ b) hb hX_mod_pos).1
    let ρ : {w | w ∈ slabWindow S n R ∧ F_mod w ≤ b} → M_mod :=
      fun x => ⟨(H (1, x)).1, hH₁ x⟩
    refine ⟨ρ, ?_, ?_⟩
    · have hc : Continuous (fun x : {w | w ∈ slabWindow S n R ∧ F_mod w ≤ b} =>
          (H (1,x)).1) :=
          continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk continuous_id))
      exact hc.subtype_mk _
    · intro x hx
      exact congrArg Subtype.val (hHfix 1 x hx)
  -- Compact pairwise-disjoint chart closed balls `K_cb1 i ⊆ CappedCylinder U`:
  let K_cb1 : Fin N → Set (CappedCylinder U) := fun i =>
    Subtype.val '' ((φ i).symm '' Metric.closedBall (0 : Euc 5) r₁)
  have hK_cb1_cpt : ∀ i, IsCompact (K_cb1 i) := fun i => (hcb1_cpt i).image continuous_subtype_val
  have hK_cb1_disj : Pairwise fun i j : Fin N => Disjoint (K_cb1 i) (K_cb1 j) := fun i j hij =>
    Set.disjoint_left.mpr fun _ ⟨w₁, hw₁, hEq₁⟩ ⟨w₂, hw₂, hEq₂⟩ =>
      Set.disjoint_left.mp (hcb_disj hij)
        (Set.image_mono (Metric.closedBall_subset_closedBall hr₁_lt.le) hw₁)
        (by
          have hww : w₁ = w₂ := Subtype.ext (hEq₁.trans hEq₂.symm)
          rw [hww]
          exact Set.image_mono (Metric.closedBall_subset_closedBall hr₁_lt.le) hw₂)
  -- Step 5C: `(B_core ⊆ M_mod)` has `IsZero` via explicit radial `y`-retraction inside each `φ i`!
  have hRetrCore : ∃ ρ : M_mod → B_core, Continuous ρ ∧
      ∀ x : M_mod, x.1 ∈ B_core → (ρ x).1 = x.1 := by
    -- Helper: `u ↦ u - μ (c + 2 * u)` is monotone for any fixed `c`!
    have hMono_y : ∀ c : ℝ, Monotone (fun u : ℝ => u - μ (c + 2 * u)) := fun c =>
      monotone_of_deriv_nonneg
        (fun u => differentiableAt_id.sub
          (((hμ_sm.differentiable (by simp)).differentiableAt).comp u (differentiableAt_const c |>.add (differentiableAt_id.const_mul 2))))
        fun u => by
          have h1 : HasDerivAt (fun s => c + 2 * s) 2 u := by
            have h := (hasDerivAt_const u c).add ((hasDerivAt_id u).const_mul 2)
            rw [zero_add, mul_one] at h
            exact h
          have h2 : HasDerivAt (fun s => μ (c + 2 * s)) (deriv μ (c + 2 * u) * 2) u :=
            ((hμ_sm.differentiable (by simp)).differentiableAt.hasDerivAt).comp u h1
          have h3 : HasDerivAt (fun s => s - μ (c + 2 * s)) (1 - deriv μ (c + 2 * u) * 2) u :=
            (hasDerivAt_id u).sub h2
          rw [h3.deriv]
          linarith [(hμ_deriv (c + 2 * u)).2]
    let yEnd (z : Euc 5) : Euc (5 - k.1) :=
      let xy := eSplit z
      if ‖xy.2‖ ^ 2 ≤ max 0 (‖xy.1‖ ^ 2 - ε) then xy.2
      else (Real.sqrt (max 0 (‖xy.1‖ ^ 2 - ε)) / ‖xy.2‖) • xy.2
    have hyEnd_scale : ∀ z : Euc 5, ∃ s ∈ Set.Icc (0 : ℝ) 1, yEnd z = s • (eSplit z).2 := fun z => by
      dsimp only [yEnd]
      by_cases h : ‖(eSplit z).2‖ ^ 2 ≤ max 0 (‖(eSplit z).1‖ ^ 2 - ε)
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [h]⟩
      · have hgt : max 0 (‖(eSplit z).1‖ ^ 2 - ε) < ‖(eSplit z).2‖ ^ 2 := lt_of_not_ge h
        have hy_pos : 0 < ‖(eSplit z).2‖ := by
          by_contra hle; push Not at hle
          have hy0 : ‖(eSplit z).2‖ = 0 := le_antisymm hle (norm_nonneg _)
          rw [hy0, zero_pow two_ne_zero] at hgt
          linarith [le_max_left (0 : ℝ) (‖(eSplit z).1‖ ^ 2 - ε)]
        refine ⟨Real.sqrt (max 0 (‖(eSplit z).1‖ ^ 2 - ε)) / ‖(eSplit z).2‖, ⟨by positivity, ?_⟩, by simp [h]⟩
        rw [div_le_one hy_pos]
        have hsq : Real.sqrt (max 0 (‖(eSplit z).1‖ ^ 2 - ε)) ^ 2 ≤ ‖(eSplit z).2‖ ^ 2 := by
          rw [Real.sq_sqrt (le_max_left _ _)]; exact hgt.le
        nlinarith [Real.sqrt_nonneg (max 0 (‖(eSplit z).1‖ ^ 2 - ε))]
    have hyEnd_cont : Continuous yEnd := by
      rw [continuous_iff_continuousAt]
      intro z₀
      by_cases hy0 : (eSplit z₀).2 = 0
      · rw [Metric.continuousAt_iff]
        intro η hη
        have hcont2 : Continuous (fun z : Euc 5 => (eSplit z).2) := continuous_snd.comp eSplit.continuous
        obtain ⟨δ', hδ', hsub⟩ := Metric.continuousAt_iff.mp (hcont2.continuousAt (x := z₀)) η hη
        refine ⟨δ', hδ', fun z hz => ?_⟩
        have hyEnd0 : yEnd z₀ = 0 := by
          rcases hyEnd_scale z₀ with ⟨s, _, hs⟩; rw [hs, hy0, smul_zero]
        rw [hyEnd0, dist_zero_right]
        rcases hyEnd_scale z with ⟨s, hsIcc, hs⟩
        rw [hs, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsIcc.1]
        have hdist := hsub hz; rw [hy0, dist_zero_right] at hdist
        calc s * ‖(eSplit z).2‖ ≤ 1 * ‖(eSplit z).2‖ := mul_le_mul_of_nonneg_right hsIcc.2 (norm_nonneg _)
          _ = ‖(eSplit z).2‖ := one_mul _
          _ < η := hdist
      · have hy_pos : 0 < ‖(eSplit z₀).2‖ := norm_pos_iff.mpr hy0
        let O : Set (Euc 5) := {z | 0 < ‖(eSplit z).2‖}
        have hO_open : IsOpen O := isOpen_lt continuous_const (continuous_norm.comp (continuous_snd.comp eSplit.continuous))
        have hEqO : ∀ z ∈ O, yEnd z =
            min 1 (Real.sqrt (max 0 (‖(eSplit z).1‖ ^ 2 - ε)) / ‖(eSplit z).2‖) • (eSplit z).2 := fun z hz => by
          have hy_p : 0 < ‖(eSplit z).2‖ := hz
          dsimp only [yEnd]
          by_cases h : ‖(eSplit z).2‖ ^ 2 ≤ max 0 (‖(eSplit z).1‖ ^ 2 - ε)
          · simp only [h, ↓reduceIte]
            have hge1 : 1 ≤ Real.sqrt (max 0 (‖(eSplit z).1‖ ^ 2 - ε)) / ‖(eSplit z).2‖ := by
              rw [one_le_div hy_p]
              have hsq : ‖(eSplit z).2‖ ^ 2 ≤ Real.sqrt (max 0 (‖(eSplit z).1‖ ^ 2 - ε)) ^ 2 := by
                rw [Real.sq_sqrt (le_max_left _ _)]; exact h
              nlinarith [Real.sqrt_nonneg (max 0 (‖(eSplit z).1‖ ^ 2 - ε))]
            rw [min_eq_left hge1, one_smul]
          · simp only [h, ↓reduceIte]
            have hlt1 : Real.sqrt (max 0 (‖(eSplit z).1‖ ^ 2 - ε)) / ‖(eSplit z).2‖ ≤ 1 := by
              rw [div_le_one hy_p]
              have hsq : Real.sqrt (max 0 (‖(eSplit z).1‖ ^ 2 - ε)) ^ 2 ≤ ‖(eSplit z).2‖ ^ 2 := by
                rw [Real.sq_sqrt (le_max_left _ _)]; exact le_of_not_ge h
              nlinarith [Real.sqrt_nonneg (max 0 (‖(eSplit z).1‖ ^ 2 - ε))]
            rw [min_eq_right hlt1]
        have hf_cont : ContinuousOn (fun z : Euc 5 =>
            min 1 (Real.sqrt (max 0 (‖(eSplit z).1‖ ^ 2 - ε)) / ‖(eSplit z).2‖) • (eSplit z).2) O := by
          have h1 : Continuous (fun z : Euc 5 => Real.sqrt (max 0 (‖(eSplit z).1‖ ^ 2 - ε))) :=
            Real.continuous_sqrt.comp (continuous_const.max (((continuous_norm.comp (continuous_fst.comp eSplit.continuous)).pow 2).sub continuous_const))
          have h2 : Continuous (fun z : Euc 5 => ‖(eSplit z).2‖) :=
            continuous_norm.comp (continuous_snd.comp eSplit.continuous)
          exact ((continuous_fst.min continuous_snd).comp_continuousOn
              ((continuousOn_const (c := (1 : ℝ))).prodMk
                (h1.continuousOn.div h2.continuousOn fun z hz => ne_of_gt hz))).smul
            (continuous_snd.comp eSplit.continuous).continuousOn
        exact (hf_cont.congr hEqO).continuousAt (hO_open.mem_nhds hy_pos)
    let retZ (t : unitInterval) (z : Euc 5) : Euc 5 :=
      eSplit.symm ((eSplit z).1, (1 - (t : ℝ)) • (eSplit z).2 + (t : ℝ) • yEnd z)
    have hretZ_cont : Continuous (Function.uncurry retZ) :=
      eSplit.symm.continuous.comp
        ((continuous_fst.comp (eSplit.continuous.comp continuous_snd)).prodMk
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
              (continuous_snd.comp (eSplit.continuous.comp continuous_snd))).add
            ((continuous_subtype_val.comp continuous_fst).smul (hyEnd_cont.comp continuous_snd))))
    have hretZ_props : ∀ (t : unitInterval) (z : Euc 5),
        negNormSq k.1 5 (retZ t z) = negNormSq k.1 5 z ∧
        posNormSq k.1 5 (retZ t z) ≤ posNormSq k.1 5 z ∧
        ‖retZ t z‖ ≤ ‖z‖ := fun t z => by
      rcases hyEnd_scale z with ⟨s, hsIcc, hs⟩
      have h1 : eSplit (retZ t z) = ((eSplit z).1, ((1 - (t : ℝ)) + (t : ℝ) * s) • (eSplit z).2) := by
        dsimp only [retZ]; rw [eSplit.apply_symm_apply, hs, smul_smul, ← add_smul]
      have hsc_Icc : (1 - (t : ℝ)) + (t : ℝ) * s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by nlinarith [t.2.1, t.2.2, hsIcc.1], by nlinarith [t.2.1, t.2.2, hsIcc.2]⟩
      have hneg : negNormSq k.1 5 (retZ t z) = negNormSq k.1 5 z := by
        rw [← euc5SplitEquiv_fst_norm_sq hk5, ← euc5SplitEquiv_fst_norm_sq hk5, h1]
      have hpos : posNormSq k.1 5 (retZ t z) ≤ posNormSq k.1 5 z := by
        rw [← euc5SplitEquiv_snd_norm_sq hk5, ← euc5SplitEquiv_snd_norm_sq hk5, h1]
        dsimp only
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsc_Icc.1, mul_pow]
        have hsq1 : ((1 - (t : ℝ)) + (t : ℝ) * s) ^ 2 ≤ 1 := by nlinarith [hsc_Icc.1, hsc_Icc.2]
        nlinarith [sq_nonneg ‖(eSplit z).2‖]
      have hnorm : ‖retZ t z‖ ≤ ‖z‖ := by
        have hsq : ‖retZ t z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
          rw [← negNormSq_add_posNormSq k.1 5, ← negNormSq_add_posNormSq k.1 5]; linarith
        nlinarith [norm_nonneg (retZ t z), norm_nonneg z]
      exact ⟨hneg, hpos, hnorm⟩
    have hretZ_fix_A : ∀ (t : unitInterval) (z : Euc 5), morseQuad k.1 5 z ≤ -ε → retZ t z = z := fun t z hq => by
      rw [euc5SplitEquiv_morseQuad hk5] at hq
      have hle : ‖(eSplit z).2‖ ^ 2 ≤ max 0 (‖(eSplit z).1‖ ^ 2 - ε) :=
        le_trans (by linarith) (le_max_right 0 _)
      have hyE : yEnd z = (eSplit z).2 := by dsimp only [yEnd]; simp [hle]
      dsimp only [retZ]
      rw [hyE, ← add_smul, sub_add_cancel, one_smul]
      exact eSplit.symm_apply_apply z
    have hretZ_fix_core : ∀ (t : unitInterval) (z : Euc 5), (eSplit z).2 = 0 → retZ t z = z := fun t z hy => by
      rcases hyEnd_scale z with ⟨s, _, hs⟩
      dsimp only [retZ]
      rw [hs, hy, smul_zero, smul_zero, smul_zero, add_zero, ← hy]
      exact eSplit.symm_apply_apply z
    -- Global retraction `H_core : unitInterval × M_mod → M_mod`!
    have hret_mem_M : ∀ (i : Fin N) (t : unitInterval) (w : M_mod) (hw : w.1 ∈ K_cb1 i),
        let wInt : CappedInterior U := ⟨w.1, by rcases hw with ⟨u, _, hEq⟩; exact hEq ▸ u.2⟩
        let z' : Euc 5 := retZ t (φ i wInt)
        ((φ i).symm z').1 ∈ M_mod := by
      intro i t w hw wInt z'
      rcases hw with ⟨u, ⟨z, hz1, rfl⟩, hEq⟩
      have hu_eq : wInt = (φ i).symm z := Subtype.ext hEq.symm
      have hφ_eq : φ i wInt = z := by
        rw [hu_eq, (φ i).right_inv (hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le hz1))]
      have hz'_1 : z' ∈ Metric.closedBall (0 : Euc 5) r₁ := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖z'‖ ≤ ‖φ i wInt‖ := (hretZ_props t (φ i wInt)).2.2
          _ = ‖z‖ := by rw [hφ_eq]
          _ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz1
      have hz'_0 : z' ∈ Metric.closedBall (0 : Euc 5) r₀ := Metric.closedBall_subset_closedBall hr₁_lt.le hz'_1
      refine ⟨(mem_slabWindow_iff_mem_closedWallWindow S n R _).mpr
        (openWallWindow_subset_closed S.r_sm S.slabCut _ _ (hcb_safe i ⟨z', hz'_0, rfl⟩).1.1), ?_⟩
      have hF1 : F_mod ((φ i).symm z').1 =
          v - negNormSq k.1 5 z' + (posNormSq k.1 5 z' - μ (negNormSq k.1 5 z' + 2 * posNormSq k.1 5 z')) := by
        rw [hF_mod_in_chart i z' hz'_0, morseQuad_eq_pos_sub_neg]; dsimp only [lamFn]; ring
      have hF0 : F_mod w.1 =
          v - negNormSq k.1 5 z + (posNormSq k.1 5 z - μ (negNormSq k.1 5 z + 2 * posNormSq k.1 5 z)) := by
        rw [← hEq, hF_mod_in_chart i z (Metric.closedBall_subset_closedBall hr₁_lt.le hz1),
          morseQuad_eq_pos_sub_neg]; dsimp only [lamFn]; ring
      have hp_eq := hretZ_props t (φ i wInt)
      rw [hφ_eq] at hp_eq
      have hneg_eq : negNormSq k.1 5 z' = negNormSq k.1 5 z := by dsimp only [z']; rw [hφ_eq]; exact hp_eq.1
      have hpos_le : posNormSq k.1 5 z' ≤ posNormSq k.1 5 z := by dsimp only [z']; rw [hφ_eq]; exact hp_eq.2.1
      have hle_y : posNormSq k.1 5 z' - μ (negNormSq k.1 5 z + 2 * posNormSq k.1 5 z') ≤
          posNormSq k.1 5 z - μ (negNormSq k.1 5 z + 2 * posNormSq k.1 5 z) :=
        hMono_y (negNormSq k.1 5 z) hpos_le
      rw [hF1, hneg_eq]
      linarith [w.2.2, hF0, hle_y]
    let HcFun : unitInterval × M_mod → M_mod := fun q =>
      if h : ∃ i : Fin N, q.2.1 ∈ K_cb1 i then
        let i := h.choose
        let hw : q.2.1 ∈ K_cb1 i := h.choose_spec
        let wInt : CappedInterior U := ⟨q.2.1, by rcases hw with ⟨u, _, hEq⟩; exact hEq ▸ u.2⟩
        ⟨((φ i).symm (retZ q.1 (φ i wInt))).1, hret_mem_M i q.1 q.2 hw⟩
      else q.2
    have hHc_eq_i : ∀ (i : Fin N) (q : unitInterval × M_mod) (hw : q.2.1 ∈ K_cb1 i),
        (HcFun q).1 = ((φ i).symm (retZ q.1 (φ i ⟨q.2.1, by rcases hw with ⟨u, _, hEq⟩; exact hEq ▸ u.2⟩))).1 := by
      intro i q hw
      have hex : ∃ j : Fin N, q.2.1 ∈ K_cb1 j := ⟨i, hw⟩
      dsimp only [HcFun]
      rw [dite_eq_left hex]
      have hij : hex.choose = i := by
        by_contra hne
        exact Set.disjoint_left.mp (hK_cb1_disj hne) hex.choose_spec hw
      subst hij; rfl
    have hHc_eq_out : ∀ (q : unitInterval × M_mod),
        (∀ i : Fin N, q.2.1 ∉ Subtype.val '' ((φ i).symm '' Metric.ball (0 : Euc 5) r₁)) →
        HcFun q = q.2 := by
      intro q hout
      dsimp only [HcFun]
      split_ifs with hex
      · let i := hex.choose
        have hw : q.2.1 ∈ K_cb1 i := hex.choose_spec
        rcases hw with ⟨u, ⟨z, hz1, rfl⟩, hEq⟩
        have hnorm_ge : r₁ ≤ ‖z‖ := by
          by_contra hlt; push Not at hlt
          exact hout i ⟨(φ i).symm z, ⟨z, by rw [Metric.mem_ball, dist_zero_right]; exact hlt, rfl⟩, hEq⟩
        have hμ0 : μ (lamFn z) = 0 := by
          apply hμ_ge2
          have hpos_nn : 0 ≤ posNormSq k.1 5 z := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hsum : ‖z‖ ^ 2 = negNormSq k.1 5 z + posNormSq k.1 5 z := (negNormSq_add_posNormSq k.1 5 z).symm
          dsimp only [lamFn]; nlinarith
        have hq_le : morseQuad k.1 5 z ≤ -ε := by
          have hF := hF_mod_in_chart i z (Metric.closedBall_subset_closedBall hr₁_lt.le hz1)
          rw [hμ0, sub_zero] at hF
          linarith [q.2.2.2, hEq ▸ hF]
        have hφ_eq : φ i ⟨q.2.1, by rw [← hEq]; exact ((φ i).symm z).2⟩ = z := by
          have : (⟨q.2.1, by rw [← hEq]; exact ((φ i).symm z).2⟩ : CappedInterior U) = (φ i).symm z :=
            Subtype.ext hEq.symm
          rw [this, (φ i).right_inv (hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le hz1))]
        apply Subtype.ext
        change ((φ i).symm (retZ q.1 _)).1 = q.2.1
        rw [hφ_eq, hretZ_fix_A q.1 z hq_le, hEq]
      · rfl
    have hHc_cont : Continuous HcFun := by
      -- Cover `unitInterval × M_mod` by `N + 1` closed sets: `C_out` (complement of open balls) and `C_i` (`K_cb1 i`)!
      let U_ball : Fin N → Set (CappedCylinder U) := fun i =>
        Subtype.val '' ((φ i).symm '' Metric.ball (0 : Euc 5) r₁)
      have hU_ball_open : ∀ i : Fin N, IsOpen (U_ball i) := fun i => by
        have h1 : IsOpen ((φ i).symm '' Metric.ball (0 : Euc 5) r₁) := by
          have hsub : Metric.ball (0 : Euc 5) r₁ ⊆ (φ i).target :=
            Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall hr₁_lt.le).trans (hcb_tgt i))
          have hEq : (φ i).symm '' Metric.ball (0 : Euc 5) r₁ = (φ i).source ∩ (φ i) ⁻¹' Metric.ball (0 : Euc 5) r₁ := by
            ext w; constructor
            · rintro ⟨z, hz, rfl⟩
              exact ⟨(φ i).map_target (hsub hz), by rw [Set.mem_preimage, (φ i).right_inv (hsub hz)]; exact hz⟩
            · rintro ⟨hw_src, hw_b⟩
              exact ⟨φ i w, hw_b, (φ i).left_inv hw_src⟩
          rw [hEq]
          exact (φ i).continuousOn.isOpen_inter_preimage (φ i).open_source Metric.isOpen_ball
        exact (isOpen_cappedInterior U).isOpenEmbedding_subtypeVal.isOpenMap _ h1
      let C_cover : Fin (N + 1) → Set (unitInterval × M_mod) :=
        Fin.cons {q | ∀ i : Fin N, q.2.1 ∉ U_ball i} (fun i => {q | q.2.1 ∈ K_cb1 i})
      have hC_closed : ∀ idx : Fin (N + 1), IsClosed (C_cover idx) :=
        Fin.cases (by
          change IsClosed {q : unitInterval × M_mod | ∀ i : Fin N, q.2.1 ∉ U_ball i}
          have hEq : {q : unitInterval × M_mod | ∀ i : Fin N, q.2.1 ∉ U_ball i} =
              ⋂ i : Fin N, (fun q : unitInterval × M_mod => q.2.1) ⁻¹' (U_ball i)ᶜ := by ext q; simp
          rw [hEq]
          exact isClosed_iInter fun i =>
            (hU_ball_open i).isClosed_compl.preimage (continuous_subtype_val.comp continuous_snd))
          (fun i => (hK_cb1_cpt i).isClosed.preimage (continuous_subtype_val.comp continuous_snd))
      have hC_cov : (⋃ idx : Fin (N + 1), C_cover idx) = Set.univ := by
        ext q; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        by_cases h : ∃ i : Fin N, q.2.1 ∈ U_ball i
        · rcases h with ⟨i, hi⟩
          refine ⟨i.succ, ?_⟩
          rcases hi with ⟨u, ⟨z, hz, rfl⟩, hEq⟩
          exact ⟨(φ i).symm z, ⟨z, Metric.ball_subset_closedBall hz, rfl⟩, hEq⟩
        · push Not at h; exact ⟨0, h⟩
      refine continuous_of_fin_closed_cover hC_closed hC_cov (Fin.cases ?_ fun i => ?_)
      · exact continuous_snd.continuousOn.congr fun q hq => hHc_eq_out q hq
      · rw [continuousOn_iff_continuous_domRestrict]
        apply continuous_induced_rng.mpr
        let dom_i := C_cover i.succ
        let toInt : dom_i → CappedInterior U := fun q =>
          ⟨q.1.2.1, by rcases q.2 with ⟨u, _, hEq⟩; exact hEq ▸ u.2⟩
        have htoInt_cont : Continuous toInt :=
          continuous_induced_rng.mpr (show Continuous (fun q : dom_i => q.1.2.1) from
            continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
        have hφ_cont : Continuous (fun q : dom_i => φ i (toInt q)) :=
          (φ i).continuousOn.comp_continuous htoInt_cont fun q => by
            rcases q.2 with ⟨u, hu, hEq⟩
            have : toInt q = u := Subtype.ext hEq.symm
            rw [this]
            exact hcb_src i (Set.image_mono (Metric.closedBall_subset_closedBall hr₁_lt.le) hu)
        have hret_cont : Continuous (fun q : dom_i => retZ q.1.1 (φ i (toInt q))) :=
          hretZ_cont.comp ((continuous_fst.comp continuous_subtype_val).prodMk hφ_cont)
        have hsymm_cont : Continuous (fun q : dom_i => ((φ i).symm (retZ q.1.1 (φ i (toInt q)))).1) :=
          continuous_subtype_val.comp ((φ i).continuousOn_symm.comp_continuous hret_cont fun q => by
            rcases q.2 with ⟨u, ⟨z, hz1, rfl⟩, hEq⟩
            have h1 : toInt q = (φ i).symm z := Subtype.ext hEq.symm
            have h2 : φ i (toInt q) = z := by
              rw [h1, (φ i).right_inv (hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le hz1))]
            have hle : ‖retZ q.1.1 (φ i (toInt q))‖ ≤ r₀ := by
              calc ‖retZ q.1.1 (φ i (toInt q))‖ ≤ ‖φ i (toInt q)‖ := (hretZ_props _ _).2.2
                _ = ‖z‖ := by rw [h2]
                _ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz1
                _ ≤ r₀ := hr₁_lt.le
            exact hcb_tgt i (by rw [Metric.mem_closedBall, dist_zero_right]; exact hle))
        exact hsymm_cont.congr fun q => (hHc_eq_i i q.1 q.2).symm
    let Hc : C(unitInterval × M_mod, M_mod) := ⟨HcFun, hHc_cont⟩
    have hHc0 : ∀ x : M_mod, Hc (0, x) = x := fun x => by
      apply Subtype.ext
      by_cases h : ∃ i : Fin N, x.1 ∈ K_cb1 i
      · rcases h with ⟨i, hw⟩
        rw [show (Hc (0, x)).1 = (HcFun (0, x)).1 from rfl, hHc_eq_i i (0, x) hw]
        rcases hw with ⟨u, ⟨z, hz1, rfl⟩, hEq⟩
        have h1 : (⟨x.1, by rw [← hEq]; exact ((φ i).symm z).2⟩ : CappedInterior U) = (φ i).symm z :=
          Subtype.ext hEq.symm
        have h2 : φ i ⟨x.1, by rw [← hEq]; exact ((φ i).symm z).2⟩ = z := by
          rw [h1, (φ i).right_inv (hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le hz1))]
        rw [h2]
        have hret0 : retZ 0 z = z := by
          dsimp only [retZ]
          change eSplit.symm ((eSplit z).1, (1 - (0 : ℝ)) • (eSplit z).2 + (0 : ℝ) • yEnd z) = z
          rw [sub_zero, one_smul, zero_smul, add_zero]
          exact eSplit.symm_apply_apply z
        rw [hret0, hEq]
      · change (HcFun (0, x)).1 = x.1; dsimp only [HcFun]; rw [dite_eq_right h]
    have hHc1 : ∀ x : M_mod, (Hc (1, x)).1 ∈ B_core := fun x => by
      by_cases h : ∃ i : Fin N, x.1 ∈ K_cb1 i
      · rcases h with ⟨i, hw⟩
        rw [show (Hc (1, x)).1 = (HcFun (1, x)).1 from rfl, hHc_eq_i i (1, x) hw]
        rcases hw with ⟨u, ⟨z, hz1, rfl⟩, hEq⟩
        have h1 : (⟨x.1, by rw [← hEq]; exact ((φ i).symm z).2⟩ : CappedInterior U) = (φ i).symm z :=
          Subtype.ext hEq.symm
        have h2 : φ i ⟨x.1, by rw [← hEq]; exact ((φ i).symm z).2⟩ = z := by
          rw [h1, (φ i).right_inv (hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le hz1))]
        rw [h2]
        let z1 : Euc 5 := retZ 1 z
        have hz1_eq : eSplit z1 = ((eSplit z).1, yEnd z) := by
          dsimp only [z1, retZ]
          change eSplit (eSplit.symm ((eSplit z).1, (1 - (1 : ℝ)) • (eSplit z).2 + (1 : ℝ) • yEnd z)) = _
          rw [eSplit.apply_symm_apply, sub_self, zero_smul, zero_add, one_smul]
        by_cases hx_le : ‖(eSplit z).1‖ ^ 2 ≤ ε
        · -- Lands in `Core i`!
          right; refine Set.mem_iUnion.mpr ⟨i, (φ i).symm z1, ⟨z1, ⟨?_, ?_⟩, rfl⟩, rfl⟩
          · rw [hz1_eq]; dsimp only
            have : ‖(eSplit z).1‖ ^ 2 ≤ sε ^ 2 := by rw [hsε_sq]; exact hx_le
            nlinarith [norm_nonneg (eSplit z).1]
          · rw [hz1_eq]; dsimp only [yEnd]
            have hm : max 0 (‖(eSplit z).1‖ ^ 2 - ε) = 0 := max_eq_left (by linarith)
            rw [hm, Real.sqrt_zero, zero_div, zero_smul]
            split_ifs with hle
            · exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (eSplit z).2]) (norm_nonneg _))
            · rfl
        · -- `‖x‖² > ε`: lands in `A` (`F_self ≤ v - ε`)!
          left
          have hz1_0 : z1 ∈ Metric.closedBall (0 : Euc 5) r₀ := by
            rw [Metric.mem_closedBall, dist_zero_right]
            calc ‖z1‖ ≤ ‖z‖ := (hretZ_props 1 z).2.2
              _ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz1
              _ ≤ r₀ := hr₁_lt.le
          refine ⟨(mem_slabWindow_iff_mem_closedWallWindow S n R _).mpr
            (openWallWindow_subset_closed S.r_sm S.slabCut _ _ (hcb_safe i ⟨z1, hz1_0, rfl⟩).1.1), ?_⟩
          rw [hφ_quad i z1 (hcb_tgt i hz1_0), euc5SplitEquiv_morseQuad hk5, hz1_eq]
          dsimp only
          have hm : max 0 (‖(eSplit z).1‖ ^ 2 - ε) = ‖(eSplit z).1‖ ^ 2 - ε := max_eq_right (by linarith)
          have hy_sq : ‖yEnd z‖ ^ 2 ≤ ‖(eSplit z).1‖ ^ 2 - ε := by
            dsimp only [yEnd]; rw [hm]
            split_ifs with hle
            · exact hle
            · have hy_pos : 0 < ‖(eSplit z).2‖ := by
                by_contra h0; push Not at h0
                have : ‖(eSplit z).2‖ = 0 := le_antisymm h0 (norm_nonneg _)
                rw [this, zero_pow two_ne_zero] at hle; linarith
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow, div_pow,
                Real.sq_sqrt (by linarith), div_mul_cancel₀ _ (pow_ne_zero 2 hy_pos.ne')]
          linarith
      · -- Outside `⋃ K_cb1`: `F_mod x = S.F_self x ≤ v - ε`, so `x ∈ A ⊆ B_core`!
        left
        have hEq_F : F_mod x.1 = S.F_self x.1 := by
          dsimp only [F_mod]
          have h0 : ∑ i : Fin N, bumpCyl i x.1 = 0 := Finset.sum_eq_zero fun i _ => by
            dsimp only [bumpCyl]; split_ifs with hint
            · exact hbumpInt_van i ⟨x.1, hint⟩ fun hmem => h ⟨i, ⟨x.1, hint⟩, hmem, rfl⟩
            · rfl
          rw [h0, sub_zero]
        have hfix : Hc (1, x) = x := by
          apply Subtype.ext; change (HcFun (1, x)).1 = x.1; dsimp only [HcFun]; rw [dite_eq_right h]
        rw [hfix]; exact ⟨x.2.1, by linarith [x.2.2]⟩
    have hHcfix : ∀ t (x : M_mod), x.1 ∈ B_core → Hc (t, x) = x := fun t x hxB => by
      apply Subtype.ext
      by_cases h : ∃ i : Fin N, x.1 ∈ K_cb1 i
      · rcases h with ⟨i, hw⟩
        rw [show (Hc (t, x)).1 = (HcFun (t, x)).1 from rfl, hHc_eq_i i (t, x) hw]
        rcases hw with ⟨u, ⟨z, hz1, rfl⟩, hEq⟩
        have h1 : (⟨x.1, by rw [← hEq]; exact ((φ i).symm z).2⟩ : CappedInterior U) = (φ i).symm z :=
          Subtype.ext hEq.symm
        have h2 : φ i ⟨x.1, by rw [← hEq]; exact ((φ i).symm z).2⟩ = z := by
          rw [h1, (φ i).right_inv (hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le hz1))]
        rw [h2]
        rcases hxB with hxA | hxC
        · have hq : morseQuad k.1 5 z ≤ -ε := by
            have hF := hφ_quad i z (hcb_tgt i (Metric.closedBall_subset_closedBall hr₁_lt.le hz1))
            linarith [hxA.2, hEq ▸ hF]
          rw [hretZ_fix_A t z hq, hEq]
        · rcases Set.mem_iUnion.mp hxC with ⟨j, _, ⟨z', ⟨hx', hy'⟩, rfl⟩, hEq'⟩
          have hji : j = i := by
            by_contra hne
            have hmj : ((φ j).symm z').1 ∈ K_cb1 j := ⟨(φ j).symm z', ⟨z', hCore_in_cb1 j z' hx' hy', rfl⟩, rfl⟩
            have hmi : ((φ i).symm z).1 ∈ K_cb1 i := ⟨(φ i).symm z, ⟨z, hz1, rfl⟩, rfl⟩
            rw [hEq', ← hEq] at hmj
            exact Set.disjoint_left.mp (hK_cb1_disj hne) hmj hmi
          subst hji
          have hzz : z' = z := by
            have hu : (φ j).symm z' = (φ j).symm z := Subtype.ext (hEq'.trans hEq.symm)
            exact (φ j).symm.injOn (hcb_tgt j (Metric.closedBall_subset_closedBall hr₁_lt.le (hCore_in_cb1 j z' hx' hy')))
              (hcb_tgt j (Metric.closedBall_subset_closedBall hr₁_lt.le hz1)) hu
          rw [← hzz, hretZ_fix_core t z' hy', hzz, hEq]
      · change (HcFun (t, x)).1 = x.1; dsimp only [HcFun]; rw [dite_eq_right h]
    let ρ : M_mod → B_core := fun x => ⟨(Hc (1,x)).1, hHc1 x⟩
    refine ⟨ρ, ?_, ?_⟩
    · have hc : Continuous (fun x : M_mod => (Hc (1,x)).1) :=
          continuous_subtype_val.comp (Hc.continuous.comp (continuous_const.prodMk continuous_id))
      exact hc.subtype_mk _
    · intro x hx
      exact congrArg Subtype.val (hHcfix 1 x hx)
  -- Express the core subsets in terms of the actual disk embeddings.
  let z0 : DiffTop.unitDisk (5 - k.1) := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hCore_eq : ∀ i : Fin N, Core i =
      Set.range (fun u : DiffTop.unitDisk k.1 => (handleMap i (u, z0)).1) := by
    intro i
    ext w; constructor
    · rintro ⟨_, ⟨z, ⟨hx, hy⟩, rfl⟩, rfl⟩
      let u : DiffTop.unitDisk k.1 := ⟨sε⁻¹ • (eSplit z).1, by
        rw [DiffTop.unitDisk, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hsε_pos), inv_mul_le_iff₀ hsε_pos, mul_one]
        exact hx⟩
      refine ⟨u, ?_⟩
      have hz : eSplit.symm (sε • u.1, sε • z0.1) = z := by
        change eSplit.symm (sε • (sε⁻¹ • (eSplit z).1), sε • (0 : Euc (5 - k.1))) = z
        rw [smul_smul, mul_inv_cancel₀ hsε_pos.ne', one_smul, smul_zero, ← hy,
          eSplit.symm_apply_apply]
      change ((φ i).symm (eSplit.symm (sε • u.1, sε • z0.1))).1 = ((φ i).symm z).1
      rw [hz]
    · rintro ⟨u, rfl⟩
      let z := eSplit.symm (sε • u.1, sε • z0.1)
      refine ⟨(φ i).symm z, ⟨z, ⟨?_, ?_⟩, rfl⟩, rfl⟩
      · change ‖(eSplit (eSplit.symm (sε • u.1, sε • z0.1))).1‖ ≤ sε
        rw [eSplit.apply_symm_apply]
        change ‖sε • u.1‖ ≤ sε
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsε_pos]
        have hu : ‖u.1‖ ≤ 1 := by
          have h : u.1 ∈ Metric.closedBall (0 : Euc k.1) 1 := u.2
          rwa [Metric.mem_closedBall, dist_zero_right] at h
        exact mul_le_of_le_one_right hsε_pos.le hu
      · change (eSplit (eSplit.symm (sε • u.1, sε • z0.1))).2 = 0
        rw [eSplit.apply_symm_apply]
        exact smul_zero _
  have hB_eq : B_core =
      ({w | w ∈ slabWindow S n R ∧ S.F_self w ≤ v - ε} : Set (CappedCylinder U)) ∪
      ⋃ i, Set.range (fun u : DiffTop.unitDisk k.1 => (handleMap i (u, z0)).1) := by
    unfold B_core A
    simp_rw [hCore_eq]
  refine ⟨N, ε, handleMap, hε_pos, by linarith, by linarith,
    hhandle_emb, hhandle_disj, hhandle_win, hhandle_centers, ?_, ?_⟩
  · intro i u
    let z := eSplit.symm (sε • u.1, sε • z0.1)
    have hz0 : z ∈ Metric.closedBall (0 : Euc 5) r₀ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hhandle_norm (u,z0)).trans hr₁_lt.le
    change S.F_self ((φ i).symm z).1 = _
    rw [hφ_quad i z (hcb_tgt i hz0), euc5SplitEquiv_morseQuad hk5]
    dsimp only [z]
    rw [eSplit.apply_symm_apply]
    change v + (‖sε • (0 : Euc (5 - k.1))‖ ^ 2 - ‖sε • u.1‖ ^ 2) = _
    rw [smul_zero, norm_zero, zero_pow two_ne_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hsε_pos,
      mul_pow, hsε_sq]
    ring
  · dsimp only
    rw [← hB_eq]
    obtain ⟨ρ, hρ, hρfix⟩ := hRetrM
    obtain ⟨π, hπ, hπfix⟩ := hRetrCore
    refine ⟨hB_M.trans hM_Xhi, π ∘ ρ, hπ.comp hρ, ?_⟩
    intro x hx
    have hρ_eq := hρfix x (hB_M hx)
    have hρ_mem : (ρ x).1 ∈ B_core := by rw [hρ_eq]; exact hx
    exact (hπfix (ρ x) hρ_mem).trans hρ_eq

#print axioms exists_w2_singleLevel_core_attachment

end Poincare4DModern.Outer
