import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5M2Push_02_Stage1RibbonPush
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09B1_CrossGeneric4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #64 — Frontier #2 M2 Prover (Module 3A): Fixed-Compact Smooth Cutoff & Self-Transversality Engine

Provides the base-independent fixed-compact collar-shear tools needed for Stage 2 of M2
(`W₁ → W'`, fixing `K_fix l := K_body l ∪ {(pre.x_sym l).1}` on an open neighborhood `V_fix`
and `{bandStart l ≤ ‖p.1‖}` verbatim):
1. `C⁰`/`C¹` compactness & `collarShearDisc` transverse stability wrappers
   (`swarmV5M2_compact_avoid_closed_of_c0_small`, `swarmV5M2_compact_compl_disjoint_of_c0_small`,
    `swarmV5M2_compact_dist_small_of_c0_small`, `swarmV5M2_transverse_open_c1_compact`,
    `swarmV5M2_collar_stability_{sphere,disc,self}`);
2. `swarmV5M2_smoothCutoff_avoid_compact`: `C^∞` `[0,1]`-valued bump `1 - ∏ (1 - radialBump2D ...)`
   equal to `1` on an open neighborhood of compact `K_move ⊆ ball 0 R \ K_fix` and `0` on an open
   neighborhood `V_fix ⊇ K_fix` and `{r₀ < ‖u‖}` (`r₀ < R`), with globally bounded `‖fderiv ℝ χ‖`.

All declarations use strictly `[propext, Classical.choice, Quot.sound]` with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

section FixedCompactAux

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

theorem swarmV5M2_fderiv_smul_const_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (c : F) (x : E) :
    ‖fderiv ℝ (fun y => f y • c) x‖ ≤ ‖fderiv ℝ f x‖ * ‖c‖ := by
  have hd : HasFDerivAt (fun y => f y • c) ((fderiv ℝ f x).smulRight c) x :=
    (hf.differentiable (by simp) x).hasFDerivAt.smul_const c
  rw [hd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => ?_
  simp only [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
  calc |fderiv ℝ f x v| * ‖c‖
      ≤ (‖fderiv ℝ f x‖ * ‖v‖) * ‖c‖ :=
        mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using (fderiv ℝ f x).le_opNorm v) (norm_nonneg c)
    _ = ‖fderiv ℝ f x‖ * ‖c‖ * ‖v‖ := by ring

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
theorem swarmV5M2_compact_avoid_closed_of_c0_small {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {F : A × Euc 2 → M} (hF : Continuous F) {Z : Set M} (hZ : IsClosed Z)
    (hdisj : ∀ a : A, F (a, 0) ∉ Z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : A, ∀ v : Euc 2, ‖v‖ < ε → F (a, v) ∉ Z := by
  classical
  have hopen : IsOpen (F ⁻¹' Zᶜ) := hZ.isOpen_compl.preimage hF
  have hpt : ∀ a : A, ∃ U : Set A, IsOpen U ∧ a ∈ U ∧ ∃ r : ℝ, 0 < r ∧
      ∀ a' ∈ U, ∀ v : Euc 2, ‖v‖ < r → F (a', v) ∉ Z := by
    intro a
    have hmem : F ⁻¹' Zᶜ ∈ 𝓝 (a, (0 : Euc 2)) := hopen.mem_nhds (hdisj a)
    rw [nhds_prod_eq] at hmem
    obtain ⟨U, hU, V, hV, hsub⟩ := Filter.mem_prod_iff.mp hmem
    obtain ⟨W, hW_sub, hW_open, haW⟩ := _root_.mem_nhds_iff.mp hU
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hV
    exact ⟨W, hW_open, haW, r, hr_pos, fun a' ha' v hv => hsub ⟨hW_sub ha', hr_sub (mem_ball_zero_iff.mpr hv)⟩⟩
  choose U hU_open haU r hr_pos hr_spec using hpt
  obtain ⟨t, ht_cov⟩ := (isCompact_univ : IsCompact (Set.univ : Set A)).elim_finite_subcover U hU_open
    (fun a _ => mem_iUnion.mpr ⟨a, haU a⟩)
  by_cases hne : t.Nonempty
  · let ε := t.inf' hne r
    refine ⟨ε, (Finset.lt_inf'_iff hne).mpr fun a _ => hr_pos a, fun a v hv => ?_⟩
    rcases mem_iUnion₂.mp (ht_cov (Set.mem_univ a)) with ⟨b, hbt, haU'⟩
    exact hr_spec b a haU' v (lt_of_lt_of_le hv (Finset.inf'_le _ hbt))
  · refine ⟨1, zero_lt_one, fun a _ _ => ?_⟩
    rcases mem_iUnion₂.mp (ht_cov (Set.mem_univ a)) with ⟨b, hbt, _⟩
    exact False.elim (hne ⟨b, hbt⟩)

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
theorem swarmV5M2_compact_compl_disjoint_of_c0_small {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B]
    {F₁ : A × Euc 2 → M} {F₂ : B × Euc 2 → M}
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    {C : Set (A × B)} (hC : IsCompact C)
    (hne : ∀ z ∈ C, F₁ (z.1, 0) ≠ F₂ (z.2, 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ C, ∀ v₁ v₂ : Euc 2, ‖v₁‖ < ε → ‖v₂‖ < ε → F₁ (z.1, v₁) ≠ F₂ (z.2, v₂) := by
  classical
  let G₁ : (A × B) × Euc4 → M := fun q => F₁ (q.1.1, euc4FstCLM q.2)
  let G₂ : (A × B) × Euc4 → M := fun q => F₂ (q.1.2, euc4SndCLM q.2)
  have hG₁ : Continuous G₁ :=
    hF₁.comp ((continuous_fst.comp continuous_fst).prodMk (euc4FstCLM.continuous.comp continuous_snd))
  have hG₂ : Continuous G₂ :=
    hF₂.comp ((continuous_snd.comp continuous_fst).prodMk (euc4SndCLM.continuous.comp continuous_snd))
  have hopen : IsOpen {q : (A × B) × Euc4 | G₁ q ≠ G₂ q} := (isClosed_eq hG₁ hG₂).isOpen_compl
  have hpt : ∀ z : C, ∃ U : Set (A × B), IsOpen U ∧ z.1 ∈ U ∧ ∃ r : ℝ, 0 < r ∧
      ∀ z' ∈ U, ∀ v₁ v₂ : Euc 2, ‖v₁‖ < r → ‖v₂‖ < r → F₁ (z'.1, v₁) ≠ F₂ (z'.2, v₂) := by
    intro z
    have h0 : G₁ (z.1, 0) ≠ G₂ (z.1, 0) := by
      dsimp only [G₁, G₂]; rw [map_zero, map_zero]; exact hne z.1 z.2
    have hmem : {q : (A × B) × Euc4 | G₁ q ≠ G₂ q} ∈ 𝓝 (z.1, (0 : Euc4)) := hopen.mem_nhds h0
    rw [nhds_prod_eq] at hmem
    obtain ⟨U, hU, V, hV, hsub⟩ := Filter.mem_prod_iff.mp hmem
    obtain ⟨W, hW_sub, hW_open, hzW⟩ := _root_.mem_nhds_iff.mp hU
    obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨W, hW_open, hzW, r / 2, half_pos hr, fun z' hz' v₁ v₂ hv₁ hv₂ => ?_⟩
    have hnorm4 : ‖euc2ProdToEuc4 (v₁, v₂)‖ < r := by
      have hsq : ‖euc2ProdToEuc4 (v₁, v₂)‖ ^ 2 = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
      nlinarith [norm_nonneg (euc2ProdToEuc4 (v₁, v₂)), norm_nonneg v₁, norm_nonneg v₂]
    have hres : G₁ (z', euc2ProdToEuc4 (v₁, v₂)) ≠ G₂ (z', euc2ProdToEuc4 (v₁, v₂)) :=
      hsub ⟨hW_sub hz', hr_sub (mem_ball_zero_iff.mpr hnorm4)⟩
    have hfst : euc4FstCLM (euc2ProdToEuc4 (v₁, v₂)) = v₁ := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (v₁, v₂))).1 = v₁; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : euc4SndCLM (euc2ProdToEuc4 (v₁, v₂)) = v₂ := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (v₁, v₂))).2 = v₂; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    simpa [G₁, G₂, hfst, hsnd] using hres
  choose U hU_open hzU r hr_pos hr_spec using hpt
  obtain ⟨t, ht_cov⟩ := hC.elim_finite_subcover (fun z : C => U z) (fun z => hU_open z)
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩)
  by_cases hne_t : t.Nonempty
  · let ε := t.inf' hne_t r
    refine ⟨ε, (Finset.lt_inf'_iff hne_t).mpr fun z _ => hr_pos z, fun z hz v₁ v₂ hv₁ hv₂ => ?_⟩
    rcases mem_iUnion₂.mp (ht_cov hz) with ⟨b, hbt, hzU'⟩
    exact hr_spec b z hzU' v₁ v₂ (lt_of_lt_of_le hv₁ (Finset.inf'_le _ hbt))
      (lt_of_lt_of_le hv₂ (Finset.inf'_le _ hbt))
  · refine ⟨1, zero_lt_one, fun z hz _ _ _ _ => ?_⟩
    rcases mem_iUnion₂.mp (ht_cov hz) with ⟨b, hbt, _⟩
    exact False.elim (hne_t ⟨b, hbt⟩)

omit [SecondCountableTopology M] in
theorem swarmV5M2_disc_extMap_core_eq {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (x : ClosedD2) :
    D.extMap (euc2ProdToEuc4 (x.1, 0)) = D.core x :=
  D.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)

omit [SecondCountableTopology M] in
theorem swarmV5M2_transverse_open_c1_compact
    (orient : SmoothOrientation4D M)
    {F : Euc4 → M} (hF : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F)
    {P : Set (ClosedD2 × ClosedD2)} (hP : IsCompact P)
    (htr : ∀ p ∈ P, IsManifoldTransverseAt 4
      (fun u => F (euc2ProdToEuc4 (u, 0))) (fun v => F (euc2ProdToEuc4 (v, 0))) p.1.1 p.2.1) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (ψ : Euc 2 → Euc 2), ContDiff ℝ ∞ ψ →
        (∀ u : Euc 2, ‖ψ u‖ < ε ∧ ‖fderiv ℝ ψ u‖ < ε) →
        ∀ p ∈ P, IsManifoldTransverseAt 4
          (fun u => F (euc2ProdToEuc4 (u, ψ u)))
          (fun v => F (euc2ProdToEuc4 (v, ψ v))) p.1.1 p.2.1 := by
  classical
  have hpt : ∀ p : P, ∃ U : Set (ClosedD2 × ClosedD2), IsOpen U ∧ p.1 ∈ U ∧ ∃ ε_p : ℝ, 0 < ε_p ∧
      ∀ (ψ : Euc 2 → Euc 2), ContDiff ℝ ∞ ψ →
        (∀ u : Euc 2, ‖ψ u‖ < ε_p ∧ ‖fderiv ℝ ψ u‖ < ε_p) →
        ∀ q ∈ U, IsManifoldTransverseAt 4
          (fun u => F (euc2ProdToEuc4 (u, ψ u)))
          (fun v => F (euc2ProdToEuc4 (v, ψ v))) q.1.1 q.2.1 := by
    intro p
    by_cases hEq : F (euc2ProdToEuc4 (p.1.1.1, 0)) = F (euc2ProdToEuc4 (p.1.2.1, 0))
    · have hsgn_ne : manifoldTransverseSign4D orient
          (fun u => F (euc2ProdToEuc4 (u, 0))) (fun v => F (euc2ProdToEuc4 (v, 0))) p.1.1.1 p.1.2.1 ≠ 0 :=
        (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mpr (htr p.1 p.2)
      obtain ⟨ρ, ε_st, hρ_pos, hε_st_pos, hstab⟩ :=
        local_manifold_transverse_stability_normal_pert orient orient.chartSign_locallyConstant
          hF hF hEq hsgn_ne
      let U : Set (ClosedD2 × ClosedD2) :=
        {q | q.1.1 ∈ Metric.ball p.1.1.1 ρ ∧ q.2.1 ∈ Metric.ball p.1.2.1 ρ}
      have hU_open : IsOpen U :=
        (Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_fst)).inter
          (Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_snd))
      refine ⟨U, hU_open, ⟨Metric.mem_ball_self hρ_pos, Metric.mem_ball_self hρ_pos⟩, ε_st, hε_st_pos,
        fun ψ hψ hψ_bd q hq hqEq => ?_⟩
      obtain ⟨p_u, _, _, _, hp_sgn, hp_uniq⟩ :=
        hstab ψ ψ hψ hψ (fun u _ => hψ_bd u) (fun v _ => hψ_bd v)
      have hqp : (q.1.1, q.2.1) = p_u :=
        hp_uniq (q.1.1, q.2.1) (Metric.ball_subset_closedBall hq.1) (Metric.ball_subset_closedBall hq.2) hqEq
      have hsgn_q : manifoldTransverseSign4D orient
          (fun u => F (euc2ProdToEuc4 (u, ψ u))) (fun v => F (euc2ProdToEuc4 (v, ψ v))) q.1.1 q.2.1 ≠ 0 := by
        have h1 : p_u.1 = q.1.1 := congrArg Prod.fst hqp.symm
        have h2 : p_u.2 = q.2.1 := congrArg Prod.snd hqp.symm
        rw [← h1, ← h2, hp_sgn]; exact hsgn_ne
      exact ((manifoldTransverseSign4D_ne_zero_iff_transverse orient hqEq).mp hsgn_q) hqEq
    · let G₁ : (ClosedD2 × ClosedD2) × Euc4 → M := fun r => F (euc2ProdToEuc4 (r.1.1.1, euc4FstCLM r.2))
      let G₂ : (ClosedD2 × ClosedD2) × Euc4 → M := fun r => F (euc2ProdToEuc4 (r.1.2.1, euc4SndCLM r.2))
      have hG₁ : Continuous G₁ := hF.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        (((continuous_subtype_val.comp continuous_fst).comp continuous_fst).prodMk
          (euc4FstCLM.continuous.comp continuous_snd)))
      have hG₂ : Continuous G₂ := hF.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        (((continuous_subtype_val.comp continuous_snd).comp continuous_fst).prodMk
          (euc4SndCLM.continuous.comp continuous_snd)))
      have hopen : IsOpen {r : (ClosedD2 × ClosedD2) × Euc4 | G₁ r ≠ G₂ r} := (isClosed_eq hG₁ hG₂).isOpen_compl
      have h0 : G₁ (p.1, 0) ≠ G₂ (p.1, 0) := by
        dsimp only [G₁, G₂]; rw [map_zero, map_zero]; exact hEq
      have hmem : {r : (ClosedD2 × ClosedD2) × Euc4 | G₁ r ≠ G₂ r} ∈ 𝓝 (p.1, (0 : Euc4)) := hopen.mem_nhds h0
      rw [nhds_prod_eq] at hmem
      obtain ⟨U0, hU0, V, hV, hsub⟩ := Filter.mem_prod_iff.mp hmem
      obtain ⟨U, hU_sub, hU_open, hpU⟩ := _root_.mem_nhds_iff.mp hU0
      obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hV
      refine ⟨U, hU_open, hpU, r / 2, half_pos hr, fun ψ _ hψ_bd q hq hqEq => False.elim ?_⟩
      have hnorm4 : ‖euc2ProdToEuc4 (ψ q.1.1, ψ q.2.1)‖ < r := by
        have hsq : ‖euc2ProdToEuc4 (ψ q.1.1, ψ q.2.1)‖ ^ 2 = ‖ψ q.1.1‖ ^ 2 + ‖ψ q.2.1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
        have h1 := (hψ_bd q.1.1).1; have h2 := (hψ_bd q.2.1).1
        nlinarith [norm_nonneg (euc2ProdToEuc4 (ψ q.1.1, ψ q.2.1)), norm_nonneg (ψ q.1.1), norm_nonneg (ψ q.2.1)]
      have hres : G₁ (q, euc2ProdToEuc4 (ψ q.1.1, ψ q.2.1)) ≠ G₂ (q, euc2ProdToEuc4 (ψ q.1.1, ψ q.2.1)) :=
        hsub ⟨hU_sub hq, hr_sub (mem_ball_zero_iff.mpr hnorm4)⟩
      have hfst : euc4FstCLM (euc2ProdToEuc4 (ψ q.1.1, ψ q.2.1)) = ψ q.1.1 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (ψ q.1.1, ψ q.2.1))).1 = ψ q.1.1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hsnd : euc4SndCLM (euc2ProdToEuc4 (ψ q.1.1, ψ q.2.1)) = ψ q.2.1 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (ψ q.1.1, ψ q.2.1))).2 = ψ q.2.1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact (by simpa [G₁, G₂, hfst, hsnd] using hres : F (euc2ProdToEuc4 (q.1.1, ψ q.1.1)) ≠
        F (euc2ProdToEuc4 (q.2.1, ψ q.2.1))) hqEq
  choose U hU_open hpU ε_p hε_p hspec using hpt
  obtain ⟨t, ht_cov⟩ := hP.elim_finite_subcover (fun p : P => U p) (fun p => hU_open p)
    (fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hpU ⟨p, hp⟩⟩)
  by_cases hne : t.Nonempty
  · let ε := t.inf' hne ε_p
    refine ⟨ε, (Finset.lt_inf'_iff hne).mpr fun p _ => hε_p p, fun ψ hψ hψ_bd p hp => ?_⟩
    rcases mem_iUnion₂.mp (ht_cov hp) with ⟨b, hbt, hpU'⟩
    exact hspec b ψ hψ (fun u => ⟨lt_of_lt_of_le (hψ_bd u).1 (Finset.inf'_le _ hbt),
      lt_of_lt_of_le (hψ_bd u).2 (Finset.inf'_le _ hbt)⟩) p hpU'
  · refine ⟨1, zero_lt_one, fun _ _ _ p hp => ?_⟩
    rcases mem_iUnion₂.mp (ht_cov hp) with ⟨b, hbt, _⟩
    exact False.elim (hne ⟨b, hbt⟩)

abbrev swarmV5M2WeakenSphereEmpty {K : Set M} (G : CInfFramedSphere M K) :
    CInfFramedSphere M (∅ : Set M) where
  framing := G.framing
  disjoint_K := disjoint_empty _
  locally_injective := G.locally_injective
  extMap := G.extMap
  contMDiff_extMap := G.contMDiff_extMap
  extMap_eq := G.extMap_eq

omit [SecondCountableTopology M] in
theorem swarmV5M2_collar_stability_sphere
    (orient : SmoothOrientation4D M)
    {K K_S : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (G : CInfFramedSphere M K_S)
    (hdisj_bdy : Disjoint (Set.range G.framing) (Set.range b.map))
    (htransv : ∀ (x : ClosedD2) (y : SphereS2), D.core x = G.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D G y)
        x.1 (sphereLocalCoord4D y) ≠ 0) :
    {p : ClosedD2 × SphereS2 | D.core p.1 = G.core p.2}.Finite ∧
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
        (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
        (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
        (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4),
        (∀ u ∈ ClosedD2, ‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε) →
        let D' := collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
        ∃ e : {p : ClosedD2 × SphereS2 | D.core p.1 = G.core p.2} ≃
            {p : ClosedD2 × SphereS2 | D'.core p.1 = G.core p.2},
          ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (sphereLocalCoreMap4D G (e p).1.2)
              (e p).1.1.1 (sphereLocalCoord4D (e p).1.2) =
            manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D G p.1.2)
              p.1.1.1 (sphereLocalCoord4D p.1.2) := by
  let De := swarmV5M2WeakenDisc (Set.empty_subset K) D
  let Ge := swarmV5M2WeakenSphereEmpty G
  obtain ⟨hfin, ε, hε_pos, hstab⟩ :=
    disc_pert_transverse_stability_sphere orient orient.chartSign_locallyConstant
      De hD_bij Ge hdisj_bdy htransv
  refine ⟨hfin, ε, hε_pos, fun hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hφ_sm => ?_⟩
  obtain ⟨e, he⟩ := hstab hr₀_pos (hr₀_lt.trans_le hR_le) φ hφ_cd hφ_supp hφ_bd hφ_sm
  have hcore_eq : (collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij).core =
      (normalShearDisc De hr₀_pos (hr₀_lt.trans_le hR_le) φ hφ_cd hφ_supp hφ_bd hD_bij).core := by
    ext u; rw [collarShearDisc_core_eq, normalShearDisc_core_eq]
  have hmap_eq : discCoreMap4D (collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij) =
      discCoreMap4D (normalShearDisc De hr₀_pos (hr₀_lt.trans_le hR_le) φ hφ_cd hφ_supp hφ_bd hD_bij) := by
    funext u; rw [collarShearDisc_discCoreMap4D_eq]
    simp [discCoreMap4D, normalShearDisc, cinfFramedDisc_of_global_immersion_4d,
      normalShearMap4D, euc4ToEuc2Prod_euc2ProdToEuc4, De]
  dsimp only; rw [hcore_eq, hmap_eq]; exact ⟨e, he⟩

omit [SecondCountableTopology M] in
theorem swarmV5M2_collar_stability_disc
    (orient : SmoothOrientation4D M)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (D : CInfFramedDisc b₁)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (E : CInfFramedDisc b₂)
    (hint : ∀ (x y : ClosedD2), D.core x = E.core y → ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1)
    (htransv : ∀ (x y : ClosedD2), D.core x = E.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D E) x.1 y.1 ≠ 0) :
    {p : ClosedD2 × ClosedD2 | D.core p.1 = E.core p.2}.Finite ∧
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
        (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
        (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
        (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4),
        (∀ u ∈ ClosedD2, ‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε) →
        let D' := collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
        ∃ e : {p : ClosedD2 × ClosedD2 | D.core p.1 = E.core p.2} ≃
            {p : ClosedD2 × ClosedD2 | D'.core p.1 = E.core p.2},
          ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D E) (e p).1.1.1 (e p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D E) p.1.1.1 p.1.2.1 := by
  let De := swarmV5M2WeakenDisc (Set.empty_subset K₁) D
  let Ee := swarmV5M2WeakenDisc (Set.empty_subset K₂) E
  obtain ⟨hfin, ε, hε_pos, hstab⟩ :=
    disc_pert_transverse_stability_disc orient orient.chartSign_locallyConstant
      De hD_bij Ee hint htransv
  refine ⟨hfin, ε, hε_pos, fun hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hφ_sm => ?_⟩
  obtain ⟨e, he⟩ := hstab hr₀_pos (hr₀_lt.trans_le hR_le) φ hφ_cd hφ_supp hφ_bd hφ_sm
  have hcore_eq : (collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij).core =
      (normalShearDisc De hr₀_pos (hr₀_lt.trans_le hR_le) φ hφ_cd hφ_supp hφ_bd hD_bij).core := by
    ext u; rw [collarShearDisc_core_eq, normalShearDisc_core_eq]
  have hmap_eq : discCoreMap4D (collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij) =
      discCoreMap4D (normalShearDisc De hr₀_pos (hr₀_lt.trans_le hR_le) φ hφ_cd hφ_supp hφ_bd hD_bij) := by
    funext u; rw [collarShearDisc_discCoreMap4D_eq]
    simp [discCoreMap4D, normalShearDisc, cinfFramedDisc_of_global_immersion_4d,
      normalShearMap4D, euc4ToEuc2Prod_euc2ProdToEuc4, De]
  dsimp only; rw [hcore_eq, hmap_eq]; exact ⟨e, he⟩

omit [SecondCountableTopology M] in
theorem swarmV5M2_collar_stability_self
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hint : ∀ (x y : ClosedD2), x ≠ y → D.core x = D.core y → ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1)
    (htransv : ∀ (x y : ClosedD2), x ≠ y → D.core x = D.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) x.1 y.1 ≠ 0) :
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2}.Finite ∧
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
        (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
        (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
        (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4),
        (∀ u ∈ ClosedD2, ‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε) →
        let D' := collarShearDisc D hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hD_bij
        ∃ e : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2} ≃
            {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2},
          ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') (e p).1.1.1 (e p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1.1 p.1.2.1 := by
  obtain ⟨hfin, ε, hε_pos, hstab⟩ :=
    disc_pert_transverse_stability_self orient orient.chartSign_locallyConstant D hD_bij hint htransv
  refine ⟨hfin, ε, hε_pos, fun hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hφ_sm => ?_⟩
  obtain ⟨e, he⟩ := hstab hr₀_pos (hr₀_lt.trans_le hR_le) φ hφ_cd hφ_supp hφ_bd hφ_sm
  dsimp only
  rw [collarShearDisc_core_eq_normalShearDisc, collarShearDisc_discCoreMap4D_eq_normalShearDisc]
  exact ⟨e, he⟩

/-- Elementary smooth cutoff `χ : Euc 2 → ℝ` equal to `1` on an open neighborhood `V_move ⊇ K_move`
and equal to `0` on an open neighborhood `V_fix ⊇ K_fix` and on `{r₀ < ‖u‖}` (`0 < r₀ < R`),
with globally bounded `‖fderiv ℝ χ‖ ≤ B_χ`. -/
theorem swarmV5M2_smoothCutoff_avoid_compact
    {R : ℝ} (hR_pos : 0 < R)
    {K_fix K_move : Set (Euc 2)}
    (hK_fix_cl : IsClosed K_fix) (hK_move_cpt : IsCompact K_move)
    (hK_move_sub : ∀ u ∈ K_move, ‖u‖ < R ∧ u ∉ K_fix) :
    ∃ (r₀ : ℝ) (_hr₀_pos : 0 < r₀) (_hr₀_lt : r₀ < R)
      (V_fix V_move : Set (Euc 2)),
      IsOpen V_fix ∧ K_fix ⊆ V_fix ∧
      IsOpen V_move ∧ K_move ⊆ V_move ∧
      V_move ⊆ Metric.closedBall (0 : Euc 2) r₀ ∧
      Disjoint V_move V_fix ∧
      ∃ (χ : Euc 2 → ℝ) (B_χ : ℝ),
        ContDiff ℝ ∞ χ ∧ 0 < B_χ ∧
        (∀ u : Euc 2, χ u ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ u ∈ V_move, χ u = 1) ∧
        (∀ u ∈ V_fix, χ u = 0) ∧
        (∀ u : Euc 2, r₀ < ‖u‖ → χ u = 0) ∧
        (∀ u : Euc 2, ‖fderiv ℝ χ u‖ ≤ B_χ) := by
  classical
  by_cases hne : K_move.Nonempty
  · let C_bad : Set (Euc 2) := K_fix ∪ {u : Euc 2 | R ≤ ‖u‖}
    have hCbad_cl : IsClosed C_bad := hK_fix_cl.union (isClosed_le continuous_const continuous_norm)
    have hpt : ∀ u : K_move, ∃ δ : ℝ, 0 < δ ∧ Metric.ball u.1 δ ⊆ C_badᶜ := fun u => by
      have hu_not : u.1 ∈ C_badᶜ := fun h => by
        rcases h with h1 | h2
        · exact (hK_move_sub u.1 u.2).2 h1
        · exact not_lt.mpr h2 (hK_move_sub u.1 u.2).1
      exact Metric.isOpen_iff.mp hCbad_cl.isOpen_compl u.1 hu_not
    choose δ hδ_pos hδ_sub using hpt
    obtain ⟨t, ht_cov⟩ := hK_move_cpt.elim_finite_subcover
      (fun u : K_move => Metric.ball u.1 (δ u / 4))
      (fun _ => Metric.isOpen_ball)
      (fun u hu => Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (by linarith [hδ_pos ⟨u, hu⟩])⟩)
    let N : ℕ := Fintype.card t
    let eN : Fin N ≃ t := (Fintype.equivFin t).symm
    let c : Fin N → Euc 2 := fun j => (eN j).1.1
    let ρ : Fin N → ℝ := fun j => δ (eN j).1 / 4
    have hρ_pos : ∀ j, 0 < ρ j := fun j => by dsimp only [ρ]; linarith [hδ_pos (eN j).1]
    let K_supp : Set (Euc 2) := ⋃ j : Fin N, Metric.closedBall (c j) (2 * ρ j)
    have hKsupp_cpt : IsCompact K_supp := isCompact_iUnion fun j => isCompact_closedBall _ _
    have hKsupp_sub_compl : K_supp ⊆ C_badᶜ := by
      rintro u hu
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hu
      have hlt : dist u (c j) < δ (eN j).1 := by
        have h1 : dist u (c j) ≤ 2 * ρ j := Metric.mem_closedBall.mp hj
        dsimp only [ρ] at h1; linarith [hδ_pos (eN j).1]
      exact hδ_sub (eN j).1 (Metric.mem_ball.mpr hlt)
    let V_move : Set (Euc 2) := ⋃ j : Fin N, Metric.ball (c j) (ρ j)
    have hVm_open : IsOpen V_move := isOpen_iUnion fun _ => Metric.isOpen_ball
    have hKm_sub_Vm : K_move ⊆ V_move := fun u hu => by
      obtain ⟨b, hbt, hub⟩ := Set.mem_iUnion₂.mp (ht_cov hu)
      refine Set.mem_iUnion.mpr ⟨eN.symm ⟨b, hbt⟩, ?_⟩
      simpa [c, ρ, Equiv.apply_symm_apply] using hub
    have hVm_sub_Ksupp : V_move ⊆ K_supp := Set.iUnion_mono fun j =>
      Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith [hρ_pos j]))
    have hKsupp_ne : K_supp.Nonempty := hne.mono (hKm_sub_Vm.trans hVm_sub_Ksupp)
    obtain ⟨u_max, hu_max_in, hu_max⟩ := hKsupp_cpt.exists_isMaxOn hKsupp_ne continuous_norm.continuousOn
    have hu_max_lt : ‖u_max‖ < R := by
      by_contra hge; push Not at hge
      exact hKsupp_sub_compl hu_max_in (Or.inr hge)
    let r₀ : ℝ := max (R / 2) ((‖u_max‖ + R) / 2)
    have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (half_pos hR_pos) (le_max_left _ _)
    have hr₀_lt : r₀ < R := max_lt (by linarith) (by linarith)
    have hKsupp_sub_r₀ : K_supp ⊆ Metric.closedBall (0 : Euc 2) r₀ := fun u hu => by
      rw [mem_closedBall_zero_iff]
      have h1 : ‖u‖ ≤ ‖u_max‖ := hu_max hu
      exact h1.trans ((by linarith : ‖u_max‖ ≤ (‖u_max‖ + R) / 2).trans (le_max_right _ _))
    let V_fix : Set (Euc 2) := K_suppᶜ
    have hVf_open : IsOpen V_fix := hKsupp_cpt.isClosed.isOpen_compl
    have hKf_sub_Vf : K_fix ⊆ V_fix := fun u hu hsupp => hKsupp_sub_compl hsupp (Or.inl hu)
    let χ : Euc 2 → ℝ := fun u => 1 - ∏ j : Fin N, (1 - radialBump2D (c j) (2 * ρ j) u)
    have hχ_cd : ContDiff ℝ ∞ χ := by
      have hprod_cd : ∀ s : Finset (Fin N), ContDiff ℝ ∞ (fun u => ∏ j ∈ s, (1 - radialBump2D (c j) (2 * ρ j) u)) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : Euc 2 => (1 : ℝ))
        | cons a s _ ih =>
          have hEq : (fun u => ∏ j ∈ Finset.cons a s ‹_›, (1 - radialBump2D (c j) (2 * ρ j) u)) =
              fun u => (1 - radialBump2D (c a) (2 * ρ a) u) * ∏ j ∈ s, (1 - radialBump2D (c j) (2 * ρ j) u) := by
            funext u; simp only [Finset.prod_cons]
          rw [hEq]
          exact (contDiff_const.sub (radialBump2D_contDiff (c a) (2 * ρ a))).mul ih
      exact contDiff_const.sub (hprod_cd Finset.univ)
    have hχ_Icc : ∀ u : Euc 2, χ u ∈ Set.Icc (0 : ℝ) 1 := fun u => by
      have hprod_ge : 0 ≤ ∏ j : Fin N, (1 - radialBump2D (c j) (2 * ρ j) u) :=
        Finset.prod_nonneg fun j _ => by linarith [(radialBump2D_mem_Icc (c j) (2 * ρ j) u).2]
      have hprod_le : ∏ j : Fin N, (1 - radialBump2D (c j) (2 * ρ j) u) ≤ 1 := by
        have h : ∀ s : Finset (Fin N), 0 ≤ ∏ j ∈ s, (1 - radialBump2D (c j) (2 * ρ j) u) ∧
            ∏ j ∈ s, (1 - radialBump2D (c j) (2 * ρ j) u) ≤ 1 := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s _ ih =>
            simp only [Finset.prod_cons]
            have ha := radialBump2D_mem_Icc (c a) (2 * ρ a) u
            exact ⟨mul_nonneg (by linarith [ha.2]) ih.1, by nlinarith [ha.1, ha.2, ih.1, ih.2]⟩
        exact (h Finset.univ).2
      exact ⟨by dsimp only [χ]; linarith, by dsimp only [χ]; linarith⟩
    have hχ_one : ∀ u ∈ V_move, χ u = 1 := fun u hu => by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hu
      have hle : ‖u - c j‖ ≤ (2 * ρ j) / 2 := by
        have h1 : ‖u - c j‖ < ρ j := by simpa [Metric.mem_ball, dist_eq_norm] using hj
        linarith
      have h1 : radialBump2D (c j) (2 * ρ j) u = 1 := radialBump2D_one_of_le (by linarith [hρ_pos j]) hle
      have hprod0 : ∏ i : Fin N, (1 - radialBump2D (c i) (2 * ρ i) u) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h1, sub_self])
      dsimp only [χ]; rw [hprod0, sub_zero]
    have hχ_zero_Vf : ∀ u ∈ V_fix, χ u = 0 := fun u hu => by
      have hprod1 : ∏ j : Fin N, (1 - radialBump2D (c j) (2 * ρ j) u) = 1 :=
        Finset.prod_eq_one fun j _ => by
          have hgt : 2 * ρ j < ‖u - c j‖ := by
            by_contra hle; push Not at hle
            exact hu (Set.mem_iUnion.mpr ⟨j, by simpa [Metric.mem_closedBall, dist_eq_norm] using hle⟩)
          rw [radialBump2D_zero_of_ge (by linarith [hρ_pos j]) (by linarith [hρ_pos j]), sub_zero]
      dsimp only [χ]; rw [hprod1, sub_self]
    have hχ_zero_out : ∀ u : Euc 2, r₀ < ‖u‖ → χ u = 0 := fun u hu =>
      hχ_zero_Vf u (fun hsupp => not_le.mpr hu (mem_closedBall_zero_iff.mp (hKsupp_sub_r₀ hsupp)))
    have hB_ex : ∃ B_χ : ℝ, 0 < B_χ ∧ ∀ u : Euc 2, ‖fderiv ℝ χ u‖ ≤ B_χ := by
      let K_b : Set (Euc 2) := Metric.closedBall (0 : Euc 2) (R + 1)
      have hKb_ne : K_b.Nonempty := ⟨0, mem_closedBall_self (by linarith)⟩
      obtain ⟨um, _, hum⟩ := (isCompact_closedBall (0 : Euc 2) (R + 1)).exists_isMaxOn hKb_ne
        ((hχ_cd.continuous_fderiv (by simp)).norm).continuousOn
      refine ⟨‖fderiv ℝ χ um‖ + 1, by positivity, fun u => ?_⟩
      by_cases hu : u ∈ K_b
      · exact (hum hu).trans (by linarith)
      · have hgt : r₀ < ‖u‖ := by
          have h1 : R + 1 < ‖u‖ := by simpa [K_b, Metric.mem_closedBall, dist_zero_right] using hu
          linarith
        have hev : χ =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with w hw
          exact hχ_zero_out w hw
        rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; positivity
    obtain ⟨B_χ, hB_pos, hB_le⟩ := hB_ex
    exact ⟨r₀, hr₀_pos, hr₀_lt, V_fix, V_move, hVf_open, hKf_sub_Vf, hVm_open, hKm_sub_Vm,
      hVm_sub_Ksupp.trans hKsupp_sub_r₀,
      Set.disjoint_left.mpr fun u hu1 hu2 => hu2 (hVm_sub_Ksupp hu1),
      χ, B_χ, hχ_cd, hB_pos, hχ_Icc, hχ_one, hχ_zero_Vf, hχ_zero_out, hB_le⟩
  · refine ⟨R / 2, half_pos hR_pos, by linarith, Set.univ, ∅, isOpen_univ, Set.subset_univ _,
      isOpen_empty, fun u hu => False.elim (hne ⟨u, hu⟩), Set.empty_subset _, empty_disjoint _,
      fun _ => 0, 1, contDiff_const, zero_lt_one, fun _ => ⟨le_rfl, zero_le_one⟩,
      fun _ h => h.elim, fun _ _ => rfl, fun _ _ => rfl,
      fun _ => by simp [fderiv_const_apply]⟩

end FixedCompactAux

end Poincare4DModern.Core
