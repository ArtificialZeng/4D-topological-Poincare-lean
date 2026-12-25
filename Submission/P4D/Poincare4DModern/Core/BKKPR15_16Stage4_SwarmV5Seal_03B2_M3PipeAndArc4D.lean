import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5BaseR3_02A_UnifiedSpec4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5Seal_03B1_M3StabilityAndRibbon4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #2 Final Seal (Part 03B2) — Voronoi Separation, Central Fiber Thinning, Exact Own-Body `EmbeddedDisc2D`, & Pre-Chosen-Ellipse Clean Piping

Reusable 4D geometric primitives targeting `#66`'s consolidated `SwarmV5FinalBase` /
`SwarmV5FinalM1Pre` / `SwarmV5FinalM2` specification (`02A_UnifiedSpec4D`, inhabited by
`swarmV5Final_exists_base_and_m1` in `02_UnifiedBaseAndM14D`):

1. **Section 1 — Metric Voronoi Open-Set Separation (`swarmV5Seal_voronoi_open_sep`)**:
   - Separates any locally finite, pairwise-disjoint family of nonempty compact sets in a metric
     space by pairwise-disjoint open neighborhoods (eliminating global transfinite/well-order
     induction across `κ`).
2. **Section 2 — Central Smooth Normal-Fiber Thinning (`swarmV5Seal_central_thin_avoid_closed`)**:
   - Scales the normal fiber by `μ(x) ∈ [λ, 1]` equal to `1` on `{R_out ≤ ‖x‖}` and `λ` on
     `{‖x‖ ≤ R_in}`, preserving `discCoreMap4D` literally (`rfl`), `bij_fderiv`, and `p.1`
     pointwise, while clearing any closed obstacle `W_cl` disjoint from `range D.core` and
     `D.framing '' {R_in ≤ ‖p.1‖}`.
3. **Section 3 — Exact Model Own-Body Disc & Embedded Obstacle (`swarmV5Seal_exists_body_embeddedDisc`)**:
   - Proves `(swarmModelStage.toThickened.thickening ∪ range swarmModelPuncture.framing) ∩
     ModelWhitneyQuarter = {z ∈ ModelWhitneyQuarter | (z 0 - 1)² + (z 2 - 1)² ≤ 1 / 2048}`.
   - Builds an explicit `EmbeddedDisc2D` `D_body ⊆ ball 0 (7/16)` on `m2.W' l` covering all of
     `((m2.W' l).core)⁻¹' (body_l.thickening ∪ range punc_l.framing)` in `{‖x‖ < 7/16}`,
     strictly avoiding `x_sym' l` and all `U_{k,b} ∩ W'_l` hits.
4. **Section 4 — Disjoint Guiding-Arc Ellipses & Pre-Chosen-Ellipse Clean Pipe Step**:
   - `swarmV5Seal_exists_disjoint_arc_ellipses`: routes `m` disjoint endpoint pairs in
     `ball 0 (7/16) \ (Z ∪ D_body.disc)` inside pairwise-disjoint smooth ellipse diffeomorphisms
     `Φ_i : Euc 2 ≃ₜ Euc 2`.
   - `swarmV5Seal_clean_pipe_in_diffeo`: runs `swarmW12_exists_clean_pipeData_along_arc` inside a
     *pre-chosen* `Φ_sub : Euc 2 ≃ₜ Euc 2` avoiding any compact `C_avoid` (e.g. Voronoi complement
     + foreign cores + other pushoffs).
   - `swarmV5Seal_single_clean_pipe_step`: performs a single regular clean pipe surgery via
     1-element `swarmW04CMultiTube`, exporting exact 3-zone `.core`, local `discCoreMap4D` `=ᶠ`,
     framing inclusion, tube-core injectivity & disjointness, and full `bij_fderiv`.

All results depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

/-! ## Section 1: Metric Voronoi Open-Set Separation & Finite Positive Minimum -/

section VoronoiSeparation

lemma swarmV5Seal_finset_fold_min_pos {α : Type*} [Fintype α]
    (init : ℝ) (f : α → ℝ) (hinit : 0 < init) (hf : ∀ a, 0 < f a) :
    ∃ m : ℝ, 0 < m ∧ m ≤ init ∧ ∀ a, m ≤ f a := by
  classical
  refine ⟨Finset.univ.fold min init f, ?_, ?_, ?_⟩
  · have hpos : ∀ s : Finset α, 0 < s.fold min init f := fun s => by
      induction s using Finset.induction with
      | empty => simpa using hinit
      | insert a s _ ih => rw [Finset.fold_insert_idem]; exact lt_min (hf a) ih
    exact hpos Finset.univ
  · have hle : ∀ s : Finset α, s.fold min init f ≤ init := fun s => by
      induction s using Finset.induction with
      | empty => simp
      | insert a s _ ih => rw [Finset.fold_insert_idem]; exact (min_le_right _ _).trans ih
    exact hle Finset.univ
  · intro a
    have hmem : ∀ s : Finset α, a ∈ s → s.fold min init f ≤ f a := fun s => by
      induction s using Finset.induction with
      | empty => intro h; exact (Finset.notMem_empty _ h).elim
      | insert b s _ ih =>
        intro h; rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp h with rfl | hs
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hs)
    exact hmem Finset.univ (Finset.mem_univ a)

/-- **Metric Voronoi Open-Set Separation**:
Every locally finite, pairwise-disjoint family `A : α → Set M` of nonempty compact sets in a
metric space admits pairwise-disjoint open neighborhoods `V : α → Set M` with `A i ⊆ V i`. -/
theorem swarmV5Seal_voronoi_open_sep {M : Type*} [MetricSpace M] {α : Type*}
    (A : α → Set M)
    (hA_ne : ∀ i, (A i).Nonempty)
    (hA_cpt : ∀ i, IsCompact (A i))
    (hA_lf : LocallyFinite A)
    (hA_pw : Pairwise (fun i j => Disjoint (A i) (A j))) :
    ∃ V : α → Set M,
      (∀ i, IsOpen (V i)) ∧
      (∀ i, A i ⊆ V i) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) := by
  classical
  let B : α → Set M := fun i => ⋃ j : {j : α // j ≠ i}, A j.1
  let V : α → Set M := fun i =>
    if (B i).Nonempty then {x : M | Metric.infDist x (A i) < Metric.infDist x (B i)} else Set.univ
  have hB_cl : ∀ i, IsClosed (B i) := fun i => by
    have hlf_sub : LocallyFinite (fun j : {j : α // j ≠ i} => A j.1) := fun x => by
      obtain ⟨U, hU, hfin⟩ := hA_lf x
      refine ⟨U, hU, ?_⟩
      change (Subtype.val ⁻¹' {k : α | (A k ∩ U).Nonempty}).Finite
      exact hfin.preimage Subtype.val_injective.injOn
    exact hlf_sub.isClosed_iUnion fun j => (hA_cpt j.1).isClosed
  refine ⟨V, ?_, ?_, ?_⟩
  · intro i; dsimp only [V]; split_ifs
    · exact isOpen_lt (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _)
    · exact isOpen_univ
  · intro i x hx; dsimp only [V]; split_ifs with hBne
    · change Metric.infDist x (A i) < Metric.infDist x (B i)
      rw [Metric.infDist_zero_of_mem hx]
      have hx_not : x ∉ B i := by
        intro hmem; rcases Set.mem_iUnion.mp hmem with ⟨⟨j, hji⟩, hxj⟩
        exact Set.disjoint_left.mp (hA_pw hji.symm) hx hxj
      exact ((hB_cl i).notMem_iff_infDist_pos hBne).mp hx_not
    · trivial
  · intro i j hij
    rw [Set.disjoint_left]; intro x hxi hxj
    have hBi_ne : (B i).Nonempty :=
      (hA_ne j).mono (Set.subset_iUnion (fun k : {k : α // k ≠ i} => A k.1) ⟨j, hij.symm⟩)
    have hBj_ne : (B j).Nonempty :=
      (hA_ne i).mono (Set.subset_iUnion (fun k : {k : α // k ≠ j} => A k.1) ⟨i, hij⟩)
    simp only [V, hBi_ne, hBj_ne, ↓reduceIte, mem_ofPred_eq] at hxi hxj
    have h1 : Metric.infDist x (B i) ≤ Metric.infDist x (A j) :=
      Metric.infDist_le_infDist_of_subset
        (Set.subset_iUnion (fun k : {k : α // k ≠ i} => A k.1) ⟨j, hij.symm⟩) (hA_ne j)
    have h2 : Metric.infDist x (B j) ≤ Metric.infDist x (A i) :=
      Metric.infDist_le_infDist_of_subset
        (Set.subset_iUnion (fun k : {k : α // k ≠ j} => A k.1) ⟨i, hij⟩) (hA_ne i)
    linarith

end VoronoiSeparation

/-! ## Section 2: Central Smooth Normal-Fiber Thinning -/

section CentralFiberThinning

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Central Smooth Normal-Fiber Thinning**:
Given a regular `CInfFramedDisc b` whose `.core` avoids a closed set `W_cl` and whose framing
already avoids `W_cl` on `{R_in ≤ ‖p.1‖}` (`0 < R_in < R_out ≤ 1`), shrinks the normal fiber
smoothly via `w ↦ μ(x) • w` (`μ ∈ [λ, 1]`, `μ = 1` for `R_out ≤ ‖x‖`, `μ = λ` for `‖x‖ ≤ R_in`).
Preserves `discCoreMap4D` literally, preserves `p.1` pointwise, preserves `bij_fderiv`, fixes
`{R_out ≤ ‖p.1‖}` verbatim, and clears `W_cl` on all of `Set.range D'.framing`! -/
theorem swarmV5Seal_central_thin_avoid_closed
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    {R_in R_out : ℝ} (hRin_pos : 0 < R_in) (hRin_lt : R_in < R_out) (hRout_le : R_out ≤ 1)
    {W_cl : Set M} (hW_cl : IsClosed W_cl)
    (hCore_disj : Disjoint (Set.range D.core) W_cl)
    (hOuter_disj : ∀ p : StandardHandle, R_in ≤ ‖(p.1 : Euc 2)‖ → D.framing p ∉ W_cl) :
    ∃ D' : CInfFramedDisc b,
      D'.core = D.core ∧
      discCoreMap4D D' = discCoreMap4D D ∧
      (∀ p : StandardHandle, ∃ w' : ClosedD2, D'.framing p = D.framing (p.1, w')) ∧
      Set.range D'.framing ⊆ Set.range D.framing ∧
      (∀ p : StandardHandle, R_out ≤ ‖(p.1 : Euc 2)‖ → D'.framing p = D.framing p) ∧
      Disjoint (Set.range D'.framing) W_cl ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hopen : IsOpen (D.framing ⁻¹' W_clᶜ) := hW_cl.isOpen_compl.preimage D.framing.continuous
  obtain ⟨_, V, _, hVo, hUsub, h0V, hUV⟩ := generalized_tube_lemma
    (isCompact_univ (X := ClosedD2)) (isCompact_singleton (x := (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)))
    hopen (by rintro ⟨x, w⟩ ⟨_, rfl⟩; exact Set.disjoint_left.mp hCore_disj ⟨x, rfl⟩)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds (h0V rfl))
  let lam : ℝ := min 1 (δ / 2)
  have hlam_pos : 0 < lam := lt_min zero_lt_one (half_pos hδ_pos)
  have hlam_le1 : lam ≤ 1 := min_le_left _ _
  have hlam_lt_δ : lam < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
  have hden_pos : 0 < R_out ^ 2 - R_in ^ 2 := by nlinarith
  let arg : Euc 2 → ℝ := fun x => (‖x‖ ^ 2 - R_in ^ 2) / (R_out ^ 2 - R_in ^ 2)
  let μ : Euc 2 → ℝ := fun x => lam + (1 - lam) * Real.smoothTransition (arg x)
  have harg_cd : ContDiff ℝ ∞ arg := by
    have hnsq : ContDiff ℝ ∞ (fun x : Euc 2 => ‖x‖ ^ 2) := by
      have heq : (fun x : Euc 2 => ‖x‖ ^ 2) = fun x => x 0 ^ 2 + x 1 ^ 2 := by
        funext x; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
    exact (hnsq.sub contDiff_const).div_const _
  have hμ_cd : ContDiff ℝ ∞ μ :=
    contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp harg_cd))
  have hμ_bounds : ∀ x : Euc 2, lam ≤ μ x ∧ μ x ≤ 1 := fun x => by
    have h0 := Real.smoothTransition.nonneg (arg x)
    have h1 := Real.smoothTransition.le_one (arg x)
    constructor <;> dsimp only [μ] <;> nlinarith
  have hμ_pos : ∀ x : Euc 2, 0 < μ x := fun x => lt_of_lt_of_le hlam_pos (hμ_bounds x).1
  have hμ_in : ∀ x : Euc 2, ‖x‖ ≤ R_in → μ x = lam := fun x hx => by
    have ha : arg x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg x]) hden_pos.le
    simp [μ, Real.smoothTransition.zero_of_nonpos ha]
  have hμ_out : ∀ x : Euc 2, R_out ≤ ‖x‖ → μ x = 1 := fun x hx => by
    have ha : 1 ≤ arg x := (one_le_div hden_pos).mpr (by nlinarith [norm_nonneg x])
    simp [μ, Real.smoothTransition.one_of_one_le ha]
  let Θ : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, μ (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)
  let Θ_inv : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (μ (euc4ToEuc2Prod z).1)⁻¹ • (euc4ToEuc2Prod z).2)
  have hΘ_cd : ContDiff ℝ ∞ Θ :=
    euc4ProdCLE.symm.contDiff.comp
      ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
        ((hμ_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).smul
          (contDiff_snd.comp euc4ProdCLE.contDiff)))
  have hΘinv_cd : ContDiff ℝ ∞ Θ_inv :=
    euc4ProdCLE.symm.contDiff.comp
      ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
        (((hμ_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).inv fun z => (hμ_pos _).ne').smul
          (contDiff_snd.comp euc4ProdCLE.contDiff)))
  have hΘ_linv : ∀ z, Θ_inv (Θ z) = z := fun z => by
    dsimp only [Θ, Θ_inv]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
    rw [smul_smul, inv_mul_cancel₀ (hμ_pos _).ne', one_smul, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hΘ_bij : ∀ z, Function.Bijective (fderiv ℝ Θ z) := fun z => by
    have hd1 : DifferentiableAt ℝ Θ z := hΘ_cd.differentiable (by simp) z
    have hd2 : DifferentiableAt ℝ Θ_inv (Θ z) := hΘinv_cd.differentiable (by simp) (Θ z)
    have hcomp : (fderiv ℝ Θ_inv (Θ z)).comp (fderiv ℝ Θ z) = ContinuousLinearMap.id ℝ Euc4 := by
      have h := (hd2.hasFDerivAt.comp z hd1.hasFDerivAt).fderiv
      have hid : Θ_inv ∘ Θ = id := funext hΘ_linv
      rw [hid, fderiv_id] at h; exact h.symm
    have hinj : Function.Injective (fderiv ℝ Θ z) := fun u v huv => by
      have := congrArg (fderiv ℝ Θ_inv (Θ z)) huv
      simpa only [← ContinuousLinearMap.comp_apply, hcomp, ContinuousLinearMap.id_apply] using this
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let wMap : StandardHandle → ClosedD2 := fun p =>
    ⟨μ p.1.1 • p.2.1, mem_closedBall_zero_iff.mpr <| by
      rw [norm_smul, Real.norm_of_nonneg (hμ_pos p.1.1).le]
      nlinarith [(hμ_bounds p.1.1).2, (hμ_pos p.1.1).le, norm_le_one_of_closedD2 p.2, norm_nonneg p.2.1]⟩
  let hMap : StandardHandle → StandardHandle := fun p => (p.1, wMap p)
  have hhMap_cont : Continuous hMap :=
    continuous_fst.prodMk
      (((hμ_cd.continuous.comp (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  have hhMap_inj : Function.Injective hMap := fun p₁ p₂ hEq => by
    have h1 : p₁.1 = p₂.1 := (Prod.mk.inj hEq).1
    have h2 : μ p₁.1.1 • p₁.2.1 = μ p₂.1.1 • p₂.2.1 :=
      congrArg Subtype.val (Prod.mk.inj hEq).2
    rw [h1] at h2
    exact Prod.ext h1 (Subtype.ext (smul_right_injective (Euc 2) (hμ_pos p₂.1.1).ne' h2))
  have hΘ_h : ∀ p : StandardHandle, Θ (handleToEuc4 p) = handleToEuc4 (hMap p) := fun p => by
    dsimp only [Θ, hMap, wMap, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  let D' : CInfFramedDisc b := {
    framing := D.framing.comp ⟨hMap, hhMap_cont⟩
    agrees_boundary := fun p => by
      have h1 : R_out ≤ ‖(p.1.1 : Euc 2)‖ := hRout_le.trans (mem_sphere_zero_iff_norm.mp p.2).ge
      have hm1 : μ p.1.1.1 = 1 := hμ_out _ h1
      change D.framing (hMap p.1) = b.map p
      have hhp : hMap p.1 = p.1 := Prod.ext rfl (Subtype.ext (by change μ _ • _ = _; rw [hm1, one_smul]))
      rw [hhp]; exact D.agrees_boundary p
    disjoint_K := D.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨hMap p, rfl⟩)
    locally_injective := fun p => by
      obtain ⟨U, hU, hInj⟩ := D.locally_injective (hMap p)
      exact ⟨hMap ⁻¹' U, hhMap_cont.continuousAt.preimage_mem_nhds hU,
        fun q₁ hq₁ q₂ hq₂ hEq => hhMap_inj (hInj hq₁ hq₂ hEq)⟩
    extMap := D.extMap ∘ Θ
    contMDiff_extMap := D.contMDiff_extMap.comp hΘ_cd.contMDiff
    extMap_eq := fun p => by
      change D.extMap (Θ (handleToEuc4 p)) = D.framing (hMap p)
      rw [hΘ_h p]; exact D.extMap_eq (hMap p) }
  refine ⟨D', ?_, ?_, fun p => ⟨wMap p, rfl⟩, ?_, ?_, ?_, ?_⟩
  · ext x; exact congrArg D.framing (Prod.ext rfl (Subtype.ext (smul_zero _)))
  · funext x
    change D.extMap (Θ (euc2ProdToEuc4 (x, 0))) = D.extMap (euc2ProdToEuc4 (x, 0))
    dsimp only [Θ]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
  · rintro _ ⟨p, rfl⟩; exact ⟨hMap p, rfl⟩
  · intro p hp
    have hm1 : μ p.1.1 = 1 := hμ_out _ hp
    change D.framing (hMap p) = D.framing p
    congr 1; exact Prod.ext rfl (Subtype.ext (by change μ _ • _ = _; rw [hm1, one_smul]))
  · rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hW
    by_cases hp : R_in ≤ ‖(p.1 : Euc 2)‖
    · exact hOuter_disj (hMap p) hp hW
    · push Not at hp
      have hml : μ p.1.1 = lam := hμ_in _ hp.le
      have hw_mem : wMap p ∈ V := hδ_sub (by
        rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right]
        change ‖μ p.1.1 • p.2.1‖ < δ
        rw [hml, norm_smul, Real.norm_of_nonneg hlam_pos.le]
        nlinarith [norm_le_one_of_closedD2 p.2])
      change D.framing (p.1, wMap p) ∈ W_cl at hW
      exact hUV (Set.mk_mem_prod (hUsub (mem_univ p.1)) hw_mem) hW
  · intro p
    exact swarmW04D_bij_comp D.contMDiff_extMap.contMDiffAt
      (by rw [hΘ_h p]; exact hD_bij (hMap p))
      (hΘ_cd.differentiable (by simp) _) (hΘ_bij _)

end CentralFiberThinning

/-! ## Section 3: Exact Model Own-Body Disc & Embedded Body Obstacle on `m2.W' l` -/

section OwnBodyEmbeddedDisc

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma swarmV5Seal_fstCLM_norm_sq (z : Euc4) :
    ‖euc4FstCLM z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  change ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 = _
  simp [Real.norm_eq_abs, sq_abs]

private lemma swarmV5Seal_sndCLM_norm_sq (z : Euc4) :
    ‖euc4SndCLM z‖ ^ 2 = z 2 ^ 2 + z 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  change ‖z 2‖ ^ 2 + ‖z 3‖ ^ 2 = _
  simp [Real.norm_eq_abs, sq_abs]

private lemma swarmV5Seal_torusThickMap_quarter_sq_le {a b v : Euc 2}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hv : ‖v‖ ≤ 1)
    {z : Euc4} (hzQ : z ∈ DiffTop.ModelWhitneyQuarter)
    (hz : z = swarmPsiShift (a4CliffordTwist (torusThickMap a b v))) :
    (z 0 - 1) ^ 2 + (z 2 - 1) ^ 2 ≤ 1 / 2048 := by
  have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv)
  have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv)
  have htw := a4CliffordTwist_torusThickMap ha hb
    (abs_lt.mpr ⟨by linarith [hv0.1], by linarith [hv0.2]⟩)
    (abs_lt.mpr ⟨by linarith [hv1.1], by linarith [hv1.2]⟩)
  have hsh := swarmPsiShift_norms (a4CliffordTwist (torusThickMap a b v))
  have hr1 : 0 ≤ 1 + (v 0 + v 1) / 64 := by linarith [hv0.1, hv1.1]
  have hr2 : 0 ≤ 1 + (v 0 - v 1) / 64 := by linarith [hv0.1, hv1.2]
  have hnf1 : ‖euc4FstCLM z‖ = 1 + (v 0 + v 1) / 64 := by
    rw [hz, hsh.1, htw]; change ‖(euc4ToEuc2Prod _).1‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_neg, ha, mul_one, Real.norm_of_nonneg hr1]
  have hnf2 : ‖euc4SndCLM z‖ = 1 + (v 0 - v 1) / 64 := by
    rw [hz, hsh.2, htw]; change ‖(euc4ToEuc2Prod _).2‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_neg, hb, mul_one, Real.norm_of_nonneg hr2]
  have hz0_eq : z 0 = ‖euc4FstCLM z‖ := by
    have hsq : ‖euc4FstCLM z‖ ^ 2 = z 0 ^ 2 := by
      rw [swarmV5Seal_fstCLM_norm_sq, hzQ.2.1]; ring
    nlinarith [hzQ.1, norm_nonneg (euc4FstCLM z)]
  have hz2_eq : z 2 = ‖euc4SndCLM z‖ := by
    have hsq : ‖euc4SndCLM z‖ ^ 2 = z 2 ^ 2 := by
      rw [swarmV5Seal_sndCLM_norm_sq, hzQ.2.2.2]; ring
    nlinarith [hzQ.2.2.1, norm_nonneg (euc4SndCLM z)]
  have hvsq : v 0 ^ 2 + v 1 ^ 2 ≤ 1 := by
    have h := sq_le_sq' (by linarith [norm_nonneg v]) hv
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  rw [hz0_eq, hnf1, hz2_eq, hnf2]
  nlinarith

set_option maxHeartbeats 800000 in
/-- **Exact Model Own-Body ∩ `ModelWhitneyQuarter` Characterization**:
`z ∈ ModelWhitneyQuarter` belongs to `swarmModelStage.toThickened.thickening ∪ range swarmModelPuncture.framing`
if and only if `(z 0 - 1)² + (z 2 - 1)² ≤ 1 / 2048` (`= (√2 / 64)²`). -/
theorem swarmV5Seal_modelBody_inter_quarter_iff {z : Euc4} (hzQ : z ∈ DiffTop.ModelWhitneyQuarter)
    (h1010 : DiffTop.cliffordParam 1 (0, 0) ∈ swarmModelStage.toThickened.thickening) :
    (z ∈ swarmModelStage.toThickened.thickening ∪ Set.range swarmModelPuncture.framing) ↔
      (z 0 - 1) ^ 2 + (z 2 - 1) ^ 2 ≤ 1 / 2048 := by
  constructor
  · rintro (hB | hP)
    · rcases hB with ⟨w, hw, rfl⟩
      rw [a4ModelStage.thickening_eq] at hw
      rcases hw with ⟨_, ⟨q, hq, rfl⟩, rfl⟩ | hU
      · have hq1_ge : (1 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖ := by
          have h0 := hq (0 : Fin 1)
          have hc : punctureCenter 1 (0 : Fin 1) = 0 := by ext i; fin_cases i <;> simp [punctureCenter]
          have hr : punctureRadius 1 = 1 / 16 := by unfold punctureRadius; norm_num
          simpa [hc, hr] using h0
        let invq := EuclideanGeometry.inversion (0 : Euc2) (1 / 8) (q.1 : Euc 2)
        have hinv_norm : ‖invq‖ = (1 / 64 : ℝ) / ‖(q.1 : Euc 2)‖ := by
          dsimp only [invq]
          have h := EuclideanGeometry.dist_inversion_center (0 : Euc2) (q.1 : Euc 2) (1 / 8 : ℝ)
          rw [dist_zero_right, dist_zero_right, show (1 / 8 : ℝ) ^ 2 = 1 / 64 by norm_num] at h
          exact h
        have hinv_le : ‖invq‖ ≤ 1 / 4 := by rw [hinv_norm, div_le_iff₀ (by linarith)]; linarith
        have hi0 : |invq 0| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le invq 0).trans (by linarith)
        have hi1 : |invq 1| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le invq 1).trans (by linarith)
        have hbm : a4ModelStage.baseMap (handleToEuc4 q) =
            a4CliffordTwist (torusThickMap (chordS1 (invq 0)) (chordS1 (invq 1)) (q.2 : Euc 2)) := by
          have hfst : euc4FstCLM (euc2ProdToEuc4 (q.1.1, q.2.1)) = q.1.1 := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1, q.2.1))).1 = q.1.1; simp
          have hsnd : euc4SndCLM (euc2ProdToEuc4 (q.1.1, q.2.1)) = q.2.1 := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1, q.2.1))).2 = q.2.1; simp
          have h1 : a4ModelStage.baseMap (handleToEuc4 q) =
              a4CliffordTwist (torusChordMap (euc2ProdToEuc4
                (EuclideanGeometry.inversion (0 : Euc2) (1 / 8) (euc4FstCLM (euc2ProdToEuc4 (q.1.1, q.2.1))),
                 euc4SndCLM (euc2ProdToEuc4 (q.1.1, q.2.1))))) := rfl
          rw [h1, hfst, hsnd]; rfl
        exact swarmV5Seal_torusThickMap_quarter_sq_le (norm_chordS1 hi0) (norm_chordS1 hi1)
          (mem_closedBall_zero_iff.mp q.2.2) hzQ (congrArg swarmPsiShift hbm)
      · rcases mem_iUnion.mp hU with ⟨j, _, ⟨⟨⟨θ, φ⟩, v⟩, _, rfl⟩, rfl⟩
        exact swarmV5Seal_torusThickMap_quarter_sq_le (mem_sphere_zero_iff_norm.mp θ.2)
          (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2) hzQ rfl
    · rcases hP with ⟨p, rfl⟩
      have hx := mem_closedBall_zero_iff.mp p.1.2
      have hq0 : |((1 / 64 : ℝ) • (p.1 : Euc 2)) 0| ≤ 2 := by
        have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1 : Euc 2) 0).trans hx
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]
        linarith
      have hq1 : |((1 / 64 : ℝ) • (p.1 : Euc 2)) 1| ≤ 2 := by
        have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1 : Euc 2) 1).trans hx
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]
        linarith
      have hpeq : swarmModelPuncture.framing p =
          swarmPsiShift (a4CliffordTwist (torusThickMap
            (chordS1 (((1 / 64 : ℝ) • (p.1 : Euc 2)) 0))
            (chordS1 (((1 / 64 : ℝ) • (p.1 : Euc 2)) 1)) (p.2 : Euc 2))) := by
        change swarmModelPunctureExt (handleToEuc4 p) = _
        rw [swarmModelPunctureExt_eq_a4]; change swarmPsiShift (a4ModelPunctureExt (handleToEuc4 p)) = _
        rw [a4ModelPunctureExt_eq_twist]; rfl
      exact swarmV5Seal_torusThickMap_quarter_sq_le (norm_chordS1 hq0) (norm_chordS1 hq1)
        (mem_closedBall_zero_iff.mp p.2.2) hzQ hpeq
  · intro hsq
    left
    -- Define the exact normal vector `v ∈ ClosedD2` achieving radial coordinates `(z 0, z 2)`.
    let v : ClosedD2 := ⟨WithLp.toLp 2 ![32 * ((z 0 - 1) + (z 2 - 1)), 32 * ((z 0 - 1) - (z 2 - 1))], by
      rw [mem_closedBall_zero_iff]
      have hvsq : ‖(WithLp.toLp 2 ![32 * ((z 0 - 1) + (z 2 - 1)), 32 * ((z 0 - 1) - (z 2 - 1))] : Euc 2)‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith
      nlinarith [norm_nonneg (WithLp.toLp 2 ![32 * ((z 0 - 1) + (z 2 - 1)), 32 * ((z 0 - 1) - (z 2 - 1))] : Euc 2)]⟩
    have hv0_lt : |v.1 0| < 2 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans (mem_closedBall_zero_iff.mp v.2); linarith
    have hv1_lt : |v.1 1| < 2 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans (mem_closedBall_zero_iff.mp v.2); linarith
    have hz0_eq : 1 + (v.1 0 + v.1 1) / 64 = z 0 := by simp [v]; ring
    have hz2_eq : 1 + (v.1 0 - v.1 1) / 64 = z 2 := by simp [v]; ring
    have hz0_pos : 0 < z 0 := by nlinarith [sq_nonneg (z 2 - 1)]
    have hz2_pos : 0 < z 2 := by nlinarith [sq_nonneg (z 0 - 1)]
    -- Helper: given unit `(a, b)` and `v₀ ∈ ClosedD2` mapping to `cliffordParam 1 (0, 0) = (1, 0, 1, 0)`,
    -- replacing `v₀` by `v` maps directly to `z = (z 0, 0, z 2, 0)`!
    have hscale : ∀ {a b v₀ : Euc 2}, ‖a‖ = 1 → ‖b‖ = 1 → ‖v₀‖ ≤ 1 →
        swarmPsiShift (a4CliffordTwist (torusThickMap a b v₀)) = DiffTop.cliffordParam 1 (0, 0) →
        swarmPsiShift (a4CliffordTwist (torusThickMap a b v.1)) = z := fun {a b v₀} ha hb hv₀ hpt => by
      have hv00 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 0).trans hv₀)
      have hv01 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 1).trans hv₀)
      have htw0 := a4CliffordTwist_torusThickMap ha hb
        (abs_lt.mpr ⟨by linarith [hv00.1], by linarith [hv00.2]⟩)
        (abs_lt.mpr ⟨by linarith [hv01.1], by linarith [hv01.2]⟩)
      have htwv := a4CliffordTwist_torusThickMap ha hb hv0_lt hv1_lt
      have hr1_pos : 0 < 1 + (v₀ 0 + v₀ 1) / 64 := by linarith [hv00.1, hv01.1]
      have hr2_pos : 0 < 1 + (v₀ 0 - v₀ 1) / 64 := by linarith [hv00.1, hv01.2]
      have hn1 : 1 + (v₀ 0 + v₀ 1) / 64 = 1 := by
        have h := congrArg (fun w => ‖euc4FstCLM w‖) hpt
        rw [(swarmPsiShift_norms _).1, htw0] at h
        change ‖(euc4ToEuc2Prod _).1‖ = ‖euc4FstCLM (DiffTop.cliffordParam 1 (0, 0))‖ at h
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_neg, ha, mul_one,
          Real.norm_of_nonneg hr1_pos.le] at h
        have hc : ‖euc4FstCLM (DiffTop.cliffordParam 1 (0, 0))‖ ^ 2 = 1 := by
          rw [swarmV5Seal_fstCLM_norm_sq]; simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]
        nlinarith [norm_nonneg (euc4FstCLM (DiffTop.cliffordParam 1 (0, 0)))]
      have hn2 : 1 + (v₀ 0 - v₀ 1) / 64 = 1 := by
        have h := congrArg (fun w => ‖euc4SndCLM w‖) hpt
        rw [(swarmPsiShift_norms _).2, htw0] at h
        change ‖(euc4ToEuc2Prod _).2‖ = ‖euc4SndCLM (DiffTop.cliffordParam 1 (0, 0))‖ at h
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_neg, hb, mul_one,
          Real.norm_of_nonneg hr2_pos.le] at h
        have hc : ‖euc4SndCLM (DiffTop.cliffordParam 1 (0, 0))‖ ^ 2 = 1 := by
          rw [swarmV5Seal_sndCLM_norm_sq]; simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]
        nlinarith [norm_nonneg (euc4SndCLM (DiffTop.cliffordParam 1 (0, 0)))]
      have hsh_a : swarmAngleShift2D (-a) = WithLp.toLp 2 ![(1 : ℝ), 0] := by
        have h := congrArg euc4FstCLM hpt
        rw [htw0, hn1, one_smul] at h
        have hlhs : euc4FstCLM (swarmPsiShift (euc2ProdToEuc4 (-a, (1 + (v₀ 0 - v₀ 1) / 64) • -b))) =
            swarmAngleShift2D (-a) := by
          unfold swarmPsiShift
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
          congr 1; change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = -a; simp
        rw [hlhs] at h
        rw [h]; ext i; fin_cases i <;> simp [euc4FstCLM, euc4ToEuc2Prod, DiffTop.cliffordParam]
      have hsh_b : swarmAngleShift2D (-b) = WithLp.toLp 2 ![(1 : ℝ), 0] := by
        have h := congrArg euc4SndCLM hpt
        rw [htw0, hn2, one_smul] at h
        have hlhs : euc4SndCLM (swarmPsiShift (euc2ProdToEuc4 ((1 + (v₀ 0 + v₀ 1) / 64) • -a, -b))) =
            swarmAngleShift2D (-b) := by
          unfold swarmPsiShift
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
          congr 1; change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = -b; simp
        rw [hlhs] at h
        rw [h]; ext i; fin_cases i <;> simp [euc4SndCLM, euc4ToEuc2Prod, DiffTop.cliffordParam]
      rw [htwv, hz0_eq, hz2_eq]
      unfold swarmPsiShift
      have hf : euc4FstCLM (euc2ProdToEuc4 (z 0 • -a, z 2 • -b)) = z 0 • -a := by
        change (euc4ToEuc2Prod _).1 = _; simp
      have hs : euc4SndCLM (euc2ProdToEuc4 (z 0 • -a, z 2 • -b)) = z 2 • -b := by
        change (euc4ToEuc2Prod _).2 = _; simp
      rw [hf, hs, swarmAngleShift2D_smul_pos hz0_pos, swarmAngleShift2D_smul_pos hz2_pos,
        hsh_a, hsh_b]
      ext i; fin_cases i
      · change z 0 * 1 = z 0; ring
      · change z 0 * 0 = z 1; rw [hzQ.2.1]; ring
      · change z 2 * 1 = z 2; ring
      · change z 2 * 0 = z 3; rw [hzQ.2.2.2]; ring
    rcases h1010 with ⟨w₀, hw₀, hpt⟩
    change swarmPsiShift w₀ = DiffTop.cliffordParam 1 (0, 0) at hpt
    rw [a4ModelStage.thickening_eq] at hw₀
    rcases hw₀ with ⟨_, ⟨q, hq, rfl⟩, rfl⟩ | hU
    · have hq1_ge : (1 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖ := by
        have h0 := hq (0 : Fin 1)
        have hc : punctureCenter 1 (0 : Fin 1) = 0 := by ext i; fin_cases i <;> simp [punctureCenter]
        have hr : punctureRadius 1 = 1 / 16 := by unfold punctureRadius; norm_num
        simpa [hc, hr] using h0
      let invq := EuclideanGeometry.inversion (0 : Euc2) (1 / 8) (q.1 : Euc 2)
      have hinv_norm : ‖invq‖ = (1 / 64 : ℝ) / ‖(q.1 : Euc 2)‖ := by
        dsimp only [invq]
        have h := EuclideanGeometry.dist_inversion_center (0 : Euc2) (q.1 : Euc 2) (1 / 8 : ℝ)
        rw [dist_zero_right, dist_zero_right, show (1 / 8 : ℝ) ^ 2 = 1 / 64 by norm_num] at h
        exact h
      have hinv_le : ‖invq‖ ≤ 1 / 4 := by rw [hinv_norm, div_le_iff₀ (by linarith)]; linarith
      have hi0 : |invq 0| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le invq 0).trans (by linarith)
      have hi1 : |invq 1| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le invq 1).trans (by linarith)
      let q' : StandardHandle := (q.1, v)
      have hq' : q' ∈ puncturedDiscBase a4ModelStage.toThickened.genus a4ModelStage.genus_pos := hq
      have hbm : ∀ w : ClosedD2, a4ModelStage.baseMap (handleToEuc4 (q.1, w)) =
          a4CliffordTwist (torusThickMap (chordS1 (invq 0)) (chordS1 (invq 1)) w.1) := fun w => by
        have hfst : euc4FstCLM (euc2ProdToEuc4 (q.1.1, w.1)) = q.1.1 := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1, w.1))).1 = q.1.1; simp
        have hsnd : euc4SndCLM (euc2ProdToEuc4 (q.1.1, w.1)) = w.1 := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1, w.1))).2 = w.1; simp
        have h1 : a4ModelStage.baseMap (handleToEuc4 (q.1, w)) =
            a4CliffordTwist (torusChordMap (euc2ProdToEuc4
              (EuclideanGeometry.inversion (0 : Euc2) (1 / 8) (euc4FstCLM (euc2ProdToEuc4 (q.1.1, w.1))),
               euc4SndCLM (euc2ProdToEuc4 (q.1.1, w.1))))) := rfl
        rw [h1, hfst, hsnd]; rfl
      have hw'_mem : a4ModelStage.baseMap (handleToEuc4 q') ∈ a4ModelStage.toThickened.thickening := by
        rw [a4ModelStage.thickening_eq]
        exact Or.inl ⟨handleToEuc4 q', ⟨q', hq', rfl⟩, rfl⟩
      have hpt' : swarmPsiShift (a4CliffordTwist (torusThickMap (chordS1 (invq 0)) (chordS1 (invq 1)) q.2.1)) =
          DiffTop.cliffordParam 1 (0, 0) := by
        rw [← hbm q.2]; exact hpt
      have hres : swarmPsiShift (a4ModelStage.baseMap (handleToEuc4 q')) = z := by
        change swarmPsiShift (a4ModelStage.baseMap (handleToEuc4 (q.1, v))) = z
        rw [hbm v]
        exact hscale (norm_chordS1 hi0) (norm_chordS1 hi1) (mem_closedBall_zero_iff.mp q.2.2) hpt'
      exact ⟨a4ModelStage.baseMap (handleToEuc4 q'), hw'_mem, hres⟩
    · rcases mem_iUnion.mp hU with ⟨j, _, ⟨⟨⟨θ, φ⟩, v₀⟩, hdom, rfl⟩, rfl⟩
      have hw'_mem : a4ModelStage.torusMap j (torusThickMap θ.1 φ.1 v.1) ∈ a4ModelStage.toThickened.thickening := by
        rw [a4ModelStage.thickening_eq]
        exact Or.inr (mem_iUnion.mpr ⟨j, torusThickMap θ.1 φ.1 v.1, ⟨((θ, φ), v), ⟨hdom.1, trivial⟩, rfl⟩, rfl⟩)
      exact ⟨a4ModelStage.torusMap j (torusThickMap θ.1 φ.1 v.1), hw'_mem,
        hscale (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
          (mem_closedBall_zero_iff.mp v₀.2) hpt⟩

/-- Any quarter-plane point `(z₀, 0, z₂, 0)` with `1/2 ≤ z₀, z₂ ≤ 3/2` avoids `thickening r_e parabLensBdry4D`
whenever `0 < ε_c ≤ 1/64` and `r_e < ε_c / 8`. -/
lemma swarmV5Seal_quarter_disc_not_thick {ε_c r_e : ℝ}
    (hε0 : 0 < ε_c) (hε64 : ε_c ≤ 1 / 64) (hr : r_e < ε_c / 8)
    {z : Euc4} (_hzQ : z ∈ DiffTop.ModelWhitneyQuarter)
    (hz0_lo : 1 / 2 ≤ z 0) (hz0_hi : z 0 ≤ 3 / 2)
    (hz2_lo : 1 / 2 ≤ z 2) (hz2_hi : z 2 ≤ 3 / 2) :
    close2CornerEmbedUnit true (ε_c • z) ∉ Metric.thickening r_e parabLensBdry4D := by
  intro hmem
  obtain ⟨q, hqB, hdist⟩ := Metric.mem_thickening_iff.mp hmem
  set y := close2CornerEmbedUnit true (ε_c • z)
  have hrad_nn : 0 ≤ 1 - (ε_c * z 0 + ε_c * z 2) := by nlinarith
  have hy1_sq : y 1 ^ 2 = 1 - (ε_c * z 0 + ε_c * z 2) := by
    change ((1 : ℝ) * Real.sqrt (1 - (ε_c * z 0 + ε_c * z 2))) ^ 2 = _
    rw [one_mul, Real.sq_sqrt hrad_nn]
  have hy1_nn : 0 ≤ y 1 := by
    change 0 ≤ (1 : ℝ) * Real.sqrt _; rw [one_mul]; exact Real.sqrt_nonneg _
  have hy1_le : y 1 ≤ 3 / 2 := by nlinarith
  have hq1_le : |q 1| ≤ 1 := hqB.2.2.1
  have hcd : ∀ i : Fin 4, |y i - q i| ≤ dist y q := fun i => by
    rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - q) i
  have hd1 : |y 1 - q 1| ≤ dist y q := hcd 1
  have hd2 : |y 2 - q 2| ≤ dist y q := hcd 2
  have hsqdiff : |q 1 ^ 2 - y 1 ^ 2| ≤ (5 / 2 : ℝ) * dist y q := by
    have hfac : q 1 ^ 2 - y 1 ^ 2 = (q 1 + y 1) * (q 1 - y 1) := by ring
    rw [hfac, abs_mul, abs_sub_comm]
    have hsum_bd : |q 1 + y 1| ≤ 5 / 2 :=
      (abs_add_le _ _).trans (by rw [abs_of_nonneg hy1_nn]; linarith)
    nlinarith [abs_nonneg (y 1 - q 1)]
  have hy2 : y 2 = ε_c * z 2 - ε_c * z 0 := rfl
  rcases hqB.2.2.2 with hq2 | hq2
  · have hid : 2 * (ε_c * z 2) = (q 1 ^ 2 - y 1 ^ 2) - (q 2 - y 2) := by
      rw [hq2, hy1_sq, hy2]; ring
    have hd2' : |q 2 - y 2| ≤ dist y q := by rwa [abs_sub_comm]
    have hbd : |2 * (ε_c * z 2)| ≤ (7 / 2 : ℝ) * dist y q := by
      rw [hid]
      exact (abs_sub _ _).trans (by linarith)
    have hlo : ε_c ≤ 2 * (ε_c * z 2) := by nlinarith
    rw [abs_of_pos (by linarith)] at hbd; linarith
  · have hid : 2 * (ε_c * z 0) = (q 1 ^ 2 - y 1 ^ 2) + (q 2 - y 2) := by
      rw [hq2, hy1_sq, hy2]; ring
    have hd2' : |q 2 - y 2| ≤ dist y q := by rwa [abs_sub_comm]
    have hbd : |2 * (ε_c * z 0)| ≤ (7 / 2 : ℝ) * dist y q := by
      rw [hid]
      exact (abs_add_le _ _).trans (by linarith)
    have hlo : ε_c ≤ 2 * (ε_c * z 0) := by nlinarith
    rw [abs_of_pos (by linarith)] at hbd; linarith

set_option maxHeartbeats 800000 in
/-- **Exact Own-Body `EmbeddedDisc2D` on `m2.W' l`**:
For every `l : κ`, constructs `D_body : EmbeddedDisc2D` with `D_body.disc ⊆ ball 0 (7/16)`
covering every interior point `x` (`‖x.1‖ < 7/16`) where `(m2.W' l).core x ∈ body_l.thickening ∪
range punc_l.framing`, strictly avoiding the unique symmetric-sphere hit `x_sym' l`, and having
`(m2.W' l).core x = (W₀ l).core x ∈ CC.chart l '' closedBall 0 4` on all of `D_body.disc` (hence
automatically avoiding every `U_{k,b} ∩ W'_l` hit via `fb.U_avoid_whitney_in_chart`!). -/
theorem swarmV5Seal_exists_body_embeddedDisc
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2 fb pre)
    (l : fb.B.S3.S.κ)
    {x_sym' : ClosedD2} (hxsym_hit : (m2.W' l).core x_sym' = pre.sym_q l) :
    ∃ D_body : EmbeddedDisc2D,
      D_body.disc ⊆ Metric.ball (0 : Euc 2) (7 / 16) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2)‖ < 7 / 16 →
        (m2.W' l).core x ∈ (fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
          Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing →
        x.1 ∈ D_body.disc) ∧
      x_sym'.1 ∉ D_body.disc ∧
      (∀ x : ClosedD2, x.1 ∈ D_body.disc →
        (m2.W' l).core x = (fb.B.S3.S.whitney l).core x ∧
        (fb.B.S3.S.whitney l).core x ∈
          (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4) := by
  classical
  let C := (fb.B.S3.pkg.CC.chart l).chart
  have hR4 : 4 * C.scale < C.radius := (fb.B.S3.pkg.CC.chart l).scale_four
  let W₀ := fb.B.S3.S.whitney l
  have hC_inj4 : Set.InjOn C.scaledEmbed (Metric.closedBall (0 : Euc4) 4) :=
    C.scaledEmbed_injOn hR4.le
  -- Confirm `cliffordParam 1 (0, 0) ∈ swarmModelStage.toThickened.thickening`.
  have h1010_mem : DiffTop.cliffordParam 1 (0, 0) ∈ swarmModelStage.toThickened.thickening := by
    have hq_th : fb.B.S3.pkg.q l ∈ (fb.B.S3.pkg.lift l).model.toThickened.thickening := by
      have hbi := (fb.B.S3.pkg.lift l).body_core_inter_whitney
      have hmem : C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ∈
          (fb.B.S3.pkg.lift l).model.toThickened.coreSurface := by
        have : C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ∈
            {C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0))} := Set.mem_singleton _
        rw [← hbi] at this; exact this.1
      rw [fb.B.S3.pkg.q_eq l]
      exact (fb.B.S3.pkg.lift l).model.toThickened.coreSurface_subset hmem
    rw [fb.B.S3.pkg.q_eq l] at hq_th
    have hB_eq : (fb.B.S3.pkg.lift l).model.toThickened.thickening =
        C.scaledEmbed '' swarmModelStage.toThickened.thickening := by
      rw [fb.B.S3.pkg.lift_eq_canonical l]; rfl
    rw [hB_eq] at hq_th
    obtain ⟨w, hw, hEq⟩ := hq_th
    have h1010_4 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.closedBall (0 : Euc4) 4 := by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
      nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
    have hw_eq : w = DiffTop.cliffordParam 1 (0, 0) :=
      hC_inj4 (swarmW05_body_subset_closedBall4 hw) h1010_4 hEq
    exact hw_eq ▸ hw
  -- Locate `pre.sym_q l` in `C '' closedBall 0 4` and choose `r_eff ∈ (√(1/2048), 9/64]` avoiding it.
  have hsym_ball2 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.ball (0 : Euc4) 2 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
    nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
  obtain ⟨z_s, hzs4, hzs_eq⟩ := pre.C_par_ball2_sub_corner4 l
    ⟨DiffTop.cliffordParam 1 (0, 0), Metric.ball_subset_closedBall hsym_ball2, rfl⟩
  have hzsQ : z_s ∈ DiffTop.ModelWhitneyQuarter :=
    fb.Q.hQNF_own_sub l (pre.x_sym l) z_s hzs4 ((pre.x_sym_hit l).trans hzs_eq.symm)
  have hzs_not_bp : z_s ∉ swarmModelStage.toThickened.thickening ∪ Set.range swarmModelPuncture.framing := by
    intro hmem
    have hmemM : pre.sym_q l ∈ (fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
        Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing := by
      change (pre.C_par l).scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ∈ _
      rw [← hzs_eq]
      rcases hmem with hB | hP
      · left; rw [fb.B.S3.pkg.lift_eq_canonical l]; exact ⟨z_s, hB, rfl⟩
      · right; rcases hP with ⟨p, rfl⟩; rw [fb.B.S3.pkg.lift_eq_canonical l]; exact ⟨p, rfl⟩
    exact Set.disjoint_left.mp (pre.chart_ball2_avoid_orig_body_punc l l)
      ⟨DiffTop.cliffordParam 1 (0, 0), hsym_ball2, rfl⟩ hmemM
  have hzs_gt : (1 / 2048 : ℝ) < (z_s 0 - 1) ^ 2 + (z_s 2 - 1) ^ 2 := by
    by_contra hle; push Not at hle
    exact hzs_not_bp ((swarmV5Seal_modelBody_inter_quarter_iff hzsQ h1010_mem).mpr hle)
  let r₀ : ℝ := Real.sqrt (1 / 2048)
  let r_s : ℝ := Real.sqrt ((z_s 0 - 1) ^ 2 + (z_s 2 - 1) ^ 2)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by norm_num)
  have hr₀_sq : r₀ ^ 2 = 1 / 2048 := Real.sq_sqrt (by norm_num)
  have hr₀_lt_rs : r₀ < r_s := Real.sqrt_lt_sqrt (by norm_num) hzs_gt
  have hr₀_lt_964 : r₀ < 9 / 64 := by
    have : r₀ ^ 2 < (9 / 64 : ℝ) ^ 2 := by rw [hr₀_sq]; norm_num
    nlinarith [hr₀_pos]
  let r_eff : ℝ := min (9 / 64) ((r₀ + r_s) / 2)
  have hreff_gt : r₀ < r_eff := lt_min hr₀_lt_964 (by linarith)
  have hreff_pos : 0 < r_eff := hr₀_pos.trans hreff_gt
  have hreff_le : r_eff ≤ 9 / 64 := min_le_left _ _
  have hreff_lt_rs : r_eff < r_s := (min_le_right _ _).trans_lt (by linarith)
  have hreff_sq_gt : (1 / 2048 : ℝ) < r_eff ^ 2 := by rw [← hr₀_sq]; nlinarith
  have hreff_sq_lt : r_eff ^ 2 < (z_s 0 - 1) ^ 2 + (z_s 2 - 1) ^ 2 := by
    have hrs_sq : r_s ^ 2 = (z_s 0 - 1) ^ 2 + (z_s 2 - 1) ^ 2 := Real.sq_sqrt (by positivity)
    rw [← hrs_sq]; nlinarith
  -- Smooth inverse chart `OC.inv` on `C '' ball 0 4`
  let OC : OpenChart4D_A4 M := OpenChart4D_A4.ofSmoothChart4D C hR4
  let cInv : M → Euc4 := fun m => C.scale⁻¹ • (C.e m - C.center)
  have hC_src : ∀ z ∈ Metric.ball (0 : Euc4) 4, C.scaledEmbed z ∈ C.e.source := fun z hz => by
    have hz_r : C.center + C.scale • z ∈ Metric.closedBall C.center C.radius := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg C.scale_pos.le]
      nlinarith [mem_ball_zero_iff.mp hz, C.scale_pos]
    exact C.e.map_target (C.closedBall_subset_target hz_r)
  have hcInv_left : ∀ z ∈ Metric.ball (0 : Euc4) 4, cInv (C.scaledEmbed z) = z := fun z hz => by
    have hz_r : C.center + C.scale • z ∈ C.e.target :=
      C.closedBall_subset_target (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg C.scale_pos.le]
        nlinarith [mem_ball_zero_iff.mp hz, C.scale_pos])
    dsimp only [cInv, SmoothChart4D.scaledEmbed, SmoothChart4D.scaledAffine]
    rw [C.e.right_inv hz_r, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ C.scale_pos.ne', one_smul]
  let g : Euc 2 → Euc 2 := fun x =>
    let z := cInv (discCoreMap4D W₀ x)
    WithLp.toLp 2 ![r_eff⁻¹ * (z 0 - 1), r_eff⁻¹ * (z 2 - 1)]
  let imgB4 : Set M := C.scaledEmbed '' Metric.ball (0 : Euc4) 4
  have himgB4_open : IsOpen imgB4 := by
    let affInv : Euc4 → Euc4 := fun v => C.scale⁻¹ • (v - C.center)
    have hsub : imgB4 = C.e.source ∩ C.e ⁻¹' (affInv ⁻¹' Metric.ball (0 : Euc4) 4) := by
      ext m; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hC_src z hz, by
          show cInv (C.scaledEmbed z) ∈ Metric.ball (0 : Euc4) 4
          rw [hcInv_left z hz]; exact hz⟩
      · rintro ⟨hms, hmz⟩
        refine ⟨cInv m, hmz, ?_⟩
        dsimp only [SmoothChart4D.scaledEmbed, SmoothChart4D.scaledAffine, cInv]
        rw [smul_smul, mul_inv_cancel₀ C.scale_pos.ne', one_smul, add_sub_cancel]
        exact C.e.left_inv hms
    rw [hsub]
    exact C.e.isOpen_inter_preimage
      (isOpen_ball.preimage ((continuous_id.sub continuous_const).const_smul C.scale⁻¹))
  have hW₀_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D W₀) :=
    swarmW03_contMDiff_discCoreMap4D W₀
  have hcInv_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ cInv C.e.source := by
    have hch : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e C.e.source :=
      contMDiffOn_of_mem_maximalAtlas C.e_mem_atlas
    have haff : ContDiff ℝ ∞ (fun v : Euc4 => C.scale⁻¹ • (v - C.center)) :=
      (contDiff_id.sub contDiff_const).const_smul C.scale⁻¹
    exact haff.contMDiff.comp_contMDiffOn hch
  let U₀ : Set (Euc 2) :=
    Metric.ball (0 : Euc 2) (7 / 16) ∩ (discCoreMap4D W₀ ⁻¹' imgB4) ∩ (g ⁻¹' Metric.ball (0 : Euc 2) 2)
  have hU₀_img : ∀ x ∈ U₀, discCoreMap4D W₀ x ∈ imgB4 := fun _ hx => hx.1.2
  have hU₀_src : ∀ x ∈ U₀, discCoreMap4D W₀ x ∈ C.e.source := fun x hx => by
    obtain ⟨z, hz, hze⟩ := hU₀_img x hx; rw [← hze]; exact hC_src z hz
  have hW₀_open_pre : IsOpen (discCoreMap4D W₀ ⁻¹' imgB4) := himgB4_open.preimage hW₀_sm.continuous
  have hcomp_cd : ContDiffOn ℝ ∞ (fun x => cInv (discCoreMap4D W₀ x)) (discCoreMap4D W₀ ⁻¹' imgB4) :=
    contMDiffOn_iff_contDiffOn.mp (hcInv_sm.comp hW₀_sm.contMDiffOn fun x hx => by
      obtain ⟨z, hz, hze⟩ := hx; change discCoreMap4D W₀ x ∈ C.e.source; rw [← hze]; exact hC_src z hz)
  have hg_cd_pre : ContDiffOn ℝ ∞ g (discCoreMap4D W₀ ⁻¹' imgB4) := by
    let proj02 : Euc4 → Euc 2 := fun z => WithLp.toLp 2 ![r_eff⁻¹ * (z 0 - 1), r_eff⁻¹ * (z 2 - 1)]
    have hp_cd : ContDiff ℝ ∞ proj02 :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.sub contDiff_const)
        · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.sub contDiff_const))
    exact hp_cd.comp_contDiffOn hcomp_cd
  have hU₀_pre : U₀ ⊆ discCoreMap4D W₀ ⁻¹' imgB4 := fun y hy => hy.1.2
  have hU₀_open : IsOpen U₀ := by
    have h1 : IsOpen (Metric.ball (0 : Euc 2) (7 / 16) ∩ (discCoreMap4D W₀ ⁻¹' imgB4)) :=
      isOpen_ball.inter hW₀_open_pre
    have h2 : U₀ = (Metric.ball (0 : Euc 2) (7 / 16) ∩ (discCoreMap4D W₀ ⁻¹' imgB4)) ∩
        g ⁻¹' Metric.ball (0 : Euc 2) 2 := rfl
    rw [h2]
    exact (hg_cd_pre.continuousOn.mono inter_subset_right).isOpen_inter_preimage h1 isOpen_ball
  let qPt : Euc 2 → Euc4 := fun u => WithLp.toLp 2 ![1 + r_eff * u 0, 0, 1 + r_eff * u 1, 0]
  have hqPt_props : ∀ u ∈ Metric.ball (0 : Euc 2) 2,
      qPt u ∈ DiffTop.ModelWhitneyQuarter ∧ qPt u ∈ Metric.ball (0 : Euc4) 4 ∧
      1 / 2 ≤ qPt u 0 ∧ qPt u 0 ≤ 3 / 2 ∧ 1 / 2 ≤ qPt u 2 ∧ qPt u 2 ≤ 3 / 2 := fun u hu => by
    have hu' : ‖u‖ < 2 := mem_ball_zero_iff.mp hu
    have hu0 := abs_lt.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans_lt hu')
    have hu1 := abs_lt.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans_lt hu')
    have h0lo : 1 / 2 ≤ 1 + r_eff * u 0 := by nlinarith
    have h0hi : 1 + r_eff * u 0 ≤ 3 / 2 := by nlinarith
    have h2lo : 1 / 2 ≤ 1 + r_eff * u 1 := by nlinarith
    have h2hi : 1 + r_eff * u 1 ≤ 3 / 2 := by nlinarith
    refine ⟨⟨by change 0 ≤ 1 + r_eff * u 0; linarith, rfl, by change 0 ≤ 1 + r_eff * u 1; linarith, rfl⟩,
      ?_, h0lo, h0hi, h2lo, h2hi⟩
    rw [mem_ball_zero_iff]
    have hsq : ‖qPt u‖ ^ 2 < 16 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [qPt, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith
    nlinarith [norm_nonneg (qPt u)]
  have hU₀_qPt : ∀ x ∈ U₀, cInv (discCoreMap4D W₀ x) = qPt (g x) ∧
      discCoreMap4D W₀ x = C.scaledEmbed (qPt (g x)) := fun x hx => by
    obtain ⟨z, hz4, hze⟩ := hU₀_img x hx
    have hx_cl : x ∈ ClosedD2 := Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hx.1.1)
    have hzQ : z ∈ DiffTop.ModelWhitneyQuarter :=
      fb.Q.hQNF_own_sub l ⟨x, hx_cl⟩ z (Metric.ball_subset_closedBall hz4)
        ((discCoreMap4D_eq_core W₀ ⟨x, hx_cl⟩).symm.trans hze.symm)
    have hcz : cInv (discCoreMap4D W₀ x) = z := by rw [← hze]; exact hcInv_left z hz4
    have hzg : z = qPt (g x) := by
      ext i; fin_cases i
      · change z 0 = 1 + r_eff * (r_eff⁻¹ * (cInv (discCoreMap4D W₀ x) 0 - 1))
        rw [hcz]; field_simp [hreff_pos.ne']; ring
      · exact hzQ.2.1
      · change z 2 = 1 + r_eff * (r_eff⁻¹ * (cInv (discCoreMap4D W₀ x) 2 - 1))
        rw [hcz]; field_simp [hreff_pos.ne']; ring
      · exact hzQ.2.2.2
    exact ⟨hcz.trans hzg, hze.symm.trans (congrArg C.scaledEmbed hzg)⟩
  have hg_inj : Set.InjOn g U₀ := fun x₁ hx₁ x₂ hx₂ hEq => by
    have h1 := (hU₀_qPt x₁ hx₁).2
    have h2 := (hU₀_qPt x₂ hx₂).2
    rw [hEq] at h1
    have hx₁_cl : x₁ ∈ ClosedD2 := Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hx₁.1.1)
    have hx₂_cl : x₂ ∈ ClosedD2 := Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hx₂.1.1)
    have hq4 : qPt (g x₂) ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (hqPt_props _ hx₂.2).2.1
    have := fb.hQNF_own_inj l ⟨x₁, hx₁_cl⟩ ⟨x₂, hx₂_cl⟩ (qPt (g x₂)) hq4
      ((discCoreMap4D_eq_core W₀ ⟨x₁, hx₁_cl⟩).symm.trans h1)
      ((discCoreMap4D_eq_core W₀ ⟨x₂, hx₂_cl⟩).symm.trans h2)
    exact congrArg Subtype.val this
  have hg_img : g '' U₀ = Metric.ball (0 : Euc 2) 2 := by
    ext u; constructor
    · rintro ⟨x, hx, rfl⟩; exact hx.2
    · intro hu
      obtain ⟨hQ, hB4, h0lo, h0hi, h2lo, h2hi⟩ := hqPt_props u hu
      have hnot_th : close2CornerEmbedUnit true
          ((fb.B.setup.itemC (fb.B.eκ l)).ε_c • qPt u) ∉
          Metric.thickening ((fb.B.setup.itemR (fb.B.eκ l)).r_e) parabLensBdry4D :=
        swarmV5Seal_quarter_disc_not_thick
          (fb.B.setup.itemC (fb.B.eκ l)).hε_c_pos
          (fb.B.setup.itemC (fb.B.eκ l)).hε_c_le
          (fb.B.setup.hr_e_lt_corner (fb.B.eκ l)) hQ h0lo h0hi h2lo h2hi
      obtain ⟨x, _, hx_lt, hx_eq, _⟩ := fb.Q.hQNF_own_surj l (qPt u) ⟨hQ, Metric.ball_subset_closedBall hB4⟩ hnot_th
      have hdx : discCoreMap4D W₀ x.1 = C.scaledEmbed (qPt u) :=
        (discCoreMap4D_eq_core W₀ x).trans hx_eq
      have hgx : g x.1 = u := by
        have hcz : cInv (discCoreMap4D W₀ x.1) = qPt u := by rw [hdx]; exact hcInv_left _ hB4
        ext i; fin_cases i
        · change r_eff⁻¹ * (cInv (discCoreMap4D W₀ x.1) 0 - 1) = u 0
          rw [hcz]; change r_eff⁻¹ * (1 + r_eff * u 0 - 1) = u 0; field_simp [hreff_pos.ne']; ring
        · change r_eff⁻¹ * (cInv (discCoreMap4D W₀ x.1) 2 - 1) = u 1
          rw [hcz]; change r_eff⁻¹ * (1 + r_eff * u 1 - 1) = u 1; field_simp [hreff_pos.ne']; ring
      exact ⟨x.1, ⟨⟨mem_ball_zero_iff.mpr hx_lt, ⟨qPt u, hB4, hdx.symm⟩⟩, by rwa [mem_preimage, hgx]⟩, hgx⟩
  have hg_bij : ∀ x ∈ U₀, Function.Bijective (fderiv ℝ g x) := fun x hx => by
    have hqPt_cd : ContDiff ℝ ∞ qPt :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
        · exact contDiff_const
        · exact contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
        · exact contDiff_const)
    have hev : (fun y => cInv (discCoreMap4D W₀ y)) =ᶠ[𝓝 x] (fun y => qPt (g y)) :=
      Filter.eventually_of_mem (hU₀_open.mem_nhds hx) fun y hy => (hU₀_qPt y hy).1
    have hg_diff : DifferentiableAt ℝ g x :=
      ((hg_cd_pre.mono hU₀_pre).contDiffAt (hU₀_open.mem_nhds hx)).differentiableAt (by simp)
    have hq_diff : DifferentiableAt ℝ qPt (g x) := hqPt_cd.differentiable (by simp) (g x)
    have hfd_eq : fderiv ℝ (fun y => cInv (discCoreMap4D W₀ y)) x =
        (fderiv ℝ qPt (g x)).comp (fderiv ℝ g x) := by
      rw [hev.fderiv_eq]; exact (hq_diff.hasFDerivAt.comp x hg_diff.hasFDerivAt).fderiv
    -- `fderiv (cInv ∘ discCoreMap4D W₀) x` is injective because `W₀` has `bij_fderiv` and `cInv` is a chart!
    have hx_cl : x ∈ ClosedD2 := Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hx.1.1)
    let p0 : StandardHandle := (⟨x, hx_cl⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hW₀_bij : Function.Bijective
        (fderiv ℝ (chartAt Euc4 (W₀.extMap (handleToEuc4 p0)) ∘ W₀.extMap) (handleToEuc4 p0)) :=
      fb.B.S3.S.whitney_bij_fderiv l p0
    let ι2 : Euc 2 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
    have hι2_inj : Function.Injective ι2 := fun u v huv => by
      have h := congrArg (fun w => (euc4ToEuc2Prod w).1) huv
      simpa [ι2, euc2ProdToEuc4CLM] using h
    have hcore_inj : Function.Injective
        (fderiv ℝ (chartAt Euc4 (discCoreMap4D W₀ x) ∘ discCoreMap4D W₀) x) := by
      have hch_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (W₀.extMap (handleToEuc4 p0))) (W₀.extMap (handleToEuc4 p0)) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))
      have hdW : DifferentiableAt ℝ
          (chartAt Euc4 (W₀.extMap (handleToEuc4 p0)) ∘ W₀.extMap) (handleToEuc4 p0) :=
        (contMDiffAt_iff_contDiffAt.mp (hch_sm.comp _ W₀.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      have hcomp_eq : (chartAt Euc4 (discCoreMap4D W₀ x) ∘ discCoreMap4D W₀) =
          (chartAt Euc4 (W₀.extMap (handleToEuc4 p0)) ∘ W₀.extMap) ∘ ι2 := by
        funext u; rfl
      rw [hcomp_eq, (hdW.hasFDerivAt.comp x ι2.hasFDerivAt).fderiv]
      exact hW₀_bij.1.comp hι2_inj
    -- Transition `cInv ∘ (chartAt m).symm` has invertible derivative at `chartAt m m`.
    set m := discCoreMap4D W₀ x
    have hm_src : m ∈ C.e.source := hU₀_src x hx
    let τ : Euc4 → Euc4 := cInv ∘ (chartAt Euc4 m).symm
    let τ_inv : Euc4 → Euc4 := (chartAt Euc4 m) ∘ C.scaledEmbed
    have hτ_ev : (fun y => cInv (discCoreMap4D W₀ y)) =ᶠ[𝓝 x]
        τ ∘ (chartAt Euc4 m ∘ discCoreMap4D W₀) := by
      have hmem : ∀ᶠ y in 𝓝 x, discCoreMap4D W₀ y ∈ (chartAt Euc4 m).source :=
        hW₀_sm.continuous.continuousAt.preimage_mem_nhds
          ((chartAt Euc4 m).open_source.mem_nhds (mem_chart_source _ _))
      exact hmem.mono fun y hy => by
        change cInv (discCoreMap4D W₀ y) = cInv ((chartAt Euc4 m).symm (chartAt Euc4 m (discCoreMap4D W₀ y)))
        rw [(chartAt Euc4 m).left_inv hy]
    obtain ⟨z0, hz0_4, hz0_eq⟩ := hU₀_img x hx
    have hτ_sm : ContDiffAt ℝ ∞ τ (chartAt Euc4 m m) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 m).symm (chartAt Euc4 m m) :=
        (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 m).open_target.mem_nhds (mem_chart_target _ _))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ cInv ((chartAt Euc4 m).symm (chartAt Euc4 m m)) := by
        rw [(chartAt Euc4 m).left_inv (mem_chart_source _ _)]
        exact hcInv_sm.contMDiffAt (C.e.open_source.mem_nhds hm_src)
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)
    have hτinv_sm : ContDiffAt ℝ ∞ τ_inv (cInv m) := by
      have hc0 : cInv m = z0 := by rw [show m = C.scaledEmbed z0 from hz0_eq.symm]; exact hcInv_left z0 hz0_4
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.scaledEmbed (cInv m) :=
        OC.smooth_on.contMDiffAt (isOpen_ball.mem_nhds (hc0 ▸ hz0_4))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 m) (C.scaledEmbed (cInv m)) := by
        rw [hc0, hz0_eq]
        exact (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 m).open_source.mem_nhds (mem_chart_source _ _))
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)
    have hτ_linv : τ_inv ∘ τ =ᶠ[𝓝 (chartAt Euc4 m m)] id := by
      have ho : IsOpen ((chartAt Euc4 m).target ∩ (chartAt Euc4 m).symm ⁻¹' imgB4) :=
        (chartAt Euc4 m).continuousOn_symm.isOpen_inter_preimage (chartAt Euc4 m).open_target himgB4_open
      have hmem : chartAt Euc4 m m ∈ (chartAt Euc4 m).target ∩ (chartAt Euc4 m).symm ⁻¹' imgB4 :=
        ⟨mem_chart_target _ _, by rw [mem_preimage, (chartAt Euc4 m).left_inv (mem_chart_source _ _)]; exact hU₀_img x hx⟩
      exact Filter.eventually_of_mem (ho.mem_nhds hmem) fun v hv => by
        obtain ⟨zv, hzv4, hzv_eq⟩ := hv.2
        change chartAt Euc4 m (C.scaledEmbed (cInv ((chartAt Euc4 m).symm v))) = v
        rw [← hzv_eq, hcInv_left zv hzv4, hzv_eq, (chartAt Euc4 m).right_inv hv.1]
    have hτ_inj : Function.Injective (fderiv ℝ τ (chartAt Euc4 m m)) := by
      have hτpt : τ (chartAt Euc4 m m) = cInv m := by
        change cInv ((chartAt Euc4 m).symm (chartAt Euc4 m m)) = cInv m
        rw [(chartAt Euc4 m).left_inv (mem_chart_source _ _)]
      have hfd := (((hτpt ▸ hτinv_sm.differentiableAt (by simp)).hasFDerivAt.comp _
        (hτ_sm.differentiableAt (by simp)).hasFDerivAt).fderiv)
      rw [hτ_linv.fderiv_eq, fderiv_id] at hfd
      intro u v huv
      have := congrArg (fderiv ℝ τ_inv (τ (chartAt Euc4 m m))) huv
      simpa only [← ContinuousLinearMap.comp_apply, ← hfd, ContinuousLinearMap.id_apply] using this
    have hd_core : DifferentiableAt ℝ (chartAt Euc4 m ∘ discCoreMap4D W₀) x := by
      have hcmd := (contMDiffAt_iff.mp (hW₀_sm.contMDiffAt (x := x))).2
      exact (hcmd.contDiffAt (by simp [modelWithCornersSelf_coe])).differentiableAt (by simp)
    have hcinv_inj : Function.Injective (fderiv ℝ (fun y => cInv (discCoreMap4D W₀ y)) x) := by
      rw [hτ_ev.fderiv_eq, ((hτ_sm.differentiableAt (by simp)).hasFDerivAt.comp x hd_core.hasFDerivAt).fderiv]
      exact hτ_inj.comp hcore_inj
    have hg_fd_inj : Function.Injective (fderiv ℝ g x) := fun u v huv =>
      hcinv_inj (by rw [hfd_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, huv])
    exact ⟨hg_fd_inj, LinearMap.injective_iff_surjective.mp hg_fd_inj⟩
  -- Invert 2D diffeomorphism `g : U₀ → ball 0 2` smoothly by crossing with `id : Euc 2 → Euc 2`.
  let G4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (g (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let U4 : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U₀}
  have hU4_open : IsOpen U4 := hU₀_open.preimage (continuous_fst.comp euc4ProdCLE.continuous)
  have hG4_cd : ContDiffOn ℝ ∞ G4 U4 :=
    euc4ProdCLE.symm.contDiff.comp_contDiffOn
      (((hg_cd_pre.mono hU₀_pre).comp
        (contDiff_fst.comp euc4ProdCLE.contDiff).contDiffOn fun _ hz => hz).prodMk
        (contDiff_snd.comp euc4ProdCLE.contDiff).contDiffOn)
  have hG4_inj : Set.InjOn G4 U4 := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h1 := congrArg (fun w => (euc4ToEuc2Prod w).1) hEq
    have h2 := congrArg (fun w => (euc4ToEuc2Prod w).2) hEq
    simp only [G4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext (hg_inj hz₁ hz₂ h1) h2)
  have hG4_bij : ∀ z ∈ U4, Function.Bijective (fderiv ℝ (chartAt Euc4 (G4 z) ∘ G4) z) := fun z hz => by
    have hgd : DifferentiableAt ℝ g (euc4ToEuc2Prod z).1 :=
      ((hg_cd_pre.mono hU₀_pre).contDiffAt (hU₀_open.mem_nhds hz)).differentiableAt (by simp)
    have hfd : HasFDerivAt G4
        (euc2ProdToEuc4CLM.comp (((fderiv ℝ g (euc4ToEuc2Prod z).1).comp euc4FstCLM).prod euc4SndCLM)) z :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp z ((hgd.hasFDerivAt.comp z euc4FstCLM.hasFDerivAt).prodMk euc4SndCLM.hasFDerivAt)
    have hch : chartAt Euc4 (G4 z) ∘ G4 = G4 := rfl
    rw [hch, hfd.fderiv]
    have hinj : Function.Injective
        (euc2ProdToEuc4CLM.comp (((fderiv ℝ g (euc4ToEuc2Prod z).1).comp euc4FstCLM).prod euc4SndCLM)) := fun a b hab => by
      have h1 := congrArg (fun w => (euc4ToEuc2Prod w).1) hab
      have h2 := congrArg (fun w => (euc4ToEuc2Prod w).2) hab
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, euc2ProdToEuc4CLM,
        ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod a, ← euc2ProdToEuc4_euc4ToEuc2Prod b]
      exact congrArg euc2ProdToEuc4 (Prod.ext ((hg_bij _ hz).1 h1) h2)
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  obtain ⟨e4, he4_atlas, _, he4_tgt, he4_symm, _⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv hU4_open hG4_cd.contMDiffOn hG4_inj hG4_bij
  have he4_src : ∀ u ∈ Metric.ball (0 : Euc 2) 2, euc2ProdToEuc4 (u, 0) ∈ e4.source := fun u hu => by
    obtain ⟨x, hxU, hgx⟩ := (hg_img.symm ▸ hu : u ∈ g '' U₀)
    have hzU : euc2ProdToEuc4 (x, 0) ∈ U4 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (x, 0))).1 ∈ U₀; simpa using hxU
    have hG4x : G4 (euc2ProdToEuc4 (x, 0)) = euc2ProdToEuc4 (u, 0) := by
      simp [G4, hgx]
    rw [← hG4x, ← he4_symm _ hzU]; exact e4.map_target (he4_tgt ▸ hzU)
  let e : Euc 2 → Euc 2 := fun u => (euc4ToEuc2Prod (e4 (euc2ProdToEuc4 (u, 0)))).1
  have he_mem_U₀ : ∀ u ∈ Metric.ball (0 : Euc 2) 2, e u ∈ U₀ := fun u hu => by
    change e4 (euc2ProdToEuc4 (u, 0)) ∈ U4
    rw [← he4_tgt]; exact e4.map_source (he4_src u hu)
  have he_left : ∀ u ∈ Metric.ball (0 : Euc 2) 2, g (e u) = u := fun u hu => by
    have hs := he4_src u hu
    have ht : e4 (euc2ProdToEuc4 (u, 0)) ∈ U4 := he4_tgt ▸ e4.map_source hs
    have h := (he4_symm _ ht).symm.trans (e4.left_inv hs)
    have h1 := congrArg (fun w => (euc4ToEuc2Prod w).1) h
    simpa [G4, e] using h1
  have he_right : ∀ x ∈ U₀, e (g x) = x := fun x hx => by
    have hzU : euc2ProdToEuc4 (x, 0) ∈ U4 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (x, 0))).1 ∈ U₀; simpa using hx
    have hG4x : G4 (euc2ProdToEuc4 (x, 0)) = euc2ProdToEuc4 (g x, 0) := by simp [G4]
    have h := e4.right_inv (he4_tgt ▸ hzU)
    rw [he4_symm _ hzU, hG4x] at h
    have h1 := congrArg (fun w => (euc4ToEuc2Prod w).1) h
    simpa [e] using h1
  let D_body : EmbeddedDisc2D := {
    φ := e
    φ_inv := g
    openImg := U₀
    isOpen_img := hU₀_open
    cd_φ := by
      have he4_cd : ContDiffOn ℝ ∞ e4 e4.source :=
        contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_maximalAtlas he4_atlas)
      have hinc : ContDiff ℝ ∞ (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) :=
        euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)
      exact (contDiff_fst.comp euc4ProdCLE.contDiff).comp_contDiffOn
        (he4_cd.comp hinc.contDiffOn he4_src)
    cd_inv := hg_cd_pre.mono hU₀_pre
    maps_to := by
      ext x; constructor
      · rintro ⟨u, hu, rfl⟩; exact he_mem_U₀ u hu
      · intro hx; exact ⟨g x, hx.2, he_right x hx⟩
    left_inv := he_left
    right_inv := he_right }
  have hD_sub : D_body.disc ⊆ Metric.ball (0 : Euc 2) (7 / 16) := by
    rintro x ⟨u, hu, rfl⟩
    exact (he_mem_U₀ u (Metric.closedBall_subset_ball (by norm_num) hu)).1.1
  have hD_bodyModel : ∀ x : ClosedD2, x.1 ∈ D_body.disc →
      W₀.core x ∈ C.scaledEmbed '' swarmV5SealBodyModelDisc := by
    rintro x ⟨u, hu, hux⟩
    have hu2 : u ∈ Metric.ball (0 : Euc 2) 2 := Metric.closedBall_subset_ball (by norm_num) hu
    have hxU : x.1 ∈ U₀ := hux ▸ he_mem_U₀ u hu2
    have hgx : g x.1 = u := by rw [← hux]; exact D_body.left_inv u hu2
    refine ⟨qPt u, ⟨(hqPt_props u hu2).1, ?_⟩, ?_⟩
    · change (1 + r_eff * u 0 - 1) ^ 2 + (1 + r_eff * u 1 - 1) ^ 2 ≤ (9 / 64 : ℝ) ^ 2
      have husq : u 0 ^ 2 + u 1 ^ 2 ≤ 1 := by
        have h := sq_le_sq' (by linarith [norm_nonneg u]) (mem_closedBall_zero_iff.mp hu)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      have h1 : (1 + r_eff * u 0 - 1) ^ 2 + (1 + r_eff * u 1 - 1) ^ 2 = r_eff ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by ring
      rw [h1]; nlinarith [sq_nonneg r_eff]
    · rw [← discCoreMap4D_eq_core W₀ x, (hU₀_qPt x.1 hxU).2, hgx]
  refine ⟨D_body, hD_sub, ?_, ?_, ?_⟩
  · intro x hx_lt hx_bp
    have hWeq : (m2.W' l).core x = W₀.core x := m2.hW'_own_bodyPunc l x hx_bp
    rw [hWeq] at hx_bp
    have hx_mod : ∃ z ∈ swarmModelStage.toThickened.thickening ∪ Set.range swarmModelPuncture.framing,
        C.scaledEmbed z = W₀.core x := by
      rcases hx_bp with hB | hP
      · rw [fb.B.S3.pkg.lift_eq_canonical l] at hB
        obtain ⟨z, hz, hze⟩ := hB; exact ⟨z, Or.inl hz, hze⟩
      · rcases hP with ⟨p, hpe⟩; rw [fb.B.S3.pkg.lift_eq_canonical l] at hpe
        exact ⟨swarmModelPuncture.framing p, Or.inr ⟨p, rfl⟩, hpe⟩
    obtain ⟨z, hz_bp, hze⟩ := hx_mod
    have hz4 : z ∈ Metric.ball (0 : Euc4) 4 := by
      rcases hz_bp with hB | hP
      · exact Metric.ball_subset_ball (by norm_num) (swarmModelStage_thickening_subset_ball2 hB)
      · rcases hP with ⟨p, rfl⟩
        have hmem2 : C.scaledEmbed (swarmModelPuncture.framing p) ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) 2 := by
          apply (fb.B.S3.pkg.lift l).puncture_in_ball2
          rw [fb.B.S3.pkg.lift_eq_canonical l]; exact ⟨p, rfl⟩
        obtain ⟨z', hz'2, hz'eq⟩ := hmem2
        have hzeq : swarmModelPuncture.framing p = z' :=
          hC_inj4 (swarmW05_puncture_subset_closedBall4 ⟨p, rfl⟩)
            (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hz'2)) hz'eq.symm
        exact hzeq ▸ Metric.ball_subset_ball (by norm_num) hz'2
    have hzQ : z ∈ DiffTop.ModelWhitneyQuarter :=
      fb.Q.hQNF_own_sub l x z (Metric.ball_subset_closedBall hz4) hze.symm
    have hz_sq : (z 0 - 1) ^ 2 + (z 2 - 1) ^ 2 ≤ 1 / 2048 :=
      (swarmV5Seal_modelBody_inter_quarter_iff hzQ h1010_mem).mp hz_bp
    let u : Euc 2 := WithLp.toLp 2 ![r_eff⁻¹ * (z 0 - 1), r_eff⁻¹ * (z 2 - 1)]
    have hu_cl : u ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]
      have husq : ‖u‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [u, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
        have : (r_eff⁻¹ * (z 0 - 1)) ^ 2 + (r_eff⁻¹ * (z 2 - 1)) ^ 2 =
            ((z 0 - 1) ^ 2 + (z 2 - 1) ^ 2) / r_eff ^ 2 := by field_simp [hreff_pos.ne']
        rw [this, div_le_one (sq_pos_of_pos hreff_pos)]; linarith
      nlinarith [norm_nonneg u]
    have hgx : g x.1 = u := by
      have hcz : cInv (discCoreMap4D W₀ x.1) = z := by
        rw [discCoreMap4D_eq_core W₀ x, ← hze]; exact hcInv_left z hz4
      ext i; fin_cases i <;> simp [g, u, hcz]
    have hxU : x.1 ∈ U₀ :=
      ⟨⟨mem_ball_zero_iff.mpr hx_lt, ⟨z, hz4, hze.trans (discCoreMap4D_eq_core W₀ x).symm⟩⟩,
        by rw [mem_preimage, hgx]; exact Metric.closedBall_subset_ball (by norm_num) hu_cl⟩
    exact ⟨u, hu_cl, by rw [← hgx]; exact D_body.right_inv x.1 hxU⟩
  · intro hxs
    obtain ⟨z, ⟨hzQ, hz_sq⟩, hze⟩ := hD_bodyModel x_sym' hxs
    have hWeq : (m2.W' l).core x_sym' = W₀.core x_sym' := m2.hW'_bodyDisc_eq l x_sym' ⟨z, ⟨hzQ, hz_sq⟩, hze⟩
    obtain ⟨u, hu_cl, hux⟩ := hxs
    have hu2 : u ∈ Metric.ball (0 : Euc 2) 2 := Metric.closedBall_subset_ball (by norm_num) hu_cl
    have hxU : x_sym'.1 ∈ U₀ := hux ▸ he_mem_U₀ u hu2
    have hgx : g x_sym'.1 = u := by rw [← hux]; exact D_body.left_inv u hu2
    have hqeq : C.scaledEmbed (qPt u) = C.scaledEmbed z_s := by
      rw [← hgx, ← (hU₀_qPt x_sym'.1 hxU).2, discCoreMap4D_eq_core W₀ x_sym', ← hWeq, hxsym_hit, hzs_eq]
    have hqz : qPt u = z_s :=
      hC_inj4 (Metric.ball_subset_closedBall (hqPt_props u hu2).2.1) hzs4 hqeq
    have husq : u 0 ^ 2 + u 1 ^ 2 ≤ 1 := by
      have h := sq_le_sq' (by linarith [norm_nonneg u]) (mem_closedBall_zero_iff.mp hu_cl)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hdist_eq : (z_s 0 - 1) ^ 2 + (z_s 2 - 1) ^ 2 = r_eff ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by
      rw [← hqz]; change (1 + r_eff * u 0 - 1) ^ 2 + (1 + r_eff * u 1 - 1) ^ 2 = _; ring
    nlinarith [sq_nonneg r_eff]
  · intro x hx
    have hbm := hD_bodyModel x hx
    refine ⟨m2.hW'_bodyDisc_eq l x hbm, ?_⟩
    obtain ⟨z, ⟨hzQ, hz_sq⟩, hze⟩ := hbm
    refine ⟨z, ?_, hze⟩
    rw [mem_closedBall_zero_iff]
    have hsq : ‖z‖ ^ 2 ≤ 16 := by
      have h0 : z 0 ≤ 2 := by nlinarith [sq_nonneg (z 2 - 1)]
      have h2 : z 2 ≤ 2 := by nlinarith [sq_nonneg (z 0 - 1)]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs, hzQ.2.1, hzQ.2.2.2]
      nlinarith [hzQ.1, hzQ.2.2.1]
    nlinarith [norm_nonneg z]

end OwnBodyEmbeddedDisc

/-! ## Section 4: Disjoint Guiding-Arc Ellipses & Pre-Chosen-Ellipse Clean Pipe Step -/

section DisjointArcEllipsesAndPipe

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma swarmV5Seal_bij_fderiv_of_homeo {Ψ : Euc 2 ≃ₜ Euc 2}
    (h1 : ContDiff ℝ ∞ Ψ) (h2 : ContDiff ℝ ∞ Ψ.symm) (x : Euc 2) :
    Function.Bijective (fderiv ℝ Ψ x) := by
  have hcomp : (fderiv ℝ Ψ.symm (Ψ x)).comp (fderiv ℝ Ψ x) = ContinuousLinearMap.id ℝ (Euc 2) := by
    have h := ((h2.differentiable (by simp) (Ψ x)).hasFDerivAt.comp x
      (h1.differentiable (by simp) x).hasFDerivAt).fderiv
    have hid : (Ψ.symm : Euc 2 → Euc 2) ∘ Ψ = id := funext Ψ.symm_apply_apply
    rw [hid, fderiv_id] at h; exact h.symm
  have hinj : Function.Injective (fderiv ℝ Ψ x) := fun u v huv => by
    have := congrArg (fderiv ℝ Ψ.symm (Ψ x)) huv
    simpa only [← ContinuousLinearMap.comp_apply, hcomp, ContinuousLinearMap.id_apply] using this
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private lemma swarmV5Seal_bij_fderiv_euc4_of_inv {S4 S4_inv : Euc4 → Euc4}
    (h1 : ContDiff ℝ ∞ S4) (h2 : ContDiff ℝ ∞ S4_inv) (hlinv : ∀ z, S4_inv (S4 z) = z) (z : Euc4) :
    Function.Bijective (fderiv ℝ S4 z) := by
  have hcomp : (fderiv ℝ S4_inv (S4 z)).comp (fderiv ℝ S4 z) = ContinuousLinearMap.id ℝ Euc4 := by
    have h := ((h2.differentiable (by simp) (S4 z)).hasFDerivAt.comp z
      (h1.differentiable (by simp) z).hasFDerivAt).fderiv
    have hid : S4_inv ∘ S4 = id := funext hlinv
    rw [hid, fderiv_id] at h; exact h.symm
  have hinj : Function.Injective (fderiv ℝ S4 z) := fun u v huv => by
    have := congrArg (fderiv ℝ S4_inv (S4 z)) huv
    simpa only [← ContinuousLinearMap.comp_apply, hcomp, ContinuousLinearMap.id_apply] using this
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **Routing `m` Pairwise-Disjoint Smooth Arc-Ellipses inside `ball 0 R` (`0 < R`)**:
Given a finite obstacle set `Z`, a single smooth closed disc `D_obs ⊆ ball 0 R`, and `m` pairs
`(a i, b i)` of `2m` pairwise-distinct points in `ball 0 R \ (Z ∪ D_obs.disc)`, produces `m`
global `C^∞` diffeomorphisms `Φ i : Euc 2 ≃ₜ Euc 2` and interior points `xs i, xe i ∈ OpenD2`
such that the closed discs `Φ i '' ClosedD2` are pairwise disjoint inside `ball 0 R \ (Z ∪ D_obs.disc)`
and satisfy `Φ i (xs i) = a i`, `Φ i (xe i) = b i`. -/
theorem swarmV5Seal_exists_disjoint_arc_ellipses
    {R : ℝ} (hR : 0 < R)
    {Z : Set (Euc 2)} (hZ_fin : Z.Finite)
    (D_obs : EmbeddedDisc2D) (hD_sub : D_obs.disc ⊆ Metric.ball (0 : Euc 2) R)
    (m : ℕ) (a b : Fin m → Euc 2)
    (ha_mem : ∀ i, a i ∈ Metric.ball (0 : Euc 2) R ∧ a i ∉ Z ∧ a i ∉ D_obs.disc)
    (hb_mem : ∀ i, b i ∈ Metric.ball (0 : Euc 2) R ∧ b i ∉ Z ∧ b i ∉ D_obs.disc)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_disj : ∀ i j, a i ≠ b j) :
    ∃ (Φ : Fin m → (Euc 2 ≃ₜ Euc 2)) (xs xe : Fin m → Euc 2),
      (∀ i, ContDiff ℝ ∞ (Φ i) ∧ ContDiff ℝ ∞ (Φ i).symm) ∧
      (∀ i, xs i ∈ OpenD2 ∧ xe i ∈ OpenD2 ∧ xs i ≠ xe i) ∧
      (∀ i, Φ i (xs i) = a i ∧ Φ i (xe i) = b i) ∧
      (∀ i, Φ i '' ClosedD2 ⊆ Metric.ball (0 : Euc 2) R) ∧
      (∀ i, Disjoint (Φ i '' ClosedD2) Z) ∧
      (∀ i, Disjoint (Φ i '' ClosedD2) D_obs.disc) ∧
      Pairwise (fun i j => Disjoint (Φ i '' ClosedD2) (Φ j '' ClosedD2)) := by
  classical
  -- Rescale `ball 0 R` to `OpenD2 = ball 0 1`.
  let sc : Euc 2 ≃ₜ Euc 2 :=
    { toFun := fun u => R • u
      invFun := fun u => R⁻¹ • u
      left_inv := fun u => by simp [smul_smul, inv_mul_cancel₀ hR.ne']
      right_inv := fun u => by simp [smul_smul, mul_inv_cancel₀ hR.ne']
      continuous_toFun := continuous_id.const_smul R
      continuous_invFun := continuous_id.const_smul R⁻¹ }
  have hsc_cd : ContDiff ℝ ∞ sc := contDiff_id.const_smul R
  have hsc_inv_cd : ContDiff ℝ ∞ sc.symm := contDiff_id.const_smul R⁻¹
  have hsc_ball : ∀ x : Euc 2, sc.symm x ∈ OpenD2 ↔ x ∈ Metric.ball (0 : Euc 2) R := fun x => by
    rw [OpenD2, mem_ball_zero_iff, mem_ball_zero_iff]
    change ‖R⁻¹ • x‖ < 1 ↔ ‖x‖ < R
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_lt_iff₀ hR, mul_one]
  let D0 : EmbeddedDisc2D :=
    { φ := fun u => sc.symm (D_obs.φ u)
      φ_inv := fun y => D_obs.φ_inv (sc y)
      openImg := sc.symm '' D_obs.openImg
      isOpen_img := sc.symm.isOpenMap _ D_obs.isOpen_img
      cd_φ := hsc_inv_cd.comp_contDiffOn D_obs.cd_φ
      cd_inv := D_obs.cd_inv.comp hsc_cd.contDiffOn (by
        rintro y ⟨w, hw, rfl⟩; change R • (R⁻¹ • w) ∈ D_obs.openImg
        rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]; exact hw)
      maps_to := by rw [← D_obs.maps_to, Set.image_image]
      left_inv := fun u hu => by rw [sc.apply_symm_apply, D_obs.left_inv u hu]
      right_inv := fun y hy => by
        rcases hy with ⟨w, hw, rfl⟩; rw [sc.apply_symm_apply, D_obs.right_inv w hw] }
  -- Induct on `n` with `Z'` generalized so prefix ellipses automatically avoid `{a' last, b' last}`.
  have hind : ∀ (n : ℕ) (Z' : Set (Euc 2)), Z'.Finite →
      ∀ (a' b' : Fin n → Euc 2),
      (∀ i, a' i ∈ OpenD2 ∧ a' i ∉ Z' ∧ a' i ∉ D0.disc) →
      (∀ i, b' i ∈ OpenD2 ∧ b' i ∉ Z' ∧ b' i ∉ D0.disc) →
      Function.Injective a' → Function.Injective b' → (∀ i j, a' i ≠ b' j) →
      ∃ (Φ : Fin n → (Euc 2 ≃ₜ Euc 2)) (xs xe : Fin n → Euc 2) (E : Fin n → EmbeddedDisc2D),
        (∀ i, (E i).disc = Φ i '' ClosedD2) ∧
        (∀ i, ContDiff ℝ ∞ (Φ i) ∧ ContDiff ℝ ∞ (Φ i).symm) ∧
        (∀ i, xs i ∈ OpenD2 ∧ xe i ∈ OpenD2 ∧ xs i ≠ xe i) ∧
        (∀ i, Φ i (xs i) = a' i ∧ Φ i (xe i) = b' i) ∧
        (∀ i, Φ i '' ClosedD2 ⊆ OpenD2) ∧
        (∀ i, Disjoint (Φ i '' ClosedD2) Z') ∧
        (∀ i, Disjoint (Φ i '' ClosedD2) D0.disc) ∧
        Pairwise (fun i j => Disjoint (Φ i '' ClosedD2) (Φ j '' ClosedD2)) := by
    intro n
    induction n with
    | zero =>
      intro _ _ _ _ _ _ _ _ _
      exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0, fun i _ => i.elim0⟩
    | succ n ih =>
      intro Z' hZ' a' b' ha' hb' hainj hbinj hab'
      let aLast := a' (Fin.last n)
      let bLast := b' (Fin.last n)
      let Z_pre : Set (Euc 2) := Z' ∪ {aLast, bLast}
      have hZpre_fin : Z_pre.Finite := hZ'.union ((Set.finite_singleton _).union (Set.finite_singleton _))
      have hne_last : ∀ i : Fin n, i.castSucc ≠ Fin.last n := fun i => Fin.castSucc_lt_last i |>.ne
      obtain ⟨Φp, xsp, xep, Ep, hEp_eq, hΦp_cd, hxsp_in, hΦp_end, hΦp_sub, hΦp_Z, hΦp_D0, hΦp_pw⟩ :=
        ih Z_pre hZpre_fin (fun i => a' i.castSucc) (fun i => b' i.castSucc)
          (fun i => ⟨(ha' _).1, fun h => by
            rcases h with h | (h | h)
            · exact (ha' _).2.1 h
            · exact hne_last i (hainj h)
            · exact hab' i.castSucc (Fin.last n) h, (ha' _).2.2⟩)
          (fun i => ⟨(hb' _).1, fun h => by
            rcases h with h | (h | h)
            · exact (hb' _).2.1 h
            · exact (hab' (Fin.last n) i.castSucc h.symm)
            · exact hne_last i (hbinj h), (hb' _).2.2⟩)
          (fun i j h => Fin.castSucc_injective n (hainj h))
          (fun i j h => Fin.castSucc_injective n (hbinj h))
          (fun i j => hab' i.castSucc j.castSucc)
      let D_all : Fin (n + 1) → EmbeddedDisc2D := Fin.cons D0 Ep
      have hD0_sub : D0.disc ⊆ OpenD2 := by
        rintro _ ⟨u, hu, rfl⟩; exact (hsc_ball _).mpr (hD_sub ⟨u, hu, rfl⟩)
      have hDall_sub : ∀ r, (D_all r).disc ⊆ OpenD2 := Fin.cases hD0_sub (fun i => by
        change (Ep i).disc ⊆ OpenD2; rw [hEp_eq i]; exact hΦp_sub i)
      have hDall_pw : Pairwise fun r₁ r₂ => Disjoint (D_all r₁).disc (D_all r₂).disc := by
        intro r₁ r₂
        refine Fin.cases ?_ (fun i => ?_) r₁ <;> refine Fin.cases ?_ (fun j => ?_) r₂ <;> intro hne
        · exact (hne rfl).elim
        · change Disjoint D0.disc (Ep j).disc; rw [hEp_eq j]; exact (hΦp_D0 j).symm
        · change Disjoint (Ep i).disc D0.disc; rw [hEp_eq i]; exact hΦp_D0 i
        · change Disjoint (Ep i).disc (Ep j).disc; rw [hEp_eq i, hEp_eq j]
          exact hΦp_pw (fun h => hne (by subst h; rfl))
      have hDall_ends : ∀ r, aLast ∉ (D_all r).disc ∧ bLast ∉ (D_all r).disc :=
        Fin.cases ⟨(ha' (Fin.last n)).2.2, (hb' (Fin.last n)).2.2⟩ fun i => by
          change aLast ∉ (Ep i).disc ∧ bLast ∉ (Ep i).disc; rw [hEp_eq i]
          exact ⟨fun h => Set.disjoint_left.mp (hΦp_Z i) h (Or.inr (Or.inl rfl)),
            fun h => Set.disjoint_left.mp (hΦp_Z i) h (Or.inr (Or.inr rfl))⟩
      let Z_eff : Set (Euc 2) := Z' \ ⋃ r, (D_all r).disc
      obtain ⟨Ψ, y_arc, δ, hδ_pos, hΨ_cd, hΨinv_cd, _, hΨ_a, hΨ_b, hΨ_rect⟩ :=
        exists_arc_avoiding_disjoint_closedDiscs_openD2 aLast bLast (hab' (Fin.last n) (Fin.last n))
          (ha' (Fin.last n)).1 (hb' (Fin.last n)).1 (hZ'.subset sdiff_subset)
          (fun h => (ha' (Fin.last n)).2.1 h.1) (fun h => (hb' (Fin.last n)).2.1 h.1)
          D_all hDall_sub hDall_pw hDall_ends
          (fun r => Set.disjoint_left.mpr fun _ hx hz => hz.2 (mem_iUnion.mpr ⟨r, hx⟩))
      let a_ell : ℝ := 1 / 4 + δ / 2
      let b_ell : ℝ := δ / 2
      have ha_pos : 0 < a_ell := by positivity
      have hb_pos : 0 < b_ell := by positivity
      let c_ell : Euc 2 := WithLp.toLp 2 ![0, y_arc]
      let L_fwd : Euc 2 → Euc 2 := fun u => c_ell + WithLp.toLp 2 ![a_ell * u 0, b_ell * u 1]
      let L_inv : Euc 2 → Euc 2 := fun v => WithLp.toLp 2 ![(v - c_ell) 0 / a_ell, (v - c_ell) 1 / b_ell]
      have hLf_cd : ContDiff ℝ ∞ L_fwd :=
        contDiff_const.add ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j => by
          fin_cases j
          · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
          · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))
      have hLi_cd : ContDiff ℝ ∞ L_inv :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j => by
          fin_cases j
          · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (contDiff_id.sub contDiff_const)).div_const a_ell
          · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (contDiff_id.sub contDiff_const)).div_const b_ell)
      let Φ_last : Euc 2 ≃ₜ Euc 2 :=
        { toFun := fun u => Ψ (L_fwd u)
          invFun := fun y => L_inv (Ψ.symm y)
          left_inv := fun u => by
            dsimp only; rw [Ψ.symm_apply_apply]; ext j; fin_cases j
            · change (c_ell + WithLp.toLp 2 ![a_ell * u 0, b_ell * u 1] - c_ell) 0 / a_ell = u 0
              rw [add_sub_cancel_left]; exact mul_div_cancel_left₀ _ ha_pos.ne'
            · change (c_ell + WithLp.toLp 2 ![a_ell * u 0, b_ell * u 1] - c_ell) 1 / b_ell = u 1
              rw [add_sub_cancel_left]; exact mul_div_cancel_left₀ _ hb_pos.ne'
          right_inv := fun y => by
            have hrl : L_fwd (L_inv (Ψ.symm y)) = Ψ.symm y := by
              ext j; fin_cases j
              · change c_ell 0 + a_ell * ((Ψ.symm y - c_ell) 0 / a_ell) = Ψ.symm y 0
                rw [mul_div_cancel₀ _ ha_pos.ne']; simp [PiLp.sub_apply]
              · change c_ell 1 + b_ell * ((Ψ.symm y - c_ell) 1 / b_ell) = Ψ.symm y 1
                rw [mul_div_cancel₀ _ hb_pos.ne']; simp [PiLp.sub_apply]
            change Ψ (L_fwd (L_inv (Ψ.symm y))) = y; rw [hrl, Ψ.apply_symm_apply]
          continuous_toFun := hΨ_cd.continuous.comp hLf_cd.continuous
          continuous_invFun := hLi_cd.continuous.comp hΨinv_cd.continuous }
      let E_last : EmbeddedDisc2D :=
        EmbeddedDisc2D.ofGlobalDiffeoEllipse Ψ hΨ_cd hΨinv_cd c_ell ha_pos hb_pos
      have hEl_safe : ∀ u ∈ ClosedD2,
          Φ_last u ∈ OpenD2 ∧ Φ_last u ∉ Z' ∧ ∀ r, Φ_last u ∉ (D_all r).disc := fun u hu => by
        have hu0 : |u 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans (mem_closedBall_zero_iff.mp hu)
        have hu1 : |u 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans (mem_closedBall_zero_iff.mp hu)
        have hv0 : |(L_fwd u) 0| ≤ 1 / 4 + δ := by
          have : (L_fwd u) 0 = a_ell * u 0 := by simp [L_fwd, c_ell]
          rw [this, abs_mul, abs_of_pos ha_pos]; dsimp only [a_ell]; nlinarith
        have hv1 : |(L_fwd u) 1 - y_arc| ≤ δ := by
          have : (L_fwd u) 1 - y_arc = b_ell * u 1 := by simp [L_fwd, c_ell]
          rw [this, abs_mul, abs_of_pos hb_pos]; dsimp only [b_ell]; nlinarith
        obtain ⟨hO, hZe, hD⟩ := hΨ_rect (L_fwd u) hv0 hv1
        exact ⟨hO, fun h => hZe ⟨h, fun hm => by rcases mem_iUnion.mp hm with ⟨r, hr⟩; exact hD r hr⟩, hD⟩
      let xs_l : Euc 2 := WithLp.toLp 2 ![-(1 / 4 : ℝ) / a_ell, 0]
      let xe_l : Euc 2 := WithLp.toLp 2 ![(1 / 4 : ℝ) / a_ell, 0]
      have hdiv_lt : (1 / 4 : ℝ) / a_ell < 1 := by rw [div_lt_one ha_pos]; dsimp only [a_ell]; linarith
      have hdiv_nn : 0 ≤ (1 / 4 : ℝ) / a_ell := by positivity
      have hxsl_in : xs_l ∈ OpenD2 := by
        rw [OpenD2, mem_ball_zero_iff]
        have hsq : ‖xs_l‖ ^ 2 = ((1 / 4 : ℝ) / a_ell) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [xs_l, Real.norm_eq_abs, abs_of_pos ha_pos]
        nlinarith [norm_nonneg xs_l]
      have hxel_in : xe_l ∈ OpenD2 := by
        rw [OpenD2, mem_ball_zero_iff]
        have hsq : ‖xe_l‖ ^ 2 = ((1 / 4 : ℝ) / a_ell) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [xe_l, Real.norm_eq_abs, abs_of_pos ha_pos]
        nlinarith [norm_nonneg xe_l]
      have hxse_ne : xs_l ≠ xe_l := fun h => by
        have h0 : -(1 / 4 : ℝ) / a_ell = (1 / 4 : ℝ) / a_ell := congrArg (fun v : Euc 2 => v 0) h
        field_simp [ha_pos.ne'] at h0; linarith
      refine ⟨Fin.snoc Φp Φ_last, Fin.snoc xsp xs_l, Fin.snoc xep xe_l, Fin.snoc Ep E_last,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i => by simp [hEp_eq i]); simp; rfl
      · refine Fin.lastCases ?_ (fun i => by simp [hΦp_cd i])
        simp; exact ⟨hΨ_cd.comp hLf_cd, hLi_cd.comp hΨinv_cd⟩
      · refine Fin.lastCases ?_ (fun i => by simp only [Fin.snoc_castSucc]; exact hxsp_in i)
        simp only [Fin.snoc_last]; exact ⟨hxsl_in, hxel_in, hxse_ne⟩
      · refine Fin.lastCases ?_ (fun i => by simp [hΦp_end i])
        simp; constructor
        · change Ψ (L_fwd xs_l) = aLast
          have : L_fwd xs_l = WithLp.toLp 2 ![-(1 / 4 : ℝ), y_arc] := by
            ext j; fin_cases j
            · change 0 + a_ell * (-(1 / 4 : ℝ) / a_ell) = -(1 / 4 : ℝ); rw [zero_add, mul_div_cancel₀ _ ha_pos.ne']
            · change y_arc + b_ell * 0 = y_arc; ring
          rw [this, hΨ_a]
        · change Ψ (L_fwd xe_l) = bLast
          have : L_fwd xe_l = WithLp.toLp 2 ![(1 / 4 : ℝ), y_arc] := by
            ext j; fin_cases j
            · change 0 + a_ell * ((1 / 4 : ℝ) / a_ell) = 1 / 4; rw [zero_add, mul_div_cancel₀ _ ha_pos.ne']
            · change y_arc + b_ell * 0 = y_arc; ring
          rw [this, hΨ_b]
      · refine Fin.lastCases ?_ (fun i => by simp only [Fin.snoc_castSucc]; exact hΦp_sub i)
        simp only [Fin.snoc_last]; rintro _ ⟨u, hu, rfl⟩; exact (hEl_safe u hu).1
      · refine Fin.lastCases ?_ (fun i => by
          simp only [Fin.snoc_castSucc]; exact (hΦp_Z i).mono_right Set.subset_union_left)
        simp only [Fin.snoc_last]; exact Set.disjoint_left.mpr (by rintro _ ⟨u, hu, rfl⟩; exact (hEl_safe u hu).2.1)
      · refine Fin.lastCases ?_ (fun i => by simp only [Fin.snoc_castSucc]; exact hΦp_D0 i)
        simp only [Fin.snoc_last]; exact Set.disjoint_left.mpr (by rintro _ ⟨u, hu, rfl⟩; exact (hEl_safe u hu).2.2 0)
      · intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;> intro hne
        · exact (hne rfl).elim
        · simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact Set.disjoint_left.mpr (by
            rintro _ ⟨u, hu, rfl⟩ hmem
            exact (hEl_safe u hu).2.2 j'.succ (by change _ ∈ (Ep j').disc; rwa [hEp_eq j']))
        · simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact Set.disjoint_right.mpr (by
            rintro _ ⟨u, hu, rfl⟩ hmem
            exact (hEl_safe u hu).2.2 i'.succ (by change _ ∈ (Ep i').disc; rwa [hEp_eq i']))
        · simp only [Fin.snoc_castSucc]; exact hΦp_pw (fun h => hne (by subst h; rfl))
  obtain ⟨Φ', xs, xe, _, _, hΦ'_cd, hxs_in, hΦ'_end, hΦ'_sub, hΦ'_Z, hΦ'_D0, hΦ'_pw⟩ :=
    hind m (sc.symm '' Z) (hZ_fin.image _) (fun i => sc.symm (a i)) (fun i => sc.symm (b i))
      (fun i => ⟨(hsc_ball _).mpr (ha_mem i).1, fun ⟨z, hz, hze⟩ => (ha_mem i).2.1 (sc.symm.injective hze ▸ hz),
        fun ⟨u, hu, hue⟩ => (ha_mem i).2.2 ⟨u, hu, sc.symm.injective hue⟩⟩)
      (fun i => ⟨(hsc_ball _).mpr (hb_mem i).1, fun ⟨z, hz, hze⟩ => (hb_mem i).2.1 (sc.symm.injective hze ▸ hz),
        fun ⟨u, hu, hue⟩ => (hb_mem i).2.2 ⟨u, hu, sc.symm.injective hue⟩⟩)
      (fun i j h => ha_inj (sc.symm.injective h))
      (fun i j h => hb_inj (sc.symm.injective h))
      (fun i j h => hab_disj i j (sc.symm.injective h))
  let Φ : Fin m → (Euc 2 ≃ₜ Euc 2) := fun i => (Φ' i).trans sc
  refine ⟨Φ, xs, xe,
    fun i => ⟨hsc_cd.comp (hΦ'_cd i).1, (hΦ'_cd i).2.comp hsc_inv_cd⟩,
    hxs_in,
    fun i => ⟨by change sc (Φ' i (xs i)) = a i; rw [(hΦ'_end i).1, sc.apply_symm_apply],
      by change sc (Φ' i (xe i)) = b i; rw [(hΦ'_end i).2, sc.apply_symm_apply]⟩,
    fun i => by
      rintro _ ⟨u, hu, rfl⟩
      exact (hsc_ball _).mp (by change sc.symm (sc (Φ' i u)) ∈ OpenD2; rw [sc.symm_apply_apply]; exact hΦ'_sub i ⟨u, hu, rfl⟩),
    fun i => Set.disjoint_left.mpr (by
      rintro _ ⟨u, hu, rfl⟩ hz
      exact Set.disjoint_left.mp (hΦ'_Z i) ⟨u, hu, rfl⟩ ⟨sc (Φ' i u), hz, sc.symm_apply_apply _⟩),
    fun i => Set.disjoint_left.mpr (by
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hve⟩
      exact Set.disjoint_left.mp (hΦ'_D0 i) ⟨u, hu, rfl⟩
        ⟨v, hv, by change sc.symm (D_obs.φ v) = Φ' i u; rw [hve]; change sc.symm (sc (Φ' i u)) = _; rw [sc.symm_apply_apply]⟩),
    fun i j hij => Set.disjoint_left.mpr (by
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hve⟩
      exact Set.disjoint_left.mp (hΦ'_pw hij) ⟨u, hu, rfl⟩ ⟨v, hv, sc.injective hve⟩)⟩

set_option maxHeartbeats 1200000 in
/-- **Pre-Chosen-Ellipse Clean Pipe Builder (`swarmV5Seal_clean_pipe_in_diffeo`)**:
Runs `swarmW12_exists_clean_pipeData_along_arc` inside a *pre-chosen* global `C^∞` diffeomorphism
`Φ_sub : Euc 2 ≃ₜ Euc 2` (so Voronoi open neighborhoods `V_i ⊇ F.core '' (Φ_sub '' ClosedD2)`
can be chosen *globally* before creating any pipe chart!), clearing any compact `C_avoid` disjoint
from `discCoreMap4D F '' (Φ_sub '' OpenD2)`. -/
theorem swarmV5Seal_clean_pipe_in_diffeo
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_F b_D : FramedDiskBoundary M K}
    (F : CInfFramedDisc b_F)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p)))
    (D : CInfFramedDisc b_D)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (g : CInfFramedSphere M K)
    (hg_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (y, v)) ∘ sphereLocalFramedMap4D g y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    (Φ_sub : Euc 2 ≃ₜ Euc 2) (hΦ_cd : ContDiff ℝ ∞ Φ_sub) (hΦinv_cd : ContDiff ℝ ∞ Φ_sub.symm)
    (hΦ_open : Φ_sub '' ClosedD2 ⊆ OpenD2)
    (hF_no_dp : ∀ x₁ ∈ Φ_sub '' ClosedD2, ∀ x₂ : ClosedD2, F.core x₂ = discCoreMap4D F x₁ → x₂.1 = x₁)
    {xs' xe' : Euc 2} (hxs'_open : xs' ∈ OpenD2) (hxe'_open : xe' ∈ OpenD2) (hxse'_ne : xs' ≠ xe')
    {y_D : Euc 2} (hy_D : y_D ∈ OpenD2)
    (hDF_eq : discCoreMap4D D y_D = discCoreMap4D F (Φ_sub xs'))
    (hDF_transv : manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D F) y_D (Φ_sub xs') ≠ 0)
    (u_g : SphereS2)
    (hgF_eq : g.core u_g = discCoreMap4D F (Φ_sub xe'))
    (hgF_transv : manifoldTransverseSign4D orient (discCoreMap4D F) (sphereLocalCoreMap4D g u_g)
      (Φ_sub xe') (sphereLocalCoord4D u_g) ≠ 0)
    (hD_only : ∀ x : ClosedD2, D.core x ∈ discCoreMap4D F '' (Φ_sub '' OpenD2) → x.1 = y_D)
    (hg_only : ∀ w : SphereS2, g.core w ∈ discCoreMap4D F '' (Φ_sub '' OpenD2) → w = u_g)
    {C_avoid : Set M} (hC_cpt : IsCompact C_avoid)
    (hC_disj : Disjoint (discCoreMap4D F '' (Φ_sub '' OpenD2)) C_avoid)
    {r_tube_max ρ_cap : ℝ} (hr_tube_max : 0 < r_tube_max) (hρ_cap : 0 < ρ_cap) :
    ∃ (D_m : CInfFramedDisc b_D) (g_m : CInfFramedSphere M K) (T : SmoothPipeTubingData D_m g_m)
      (r_supp r_out : ℝ) (K_arc : Set (Euc 2)) (flip_b : Bool),
      T.x₀ = y_D ∧ T.ρ₀ < r_supp ∧ r_supp < ρ_cap ∧ T.u₀ = u_g ∧ T.latR = T.ρ₀ / 4 ∧
      T.η ≤ swarmW04CEtaTube ∧
      D_m.core = D.core ∧
      Set.range D_m.framing ⊆ Set.range D.framing ∧
      (∀ p : StandardHandle, r_supp ≤ ‖(p.1 : Euc 2) - y_D‖ → D_m.framing p = D.framing p) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_m.extMap (handleToEuc4 p)) ∘ D_m.extMap) (handleToEuc4 p))) ∧
      Set.range g_m.core = Set.range g.core ∧
      Set.range g_m.framing ⊆ Set.range g.framing ∧
      (∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g_m.framing (y, v)) ∘ sphereLocalFramedMap4D g_m y)
          (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))) ∧
      K_arc ⊆ Φ_sub '' ClosedD2 ∧
      0 < r_out ∧ r_out ≤ min 1 r_tube_max ∧
      T.pipeChart.imgBall ⊆ F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out)) ∧
      T.pipeChart.imgBall ⊆ Set.range F.framing ∧
      Disjoint T.pipeChart.imgBall C_avoid ∧
      Set.range F.core ∩ T.pipeChart.scaledEmbed '' Metric.closedBall (0 : Euc4) 2 ⊆
        T.pipeChart.scaledEmbed '' (PlaneA ∩ Metric.closedBall (0 : Euc4) 2) ∧
      (∀ y : SphereS2, g_m.core y = g.core (swarmW12SphereFlipHomeo u_g flip_b y)) ∧
      Set.InjOn
        (fun x : ClosedD2 =>
          T.pipeChart.scaledEmbed (modelFramedTube4D T.η
            (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((x : Euc 2) - y_D), 0))))
        {x : ClosedD2 | 1 / 2 * T.ρ₀ ≤ ‖(x : Euc 2) - y_D‖ ∧ ‖(x : Euc 2) - y_D‖ < T.ρ₀} ∧
      (∀ x₁ x₂ : ClosedD2,
        1 / 2 * T.ρ₀ ≤ ‖(x₁ : Euc 2) - y_D‖ → ‖(x₁ : Euc 2) - y_D‖ < T.ρ₀ →
        T.ρ₀ ≤ ‖(x₂ : Euc 2) - y_D‖ →
        T.pipeChart.scaledEmbed (modelFramedTube4D T.η
          (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((x₁ : Euc 2) - y_D), 0))) ≠ D.core x₂) ∧
      (∀ x₁ x₂ : ClosedD2,
        1 / 2 * T.ρ₀ ≤ ‖(x₁ : Euc 2) - y_D‖ → ‖(x₁ : Euc 2) - y_D‖ < T.ρ₀ →
        ‖(x₂ : Euc 2) - y_D‖ < 1 / 2 * T.ρ₀ →
        T.pipeChart.scaledEmbed (modelFramedTube4D T.η
          (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((x₁ : Euc 2) - y_D), 0))) ≠
          g_m.core ⟨swarmW04CSpherePt T (x₂ : Euc 2),
            sphereReflectTo_mem_sphere T.u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩) := by
  classical
  let C_sub : Set ClosedD2 := {x : ClosedD2 | x.1 ∈ Φ_sub '' ClosedD2}
  have hC_cpt' : IsCompact C_sub :=
    (Topology.IsClosedEmbedding.subtypeVal (isClosed_closedBall (x := (0 : Euc 2)) (ε := 1))).isCompact_preimage
      ((isCompact_closedBall _ _).image hΦ_cd.continuous)
  have hC_inj : Set.InjOn F.core C_sub := fun x₁ hx₁ x₂ hx₂ hEq =>
    Subtype.ext (hF_no_dp x₁.1 hx₁ x₂ (hEq.symm.trans (discCoreMap4D_eq_core F x₁).symm)).symm
  obtain ⟨ε_emb, hεe_pos, hεe_le1, hεe_inj⟩ :=
    swarmW10_disc_framing_injOn_compact_of_core_inj F hC_cpt' hC_inj
  let hΦ_D2 : ∀ u : ClosedD2, Φ_sub u.1 ∈ ClosedD2 := fun u =>
    Metric.ball_subset_closedBall (hΦ_open ⟨u.1, u.2, rfl⟩)
  let hw_D2 : ∀ w : ClosedD2, ε_emb • w.1 ∈ ClosedD2 := fun w => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hεe_pos.le]
    nlinarith [norm_le_one_of_closedD2 w]
  let liftH : StandardHandle → StandardHandle := fun p => (⟨Φ_sub p.1.1, hΦ_D2 p.1⟩, ⟨ε_emb • p.2.1, hw_D2 p.2⟩)
  have hliftH_cont : Continuous liftH :=
    ((hΦ_cd.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      (((continuous_subtype_val.comp continuous_snd).const_smul ε_emb).subtype_mk _)
  have hliftH_inj : Function.Injective liftH := fun p₁ p₂ hEq =>
    Prod.ext (Subtype.ext (Φ_sub.injective (congrArg (fun q : StandardHandle => q.1.1) hEq)))
      (Subtype.ext (smul_right_injective (Euc 2) hεe_pos.ne' (congrArg (fun q : StandardHandle => q.2.1) hEq)))
  have hF_lift_inj : Function.Injective (fun p : StandardHandle => F.framing (liftH p)) := fun p₁ p₂ hEq =>
    hliftH_inj (hεe_inj (liftH p₁) (liftH p₂) ⟨p₁.1.1, p₁.1.2, rfl⟩ ⟨p₂.1.1, p₂.1.2, rfl⟩
      (by change ‖ε_emb • p₁.2.1‖ ≤ ε_emb; rw [norm_smul, Real.norm_of_nonneg hεe_pos.le]; nlinarith [norm_le_one_of_closedD2 p₁.2])
      (by change ‖ε_emb • p₂.2.1‖ ≤ ε_emb; rw [norm_smul, Real.norm_of_nonneg hεe_pos.le]; nlinarith [norm_le_one_of_closedD2 p₂.2])
      hEq)
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  let b_sub : FramedDiskBoundary M K :=
    { map := fun p => F.framing (liftH p.1)
      isEmbedding := ((F.framing.continuous.comp (hliftH_cont.comp continuous_subtype_val)).isClosedEmbedding
        fun p₁ p₂ h => Subtype.ext (hF_lift_inj h)).isEmbedding
      disjoint_obstacle := F.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨liftH p.1, rfl⟩) }
  let S4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (Φ_sub (euc4ToEuc2Prod z).1, ε_emb • (euc4ToEuc2Prod z).2)
  let S4_inv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (Φ_sub.symm (euc4ToEuc2Prod z).1, ε_emb⁻¹ • (euc4ToEuc2Prod z).2)
  have hS4_cd : ContDiff ℝ ∞ S4 :=
    euc4ProdCLE.symm.contDiff.comp ((hΦ_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
      ((contDiff_const (c := ε_emb)).smul (contDiff_snd.comp euc4ProdCLE.contDiff)))
  have hS4inv_cd : ContDiff ℝ ∞ S4_inv :=
    euc4ProdCLE.symm.contDiff.comp ((hΦinv_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
      ((contDiff_const (c := ε_emb⁻¹)).smul (contDiff_snd.comp euc4ProdCLE.contDiff)))
  have hS4_linv : ∀ z, S4_inv (S4 z) = z := fun z => by
    dsimp only [S4, S4_inv]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
    rw [Φ_sub.symm_apply_apply, smul_smul, inv_mul_cancel₀ hεe_pos.ne', one_smul, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
  let F_sub : CInfFramedDisc b_sub :=
    { framing := F.framing.comp ⟨liftH, hliftH_cont⟩
      agrees_boundary := fun _ => rfl
      disjoint_K := F.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨liftH p, rfl⟩)
      locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun p₁ _ p₂ _ h => hF_lift_inj h⟩
      extMap := F.extMap ∘ S4
      contMDiff_extMap := F.contMDiff_extMap.comp hS4_cd.contMDiff
      extMap_eq := fun p => by
        change F.extMap (S4 (handleToEuc4 p)) = F.framing (liftH p)
        have hS4p : S4 (handleToEuc4 p) = handleToEuc4 (liftH p) := by
          dsimp only [S4, liftH, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hS4p]; exact F.extMap_eq (liftH p) }
  have hFsub_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_sub.extMap (handleToEuc4 p)) ∘ F_sub.extMap) (handleToEuc4 p)) := fun p => by
    have hS4p : S4 (handleToEuc4 p) = handleToEuc4 (liftH p) := by
      dsimp only [S4, liftH, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact swarmW04D_bij_comp F.contMDiff_extMap.contMDiffAt (by rw [hS4p]; exact hF_bij (liftH p))
      (hS4_cd.differentiable (by simp) _) (swarmV5Seal_bij_fderiv_euc4_of_inv hS4_cd hS4inv_cd hS4_linv _)
  have hFsub_core_eq : discCoreMap4D F_sub = discCoreMap4D F ∘ Φ_sub := by
    funext u; change F.extMap (S4 (euc2ProdToEuc4 (u, 0))) = F.extMap (euc2ProdToEuc4 (Φ_sub u, 0))
    dsimp only [S4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp
  have hF_diff : ∀ x, DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D F x) ∘ discCoreMap4D F) x := fun x => by
    have hcmd := (contMDiffAt_iff.mp ((swarmW03_contMDiff_discCoreMap4D F).contMDiffAt (x := x))).2
    exact (hcmd.contDiffAt (by simp [modelWithCornersSelf_coe])).differentiableAt (by simp)
  have hDF'_eq : discCoreMap4D D y_D = discCoreMap4D F_sub xs' := by
    rw [hFsub_core_eq, Function.comp_apply]; exact hDF_eq
  have hgF'_eq : g.core u_g = discCoreMap4D F_sub xe' := by
    rw [hFsub_core_eq, Function.comp_apply]; exact hgF_eq
  have hDF'_tr : manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D F_sub) y_D xs' ≠ 0 := by
    rw [← manifoldTransverseSign4D_swap orient hDF'_eq, hFsub_core_eq,
      manifoldTransverseSign4D_comp_diffeo_left orient (hF_diff (Φ_sub xs'))
        (hΦ_cd.differentiable (by simp) xs')
        (det_ne_zero_of_bijective_euc2 (swarmV5Seal_bij_fderiv_of_homeo hΦ_cd hΦinv_cd xs')),
      manifoldTransverseSign4D_swap orient hDF_eq]
    exact mul_ne_zero (by split_ifs <;> norm_num) hDF_transv
  have hgF'_tr : manifoldTransverseSign4D orient (discCoreMap4D F_sub) (sphereLocalCoreMap4D g u_g)
      xe' (sphereLocalCoord4D u_g) ≠ 0 := by
    rw [hFsub_core_eq,
      manifoldTransverseSign4D_comp_diffeo_left orient (hF_diff (Φ_sub xe'))
        (hΦ_cd.differentiable (by simp) xe')
        (det_ne_zero_of_bijective_euc2 (swarmV5Seal_bij_fderiv_of_homeo hΦ_cd hΦinv_cd xe'))]
    exact mul_ne_zero (by split_ifs <;> norm_num) hgF_transv
  let F_out : Set M := F.core '' {x : ClosedD2 | x.1 ∉ Φ_sub '' OpenD2}
  have hFout_cpt : IsCompact F_out :=
    (((Φ_sub.isOpenMap OpenD2 Metric.isOpen_ball).isClosed_compl.preimage continuous_subtype_val).isCompact).image
      F.core.continuous
  let C_ext : Set M := C_avoid ∪ F_out
  have hCext_disj : Disjoint (discCoreMap4D F_sub '' (OpenD2 \ (∅ : Set (Euc 2)))) C_ext := by
    rw [sdiff_empty, Set.disjoint_union_right]
    refine ⟨hC_disj.mono_left (by rintro _ ⟨u, hu, rfl⟩; rw [hFsub_core_eq]; exact ⟨Φ_sub u, ⟨u, hu, rfl⟩, rfl⟩),
      Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨u, hu, rfl⟩ ⟨x, hx_out, hxEq⟩
    rw [hFsub_core_eq, Function.comp_apply] at hxEq
    have hxeq := hF_no_dp (Φ_sub u) ⟨u, Metric.ball_subset_closedBall hu, rfl⟩ x hxEq
    exact hx_out (hxeq ▸ ⟨u, hu, rfl⟩)
  have hFsub_no_dp : ∀ x₁ ∈ OpenD2 \ (∅ : Set (Euc 2)), ∀ x₂ : ClosedD2,
      F_sub.core x₂ = discCoreMap4D F_sub x₁ → x₂.1 = x₁ := fun x₁ hx₁ x₂ hEq => by
    rw [hFsub_core_eq, Function.comp_apply] at hEq
    have hx₂_eq : F.core ⟨Φ_sub x₂.1, hΦ_D2 x₂⟩ = F_sub.core x₂ := by
      change F.framing (⟨Φ_sub x₂.1, _⟩, ⟨0, _⟩) = F.framing (⟨Φ_sub x₂.1, _⟩, ⟨ε_emb • (0 : Euc 2), _⟩)
      congr 1; exact Prod.ext rfl (Subtype.ext (smul_zero _).symm)
    exact Φ_sub.injective (hF_no_dp (Φ_sub x₁) ⟨x₁, Metric.ball_subset_closedBall hx₁.1, rfl⟩
      ⟨Φ_sub x₂.1, hΦ_D2 x₂⟩ (hx₂_eq.trans hEq))
  have hFsub_inj : ∀ x₁ x₂ : Euc 2, x₁ ∈ OpenD2 \ (∅ : Set (Euc 2)) → x₂ ∈ OpenD2 \ (∅ : Set (Euc 2)) →
      discCoreMap4D F_sub x₁ = discCoreMap4D F_sub x₂ → x₁ = x₂ := fun x₁ x₂ hx₁ hx₂ hEq =>
    (hFsub_no_dp x₁ hx₁ ⟨x₂, Metric.ball_subset_closedBall hx₂.1⟩
      ((discCoreMap4D_eq_core F_sub ⟨x₂, Metric.ball_subset_closedBall hx₂.1⟩).symm.trans hEq.symm)).symm
  obtain ⟨D_m, g_m, T, r_supp, r_out', K_arc', flip_b, hTx, hTρ, hr_cap, hTu, hTlat, hTη,
    hDm_core, hDm_rng, _, _, hDm_out, hDm_bij,
    hgm_core, _, hgm_rng, hgm_bij,
    _, hK'_sub, _, _, hro'_pos, hro'_le, hImg_sub', hCext_disj', hPA',
    hgm_flip, htube_inj, hD_tube_disj, hg_tube_disj⟩ :=
    swarmW12_exists_clean_pipeData_along_arc orient F_sub hFsub_bij D hD_bij g hg_bij
      hxs'_open hxe'_open hxse'_ne Set.finite_empty (notMem_empty _) (notMem_empty _)
      hy_D hDF'_eq hDF'_tr u_g hgF'_eq hgF'_tr hFsub_inj
      (fun x ⟨u, hu, hEq⟩ => hD_only x ⟨Φ_sub u, ⟨u, hu.1, rfl⟩, by rwa [hFsub_core_eq] at hEq⟩)
      (fun w ⟨u, hu, hEq⟩ => hg_only w ⟨Φ_sub u, ⟨u, hu.1, rfl⟩, by rwa [hFsub_core_eq] at hEq⟩)
      (hC_cpt.union hFout_cpt) hCext_disj (div_pos hr_tube_max hεe_pos) hρ_cap
  let K_arc : Set (Euc 2) := Φ_sub '' K_arc'
  let r_out : ℝ := ε_emb * r_out'
  have hro_le : r_out ≤ min 1 r_tube_max := le_min
    ((mul_le_mul hεe_le1 (hro'_le.trans (min_le_left _ _)) hro'_pos.le zero_le_one).trans_eq (one_mul 1))
    ((mul_le_mul_of_nonneg_left (hro'_le.trans (min_le_right _ _)) hεe_pos.le).trans
      (by rw [mul_div_cancel₀ _ hεe_pos.ne']))
  have hTube_sub : F_sub.extMap '' (euc2ProdToEuc4 '' (K_arc' ×ˢ Metric.ball (0 : Euc 2) r_out')) ⊆
      F.extMap '' (euc2ProdToEuc4 '' (K_arc ×ˢ Metric.ball (0 : Euc 2) r_out)) := by
    rintro _ ⟨_, ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩, rfl⟩
    refine ⟨euc2ProdToEuc4 (Φ_sub u, ε_emb • w), ⟨(Φ_sub u, ε_emb • w), ⟨⟨u, hu, rfl⟩, ?_⟩, rfl⟩, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hεe_pos.le]
      exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) hεe_pos
    · change _ = F.extMap (S4 (euc2ProdToEuc4 (u, w))); dsimp only [S4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hK_sub : K_arc ⊆ Φ_sub '' ClosedD2 :=
    Set.image_mono fun u hu => Metric.ball_subset_closedBall (hK'_sub hu).1
  have hImg_sub_F : T.pipeChart.imgBall ⊆ Set.range F.framing := by
    intro y hy
    obtain ⟨_, ⟨⟨x, w⟩, ⟨hx, hw⟩, rfl⟩, rfl⟩ := hTube_sub (hImg_sub' hy)
    have hx_cl : x ∈ ClosedD2 := Metric.ball_subset_closedBall (hΦ_open (hK_sub hx))
    have hw_cl : w ∈ ClosedD2 := Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (hro_le.trans (min_le_left _ _)) hw)
    exact ⟨(⟨x, hx_cl⟩, ⟨w, hw_cl⟩), (F.extMap_eq (⟨x, hx_cl⟩, ⟨w, hw_cl⟩)).symm⟩
  have hPA : Set.range F.core ∩ T.pipeChart.scaledEmbed '' Metric.closedBall (0 : Euc4) 2 ⊆
      T.pipeChart.scaledEmbed '' (PlaneA ∩ Metric.closedBall (0 : Euc4) 2) := by
    rintro y ⟨⟨x, rfl⟩, hy_ball⟩
    have hx_in : x.1 ∈ Φ_sub '' OpenD2 := by
      by_contra hnot
      exact Set.disjoint_left.mp (hCext_disj'.mono_right Set.subset_union_right)
        (hImg_sub' (T.pipeChart.scaledEmbed_subset_imgBall T.pipe_scale.le hy_ball)) ⟨x, hnot, rfl⟩
    obtain ⟨u, hu, hux⟩ := hx_in
    have hu_cl : u ∈ ClosedD2 := Metric.ball_subset_closedBall hu
    have hcore_eq : F_sub.core ⟨u, hu_cl⟩ = F.core x := by
      change F.framing (⟨Φ_sub u, _⟩, ⟨ε_emb • (0 : Euc 2), _⟩) = F.framing (x, ⟨0, _⟩)
      congr 1; exact Prod.ext (Subtype.ext hux) (Subtype.ext (smul_zero _))
    exact hPA' hFsub_no_dp ⟨⟨⟨u, hu_cl⟩, hcore_eq⟩, hy_ball⟩
  exact ⟨D_m, g_m, T, r_supp, r_out, K_arc, flip_b,
    hTx, hTρ, hr_cap, hTu, hTlat, hTη,
    hDm_core, hDm_rng, hDm_out, hDm_bij,
    hgm_core, hgm_rng, hgm_bij,
    hK_sub, mul_pos hεe_pos hro'_pos, hro_le, hImg_sub'.trans hTube_sub, hImg_sub_F,
    (hCext_disj'.mono_right Set.subset_union_left).mono_left hImg_sub', hPA,
    hgm_flip, htube_inj, hD_tube_disj, hg_tube_disj⟩

/-- **Single-Step Clean Pipe Replacement**:
Applies `swarmW04CMultiTube` (with `J = Unit`) to `(D_m, g_m, T)` returned by
`swarmV5Seal_clean_pipe_in_diffeo`, yielding `D_new : CInfFramedDisc b_D` with exact 3-zone
`.core`, local `discCoreMap4D` `=ᶠ`, tube framing/core containment in `T.pipeChart.imgBall`,
outer-framing preservation for `r_supp ≤ ‖p.1 - y_D‖`, and full `bij_fderiv`! -/
theorem swarmV5Seal_single_clean_pipe_step
    {K : Set M} {b_D : FramedDiskBoundary M K}
    (D D_m : CInfFramedDisc b_D)
    (g g_m : CInfFramedSphere M K)
    (T : SmoothPipeTubingData D_m g_m)
    {y_D : Euc 2} {u_g : SphereS2} {r_supp : ℝ} {flip_b : Bool}
    (hTx : T.x₀ = y_D) (hTρ : T.ρ₀ < r_supp) (hTu : T.u₀ = u_g) (hTlat : T.latR = T.ρ₀ / 4)
    (hTη : T.η ≤ swarmW04CEtaTube)
    (hDm_core : D_m.core = D.core)
    (hDm_rng : Set.range D_m.framing ⊆ Set.range D.framing)
    (hDm_out : ∀ p : StandardHandle, r_supp ≤ ‖(p.1 : Euc 2) - y_D‖ → D_m.framing p = D.framing p)
    (hDm_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D_m.extMap (handleToEuc4 p)) ∘ D_m.extMap) (handleToEuc4 p)))
    (hgm_rng : Set.range g_m.framing ⊆ Set.range g.framing)
    (hgm_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g_m.framing (y, v)) ∘ sphereLocalFramedMap4D g_m y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    (hgm_flip : ∀ y : SphereS2, g_m.core y = g.core (swarmW12SphereFlipHomeo u_g flip_b y))
    (htube_inj : Set.InjOn
      (fun x : ClosedD2 => T.pipeChart.scaledEmbed (modelFramedTube4D T.η
        (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((x : Euc 2) - y_D), 0))))
      {x : ClosedD2 | 1 / 2 * T.ρ₀ ≤ ‖(x : Euc 2) - y_D‖ ∧ ‖(x : Euc 2) - y_D‖ < T.ρ₀})
    (hD_tube_disj : ∀ x₁ x₂ : ClosedD2,
      1 / 2 * T.ρ₀ ≤ ‖(x₁ : Euc 2) - y_D‖ → ‖(x₁ : Euc 2) - y_D‖ < T.ρ₀ →
      T.ρ₀ ≤ ‖(x₂ : Euc 2) - y_D‖ →
      T.pipeChart.scaledEmbed (modelFramedTube4D T.η
        (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((x₁ : Euc 2) - y_D), 0))) ≠ D.core x₂)
    (hg_tube_disj : ∀ x₁ x₂ : ClosedD2,
      1 / 2 * T.ρ₀ ≤ ‖(x₁ : Euc 2) - y_D‖ → ‖(x₁ : Euc 2) - y_D‖ < T.ρ₀ →
      ‖(x₂ : Euc 2) - y_D‖ < 1 / 2 * T.ρ₀ →
      T.pipeChart.scaledEmbed (modelFramedTube4D T.η
        (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((x₁ : Euc 2) - y_D), 0))) ≠
        g_m.core ⟨swarmW04CSpherePt T (x₂ : Euc 2),
          sphereReflectTo_mem_sphere T.u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩) :
    ∃ D_new : CInfFramedDisc b_D,
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_new.extMap (handleToEuc4 p)) ∘ D_new.extMap) (handleToEuc4 p))) ∧
      (∀ p : StandardHandle, r_supp ≤ ‖(p.1 : Euc 2) - y_D‖ → D_new.framing p = D.framing p) ∧
      Set.range D_new.framing ⊆ Set.range D.framing ∪ T.pipeChart.imgBall ∪ Set.range g.framing ∧
      (∀ p : StandardHandle, T.ρ₀ ≤ ‖(p.1 : Euc 2) - y_D‖ → D_new.framing p ∈ Set.range D.framing) ∧
      (∀ p : StandardHandle, 1 / 2 * T.ρ₀ ≤ ‖(p.1 : Euc 2) - y_D‖ → ‖(p.1 : Euc 2) - y_D‖ ≤ T.ρ₀ →
        D_new.framing p = T.pipeChart.scaledEmbed (modelFramedTube4D T.η
          (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((p.1 : Euc 2) - y_D), (p.2 : Euc 2)))) ∧
        D_new.framing p ∈ T.pipeChart.imgBall) ∧
      (∀ x : ClosedD2, T.ρ₀ ≤ ‖(x : Euc 2) - y_D‖ → D_new.core x = D.core x) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2)‖ < 1 → T.ρ₀ < ‖(x : Euc 2) - y_D‖ →
        discCoreMap4D D_new =ᶠ[𝓝 x.1] discCoreMap4D D) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2) - y_D‖ ≤ 1 / 2 * T.ρ₀ →
        D_new.core x = g.core (swarmW12SphereFlipHomeo u_g flip_b
          (swarmW10StereoAtInv u_g ((2 / T.ρ₀ ^ 2) • ((x : Euc 2) - y_D))))) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2) - y_D‖ < 1 / 2 * T.ρ₀ →
        discCoreMap4D D_new =ᶠ[𝓝 x.1] fun z : Euc 2 =>
          g.core (swarmW12SphereFlipHomeo u_g flip_b
            (swarmW10StereoAtInv u_g ((2 / T.ρ₀ ^ 2) • (z - y_D))))) ∧
      Set.InjOn D_new.core {x : ClosedD2 | 1 / 2 * T.ρ₀ ≤ ‖(x : Euc 2) - y_D‖ ∧ ‖(x : Euc 2) - y_D‖ < T.ρ₀} ∧
      (∀ x₁ x₂ : ClosedD2,
        1 / 2 * T.ρ₀ ≤ ‖(x₁ : Euc 2) - y_D‖ → ‖(x₁ : Euc 2) - y_D‖ < T.ρ₀ →
        (T.ρ₀ ≤ ‖(x₂ : Euc 2) - y_D‖ ∨ ‖(x₂ : Euc 2) - y_D‖ < 1 / 2 * T.ρ₀) →
        D_new.core x₁ ≠ D_new.core x₂) := by
  let TU : ∀ _ : Unit, SmoothPipeTubingData D_m g_m := fun _ => T
  have hdisjU : SwarmW04CBallsDisjoint TU := fun () () h => (h rfl).elim
  have hηU : ∀ j : Unit, (TU j).η ≤ swarmW04CEtaTube := fun () => hTη
  let D_new : CInfFramedDisc b_D := swarmW04CMultiTube TU hdisjU hηU
  have hcore_out : ∀ x : ClosedD2, T.ρ₀ ≤ ‖(x : Euc 2) - y_D‖ → D_new.core x = D.core x := fun x hx => by
    change D_new.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) = D.core x
    rw [swarmW04CMultiTube_framing_outside (T := TU) (fun () => hTx.symm ▸ hx)]
    exact congrFun (congrArg DFunLike.coe hDm_core) x
  have htube_eq : ∀ p : StandardHandle, 1 / 2 * T.ρ₀ ≤ ‖(p.1 : Euc 2) - y_D‖ →
      ‖(p.1 : Euc 2) - y_D‖ ≤ T.ρ₀ →
      D_new.framing p = T.pipeChart.scaledEmbed (modelFramedTube4D T.η
        (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((p.1 : Euc 2) - y_D), (p.2 : Euc 2)))) := fun p h1 h2 => by
    have := swarmW04CMultiTube_framing_tube (T := TU) (hdisj := hdisjU) (hη := hηU) ()
      (hTx.symm ▸ h1) (hTx.symm ▸ h2)
    simpa only [TU, hTx] using this
  have hcore_in_gm : ∀ x : ClosedD2, ‖(x : Euc 2) - y_D‖ ≤ 1 / 2 * T.ρ₀ →
      D_new.core x = g_m.core ⟨swarmW04CSpherePt T x.1,
        sphereReflectTo_mem_sphere T.u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩ := fun x hx => by
    change D_new.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [swarmW04CMultiTube_framing_dual (T := TU) (hdisj := hdisjU) (hη := hηU) () (hTx.symm ▸ hx)]
    have hfl0 : swarmW04CFlip (0 : Euc 2) = 0 := by ext j; fin_cases j <;> simp [swarmW04CFlip]
    change g_m.extMap (swarmW04CSpherePt T x.1, swarmW04CFlip 0) = _
    rw [hfl0]
    exact g_m.extMap_eq ⟨swarmW04CSpherePt T x.1,
      sphereReflectTo_mem_sphere T.u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩
      ⟨0, mem_closedBall_self zero_le_one⟩
  have hcore_in : ∀ x : ClosedD2, ‖(x : Euc 2) - y_D‖ ≤ 1 / 2 * T.ρ₀ →
      D_new.core x = g.core (swarmW12SphereFlipHomeo u_g flip_b
        (swarmW10StereoAtInv u_g ((2 / T.ρ₀ ^ 2) • ((x : Euc 2) - y_D)))) := fun x hx => by
    rw [hcore_in_gm x hx, hgm_flip]; congr 1; congr 1; apply Subtype.ext
    change sphereReflectTo T.u₀ (sphereS2HemisphereMinus ((2 * T.latR)⁻¹ • (T.ρ₀⁻¹ • (x.1 - T.x₀)))) =
      sphereReflectTo u_g (sphereS2HemisphereMinus ((2 / T.ρ₀ ^ 2) • (x.1 - y_D)))
    rw [hTu, hTx, hTlat, smul_smul]; congr 3
    field_simp [T.ρ₀_pos.ne']; ring
  refine ⟨D_new, ?_, ?_, ?_, ?_, ?_, hcore_out, ?_, hcore_in, ?_, ?_, ?_⟩
  · exact swarmW07_multiExt_bijective_fderiv hDm_bij (fun () => hgm_bij) TU hdisjU hηU
  · intro p hp
    rw [swarmW04CMultiTube_framing_outside (T := TU) (fun () => by rw [hTx]; linarith), hDm_out p hp]
  · refine (swarmW04CMultiTube_range_subset (T := TU) (hdisj := hdisjU) (hη := hηU)).trans ?_
    rintro y ((h | h) | h)
    · exact Or.inl (Or.inl (hDm_rng h))
    · rcases mem_iUnion.mp h with ⟨⟨⟩, hy⟩; exact Or.inl (Or.inr hy)
    · rcases mem_iUnion.mp h with ⟨⟨⟩, hy⟩; exact Or.inr (hgm_rng hy)
  · intro p hp
    rw [swarmW04CMultiTube_framing_outside (T := TU) (fun () => hTx.symm ▸ hp)]
    exact hDm_rng ⟨p, rfl⟩
  · intro p h1 h2
    refine ⟨htube_eq p h1 h2, ?_⟩
    rw [htube_eq p h1 h2]
    refine T.pipeChart.scaledEmbed_subset_imgBall T.pipe_scale.le ?_
    have hm := swarmW04C_tube_handle_mem T (hTx.symm ▸ h1) (hTx.symm ▸ h2)
    rw [hTx] at hm; exact ⟨_, hm.1, rfl⟩
  · intro x hx_lt hx_gt
    have ho : IsOpen (OpenD2 ∩ {z : Euc 2 | T.ρ₀ < ‖z - y_D‖}) :=
      isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
    refine Filter.eventually_of_mem (ho.mem_nhds ⟨mem_ball_zero_iff.mpr hx_lt, hx_gt⟩) fun z hz => ?_
    have hz_cl : z ∈ ClosedD2 := Metric.ball_subset_closedBall hz.1
    rw [discCoreMap4D_eq_core D_new ⟨z, hz_cl⟩, discCoreMap4D_eq_core D ⟨z, hz_cl⟩]
    exact hcore_out ⟨z, hz_cl⟩ hz.2.le
  · intro x hx_lt
    have hball_in : Metric.ball y_D (1 / 2 * T.ρ₀) ⊆ OpenD2 := fun z hz =>
      T.ball_in_open (by
        rw [Metric.mem_closedBall, dist_eq_norm, hTx]
        have := (Metric.mem_ball.mp hz)
        rw [dist_eq_norm] at this; linarith [T.ρ₀_pos])
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_eq_norm]))
      fun z hz => ?_
    have hz_cl : z ∈ ClosedD2 := Metric.ball_subset_closedBall (hball_in hz)
    rw [discCoreMap4D_eq_core D_new ⟨z, hz_cl⟩]
    exact hcore_in ⟨z, hz_cl⟩ (show ‖z - y_D‖ ≤ 1 / 2 * T.ρ₀ by
      have h := Metric.mem_ball.mp hz; rw [dist_eq_norm] at h; exact h.le)
  · intro x₁ hx₁ x₂ hx₂ hEq
    have h1 : D_new.core x₁ = _ := htube_eq (x₁, ⟨0, mem_closedBall_self zero_le_one⟩) hx₁.1 hx₁.2.le
    have h2 : D_new.core x₂ = _ := htube_eq (x₂, ⟨0, mem_closedBall_self zero_le_one⟩) hx₂.1 hx₂.2.le
    exact htube_inj hx₁ hx₂ (h1.symm.trans (hEq.trans h2))
  · intro x₁ x₂ h1 h2 hcase
    have he1 : D_new.core x₁ = _ := htube_eq (x₁, ⟨0, mem_closedBall_self zero_le_one⟩) h1 h2.le
    rw [he1]
    rcases hcase with hout | hin
    · rw [hcore_out x₂ hout]; exact hD_tube_disj x₁ x₂ h1 h2 hout
    · rw [hcore_in_gm x₂ hin.le]; exact hg_tube_disj x₁ x₂ h1 h2 hin

end DisjointArcEllipsesAndPipe

#print axioms swarmV5Seal_voronoi_open_sep
#print axioms swarmV5Seal_central_thin_avoid_closed
#print axioms swarmV5Seal_modelBody_inter_quarter_iff
#print axioms swarmV5Seal_exists_body_embeddedDisc
#print axioms swarmV5Seal_exists_disjoint_arc_ellipses
#print axioms swarmV5Seal_clean_pipe_in_diffeo
#print axioms swarmV5Seal_single_clean_pipe_step

end Poincare4DModern.Core
