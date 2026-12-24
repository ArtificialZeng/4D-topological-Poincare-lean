import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_SymPushOff_PerHit4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 2d): Multi-Surface Push-Off Setup Helpers
(`OAI_SwarmP1BDirect_Step1_SymPushOff_MultiSetup4D`)

Self-contained geometric & topological setup lemmas shared by `SymPushOff_Multi4D` and
`SymPushOff_Grope4D`:
1. `step1_locallyFinite_disjointOpen`: pairwise-disjoint open neighborhoods for any locally-finite
   pairwise-disjoint family of compacta (universe-polymorphic, zero legacy imports).
2. `step1_finite_hit_balls`: pairwise-disjoint interior balls `closedBall (x i) (2 * r₀) ⊂ OpenD2`
   isolating a finite hit set `H` inside an open set `O_D` and avoiding a finite set `F_dp`.
3. `step1_torus_disjoint_bdy` & `step1_basis_pw_disjoint`: standard surface-stage disjointness
   identities.
4. `step1_multi_prep_stages123`: executes Stages 1–3 of multi-surface push-off (countable
   triple-free cap prep, pairwise-disjoint torus rooms `V_tor α`, standardized outer collars
   `C_std`, shrunk closed-safe `U_tor α`, and torus open embeddings `(W_big, inv_big, r'_A, r'_B, ρ₀)`).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

section SetupHelpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Locally-finite pairwise-disjoint compacta admit pairwise-disjoint open neighborhoods inside
varying ambient open sets `U i`. -/
theorem step1_locallyFinite_disjointOpen {I : Type*}
    (A U : I → Set M) (hA : ∀ i, IsCompact (A i)) (hLF : LocallyFinite A)
    (hPw : Pairwise fun i j => Disjoint (A i) (A j))
    (hUo : ∀ i, IsOpen (U i)) (hAU : ∀ i, A i ⊆ U i) :
    ∃ V : I → Set M, (∀ i, IsOpen (V i)) ∧ (∀ i, A i ⊆ V i) ∧
      (∀ i, V i ⊆ U i) ∧ Pairwise fun i j => Disjoint (V i) (V j) := by
  classical
  let R (i : I) := ⋃ j : {j : I // j ≠ i}, A j.1
  have hRc (i : I) : IsClosed (R i) :=
    (hLF.comp_injective Subtype.val_injective).isClosed_iUnion fun j => (hA j.1).isClosed
  let V (i : I) := if (A i).Nonempty then
    if (R i).Nonempty then U i ∩ {x : M | Metric.infDist x (A i) < Metric.infDist x (R i)}
    else U i else ∅
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only [V]; split_ifs
    · exact (hUo i).inter (isOpen_lt (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _))
    · exact hUo i
    · exact isOpen_empty
  · intro i x hx
    have hne_i : (A i).Nonempty := ⟨x, hx⟩
    dsimp only [V]; rw [ite_eq_left hne_i]; split_ifs with hne
    · refine ⟨hAU i hx, ?_⟩
      change Metric.infDist x (A i) < Metric.infDist x (R i)
      rw [Metric.infDist_zero_of_mem hx]
      refine ((hRc i).notMem_iff_infDist_pos hne).mp fun hr => ?_
      rcases mem_iUnion.mp hr with ⟨⟨j, hji⟩, hj⟩
      exact Set.disjoint_left.mp (hPw hji) hj hx
    · exact hAU i hx
  · intro i; dsimp only [V]; split_ifs
    · exact inter_subset_left
    · exact Subset.rfl
    · exact empty_subset _
  · intro i j hij
    rw [Set.disjoint_left]; intro x hxi hxj
    by_cases hAi : (A i).Nonempty
    · by_cases hAj : (A j).Nonempty
      · have hRi : (R i).Nonempty := hAj.mono (subset_iUnion (fun l : {l : I // l ≠ i} => A l.1) ⟨j, hij.symm⟩)
        have hRj : (R j).Nonempty := hAi.mono (subset_iUnion (fun l : {l : I // l ≠ j} => A l.1) ⟨i, hij⟩)
        have hi' : Metric.infDist x (A i) < Metric.infDist x (R i) := by
          dsimp only [V] at hxi; rw [ite_eq_left hAi, ite_eq_left hRi] at hxi; exact hxi.2
        have hj' : Metric.infDist x (A j) < Metric.infDist x (R j) := by
          dsimp only [V] at hxj; rw [ite_eq_left hAj, ite_eq_left hRj] at hxj; exact hxj.2
        have h1 : Metric.infDist x (R i) ≤ Metric.infDist x (A j) :=
          Metric.infDist_le_infDist_of_subset (subset_iUnion (fun l : {l : I // l ≠ i} => A l.1) ⟨j, hij.symm⟩) hAj
        have h2 : Metric.infDist x (R j) ≤ Metric.infDist x (A i) :=
          Metric.infDist_le_infDist_of_subset (subset_iUnion (fun l : {l : I // l ≠ j} => A l.1) ⟨i, hij⟩) hAi
        linarith
      · dsimp only [V] at hxj; rw [ite_eq_right hAj] at hxj; exact hxj
    · dsimp only [V] at hxi; rw [ite_eq_right hAi] at hxi; exact hxi

/-- Isolates a finite set `H ⊆ OpenD2 ∩ O_D` (`O_D` open) by pairwise-disjoint interior balls
`closedBall (x i) (2 * r₀)` inside `OpenD2 ∩ O_D` and disjoint from a finite set `F_dp`. -/
lemma step1_finite_hit_balls {H F_dp O_D : Set Euc2}
    (hH_fin : H.Finite) (hF_fin : F_dp.Finite) (hOD_open : IsOpen O_D)
    (hH_open : ∀ x ∈ H, ‖x‖ < 1) (hH_OD : H ⊆ O_D) (hHF : Disjoint H F_dp) :
    ∃ (m : ℕ) (x : Fin m → Euc2) (r₀ : ℝ),
      0 < r₀ ∧ Function.Injective x ∧ Set.range x = H ∧
      (∀ i, ‖x i‖ + 2 * r₀ < 1) ∧
      (Pairwise fun i j => 2 * r₀ + 2 * r₀ < ‖x i - x j‖) ∧
      (∀ i, Metric.closedBall (x i) (2 * r₀) ⊆ O_D) ∧
      (∀ i, Disjoint (Metric.closedBall (x i) (2 * r₀)) F_dp) := by
  classical
  let sH : Finset Euc2 := hH_fin.toFinset
  let m : ℕ := sH.card
  let e : Fin m ≃ sH := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let x : Fin m → Euc2 := fun i => (e i).1
  have hx_inj : Function.Injective x := fun i j hEq => e.injective (Subtype.ext hEq)
  have hx_rng : Set.range x = H := by
    ext y; constructor
    · rintro ⟨i, rfl⟩; exact hH_fin.mem_toFinset.mp (e i).2
    · intro hy; exact ⟨e.symm ⟨y, hH_fin.mem_toFinset.mpr hy⟩, by simp [x]⟩
  have hr_i : ∀ i : Fin m, ∃ r > 0, ‖x i‖ + 2 * r < 1 ∧
      (∀ j, j ≠ i → 4 * r < ‖x i - x j‖) ∧
      Metric.closedBall (x i) (2 * r) ⊆ O_D ∧
      Disjoint (Metric.closedBall (x i) (2 * r)) F_dp := fun i => by
    have hxi_H : x i ∈ H := hx_rng ▸ ⟨i, rfl⟩
    let Z_i : Set Euc2 := F_dp ∪ (⋃ (j : Fin m) (_ : j ≠ i), {x j})
    have hZi_cl : IsClosed Z_i :=
      hF_fin.isClosed.union (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => isClosed_singleton)
    have hxi_not_Zi : x i ∉ Z_i := by
      rintro (hF | hU)
      · exact Set.disjoint_left.mp hHF hxi_H hF
      · rcases mem_iUnion₂.mp hU with ⟨j, hji, hEq⟩
        exact hji (hx_inj hEq.symm)
    obtain ⟨ε, hε0, hε_sub⟩ := Metric.isOpen_iff.mp
      ((Metric.isOpen_ball.inter hOD_open).inter hZi_cl.isOpen_compl)
      (x i) ⟨⟨mem_ball_zero_iff.mpr (hH_open _ hxi_H), hH_OD hxi_H⟩, hxi_not_Zi⟩
    refine ⟨ε / 5, by positivity, ?_, ?_, ?_, ?_⟩
    · have h1 : ‖x i‖ + 2 * (ε / 5) < 1 := by
        by_contra hge; push Not at hge
        have hlt : ‖x i‖ < 1 := hH_open _ hxi_H
        have hstep : 0 < 1 - ‖x i‖ := sub_pos.mpr hlt
        by_cases hx0 : x i = 0
        · rw [hx0, norm_zero, zero_add] at hge
          have hmem : (1 : ℝ) • torusAntiE0 ∈ Metric.ball (x i) ε := by
            rw [hx0, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos one_pos,
              v2Asm_norm_torusAntiE0, mul_one]; linarith
          have hlt1 := mem_ball_zero_iff.mp (hε_sub hmem).1.1
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos one_pos, v2Asm_norm_torusAntiE0, mul_one] at hlt1
          linarith
        · have hx_pos : 0 < ‖x i‖ := norm_pos_iff.mpr hx0
          let u : Euc2 := (‖x i‖⁻¹ : ℝ) • x i
          have hu_norm : ‖u‖ = 1 := by
            dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']
          have hu_ball : u ∈ Metric.ball (x i) ε := by
            rw [mem_ball_iff_norm]
            have hsub : u - x i = (1 - ‖x i‖) • u := by
              dsimp only [u]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
            rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hstep, hu_norm, mul_one]; linarith
          have hlt1 := mem_ball_zero_iff.mp (hε_sub hu_ball).1.1
          linarith
      exact h1
    · intro j hji
      have hnot : x j ∉ Metric.ball (x i) ε := fun hb =>
        (hε_sub hb).2 (Or.inr (mem_iUnion₂.mpr ⟨j, hji, rfl⟩))
      rw [mem_ball_iff_norm, not_lt, norm_sub_rev] at hnot
      linarith
    · exact (Metric.closedBall_subset_ball (by linarith)).trans (hε_sub.trans (inter_subset_left.trans inter_subset_right))
    · rw [Set.disjoint_left]; intro y hy hyF
      exact (hε_sub (Metric.closedBall_subset_ball (by linarith) hy)).2 (Or.inl hyF)
  choose r_f hrf0 hrf_in hrf_sep hrf_OD hrf_disj using hr_i
  let r₀ : ℝ := if h : (Finset.univ : Finset (Fin m)).Nonempty then
    (Finset.univ.image r_f).min' (h.image _) else 1
  have hr₀_pos : 0 < r₀ := by
    dsimp only [r₀]; split_ifs with h
    · rw [Finset.lt_min'_iff]; intro v hv; rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩; exact hrf0 i
    · exact one_pos
  have hr₀_le : ∀ i : Fin m, r₀ ≤ r_f i := fun i => by
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i, Finset.mem_univ i⟩
    dsimp only [r₀]; rw [dite_eq_left hne]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  refine ⟨m, x, r₀, hr₀_pos, hx_inj, hx_rng,
    fun i => by linarith [hr₀_le i, hrf_in i],
    fun i j hij => by linarith [hr₀_le i, hrf_sep i j hij.symm],
    fun i => (Metric.closedBall_subset_closedBall (by linarith [hr₀_le i])).trans (hrf_OD i),
    fun i => (hrf_disj i).mono_left (Metric.closedBall_subset_closedBall (by linarith [hr₀_le i]))⟩

/-- Standard disjointness of each handle torus `S.torusMap j '' modelPuncturedTorus4D` from `Set.range b.map`. -/
lemma step1_torus_disjoint_bdy {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) :
    Disjoint (S.torusMap j '' modelPuncturedTorus4D) (Set.range b.map) := by
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  rw [Set.disjoint_left]; rintro _ ⟨w, hw, rfl⟩ ⟨p, hp⟩
  have hmem : S.torusMap j w ∈ S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg) ∩
      S.torusMap j '' modelPuncturedTorus4D := by
    refine ⟨⟨handleToEuc4 p.1, ⟨p.1, ?_, rfl⟩, (S.agrees_b p).trans hp⟩, w, hw, rfl⟩
    intro k
    have h1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hlt := punctureCenter_norm_add_radius_lt_quarter hg k
    have htr := norm_sub_norm_le (p.1.1 : Euc2) (punctureCenter g k)
    linarith
  rw [S.base_inter_torus j] at hmem
  rcases hmem with ⟨_, ⟨q0, hq0_seam, rfl⟩, hq0⟩
  let u0 : Euc2 := (punctureRadius g)⁻¹ • ((q0.1 : Euc2) - punctureCenter g j)
  have hu0_norm : ‖u0‖ = 1 := by
    dsimp only [u0]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos hg), hq0_seam,
      inv_mul_cancel₀ (punctureRadius_pos hg).ne']
  let q : attachingRegion := ⟨(⟨u0, mem_closedBall_zero_iff.mpr hu0_norm.le⟩, q0.2),
    mem_sphere_zero_iff_norm.mpr hu0_norm⟩
  have hq_eq : punctureSeamMap g hg j q = q0 := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change punctureCenter g j + punctureRadius g • ((punctureRadius g)⁻¹ • ((q0.1 : Euc2) - punctureCenter g j)) = q0.1
    rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos hg).ne', one_smul, add_sub_cancel]
  have hp_eq : S.baseMap (handleToEuc4 p.1) = S.baseMap (handleToEuc4 (punctureSeamMap g hg j q)) :=
    (S.agrees_b p).trans (hp.trans (hq_eq ▸ hq0).symm)
  have hps_b : punctureSeamMap g hg j q ∈ puncturedDiscBase g hg := fun k => by
    have hdist : ‖(punctureSeamMap g hg j q).1.1 - punctureCenter g j‖ = punctureRadius g := by
      simp only [punctureSeamMap, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (punctureRadius_pos hg), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    by_cases hkj : k = j
    · subst hkj; exact le_of_eq hdist.symm
    · have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
      have hne_val : (k.1 : ℕ) ≠ j.1 := fun h => hkj (Fin.ext h)
      have hdiff_ge : (1 : ℝ) ≤ |(k.1 : ℝ) - (j.1 : ℝ)| := by
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · have h1 : (k.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith only [h1])]; linarith only [h1]
        · have h1 : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith only [h1])]; linarith only [h1]
      have hcoord : |(punctureCenter g k - punctureCenter g j) 0| ≤ ‖punctureCenter g k - punctureCenter g j‖ :=
        Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (0 : Fin 2)
      have hsub0 : (punctureCenter g k - punctureCenter g j) 0 = ((k.1 : ℝ) - (j.1 : ℝ)) / (4 * (g : ℝ)) := by
        simp only [PiLp.sub_apply, punctureCenter, Matrix.cons_val_zero]; field_simp [hg'.ne']; ring
      rw [hsub0, abs_div, abs_of_pos (show (0 : ℝ) < 4 * (g : ℝ) by positivity)] at hcoord
      have h1 : 1 / (4 * (g : ℝ)) ≤ |(k.1 : ℝ) - (j.1 : ℝ)| / (4 * (g : ℝ)) :=
        div_le_div_of_nonneg_right hdiff_ge (by positivity)
      have h2 : 2 * punctureRadius g < 1 / (4 * (g : ℝ)) := by
        unfold punctureRadius
        rw [show (2 : ℝ) * (1 / (16 * (g : ℝ))) = 1 / (8 * (g : ℝ)) by field_simp [hg'.ne']; ring]
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith only [hg']
      have htri : ‖punctureCenter g k - punctureCenter g j‖ ≤
          ‖(punctureSeamMap g hg j q).1.1 - punctureCenter g k‖ +
          ‖(punctureSeamMap g hg j q).1.1 - punctureCenter g j‖ := by
        rw [show punctureCenter g k - punctureCenter g j =
            ((punctureSeamMap g hg j q).1.1 - punctureCenter g j) -
            ((punctureSeamMap g hg j q).1.1 - punctureCenter g k) by abel]
        exact (norm_sub_le _ _).trans (by rw [add_comm])
      linarith only [htri, hdist, hcoord, h1, h2]
  have hp_b : p.1 ∈ puncturedDiscBase g hg := fun k => by
    have h1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hlt := punctureCenter_norm_add_radius_lt_quarter hg k
    have htr := norm_sub_norm_le (p.1.1 : Euc2) (punctureCenter g k)
    linarith
  have hEqH := isEmbedding_handleToEuc4.injective (S.injOn_base ⟨p.1, hp_b, rfl⟩ ⟨_, hps_b, rfl⟩ hp_eq)
  have h1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have h2 : ‖(punctureSeamMap g hg j q).1.1‖ < 1 / 4 := by
    have htr := norm_add_le (punctureCenter g j) (punctureRadius g • (q.1.1 : Euc2))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg), mem_sphere_zero_iff_norm.mp q.2, mul_one] at htr
    exact lt_of_le_of_lt htr (punctureCenter_norm_add_radius_lt_quarter hg j)
  have hn : ‖(p.1.1 : Euc2)‖ = ‖(punctureSeamMap g hg j q).1.1‖ := congrArg (fun x : StandardHandle => ‖(x.1 : Euc2)‖) hEqH
  linarith

/-- Standard pairwise disjointness of the `2 * g` attaching boundaries of a surface stage `S`. -/
lemma step1_basis_pw_disjoint {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) :
    Pairwise fun (i₁ i₂ : Fin S.toThickened.genus × Bool) =>
      Disjoint
        (Set.range (if i₁.2 = true then S.toThickened.basisB i₁.1 else S.toThickened.basisA i₁.1).map)
        (Set.range (if i₂.2 = true then S.toThickened.basisB i₂.1 else S.toThickened.basisA i₂.1).map) := by
  have hAB : ∀ j : Fin S.toThickened.genus,
      Disjoint (Set.range (S.toThickened.basisA j).map) (Set.range (S.toThickened.basisB j).map) := fun j => by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨q, hEq⟩
    rw [S.basisA_eq j p, S.basisB_eq j q] at hEq
    have hmp : torusBasisAMap p ∈ modelPuncturedTorus4D := by
      have hs : extBasisModel4D false (handleToEuc4 p.1) = torusBasisAMap p := by
        simpa only [Bool.false_eq_true, ↓reduceIte] using extBasisModel4D_seam false p
      rw [← hs]
      exact extBasisModel4D_mem_torus false (by simp [handleToEuc4, mem_sphere_zero_iff_norm.mp p.2])
        (by simp [handleToEuc4, mem_sphere_zero_iff_norm.mp p.2]; norm_num)
        (by simp [handleToEuc4, mem_closedBall_zero_iff.mp p.1.2.2])
    have hmq : torusBasisBMap q ∈ modelPuncturedTorus4D := by
      have hs : extBasisModel4D true (handleToEuc4 q.1) = torusBasisBMap q := by
        simpa only [↓reduceIte] using extBasisModel4D_seam true q
      rw [← hs]
      exact extBasisModel4D_mem_torus true (by simp [handleToEuc4, mem_sphere_zero_iff_norm.mp q.2])
        (by simp [handleToEuc4, mem_sphere_zero_iff_norm.mp q.2]; norm_num)
        (by simp [handleToEuc4, mem_closedBall_zero_iff.mp q.1.2.2])
    have hEqT := S.injOn_torus j hmp hmq hEq.symm
    have hinvA := torusThickInv_leftInverse
      (θ := (p.1.1 : Euc2))
      (φ := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0)
      (v := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0)
      (mem_sphere_zero_iff_norm.mp p.2)
      (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0])
    have hinvB := torusThickInv_leftInverse
      (θ := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc2) 0) torusAntiE0)
      (φ := (q.1.1 : Euc2))
      (v := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc2) 1) torusAntiE0)
      (by rw [norm_rotAngle2D, norm_torusAntiE0])
      (mem_sphere_zero_iff_norm.mp q.2) (by rw [norm_rotAngle2D, norm_torusAntiE0])
    have hv := congrArg (fun z : Euc4 => (torusThickInvV z) 0) hEqT
    unfold torusBasisAMap torusBasisBMap at hv
    rw [hinvA.2.2, hinvB.2.2, rotAngle2D_torusBaseE0, rotAngle2D_torusAntiE0] at hv
    simp only [Matrix.cons_val_zero] at hv
    have hcp : 0 < Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) := Real.cos_pos_of_mem_Ioo <| by
      have h1 : |(p.1.2 : Euc2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans
        (mem_closedBall_zero_iff.mp p.1.2.2)
      constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, Real.pi_gt_d2]
    have hcq : 0 < Real.cos ((1 / 8 : ℝ) * (q.1.2 : Euc2) 1) := Real.cos_pos_of_mem_Ioo <| by
      have h1 : |(q.1.2 : Euc2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans
        (mem_closedBall_zero_iff.mp q.1.2.2)
      constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, Real.pi_gt_d2]
    linarith
  rintro ⟨j₁, s₁⟩ ⟨j₂, s₂⟩ hne
  by_cases hj : j₁ = j₂
  · subst hj; have hs : s₁ ≠ s₂ := fun h => hne (by rw [h])
    cases s₁ <;> cases s₂
    · exact (hs rfl).elim
    · exact hAB j₁
    · exact (hAB j₁).symm
    · exact (hs rfl).elim
  · refine (S.torus_pw_disjoint hj).mono ?_ ?_
    · cases s₁
      · exact (S.basisA_subset_bdry j₁).trans sdiff_subset
      · exact (S.basisB_subset_bdry j₁).trans sdiff_subset
    · cases s₂
      · exact (S.basisA_subset_bdry j₂).trans sdiff_subset
      · exact (S.basisB_subset_bdry j₂).trans sdiff_subset

lemma step1_isCompact_modelPuncturedTorus4D : IsCompact modelPuncturedTorus4D := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
    (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
      (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
  refine (hcl.isCompact.prod isCompact_univ).image ?_
  unfold torusThickMap
  have h1 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => p.1.1.1) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have h2 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => p.1.2.1) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have h3 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.2 : Euc2)) :=
    continuous_subtype_val.comp continuous_snd
  exact euc2ProdToEuc4CLM.continuous.comp
    (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp h3))).smul h1).prodMk
      ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp h3))).smul h2))

lemma step1_isCompact_surfaceThickening {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) : IsCompact S.toThickened.thickening := by
  rw [S.thickening_eq]
  have hbase : IsCompact (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) := by
    let _ : CompactSpace StandardHandle := inferInstance
    have hcl : IsClosed (puncturedDiscBase S.toThickened.genus S.genus_pos) := by
      have heq : puncturedDiscBase S.toThickened.genus S.genus_pos =
          ⋂ j : Fin S.toThickened.genus,
            {p : StandardHandle | punctureRadius S.toThickened.genus ≤
              ‖(p.1 : Euc2) - punctureCenter S.toThickened.genus j‖} := by
        ext p; simp [puncturedDiscBase]
      rw [heq]
      exact isClosed_iInter fun j => isClosed_le continuous_const
        (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
    exact (hcl.isCompact.image isEmbedding_handleToEuc4.continuous).image_of_continuousOn
      (S.contMDiffOn_baseMap.continuousOn.mono S.base_subset_dom)
  refine hbase.union (isCompact_iUnion fun j => ?_)
  exact step1_isCompact_modelPuncturedTorus4D.image_of_continuousOn
    ((S.contMDiffOn_torusMap j).continuousOn.mono (S.torus_subset_dom j))

lemma step1_cap_range_subset_open_union_bdy {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) :
    Set.range C.disc.framing ⊆
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪ Set.range b.map := by
  rintro _ ⟨p, rfl⟩
  by_cases hlt : ‖(p.1 : Euc2)‖ < 1
  · exact Or.inl ⟨p, mem_ball_zero_iff.mpr hlt, rfl⟩
  · have h1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
    exact Or.inr ⟨⟨p, mem_sphere_zero_iff_norm.mpr h1⟩, (C.disc.agrees_boundary _).symm⟩

/-- Packaged output of Stages 1–3 of multi-surface symmetric push-off (countable triple-free
preparation, pairwise-disjoint torus rooms `V_tor`, standardized outer collars `C_std`, shrunk
closed-safe `U_tor`, and torus open embeddings `(W_big, inv_big, r'_A, r'_B, ρ₀)`). -/
structure Step1MultiPrepData
    {K : Set M} {A B : Type}
    {b_S : A → FramedDiskBoundary M K} (S : ∀ α : A, SmoothModelSurfaceStage4D (b_S α))
    (V_S : A → Set M) (V_C : ∀ α : A, Fin (S α).toThickened.genus → Bool → Set M)
    (b_D : B → FramedDiskBoundary M K) (V_D : B → Set M)
    (Z_avoid : Set M) where
  V_tor : A → Set M
  U_tor : A → Set M
  C_std : ∀ (α : A) (j : Fin (S α).toThickened.genus) (s : Bool),
    SmoothCap4D (if s = true then (S α).toThickened.basisB j else (S α).toThickened.basisA j)
  D_tf : ∀ β : B, SmoothCap4D (b_D β)
  δ : ∀ α : A, Fin (S α).toThickened.genus → Bool → ℝ
  Λ : ∀ α : A, Fin (S α).toThickened.genus → Bool → ℝ
  W_big : ∀ α : A, Fin (S α).toThickened.genus → Set Euc4
  inv_big : ∀ α : A, Fin (S α).toThickened.genus → M → Euc4
  r'_A : ∀ α : A, Fin (S α).toThickened.genus → ℝ
  r'_B : ∀ α : A, Fin (S α).toThickened.genus → ℝ
  ρ₀ : A → ℝ
  hVtor_open : ∀ α, IsOpen (V_tor α)
  hVtor_sub : ∀ α, V_tor α ⊆ V_S α
  hVtor_pw : Pairwise fun α₁ α₂ => Disjoint (V_tor α₁) (V_tor α₂)
  hVtor_disj_bS : ∀ α, Disjoint (V_tor α) (Set.range (b_S α).map)
  hVtor_disj_D : ∀ α β, Disjoint (V_tor α) (Set.range (D_tf β).disc.framing)
  hVtor_disj_otherS : ∀ α α', α ≠ α' → Disjoint (V_tor α) (S α').toThickened.thickening
  hVtor_disj_otherC : ∀ α α' j' s', α ≠ α' → Disjoint (V_tor α) (Set.range (C_std α' j' s').disc.framing)
  hUtor_open : ∀ α, IsOpen (U_tor α)
  hUtor_cl_sub : ∀ α, closure (U_tor α) ⊆ V_tor α
  hD_open : ∀ β, (D_tf β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_D β
  hD_self_tr : ∀ β (x y : ClosedD2), x ≠ y →
    IsManifoldTransverseAt 4 (discCoreMap4D (D_tf β).disc) (discCoreMap4D (D_tf β).disc) x.1 y.1
  hD_self_fin : ∀ β, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (D_tf β).disc.core p.1 = (D_tf β).disc.core p.2}.Finite
  hC_bounds : ∀ α j s, 0 < δ α j s ∧ δ α j s ≤ 1 / 8 ∧ 0 < Λ α j s ∧ Λ α j s ≤ 1 / 2
  hC_col_eq : ∀ α j s (p : StandardHandle), 1 - δ α j s / 4 ≤ ‖(p.1 : Euc2)‖ →
    (C_std α j s).disc.framing p =
      (S α).torusMap j (extBasisModel4D s (collarLinMap (Λ α j s) (handleToEuc4 p)))
  hC_open : ∀ α j s, (C_std α j s).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
    V_C α j s ∪ V_tor α
  hC_disj_S : ∀ α j s, Disjoint ((C_std α j s).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
    (S α).toThickened.thickening
  hC_disj_otherS : ∀ α j s α', α ≠ α' → Disjoint (Set.range (C_std α j s).disc.framing)
    (S α').toThickened.thickening
  hC_col_inj : ∀ α j s, Set.InjOn (C_std α j s).disc.framing {p : StandardHandle | 1 - δ α j s ≤ ‖(p.1 : Euc2)‖}
  hC_col_disj_in : ∀ α j s, Disjoint
    ((C_std α j s).disc.framing '' {p : StandardHandle | 1 - δ α j s ≤ ‖(p.1 : Euc2)‖})
    ((C_std α j s).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ < 1 - δ α j s})
  hC_col_disj_Z : ∀ α j s, Disjoint
    ((C_std α j s).disc.framing '' {p : StandardHandle | 1 - δ α j s ≤ ‖(p.1 : Euc2)‖}) Z_avoid
  hC_col_disj_D : ∀ α j s β, Disjoint
    ((C_std α j s).disc.framing '' {p : StandardHandle | 1 - δ α j s ≤ ‖(p.1 : Euc2)‖})
    (Set.range (D_tf β).disc.framing)
  hC_col_disj_otherC : ∀ (c₁ c₂ : Σ α : A, Fin (S α).toThickened.genus × Bool), c₁ ≠ c₂ →
    Disjoint
      ((C_std c₁.1 c₁.2.1 c₁.2.2).disc.framing '' {p : StandardHandle | 1 - δ c₁.1 c₁.2.1 c₁.2.2 ≤ ‖(p.1 : Euc2)‖})
      (Set.range (C_std c₂.1 c₂.2.1 c₂.2.2).disc.framing)
  hC_self_fin : ∀ α j s, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
    (C_std α j s).disc.core p.1 = (C_std α j s).disc.core p.2}.Finite
  hC_self_in : ∀ α j s (x y : ClosedD2), x ≠ y →
    (C_std α j s).disc.core x = (C_std α j s).disc.core y →
    ‖(x : Euc2)‖ < 1 - δ α j s ∧ ‖(y : Euc2)‖ < 1 - δ α j s
  hC_pair_fin : ∀ (c₁ c₂ : Σ α : A, Fin (S α).toThickened.genus × Bool), c₁ ≠ c₂ →
    {p : ClosedD2 × ClosedD2 | (C_std c₁.1 c₁.2.1 c₁.2.2).disc.core p.1 =
      (C_std c₂.1 c₂.2.1 c₂.2.2).disc.core p.2}.Finite
  hCD_tr : ∀ α j s β (x y : ClosedD2),
    IsManifoldTransverseAt 4 (discCoreMap4D (D_tf β).disc) (discCoreMap4D (C_std α j s).disc) x.1 y.1
  hCD_fin : ∀ α j s β, {p : ClosedD2 × ClosedD2 |
    (D_tf β).disc.core p.1 = (C_std α j s).disc.core p.2}.Finite
  hNoTriple_CDC : ∀ (c₁ c₂ : Σ α : A, Fin (S α).toThickened.genus × Bool) (β : B) (x u₁ u₂ : ClosedD2),
    (D_tf β).disc.core x = (C_std c₁.1 c₁.2.1 c₁.2.2).disc.core u₁ →
    (c₁, u₁) ≠ (c₂, u₂) →
    (D_tf β).disc.core x ≠ (C_std c₂.1 c₂.2.1 c₂.2.2).disc.core u₂
  hNoTriple_DDC : ∀ (c : Σ α : A, Fin (S α).toThickened.genus × Bool) (β : B) (x₁ x₂ u : ClosedD2),
    (D_tf β).disc.core x₁ = (C_std c.1 c.2.1 c.2.2).disc.core u →
    x₁ ≠ x₂ →
    (D_tf β).disc.core x₂ ≠ (C_std c.1 c.2.1 c.2.2).disc.core u
  hNoTriple_Dself : ∀ (c : Σ α : A, Fin (S α).toThickened.genus × Bool) (β : B) (x y u : ClosedD2),
    (D_tf β).disc.core x = (C_std c.1 c.2.1 c.2.2).disc.core u →
    x ≠ y → (D_tf β).disc.core x ≠ (D_tf β).disc.core y
  hρ₀_bds : ∀ α, 0 < ρ₀ α ∧ ρ₀ α ≤ 1 / 16
  hr'_bds : ∀ α j, 1 - δ α j false / 4 ≤ r'_A α j ∧ r'_A α j < 1 ∧
    1 - δ α j true / 4 ≤ r'_B α j ∧ r'_B α j < 1
  hρ₀_col : ∀ α j, ρ₀ α ≤ (1 / 2) * Λ α j false * (1 - r'_A α j) ∧
    ρ₀ α ≤ (1 / 2) * Λ α j true * (1 - r'_B α j)
  hWbig : ∀ α j, IsOpen (W_big α j) ∧ modelPuncturedTorus4D ⊆ W_big α j ∧
    W_big α j ⊆ (S α).torusOpenDom j ∧ W_big α j ⊆ torusThickOpenDom ∧
    IsOpen ((S α).torusMap j '' W_big α j) ∧ (S α).torusMap j '' W_big α j ⊆ U_tor α ∧
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (inv_big α j) ((S α).torusMap j '' W_big α j) ∧
    (∀ z ∈ W_big α j, inv_big α j ((S α).torusMap j z) = z) ∧
    (∀ y ∈ (S α).torusMap j '' W_big α j, (S α).torusMap j (inv_big α j y) = y) ∧
    (∀ w ∈ W_big α j, ((torusThickInvTheta w) 0 ≤ -(1 / 2 : ℝ) ∨ (torusThickInvPhi w) 0 ≤ 0) →
      (S α).torusMap j w ∉ (S α).baseMap '' (handleToEuc4 '' puncturedDiscBase (S α).toThickened.genus (S α).genus_pos))
  hWbig_pw : ∀ α, Pairwise fun j₁ j₂ => Disjoint ((S α).torusMap j₁ '' W_big α j₁) ((S α).torusMap j₂ '' W_big α j₂)
  hcov_th : ∀ α j (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → θ 0 < 1 →
    |torusUnitAngle θ| ≤ 1 / 4 → ‖v‖ ≤ 1 + ρ₀ α → torusThickMap θ φ v ∈ W_big α j
  hcov_ph : ∀ α j (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → φ 0 < 1 →
    |torusUnitAngle φ| ≤ 1 / 4 → ‖v‖ ≤ 1 + ρ₀ α → torusThickMap θ φ v ∈ W_big α j
  hCA_col_W : ∀ α j (u w : Euc2), r'_A α j ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖w‖ ≤ 1 →
    extBasisModel4D false (collarLinMap (Λ α j false) (euc2ProdToEuc4 (u, w))) ∈ W_big α j
  hCB_col_W : ∀ α j (u w : Euc2), r'_B α j ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖w‖ ≤ 1 →
    extBasisModel4D true (collarLinMap (Λ α j true) (euc2ProdToEuc4 (u, w))) ∈ W_big α j
  hCA_in_av : ∀ α j l, Disjoint
    ((C_std α l false).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r'_A α l})
    ((S α).torusMap j '' {w : Euc4 | w ∈ W_big α j ∧ ‖torusThickInvV w‖ < 1 + ρ₀ α})
  hCB_in_av : ∀ α j l, Disjoint
    ((C_std α l true).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r'_B α l})
    ((S α).torusMap j '' {w : Euc4 | w ∈ W_big α j ∧ ‖torusThickInvV w‖ < 1 + ρ₀ α})

set_option maxHeartbeats 800000 in
/-- Executes Stages 1–3 of multi-surface push-off cleanly. -/
theorem step1_multi_prep_stages123
    (orient : SmoothOrientation4D M) {K : Set M} {Z_avoid : Set M} (hZ_closed : IsClosed Z_avoid)
    {A B : Type} [Countable A] [Countable B]
    {b_S : A → FramedDiskBoundary M K} (S : ∀ α : A, SmoothModelSurfaceStage4D (b_S α))
    (C_cap : ∀ (α : A) (j : Fin (S α).toThickened.genus) (s : Bool),
      SmoothCap4D (if s = true then (S α).toThickened.basisB j else (S α).toThickened.basisA j))
    (V_S : A → Set M) (hVS_open : ∀ α, IsOpen (V_S α))
    (hVS_tor : ∀ α j, (S α).torusMap j '' modelPuncturedTorus4D ⊆ V_S α)
    (hVS_K : ∀ α, Disjoint (V_S α) K) (hVS_Z : ∀ α, Disjoint (V_S α) Z_avoid)
    (V_C : ∀ α : A, Fin (S α).toThickened.genus → Bool → Set M)
    (hVC_open : ∀ α j s, IsOpen (V_C α j s))
    (hVC_sub : ∀ α j s, (C_cap α j s).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_C α j s)
    (hVC_K : ∀ α j s, Disjoint (V_C α j s) K)
    (hVC_S : ∀ α j s α', Disjoint (V_C α j s) (S α').toThickened.thickening)
    {b_D : B → FramedDiskBoundary M K} (D : ∀ β : B, SmoothCap4D (b_D β))
    (V_D : B → Set M) (hVD_open : ∀ β, IsOpen (V_D β))
    (hVD_sub : ∀ β, (D β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_D β)
    (hVD_K : ∀ β, Disjoint (V_D β) K)
    (hVD_S : ∀ β α, Disjoint (V_D β) (S α).toThickened.thickening)
    (hVC_bdyD : ∀ α j s β, Disjoint (V_C α j s) (Set.range (b_D β).map))
    (hVD_bdyD : ∀ β β', Disjoint (V_D β) (Set.range (b_D β').map))
    (hS_pw : Pairwise fun α₁ α₂ => Disjoint (S α₁).toThickened.thickening (S α₂).toThickened.thickening)
    (hD_bdy_pw : Pairwise fun β₁ β₂ => Disjoint (Set.range (b_D β₁).map) (Set.range (b_D β₂).map))
    (hD_bdy_S : ∀ β α, Disjoint (Set.range (b_D β).map) (S α).toThickened.thickening)
    (hLF_S : LocallyFinite (fun α : A =>
      (S α).toThickened.thickening ∪ V_S α ∪ ⋃ (j : Fin (S α).toThickened.genus) (s : Bool), V_C α j s))
    (hLF_D : LocallyFinite (fun β : B => V_D β ∪ Set.range (b_D β).map)) :
    Nonempty (Step1MultiPrepData S V_S V_C b_D V_D Z_avoid) := by
  classical
  let IdxC := Σ α : A, Fin (S α).toThickened.genus × Bool
  let I := IdxC ⊕ B
  let b_I : I → FramedDiskBoundary M K := fun i => match i with
    | Sum.inl ⟨α, j, s⟩ => if s = true then (S α).toThickened.basisB j else (S α).toThickened.basisA j
    | Sum.inr β => b_D β
  let C_I : ∀ i : I, SmoothCap4D (b_I i) := fun i => match i with
    | Sum.inl ⟨α, j, s⟩ => C_cap α j s
    | Sum.inr β => D β
  let V_I : I → Set M := fun i => match i with
    | Sum.inl ⟨α, j, s⟩ => V_C α j s
    | Sum.inr β => V_D β
  have hbC_sub_S : ∀ (α : A) (j : Fin (S α).toThickened.genus) (s : Bool),
      Set.range (if s = true then (S α).toThickened.basisB j else (S α).toThickened.basisA j).map ⊆
        (S α).toThickened.thickening := fun α j s => by
    cases s
    · exact (S α).toThickened.basisA_subset j
    · exact (S α).toThickened.basisB_subset j
  have hVI_bdy : ∀ i j : I, Disjoint (V_I i) (Set.range (b_I j).map) := by
    rintro (⟨α, j, s⟩ | β) (⟨α', j', s'⟩ | β')
    · exact (hVC_S α j s α').mono_right (hbC_sub_S α' j' s')
    · exact hVC_bdyD α j s β'
    · exact (hVD_S β α').mono_right (hbC_sub_S α' j' s')
    · exact hVD_bdyD β β'
  have hbI_pw : Pairwise fun i₁ i₂ : I => Disjoint (Set.range (b_I i₁).map) (Set.range (b_I i₂).map) := by
    rintro (⟨α₁, j₁, s₁⟩ | β₁) (⟨α₂, j₂, s₂⟩ | β₂) hne
    · by_cases hα : α₁ = α₂
      · subst hα
        have hjs : (j₁, s₁) ≠ (j₂, s₂) := fun h => hne (by cases h; rfl)
        exact step1_basis_pw_disjoint (S α₁) hjs
      · exact (hS_pw hα).mono (hbC_sub_S α₁ j₁ s₁) (hbC_sub_S α₂ j₂ s₂)
    · exact (hD_bdy_S β₂ α₁).symm.mono_left (hbC_sub_S α₁ j₁ s₁)
    · exact (hD_bdy_S β₁ α₂).mono_right (hbC_sub_S α₂ j₂ s₂)
    · exact hD_bdy_pw fun h => hne (by rw [h])
  -- Stage 1: Countable triple-free cap preparation on `I = IdxC ⊕ B`.
  obtain ⟨C_tfI, hCtf_V, hCtf_rng, hCtf_self_tr, hCtf_self_fin, hCtf_pair_tr, hCtf_pair_fin, hCtf_noTr⟩ :=
    step1_countable_tripleFree_caps orient b_I C_I V_I
      (fun i => by rcases i with ⟨α, j, s⟩ | β; exact hVC_open α j s; exact hVD_open β)
      (fun i => by rcases i with ⟨α, j, s⟩ | β; exact hVC_sub α j s; exact hVD_sub β)
      (fun i => by rcases i with ⟨α, j, s⟩ | β; exact hVC_K α j s; exact hVD_K β)
      hVI_bdy hbI_pw
  let C_tf : ∀ (α : A) (j : Fin (S α).toThickened.genus) (s : Bool),
      SmoothCap4D (if s = true then (S α).toThickened.basisB j else (S α).toThickened.basisA j) :=
    fun α j s => C_tfI (Sum.inl ⟨α, j, s⟩)
  let D_tf : ∀ β : B, SmoothCap4D (b_D β) := fun β => C_tfI (Sum.inr β)
  -- Local finiteness helpers for closed unions of `D_tf` and `C_tf`:
  let AllD : Set M := ⋃ β : B, Set.range (D_tf β).disc.framing
  have hAllD_cl : IsClosed AllD :=
    (hLF_D.subset fun β => hCtf_rng (Sum.inr β)).isClosed_iUnion fun β => (step1_isCompact_capRange (D_tf β)).isClosed
  let C_stage (α : A) : Set M := ⋃ (j : Fin (S α).toThickened.genus) (s : Bool), Set.range (C_tf α j s).disc.framing
  have hCstage_cpt : ∀ α, IsCompact (C_stage α) := fun α =>
    isCompact_iUnion fun j => isCompact_iUnion fun s => step1_isCompact_capRange (C_tf α j s)
  have hCstage_sub_R : ∀ α, C_stage α ⊆
      (S α).toThickened.thickening ∪ V_S α ∪ ⋃ (j : Fin (S α).toThickened.genus) (s : Bool), V_C α j s := by
    intro α y hy
    rcases mem_iUnion₂.mp hy with ⟨j, s, hmem⟩
    rcases hCtf_rng (Sum.inl ⟨α, j, s⟩) hmem with hVC | hBdy
    · exact Or.inr (mem_iUnion₂.mpr ⟨j, s, hVC⟩)
    · exact Or.inl (Or.inl (hbC_sub_S α j s hBdy))
  -- Stage 2: Pairwise-disjoint torus rooms `V_tor α` and standardized outer collars `C_std`.
  let T_tor (α : A) : Set M := ⋃ j : Fin (S α).toThickened.genus, (S α).torusMap j '' modelPuncturedTorus4D
  have hTtor_cpt : ∀ α, IsCompact (T_tor α) := fun α =>
    isCompact_iUnion fun j => step1_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S α).contMDiffOn_torusMap j).continuousOn.mono ((S α).torus_subset_dom j))
  have hTtor_sub_S : ∀ α, T_tor α ⊆ (S α).toThickened.thickening := fun α => by
    rw [(S α).thickening_eq]; exact subset_union_right
  have hTtor_lf : LocallyFinite T_tor :=
    hLF_S.subset fun α => (hTtor_sub_S α).trans (subset_union_left.trans subset_union_left)
  let Obs (α : A) : Set M :=
    Set.range (b_S α).map ∪ AllD ∪
      (⋃ (α' : {α' : A // α' ≠ α}), (S α'.1).toThickened.thickening ∪ C_stage α'.1)
  have hObs_cl : ∀ α, IsClosed (Obs α) := fun α =>
    ((step1_isCompact_bdy (b_S α)).isClosed.union hAllD_cl).union <|
      ((hLF_S.subset fun α' => union_subset (subset_union_left.trans subset_union_left) (hCstage_sub_R α')).comp_injective
        Subtype.val_injective).isClosed_iUnion fun α' =>
          ((step1_isCompact_surfaceThickening (S α'.1)).union (hCstage_cpt α'.1)).isClosed
  have hTtor_Obs : ∀ α, Disjoint (T_tor α) (Obs α) := fun α => by
    refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
    · exact disjoint_iUnion_left.mpr fun j => step1_torus_disjoint_bdy (S α) j
    · refine disjoint_iUnion_right.mpr fun β => ?_
      exact ((hVD_S β α).symm.union_right (hD_bdy_S β α).symm).mono (hTtor_sub_S α) (hCtf_rng (Sum.inr β))
    · refine disjoint_iUnion_right.mpr fun ⟨α', hne⟩ => Disjoint.union_right ((hS_pw hne.symm).mono_left (hTtor_sub_S α)) ?_
      refine disjoint_iUnion_right.mpr fun j' => disjoint_iUnion_right.mpr fun s' => ?_
      exact ((hVC_S α' j' s' α).symm.union_right ((hS_pw hne.symm).mono_right (hbC_sub_S α' j' s'))).mono
        (hTtor_sub_S α) (hCtf_rng (Sum.inl ⟨α', j', s'⟩))
  obtain ⟨V_tor, hVtor_open, hTtor_Vtor, hVtor_subU, hVtor_pw⟩ :=
    step1_locallyFinite_disjointOpen T_tor (fun α => V_S α \ Obs α) hTtor_cpt hTtor_lf
      (fun α₁ α₂ hne => (hS_pw hne).mono (hTtor_sub_S α₁) (hTtor_sub_S α₂))
      (fun α => (hVS_open α).sdiff (hObs_cl α))
      (fun α y hy => ⟨by rcases mem_iUnion.mp hy with ⟨j, hj⟩; exact hVS_tor α j hj,
        Set.disjoint_left.mp (hTtor_Obs α) hy⟩)
  have hVtor_VS : ∀ α, V_tor α ⊆ V_S α := fun α => (hVtor_subU α).trans sdiff_subset
  have hVtor_Obs : ∀ α, Disjoint (V_tor α) (Obs α) := fun α =>
    disjoint_sdiff_self_left.mono_left (hVtor_subU α)
  have hStd_ex : ∀ α : A, ∃ (C_std_α : ∀ j s,
        SmoothCap4D (if s = true then (S α).toThickened.basisB j else (S α).toThickened.basisA j))
      (δ_α Λ_α : Fin (S α).toThickened.genus → Bool → ℝ),
      (∀ j s, 0 < δ_α j s ∧ δ_α j s ≤ 1 / 8 ∧ 0 < Λ_α j s ∧ Λ_α j s ≤ 1 / 2) ∧
      (∀ j s (p : StandardHandle), ‖(p.1 : Euc2)‖ ≤ 1 - δ_α j s →
        (C_std_α j s).disc.framing p = (C_tf α j s).disc.framing p) ∧
      (∀ j s (p : StandardHandle), 1 - δ_α j s / 4 ≤ ‖(p.1 : Euc2)‖ →
        (C_std_α j s).disc.framing p =
          (S α).torusMap j (extBasisModel4D s (collarLinMap (Λ_α j s) (handleToEuc4 p)))) ∧
      (∀ j s, Set.range (C_std_α j s).disc.framing ⊆ Set.range (C_tf α j s).disc.framing ∪ V_tor α) ∧
      (∀ j s, (C_std_α j s).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        ((C_tf α j s).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          (V_tor α \ (S α).toThickened.thickening)) ∧
      (∀ j s, Disjoint ((C_std_α j s).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (S α).toThickened.thickening) ∧
      (∀ j s, Set.InjOn (C_std_α j s).disc.framing {p : StandardHandle | 1 - δ_α j s ≤ ‖(p.1 : Euc2)‖}) ∧
      (∀ j s, Disjoint
        ((C_std_α j s).disc.framing '' {p : StandardHandle | 1 - δ_α j s ≤ ‖(p.1 : Euc2)‖})
        ((C_std_α j s).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ < 1 - δ_α j s})) ∧
      (∀ j s, Disjoint
        ((C_std_α j s).disc.framing '' {p : StandardHandle | 1 - δ_α j s ≤ ‖(p.1 : Euc2)‖})
        (Z_avoid ∪ (V_tor α)ᶜ ∪ Obs α)) ∧
      (∀ j₁ s₁ j₂ s₂, (j₁, s₁) ≠ (j₂, s₂) →
        Disjoint
          ((C_std_α j₁ s₁).disc.framing '' {p : StandardHandle | 1 - δ_α j₁ s₁ ≤ ‖(p.1 : Euc2)‖})
          (Set.range (C_std_α j₂ s₂).disc.framing)) ∧
      (∀ j s (x y : ClosedD2), x ≠ y →
        ((C_std_α j s).disc.core x = (C_std_α j s).disc.core y ↔
          (C_tf α j s).disc.core x = (C_tf α j s).disc.core y)) ∧
      (∀ j s (x y : ClosedD2), x ≠ y →
        (C_tf α j s).disc.core x = (C_tf α j s).disc.core y →
        ‖(x : Euc2)‖ < 1 - δ_α j s ∧ ‖(y : Euc2)‖ < 1 - δ_α j s) := fun α => by
    let A_ext : Set M := Z_avoid ∪ (V_tor α)ᶜ ∪ Obs α
    have hAext_cl : IsClosed A_ext := (hZ_closed.union (hVtor_open α).isClosed_compl).union (hObs_cl α)
    have hAext_disj : ∀ j s, Disjoint A_ext
        (Set.range (if s = true then (S α).toThickened.basisB j else (S α).toThickened.basisA j).map) := fun j s => by
      have hb_T : Set.range (if s = true then (S α).toThickened.basisB j else (S α).toThickened.basisA j).map ⊆ T_tor α := by
        cases s
        · exact ((S α).basisA_subset_bdry j).trans (sdiff_subset.trans fun _ hy => mem_iUnion.mpr ⟨j, hy⟩)
        · exact ((S α).basisB_subset_bdry j).trans (sdiff_subset.trans fun _ hy => mem_iUnion.mpr ⟨j, hy⟩)
      refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ((hTtor_Obs α).symm.mono_right hb_T)
      · exact (hVS_Z α).symm.mono_right (hb_T.trans ((hTtor_Vtor α).trans (hVtor_VS α)))
      · exact disjoint_compl_left.mono_right (hb_T.trans (hTtor_Vtor α))
    exact step1_standardize_stage_caps (S α) (C_tf α)
      (fun j s => (hVC_S α j s α).mono_left (hCtf_V (Sum.inl ⟨α, j, s⟩)))
      (V_tor α) (hVtor_open α) ((hVS_K α).mono_left (hVtor_VS α))
      (fun j => (subset_iUnion _ j).trans (hTtor_Vtor α))
      A_ext hAext_cl hAext_disj
  choose C_std δ Λ hC_bds hC_eq_in hC_col_eq hC_rng hC_open hC_disj_S hC_col_inj hC_col_disj_in
    hC_col_disj_A hC_col_disj_same hC_dp_iff hC_dp_in using hStd_ex
  -- Stage 3: Shrink `U_tor α` inside `V_tor α` and build torus open embeddings `(W_big, inv_big, r'_A, r'_B, ρ₀)`.
  have hEmb_ex : ∀ α : A, ∃ (U_tor_α : Set M)
      (W_big_α : Fin (S α).toThickened.genus → Set Euc4)
      (inv_big_α : Fin (S α).toThickened.genus → M → Euc4)
      (rA_α rB_α : Fin (S α).toThickened.genus → ℝ) (ρ₀_α : ℝ),
      IsOpen U_tor_α ∧ closure U_tor_α ⊆ V_tor α ∧
      0 < ρ₀_α ∧ ρ₀_α ≤ 1 / 16 ∧
      (∀ j, 1 - δ α j false / 4 ≤ rA_α j ∧ rA_α j < 1 ∧ 1 - δ α j true / 4 ≤ rB_α j ∧ rB_α j < 1) ∧
      (∀ j, ρ₀_α ≤ (1 / 2) * Λ α j false * (1 - rA_α j) ∧ ρ₀_α ≤ (1 / 2) * Λ α j true * (1 - rB_α j)) ∧
      (∀ j, IsOpen (W_big_α j) ∧ modelPuncturedTorus4D ⊆ W_big_α j ∧
        W_big_α j ⊆ (S α).torusOpenDom j ∧ W_big_α j ⊆ torusThickOpenDom ∧
        IsOpen ((S α).torusMap j '' W_big_α j) ∧ (S α).torusMap j '' W_big_α j ⊆ U_tor_α ∧
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (inv_big_α j) ((S α).torusMap j '' W_big_α j) ∧
        (∀ z ∈ W_big_α j, inv_big_α j ((S α).torusMap j z) = z) ∧
        (∀ y ∈ (S α).torusMap j '' W_big_α j, (S α).torusMap j (inv_big_α j y) = y) ∧
        (∀ w ∈ W_big_α j, ((torusThickInvTheta w) 0 ≤ -(1 / 2 : ℝ) ∨ (torusThickInvPhi w) 0 ≤ 0) →
          (S α).torusMap j w ∉ (S α).baseMap '' (handleToEuc4 '' puncturedDiscBase (S α).toThickened.genus (S α).genus_pos))) ∧
      Pairwise (fun j₁ j₂ => Disjoint ((S α).torusMap j₁ '' W_big_α j₁) ((S α).torusMap j₂ '' W_big_α j₂)) ∧
      (∀ j (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → θ 0 < 1 →
        |torusUnitAngle θ| ≤ 1 / 4 → ‖v‖ ≤ 1 + ρ₀_α → torusThickMap θ φ v ∈ W_big_α j) ∧
      (∀ j (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → φ 0 < 1 →
        |torusUnitAngle φ| ≤ 1 / 4 → ‖v‖ ≤ 1 + ρ₀_α → torusThickMap θ φ v ∈ W_big_α j) ∧
      (∀ j (u w : Euc2), rA_α j ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖w‖ ≤ 1 →
        extBasisModel4D false (collarLinMap (Λ α j false) (euc2ProdToEuc4 (u, w))) ∈ W_big_α j) ∧
      (∀ j (u w : Euc2), rB_α j ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖w‖ ≤ 1 →
        extBasisModel4D true (collarLinMap (Λ α j true) (euc2ProdToEuc4 (u, w))) ∈ W_big_α j) ∧
      (∀ j l, Disjoint ((C_std α l false).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ rA_α l})
        ((S α).torusMap j '' {w : Euc4 | w ∈ W_big_α j ∧ ‖torusThickInvV w‖ < 1 + ρ₀_α})) ∧
      (∀ j l, Disjoint ((C_std α l true).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ rB_α l})
        ((S α).torusMap j '' {w : Euc4 | w ∈ W_big_α j ∧ ‖torusThickInvV w‖ < 1 + ρ₀_α})) := fun α => by
    obtain ⟨r_u, hru0, hru_sub⟩ := (hTtor_cpt α).exists_thickening_subset_open (hVtor_open α) (hTtor_Vtor α)
    let U_tor_α : Set M := Metric.thickening (r_u / 2) (T_tor α)
    have hcth_sub : Metric.cthickening (r_u / 2) (T_tor α) ⊆ Metric.thickening r_u (T_tor α) :=
      Metric.cthickening_subset_thickening
        (δ₁ := (⟨r_u / 2, (half_pos hru0).le⟩ : NNReal)) (δ₂ := r_u) (half_lt_self hru0) (T_tor α)
    have hUcl : closure U_tor_α ⊆ V_tor α :=
      (closure_minimal (Metric.thickening_subset_cthickening (r_u / 2) (T_tor α)) Metric.isClosed_cthickening).trans
        (hcth_sub.trans hru_sub)
    obtain ⟨W_big_α, inv_big_α, rA_α, rB_α, ρ₀_α, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
      v2Asm_torus_pushOff_openEmb_with_collar (S α) (fun j => C_std α j false) (fun j => C_std α j true)
        (fun j => hC_disj_S α j false) (fun j => hC_disj_S α j true)
        (fun j => 1 - δ α j false / 4) (fun j => Λ α j false) (fun j => 1 - δ α j true / 4) (fun j => Λ α j true)
        (fun j => by linarith [(hC_bds α j false).2.1]) (fun j => by linarith [(hC_bds α j false).1])
        (fun j => (hC_bds α j false).2.2.1) (fun j => (hC_bds α j false).2.2.2)
        (fun j => by linarith [(hC_bds α j true).2.1]) (fun j => by linarith [(hC_bds α j true).1])
        (fun j => (hC_bds α j true).2.2.1) (fun j => (hC_bds α j true).2.2.2)
        (fun j p hp => hC_col_eq α j false p hp) (fun j p hp => hC_col_eq α j true p hp)
        U_tor_α Metric.isOpen_thickening
        (fun j _ hy => Metric.self_subset_thickening (half_pos hru0) (T_tor α) (mem_iUnion.mpr ⟨j, hy⟩))
    exact ⟨U_tor_α, W_big_α, inv_big_α, rA_α, rB_α, ρ₀_α, Metric.isOpen_thickening, hUcl,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  choose U_tor W_big inv_big r'_A r'_B ρ₀ hUtor_open hUtor_cl_sub hρ₀0 hρ₀16 hr'_bds hρ₀_col hWbig hWbig_pw
    hcov_th hcov_ph hCA_col_W hCB_col_W hCA_in_av hCB_in_av using hEmb_ex
  -- Helper: any core hit between `C_std c` and `D_tf β` (or another `C_std c'`) occurs strictly inside `‖u‖ < 1 - δ c`!
  have hObs_D : ∀ α β, Set.range (D_tf β).disc.framing ⊆ Obs α := fun α β y hy =>
    Or.inl (Or.inr (mem_iUnion.mpr ⟨β, hy⟩))
  have hObs_otherS : ∀ α α', α ≠ α' → (S α').toThickened.thickening ⊆ Obs α := fun α α' hne y hy =>
    Or.inr (mem_iUnion.mpr ⟨⟨α', hne.symm⟩, Or.inl hy⟩)
  have hObs_otherC : ∀ α α' j' s', α ≠ α' → Set.range (C_tf α' j' s').disc.framing ⊆ Obs α := fun α α' j' s' hne y hy =>
    Or.inr (mem_iUnion.mpr ⟨⟨α', hne.symm⟩, Or.inr (mem_iUnion₂.mpr ⟨j', s', hy⟩)⟩)
  have hC_col_sub_Vtor : ∀ α j s, (C_std α j s).disc.framing '' {p : StandardHandle | 1 - δ α j s ≤ ‖(p.1 : Euc2)‖} ⊆
      V_tor α := fun α j s =>
    Set.disjoint_compl_right_iff_subset.mp ((hC_col_disj_A α j s).mono_right (subset_union_right.trans subset_union_left))
  have hC_col_disj_otherC : ∀ (c₁ c₂ : IdxC), c₁ ≠ c₂ →
      Disjoint ((C_std c₁.1 c₁.2.1 c₁.2.2).disc.framing '' {p : StandardHandle | 1 - δ c₁.1 c₁.2.1 c₁.2.2 ≤ ‖(p.1 : Euc2)‖})
        (Set.range (C_std c₂.1 c₂.2.1 c₂.2.2).disc.framing) := by
    rintro ⟨α₁, j₁, s₁⟩ ⟨α₂, j₂, s₂⟩ hne
    by_cases hα : α₁ = α₂
    · subst hα
      exact hC_col_disj_same α₁ j₁ s₁ j₂ s₂ fun h => hne (by cases h; rfl)
    · refine Disjoint.mono_right (hC_rng α₂ j₂ s₂) (Disjoint.union_right ?_ ?_)
      · exact ((hC_col_disj_A α₁ j₁ s₁).mono_right subset_union_right).mono_right (hObs_otherC α₁ α₂ j₂ s₂ hα)
      · exact (hVtor_pw hα).mono_left (hC_col_sub_Vtor α₁ j₁ s₁)
  have hC_col_disj_D : ∀ α j s β, Disjoint
      ((C_std α j s).disc.framing '' {p : StandardHandle | 1 - δ α j s ≤ ‖(p.1 : Euc2)‖})
      (Set.range (D_tf β).disc.framing) := fun α j s β =>
    ((hC_col_disj_A α j s).mono_right subset_union_right).mono_right (hObs_D α β)
  have hCD_in_core : ∀ α j s β (x u : ClosedD2),
      (D_tf β).disc.core x = (C_std α j s).disc.core u →
      ‖(u : Euc2)‖ < 1 - δ α j s ∧ (C_std α j s).disc.core u = (C_tf α j s).disc.core u := fun α j s β x u hEq => by
    have hlt : ‖(u : Euc2)‖ < 1 - δ α j s := by
      by_contra hge; push Not at hge
      exact Set.disjoint_left.mp (hC_col_disj_D α j s β)
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩
        ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hEq⟩
    exact ⟨hlt, hC_eq_in α j s (u, ⟨0, mem_closedBall_self zero_le_one⟩) hlt.le⟩
  have hCC_in_core : ∀ (c₁ c₂ : IdxC), c₁ ≠ c₂ → ∀ u₁ u₂ : ClosedD2,
      (C_std c₁.1 c₁.2.1 c₁.2.2).disc.core u₁ = (C_std c₂.1 c₂.2.1 c₂.2.2).disc.core u₂ →
      (C_std c₁.1 c₁.2.1 c₁.2.2).disc.core u₁ = (C_tf c₁.1 c₁.2.1 c₁.2.2).disc.core u₁ ∧
      (C_std c₂.1 c₂.2.1 c₂.2.2).disc.core u₂ = (C_tf c₂.1 c₂.2.1 c₂.2.2).disc.core u₂ := fun c₁ c₂ hne u₁ u₂ hEq => by
    have hlt₁ : ‖(u₁ : Euc2)‖ < 1 - δ c₁.1 c₁.2.1 c₁.2.2 := by
      by_contra hge; push Not at hge
      exact Set.disjoint_left.mp (hC_col_disj_otherC c₁ c₂ hne)
        ⟨(u₁, ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩
        ⟨(u₂, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm⟩
    have hlt₂ : ‖(u₂ : Euc2)‖ < 1 - δ c₂.1 c₂.2.1 c₂.2.2 := by
      by_contra hge; push Not at hge
      exact Set.disjoint_left.mp (hC_col_disj_otherC c₂ c₁ hne.symm)
        ⟨(u₂, ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩
        ⟨(u₁, ⟨0, mem_closedBall_self zero_le_one⟩), hEq⟩
    exact ⟨hC_eq_in c₁.1 c₁.2.1 c₁.2.2 (u₁, ⟨0, mem_closedBall_self zero_le_one⟩) hlt₁.le,
      hC_eq_in c₂.1 c₂.2.1 c₂.2.2 (u₂, ⟨0, mem_closedBall_self zero_le_one⟩) hlt₂.le⟩
  refine ⟨{
    V_tor := V_tor, U_tor := U_tor, C_std := C_std, D_tf := D_tf, δ := δ, Λ := Λ,
    W_big := W_big, inv_big := inv_big, r'_A := r'_A, r'_B := r'_B, ρ₀ := ρ₀,
    hVtor_open := hVtor_open, hVtor_sub := hVtor_VS, hVtor_pw := hVtor_pw,
    hVtor_disj_bS := fun α => (hVtor_Obs α).mono_right (subset_union_left.trans subset_union_left),
    hVtor_disj_D := fun α β => (hVtor_Obs α).mono_right (hObs_D α β),
    hVtor_disj_otherS := fun α α' hne => (hVtor_Obs α).mono_right (hObs_otherS α α' hne),
    hVtor_disj_otherC := fun α α' j' s' hne => Disjoint.mono_right (hC_rng α' j' s') (Disjoint.union_right
      ((hVtor_Obs α).mono_right (hObs_otherC α α' j' s' hne))
      (hVtor_pw hne)),
    hUtor_open := hUtor_open, hUtor_cl_sub := hUtor_cl_sub,
    hD_open := fun β => hCtf_V (Sum.inr β),
    hD_self_tr := fun β => hCtf_self_tr (Sum.inr β),
    hD_self_fin := fun β => hCtf_self_fin (Sum.inr β),
    hC_bounds := hC_bds, hC_col_eq := hC_col_eq,
    hC_open := fun α j s => (hC_open α j s).trans (union_subset_union (hCtf_V (Sum.inl ⟨α, j, s⟩)) sdiff_subset),
    hC_disj_S := hC_disj_S,
    hC_disj_otherS := fun α j s α' hne => Disjoint.mono_left (hC_rng α j s) (Disjoint.union_left
      (Disjoint.mono_left (hCtf_rng (Sum.inl ⟨α, j, s⟩)) (Disjoint.union_left (hVC_S α j s α')
        ((hS_pw hne).mono_left (hbC_sub_S α j s))))
      ((hVtor_Obs α).mono_right (hObs_otherS α α' hne))),
    hC_col_inj := hC_col_inj, hC_col_disj_in := hC_col_disj_in,
    hC_col_disj_Z := fun α j s => (hC_col_disj_A α j s).mono_right (subset_union_left.trans subset_union_left),
    hC_col_disj_D := hC_col_disj_D, hC_col_disj_otherC := hC_col_disj_otherC,
    hC_self_fin := fun α j s => by
      convert hCtf_self_fin (Sum.inl ⟨α, j, s⟩) using 1
      ext ⟨x, y⟩; exact and_congr_right fun hne => hC_dp_iff α j s x y hne,
    hC_self_in := fun α j s x y hne hEq => hC_dp_in α j s x y hne ((hC_dp_iff α j s x y hne).mp hEq),
    hC_pair_fin := fun c₁ c₂ hne => (hCtf_pair_fin (Sum.inl c₁) (Sum.inl c₂) (fun h => hne (Sum.inl.inj h))).subset
      fun ⟨u₁, u₂⟩ hEq => by obtain ⟨h1, h2⟩ := hCC_in_core c₁ c₂ hne u₁ u₂ hEq; exact h1.symm.trans (hEq.trans h2),
    hCD_tr := fun α j s β x u hEq => by
      have hEq' : (D_tf β).disc.core x = (C_std α j s).disc.core u :=
        ((D_tf β).disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm.trans
          (hEq.trans ((C_std α j s).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)))
      obtain ⟨hlt, _⟩ := hCD_in_core α j s β x u hEq'
      have hev : discCoreMap4D (C_std α j s).disc =ᶠ[𝓝 u.1] discCoreMap4D (C_tf α j s).disc := by
        refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt)) fun v hv => ?_
        have hv1 : v ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hv, (hC_bds α j s).1])
        let p : StandardHandle := (⟨v, hv1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        change (C_std α j s).disc.extMap (handleToEuc4 p) = (C_tf α j s).disc.extMap (handleToEuc4 p)
        rw [(C_std α j s).disc.extMap_eq p, (C_tf α j s).disc.extMap_eq p]
        exact hC_eq_in α j s p (mem_ball_zero_iff.mp hv).le
      exact isManifoldTransverseAt_congr_eventuallyEq Filter.EventuallyEq.rfl hev.symm
        (hCtf_pair_tr (Sum.inr β) (Sum.inl ⟨α, j, s⟩) Sum.inr_ne_inl x u) hEq,
    hCD_fin := fun α j s β => (hCtf_pair_fin (Sum.inr β) (Sum.inl ⟨α, j, s⟩) Sum.inr_ne_inl).subset
      fun ⟨x, u⟩ hEq => hEq.trans (hCD_in_core α j s β x u hEq).2,
    hNoTriple_CDC := fun c₁ c₂ β x u₁ u₂ hEq hne hEq₂ => by
      have h1 := (hCD_in_core c₁.1 c₁.2.1 c₁.2.2 β x u₁ hEq).2
      have h2 := (hCD_in_core c₂.1 c₂.2.1 c₂.2.2 β x u₂ hEq₂).2
      exact hCtf_noTr (Sum.inr β) (Sum.inl c₁) (Sum.inl c₂) x u₁ u₂
        (fun h => by cases h) (fun h => by cases h) (fun h => hne (by cases h; rfl)) (hEq.trans h1) (hEq₂.trans h2),
    hNoTriple_DDC := fun c β x₁ x₂ u hEq hne hEq₂ => by
      have h1 := (hCD_in_core c.1 c.2.1 c.2.2 β x₁ u hEq).2
      exact hCtf_noTr (Sum.inr β) (Sum.inl c) (Sum.inr β) x₁ u x₂
        (fun h => by cases h) (fun h => hne (by cases h; rfl)) (fun h => by cases h) (hEq.trans h1) (hEq.trans hEq₂.symm),
    hNoTriple_Dself := fun c β x y u hEq hne hEq₂ => by
      have h1 := (hCD_in_core c.1 c.2.1 c.2.2 β x u hEq).2
      exact hCtf_noTr (Sum.inr β) (Sum.inl c) (Sum.inr β) x u y
        (fun h => by cases h) (fun h => hne (by cases h; rfl)) (fun h => by cases h) (hEq.trans h1) hEq₂,
    hρ₀_bds := fun α => ⟨hρ₀0 α, hρ₀16 α⟩, hr'_bds := hr'_bds, hρ₀_col := hρ₀_col,
    hWbig := hWbig, hWbig_pw := hWbig_pw, hcov_th := hcov_th, hcov_ph := hcov_ph,
    hCA_col_W := hCA_col_W, hCB_col_W := hCB_col_W, hCA_in_av := hCA_in_av, hCB_in_av := hCB_in_av
  }⟩

end SetupHelpers

end Poincare4DModern.Core
