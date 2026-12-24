/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_05_AffineCleanChordOnPartnerCap4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02D_ActualSelectedCrossingCharts4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Path Alpha `V3B` Simultaneous Pairwise-Disjoint Clean-Chord 4D Tubular Charts (`SwAlphaBody_06`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_06_SimultaneousCleanChordTubes4D`)

Upgrades compiled `SwAlphaBody_05` (single-crossing straight 4D tube chart) to **ALL crossings
`p : S2BPuncIdx Sel` simultaneously** (including self-hits `x = y` and multiple crossings sharing
the same partner cap `y`), built strictly on ALREADY-COMPILED `.olean`s (`SwAlphaBody_05`,
`CdxAstraV3B_02D`):

1. **`swAlphaBody06_parallel_direction_avoiding_finite`**:
   For ANY finite set `F ⊂ Euc 2`, chooses one unit direction `d` (`‖d‖ = 1`) whose parallel lines
   through distinct points of `F` are pairwise disjoint (`∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∀ t, x + t • d ≠ y`).
2. **`swAlphaBody06_crossingPreimages_eq_union`** & **`swAlphaBody06_partner_injective`**:
   Identifies all crossing preimages on `G.C y` with `(Sel.P y) ∪ {partner preimages on y}` (finite!),
   and proves injectivity of `p ↦ Sel.partner p.1 p.2`.
3. **`swAlphaBody06_simultaneous_straightTubeCharts`**:
   Simultaneously produces for EVERY `p : S2BPuncIdx Sel` a global affine `Ψ_aff p : SmoothEucDiffeo 4`
   and open 4D tube `U_tube p := Metric.thickening (ε p) K_seg` around `[0, 1] × {0}³` where
   `Φ_tube p := (G.C (y p)).disc.extMap ∘ (Ψ_aff p).toEquiv` is `ContMDiffOn ∞`, `Bijective fderiv`,
   globally `Set.InjOn (Φ_tube p) (U_tube p)`, with:
   - **Global pairwise disjointness**: `Pairwise (Disjoint on fun p => Φ_tube p '' U_tube p)`,
   - **Global local finiteness**: `LocallyFinite (fun p => Φ_tube p '' U_tube p)`,
   - **Zero third-sheet intrusion**: every `(G.C i).disc.core q ∈ Φ_tube p '' U_tube p` lies either
     on the moving sheet `i = p.1` in `ball p.2.1.1 (r_src p)` or on the partner sheet `i = y p`
     within `r_ch p` of the straight chord `s ↦ (v₀ p).1 + (s * t_max p) • d (y p)`,
   - **Full `Zc (y p)` avoidance** across the ENTIRE 4D tube (all the way past the boundary tip `s = 1`!),
   - **Controlled ambient containment** inside any open cap room `W_cap (y p)`.
4. **`swAlphaBody06_interior_subtube_avoid_closed`**:
   Shrinks any 4D tube around `[0, 1 - δ_tip] × {0}³` (`0 < δ_tip < 1`) to avoid any closed `Zo`
   disjoint from `[0, 1) × {0}³`.
5. **`swAlphaBody06_actual_simultaneous_straightTubeCharts`**:
   Instantiates on the ACTUAL Stage-4 `(sep, G, Sel)` with automatic `HasControlDiameter r
   (extra05_r1WhitRadius η_fill)` on `range (G.C (y p)).disc.framing ∪ Φ_tube p '' U_tube p`,
   full `s2bZcore sep (y p)` avoidance on the entire 4D tube, full `s2bZopen Qv S1` (hence all
   Stage-1 bodies & `v6StepDKbB Qv`) avoidance on the interior sub-tube `[0, 1 - δ_tip]`, and
   exact boundary docking at `s = 1`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

/-! ## Section 1: Parallel Direction Avoiding All Pairwise Chords in a Finite Set -/

section ParallelDirection

/-- For any finite `F ⊂ Euc 2`, there exists a unit direction `d` (`‖d‖ = 1`) such that no line
`x + ℝ • d` through `x ∈ F` hits any distinct `y ∈ F`. -/
theorem swAlphaBody06_parallel_direction_avoiding_finite
    (F : Set (Euc 2)) (hF : F.Finite) :
    ∃ d : Euc 2, ‖d‖ = 1 ∧
      ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∀ t : ℝ, x + t • d ≠ y := by
  classical
  let B : Set (Euc 2) := (fun p : Euc 2 × Euc 2 => ‖p.2 - p.1‖⁻¹ • (p.2 - p.1)) '' (F ×ˢ F)
  have hB : B.Finite := (hF.prod hF).image _
  let uOf : ℝ → Euc 2 := fun θ => WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
  have huOf_inj : Set.InjOn uOf (Set.Ioo (0 : ℝ) 1) := by
    intro θ₁ h₁ θ₂ h₂ hEq
    have hsin : Real.sin θ₁ = Real.sin θ₂ := by
      simpa [uOf] using congrArg (fun w : Euc 2 => w 1) hEq
    have hpi := Real.pi_gt_three
    exact Real.strictMonoOn_sin.injOn
      ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
      ⟨by linarith [h₂.1], by linarith [h₂.2]⟩ hsin
  obtain ⟨d, ⟨θ, _, rfl⟩, hnotB⟩ :=
    (((Set.Ioo_infinite zero_lt_one).image huOf_inj).sdiff hB).nonempty
  have hd : ‖uOf θ‖ = 1 := by
    have hsq : ‖uOf θ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [uOf, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      exact Real.cos_sq_add_sin_sq θ
    nlinarith [norm_nonneg (uOf θ)]
  refine ⟨uOf θ, hd, fun x hx y hy hxy t hEq => ?_⟩
  have hsub : y - x = t • uOf θ := by rw [← hEq, add_sub_cancel_left]
  have ht_ne : t ≠ 0 := fun ht0 => hxy (by simpa [ht0] using hEq)
  rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
  · have hsub' : x - y = (-t) • uOf θ := by rw [← neg_sub, hsub, neg_smul]
    have hnorm : ‖x - y‖ = -t := by
      rw [hsub', norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ -t), hd, mul_one]
    apply hnotB
    refine ⟨(y, x), ⟨hy, hx⟩, ?_⟩
    change ‖x - y‖⁻¹ • (x - y) = uOf θ
    rw [hnorm, hsub', smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr ht_ne), one_smul]
  · have hnorm : ‖y - x‖ = t := by
      rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le, hd, mul_one]
    apply hnotB
    refine ⟨(x, y), ⟨hx, hy⟩, ?_⟩
    change ‖y - x‖⁻¹ • (y - x) = uOf θ
    rw [hnorm, hsub, smul_smul, inv_mul_cancel₀ ht_ne, one_smul]

end ParallelDirection

/-! ## Section 2: General Simultaneous Pairwise-Disjoint 4D Guiding-Chord Tube Charts -/

section SimultaneousTubes

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {Idx : Type} {Kobs : Set M} {b : Idx → FramedDiskBoundary M Kobs}
  {C₀ : ∀ x, SmoothCap4D (b x)} {orient : SmoothOrientation4D M}
  {Zo : Set M} {Zc : Idx → Set M}
  {G : Extra05EGenericCapFamily b C₀ orient Zo Zc}

private lemma swAlphaBody06_isClosed_guard {X : Type*} [TopologicalSpace X]
    (e : Prop) {s : Set X} (hs : IsClosed s) : IsClosed {x | e → x ∈ s} := by
  by_cases he : e
  · simpa [he] using hs
  · simp [he]

/-- All crossing preimages on `G.C y` coincide with `(Sel.P y) ∪ {partner preimages on y}`. -/
theorem swAlphaBody06_crossingPreimages_eq_union
    (Sel : Extra05EPunctureSelection G) (y : Idx) :
    {v : ClosedD2 | ∃ (w : Idx) (u : ClosedD2),
      (w, u) ≠ (y, v) ∧ (G.C y).disc.core v = (G.C w).disc.core u} =
      (Sel.P y : Set ClosedD2) ∪
        {v : ClosedD2 | ∃ (x : Idx) (u : Sel.P x), Sel.partner x u = (y, v)} := by
  classical
  ext v
  constructor
  · rintro ⟨w, u, hne, hHit⟩
    by_cases hv : v ∈ Sel.P y
    · exact Or.inl hv
    · have hu : u ∈ Sel.P w := by
        by_contra hnu
        by_cases hyw : y = w
        · subst hyw
          exact Sel.self_inj_off_P y v u hv hnu (fun huv => hne (by rw [huv])) hHit
        · exact Sel.pair_disj_off_P y w hyw v u hv hnu hHit
      let q : Sel.P w := ⟨u, hu⟩
      rcases Sel.partner_unique w q y v ((Sel.partner_hit w q).symm.trans hHit.symm) with h | h
      · exact (hne h.symm).elim
      · exact Or.inr ⟨w, q, h.symm⟩
  · rintro (hv | ⟨x, u, h⟩)
    · let q : Sel.P y := ⟨v, hv⟩
      exact ⟨(Sel.partner y q).1, (Sel.partner y q).2,
        (Sel.partner_ne y q).symm, Sel.partner_hit y q⟩
    · have hh := (Sel.partner_hit x u).symm
      rw [h] at hh
      exact ⟨x, u.1, fun he => Sel.partner_ne x u (he.trans h.symm), hh⟩

private lemma swAlphaBody06_puncIdx_ext {Sel : Extra05EPunctureSelection G}
    {p q : S2BPuncIdx Sel} (h1 : p.1 = q.1) (h2 : p.2.1 = q.2.1) : p = q := by
  rcases p with ⟨px, pu⟩; rcases q with ⟨qx, qu⟩
  dsimp only at h1 h2; subst h1
  exact congrArg (Sigma.mk px) (Subtype.ext h2)

/-- Distinct selected crossings have distinct partner pairs `(y, v₀)` (even on the same partner cap). -/
theorem swAlphaBody06_partner_injective (Sel : Extra05EPunctureSelection G) :
    Function.Injective (fun p : S2BPuncIdx Sel => Sel.partner p.1 p.2) := by
  rintro ⟨x, u⟩ ⟨z, w⟩ hEq
  dsimp only at hEq
  have hHit : (G.C (Sel.partner x u).1).disc.core (Sel.partner x u).2 = (G.C z).disc.core w.1 := by
    rw [hEq]; exact (Sel.partner_hit z w).symm
  rcases Sel.partner_unique x u z w.1 hHit with h | h
  · exact (swAlphaBody06_puncIdx_ext (congrArg Prod.fst h) (congrArg Prod.snd h)).symm
  · exfalso
    apply Sel.partner_not_P x u
    rw [← h]
    exact w.2

/-- **General Simultaneous Pairwise-Disjoint Clean-Chord 4D Tubular Charts**:
Simultaneously produces for EVERY selected crossing `p : S2BPuncIdx Sel` (including self-hits
`x = y` and multiple crossings sharing the same partner cap `y`) an open, `C^∞`, `Bijective fderiv`,
globally injective 4D tubular straightening chart `Φ_tube p` on `U_tube p := Metric.thickening (ε p) K_seg`
along a straight partner-cap chord from `(G.C p.1).disc.core p.2.1` to `(G.C (y p)).disc.core (boundaryS1ToD2 (w_att p))`,
with global pairwise disjointness, global local finiteness, zero third-sheet intrusion, full
`Zc (y p)` avoidance, and containment inside prescribed open cap rooms `W_cap (y p)`. -/
theorem swAlphaBody06_simultaneous_straightTubeCharts
    (Sel : Extra05EPunctureSelection G)
    (r_src r_ch : S2BPuncIdx Sel → ℝ)
    (hr_src : ∀ p, 0 < r_src p) (hr_ch : ∀ p, 0 < r_ch p)
    (W_cap : Idx → Set M) (hW_open : ∀ i, IsOpen (W_cap i))
    (hW_sub : ∀ i, Set.range (G.C i).disc.core ⊆ W_cap i)
    (hZc_cl : ∀ i, IsClosed (Zc i)) :
    let y : S2BPuncIdx Sel → Idx := fun p => (Sel.partner p.1 p.2).1
    let v₀ : S2BPuncIdx Sel → ClosedD2 := fun p => (Sel.partner p.1 p.2).2
    let K_seg : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
    ∃ (d : Idx → Euc 2) (t_max ε : S2BPuncIdx Sel → ℝ)
      (w_att : S2BPuncIdx Sel → BoundaryS1) (Ψ_aff : S2BPuncIdx Sel → SmoothEucDiffeo 4),
      (∀ i, ‖d i‖ = 1) ∧
      (∀ p, 0 < t_max p) ∧
      (∀ p, 0 < ε p) ∧
      (∀ p, (w_att p).1 = (v₀ p).1 + (t_max p) • d (y p)) ∧
      (∀ p (s : ℝ), (Ψ_aff p).toEquiv (WithLp.toLp 2 ![s, 0, 0, 0]) =
        euc2ProdToEuc4 ((v₀ p).1 + (s * t_max p) • d (y p), 0)) ∧
      let Φ_tube : S2BPuncIdx Sel → Euc4 → M := fun p => (G.C (y p)).disc.extMap ∘ (Ψ_aff p).toEquiv
      let U_tube : S2BPuncIdx Sel → Set Euc4 := fun p => Metric.thickening (ε p) K_seg
      (∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_tube p) (U_tube p)) ∧
      (∀ p, ∀ z ∈ U_tube p, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_tube p z) ∘ Φ_tube p) z)) ∧
      (∀ p, Set.InjOn (Φ_tube p) (U_tube p)) ∧
      Pairwise (Disjoint on fun p => Φ_tube p '' U_tube p) ∧
      LocallyFinite (fun p => Φ_tube p '' U_tube p) ∧
      (∀ p, Φ_tube p '' U_tube p ⊆ W_cap (y p)) ∧
      (∀ p, Disjoint (Φ_tube p '' U_tube p) (Zc (y p))) ∧
      (∀ p i (q : ClosedD2), (G.C i).disc.core q ∈ Φ_tube p '' U_tube p →
        (i = p.1 ∧ q.1 ∈ Metric.ball p.2.1.1 (r_src p)) ∨
        (i = y p ∧ ∃ s ∈ Set.Icc (0 : ℝ) 1, dist q.1 ((v₀ p).1 + (s * t_max p) • d (y p)) < r_ch p)) ∧
      (∀ p, Φ_tube p (WithLp.toLp 2 ![0, 0, 0, 0]) = (G.C p.1).disc.core p.2.1) ∧
      (∀ p, Φ_tube p (WithLp.toLp 2 ![1, 0, 0, 0]) =
        (G.C (y p)).disc.core (boundaryS1ToD2 (w_att p))) ∧
      (∀ p (s : ℝ), 0 ≤ s → s < 1 → Φ_tube p (WithLp.toLp 2 ![s, 0, 0, 0]) ∉ Zo) := by
  classical
  intro y v₀ K_seg
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  -- Step 1: Choose one clean parallel direction `d i` per cap avoiding all pairwise crossing chords.
  let F (i : Idx) : Set ClosedD2 :=
    (Sel.P i : Set ClosedD2) ∪ {v : ClosedD2 | ∃ (x : Idx) (u : Sel.P x), Sel.partner x u = (i, v)}
  have hF_fin (i : Idx) : (F i).Finite := (Sel.P i).finite_toSet.union (Sel.partner_set_fin i)
  choose d hd hline using fun i =>
    swAlphaBody06_parallel_direction_avoiding_finite (Subtype.val '' F i) ((hF_fin i).image Subtype.val)
  have hline_pt : ∀ (i : Idx) (v w : ClosedD2), v ∈ F i → w ∈ F i → v ≠ w →
      ∀ t : ℝ, v.1 + t • d i ≠ w.1 := fun i v w hv hw hne t =>
    hline i v.1 ⟨v, hv, rfl⟩ w.1 ⟨w, hw, rfl⟩ (fun he => hne (Subtype.ext he)) t
  -- Step 2: Explicit boundary exit time `t_max p` and straight chord on each partner cap.
  have hv₀_lt (p : S2BPuncIdx Sel) : ‖(v₀ p).1‖ < 1 :=
    (Sel.partner_lt_rcol p.1 p.2).trans (G.hr_col (y p)).2
  let t_max (p : S2BPuncIdx Sel) : ℝ :=
    -⟪(v₀ p).1, d (y p)⟫ + Real.sqrt (⟪(v₀ p).1, d (y p)⟫ ^ 2 + (1 - ‖(v₀ p).1‖ ^ 2))
  have hchord_props (p : S2BPuncIdx Sel) :=
    swAlphaBody05_chord_hit_boundary (hv₀_lt p) (hd (y p))
  have ht0 (p : S2BPuncIdx Sel) : 0 < t_max p := (hchord_props p).1
  have hEnd (p : S2BPuncIdx Sel) : ‖(v₀ p).1 + (t_max p) • d (y p)‖ = 1 := (hchord_props p).2.1
  have hIn (p : S2BPuncIdx Sel) : ∀ s : ℝ, 0 ≤ s → s < 1 → ‖(v₀ p).1 + (s * t_max p) • d (y p)‖ < 1 :=
    (hchord_props p).2.2.1
  have hchord_le1 (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ‖(v₀ p).1 + (s * t_max p) • d (y p)‖ ≤ 1 := by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · rw [one_mul]; exact (hEnd p).le
    · exact (hIn p s hs.1 hlt).le
  let chordPt (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : ClosedD2 :=
    ⟨(v₀ p).1 + (s * t_max p) • d (y p), mem_closedBall_zero_iff.mpr (hchord_le1 p s hs)⟩
  let w_att (p : S2BPuncIdx Sel) : BoundaryS1 :=
    ⟨(v₀ p).1 + (t_max p) • d (y p), mem_sphere_zero_iff_norm.mpr (hEnd p)⟩
  let Ψ_aff (p : S2BPuncIdx Sel) : SmoothEucDiffeo 4 :=
    swAlphaBody05_affineStrip4D (v₀ p).1 (d (y p)) (hd (y p)) (ht0 p)
  let Φ_tube (p : S2BPuncIdx Sel) : Euc4 → M := (G.C (y p)).disc.extMap ∘ (Ψ_aff p).toEquiv
  have haxis_core (p : S2BPuncIdx Sel) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      Φ_tube p (WithLp.toLp 2 ![s, 0, 0, 0]) = (G.C (y p)).disc.core (chordPt p s hs) := by
    change (G.C (y p)).disc.extMap ((Ψ_aff p).toEquiv (WithLp.toLp 2 ![s, 0, 0, 0])) = _
    rw [swAlphaBody05_affineStrip4D_axis (v₀ p).1 (d (y p)) (hd (y p)) (ht0 p) s]
    exact (G.C (y p)).disc.extMap_eq (chordPt p s hs, ⟨0, mem_closedBall_self zero_le_one⟩)
  -- Step 3: Cleanliness of positive-time chord points against ALL other cap cores.
  have hClean (p : S2BPuncIdx Sel) (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
      (i : Idx) (q : ClosedD2) (hne : (i, q) ≠ (y p, chordPt p s ⟨hs0.le, hs1⟩)) :
      (G.C (y p)).disc.core (chordPt p s ⟨hs0.le, hs1⟩) ≠ (G.C i).disc.core q := by
    intro hHit
    have hmemF : chordPt p s ⟨hs0.le, hs1⟩ ∈ F (y p) := by
      dsimp only [F]
      rw [← swAlphaBody06_crossingPreimages_eq_union Sel (y p)]
      exact ⟨i, q, hne, hHit⟩
    have hne_v₀ : v₀ p ≠ chordPt p s ⟨hs0.le, hs1⟩ := by
      intro he
      have h0 : (s * t_max p) • d (y p) = 0 := by
        have hval : (v₀ p).1 = (v₀ p).1 + (s * t_max p) • d (y p) := congrArg Subtype.val he
        exact add_left_cancel (hval.symm.trans (add_zero (v₀ p).1).symm)
      have hn := congrArg norm h0
      rw [norm_smul, norm_zero, Real.norm_of_nonneg (mul_nonneg hs0.le (ht0 p).le),
        hd (y p), mul_one] at hn
      exact (mul_pos hs0 (ht0 p)).ne' hn
    exact hline_pt (y p) (v₀ p) (chordPt p s ⟨hs0.le, hs1⟩)
      (Or.inr ⟨p.1, p.2, rfl⟩) hmemF hne_v₀ (s * t_max p) rfl
  -- Step 4: Compactness, pairwise disjointness, and local finiteness of chord images `K_chord p`.
  have hK_eq_img : K_seg = (fun s : ℝ => (WithLp.toLp 2 ![s, 0, 0, 0] : Euc4)) '' Set.Icc 0 1 := by
    ext z; constructor
    · rintro ⟨hs, h1', h2', h3'⟩
      refine ⟨z 0, hs, ?_⟩
      ext i; fin_cases i <;> simp [h1', h2', h3']
    · rintro ⟨s, hs, rfl⟩; exact ⟨hs, rfl, rfl, rfl⟩
  have hseg_cont : Continuous (fun s : ℝ => (WithLp.toLp 2 ![s, 0, 0, 0] : Euc4)) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i; exact continuous_id; all_goals exact continuous_const)
  have hK_cpt : IsCompact K_seg := by rw [hK_eq_img]; exact isCompact_Icc.image hseg_cont
  have hΦ_cont (p : S2BPuncIdx Sel) : Continuous (Φ_tube p) :=
    (G.C (y p)).disc.contMDiff_extMap.continuous.comp (Ψ_aff p).contDiff_toFun.continuous
  let K_chord (p : S2BPuncIdx Sel) : Set M := Φ_tube p '' K_seg
  have hK_chord_cpt (p : S2BPuncIdx Sel) : IsCompact (K_chord p) := hK_cpt.image (hΦ_cont p)
  have hK_chord_ne (p : S2BPuncIdx Sel) : (K_chord p).Nonempty :=
    ⟨Φ_tube p (WithLp.toLp 2 ![0, 0, 0, 0]),
      ⟨WithLp.toLp 2 ![0, 0, 0, 0], ⟨⟨le_rfl, zero_le_one⟩, rfl, rfl, rfl⟩, rfl⟩⟩
  have hK_chord_sub_core (p : S2BPuncIdx Sel) : K_chord p ⊆ Set.range (G.C (y p)).disc.core := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hK_eq_img] at hz
    rcases hz with ⟨s, hs, rfl⟩
    exact ⟨chordPt p s hs, (haxis_core p s hs).symm⟩
  have hK_chord_pw : Pairwise (Disjoint on K_chord) := by
    intro p q hpq
    change Disjoint (K_chord p) (K_chord q)
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    rw [hK_eq_img] at hz₁ hz₂
    rcases hz₁ with ⟨s₁, hs₁, rfl⟩
    rcases hz₂ with ⟨s₂, hs₂, rfl⟩
    rw [haxis_core p s₁ hs₁, haxis_core q s₂ hs₂] at hEq
    -- Note: `hEq : (G.C (y q)).disc.core (chordPt q s₂ hs₂) = (G.C (y p)).disc.core (chordPt p s₁ hs₁)`.
    have hsame_chord : (y q, chordPt q s₂ hs₂) = (y p, chordPt p s₁ hs₁) → False := by
      intro hpair
      have hy_eq : y q = y p := (Prod.mk.inj hpair).1
      have hval : (v₀ q).1 + (s₂ * t_max q) • d (y q) = (v₀ p).1 + (s₁ * t_max p) • d (y p) :=
        congrArg (fun r => r.2.1) hpair
      rw [hy_eq] at hval
      have hv_eq : (v₀ q).1 + (s₂ * t_max q - s₁ * t_max p) • d (y p) = (v₀ p).1 := by
        rw [sub_smul, ← add_sub_assoc, hval, add_sub_cancel_right]
      have hne_v : v₀ q ≠ v₀ p := fun hv => hpq (swAlphaBody06_partner_injective Sel
        (Prod.ext hy_eq hv)).symm
      have hvq_mem : v₀ q ∈ F (y p) := Or.inr ⟨q.1, q.2, Prod.ext hy_eq rfl⟩
      exact hline_pt (y p) (v₀ q) (v₀ p) hvq_mem (Or.inr ⟨p.1, p.2, rfl⟩) hne_v
        (s₂ * t_max q - s₁ * t_max p) hv_eq
    rcases eq_or_lt_of_le hs₁.1 with rfl | hs₁_pos
    · rcases eq_or_lt_of_le hs₂.1 with rfl | hs₂_pos
      · have h0p : chordPt p 0 hs₁ = v₀ p := Subtype.ext (by simp [chordPt])
        have h0q : chordPt q 0 hs₂ = v₀ q := Subtype.ext (by simp [chordPt])
        rw [h0p, h0q] at hEq
        have hHit : (G.C (y p)).disc.core (v₀ p) = (G.C q.1).disc.core q.2.1 :=
          hEq.symm.trans (Sel.partner_hit q.1 q.2).symm
        rcases Sel.partner_unique p.1 p.2 q.1 q.2.1 hHit with h | h
        · exact hpq (swAlphaBody06_puncIdx_ext (congrArg Prod.fst h) (congrArg Prod.snd h)).symm
        · apply Sel.partner_not_P p.1 p.2
          rw [← h]
          exact q.2.2
      · have hpair : (y p, chordPt p 0 hs₁) = (y q, chordPt q s₂ hs₂) := by
          by_contra hne
          exact hClean q s₂ hs₂_pos hs₂.2 (y p) (chordPt p 0 hs₁) hne hEq
        exact hsame_chord hpair.symm
    · have hpair : (y q, chordPt q s₂ hs₂) = (y p, chordPt p s₁ hs₁) := by
        by_contra hne
        exact hClean p s₁ hs₁_pos hs₁.2 (y q) (chordPt q s₂ hs₂) hne hEq.symm
      exact hsame_chord hpair
  -- Helper: any locally finite family indexed by `Idx` pulls back along `y : S2BPuncIdx Sel → Idx`.
  have hLF_pullback : ∀ (S : Idx → Set M), LocallyFinite S →
      LocallyFinite (fun p : S2BPuncIdx Sel => S (y p)) := by
    intro S hS z
    obtain ⟨N, hNz, hNfin⟩ := hS z
    refine ⟨N, hNz, ?_⟩
    have hImg_sub : (fun p : S2BPuncIdx Sel => Sel.partner p.1 p.2) ''
        {p : S2BPuncIdx Sel | (S (y p) ∩ N).Nonempty} ⊆
        ⋃ i ∈ {i : Idx | (S i ∩ N).Nonempty},
          ({i} : Set Idx) ×ˢ {v : ClosedD2 | ∃ (x : Idx) (u : Sel.P x), Sel.partner x u = (i, v)} := by
      rintro _ ⟨p, hp, rfl⟩
      exact mem_biUnion hp ⟨rfl, ⟨p.1, p.2, rfl⟩⟩
    have hUnion_fin : (⋃ i ∈ {i : Idx | (S i ∩ N).Nonempty},
        ({i} : Set Idx) ×ˢ {v : ClosedD2 | ∃ (x : Idx) (u : Sel.P x), Sel.partner x u = (i, v)}).Finite :=
      hNfin.biUnion fun i _ => (Set.finite_singleton i).prod (Sel.partner_set_fin i)
    exact (hUnion_fin.subset hImg_sub).of_finite_image (swAlphaBody06_partner_injective Sel).injOn
  have hK_chord_lf : LocallyFinite K_chord :=
    (hLF_pullback (fun i => Set.range (G.C i).disc.framing) G.lf).subset fun p =>
      (hK_chord_sub_core p).trans (G.C (y p)).disc.range_core_subset
  -- Step 5: Pairwise-disjoint, locally finite, third-sheet-free open rooms `V_room p ⊇ K_chord p`.
  obtain ⟨V_sep, hVsep_open, hVsep_sub, hVsep_pw⟩ :=
    r2b_voronoi_open_sep K_chord hK_chord_cpt hK_chord_ne hK_chord_pw hK_chord_lf
  obtain ⟨V_lf, hVlf_open, hVlf_sub, hVlf_lf⟩ :=
    exists_locallyFinite_open_expansion _ G.lf
  let far (p : S2BPuncIdx Sel) (i : Idx) : Set ClosedD2 :=
    {q : ClosedD2 |
      (i = p.1 → r_src p ≤ dist q.1 p.2.1.1) ∧
      (i = y p → ∀ s ∈ Set.Icc (0 : ℝ) 1, r_ch p ≤ dist q.1 ((v₀ p).1 + (s * t_max p) • d (y p)))}
  let obs (p : S2BPuncIdx Sel) : Set M := ⋃ i : Idx, (G.C i).disc.core '' far p i
  have hobs_cl (p : S2BPuncIdx Sel) : IsClosed (obs p) := by
    have hch_cl : IsClosed {q : ClosedD2 |
        ∀ s ∈ Set.Icc (0 : ℝ) 1, r_ch p ≤ dist q.1 ((v₀ p).1 + (s * t_max p) • d (y p))} := by
      have hEq_set : {q : ClosedD2 |
          ∀ s ∈ Set.Icc (0 : ℝ) 1, r_ch p ≤ dist q.1 ((v₀ p).1 + (s * t_max p) • d (y p))} =
          ⋂ s ∈ Set.Icc (0 : ℝ) 1,
            {q : ClosedD2 | r_ch p ≤ dist q.1 ((v₀ p).1 + (s * t_max p) • d (y p))} := by
        ext q; simp
      rw [hEq_set]
      exact isClosed_biInter fun s _ =>
        isClosed_le continuous_const (continuous_subtype_val.dist continuous_const)
    have hfar_cl (i : Idx) : IsClosed (far p i) :=
      (swAlphaBody06_isClosed_guard (i = p.1)
        (isClosed_le continuous_const (continuous_subtype_val.dist continuous_const))).inter
      (swAlphaBody06_isClosed_guard (i = y p) hch_cl)
    exact (G.lf.subset fun i => (image_subset_range _ _).trans (G.C i).disc.range_core_subset).isClosed_iUnion
      fun i => ((hfar_cl i).isCompact.image (G.C i).disc.core.continuous).isClosed
  have hK_disj_obs (p : S2BPuncIdx Sel) : Disjoint (K_chord p) (obs p) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hmem
    rw [hK_eq_img] at hz
    rcases hz with ⟨s, hs, rfl⟩
    rw [haxis_core p s hs] at hmem
    obtain ⟨i, q, hq, hEq⟩ := mem_iUnion.mp hmem
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · have h0 : chordPt p 0 hs = v₀ p := Subtype.ext (by simp [chordPt])
      rw [h0] at hEq
      rcases Sel.partner_unique p.1 p.2 i q hEq.symm with h | h
      · have hq1 : q.1 = p.2.1.1 := congrArg (fun r => r.2.1) h
        have hle := hq.1 (congrArg Prod.fst h)
        rw [hq1, dist_self] at hle
        exact (not_le_of_gt (hr_src p)) hle
      · have hq1 : q.1 = (v₀ p).1 := congrArg (fun r => r.2.1) h
        have hle := hq.2 (congrArg Prod.fst h) 0 ⟨le_rfl, zero_le_one⟩
        rw [hq1, zero_mul, zero_smul, add_zero, dist_self] at hle
        exact (not_le_of_gt (hr_ch p)) hle
    · have hpair : (i, q) = (y p, chordPt p s hs) := by
        by_contra hne
        exact hClean p s hs_pos hs.2 i q hne hEq.symm
      have hq1 : q.1 = (v₀ p).1 + (s * t_max p) • d (y p) := congrArg (fun r => r.2.1) hpair
      have hle := hq.2 (congrArg Prod.fst hpair) s hs
      rw [hq1, dist_self] at hle
      exact (not_le_of_gt (hr_ch p)) hle
  let V_room (p : S2BPuncIdx Sel) : Set M :=
    V_sep p ∩ V_lf (y p) ∩ W_cap (y p) ∩ (Zc (y p))ᶜ ∩ (obs p)ᶜ
  have hVroom_open (p : S2BPuncIdx Sel) : IsOpen (V_room p) :=
    ((((hVsep_open p).inter (hVlf_open (y p))).inter (hW_open (y p))).inter
      (hZc_cl (y p)).isOpen_compl).inter (hobs_cl p).isOpen_compl
  have hK_sub_Vroom (p : S2BPuncIdx Sel) : K_chord p ⊆ V_room p := by
    intro m hm
    refine ⟨⟨⟨⟨hVsep_sub p hm,
      hVlf_sub (y p) ((G.C (y p)).disc.range_core_subset (hK_chord_sub_core p hm))⟩,
      hW_sub (y p) (hK_chord_sub_core p hm)⟩,
      Set.disjoint_left.mp (G.core_disj (y p)) (hK_chord_sub_core p hm)⟩,
      Set.disjoint_left.mp (hK_disj_obs p) hm⟩
  -- Step 6: Invoke `r2b_injOn_open_nhds_of_compact` on `UF p ∩ Φ_tube p ⁻¹' V_room p` for every `p`.
  have hTube_one (p : S2BPuncIdx Sel) :
      ∃ ε : ℝ, 0 < ε ∧
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_tube p) (Metric.thickening ε K_seg) ∧
        (∀ z ∈ Metric.thickening ε K_seg,
          Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_tube p z) ∘ Φ_tube p) z)) ∧
        Set.InjOn (Φ_tube p) (Metric.thickening ε K_seg) ∧
        Φ_tube p '' Metric.thickening ε K_seg ⊆ V_room p := by
    obtain ⟨U_bij, hUbij_open, hUbij_sub, hUbij⟩ := (G.C (y p)).exists_open_bij_nhds
    let UF : Set Euc4 := ((Ψ_aff p).toEquiv ⁻¹' U_bij) ∩ (Φ_tube p ⁻¹' V_room p)
    have hUF_open : IsOpen UF :=
      (hUbij_open.preimage (Ψ_aff p).contDiff_toFun.continuous).inter
        ((hVroom_open p).preimage (hΦ_cont p))
    have hK_sub : K_seg ⊆ UF := fun z hz => by
      refine ⟨?_, hK_sub_Vroom p ⟨z, hz, rfl⟩⟩
      rw [hK_eq_img] at hz
      rcases hz with ⟨s, hs, rfl⟩
      change (Ψ_aff p).toEquiv (WithLp.toLp 2 ![s, 0, 0, 0]) ∈ U_bij
      rw [swAlphaBody05_affineStrip4D_axis (v₀ p).1 (d (y p)) (hd (y p)) (ht0 p) s]
      exact hUbij_sub ⟨(chordPt p s hs, ⟨0, mem_closedBall_self zero_le_one⟩), trivial, rfl⟩
    have hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_tube p) UF :=
      ((G.C (y p)).disc.contMDiff_extMap.contMDiffOn (s := Set.univ)).comp
        (Ψ_aff p).contDiff_toFun.contMDiff.contMDiffOn (fun _ _ => Set.mem_univ _)
    have hΦ_bij : ∀ z ∈ UF,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_tube p z) ∘ Φ_tube p) z) := by
      intro z hz
      let c := chartAt Euc4 (Φ_tube p z)
      have hD1 : DifferentiableAt ℝ (c ∘ (G.C (y p)).disc.extMap) ((Ψ_aff p).toEquiv z) :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (c.open_source.mem_nhds (mem_chart_source Euc4 _))).comp ((Ψ_aff p).toEquiv z)
            ((G.C (y p)).disc.contMDiff_extMap.contMDiffAt))).differentiableAt (by simp)
      have hD2 : DifferentiableAt ℝ (Ψ_aff p).toEquiv z :=
        ((Ψ_aff p).contDiff_toFun.differentiable (by simp)) z
      change Function.Bijective (fderiv ℝ ((c ∘ (G.C (y p)).disc.extMap) ∘ (Ψ_aff p).toEquiv) z)
      rw [fderiv_comp z hD1 hD2]
      exact (hUbij ((Ψ_aff p).toEquiv z) hz.1).comp ((Ψ_aff p).bijective_fderiv z)
    have hΦ_inj_K : Set.InjOn (Φ_tube p) K_seg := by
      intro z₁ hz₁ z₂ hz₂ hEq
      rw [hK_eq_img] at hz₁ hz₂
      rcases hz₁ with ⟨s₁, hs₁, rfl⟩
      rcases hz₂ with ⟨s₂, hs₂, rfl⟩
      by_contra hne_z
      have hne_s : s₁ ≠ s₂ := fun hs => hne_z (by rw [hs])
      have hne_pt : (v₀ p).1 + (s₁ * t_max p) • d (y p) ≠ (v₀ p).1 + (s₂ * t_max p) • d (y p) := by
        intro hp
        have h0 : ((s₁ - s₂) * t_max p) • d (y p) = 0 := by
          have h1 : (s₁ * t_max p) • d (y p) = (s₂ * t_max p) • d (y p) := add_left_cancel hp
          calc ((s₁ - s₂) * t_max p) • d (y p)
              = (s₁ * t_max p) • d (y p) - (s₂ * t_max p) • d (y p) := by rw [sub_mul, sub_smul]
            _ = 0 := sub_eq_zero.mpr h1
        have hn := congrArg norm h0
        rw [norm_smul, norm_zero, Real.norm_eq_abs, hd (y p), mul_one, abs_eq_zero] at hn
        exact hne_s (sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_right (ht0 p).ne'))
      rw [haxis_core p s₁ hs₁, haxis_core p s₂ hs₂] at hEq
      rcases eq_or_lt_of_le hs₁.1 with rfl | hs₁_pos
      · have hs₂_pos : 0 < s₂ := lt_of_le_of_ne hs₂.1 hne_s
        exact hClean p s₂ hs₂_pos hs₂.2 (y p) (chordPt p 0 hs₁)
          (fun hp => hne_pt (congrArg (fun r => r.2.1) hp)) hEq.symm
      · exact hClean p s₁ hs₁_pos hs₁.2 (y p) (chordPt p s₂ hs₂)
          (fun hp => hne_pt (congrArg (fun r => r.2.1) hp).symm) hEq
    obtain ⟨ε, hε0, hε_sub, hε_inj⟩ :=
      r2b_injOn_open_nhds_of_compact hUF_open hK_cpt hK_sub hΦ_cd hΦ_bij hΦ_inj_K
    refine ⟨ε, hε0, hΦ_cd.mono hε_sub, fun z hz => hΦ_bij z (hε_sub hz), hε_inj, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hε_sub hz).2
  choose ε hε0 hε_cd hε_bij hε_inj hε_room using hTube_one
  refine ⟨d, t_max, ε, w_att, Ψ_aff, hd, ht0, hε0, fun _ => rfl,
    fun p => swAlphaBody05_affineStrip4D_axis (v₀ p).1 (d (y p)) (hd (y p)) (ht0 p),
    hε_cd, hε_bij, hε_inj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun p q hpq => (hVsep_pw hpq).mono
      ((hε_room p).trans fun _ hm => hm.1.1.1.1) ((hε_room q).trans fun _ hm => hm.1.1.1.1)
  · exact (hLF_pullback V_lf hVlf_lf).subset fun p =>
      (hε_room p).trans fun _ hm => hm.1.1.1.2
  · exact fun p => (hε_room p).trans fun _ hm => hm.1.1.2
  · exact fun p => Set.disjoint_left.mpr fun _ hm => ((hε_room p hm).1.2)
  · intro p i q hmem
    have hnotObs : (G.C i).disc.core q ∉ obs p := (hε_room p hmem).2
    by_contra hnone
    apply hnotObs
    refine mem_iUnion.mpr ⟨i, q, ⟨fun hi => le_of_not_gt fun hlt => hnone (Or.inl ⟨hi, hlt⟩),
      fun hy s hs => le_of_not_gt fun hlt => hnone (Or.inr ⟨hy, s, hs, hlt⟩)⟩, rfl⟩
  · intro p
    change Φ_tube p (WithLp.toLp 2 ![0, 0, 0, 0]) = _
    rw [haxis_core p 0 ⟨le_rfl, zero_le_one⟩]
    have h0 : chordPt p 0 ⟨le_rfl, zero_le_one⟩ = v₀ p := Subtype.ext (by simp [chordPt])
    rw [h0]; exact (Sel.partner_hit p.1 p.2).symm
  · intro p
    change Φ_tube p (WithLp.toLp 2 ![1, 0, 0, 0]) = _
    rw [haxis_core p 1 ⟨zero_le_one, le_rfl⟩]
    congr 1; exact Subtype.ext (by simp [chordPt, w_att, boundaryS1ToD2])
  · intro p s hs0 hs1
    change Φ_tube p (WithLp.toLp 2 ![s, 0, 0, 0]) ∉ Zo
    rw [haxis_core p s ⟨hs0, hs1.le⟩]
    exact G.open_disj (y p) _ (mem_ball_zero_iff.mpr (hIn p s hs0 hs1))

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Shrinks a 4D tube `Φ_tube` on `Metric.thickening ε K_seg` around any truncated interior segment
`[0, 1 - δ_tip] × {0}³` (`0 < δ_tip < 1`) to avoid any closed obstacle `Zo` missed by `[0, 1) × {0}³`. -/
theorem swAlphaBody06_interior_subtube_avoid_closed
    {Φ_tube : Euc4 → M} {ε δ_tip : ℝ}
    (hε0 : 0 < ε) (hδ0 : 0 < δ_tip) (_hδ1 : δ_tip < 1)
    (hcont : ContinuousOn Φ_tube (Metric.thickening ε
      {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}))
    {Z : Set M} (hZ : IsClosed Z)
    (hAxis : ∀ s : ℝ, 0 ≤ s → s < 1 → Φ_tube (WithLp.toLp 2 ![s, 0, 0, 0]) ∉ Z) :
    let K_seg : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
    let K_int : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) (1 - δ_tip) ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
    ∃ ε_int : ℝ, 0 < ε_int ∧ ε_int ≤ ε ∧
      Metric.thickening ε_int K_int ⊆ Metric.thickening ε K_seg ∧
      Disjoint (Φ_tube '' Metric.thickening ε_int K_int) Z := by
  intro K_seg K_int
  have hKint_eq : K_int = (fun s : ℝ => (WithLp.toLp 2 ![s, 0, 0, 0] : Euc4)) '' Set.Icc 0 (1 - δ_tip) := by
    ext z; constructor
    · rintro ⟨hs, h1', h2', h3'⟩
      refine ⟨z 0, hs, ?_⟩
      ext i; fin_cases i <;> simp [h1', h2', h3']
    · rintro ⟨s, hs, rfl⟩; exact ⟨hs, rfl, rfl, rfl⟩
  have hseg_cont : Continuous (fun s : ℝ => (WithLp.toLp 2 ![s, 0, 0, 0] : Euc4)) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i; exact continuous_id; all_goals exact continuous_const)
  have hKint_cpt : IsCompact K_int := by rw [hKint_eq]; exact isCompact_Icc.image hseg_cont
  let U_open : Set Euc4 := Metric.thickening ε K_seg ∩ Φ_tube ⁻¹' Zᶜ
  have hU_open : IsOpen U_open :=
    hcont.isOpen_inter_preimage Metric.isOpen_thickening hZ.isOpen_compl
  have hKint_sub : K_int ⊆ U_open := fun z hz => by
    have hzSeg : z ∈ K_seg := ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, hz.2⟩
    refine ⟨Metric.self_subset_thickening hε0 K_seg hzSeg, ?_⟩
    rw [hKint_eq] at hz
    rcases hz with ⟨s, hs, rfl⟩
    exact hAxis s hs.1 (by linarith [hs.2])
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hKint_cpt.exists_thickening_subset_open hU_open hKint_sub
  let ε_int : ℝ := min δ ε
  have hεint_pos : 0 < ε_int := lt_min hδ_pos hε0
  have hthick_sub : Metric.thickening ε_int K_int ⊆ U_open :=
    (Metric.thickening_mono (min_le_left δ ε) K_int).trans hδ_sub
  exact ⟨ε_int, hεint_pos, min_le_right δ ε, hthick_sub.trans inter_subset_left,
    Set.disjoint_left.mpr (by rintro _ ⟨z, hz, rfl⟩; exact (hthick_sub hz).2)⟩

end SimultaneousTubes

/-! ## Section 3: Actual Stage-4 Simultaneous Clean-Chord 4D Tube Family with Control Diameter -/

section ActualStage4SimultaneousTubes

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

/-- **Actual Stage-4 Simultaneous Pairwise-Disjoint Clean-Chord 4D Tubular Charts**:
Specializes `swAlphaBody06_simultaneous_straightTubeCharts` + `swAlphaBody06_interior_subtube_avoid_closed`
onto the ACTUAL Stage-4 `(sep, G, Sel)` with:
- Automatic `HasControlDiameter r (extra05_r1WhitRadius η_fill)` on `range (G.C (y p)).disc.framing ∪ Φ_tube p '' U_tube p`,
- Global pairwise disjointness & local finiteness of all 4D tubes,
- Zero third-sheet intrusion across every 4D tube,
- Full `s2bZcore sep (y p)` avoidance across the ENTIRE 4D tube (all the way past `s = 1`),
- Full `s2bZopen Qv S1` (hence all Stage-1 thickenings AND `v6StepDKbB Qv`) avoidance on the
  interior sub-tube `Metric.thickening (ε_int p) (K_int δ_tip)` for ANY prescribed `0 < δ_tip < 1`! -/
theorem swAlphaBody06_actual_simultaneous_straightTubeCharts
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (r_src r_ch : S2BPuncIdx Sel → ℝ)
    (hr_src : ∀ p, 0 < r_src p) (hr_ch : ∀ p, 0 < r_ch p)
    {δ_tip : ℝ} (hδ0 : 0 < δ_tip) (hδ1 : δ_tip < 1) :
    let y := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).1
    let v₀ := fun p : S2BPuncIdx Sel => (Sel.partner p.1 p.2).2
    let K_seg : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
    let K_int : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) (1 - δ_tip) ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
    ∃ (d : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → Euc 2)
      (t_max ε ε_int : S2BPuncIdx Sel → ℝ)
      (w_att : S2BPuncIdx Sel → BoundaryS1) (Ψ_aff : S2BPuncIdx Sel → SmoothEucDiffeo 4),
      (∀ i, ‖d i‖ = 1) ∧
      (∀ p, 0 < t_max p) ∧
      (∀ p, 0 < ε p) ∧
      (∀ p, 0 < ε_int p ∧ ε_int p ≤ ε p) ∧
      (∀ p, (w_att p).1 = (v₀ p).1 + (t_max p) • d (y p)) ∧
      (∀ p (s : ℝ), (Ψ_aff p).toEquiv (WithLp.toLp 2 ![s, 0, 0, 0]) =
        euc2ProdToEuc4 ((v₀ p).1 + (s * t_max p) • d (y p), 0)) ∧
      let Φ_tube : S2BPuncIdx Sel → Euc4 → M := fun p => (G.C (y p)).disc.extMap ∘ (Ψ_aff p).toEquiv
      let U_tube : S2BPuncIdx Sel → Set Euc4 := fun p => Metric.thickening (ε p) K_seg
      (∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_tube p) (U_tube p)) ∧
      (∀ p, ∀ z ∈ U_tube p, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_tube p z) ∘ Φ_tube p) z)) ∧
      (∀ p, Set.InjOn (Φ_tube p) (U_tube p)) ∧
      Pairwise (Disjoint on fun p => Φ_tube p '' U_tube p) ∧
      LocallyFinite (fun p => Φ_tube p '' U_tube p) ∧
      (∀ p, HasControlDiameter r (extra05_r1WhitRadius η_fill)
        (Set.range (G.C (y p)).disc.framing ∪ Φ_tube p '' U_tube p)) ∧
      (∀ p, Disjoint (Φ_tube p '' U_tube p) (s2bZcore sep (y p))) ∧
      (∀ p, Metric.thickening (ε_int p) K_int ⊆ U_tube p ∧
        Disjoint (Φ_tube p '' Metric.thickening (ε_int p) K_int) (s2bZopen Qv S1)) ∧
      (∀ p i (q : ClosedD2), (G.C i).disc.core q ∈ Φ_tube p '' U_tube p →
        (i = p.1 ∧ q.1 ∈ Metric.ball p.2.1.1 (r_src p)) ∨
        (i = y p ∧ ∃ s ∈ Set.Icc (0 : ℝ) 1, dist q.1 ((v₀ p).1 + (s * t_max p) • d (y p)) < r_ch p)) ∧
      (∀ p, Φ_tube p (WithLp.toLp 2 ![0, 0, 0, 0]) = (G.C p.1).disc.core p.2.1) ∧
      (∀ p, Φ_tube p (WithLp.toLp 2 ![1, 0, 0, 0]) =
        (G.C (y p)).disc.core (boundaryS1ToD2 (w_att p))) := by
  classical
  intro y v₀ K_seg K_int
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hInit_small : ∀ i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range (G.C i).disc.framing) := by
    rintro ⟨k, ⟨j | j, hpar⟩⟩
    · exact (sep.hCpar_small k j hpar).1.mono (G.sub _)
    · exact (sep.hCpar_small k j hpar).2.mono (G.sub _)
  have hW_exists : ∀ i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      ∃ W : Set M, IsOpen W ∧ Set.range (G.C i).disc.framing ⊆ W ∧
        HasControlDiameter r (extra05_r1WhitRadius η_fill) W := fun i =>
    s2b_exists_open_nhd_controlDiam P.continuous_r
      (isCompact_range (G.C i).disc.framing.continuous) (hInit_small i)
  choose W_cap hW_open hW_fr hW_small using hW_exists
  have hZopen_cl : IsClosed (s2bZopen Qv S1) :=
    (((s2b_stage1_thickening_lf S1).isClosed_iUnion fun l =>
      (S1.T l).stage.toThickened.isCompact_thickening.isClosed).union
      (v0Stage4Obs_isClosed Qv hLift)).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hZcore_cl : ∀ i : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, IsClosed (s2bZcore sep i) :=
    fun i => (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 i.1).union
      (s2b_isClosed_iUnion_MA1_exactDualCore sep)
  obtain ⟨d, t_max, ε, w_att, Ψ_aff, hd, ht0, hε0, hw_eq, haxis,
      hcd, hbij, hinj, hpw, hlf, hsubW, hZc, hthird, h0, h1, hZo⟩ :=
    swAlphaBody06_simultaneous_straightTubeCharts Sel r_src r_ch hr_src hr_ch W_cap hW_open
      (fun i => (G.C i).disc.range_core_subset.trans (hW_fr i)) hZcore_cl
  let Φ_tube : S2BPuncIdx Sel → Euc4 → M := fun p => (G.C (y p)).disc.extMap ∘ (Ψ_aff p).toEquiv
  have hInt_exists : ∀ p : S2BPuncIdx Sel,
      ∃ ε_int : ℝ, 0 < ε_int ∧ ε_int ≤ ε p ∧
        Metric.thickening ε_int K_int ⊆ Metric.thickening (ε p) K_seg ∧
        Disjoint (Φ_tube p '' Metric.thickening ε_int K_int) (s2bZopen Qv S1) := fun p =>
    swAlphaBody06_interior_subtube_avoid_closed (hε0 p) hδ0 hδ1 (hcd p).continuousOn hZopen_cl (hZo p)
  choose ε_int hεint0 hεint_le hεint_sub hεint_disj using hInt_exists
  refine ⟨d, t_max, ε, ε_int, w_att, Ψ_aff, hd, ht0, hε0, fun p => ⟨hεint0 p, hεint_le p⟩,
    hw_eq, haxis, hcd, hbij, hinj, hpw, hlf, ?_, hZc,
    fun p => ⟨hεint_sub p, hεint_disj p⟩, hthird, h0, h1⟩
  intro p
  exact (hW_small (y p)).mono (Set.union_subset (hW_fr (y p)) (hsubW p))

end ActualStage4SimultaneousTubes

#print axioms swAlphaBody06_parallel_direction_avoiding_finite
#print axioms swAlphaBody06_crossingPreimages_eq_union
#print axioms swAlphaBody06_partner_injective
#print axioms swAlphaBody06_simultaneous_straightTubeCharts
#print axioms swAlphaBody06_interior_subtube_avoid_closed
#print axioms swAlphaBody06_actual_simultaneous_straightTubeCharts

end Poincare4DModern.Core
