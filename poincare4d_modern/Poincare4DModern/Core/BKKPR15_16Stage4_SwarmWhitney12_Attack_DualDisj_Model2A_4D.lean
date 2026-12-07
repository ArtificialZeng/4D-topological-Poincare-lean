import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_Attack_DualDisj_Model1_4D

/-!
# AGY #58 — `Fin 3` Linking Casson Model (Part 2: Disjointness, Signs, Charts, & 1-Connectedness)

Completes all geometric certificates for `(atkDisc, atkDual)` on `Euc4` (`ι = Fin 3`, `r = shellControlAt 250`):
1. Pairwise boundary disjointness, proper immersion boundary clearance, off-diagonal disc/dual
   and dual/dual disjointness, and `atkDisc2` disjointness from `witnessDisc0`/`witnessDisc1`.
2. Exact unique diagonal intersections `(atkHitD2 i, atkHitS2 i)` and transverse signs `= +1`
   plus opposite signs `+1, -1` on `witnessDisc0 ∩ witnessDisc1`.
3. `SmoothTransverseChart` existence at all 3 diagonal intersections via
   `exists_smoothTransverseChart_of_manifold_transverse`.
4. Universal two-scale complement `1`-connectedness `atk_one_connected_compl_all` on
   `Euc4 \ ⋃ i : Fin 3, Set.range (atkBoundary i).map`.

All declarations use strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Disjointness & Exact Intersections -/

def atkSouthPoleS2 : SphereS2 :=
  ⟨WithLp.toLp 2 ![(0 : ℝ), 0, -1], by
    rw [SphereS2, mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), 0, -1] : Euc 3)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), 0, -1] : Euc 3)]⟩

def atkZeroD2 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩

def atkHitD2 : Fin 3 → ClosedD2
  | ⟨0, _⟩ => witnessHitD2
  | ⟨1, _⟩ => witnessHitD2
  | ⟨2, _⟩ => atkZeroD2

def atkHitS2 : Fin 3 → SphereS2
  | ⟨0, _⟩ => northPoleS2
  | ⟨1, _⟩ => northPoleS2
  | ⟨2, _⟩ => atkSouthPoleS2

private lemma atk_disc01_x2_ge (i : Fin 2) (p : StandardHandle) :
    -1 ≤ (witnessDisc i).framing p 2 := by
  have hu1 := abs_le.mp (atk_coord_abs_le_one_d2 p.1 1)
  have hv0 := abs_le.mp (atk_coord_abs_le_one_d2 p.2 0)
  fin_cases i
  · change -1 ≤ (1 / 16 : ℝ) * (p.2 : Euc 2) 0; linarith
  · change -1 ≤ (p.1 : Euc 2) 1 ^ 2 - 1 / 4 + (1 / 16 : ℝ) * (p.2 : Euc 2) 0
    nlinarith [sq_nonneg ((p.1 : Euc 2) 1)]

private lemma atk_disc2_x2_le (p : StandardHandle) :
    atkDisc2.framing p 2 ≤ -199 := by
  have hu1 := abs_le.mp (atk_coord_abs_le_one_d2 p.1 1)
  change -1999 / 10 + (1 / 8 : ℝ) * (p.1 : Euc 2) 1 ≤ -199
  linarith

private lemma atk_dual01_bounds (i : Fin 2) (y : SphereS2) (v : ClosedD2) :
    |(atkDual i.castSucc).framing (y, v) 1| ≤ 1 / 64 ∧
    -1 ≤ (atkDual i.castSucc).framing (y, v) 2 ∧
    (1 / 2 - 1 / 64 : ℝ) ≤ (atkDual i.castSucc).framing (y, v) 0 := by
  have hy0 := abs_le.mp (atk_coord_abs_le_one_s2 y 0)
  have hy2 := abs_le.mp (atk_coord_abs_le_one_s2 y 2)
  have hv0 := abs_le.mp (atk_coord_abs_le_one_d2 v 0)
  have hv1 := abs_le.mp (atk_coord_abs_le_one_d2 v 1)
  fin_cases i
  · refine ⟨?_, ?_, ?_⟩
    · change |(1 / 64 : ℝ) * v.1 1| ≤ 1 / 64
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]; nlinarith [atk_coord_abs_le_one_d2 v 1]
    · change -1 ≤ (1 / 8 : ℝ) * ((1 + (1 / 64 : ℝ) * v.1 0) * y.1 0); nlinarith
    · change 1 / 2 - 1 / 64 ≤ 3 / 2 - (1 + (1 / 64 : ℝ) * v.1 0) * y.1 2; nlinarith
  · refine ⟨?_, ?_, ?_⟩
    · change |(1 / 64 : ℝ) * v.1 1| ≤ 1 / 64
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]; nlinarith [atk_coord_abs_le_one_d2 v 1]
    · change -1 ≤ ((1 / 64 : ℝ) * v.1 1) ^ 2 - 1 / 4 + (1 / 8 : ℝ) * ((1 + (1 / 64 : ℝ) * v.1 0) * y.1 0)
      nlinarith [sq_nonneg ((1 / 64 : ℝ) * v.1 1)]
    · change 1 / 2 - 1 / 64 ≤ 3 / 2 - (1 + (1 / 64 : ℝ) * v.1 0) * y.1 2; nlinarith

lemma atkDisc2_framing_disjoint_disc01 (i : Fin 2) :
    Disjoint (Set.range atkDisc2.framing) (Set.range (witnessDisc i).framing) := by
  rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  have h2 := congrArg (fun w : Euc4 => w 2) hq
  linarith [atk_disc2_x2_le p, atk_disc01_x2_ge i q]

lemma atkDisc2_core_disjoint_disc0 :
    Disjoint (Set.range atkDisc2.core) (Set.range witnessDisc0.core) :=
  (atkDisc2_framing_disjoint_disc01 0).mono atkDisc2.range_core_subset witnessDisc0.range_core_subset

lemma atkDisc2_core_disjoint_disc1 :
    Disjoint (Set.range atkDisc2.core) (Set.range witnessDisc1.core) :=
  (atkDisc2_framing_disjoint_disc01 1).mono atkDisc2.range_core_subset witnessDisc1.range_core_subset

lemma atkBoundary_pairwise_disjoint :
    Pairwise (fun i j : Fin 3 =>
      Disjoint (Set.range (atkBoundary i).map) (Set.range (atkBoundary j).map)) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact witnessBoundary_pairwise_disjoint (by decide : (0 : Fin 2) ≠ 1)
  · exact (atkDisc2_framing_disjoint_disc01 0).symm.mono
      (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, rfl⟩) (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, rfl⟩)
  · exact witnessBoundary_pairwise_disjoint (by decide : (1 : Fin 2) ≠ 0)
  · exact False.elim (hij rfl)
  · exact (atkDisc2_framing_disjoint_disc01 1).symm.mono
      (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, rfl⟩) (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, rfl⟩)
  · exact (atkDisc2_framing_disjoint_disc01 0).mono
      (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, rfl⟩) (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, rfl⟩)
  · exact (atkDisc2_framing_disjoint_disc01 1).mono
      (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, rfl⟩) (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, rfl⟩)
  · exact False.elim (hij rfl)

lemma atkDisc_disjoint_bdy_ne (i j : Fin 3) (hij : i ≠ j) :
    Disjoint (Set.range (atkDisc i).framing) (Set.range (atkBoundary j).map) := by
  have h01 : Disjoint (Set.range witnessDisc0.framing) (Set.range witnessBoundary1.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨⟨u, v⟩, rfl⟩ ⟨q, hq⟩
    have hq' : witnessDisc0.framing (u, v) = witnessBoundary1.map q := hq.symm
    have h2 : (1 / 16 : ℝ) * v.1 0 = (q.1.1 : Euc 2) 1 ^ 2 - 1 / 4 + (1 / 16 : ℝ) * (q.1.2 : Euc 2) 0 := by
      simpa [witnessDisc0, witnessBoundary1, scaleNorm16CLE, bentDiffeoEuc4, handleToEuc4, euc2ProdToEuc4] using
        congrArg (fun w : Euc4 => w 2) hq'
    have h3 : (1 / 16 : ℝ) * v.1 1 = (q.1.1 : Euc 2) 0 + (1 / 16 : ℝ) * (q.1.2 : Euc 2) 1 := by
      simpa [witnessDisc0, witnessBoundary1, scaleNorm16CLE, bentDiffeoEuc4, handleToEuc4, euc2ProdToEuc4] using
        congrArg (fun w : Euc4 => w 3) hq'
    have hv0 := abs_le.mp (atk_coord_abs_le_one_d2 v 0)
    have hv1 := abs_le.mp (atk_coord_abs_le_one_d2 v 1)
    have hqv0 := abs_le.mp (atk_coord_abs_le_one_d2 q.1.2 0)
    have hqv1 := abs_le.mp (atk_coord_abs_le_one_d2 q.1.2 1)
    have hqnorm : (q.1.1 : Euc 2) 0 ^ 2 + (q.1.1 : Euc 2) 1 ^ 2 = 1 := by
      have h1 : ‖(q.1.1 : Euc 2)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp q.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1; simpa [Real.norm_eq_abs, sq_abs] using h1
    nlinarith [sq_nonneg ((q.1.1 : Euc 2) 0)]
  have h10 : Disjoint (Set.range witnessDisc1.framing) (Set.range witnessBoundary0.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨⟨u, v⟩, rfl⟩ ⟨q, hq⟩
    have hq' : witnessDisc1.framing (u, v) = witnessBoundary0.map q := hq.symm
    have h0 : u.1 0 = (q.1.1 : Euc 2) 0 := by
      simpa [witnessDisc1, witnessBoundary0, scaleNorm16CLE, bentDiffeoEuc4, handleToEuc4, euc2ProdToEuc4] using
        congrArg (fun w : Euc4 => w 0) hq'
    have h1 : u.1 1 = (q.1.1 : Euc 2) 1 := by
      simpa [witnessDisc1, witnessBoundary0, scaleNorm16CLE, bentDiffeoEuc4, handleToEuc4, euc2ProdToEuc4] using
        congrArg (fun w : Euc4 => w 1) hq'
    have h2 : u.1 1 ^ 2 - 1 / 4 + (1 / 16 : ℝ) * v.1 0 = (1 / 16 : ℝ) * (q.1.2 : Euc 2) 0 := by
      simpa [witnessDisc1, witnessBoundary0, scaleNorm16CLE, bentDiffeoEuc4, handleToEuc4, euc2ProdToEuc4] using
        congrArg (fun w : Euc4 => w 2) hq'
    have h3 : u.1 0 + (1 / 16 : ℝ) * v.1 1 = (1 / 16 : ℝ) * (q.1.2 : Euc 2) 1 := by
      simpa [witnessDisc1, witnessBoundary0, scaleNorm16CLE, bentDiffeoEuc4, handleToEuc4, euc2ProdToEuc4] using
        congrArg (fun w : Euc4 => w 3) hq'
    have hv0 := abs_le.mp (atk_coord_abs_le_one_d2 v 0)
    have hv1 := abs_le.mp (atk_coord_abs_le_one_d2 v 1)
    have hqv0 := abs_le.mp (atk_coord_abs_le_one_d2 q.1.2 0)
    have hqv1 := abs_le.mp (atk_coord_abs_le_one_d2 q.1.2 1)
    have hqnorm : (q.1.1 : Euc 2) 0 ^ 2 + (q.1.1 : Euc 2) 1 ^ 2 = 1 := by
      have h1' : ‖(q.1.1 : Euc 2)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp q.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1'; simpa [Real.norm_eq_abs, sq_abs] using h1'
    rw [← h0, ← h1] at hqnorm
    have hu0_sq : u.1 0 ^ 2 ≤ 1 / 64 := by nlinarith only [h3, hv1.1, hv1.2, hqv1.1, hqv1.2]
    linarith only [hqnorm, hu0_sq, h2, hv0.1, hv0.2, hqv0.1, hqv0.2]
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact h01
  · exact (atkDisc2_framing_disjoint_disc01 0).symm.mono Subset.rfl (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, rfl⟩)
  · exact h10
  · exact False.elim (hij rfl)
  · exact (atkDisc2_framing_disjoint_disc01 1).symm.mono Subset.rfl (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, rfl⟩)
  · exact (atkDisc2_framing_disjoint_disc01 0).mono Subset.rfl (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, rfl⟩)
  · exact (atkDisc2_framing_disjoint_disc01 1).mono Subset.rfl (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, rfl⟩)
  · exact False.elim (hij rfl)

lemma atkDisc_int_disjoint_bdy (i : Fin 3) :
    Disjoint ((atkDisc i).framing '' handleInterior) (Set.range (atkBoundary i).map) := by
  rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
  have hpq : p = q.1 := by
    fin_cases i
    · exact isEmbedding_handleToEuc4.injective (scaleNorm16CLE.injective hq.symm)
    · exact isEmbedding_handleToEuc4.injective (scaleNorm16CLE.injective (bentDiffeoEuc4_injective hq.symm))
    · exact isEmbedding_handleToEuc4.injective (Function.LeftInverse.injective atk_affDisc2_left_inv hq.symm)
  have h1 : ‖(p.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp.1
  have h2 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  rw [hpq] at h1; linarith

lemma atkDual0_disjoint_disc1_framing :
    Disjoint (Set.range atkDual0.framing) (Set.range witnessDisc1.framing) := by
  rw [Set.disjoint_left]; rintro _ ⟨⟨y, v⟩, rfl⟩ ⟨⟨u, w⟩, hEq⟩
  have h0 : 3 / 2 - (1 + (1 / 64 : ℝ) * v.1 0) * y.1 2 = u.1 0 := congrArg (fun z : Euc4 => z 0) hEq.symm
  have h3 : (1 / 8 : ℝ) * ((1 + (1 / 64 : ℝ) * v.1 0) * y.1 1) = u.1 0 + (1 / 16 : ℝ) * w.1 1 :=
    congrArg (fun z : Euc4 => z 3) hEq.symm
  have hy1 := abs_le.mp (atk_coord_abs_le_one_s2 y 1)
  have hy2 := abs_le.mp (atk_coord_abs_le_one_s2 y 2)
  have hv0 := abs_le.mp (atk_coord_abs_le_one_d2 v 0)
  have hw1 := abs_le.mp (atk_coord_abs_le_one_d2 w 1)
  set r : ℝ := 1 + (1 / 64 : ℝ) * v.1 0
  have hr : 0 ≤ r ∧ r ≤ 65 / 64 := ⟨by dsimp [r]; linarith only [hv0.1], by dsimp [r]; linarith only [hv0.2]⟩
  have hry2 : r * y.1 2 ≤ 65 / 64 := by nlinarith only [hr.1, hr.2, hy2.2]
  have hry1 : r * y.1 1 ≤ 65 / 64 := by nlinarith only [hr.1, hr.2, hy1.2]
  linarith only [h0, h3, hry2, hry1, hw1.1]

lemma atkDual1_disjoint_disc0_framing :
    Disjoint (Set.range atkDual1.framing) (Set.range witnessDisc0.framing) := by
  rw [Set.disjoint_left]; rintro _ ⟨⟨y, v⟩, rfl⟩ ⟨⟨u, w⟩, hEq⟩
  have h3 : 3 / 2 - (1 + (1 / 64 : ℝ) * v.1 0) * y.1 2 +
      (1 / 8 : ℝ) * ((1 + (1 / 64 : ℝ) * v.1 0) * y.1 1) = (1 / 16 : ℝ) * w.1 1 :=
    congrArg (fun z : Euc4 => z 3) hEq.symm
  have hy1 := abs_le.mp (atk_coord_abs_le_one_s2 y 1)
  have hy2 := abs_le.mp (atk_coord_abs_le_one_s2 y 2)
  have hv0 := abs_le.mp (atk_coord_abs_le_one_d2 v 0)
  have hw1 := abs_le.mp (atk_coord_abs_le_one_d2 w 1)
  set r : ℝ := 1 + (1 / 64 : ℝ) * v.1 0
  have hr : 0 ≤ r ∧ r ≤ 65 / 64 := ⟨by dsimp [r]; linarith only [hv0.1], by dsimp [r]; linarith only [hv0.2]⟩
  have hry2 : r * y.1 2 ≤ 65 / 64 := by nlinarith only [hr.1, hr.2, hy2.2]
  have hry1 : -(65 / 64 : ℝ) ≤ r * y.1 1 := by nlinarith only [hr.1, hr.2, hy1.1]
  linarith only [h3, hry2, hry1, hw1.2]

lemma atkDual0_disjoint_dual1_framing :
    Disjoint (Set.range atkDual0.framing) (Set.range atkDual1.framing) := by
  rw [Set.disjoint_left]; rintro _ ⟨⟨y₁, v₁⟩, rfl⟩ ⟨⟨y₂, v₂⟩, hEq⟩
  have h3 : (1 / 8 : ℝ) * ((1 + (1 / 64 : ℝ) * v₁.1 0) * y₁.1 1) =
      3 / 2 - (1 + (1 / 64 : ℝ) * v₂.1 0) * y₂.1 2 +
        (1 / 8 : ℝ) * ((1 + (1 / 64 : ℝ) * v₂.1 0) * y₂.1 1) :=
    congrArg (fun z : Euc4 => z 3) hEq.symm
  have h1 := abs_le.mp (atk_coord_abs_le_one_s2 y₁ 1)
  have h2 := abs_le.mp (atk_coord_abs_le_one_s2 y₂ 1)
  have h3' := abs_le.mp (atk_coord_abs_le_one_s2 y₂ 2)
  have hv1 := abs_le.mp (atk_coord_abs_le_one_d2 v₁ 0)
  have hv2 := abs_le.mp (atk_coord_abs_le_one_d2 v₂ 0)
  set r₁ : ℝ := 1 + (1 / 64 : ℝ) * v₁.1 0
  set r₂ : ℝ := 1 + (1 / 64 : ℝ) * v₂.1 0
  have hr1 : 0 ≤ r₁ ∧ r₁ ≤ 65 / 64 := ⟨by dsimp [r₁]; linarith only [hv1.1], by dsimp [r₁]; linarith only [hv1.2]⟩
  have hr2 : 0 ≤ r₂ ∧ r₂ ≤ 65 / 64 := ⟨by dsimp [r₂]; linarith only [hv2.1], by dsimp [r₂]; linarith only [hv2.2]⟩
  have ha : r₁ * y₁.1 1 ≤ 65 / 64 := by nlinarith only [hr1.1, hr1.2, h1.2]
  have hb : -(65 / 64 : ℝ) ≤ r₂ * y₂.1 1 := by nlinarith only [hr2.1, hr2.2, h2.1]
  have hc : r₂ * y₂.1 2 ≤ 65 / 64 := by nlinarith only [hr2.1, hr2.2, h3'.2]
  linarith only [h3, ha, hb, hc]

lemma atkDual2_disjoint_dual01_framing (i : Fin 2) :
    Disjoint (Set.range atkDual2.framing) (Set.range (atkDual i.castSucc).framing) := by
  rw [Set.disjoint_left]; rintro _ ⟨⟨y, v⟩, rfl⟩ ⟨⟨y', v'⟩, hEq⟩
  have h1 := congrArg (fun z : Euc4 => z 1) hEq.symm
  have hv1 := abs_le.mp (atk_coord_abs_le_one_d2 v 1)
  have hb := abs_le.mp (atk_dual01_bounds i y' v').1
  change 1 / 4 + (1 / 32768 : ℝ) * v.1 1 = (atkDual i.castSucc).framing (y', v') 1 at h1
  linarith

lemma atkDual2_disjoint_disc0_framing :
    Disjoint (Set.range atkDual2.framing) (Set.range witnessDisc0.framing) := by
  rw [Set.disjoint_left]; rintro _ ⟨⟨y, v⟩, rfl⟩ ⟨⟨u, w⟩, hEq⟩
  have h0 : (999 / 10 : ℝ) * ((1 + (1 / 32768 : ℝ) * v.1 0) * y.1 0) = u.1 0 :=
    congrArg (fun z : Euc4 => z 0) hEq.symm
  have h2 : -100 + (999 / 10 : ℝ) * ((1 + (1 / 32768 : ℝ) * v.1 0) * y.1 2) = (1 / 16 : ℝ) * w.1 0 :=
    congrArg (fun z : Euc4 => z 2) hEq.symm
  have h3 : (999 / 10 : ℝ) * ((1 + (1 / 32768 : ℝ) * v.1 0) * y.1 1) = (1 / 16 : ℝ) * w.1 1 :=
    congrArg (fun z : Euc4 => z 3) hEq.symm
  have hv0 := abs_le.mp (atk_coord_abs_le_one_d2 v 0)
  have hw0 := abs_le.mp (atk_coord_abs_le_one_d2 w 0)
  have hsq := sphereS2_norm_sq_coords y
  set R : ℝ := (999 / 10 : ℝ) * (1 + (1 / 32768 : ℝ) * v.1 0)
  have hR_le : R ≤ 999 / 10 + 1 / 256 := by dsimp [R]; linarith only [hv0.2]
  have hR_nn : 0 ≤ R := by dsimp [R]; linarith only [hv0.1]
  have hsum : u.1 0 ^ 2 + ((1 / 16 : ℝ) * w.1 0 + 100) ^ 2 + ((1 / 16 : ℝ) * w.1 1) ^ 2 = R ^ 2 := by
    have h0' : u.1 0 = R * y.1 0 := by dsimp [R]; linarith only [h0]
    have h2' : (1 / 16 : ℝ) * w.1 0 + 100 = R * y.1 2 := by dsimp [R]; linarith only [h2]
    have h3' : (1 / 16 : ℝ) * w.1 1 = R * y.1 1 := by dsimp [R]; linarith only [h3]
    rw [h0', h2', h3']
    calc (R * y.1 0) ^ 2 + (R * y.1 2) ^ 2 + (R * y.1 1) ^ 2
        = R ^ 2 * (y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2) := by ring
      _ = R ^ 2 := by rw [hsq, mul_one]
  have hR_sq : R ^ 2 ≤ (999 / 10 + 1 / 256) ^ 2 := by nlinarith only [hR_nn, hR_le]
  have hw2_ge : (99 + 15 / 16 : ℝ) ^ 2 ≤ ((1 / 16 : ℝ) * w.1 0 + 100) ^ 2 := by nlinarith only [hw0.1]
  linarith only [hsum, hR_sq, hw2_ge, sq_nonneg (u.1 0), sq_nonneg ((1 / 16 : ℝ) * w.1 1)]

lemma atkDual2_disjoint_disc1_framing :
    Disjoint (Set.range atkDual2.framing) (Set.range witnessDisc1.framing) := by
  rw [Set.disjoint_left]; rintro _ ⟨⟨y, v⟩, rfl⟩ ⟨⟨u, w⟩, hEq⟩
  have h0 : (999 / 10 : ℝ) * ((1 + (1 / 32768 : ℝ) * v.1 0) * y.1 0) = u.1 0 :=
    congrArg (fun z : Euc4 => z 0) hEq.symm
  have h1 : 1 / 4 + (1 / 32768 : ℝ) * v.1 1 = u.1 1 :=
    congrArg (fun z : Euc4 => z 1) hEq.symm
  have h2 : -100 + (999 / 10 : ℝ) * ((1 + (1 / 32768 : ℝ) * v.1 0) * y.1 2) =
      u.1 1 ^ 2 - 1 / 4 + (1 / 16 : ℝ) * w.1 0 :=
    congrArg (fun z : Euc4 => z 2) hEq.symm
  have h3 : (999 / 10 : ℝ) * ((1 + (1 / 32768 : ℝ) * v.1 0) * y.1 1) = u.1 0 + (1 / 16 : ℝ) * w.1 1 :=
    congrArg (fun z : Euc4 => z 3) hEq.symm
  have hv0 := abs_le.mp (atk_coord_abs_le_one_d2 v 0)
  have hv1 := abs_le.mp (atk_coord_abs_le_one_d2 v 1)
  have hu0 := abs_le.mp (atk_coord_abs_le_one_d2 u 0)
  have hw0 := abs_le.mp (atk_coord_abs_le_one_d2 w 0)
  have hw1 := abs_le.mp (atk_coord_abs_le_one_d2 w 1)
  have hsq := sphereS2_norm_sq_coords y
  set R : ℝ := (999 / 10 : ℝ) * (1 + (1 / 32768 : ℝ) * v.1 0)
  have hR_ge : 999 / 10 - 1 / 256 ≤ R := by dsimp [R]; linarith only [hv0.1]
  have hsum : u.1 0 ^ 2 + (u.1 1 ^ 2 - 1 / 4 + (1 / 16 : ℝ) * w.1 0 + 100) ^ 2 +
      (u.1 0 + (1 / 16 : ℝ) * w.1 1) ^ 2 = R ^ 2 := by
    have h0' : u.1 0 = R * y.1 0 := by dsimp [R]; linarith only [h0]
    have h2' : u.1 1 ^ 2 - 1 / 4 + (1 / 16 : ℝ) * w.1 0 + 100 = R * y.1 2 := by dsimp [R]; linarith only [h2]
    have h3' : u.1 0 + (1 / 16 : ℝ) * w.1 1 = R * y.1 1 := by dsimp [R]; linarith only [h3]
    rw [h3', h2', h0']
    calc (R * y.1 0) ^ 2 + (R * y.1 2) ^ 2 + (R * y.1 1) ^ 2
        = R ^ 2 * (y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2) := by ring
      _ = R ^ 2 := by rw [hsq, mul_one]
  have hu1_b : 1 / 4 - 1 / 32768 ≤ u.1 1 ∧ u.1 1 ≤ 1 / 4 + 1 / 32768 :=
    ⟨by linarith only [h1, hv1.1], by linarith only [h1, hv1.2]⟩
  have hu1_sq : u.1 1 ^ 2 ≤ 1 / 16 + 1 / 1000 := by nlinarith only [hu1_b.1, hu1_b.2]
  have h0_sq : u.1 0 ^ 2 ≤ 1 := by nlinarith only [hu0.1, hu0.2]
  have h3_sq : (u.1 0 + (1 / 16 : ℝ) * w.1 1) ^ 2 ≤ (17 / 16 : ℝ) ^ 2 := by
    nlinarith only [hu0.1, hu0.2, hw1.1, hw1.2]
  have h2_le : u.1 1 ^ 2 - 1 / 4 + (1 / 16 : ℝ) * w.1 0 + 100 ≤ 9988 / 100 := by linarith only [hu1_sq, hw0.2]
  have h2_nn : 0 ≤ u.1 1 ^ 2 - 1 / 4 + (1 / 16 : ℝ) * w.1 0 + 100 := by
    linarith only [sq_nonneg (u.1 1), hw0.1]
  have h2_sq : (u.1 1 ^ 2 - 1 / 4 + (1 / 16 : ℝ) * w.1 0 + 100) ^ 2 ≤ (9988 / 100 : ℝ) ^ 2 := by
    nlinarith only [h2_nn, h2_le]
  have hR_sq : (999 / 10 - 1 / 256 : ℝ) ^ 2 ≤ R ^ 2 := by nlinarith only [hR_ge]
  linarith only [hsum, h0_sq, h3_sq, h2_sq, hR_sq]

lemma atkDual_disjoint_bdy (i j : Fin 3) :
    Disjoint (Set.range (atkDual i).framing) (Set.range (atkBoundary j).map) := by
  have h00 : Disjoint (Set.range atkDual0.framing) (Set.range witnessBoundary0.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨⟨y, v⟩, rfl⟩ ⟨q, hq⟩
    have h0 : 3 / 2 - (1 + (1 / 64 : ℝ) * v.1 0) * y.1 2 = (q.1.1 : Euc 2) 0 :=
      congrArg (fun z : Euc4 => z 0) hq.symm
    have h1 : (1 / 64 : ℝ) * v.1 1 = (q.1.1 : Euc 2) 1 :=
      congrArg (fun z : Euc4 => z 1) hq.symm
    have h2 : (1 / 8 : ℝ) * ((1 + (1 / 64 : ℝ) * v.1 0) * y.1 0) = (1 / 16 : ℝ) * (q.1.2 : Euc 2) 0 :=
      congrArg (fun z : Euc4 => z 2) hq.symm
    have h3 : (1 / 8 : ℝ) * ((1 + (1 / 64 : ℝ) * v.1 0) * y.1 1) = (1 / 16 : ℝ) * (q.1.2 : Euc 2) 1 :=
      congrArg (fun z : Euc4 => z 3) hq.symm
    have hv0 := abs_le.mp (atk_coord_abs_le_one_d2 v 0)
    have hv1 := abs_le.mp (atk_coord_abs_le_one_d2 v 1)
    have hqv0 := abs_le.mp (atk_coord_abs_le_one_d2 q.1.2 0)
    have hqv1 := abs_le.mp (atk_coord_abs_le_one_d2 q.1.2 1)
    have hy2 := abs_le.mp (atk_coord_abs_le_one_s2 y 2)
    have hqnorm : (q.1.1 : Euc 2) 0 ^ 2 + (q.1.1 : Euc 2) 1 ^ 2 = 1 := by
      have h1' : ‖(q.1.1 : Euc 2)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp q.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1'; simpa [Real.norm_eq_abs, sq_abs] using h1'
    have hysq := sphereS2_norm_sq_coords y
    set r : ℝ := 1 + (1 / 64 : ℝ) * v.1 0
    have hr_lo : 63 / 64 ≤ r := by dsimp [r]; linarith only [hv0.1]
    have hr_hi : r ≤ 65 / 64 := by dsimp [r]; linarith only [hv0.2]
    have hry0 : (r * y.1 0) ^ 2 ≤ 1 / 4 := by
      have : r * y.1 0 = (1 / 2 : ℝ) * (q.1.2 : Euc 2) 0 := by linarith only [h2]
      rw [this]; nlinarith only [hqv0.1, hqv0.2]
    have hry1 : (r * y.1 1) ^ 2 ≤ 1 / 4 := by
      have : r * y.1 1 = (1 / 2 : ℝ) * (q.1.2 : Euc 2) 1 := by linarith only [h3]
      rw [this]; nlinarith only [hqv1.1, hqv1.2]
    have hry2 : (r * y.1 2) ^ 2 = r ^ 2 - (r * y.1 0) ^ 2 - (r * y.1 1) ^ 2 := by
      have : (r * y.1 0) ^ 2 + (r * y.1 1) ^ 2 + (r * y.1 2) ^ 2 = r ^ 2 := by
        calc _ = r ^ 2 * (y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2) := by ring
          _ = r ^ 2 := by rw [hysq, mul_one]
      linarith only [this]
    have hq1_sq : (q.1.1 : Euc 2) 1 ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by rw [← h1]; nlinarith only [hv1.1, hv1.2]
    have hq0_sq : 1 - (1 / 64 : ℝ) ^ 2 ≤ (q.1.1 : Euc 2) 0 ^ 2 := by linarith only [hqnorm, hq1_sq]
    have hry2_ub : r * y.1 2 ≤ 65 / 64 := by nlinarith only [hr_lo, hr_hi, hy2.2]
    have hq0_pos : 0 < (q.1.1 : Euc 2) 0 := by
      have : (q.1.1 : Euc 2) 0 = 3 / 2 - r * y.1 2 := by linarith only [h0]
      linarith only [this, hry2_ub]
    have hq0_ge : 31 / 32 ≤ (q.1.1 : Euc 2) 0 := by nlinarith only [hq0_pos, hq0_sq]
    have hq0_le : (q.1.1 : Euc 2) 0 ≤ 1 := by nlinarith only [hqnorm, sq_nonneg ((q.1.1 : Euc 2) 1)]
    have hry2_hi : r * y.1 2 ≤ 3 / 2 - 31 / 32 := by linarith only [h0, hq0_ge]
    have hry2_lo : 1 / 2 ≤ r * y.1 2 := by linarith only [h0, hq0_le]
    have hry2_sq_hi : (r * y.1 2) ^ 2 ≤ (3 / 2 - 31 / 32 : ℝ) ^ 2 := by nlinarith only [hry2_lo, hry2_hi]
    have hr_sq_lo : (63 / 64 : ℝ) ^ 2 ≤ r ^ 2 := by nlinarith only [hr_lo]
    linarith only [hry2, hry0, hry1, hry2_sq_hi, hr_sq_lo]
  have h11 : Disjoint (Set.range atkDual1.framing) (Set.range witnessBoundary1.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact Set.disjoint_left.mp h00 ⟨p, rfl⟩ ⟨q, bentDiffeoEuc4_injective hq⟩
  have h22 : Disjoint (Set.range atkDual2.framing) (Set.range atkBoundary2.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨⟨y, v⟩, rfl⟩ ⟨q, hq⟩
    have h0 : (999 / 10 : ℝ) * ((1 + (1 / 32768 : ℝ) * v.1 0) * y.1 0) = (1 / 64 : ℝ) * (q.1.2 : Euc 2) 0 :=
      congrArg (fun z : Euc4 => z 0) hq.symm
    have h1 : 1 / 4 + (1 / 32768 : ℝ) * v.1 1 = 1 / 4 - (1 / 8 : ℝ) * (q.1.1 : Euc 2) 0 :=
      congrArg (fun z : Euc4 => z 1) hq.symm
    have h2 : -100 + (999 / 10 : ℝ) * ((1 + (1 / 32768 : ℝ) * v.1 0) * y.1 2) =
        -1999 / 10 + (1 / 8 : ℝ) * (q.1.1 : Euc 2) 1 :=
      congrArg (fun z : Euc4 => z 2) hq.symm
    have h3 : (999 / 10 : ℝ) * ((1 + (1 / 32768 : ℝ) * v.1 0) * y.1 1) = (1 / 64 : ℝ) * (q.1.2 : Euc 2) 1 :=
      congrArg (fun z : Euc4 => z 3) hq.symm
    have hv0 := abs_le.mp (atk_coord_abs_le_one_d2 v 0)
    have hv1 := abs_le.mp (atk_coord_abs_le_one_d2 v 1)
    have hqv0 := abs_le.mp (atk_coord_abs_le_one_d2 q.1.2 0)
    have hqv1 := abs_le.mp (atk_coord_abs_le_one_d2 q.1.2 1)
    have hqnorm : (q.1.1 : Euc 2) 0 ^ 2 + (q.1.1 : Euc 2) 1 ^ 2 = 1 := by
      have h1' : ‖(q.1.1 : Euc 2)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp q.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1'; simpa [Real.norm_eq_abs, sq_abs] using h1'
    have hqu0_sq : (q.1.1 : Euc 2) 0 ^ 2 ≤ 1 / 4 := by
      have hq0_eq : (q.1.1 : Euc 2) 0 = -(1 / 4096 : ℝ) * v.1 1 := by linarith only [h1]
      rw [hq0_eq]; nlinarith only [hv1.1, hv1.2]
    have hqu1_sq : 3 / 4 ≤ (q.1.1 : Euc 2) 1 ^ 2 := by linarith only [hqnorm, hqu0_sq]
    have hysq := sphereS2_norm_sq_coords y
    set R : ℝ := (999 / 10 : ℝ) * (1 + (1 / 32768 : ℝ) * v.1 0)
    have hR_lo : 999 / 10 - 1 / 256 ≤ R := by dsimp [R]; linarith only [hv0.1]
    have hR_hi : R ≤ 999 / 10 + 1 / 256 := by dsimp [R]; linarith only [hv0.2]
    have hsum : ((1 / 64 : ℝ) * (q.1.2 : Euc 2) 0) ^ 2 +
        (-999 / 10 + (1 / 8 : ℝ) * (q.1.1 : Euc 2) 1) ^ 2 +
        ((1 / 64 : ℝ) * (q.1.2 : Euc 2) 1) ^ 2 = R ^ 2 := by
      have h0' : (1 / 64 : ℝ) * (q.1.2 : Euc 2) 0 = R * y.1 0 := by dsimp [R]; linarith only [h0]
      have h2' : -999 / 10 + (1 / 8 : ℝ) * (q.1.1 : Euc 2) 1 = R * y.1 2 := by dsimp [R]; linarith only [h2]
      have h3' : (1 / 64 : ℝ) * (q.1.2 : Euc 2) 1 = R * y.1 1 := by dsimp [R]; linarith only [h3]
      rw [h0', h2', h3']
      calc (R * y.1 0) ^ 2 + (R * y.1 2) ^ 2 + (R * y.1 1) ^ 2
          = R ^ 2 * (y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2) := by ring
        _ = R ^ 2 := by rw [hysq, mul_one]
    have hqv0_sq : ((1 / 64 : ℝ) * (q.1.2 : Euc 2) 0) ^ 2 ≤ 1 / 4096 := by nlinarith only [hqv0.1, hqv0.2]
    have hqv1_sq : ((1 / 64 : ℝ) * (q.1.2 : Euc 2) 1) ^ 2 ≤ 1 / 4096 := by nlinarith only [hqv1.1, hqv1.2]
    rcases le_or_gt 0 ((q.1.1 : Euc 2) 1) with hpos | hneg
    · have hge : 1 / 2 ≤ (q.1.1 : Euc 2) 1 := by nlinarith only [hpos, hqu1_sq]
      have hq1_le : (q.1.1 : Euc 2) 1 ≤ 1 := by nlinarith only [hqnorm, sq_nonneg ((q.1.1 : Euc 2) 0)]
      have hmid_sq : (-999 / 10 + (1 / 8 : ℝ) * (q.1.1 : Euc 2) 1) ^ 2 ≤ (999 / 10 - 1 / 16 : ℝ) ^ 2 := by
        nlinarith only [hge, hq1_le]
      have hR_sq : (999 / 10 - 1 / 256 : ℝ) ^ 2 ≤ R ^ 2 := by nlinarith only [hR_lo]
      linarith only [hsum, hqv0_sq, hqv1_sq, hmid_sq, hR_sq]
    · have hle : (q.1.1 : Euc 2) 1 ≤ -(1 / 2) := by nlinarith only [hneg, hqu1_sq]
      have hmid_sq : (999 / 10 + 1 / 16 : ℝ) ^ 2 ≤ (-999 / 10 + (1 / 8 : ℝ) * (q.1.1 : Euc 2) 1) ^ 2 := by
        nlinarith only [hle]
      have hR_sq : R ^ 2 ≤ (999 / 10 + 1 / 256 : ℝ) ^ 2 := by nlinarith only [hR_lo, hR_hi]
      linarith only [hsum, hmid_sq, hR_sq,
        sq_nonneg ((1 / 64 : ℝ) * (q.1.2 : Euc 2) 0), sq_nonneg ((1 / 64 : ℝ) * (q.1.2 : Euc 2) 1)]
  have h01_d2 : ∀ a : Fin 2, Disjoint (Set.range (atkDual a.castSucc).framing) (Set.range atkBoundary2.map) := by
    intro a; rw [Set.disjoint_left]; rintro _ ⟨⟨y, v⟩, rfl⟩ ⟨q, hq⟩
    have h2 : atkDisc2.framing q.1 2 = (atkDual a.castSucc).framing (y, v) 2 :=
      congrArg (fun z : Euc4 => z 2) hq
    linarith [(atk_dual01_bounds a y v).2.1, atk_disc2_x2_le q.1]
  fin_cases i <;> fin_cases j
  · exact h00
  · exact atkDual0_disjoint_disc1_framing.mono Subset.rfl (by rintro _ ⟨q, rfl⟩; exact ⟨q.1, rfl⟩)
  · exact h01_d2 0
  · exact atkDual1_disjoint_disc0_framing.mono Subset.rfl (by rintro _ ⟨q, rfl⟩; exact ⟨q.1, rfl⟩)
  · exact h11
  · exact h01_d2 1
  · exact atkDual2_disjoint_disc0_framing.mono Subset.rfl (by rintro _ ⟨q, rfl⟩; exact ⟨q.1, rfl⟩)
  · exact atkDual2_disjoint_disc1_framing.mono Subset.rfl (by rintro _ ⟨q, rfl⟩; exact ⟨q.1, rfl⟩)
  · exact h22

lemma atk_diag_unique (i : Fin 3) (u : ClosedD2) (y : SphereS2) :
    (atkDisc i).core u = (atkDual i).core y ↔ u = atkHitD2 i ∧ y = atkHitS2 i := by
  have h0 : ∀ (u : ClosedD2) (y : SphereS2),
      witnessDisc0.core u = atkDual0.core y ↔ u = witnessHitD2 ∧ y = northPoleS2 := fun u y => by
    constructor
    · intro hEq
      rw [witnessDisc0_core_eq, atkDual0_core_eq] at hEq
      have h0' : u.1 0 = 3 / 2 - y.1 2 := by
        simpa [modelFlatDiscEuc4, FramedImmersedDisc.core, handleToEuc4, euc2ProdToEuc4] using
          congrArg (fun z : Euc4 => z 0) hEq
      have h1' : u.1 1 = 0 := by
        simpa [modelFlatDiscEuc4, FramedImmersedDisc.core, handleToEuc4, euc2ProdToEuc4] using
          congrArg (fun z : Euc4 => z 1) hEq
      have h2' : y.1 0 = 0 := by
        have := congrArg (fun z : Euc4 => z 2) hEq
        simp [modelFlatDiscEuc4, FramedImmersedDisc.core, handleToEuc4, euc2ProdToEuc4] at this; linarith
      have h3' : y.1 1 = 0 := by
        have := congrArg (fun z : Euc4 => z 3) hEq
        simp [modelFlatDiscEuc4, FramedImmersedDisc.core, handleToEuc4, euc2ProdToEuc4] at this; linarith
      have hysq := sphereS2_norm_sq_coords y
      have hy2 : y.1 2 = 1 := by
        have hsq : y.1 2 ^ 2 = 1 := by rw [h2', h3'] at hysq; linarith
        have hu0 := (abs_le.mp (atk_coord_abs_le_one_d2 u 0)).2
        nlinarith
      exact ⟨Subtype.ext (by ext k; fin_cases k <;> simp [witnessHitD2, h0', h1', hy2]; norm_num),
        Subtype.ext (by ext k; fin_cases k <;> simp [northPoleS2, h2', h3', hy2])⟩
    · rintro ⟨rfl, rfl⟩
      rw [witnessDisc0_core_eq, atkDual0_core_eq]
      ext k; fin_cases k <;>
        simp [modelFlatDiscEuc4, FramedImmersedDisc.core, handleToEuc4, euc2ProdToEuc4, witnessHitD2, northPoleS2]
      norm_num
  fin_cases i
  · exact h0 u y
  · change bentDiffeoEuc4 (witnessDisc0.core u) = bentDiffeoEuc4 (atkDual0.core y) ↔ _
    rw [bentDiffeoEuc4_injective.eq_iff]; exact h0 u y
  · constructor
    · intro hEq
      change atkDisc2.core u = atkDual2.core y at hEq
      rw [atkDisc2_core_eq, atkDual2_core_eq] at hEq
      have h0' : y.1 0 = 0 := by
        have := congrArg (fun z : Euc4 => z 0) hEq; simp at this; linarith
      have h1' : u.1 0 = 0 := by
        have := congrArg (fun z : Euc4 => z 1) hEq; simp at this; linarith
      have h2' : -1999 / 10 + (1 / 8 : ℝ) * u.1 1 = -100 + (999 / 10 : ℝ) * y.1 2 := by
        simpa using congrArg (fun z : Euc4 => z 2) hEq
      have h3' : y.1 1 = 0 := by
        have := congrArg (fun z : Euc4 => z 3) hEq; simp at this; linarith
      have hysq := sphereS2_norm_sq_coords y
      have hy2 : y.1 2 = -1 := by
        have hsq : y.1 2 ^ 2 = 1 := by rw [h0', h3'] at hysq; linarith
        have hu1 := (abs_le.mp (atk_coord_abs_le_one_d2 u 1)).2
        nlinarith
      have hu1 : u.1 1 = 0 := by rw [hy2] at h2'; linarith
      exact ⟨Subtype.ext (by ext k; fin_cases k <;> simp [atkHitD2, atkZeroD2, h1', hu1]),
        Subtype.ext (by ext k; fin_cases k <;> simp [atkHitS2, atkSouthPoleS2, h0', h3', hy2])⟩
    · rintro ⟨rfl, rfl⟩
      change atkDisc2.core atkZeroD2 = atkDual2.core atkSouthPoleS2
      rw [atkDisc2_core_eq, atkDual2_core_eq]
      ext k; fin_cases k <;> simp [atkZeroD2, atkSouthPoleS2]; norm_num

lemma atk_off_diag_core_disjoint (i j : Fin 3) (hij : i ≠ j) :
    Disjoint (Set.range (atkDisc i).core) (Set.range (atkDual j).core) := by
  have h2_01 : ∀ a : Fin 2, Disjoint (Set.range atkDisc2.core) (Set.range (atkDual a.castSucc).core) := by
    intro a; rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨y, hy⟩
    have h2 : (atkDual a.castSucc).framing (y, atkZeroD2) 2 = atkDisc2.framing (u, atkZeroD2) 2 :=
      congrArg (fun z : Euc4 => z 2) hy
    linarith [atk_disc2_x2_le (u, atkZeroD2), (atk_dual01_bounds a y atkZeroD2).2.1]
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact atkDual1_disjoint_disc0_framing.symm.mono witnessDisc0.range_core_subset atkDual1.range_core_subset
  · exact atkDual2_disjoint_disc0_framing.symm.mono witnessDisc0.range_core_subset atkDual2.range_core_subset
  · exact atkDual0_disjoint_disc1_framing.symm.mono witnessDisc1.range_core_subset atkDual0.range_core_subset
  · exact False.elim (hij rfl)
  · exact atkDual2_disjoint_disc1_framing.symm.mono witnessDisc1.range_core_subset atkDual2.range_core_subset
  · exact h2_01 0
  · exact h2_01 1
  · exact False.elim (hij rfl)

lemma atk_dual_off_diag_core_disjoint (i j : Fin 3) (hij : i ≠ j) :
    Disjoint (Set.range (atkDual i).core) (Set.range (atkDual j).core) := by
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact atkDual0_disjoint_dual1_framing.mono atkDual0.range_core_subset atkDual1.range_core_subset
  · exact (atkDual2_disjoint_dual01_framing 0).symm.mono atkDual0.range_core_subset atkDual2.range_core_subset
  · exact atkDual0_disjoint_dual1_framing.symm.mono atkDual1.range_core_subset atkDual0.range_core_subset
  · exact False.elim (hij rfl)
  · exact (atkDual2_disjoint_dual01_framing 1).symm.mono atkDual1.range_core_subset atkDual2.range_core_subset
  · exact (atkDual2_disjoint_dual01_framing 0).mono atkDual2.range_core_subset atkDual0.range_core_subset
  · exact (atkDual2_disjoint_dual01_framing 1).mono atkDual2.range_core_subset atkDual1.range_core_subset
  · exact False.elim (hij rfl)


end Poincare4DModern.Core
