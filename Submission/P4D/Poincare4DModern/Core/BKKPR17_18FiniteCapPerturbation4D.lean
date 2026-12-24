import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushOff4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Finite-family relative cap perturbation. This isolates and repairs the
first induction of the previously unbuilt BKKPR17_18PushOffApply4D file;
no grope contraction or cap separation is asserted here. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Part 1 — Simultaneous Family Transversality & Finite-Point Avoidance -/

section SimultaneousTransversality

/-- Symmetry of `IsManifoldTransverseAt 4` when swapping two `Euc2 → M` sheets. -/
lemma isManifoldTransverseAt_symm_2_4_v3
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {α β : Euc2 → M} {x y : Euc2}
    (h : IsManifoldTransverseAt 4 α β x y) :
    IsManifoldTransverseAt 4 β α y x := by
  intro hEq
  have h1 := h hEq.symm
  dsimp only at h1 ⊢
  rw [hEq]
  rwa [sup_comm] at h1

/-- Transversality of a `Euc2 → M` map against a constant map `fun _ => q` forces `α x ≠ q`
(since `2 + 0 < 4`!). -/
lemma ne_of_isManifoldTransverseAt_const_2_4_v3
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {α : Euc2 → M} {q : M} {x y : Euc2}
    (h : IsManifoldTransverseAt 4 α (fun _ : Euc2 => q) x y) :
    α x ≠ q := by
  intro hEq
  have htop := h hEq
  dsimp only at htop
  have hconst : (chartAt Euc4 (α x) ∘ fun _ : Euc2 => q) = fun _ : Euc2 => chartAt Euc4 (α x) q := rfl
  rw [hconst, fderiv_const_apply] at htop
  simp only [ContinuousLinearMap.coe_zero, LinearMap.range_zero, sup_bot_eq] at htop
  have h4 : Module.finrank ℝ Euc4 = 4 := by simp [Euc4]
  have h2 : Module.finrank ℝ Euc2 = 2 := by simp [Euc2]
  have hle : Module.finrank ℝ (LinearMap.range (fderiv ℝ (chartAt Euc4 (α x) ∘ α) x).toLinearMap) ≤
      Module.finrank ℝ Euc2 :=
    LinearMap.finrank_range_le _
  rw [htop, finrank_top, h4, h2] at hle
  omega

/-- **Simultaneous Self- and Pairwise-Transverse Perturbation of a Finite Family of `SmoothCap4D`s
(`exists_family_transverse_caps_v3`)**:
Given `n` smooth caps `C : ∀ i : Fin n, SmoothCap4D (b_i i)` whose attaching boundaries are pairwise
disjoint and disjoint from all open neighborhoods `V j ⊇ (C j).openInt`, perturbs every `C i` inside
`V i` (fixing an outer collar identically!) into `C' i : SmoothCap4D (b_i i)` such that:
1. Every `C' i` is self-transverse with finitely many self-double points (all in `OpenD2`),
2. Every distinct pair `(C' i, C' j)` (`i ≠ j`) is manifold-transverse on `ClosedD2 × ClosedD2`
   with finitely many intersections. -/
theorem exists_family_transverse_caps_v3
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {n : ℕ} {K_i : Fin n → Set M} {b_i : ∀ i : Fin n, FramedDiskBoundary M (K_i i)}
    (C : ∀ i : Fin n, SmoothCap4D (b_i i))
    (V : Fin n → Set M) (hV_open : ∀ i, IsOpen (V i))
    (hV_sub : ∀ i, (C i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V i)
    (hV_K : ∀ i, Disjoint (V i) (K_i i))
    (hV_bdy : ∀ i j, Disjoint (V i) (Set.range (b_i j).map))
    (hb_pw : Pairwise fun i j : Fin n => Disjoint (Set.range (b_i i).map) (Set.range (b_i j).map)) :
    ∃ (C' : ∀ i : Fin n, SmoothCap4D (b_i i)) (r_col : Fin n → ℝ),
      (∀ i, r_col i < 1) ∧
      (∀ i (p : StandardHandle), r_col i ≤ ‖(p.1 : Euc2)‖ → (C' i).disc.framing p = (C i).disc.framing p) ∧
      (∀ i, (C' i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V i) ∧
      (∀ i, ∀ x ∈ ClosedD2, ∀ y ∈ ClosedD2, x ≠ y →
        IsManifoldTransverseAt 4 (fun u => (C' i).disc.extMap (euc2ProdToEuc4 (u, 0)))
          (fun u => (C' i).disc.extMap (euc2ProdToEuc4 (u, 0))) x y) ∧
      (∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (C' i).disc.core p.1 = (C' i).disc.core p.2}.Finite) ∧
      (∀ i j : Fin n, i ≠ j → ∀ x ∈ ClosedD2, ∀ y ∈ ClosedD2,
        IsManifoldTransverseAt 4 (fun u => (C' i).disc.extMap (euc2ProdToEuc4 (u, 0)))
          (fun u => (C' j).disc.extMap (euc2ProdToEuc4 (u, 0))) x y) ∧
      (∀ i j : Fin n, i ≠ j →
        {p : ClosedD2 × ClosedD2 | (C' i).disc.core p.1 = (C' j).disc.core p.2}.Finite) := by
  classical
  have hind : ∀ k : ℕ, k ≤ n →
      ∃ (Ck : ∀ i : Fin n, SmoothCap4D (b_i i)) (r_col : Fin n → ℝ),
        (∀ i, r_col i < 1) ∧
        (∀ i (p : StandardHandle), r_col i ≤ ‖(p.1 : Euc2)‖ → (Ck i).disc.framing p = (C i).disc.framing p) ∧
        (∀ i, (Ck i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V i) ∧
        (∀ i : Fin n, i.1 < k → ∀ x ∈ ClosedD2, ∀ y ∈ ClosedD2, x ≠ y →
          IsManifoldTransverseAt 4 (fun u => (Ck i).disc.extMap (euc2ProdToEuc4 (u, 0)))
            (fun u => (Ck i).disc.extMap (euc2ProdToEuc4 (u, 0))) x y) ∧
        (∀ i : Fin n, i.1 < k →
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Ck i).disc.core p.1 = (Ck i).disc.core p.2}.Finite) ∧
        (∀ i j : Fin n, i.1 < k → j.1 < k → i ≠ j → ∀ x ∈ ClosedD2, ∀ y ∈ ClosedD2,
          IsManifoldTransverseAt 4 (fun u => (Ck i).disc.extMap (euc2ProdToEuc4 (u, 0)))
            (fun u => (Ck j).disc.extMap (euc2ProdToEuc4 (u, 0))) x y) ∧
        (∀ i j : Fin n, i.1 < k → j.1 < k → i ≠ j →
          {p : ClosedD2 × ClosedD2 | (Ck i).disc.core p.1 = (Ck j).disc.core p.2}.Finite) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨C, fun _ => 0, fun _ => zero_lt_one, fun _ _ _ => rfl, hV_sub,
        fun _ hi => absurd hi (Nat.not_lt_zero _),
        fun _ hi => absurd hi (Nat.not_lt_zero _),
        fun _ _ hi => absurd hi (Nat.not_lt_zero _),
        fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hkn
      obtain ⟨Ck, r_col, hr_lt, hcol, hVk, hself_tr, hself_fin, hpair_tr, hpair_fin⟩ := ih (Nat.le_of_succ_le hkn)
      let i₀ : Fin n := ⟨k, hkn⟩
      let E : Fin k → Euc2 → M := fun l u => (Ck ⟨l.1, lt_trans l.2 hkn⟩).disc.extMap (euc2ProdToEuc4 (u, 0))
      have hE_cd : ∀ l : Fin k, ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (E l) Set.univ := fun l =>
        ((Ck ⟨l.1, lt_trans l.2 hkn⟩).disc.contMDiff_extMap.comp
          (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
      have hE_disj : ∀ l : Fin k, Disjoint (E l '' ClosedD2) (Set.range (b_i i₀).map) := fun l => by
        rw [Set.disjoint_left]
        rintro y ⟨u, hu, rfl⟩ hb
        let j : Fin n := ⟨l.1, lt_trans l.2 hkn⟩
        have hji : j ≠ i₀ := fun h => ne_of_lt l.2 (congrArg Fin.val h)
        let p : StandardHandle := (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hpEq : E l u = (Ck j).disc.framing p := (Ck j).disc.extMap_eq p
        rw [hpEq] at hb
        by_cases hlt : ‖u‖ < 1
        · exact Set.disjoint_left.mp (hV_bdy j i₀) (hVk j ⟨p, mem_ball_zero_iff.mpr hlt, rfl⟩) hb
        · have hu1 : ‖u‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hu) (not_lt.mp hlt)
          let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hu1⟩
          rw [(Ck j).disc.agrees_boundary q] at hb
          exact Set.disjoint_left.mp (hb_pw hji) ⟨q, rfl⟩ hb
      obtain ⟨C_new, r_new, hrnew_lt, hnew_col, hnew_V, hnew_str, hnew_sfin, hnew_Etr, hnew_Efin⟩ :=
        exists_transverse_cap_perturbation (Ck i₀)
          (E := E) (KE := fun _ => ClosedD2) (UE := fun _ => Set.univ)
          (fun _ => isCompact_closedBall _ _) (fun _ => isOpen_univ) (fun _ => subset_univ _)
          hE_cd hE_disj (V i₀) (hV_open i₀) (hVk i₀) (hV_K i₀) (hV_bdy i₀ i₀)
      let Ck' : ∀ i : Fin n, SmoothCap4D (b_i i) := fun i => if h : i = i₀ then h ▸ C_new else Ck i
      let r_col' : Fin n → ℝ := fun i => if i = i₀ then max (r_col i) r_new else r_col i
      have hCk'_i0 : Ck' i₀ = C_new := dif_pos rfl
      have hCk'_ne : ∀ i : Fin n, i ≠ i₀ → Ck' i = Ck i := fun i h => dif_neg h
      have hcore_eq_E : ∀ (l : Fin k) (y : ClosedD2), E l y.1 = (Ck ⟨l.1, lt_trans l.2 hkn⟩).disc.core y := fun l y =>
        (Ck ⟨l.1, lt_trans l.2 hkn⟩).disc.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)
      refine ⟨Ck', r_col',
        fun i => by dsimp only [r_col']; split_ifs; exact max_lt (hr_lt i) hrnew_lt; exact hr_lt i,
        fun i p hp => by
          by_cases h : i = i₀
          · subst h
            have hp1 : r_col i₀ ≤ ‖(p.1 : Euc2)‖ := le_trans (le_max_left _ _) (by simpa [r_col'] using hp)
            have hp2 : r_new ≤ ‖(p.1 : Euc2)‖ := le_trans (le_max_right _ _) (by simpa [r_col'] using hp)
            rw [hCk'_i0, hnew_col p hp2, hcol i₀ p hp1]
          · rw [hCk'_ne i h]; exact hcol i p (by simpa [r_col', h] using hp),
        fun i => by
          by_cases h : i = i₀
          · subst h; rw [hCk'_i0]; exact hnew_V
          · rw [hCk'_ne i h]; exact hVk i,
        fun i hi => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · have hne : i ≠ i₀ := fun h => ne_of_lt hlt (congrArg Fin.val h)
            rw [hCk'_ne i hne]; exact hself_tr i hlt
          · have h : i = i₀ := Fin.ext heq; subst h; rw [hCk'_i0]; exact hnew_str,
        fun i hi => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · have hne : i ≠ i₀ := fun h => ne_of_lt hlt (congrArg Fin.val h)
            rw [hCk'_ne i hne]; exact hself_fin i hlt
          · have h : i = i₀ := Fin.ext heq; subst h; rw [hCk'_i0]; exact hnew_sfin,
        fun i j hi hj hne x hx y hy => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hieq
          · have hine : i ≠ i₀ := fun h => ne_of_lt hilt (congrArg Fin.val h)
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
            · have hjne : j ≠ i₀ := fun h => ne_of_lt hjlt (congrArg Fin.val h)
              rw [hCk'_ne i hine, hCk'_ne j hjne]; exact hpair_tr i j hilt hjlt hne x hx y hy
            · have hj0 : j = i₀ := Fin.ext hjeq; subst hj0
              rw [hCk'_ne i hine, hCk'_i0]
              exact isManifoldTransverseAt_symm_2_4_v3 (hnew_Etr ⟨i.1, hilt⟩ y hy x hx)
          · have hi0 : i = i₀ := Fin.ext hieq; subst hi0
            have hjlt : j.1 < k := by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
              · exact hlt
              · exact absurd (Fin.ext heq.symm) hne
            have hjne : j ≠ i₀ := Ne.symm hne
            rw [hCk'_i0, hCk'_ne j hjne]
            exact hnew_Etr ⟨j.1, hjlt⟩ x hx y hy,
        fun i j hi hj hne => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hieq
          · have hine : i ≠ i₀ := fun h => ne_of_lt hilt (congrArg Fin.val h)
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
            · have hjne : j ≠ i₀ := fun h => ne_of_lt hjlt (congrArg Fin.val h)
              rw [hCk'_ne i hine, hCk'_ne j hjne]; exact hpair_fin i j hilt hjlt hne
            · have hj0 : j = i₀ := Fin.ext hjeq; subst hj0
              rw [hCk'_ne i hine, hCk'_i0]
              have hfin := hnew_Efin ⟨i.1, hilt⟩
              have hinj : Function.Injective (fun p : ClosedD2 × ClosedD2 => (p.2, p.1.1)) := fun p q h => by
                cases p; cases q; simp only [Prod.mk.injEq] at h; exact Prod.ext (Subtype.ext h.2) h.1
              refine (hfin.preimage hinj.injOn).subset ?_
              rintro ⟨x, y⟩ hEq
              exact ⟨x.2, hEq.symm.trans (hcore_eq_E ⟨i.1, hilt⟩ x).symm⟩
          · have hi0 : i = i₀ := Fin.ext hieq; subst hi0
            have hjlt : j.1 < k := by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
              · exact hlt
              · exact absurd (Fin.ext heq.symm) hne
            have hjne : j ≠ i₀ := Ne.symm hne
            rw [hCk'_i0, hCk'_ne j hjne]
            have hfin := hnew_Efin ⟨j.1, hjlt⟩
            have hinj : Function.Injective (fun p : ClosedD2 × ClosedD2 => (p.1, p.2.1)) := fun p q h => by
              cases p; cases q; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Subtype.ext h.2)
            refine (hfin.preimage hinj.injOn).subset ?_
            rintro ⟨x, y⟩ hEq
            exact ⟨y.2, hEq.trans (hcore_eq_E ⟨j.1, hjlt⟩ y).symm⟩⟩
  obtain ⟨C', r_col, hr_lt, hcol, hV', hstr, hsfin, hptr, hpfin⟩ := hind n le_rfl
  exact ⟨C', r_col, hr_lt, hcol, hV',
    fun i => hstr i i.2, fun i => hsfin i i.2,
    fun i j hne => hptr i j i.2 j.2 hne, fun i j hne => hpfin i j i.2 j.2 hne⟩


end SimultaneousTransversality
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_family_transverse_caps_v3
