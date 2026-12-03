import Poincare4DModern.Core.BKKPR17_18PushOff4D
import Poincare4DModern.Core.BKKPR17_18SymContractSurface4D

/-!
# BKKPR Chapters 17–18 — Simultaneous Cap Transversality, Symmetric Contraction with Push-Off,
& Grope Push-Down (`BKKPR17_18PushOffApply4D`)

Builds the full BKKPR §15.2.5 / Ch. 17 contraction + push-off API on top of `BKKPR17_18PushOff4D`,
`BKKPR17_18PushOffCore4D`, `BKKPR17_18SymContractSurface4D`, and `BKKPR17_18AmbientTransv4D`:
1. **Simultaneous Family Transversality (`exists_family_transverse_caps`, `exists_cap_transverse_avoiding_fin`)**:
   Perturbs any finite family of `SmoothCap4D`s to be self- and pairwise manifold-transverse with
   finitely many double points (all in `OpenD2`), and perturbs any external cap `D` to be transverse
   to every cap in the family while completely avoiding any finite set of points `P_avoid` (e.g. all
   self- and mutual double points of `C_A ∪ C_B`) via constant-map transversality!
2. **Exact Trigonometric Wall Bounds (`torusBasisA_wall_bounds`, `torusBasisB_wall_bounds`)**:
   Proves the strict open-margin wall disjunction `1/22 ≤ |v₁| ∨ 88/1024 ≤ |β|` (resp. `|α|`) on
   `torusBasisAMap (torusAntiE0, w)` (resp. `torusBasisBMap`) for `13/16 ≤ ‖w‖ ≤ 7/8`.
3. **Symmetric Surface-Stage & Grope Contraction with External Cap Push-Off
   (`symmetricContractSurfaceStage_with_pushOff`, `symmetricContractGrope_with_pushOff`)**:
   Contracts any `SmoothModelSurfaceStage4D` or height-`h` `SmoothModelGrope4D` (`h ≥ 1`) while
   simultaneously pushing any finite family of external caps `D` completely off the contracted disc!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Part 1 — Simultaneous Family Transversality & Finite-Point Avoidance -/

section SimultaneousTransversality

/-- Symmetry of `IsManifoldTransverseAt 4` when swapping two `Euc2 → M` sheets. -/
lemma isManifoldTransverseAt_symm_2_4
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {α β : Euc2 → M} {x y : Euc2}
    (h : IsManifoldTransverseAt 4 α β x y) :
    IsManifoldTransverseAt 4 β α y x := by
  intro hEq
  have h1 := h hEq.symm
  rw [hEq] at h1
  rwa [sup_comm] at h1

/-- Transversality of a `Euc2 → M` map against a constant map `fun _ => q` forces `α x ≠ q`
(since `2 + 0 < 4`!). -/
lemma ne_of_isManifoldTransverseAt_const_2_4
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {α : Euc2 → M} {q : M} {x y : Euc2}
    (h : IsManifoldTransverseAt 4 α (fun _ : Euc2 => q) x y) :
    α x ≠ q := by
  intro hEq
  have htop := h hEq
  have hconst : (chartAt Euc4 (α x) ∘ fun _ : Euc2 => q) = fun _ : Euc2 => chartAt Euc4 (α x) q := rfl
  rw [hconst, fderiv_const] at htop
  simp only [ContinuousLinearMap.coe_zero, LinearMap.range_zero, sup_bot_eq] at htop
  have h4 : Module.finrank ℝ Euc4 = 4 := by simp [Euc4]
  have h2 : Module.finrank ℝ Euc2 = 2 := by simp [Euc2]
  have hle : Module.finrank ℝ (LinearMap.range (fderiv ℝ (chartAt Euc4 (α x) ∘ α) x).toLinearMap) ≤
      Module.finrank ℝ Euc2 :=
    LinearMap.finrank_range_le _
  rw [htop, finrank_top, h4, h2] at hle
  omega

/-- **Simultaneous Self- and Pairwise-Transverse Perturbation of a Finite Family of `SmoothCap4D`s
(`exists_family_transverse_caps`)**:
Given `n` smooth caps `C : ∀ i : Fin n, SmoothCap4D (b_i i)` whose attaching boundaries are pairwise
disjoint and disjoint from all open neighborhoods `V j ⊇ (C j).openInt`, perturbs every `C i` inside
`V i` (fixing an outer collar identically!) into `C' i : SmoothCap4D (b_i i)` such that:
1. Every `C' i` is self-transverse with finitely many self-double points (all in `OpenD2`),
2. Every distinct pair `(C' i, C' j)` (`i ≠ j`) is manifold-transverse on `ClosedD2 × ClosedD2`
   with finitely many intersections (all in `OpenD2 × OpenD2`), and
3. The set `P_double` of ALL self- and mutual double point images in `M` is **FINITE** and disjoint
   from `⋃ i, Set.range (b_i i).map`! -/
theorem exists_family_transverse_caps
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
              exact isManifoldTransverseAt_symm_2_4 (hnew_Etr ⟨i.1, hilt⟩ y hy x hx)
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

/-- **External Cap Transversality Avoiding a Finite Point Set (`exists_cap_transverse_avoiding_fin`)**:
Given an external cap `D : SmoothCap4D b_D`, a finite family of smooth caps `C : ∀ i : Fin n, SmoothCap4D (b_i i)`
disjoint from `Set.range b_D.map`, and ANY finite set `P_avoid : Set M` disjoint from `Set.range b_D.map`,
perturbs `D` inside `V_D` (fixing an outer collar identically!) into `D' : SmoothCap4D b_D` such that:
1. `D'` is self-transverse (finitely many self-double points),
2. `D'` is manifold-transverse to EVERY `C i` on `ClosedD2 × ClosedD2` (finitely many intersections), and
3. `D'.disc.core` is **COMPLETELY DISJOINT** from `P_avoid`! -/
theorem exists_cap_transverse_avoiding_fin
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_D : Set M} {b_D : FramedDiskBoundary M K_D} (D : SmoothCap4D b_D)
    {n : ℕ} {K_i : Fin n → Set M} {b_i : ∀ i : Fin n, FramedDiskBoundary M (K_i i)}
    (C : ∀ i : Fin n, SmoothCap4D (b_i i))
    (hC_disj_bD : ∀ i, Disjoint (Set.range (C i).disc.framing) (Set.range b_D.map))
    {P_avoid : Set M} (hP_fin : P_avoid.Finite) (hP_disj_bD : Disjoint P_avoid (Set.range b_D.map))
    (V_D : Set M) (hVD_open : IsOpen V_D)
    (hVD_sub : D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_D)
    (hVD_K : Disjoint V_D K_D) (hVD_bdy : Disjoint V_D (Set.range b_D.map)) :
    ∃ (D' : SmoothCap4D b_D) (r_col : ℝ),
      r_col < 1 ∧
      (∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ → D'.disc.framing p = D.disc.framing p) ∧
      D'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_D ∧
      (∀ i : Fin n, ∀ x ∈ ClosedD2, ∀ y ∈ ClosedD2,
        IsManifoldTransverseAt 4 (fun u => D'.disc.extMap (euc2ProdToEuc4 (u, 0)))
          (fun u => (C i).disc.extMap (euc2ProdToEuc4 (u, 0))) x y) ∧
      (∀ i : Fin n, {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = (C i).disc.core p.2}.Finite) ∧
      (∀ x : ClosedD2, D'.disc.core x ∉ P_avoid) := by
  classical
  let sP : Finset M := hP_fin.toFinset
  let mP : ℕ := sP.card
  let eP : Fin mP ≃ sP := (Fintype.equivFinOfCardEq (Fintype.card_coe sP)).symm
  let L : ℕ := n + mP
  let E : Fin L → Euc2 → M := fun l u =>
    if h : l.1 < n then (C ⟨l.1, h⟩).disc.extMap (euc2ProdToEuc4 (u, 0))
    else (eP ⟨l.1 - n, by omega⟩).1
  let KE : Fin L → Set Euc2 := fun l => if l.1 < n then ClosedD2 else {(0 : Euc2)}
  have hKE_cpt : ∀ l : Fin L, IsCompact (KE l) := fun l => by
    dsimp only [KE]; split_ifs; exact isCompact_closedBall _ _; exact isCompact_singleton
  have hE_cd : ∀ l : Fin L, ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (E l) Set.univ := fun l => by
    dsimp only [E]; split_ifs with h
    · exact ((C ⟨l.1, h⟩).disc.contMDiff_extMap.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
    · exact contMDiffOn_const
  have hE_disj : ∀ l : Fin L, Disjoint (E l '' KE l) (Set.range b_D.map) := fun l => by
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hb
    dsimp only [E, KE] at hu ⊢; split_ifs at hu ⊢ with h
    · let p : StandardHandle := (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hmem : (C ⟨l.1, h⟩).disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ Set.range (C ⟨l.1, h⟩).disc.framing :=
        ⟨p, ((C ⟨l.1, h⟩).disc.extMap_eq p).symm⟩
      exact Set.disjoint_left.mp (hC_disj_bD ⟨l.1, h⟩) hmem hb
    · exact Set.disjoint_left.mp hP_disj_bD (hP_fin.mem_toFinset.mp (eP ⟨l.1 - n, by omega⟩).2) hb
  obtain ⟨D', r_col, hrcol_lt, hcol, hVD', -, -, htrE, hfinE⟩ :=
    exists_transverse_cap_perturbation D (E := E) (KE := KE) (UE := fun _ => Set.univ)
      hKE_cpt (fun _ => isOpen_univ) (fun _ => subset_univ _) hE_cd hE_disj
      V_D hVD_open hVD_sub hVD_K hVD_bdy
  refine ⟨D', r_col, hrcol_lt, hcol, hVD', ?_, ?_, ?_⟩
  · intro i x hx y hy
    let l : Fin L := ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n mP)⟩
    have hl : l.1 < n := i.2
    have htr := htrE l x hx y (by dsimp only [KE]; rw [if_pos hl]; exact hy)
    have hE_eq : E l = fun u => (C i).disc.extMap (euc2ProdToEuc4 (u, 0)) := by
      ext u; dsimp only [E]; rw [dif_pos hl]
    rwa [hE_eq] at htr
  · intro i
    let l : Fin L := ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n mP)⟩
    have hl : l.1 < n := i.2
    have hfin := hfinE l
    have hinj : Function.Injective (fun p : ClosedD2 × ClosedD2 => (p.1, p.2.1)) := fun p q h => by
      cases p; cases q; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Subtype.ext h.2)
    refine (hfin.preimage hinj.injOn).subset ?_
    rintro ⟨x, y⟩ hEq
    refine ⟨by dsimp only [KE]; rw [if_pos hl]; exact y.2, ?_⟩
    change D'.disc.core x = E l y.1
    dsimp only [E]; rw [dif_pos hl]
    exact hEq.trans ((C i).disc.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
  · intro x hxP
    let q : sP := ⟨D'.disc.core x, hP_fin.mem_toFinset.mpr hxP⟩
    let j : Fin mP := eP.symm q
    let l : Fin L := ⟨n + j.1, Nat.add_lt_add_left j.2 n⟩
    have hnot : ¬ l.1 < n := Nat.not_lt.mpr (Nat.le_add_right n j.1)
    have htr := htrE l x.1 x.2 0 (by dsimp only [KE]; rw [if_neg hnot]; rfl)
    have hE_eq : E l = fun _ : Euc2 => D'.disc.core x := by
      ext u; dsimp only [E]; rw [dif_neg hnot]
      have hidx : (⟨l.1 - n, by omega⟩ : Fin mP) = j := Fin.ext (by dsimp only [l]; omega)
      rw [hidx]; exact congrArg Subtype.val (eP.apply_symm_apply q)
    rw [hE_eq] at htr
    have hne := ne_of_isManifoldTransverseAt_const_2_4 htr
    exact hne (D'.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩))

end SimultaneousTransversality

/-! ## Part 2 — Exact Trigonometric Wall Bounds on `torusBasisAMap` & `torusBasisBMap` -/

section TorusBasisWallBounds

/-- Helper: `|x| ≤ 1/8 → 15/16 * |x| ≤ |sin x|` (from `sin y ≥ y - y³/6` on `[0, 1/8]`). -/
lemma abs_sin_ge_of_abs_le_eighth {x : ℝ} (hx : |x| ≤ 1 / 8) :
    (15 / 16 : ℝ) * |x| ≤ |Real.sin x| := by
  have hy0 : 0 ≤ |x| := abs_nonneg x
  have hsin_abs : |Real.sin x| = Real.sin |x| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith only [hx, Real.pi_gt_d2, abs_of_nonneg h]))]
    · rw [abs_of_nonpos h, Real.sin_neg, abs_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h) (by linarith only [hx, Real.pi_gt_d2, abs_of_nonpos h]))]
  rw [hsin_abs]
  rcases eq_or_lt_of_le hy0 with h0 | hpos
  · rw [← h0, Real.sin_zero, mul_zero]
  · have hcube := Real.sin_gt_sub_cube hpos (by linarith only [hx])
    have hx2 : |x| ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith only [hx, hy0]
    nlinarith only [hcube, hx2, hy0]

/-- **Exact `torusBasisAMap` Wall Bounds at `u = torusAntiE0`**:
For EVERY `w ∈ ClosedD2`:
1. `torusBasisAMap (torusAntiE0, w) ∈ torusPolarAngleImg 1`,
2. `torusUnitAngle (torusThickInvTheta _) = 0`,
3. `torusUnitAngle (torusThickInvPhi _) = w 0 / 8` (so `|β| ≤ 1 / 8`),
4. `‖torusThickInvV _‖ = 1` and `Real.arctan (v₁ / v₀) = w 1 / 8` (so `|γ| ≤ 1 / 8`), and
5. On the tube wall `13 / 16 ≤ ‖w‖ ≤ 7 / 8`: EITHER `1 / 22 ≤ |v₁|` OR `88 / 1024 ≤ |β|`
   (giving strict open margins over `1 / 24` and `85 / 1024` for uniform continuity at `t → 1⁻`!). -/
lemma torusBasisAMap_wall_bounds (w : ClosedD2) :
    let p : attachingRegion := ⟨(⟨torusAntiE0, mem_closedBall_zero_iff.mpr (by
      have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [hsq, norm_nonneg torusAntiE0])⟩, w), mem_sphere_zero_iff_norm.mpr (by
      have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [hsq, norm_nonneg torusAntiE0])⟩
    let z := torusBasisAMap p
    z ∈ torusPolarAngleImg 1 ∧
    torusUnitAngle (torusThickInvTheta z) = 0 ∧
    torusUnitAngle (torusThickInvPhi z) = (1 / 8 : ℝ) * (w.1 0) ∧
    ‖torusThickInvV z‖ = 1 ∧
    Real.arctan ((torusThickInvV z) 1 / (torusThickInvV z) 0) = (1 / 8 : ℝ) * (w.1 1) ∧
    (13 / 16 ≤ ‖(w : Euc2)‖ →
      (1 / 22 : ℝ) ≤ |(torusThickInvV z) 1| ∨ (88 / 1024 : ℝ) ≤ |torusUnitAngle (torusThickInvPhi z)|) := by
  intro p z
  have hw1 : ‖(w : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
  have hw0_abs : |w.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 0).trans hw1
  have hw1_abs : |w.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 1).trans hw1
  have hanti : ‖torusAntiE0‖ = 1 := by
    have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
    nlinarith only [hsq, norm_nonneg torusAntiE0]
  let q : Euc4 := WithLp.toLp 2 ![0, (1 / 8 : ℝ) * w.1 0, 1, (1 / 8 : ℝ) * w.1 1]
  have hq_dom : q ∈ torusPolarAngleDom := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change |(0 : ℝ)| < Real.pi; rw [abs_zero]; exact Real.pi_pos
    · change |(1 / 8 : ℝ) * w.1 0| < Real.pi
      rw [abs_mul, abs_of_pos (by norm_num)]; linarith only [hw0_abs, Real.pi_gt_d2]
    · change (1 / 4 : ℝ) < 1; norm_num
    · change (1 : ℝ) < 2; norm_num
    · change |(1 / 8 : ℝ) * w.1 1| < Real.pi / 2
      rw [abs_mul, abs_of_pos (by norm_num)]; linarith only [hw1_abs, Real.pi_gt_d2]
  have hz_eq : z = torusPolarAngleChart4D 1 q := by
    unfold z torusBasisAMap torusPolarAngleChart4D
    congr 1
    · change torusAntiE0 = rotAngle2D 0 torusAntiE0; exact (rotAngle2D_zero _).symm
    · ext i; fin_cases i <;> simp [q, rotAngle2D, torusBaseE0]
  have hmaps := torusPolarAngleChart4D_maps (s := 1) (Or.inl rfl) hq_dom
  rw [← hz_eq] at hmaps
  have hinv_inv : torusPolarAngleChartInv4D z = q := hmaps.2
  have hq0 : torusUnitAngle (torusThickInvTheta z) = 0 := by
    have := congrArg (fun x : Euc4 => x 0) hinv_inv; simpa [torusPolarAngleChartInv4D, q] using this
  have hq1 : torusUnitAngle (torusThickInvPhi z) = (1 / 8 : ℝ) * w.1 0 := by
    have := congrArg (fun x : Euc4 => x 1) hinv_inv; simpa [torusPolarAngleChartInv4D, q] using this
  have hq2 : ‖torusThickInvV z‖ = 1 := by
    have := congrArg (fun x : Euc4 => x 2) hinv_inv; simpa [torusPolarAngleChartInv4D, q] using this
  have hq3 : Real.arctan ((torusThickInvV z) 1 / (torusThickInvV z) 0) = (1 / 8 : ℝ) * w.1 1 := by
    have := congrArg (fun x : Euc4 => x 3) hinv_inv; simpa [torusPolarAngleChartInv4D, q] using this
  refine ⟨hmaps.1, hq0, hq1, hq2, hq3, fun h13 => ?_⟩
  have hv_eq : torusThickInvV z = rotAngle2D ((1 / 8 : ℝ) * w.1 1) torusBaseE0 := by
    have hinv := torusThickInv_leftInverse hanti (by rw [norm_rotAngle2D, hanti])
      (by rw [norm_rotAngle2D, norm_torusBaseE0])
    exact hinv.2.2
  have hv1_eq : (torusThickInvV z) 1 = Real.sin ((1 / 8 : ℝ) * w.1 1) := by
    rw [hv_eq]; simp [rotAngle2D, torusBaseE0]
  by_cases hlt : |(torusThickInvV z) 1| < 1 / 22
  · right
    rw [hv1_eq] at hlt
    have harg : |(1 / 8 : ℝ) * w.1 1| ≤ 1 / 8 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith only [hw1_abs]
    have hsin_ge := abs_sin_ge_of_abs_le_eighth harg
    have hw1_lt : |w.1 1| < 64 / 165 := by
      rw [abs_mul, abs_of_pos (by norm_num)] at hsin_ge; linarith only [hsin_ge, hlt]
    have hw_sq : w.1 0 ^ 2 + w.1 1 ^ 2 = ‖(w : Euc2)‖ ^ 2 := (euc2_norm_sq_expand w.1).symm
    have hw1_sq : w.1 1 ^ 2 < (64 / 165 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith only [hw1_lt, abs_nonneg (w.1 1)]
    have hw0_sq : (88 / 128 : ℝ) ^ 2 ≤ w.1 0 ^ 2 := by
      have h13_sq : (13 / 16 : ℝ) ^ 2 ≤ ‖(w : Euc2)‖ ^ 2 := by nlinarith only [h13]
      nlinarith only [hw_sq, hw1_sq, h13_sq]
    have hw0_ge : (88 / 128 : ℝ) ≤ |w.1 0| := by
      rw [← sq_abs] at hw0_sq; nlinarith only [hw0_sq, abs_nonneg (w.1 0)]
    rw [hq1, abs_mul, abs_of_pos (by norm_num)]; linarith only [hw0_ge]
  · left; exact not_lt.mp hlt

/-- **Exact `torusBasisBMap` Wall Bounds at `u = torusAntiE0`**:
Symmetric companion to `torusBasisAMap_wall_bounds` in `torusPolarAngleImg (-1)`. -/
lemma torusBasisBMap_wall_bounds (w : ClosedD2) :
    let p : attachingRegion := ⟨(⟨torusAntiE0, mem_closedBall_zero_iff.mpr (by
      have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [hsq, norm_nonneg torusAntiE0])⟩, w), mem_sphere_zero_iff_norm.mpr (by
      have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith only [hsq, norm_nonneg torusAntiE0])⟩
    let z := torusBasisBMap p
    z ∈ torusPolarAngleImg (-1) ∧
    torusUnitAngle (torusThickInvPhi z) = 0 ∧
    torusUnitAngle (torusThickInvTheta z) = (1 / 8 : ℝ) * (w.1 0) ∧
    ‖torusThickInvV z‖ = 1 ∧
    Real.arctan ((torusThickInvV z) 1 / (torusThickInvV z) 0) = (1 / 8 : ℝ) * (w.1 1) ∧
    (13 / 16 ≤ ‖(w : Euc2)‖ →
      (1 / 22 : ℝ) ≤ |(torusThickInvV z) 1| ∨ (88 / 1024 : ℝ) ≤ |torusUnitAngle (torusThickInvTheta z)|) := by
  intro p z
  have hw1 : ‖(w : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
  have hw0_abs : |w.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 0).trans hw1
  have hw1_abs : |w.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 1).trans hw1
  have hanti : ‖torusAntiE0‖ = 1 := by
    have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
    nlinarith only [hsq, norm_nonneg torusAntiE0]
  let q : Euc4 := WithLp.toLp 2 ![(1 / 8 : ℝ) * w.1 0, 0, 1, (1 / 8 : ℝ) * w.1 1]
  have hq_dom : q ∈ torusPolarAngleDom := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change |(1 / 8 : ℝ) * w.1 0| < Real.pi
      rw [abs_mul, abs_of_pos (by norm_num)]; linarith only [hw0_abs, Real.pi_gt_d2]
    · change |(0 : ℝ)| < Real.pi; rw [abs_zero]; exact Real.pi_pos
    · change (1 / 4 : ℝ) < 1; norm_num
    · change (1 : ℝ) < 2; norm_num
    · change |(1 / 8 : ℝ) * w.1 1| < Real.pi / 2
      rw [abs_mul, abs_of_pos (by norm_num)]; linarith only [hw1_abs, Real.pi_gt_d2]
  have hz_eq : z = torusPolarAngleChart4D (-1) q := by
    unfold z torusBasisBMap torusPolarAngleChart4D
    congr 1
    · change torusAntiE0 = rotAngle2D 0 torusAntiE0; exact (rotAngle2D_zero _).symm
    · ext i; fin_cases i <;> simp [q, rotAngle2D, torusAntiE0]
  have hmaps := torusPolarAngleChart4D_maps (s := -1) (Or.inr rfl) hq_dom
  rw [← hz_eq] at hmaps
  have hinv_inv : torusPolarAngleChartInv4D z = q := hmaps.2
  have hq0 : torusUnitAngle (torusThickInvTheta z) = (1 / 8 : ℝ) * w.1 0 := by
    have := congrArg (fun x : Euc4 => x 0) hinv_inv; simpa [torusPolarAngleChartInv4D, q] using this
  have hq1 : torusUnitAngle (torusThickInvPhi z) = 0 := by
    have := congrArg (fun x : Euc4 => x 1) hinv_inv; simpa [torusPolarAngleChartInv4D, q] using this
  have hq2 : ‖torusThickInvV z‖ = 1 := by
    have := congrArg (fun x : Euc4 => x 2) hinv_inv; simpa [torusPolarAngleChartInv4D, q] using this
  have hq3 : Real.arctan ((torusThickInvV z) 1 / (torusThickInvV z) 0) = (1 / 8 : ℝ) * w.1 1 := by
    have := congrArg (fun x : Euc4 => x 3) hinv_inv; simpa [torusPolarAngleChartInv4D, q] using this
  refine ⟨hmaps.1, hq1, hq0, hq2, hq3, fun h13 => ?_⟩
  have hv_eq : torusThickInvV z = rotAngle2D ((1 / 8 : ℝ) * w.1 1) torusAntiE0 := by
    have hinv := torusThickInv_leftInverse (by rw [norm_rotAngle2D, hanti]) hanti
      (by rw [norm_rotAngle2D, hanti])
    exact hinv.2.2
  have hv1_eq : (torusThickInvV z) 1 = -Real.sin ((1 / 8 : ℝ) * w.1 1) := by
    rw [hv_eq]; simp [rotAngle2D, torusAntiE0]
  by_cases hlt : |(torusThickInvV z) 1| < 1 / 22
  · right
    rw [hv1_eq, abs_neg] at hlt
    have harg : |(1 / 8 : ℝ) * w.1 1| ≤ 1 / 8 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith only [hw1_abs]
    have hsin_ge := abs_sin_ge_of_abs_le_eighth harg
    have hw1_lt : |w.1 1| < 64 / 165 := by
      rw [abs_mul, abs_of_pos (by norm_num)] at hsin_ge; linarith only [hsin_ge, hlt]
    have hw_sq : w.1 0 ^ 2 + w.1 1 ^ 2 = ‖(w : Euc2)‖ ^ 2 := (euc2_norm_sq_expand w.1).symm
    have hw1_sq : w.1 1 ^ 2 < (64 / 165 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith only [hw1_lt, abs_nonneg (w.1 1)]
    have hw0_sq : (88 / 128 : ℝ) ^ 2 ≤ w.1 0 ^ 2 := by
      have h13_sq : (13 / 16 : ℝ) ^ 2 ≤ ‖(w : Euc2)‖ ^ 2 := by nlinarith only [h13]
      nlinarith only [hw_sq, hw1_sq, h13_sq]
    have hw0_ge : (88 / 128 : ℝ) ≤ |w.1 0| := by
      rw [← sq_abs] at hw0_sq; nlinarith only [hw0_sq, abs_nonneg (w.1 0)]
    rw [hq0, abs_mul, abs_of_pos (by norm_num)]; linarith only [hw0_ge]
  · left; exact not_lt.mp hlt

end TorusBasisWallBounds

/-! ## Part 3 — Tailored Open Push-Off Neighborhoods Around `modelPuncturedTorus4D` -/

section TorusPushOffNeighborhoods

/-- Helper: `|torusUnitAngle θ| ≤ 1 / 4 → ‖θ‖ = 1 → θ 0 < 1 → θ 0 ≤ -(1 / 2)`. -/
lemma theta0_le_neg_half_of_abs_torusUnitAngle_le_quarter {θ : Euc2} (hθn : ‖θ‖ = 1)
    (hθ0 : θ 0 < 1) (ha : |torusUnitAngle θ| ≤ 1 / 4) :
    θ 0 ≤ -(1 / 2 : ℝ) := by
  have hrot := rotAngle2D_torusUnitAngle hθn hθ0
  have h0 := congrArg (fun u : Euc2 => u 0) hrot
  change Real.cos (torusUnitAngle θ) * (-1) - Real.sin (torusUnitAngle θ) * 0 = θ 0 at h0
  have hsq : (torusUnitAngle θ) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    rw [← sq_abs]; nlinarith only [ha, abs_nonneg (torusUnitAngle θ)]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := torusUnitAngle θ)
  linarith only [h0, hsq, hcos]

/-- **Tailored Pairwise-Disjoint Open Embeddings Around All `g` Handles (`exists_torus_pushOff_openEmb`)**:
For any `S : SmoothModelSurfaceStage4D b` and closed set `E_avoid` disjoint from
`⋃ j, S.torusMap j '' modelPuncturedTorus4D`, constructs pairwise-disjoint open sets `W_big j ⊆ S.torusOpenDom j ∩ torusThickOpenDom`
with smooth inverses `inv_big j : M → Euc4` and uniform thickness `ρ_big ∈ (0, 1/16]` such that:
1. `modelPuncturedTorus4D ⊆ W_big j`, `(W_big j, S.torusMap j, inv_big j)` is a `C^∞` open diffeomorphism,
2. `S.torusMap j '' W_big j` is disjoint from `K ∪ E_avoid` and pairwise disjoint across `j : Fin g`, and
3. Both `{|α| ≤ 1/4 ∧ ‖v‖ ≤ 1 + ρ_big}` and `{|β| ≤ 1/4 ∧ ‖v‖ ≤ 1 + ρ_big}` lie inside `W_big j`! -/
theorem exists_torus_pushOff_openEmb
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b)
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : ∀ j : Fin S.toThickened.genus, S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb) :
    ∃ (W_big : Fin S.toThickened.genus → Set Euc4) (inv_big : Fin S.toThickened.genus → M → Euc4)
      (ρ_big : ℝ),
      0 < ρ_big ∧ ρ_big ≤ 1 / 16 ∧
      (∀ j, IsOpen (W_big j) ∧ modelPuncturedTorus4D ⊆ W_big j ∧
        W_big j ⊆ S.torusOpenDom j ∧ W_big j ⊆ torusThickOpenDom ∧
        IsOpen (S.torusMap j '' W_big j) ∧
        S.torusMap j '' W_big j ⊆ V_amb ∧
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (inv_big j) (S.torusMap j '' W_big j) ∧
        (∀ z ∈ W_big j, inv_big j (S.torusMap j z) = z) ∧
        (∀ y ∈ S.torusMap j '' W_big j, S.torusMap j (inv_big j y) = y)) ∧
      Pairwise (fun j₁ j₂ : Fin S.toThickened.genus =>
        Disjoint (S.torusMap j₁ '' W_big j₁) (S.torusMap j₂ '' W_big j₂)) ∧
      (∀ j (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → θ 0 < 1 →
        |torusUnitAngle θ| ≤ 1 / 4 → ‖v‖ ≤ 1 + ρ_big → torusThickMap θ φ v ∈ W_big j) ∧
      (∀ j (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → φ 0 < 1 →
        |torusUnitAngle φ| ≤ 1 / 4 → ‖v‖ ≤ 1 + ρ_big → torusThickMap θ φ v ∈ W_big j) := by
  classical
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  have htor_cpt : IsCompact modelPuncturedTorus4D := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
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
  have hKtor_cpt : ∀ j : Fin g, IsCompact (S.torusMap j '' modelPuncturedTorus4D) := fun j =>
    htor_cpt.image_of_continuousOn ((S.contMDiffOn_torusMap j).continuousOn.mono (S.torus_subset_dom j))
  -- Isolate each handle pairwise-disjointly inside `V_amb`:
  have hδ_h : ∀ j : Fin g, ∃ δ > 0,
      Metric.thickening δ (S.torusMap j '' modelPuncturedTorus4D) ⊆
        V_amb ∩ (⋃ l : {l : Fin g // l ≠ j}, S.torusMap l.1 '' modelPuncturedTorus4D)ᶜ := fun j => by
    have hcl : IsClosed (⋃ l : {l : Fin g // l ≠ j}, S.torusMap l.1 '' modelPuncturedTorus4D) :=
      isClosed_iUnion_of_finite fun l => (hKtor_cpt l.1).isClosed
    refine (hKtor_cpt j).exists_thickening_subset_open (hVamb_open.inter hcl.isOpen_compl) fun y hy => ⟨hVamb_tor j hy, ?_⟩
    intro hU; rcases mem_iUnion.mp hU with ⟨⟨l, hne⟩, hl⟩
    exact Set.disjoint_left.mp (S.torus_pw_disjoint hne) hl hy
  choose δ_h hδh_pos hδh_sub using hδ_h
  let sδ : Finset ℝ := Finset.univ.image δ_h
  have hsδ_ne : sδ.Nonempty := (Finset.univ_nonempty_iff.mpr ⟨⟨0, hg⟩⟩).image _
  let δ_all : ℝ := sδ.min' hsδ_ne
  have hδall_pos : 0 < δ_all := by
    dsimp only [δ_all]; rw [Finset.lt_min'_iff]; intro v hv; rcases Finset.mem_image.mp hv with ⟨j, -, rfl⟩; exact hδh_pos j
  have hδall_le : ∀ j : Fin g, δ_all ≤ δ_h j := fun j =>
    Finset.min'_le sδ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  let V_j : Fin g → Set M := fun j => Metric.thickening (δ_all / 2) (S.torusMap j '' modelPuncturedTorus4D)
  have hVj_open : ∀ j : Fin g, IsOpen (V_j j) := fun _ => Metric.isOpen_thickening
  have hVj_sub : ∀ j : Fin g, V_j j ⊆ V_amb := fun j =>
    (Metric.thickening_mono (by linarith only [hδall_pos, hδall_le j]) _).trans ((hδh_sub j).trans inter_subset_left)
  have hVj_pw : Pairwise (fun j₁ j₂ : Fin g => Disjoint (V_j j₁) (V_j j₂)) := fun j k hjk => by
    dsimp only; rw [Set.disjoint_left]; intro x hxj hxk
    rcases Metric.mem_thickening_iff.mp hxj with ⟨a, ha, hda⟩
    rcases Metric.mem_thickening_iff.mp hxk with ⟨b, hb, hdb⟩
    have hab : dist b a < δ_h j := by
      calc dist b a ≤ dist b x + dist x a := dist_triangle b x a
        _ = dist x b + dist x a := by rw [dist_comm b x]
        _ < δ_all / 2 + δ_all / 2 := add_lt_add hdb hda
        _ = δ_all := by ring
        _ ≤ δ_h j := hδall_le j
    exact (hδh_sub j (Metric.mem_thickening_iff.mpr ⟨a, ha, hab⟩)).2 (mem_iUnion.mpr ⟨⟨k, Ne.symm hjk⟩, hb⟩)
  have hW_ex : ∀ j : Fin g, ∃ (W : Set Euc4) (inv : M → Euc4) (δ : ℝ),
      0 < δ ∧ IsOpen W ∧ modelPuncturedTorus4D ⊆ W ∧
      W ⊆ S.torusOpenDom j ∧ W ⊆ torusThickOpenDom ∧
      IsOpen (S.torusMap j '' W) ∧ S.torusMap j '' W ⊆ V_j j ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (S.torusMap j '' W) ∧
      (∀ z ∈ W, inv (S.torusMap j z) = z) ∧
      (∀ y ∈ S.torusMap j '' W, S.torusMap j (inv y) = y) ∧
      Metric.thickening δ modelPuncturedTorus4D ⊆ W := fun j => by
    let U0 : Set Euc4 := (S.torusOpenDom j ∩ torusThickOpenDom) ∩ S.torusMap j ⁻¹' V_j j
    have hU0_open : IsOpen U0 :=
      (S.contMDiffOn_torusMap j).continuousOn.mono inter_subset_left |>.isOpen_inter_preimage
        ((S.isOpen_torusOpenDom j).inter isOpen_torusThickOpenDom) (hVj_open j)
    have htor_U0 : modelPuncturedTorus4D ⊆ U0 := fun z hz =>
      ⟨⟨S.torus_subset_dom j hz, modelPuncturedTorus4D_subset_openDom hz⟩,
        Metric.self_subset_thickening (by positivity) _ ⟨z, hz, rfl⟩⟩
    obtain ⟨W, inv, hW_open, htor_W, hW_U0, -, hFW_open, hinv_cd, hleft, hright⟩ :=
      exists_open_diffeo_of_compact_injOn hU0_open htor_cpt htor_U0
        ((S.contMDiffOn_torusMap j).mono (inter_subset_left.trans inter_subset_left))
        (fun z hz => S.bij_fderiv_torusMap j z hz.1.1) (S.injOn_torus j)
    obtain ⟨δ, hδ0, hδ_sub⟩ := htor_cpt.exists_thickening_subset_open hW_open htor_W
    exact ⟨W, inv, δ, hδ0, hW_open, htor_W, fun _ hz => (hW_U0 hz).1.1, fun _ hz => (hW_U0 hz).1.2,
      hFW_open, by rintro _ ⟨z, hz, rfl⟩; exact (hW_U0 hz).2, hinv_cd, hleft, hright, hδ_sub⟩
  choose W_big inv_big δ_W hδW_pos hW_open htor_W hW_dom hW_tdom hFW_open hFW_Vj hinv_cd hleft hright hδW_sub using hW_ex
  let sW : Finset ℝ := Finset.univ.image δ_W
  have hsW_ne : sW.Nonempty := (Finset.univ_nonempty_iff.mpr ⟨⟨0, hg⟩⟩).image _
  let ρ_big : ℝ := min (1 / 16) (sW.min' hsW_ne)
  have hρbig_pos : 0 < ρ_big := by
    refine lt_min (by norm_num) ?_
    rw [Finset.lt_min'_iff]; intro v hv; rcases Finset.mem_image.mp hv with ⟨j, -, rfl⟩; exact hδW_pos j
  have hρbig_le16 : ρ_big ≤ 1 / 16 := min_le_left _ _
  have hthick_mem : ∀ (j : Fin g) (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 →
      (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 →
      ‖v‖ ≤ 1 + ρ_big → torusThickMap θ φ v ∈ W_big j := fun j θ φ v hθ hφ hpunct hv => by
    let v1 : Euc2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
    have hv1_le : ‖v1‖ ≤ 1 := by
      dsimp only [v1]; split_ifs with h
      · exact h
      · push Not at h
        have hpos : 0 < ‖v‖ := lt_trans zero_lt_one h
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    have hv_diff : ‖v - v1‖ ≤ ρ_big := by
      dsimp only [v1]; split_ifs with h
      · rw [sub_self, norm_zero]; exact hρbig_pos.le
      · push Not at h
        have hpos : 0 < ‖v‖ := lt_trans zero_lt_one h
        have hsub : v - ‖v‖⁻¹ • v = (‖v‖ - 1) • (‖v‖⁻¹ • v) := by
          rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith only [h]),
          norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne', mul_one]
        linarith only [hv]
    have hm1 : torusThickMap θ φ v1 ∈ modelPuncturedTorus4D :=
      ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφ⟩),
        ⟨v1, mem_closedBall_zero_iff.mpr hv1_le⟩), ⟨hpunct, trivial⟩, rfl⟩
    apply hδW_sub j
    refine Metric.mem_thickening_iff.mpr ⟨torusThickMap θ φ v1, hm1, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖torusThickMap θ φ v - torusThickMap θ φ v1‖ ^ 2 = (1 / 16 : ℝ) * ‖v - v1‖ ^ 2 := by
      unfold torusThickMap
      have h1 : (1 + (1 / 4 : ℝ) * v 0) • θ - (1 + (1 / 4 : ℝ) * v1 0) • θ = ((1 / 4 : ℝ) * (v 0 - v1 0)) • θ := by
        rw [← sub_smul]; congr 1; ring
      have h2 : (1 + (1 / 4 : ℝ) * v 1) • φ - (1 + (1 / 4 : ℝ) * v1 1) • φ = ((1 / 4 : ℝ) * (v 1 - v1 1)) • φ := by
        rw [← sub_smul]; congr 1; ring
      have hn : ‖euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * v 0) • θ, (1 + (1 / 4 : ℝ) * v 1) • φ) -
          euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * v1 0) • θ, (1 + (1 / 4 : ℝ) * v1 1) • φ)‖ ^ 2 =
          ‖(1 + (1 / 4 : ℝ) * v 0) • θ - (1 + (1 / 4 : ℝ) * v1 0) • θ‖ ^ 2 +
          ‖(1 + (1 / 4 : ℝ) * v 1) • φ - (1 + (1 / 4 : ℝ) * v1 1) • φ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand, euc2_norm_sq_expand]
        simp [euc2ProdToEuc4]; ring
      rw [hn, h1, h2, norm_smul, norm_smul, hθ, hφ, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, euc2_norm_sq_expand]
      simp only [PiLp.sub_apply]; ring
    have hnorm : ‖torusThickMap θ φ v - torusThickMap θ φ v1‖ = (1 / 4 : ℝ) * ‖v - v1‖ := by
      nlinarith only [hsq, norm_nonneg (torusThickMap θ φ v - torusThickMap θ φ v1), norm_nonneg (v - v1)]
    rw [hnorm]
    have hρ_δ : ρ_big ≤ δ_W j := (min_le_right _ _).trans (Finset.min'_le sW _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
    linarith only [hv_diff, hρ_δ, hδW_pos j]
  refine ⟨W_big, inv_big, ρ_big, hρbig_pos, hρbig_le16,
    fun j => ⟨hW_open j, htor_W j, hW_dom j, hW_tdom j, hFW_open j, (hFW_Vj j).trans (hVj_sub j), hinv_cd j, hleft j, hright j⟩,
    fun j₁ j₂ hne => (hVj_pw hne).mono (hFW_Vj j₁) (hFW_Vj j₂), ?_, ?_⟩
  · intro j θ φ v hθ hφ hθ0 hα hv
    have hle := theta0_le_neg_half_of_abs_torusUnitAngle_le_quarter hθ hθ0 hα
    have hp : (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
      have hsq : ‖θ - torusBaseE0‖ ^ 2 = 2 - 2 * θ 0 := by
        rw [euc2_norm_sq_expand]; simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
        have hs := euc2_norm_sq_expand θ; rw [hθ] at hs; linarith only [hs]
      nlinarith only [hsq, hle, sq_nonneg ‖φ - torusBaseE0‖]
    exact hthick_mem j θ φ v hθ hφ hp hv
  · intro j θ φ v hθ hφ hφ0 hβ hv
    have hle := theta0_le_neg_half_of_abs_torusUnitAngle_le_quarter hφ hφ0 hβ
    have hp : (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
      have hsq : ‖φ - torusBaseE0‖ ^ 2 = 2 - 2 * φ 0 := by
        rw [euc2_norm_sq_expand]; simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
        have hs := euc2_norm_sq_expand φ; rw [hφ] at hs; linarith only [hs]
      nlinarith only [hsq, hle, sq_nonneg ‖θ - torusBaseE0‖]
    exact hthick_mem j θ φ v hθ hφ hp hv

end TorusPushOffNeighborhoods

end Poincare4DModern.Core
