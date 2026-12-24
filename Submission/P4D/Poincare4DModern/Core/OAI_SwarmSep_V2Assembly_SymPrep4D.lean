import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushOffCore4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushOff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SymContractSurface4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ExteriorCollar4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# V2 Assembly — Symmetric Contraction Push-Off Preparation (`OAI_SwarmSep_V2Assembly_SymPrep4D`)

Self-contained preparation layer for `OAI_SwarmSep_V2Assembly_SymPushOff4D`:
1. **`v2Asm_family_transverse_caps`**: perturbs any finite family of `SmoothCap4D`s inside open rooms
   (fixing outer collars identically) to be self- and pairwise-transverse, transverse to a finite family
   of external 2D sheets, and avoiding any finite point set `P_avoid`.
2. **`v2Asm_torus_pushOff_openEmb`**: pairwise-disjoint open embeddings `(W_big j, S.torusMap j, inv_big j)`
   covering `{|α| ≤ 1/4, ‖v‖ ≤ 1 + ρ_big}` and `{|β| ≤ 1/4, ‖v‖ ≤ 1 + ρ_big}` with built-in base-avoidance
   for `{θ₀ ≤ -1/2 ∨ φ₀ ≤ 0}`.
3. **`v2Asm_extBasis_collar_bounds`**: exact polar coordinates, wall disjunction (`1/22 ≤ |v₁| ∨ 88/1024 ≤ |cross|`),
   and `symBand` bounds (`|v₁| < 1/64`, `|cross| ≤ 5/64`, `±v₀ > 15/16`) on standardized exterior collars
   `extBasisModel4D side (collarLinMap Λ (u, w))`.
4. **`v2Asm_symmetricContractSurfaceStage_sharp`**: sharp-range version of `symmetricContractSurfaceStage`
   preserving the exact handle-by-handle range inclusion into `S.baseMap '' puncturedDiscBase ∪
   (⋃ j, S.torusMap j '' (W_tor j ∩ {SymTorusInvariant ∧ B_wall})) ∪ ⋃ C_A.symBand ∪ ⋃ C_B.symBand`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology Manifold ContDiff BigOperators

/-! ## Part 1 — Simultaneous Family Transversality & Finite-Point Avoidance -/

section FamilyTransversality

lemma v2Asm_isManifoldTransverseAt_symm
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {α β : Euc2 → M} {x y : Euc2}
    (h : IsManifoldTransverseAt 4 α β x y) :
    IsManifoldTransverseAt 4 β α y x := by
  intro hEq
  have h1 := h hEq.symm
  change LinearMap.range (fderiv ℝ (chartAt Euc4 (β y) ∘ β) y).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (chartAt Euc4 (β y) ∘ α) x).toLinearMap = ⊤
  rw [sup_comm, hEq]
  exact h1

lemma v2Asm_ne_of_transv_const
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {α : Euc2 → M} {q : M} {x y : Euc2}
    (h : IsManifoldTransverseAt 4 α (fun _ : Euc2 => q) x y) :
    α x ≠ q := by
  intro hEq
  have htop := h hEq
  change LinearMap.range (fderiv ℝ (chartAt Euc4 (α x) ∘ α) x).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (chartAt Euc4 (α x) ∘ fun _ : Euc2 => q) y).toLinearMap = ⊤ at htop
  have hconst : (chartAt Euc4 (α x) ∘ fun _ : Euc2 => q) = Function.const Euc2 (chartAt Euc4 (α x) q) := rfl
  simp only [hconst, fderiv_const, Pi.zero_apply, ContinuousLinearMap.coe_zero, LinearMap.range_zero,
    sup_bot_eq] at htop
  have h4 : Module.finrank ℝ Euc4 = 4 := by simp [Euc4]
  have h2 : Module.finrank ℝ Euc2 = 2 := by simp [Euc2]
  have hle : Module.finrank ℝ (LinearMap.range (fderiv ℝ (chartAt Euc4 (α x) ∘ α) x).toLinearMap) ≤
      Module.finrank ℝ Euc2 :=
    LinearMap.finrank_range_le _
  rw [htop, finrank_top, h4, h2] at hle
  omega

/-- **Simultaneous Family Transversality + External Sheets + Finite Point Avoidance**:
Perturbs `C : ∀ i : Fin n, SmoothCap4D (b_i i)` inside open rooms `V i` (fixing outer collars
`r_col i ≤ ‖p.1‖` identically!) so every `C' i` is self-transverse (finite self-DPs), pairwise transverse
with every `C' j` (`i ≠ j`, finite mutual DPs), transverse to every external smooth 2D sheet `E_ext l`
on compact `KE_ext l` (finite crossings), AND completely avoids the finite point set `P_avoid`! -/
theorem v2Asm_family_transverse_caps
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {n : ℕ} {K_i : Fin n → Set M} {b_i : ∀ i : Fin n, FramedDiskBoundary M (K_i i)}
    (C : ∀ i : Fin n, SmoothCap4D (b_i i))
    (V : Fin n → Set M) (hV_open : ∀ i, IsOpen (V i))
    (hV_sub : ∀ i, (C i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V i)
    (hV_K : ∀ i, Disjoint (V i) (K_i i))
    (hV_bdy : ∀ i j, Disjoint (V i) (Set.range (b_i j).map))
    (hb_pw : Pairwise fun i j : Fin n => Disjoint (Set.range (b_i i).map) (Set.range (b_i j).map))
    {L_e : ℕ} {E_ext : Fin L_e → Euc2 → M} {KE_ext UE_ext : Fin L_e → Set Euc2}
    (hKE_cpt : ∀ l, IsCompact (KE_ext l)) (hUE_open : ∀ l, IsOpen (UE_ext l))
    (hKE_sub : ∀ l, KE_ext l ⊆ UE_ext l)
    (hE_cd : ∀ l, ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (E_ext l) (UE_ext l))
    (hE_disj_bdy : ∀ l i, Disjoint (E_ext l '' KE_ext l) (Set.range (b_i i).map))
    {P_avoid : Set M} (hP_fin : P_avoid.Finite)
    (hP_disj_bdy : ∀ i, Disjoint P_avoid (Set.range (b_i i).map)) :
    ∃ (C' : ∀ i : Fin n, SmoothCap4D (b_i i)) (r_col : Fin n → ℝ),
      (∀ i, r_col i < 1) ∧
      (∀ i (p : StandardHandle), r_col i ≤ ‖(p.1 : Euc2)‖ → (C' i).disc.framing p = (C i).disc.framing p) ∧
      (∀ i, (C' i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V i) ∧
      (∀ i, ∀ x ∈ ClosedD2, ∀ y ∈ ClosedD2, x ≠ y →
        IsManifoldTransverseAt 4 (discCoreMap4D (C' i).disc) (discCoreMap4D (C' i).disc) x y) ∧
      (∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (C' i).disc.core p.1 = (C' i).disc.core p.2}.Finite) ∧
      (∀ i j : Fin n, i ≠ j → ∀ x ∈ ClosedD2, ∀ y ∈ ClosedD2,
        IsManifoldTransverseAt 4 (discCoreMap4D (C' i).disc) (discCoreMap4D (C' j).disc) x y) ∧
      (∀ i j : Fin n, i ≠ j →
        {p : ClosedD2 × ClosedD2 | (C' i).disc.core p.1 = (C' j).disc.core p.2}.Finite) ∧
      (∀ i l, ∀ x ∈ ClosedD2, ∀ y ∈ KE_ext l,
        IsManifoldTransverseAt 4 (discCoreMap4D (C' i).disc) (E_ext l) x y) ∧
      (∀ i l, {p : ClosedD2 × Euc2 | p.2 ∈ KE_ext l ∧ (C' i).disc.core p.1 = E_ext l p.2}.Finite) ∧
      (∀ i, Disjoint (Set.range (C' i).disc.core) P_avoid) := by
  classical
  have : Fintype P_avoid := hP_fin.fintype
  let eP : Fin (Fintype.card P_avoid) ≃ P_avoid := (Fintype.equivFin P_avoid).symm
  let nP : ℕ := Fintype.card P_avoid
  -- Induct on `k ≤ n`: indices `< k` have been perturbed and satisfy all transversality/avoidance properties.
  have hind : ∀ k : ℕ, k ≤ n →
      ∃ (Ck : ∀ i : Fin n, SmoothCap4D (b_i i)) (r_col : Fin n → ℝ),
        (∀ i, r_col i < 1) ∧
        (∀ i (p : StandardHandle), r_col i ≤ ‖(p.1 : Euc2)‖ → (Ck i).disc.framing p = (C i).disc.framing p) ∧
        (∀ i, (Ck i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V i) ∧
        (∀ i : Fin n, i.1 < k → ∀ x ∈ ClosedD2, ∀ y ∈ ClosedD2, x ≠ y →
          IsManifoldTransverseAt 4 (discCoreMap4D (Ck i).disc) (discCoreMap4D (Ck i).disc) x y) ∧
        (∀ i : Fin n, i.1 < k →
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Ck i).disc.core p.1 = (Ck i).disc.core p.2}.Finite) ∧
        (∀ i j : Fin n, i.1 < k → j.1 < k → i ≠ j → ∀ x ∈ ClosedD2, ∀ y ∈ ClosedD2,
          IsManifoldTransverseAt 4 (discCoreMap4D (Ck i).disc) (discCoreMap4D (Ck j).disc) x y) ∧
        (∀ i j : Fin n, i.1 < k → j.1 < k → i ≠ j →
          {p : ClosedD2 × ClosedD2 | (Ck i).disc.core p.1 = (Ck j).disc.core p.2}.Finite) ∧
        (∀ i : Fin n, i.1 < k → ∀ l, ∀ x ∈ ClosedD2, ∀ y ∈ KE_ext l,
          IsManifoldTransverseAt 4 (discCoreMap4D (Ck i).disc) (E_ext l) x y) ∧
        (∀ i : Fin n, i.1 < k → ∀ l,
          {p : ClosedD2 × Euc2 | p.2 ∈ KE_ext l ∧ (Ck i).disc.core p.1 = E_ext l p.2}.Finite) ∧
        (∀ i : Fin n, i.1 < k → Disjoint (Set.range (Ck i).disc.core) P_avoid) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨C, fun _ => 0, fun _ => by norm_num, fun _ _ _ => rfl, hV_sub,
        fun _ hi => absurd hi (Nat.not_lt_zero _),
        fun _ hi => absurd hi (Nat.not_lt_zero _),
        fun _ _ hi => absurd hi (Nat.not_lt_zero _),
        fun _ _ hi => absurd hi (Nat.not_lt_zero _),
        fun _ hi => absurd hi (Nat.not_lt_zero _),
        fun _ hi => absurd hi (Nat.not_lt_zero _),
        fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hkn
      obtain ⟨Ck, r_col, hr_lt, hcol, hV_k, hself_k, hfin_k, hpw_k, hpwf_k, hext_k, hextf_k, hP_k⟩ :=
        ih (Nat.le_of_succ_le hkn)
      let i₀ : Fin n := ⟨k, hkn⟩
      -- Pack `k` previous caps + `L_e` external sheets + `nP` constant point maps into `Fin (k + L_e + nP)`!
      let L_tot : ℕ := k + L_e + nP
      let E_all : Fin L_tot → Euc2 → M := fun m =>
        if h1 : m.1 < k then
          discCoreMap4D (Ck ⟨m.1, lt_trans h1 hkn⟩).disc
        else if h2 : m.1 < k + L_e then
          E_ext ⟨m.1 - k, by omega⟩
        else
          fun _ => (eP ⟨m.1 - (k + L_e), by omega⟩).1
      let KE_all : Fin L_tot → Set Euc2 := fun m =>
        if _h1 : m.1 < k then ClosedD2
        else if _h2 : m.1 < k + L_e then KE_ext ⟨m.1 - k, by omega⟩
        else {(0 : Euc2)}
      let UE_all : Fin L_tot → Set Euc2 := fun m =>
        if _h1 : m.1 < k then Set.univ
        else if _h2 : m.1 < k + L_e then UE_ext ⟨m.1 - k, by omega⟩
        else Set.univ
      have hKE_all_cpt : ∀ m, IsCompact (KE_all m) := fun m => by
        dsimp only [KE_all]; split_ifs
        · exact isCompact_closedBall _ _
        · exact hKE_cpt _
        · exact isCompact_singleton
      have hUE_all_open : ∀ m, IsOpen (UE_all m) := fun m => by
        dsimp only [UE_all]; split_ifs
        · exact isOpen_univ
        · exact hUE_open _
        · exact isOpen_univ
      have hKE_all_sub : ∀ m, KE_all m ⊆ UE_all m := fun m => by
        dsimp only [KE_all, UE_all]; split_ifs
        · exact subset_univ _
        · exact hKE_sub _
        · exact subset_univ _
      have hE_all_cd : ∀ m, ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (E_all m) (UE_all m) := fun m => by
        dsimp only [E_all, UE_all]; split_ifs
        · exact ((Ck _).disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp
            (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
        · exact hE_cd _
        · exact contMDiffOn_const
      have hE_all_disj : ∀ m, Disjoint (E_all m '' KE_all m) (Set.range (b_i i₀).map) := fun m => by
        dsimp only [E_all, KE_all]; split_ifs with h1 h2
        · let j : Fin n := ⟨m.1, lt_trans h1 hkn⟩
          have hji : j ≠ i₀ := fun h => ne_of_lt h1 (congrArg Fin.val h)
          rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hb
          by_cases hlt : ‖u‖ < 1
          · have hmem : discCoreMap4D (Ck j).disc u ∈ V j :=
              hV_k j ⟨(⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hlt,
                ((Ck j).disc.extMap_eq _).symm⟩
            exact Set.disjoint_left.mp (hV_bdy j i₀) hmem hb
          · have hu1 : ‖u‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hu) (not_lt.mp hlt)
            let p : attachingRegion := ⟨(⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
            have heq : discCoreMap4D (Ck j).disc u = (b_i j).map p :=
              ((Ck j).disc.extMap_eq p.1).trans ((Ck j).disc.agrees_boundary p)
            exact Set.disjoint_left.mp (hb_pw hji) ⟨p, heq.symm⟩ hb
        · exact hE_disj_bdy _ i₀
        · rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ hb
          exact Set.disjoint_left.mp (hP_disj_bdy i₀) (eP _).2 hb
      obtain ⟨Ci0', r0, hr0_lt, hCi0_col, hCi0_V, hCi0_self, hCi0_fin, hCi0_tr, hCi0_trf⟩ :=
        exists_transverse_cap_perturbation (Ck i₀)
          hKE_all_cpt hUE_all_open hKE_all_sub hE_all_cd hE_all_disj
          (V i₀) (hV_open i₀) (hV_k i₀) (hV_K i₀) (hV_bdy i₀ i₀)
      let Cnext : ∀ i : Fin n, SmoothCap4D (b_i i) := fun i =>
        if h : i = i₀ then h ▸ Ci0' else Ck i
      let rnext : Fin n → ℝ := fun i => if i = i₀ then max (r_col i₀) r0 else r_col i
      have hCnext_i0 : Cnext i₀ = Ci0' := dite_eq_left rfl
      have hCnext_ne : ∀ {i : Fin n}, i ≠ i₀ → Cnext i = Ck i := fun h => dite_eq_right h
      have hCnext_core_i0 : ∀ x, (Cnext i₀).disc.core x = Ci0'.disc.core x := fun _ => by rw [hCnext_i0]
      have hCnext_cmap_i0 : discCoreMap4D (Cnext i₀).disc = discCoreMap4D Ci0'.disc := by rw [hCnext_i0]
      refine ⟨Cnext, rnext, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only [rnext]; split_ifs
        · exact max_lt (hr_lt i₀) hr0_lt
        · exact hr_lt i
      · intro i p hp; dsimp only [rnext] at hp
        by_cases hi : i = i₀
        · subst hi; rw [ite_eq_left rfl] at hp; rw [hCnext_i0]
          exact (hCi0_col p (le_trans (le_max_right _ _) hp)).trans (hcol i₀ p (le_trans (le_max_left _ _) hp))
        · rw [ite_eq_right hi] at hp; rw [hCnext_ne hi]; exact hcol i p hp
      · intro i
        by_cases hi : i = i₀
        · subst hi; rw [hCnext_i0]; exact hCi0_V
        · rw [hCnext_ne hi]; exact hV_k i
      · intro i hi x hx y hy hxy
        by_cases he : i = i₀
        · subst he; rw [hCnext_cmap_i0]; exact hCi0_self x hx y hy hxy
        · rw [hCnext_ne he]
          exact hself_k i (lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun h => he (Fin.ext h))) x hx y hy hxy
      · intro i hi
        by_cases he : i = i₀
        · subst he; rw [hCnext_i0]; exact hCi0_fin
        · rw [hCnext_ne he]
          exact hfin_k i (lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun h => he (Fin.ext h)))
      · intro i j hi hj hij x hx y hy
        by_cases hei : i = i₀
        · subst hei
          have hjk : j.1 < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) (fun h => hij (Fin.ext h.symm))
          rw [hCnext_cmap_i0, hCnext_ne hij.symm]
          let m : Fin L_tot := ⟨j.1, by omega⟩
          have hmE : E_all m = discCoreMap4D (Ck j).disc := by
            dsimp only [E_all, m]; rw [dite_eq_left hjk]
          have hmK : KE_all m = ClosedD2 := by dsimp only [KE_all, m]; rw [dite_eq_left hjk]
          have h := hCi0_tr m x hx y (hmK.symm ▸ hy)
          rwa [hmE] at h
        · by_cases hej : j = i₀
          · subst hej
            have hik : i.1 < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun h => hij (Fin.ext h))
            rw [hCnext_ne hij, hCnext_cmap_i0]
            let m : Fin L_tot := ⟨i.1, by omega⟩
            have hmE : E_all m = discCoreMap4D (Ck i).disc := by
              dsimp only [E_all, m]; rw [dite_eq_left hik]
            have hmK : KE_all m = ClosedD2 := by dsimp only [KE_all, m]; rw [dite_eq_left hik]
            have h := hCi0_tr m y hy x (hmK.symm ▸ hx)
            rw [hmE] at h
            exact v2Asm_isManifoldTransverseAt_symm h
          · rw [hCnext_ne hei, hCnext_ne hej]
            exact hpw_k i j (lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun h => hei (Fin.ext h)))
              (lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) (fun h => hej (Fin.ext h))) hij x hx y hy
      · intro i j hi hj hij
        by_cases hei : i = i₀
        · subst hei
          have hjk : j.1 < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) (fun h => hij (Fin.ext h.symm))
          rw [hCnext_i0, hCnext_ne hij.symm]
          let m : Fin L_tot := ⟨j.1, by omega⟩
          have hmE : E_all m = discCoreMap4D (Ck j).disc := by dsimp only [E_all, m]; rw [dite_eq_left hjk]
          have hmK : KE_all m = ClosedD2 := by dsimp only [KE_all, m]; rw [dite_eq_left hjk]
          have hfin := hCi0_trf m
          rw [hmE, hmK] at hfin
          refine (hfin.preimage (f := fun p : ClosedD2 × ClosedD2 => (p.1, p.2.1)) ?_).subset ?_
          · intro p₁ _ p₂ _ hEq; dsimp only at hEq
            rcases Prod.mk.inj hEq with ⟨h1, h2⟩
            exact Prod.ext h1 (Subtype.ext h2)
          · rintro ⟨x, y⟩ hEq
            exact ⟨y.2, hEq.trans ((Ck j).disc.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)).symm⟩
        · by_cases hej : j = i₀
          · subst hej
            have hik : i.1 < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun h => hij (Fin.ext h))
            rw [hCnext_ne hij, hCnext_i0]
            let m : Fin L_tot := ⟨i.1, by omega⟩
            have hmE : E_all m = discCoreMap4D (Ck i).disc := by dsimp only [E_all, m]; rw [dite_eq_left hik]
            have hmK : KE_all m = ClosedD2 := by dsimp only [KE_all, m]; rw [dite_eq_left hik]
            have hfin := hCi0_trf m
            rw [hmE, hmK] at hfin
            refine (hfin.preimage (f := fun p : ClosedD2 × ClosedD2 => (p.2, p.1.1)) ?_).subset ?_
            · intro p₁ _ p₂ _ hEq; dsimp only at hEq
              exact Prod.ext (Subtype.ext (congrArg Prod.snd hEq)) (congrArg Prod.fst hEq)
            · rintro ⟨x, y⟩ hEq
              exact ⟨x.2, hEq.symm.trans ((Ck i).disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm⟩
          · rw [hCnext_ne hei, hCnext_ne hej]
            exact hpwf_k i j (lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun h => hei (Fin.ext h)))
              (lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) (fun h => hej (Fin.ext h))) hij
      · intro i hi l x hx y hy
        by_cases he : i = i₀
        · subst he; rw [hCnext_cmap_i0]
          let m : Fin L_tot := ⟨k + l.1, by omega⟩
          have hmE : E_all m = E_ext l := by
            dsimp only [E_all, m]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
            congr 1; exact Fin.ext (show k + l.1 - k = l.1 by omega)
          have hmK : KE_all m = KE_ext l := by
            dsimp only [KE_all, m]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
            congr 1; exact Fin.ext (show k + l.1 - k = l.1 by omega)
          have h := hCi0_tr m x hx y (hmK.symm ▸ hy)
          rwa [hmE] at h
        · rw [hCnext_ne he]
          exact hext_k i (lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun h => he (Fin.ext h))) l x hx y hy
      · intro i hi l
        by_cases he : i = i₀
        · subst he; rw [hCnext_i0]
          let m : Fin L_tot := ⟨k + l.1, by omega⟩
          have hmE : E_all m = E_ext l := by
            dsimp only [E_all, m]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
            congr 1; exact Fin.ext (show k + l.1 - k = l.1 by omega)
          have hmK : KE_all m = KE_ext l := by
            dsimp only [KE_all, m]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
            congr 1; exact Fin.ext (show k + l.1 - k = l.1 by omega)
          have h := hCi0_trf m
          rwa [hmE, hmK] at h
        · rw [hCnext_ne he]
          exact hextf_k i (lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun h => he (Fin.ext h))) l
      · intro i hi
        by_cases he : i = i₀
        · subst he; rw [hCnext_i0]
          rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hP
          let jP : Fin nP := eP.symm ⟨_, hP⟩
          have hjP : (eP jP).1 = Ci0'.disc.core x := by simp [jP]
          let m : Fin L_tot := ⟨k + L_e + jP.1, by omega⟩
          have hmE : E_all m = fun _ => (eP jP).1 := by
            dsimp only [E_all, m]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
            funext _; congr 2; exact Fin.ext (show k + L_e + jP.1 - (k + L_e) = jP.1 by omega)
          have hmK : KE_all m = {(0 : Euc2)} := by
            dsimp only [KE_all, m]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
          have htr := hCi0_tr m x.1 x.2 0 (hmK.symm ▸ rfl)
          rw [hmE] at htr
          have hne := v2Asm_ne_of_transv_const htr
          exact hne ((Ci0'.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).trans hjP.symm)
        · rw [hCnext_ne he]
          exact hP_k i (lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun h => he (Fin.ext h)))
  obtain ⟨C', r_col, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hind n le_rfl
  exact ⟨C', r_col, h1, h2, h3, fun i => h4 i i.2, fun i => h5 i i.2,
    fun i j => h6 i j i.2 j.2, fun i j => h7 i j i.2 j.2,
    fun i => h8 i i.2, fun i => h9 i i.2, fun i => h10 i i.2⟩

end FamilyTransversality

/-! ## Part 2 — Tailored Push-Off Open Embeddings Around `modelPuncturedTorus4D` -/

section TorusPushOffOpenEmb

lemma v2Asm_theta0_le_neg_half {θ : Euc2} (hθn : ‖θ‖ = 1) (hθ0 : θ 0 < 1)
    (ha : |torusUnitAngle θ| ≤ 1 / 4) : θ 0 ≤ -(1 / 2 : ℝ) := by
  have hrot := rotAngle2D_torusUnitAngle hθn hθ0
  have h0 := congrArg (fun u : Euc2 => u 0) hrot
  change Real.cos (torusUnitAngle θ) * (-1) - Real.sin (torusUnitAngle θ) * 0 = θ 0 at h0
  have hsq : (torusUnitAngle θ) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    rw [← sq_abs]; nlinarith only [ha, abs_nonneg (torusUnitAngle θ)]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := torusUnitAngle θ)
  linarith only [h0, hsq, hcos]

/-- Pairwise-disjoint open embeddings `(W_big j, S.torusMap j, inv_big j)` inside `V_amb` with
uniform thickness `ρ_big ∈ (0, 1/16]` AND built-in base-avoidance for `{θ₀ ≤ -1/2 ∨ φ₀ ≤ 0}`. -/
theorem v2Asm_torus_pushOff_openEmb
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
        (∀ y ∈ S.torusMap j '' W_big j, S.torusMap j (inv_big j y) = y) ∧
        (∀ w ∈ W_big j, ((torusThickInvTheta w) 0 ≤ -(1 / 2 : ℝ) ∨ (torusThickInvPhi w) 0 ≤ 0) →
          S.torusMap j w ∉ S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos))) ∧
      Pairwise (fun j₁ j₂ : Fin S.toThickened.genus =>
        Disjoint (S.torusMap j₁ '' W_big j₁) (S.torusMap j₂ '' W_big j₂)) ∧
      (∀ j (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → θ 0 < 1 →
        |torusUnitAngle θ| ≤ 1 / 4 → ‖v‖ ≤ 1 + ρ_big → torusThickMap θ φ v ∈ W_big j) ∧
      (∀ j (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → φ 0 < 1 →
        |torusUnitAngle φ| ≤ 1 / 4 → ‖v‖ ≤ 1 + ρ_big → torusThickMap θ φ v ∈ W_big j) := by
  classical
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have htor_cpt : IsCompact modelPuncturedTorus4D := by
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
  let K_base_M : Set M := S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)
  have hKbase_cl : IsClosed K_base_M := by
    have hcl : IsClosed (puncturedDiscBase g hg) := by
      have hEq : puncturedDiscBase g hg = ⋂ k : Fin g, {p : StandardHandle | punctureRadius g ≤ ‖(p.1 : Euc2) - punctureCenter g k‖} := by
        ext p; simp [puncturedDiscBase]
      rw [hEq]
      exact isClosed_iInter fun k => isClosed_le continuous_const
        ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
    exact ((hcl.isCompact.image isEmbedding_handleToEuc4.continuous).image_of_continuousOn
      (S.contMDiffOn_baseMap.continuousOn.mono S.base_subset_dom)).isClosed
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
      (∀ w ∈ W, ((torusThickInvTheta w) 0 ≤ -(1 / 2 : ℝ) ∨ (torusThickInvPhi w) 0 ≤ 0) → S.torusMap j w ∉ K_base_M) ∧
      Metric.thickening δ modelPuncturedTorus4D ⊆ W := fun j => by
    let U0 : Set Euc4 := (S.torusOpenDom j ∩ torusThickOpenDom) ∩ S.torusMap j ⁻¹' V_j j
    have hU0_open : IsOpen U0 :=
      (S.contMDiffOn_torusMap j).continuousOn.mono inter_subset_left |>.isOpen_inter_preimage
        ((S.isOpen_torusOpenDom j).inter isOpen_torusThickOpenDom) (hVj_open j)
    have htor_U0 : modelPuncturedTorus4D ⊆ U0 := fun z hz =>
      ⟨⟨S.torus_subset_dom j hz, modelPuncturedTorus4D_subset_openDom hz⟩,
        Metric.self_subset_thickening (by positivity) _ ⟨z, hz, rfl⟩⟩
    obtain ⟨W0, inv, hW0_open, htor_W0, hW0_U0, -, hFW0_open, hinv_cd0, hleft0, hright0⟩ :=
      exists_open_diffeo_of_compact_injOn hU0_open htor_cpt htor_U0
        ((S.contMDiffOn_torusMap j).mono (inter_subset_left.trans inter_subset_left))
        (fun z hz => S.bij_fderiv_torusMap j z hz.1.1) (S.injOn_torus j)
    let W : Set Euc4 :=
      (W0 ∩ S.torusMap j ⁻¹' K_base_Mᶜ) ∪
      (W0 ∩ {w : Euc4 | -(1 / 2 : ℝ) < (torusThickInvTheta w) 0 ∧ (0 : ℝ) < (torusThickInvPhi w) 0})
    have hW_sub_W0 : W ⊆ W0 := union_subset inter_subset_left inter_subset_left
    have hW_open : IsOpen W := by
      have h1 : IsOpen (W0 ∩ S.torusMap j ⁻¹' K_base_Mᶜ) :=
        ((S.contMDiffOn_torusMap j).continuousOn.mono (fun _ hw => (hW0_U0 hw).1.1)).isOpen_inter_preimage
          hW0_open hKbase_cl.isOpen_compl
      have hθ0 : ContinuousOn (fun w => (torusThickInvTheta w) 0) W0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
          (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn).mono (fun _ hw => (hW0_U0 hw).1.2)
      have hφ0 : ContinuousOn (fun w => (torusThickInvPhi w) 0) W0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
          ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn).mono
            (fun _ hw => (hW0_U0 hw).1.2)
      have h2 : IsOpen (W0 ∩ {w : Euc4 | -(1 / 2 : ℝ) < (torusThickInvTheta w) 0 ∧ (0 : ℝ) < (torusThickInvPhi w) 0}) := by
        have hEq : W0 ∩ {w : Euc4 | -(1 / 2 : ℝ) < (torusThickInvTheta w) 0 ∧ (0 : ℝ) < (torusThickInvPhi w) 0} =
            (W0 ∩ {w | -(1 / 2 : ℝ) < (torusThickInvTheta w) 0}) ∩ (W0 ∩ {w | (0 : ℝ) < (torusThickInvPhi w) 0}) := by
          ext w; simp; tauto
        rw [hEq]
        exact (hθ0.isOpen_inter_preimage hW0_open isOpen_Ioi).inter (hφ0.isOpen_inter_preimage hW0_open isOpen_Ioi)
      exact h1.union h2
    have htor_W : modelPuncturedTorus4D ⊆ W := fun w hw => by
      by_cases hbase : S.torusMap j w ∈ K_base_M
      · right; refine ⟨htor_W0 hw, ?_⟩
        have hmem : S.torusMap j w ∈ S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg) ∩
            S.torusMap j '' modelPuncturedTorus4D := ⟨hbase, w, hw, rfl⟩
        rw [S.base_inter_torus j] at hmem
        rcases hmem with ⟨_, ⟨p0, hp0_seam, rfl⟩, hEq⟩
        let u0 : Euc2 := (punctureRadius g)⁻¹ • ((p0.1 : Euc2) - punctureCenter g j)
        have hu0_norm : ‖u0‖ = 1 := by
          dsimp only [u0]
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos hg), hp0_seam,
            inv_mul_cancel₀ (punctureRadius_pos hg).ne']
        let p : attachingRegion := ⟨(⟨u0, mem_closedBall_zero_iff.mpr hu0_norm.le⟩, p0.2),
          mem_sphere_zero_iff_norm.mpr hu0_norm⟩
        have hp_eq : punctureSeamMap g hg j p = p0 := by
          refine Prod.ext (Subtype.ext ?_) rfl
          change punctureCenter g j + punctureRadius g • ((punctureRadius g)⁻¹ • ((p0.1 : Euc2) - punctureCenter g j)) = p0.1
          rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos hg).ne', one_smul, add_sub_cancel]
        rw [← hp_eq, S.seam_glue j p] at hEq
        have hw_eq : w = torusThickMap (S.seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
            (S.seamParam j ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1 := by
          have hseam_mem : torusThickMap (S.seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
              (S.seamParam j ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1 ∈ modelPuncturedTorus4D :=
            ⟨((S.seamParam j ⟨p.1.1.1, p.2⟩).1, p.1.2),
              ⟨le_of_eq (S.seamParam j ⟨p.1.1.1, p.2⟩).2.symm, mem_univ _⟩, rfl⟩
          exact S.injOn_torus j hw hseam_mem hEq.symm
        rw [hw_eq]
        set θ := (S.seamParam j ⟨p.1.1.1, p.2⟩).1.1
        set φ := (S.seamParam j ⟨p.1.1.1, p.2⟩).1.2
        have hsum : ‖(θ : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16 :=
          (S.seamParam j ⟨p.1.1.1, p.2⟩).2
        have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
          (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp p.1.2.2)
        have hθsq : ‖(θ : Euc2) - torusBaseE0‖ ^ 2 = 2 - 2 * θ.1 0 := by
          rw [euc2_norm_sq_expand]; simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
          have hs := euc2_norm_sq_expand θ.1; rw [mem_sphere_zero_iff_norm.mp θ.2] at hs; linarith only [hs]
        have hφsq : ‖(φ : Euc2) - torusBaseE0‖ ^ 2 = 2 - 2 * φ.1 0 := by
          rw [euc2_norm_sq_expand]; simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
          have hs := euc2_norm_sq_expand φ.1; rw [mem_sphere_zero_iff_norm.mp φ.2] at hs; linarith only [hs]
        change -(1 / 2 : ℝ) < (torusThickInvTheta (torusThickMap θ.1 φ.1 p.1.2.1)) 0 ∧
          (0 : ℝ) < (torusThickInvPhi (torusThickMap θ.1 φ.1 p.1.2.1)) 0
        rw [hinv.1, hinv.2.1]
        exact ⟨by linarith only [hθsq, hsum, sq_nonneg ‖(φ : Euc2) - torusBaseE0‖],
          by linarith only [hφsq, hsum, sq_nonneg ‖(θ : Euc2) - torusBaseE0‖]⟩
      · exact Or.inl ⟨htor_W0 hw, hbase⟩
    have hFW_open : IsOpen (S.torusMap j '' W) :=
      isOpen_image_of_contMDiffOn_bijective_fderiv (S.isOpen_torusOpenDom j)
        (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) hW_open (fun _ hw => (hW0_U0 (hW_sub_W0 hw)).1.1)
    obtain ⟨δ, hδ0, hδ_sub⟩ := htor_cpt.exists_thickening_subset_open hW_open htor_W
    refine ⟨W, inv, δ, hδ0, hW_open, htor_W,
      fun _ hw => (hW0_U0 (hW_sub_W0 hw)).1.1,
      fun _ hw => (hW0_U0 (hW_sub_W0 hw)).1.2,
      hFW_open,
      by rintro _ ⟨z, hz, rfl⟩; exact (hW0_U0 (hW_sub_W0 hz)).2,
      hinv_cd0.mono (image_mono hW_sub_W0),
      fun z hz => hleft0 z (hW_sub_W0 hz),
      fun y hy => hright0 y (image_mono hW_sub_W0 hy),
      fun w hw hcond => ?_, hδ_sub⟩
    rcases hw with ⟨_, hnb⟩ | ⟨_, hθ, hφ⟩
    · exact hnb
    · rcases hcond with h1 | h2 <;> linarith
  choose W_big inv_big δ_W hδW_pos hW_open htor_W hW_dom hW_tdom hFW_open hFW_Vj hinv_cd hleft hright hbase_av hδW_sub using hW_ex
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
    fun j => ⟨hW_open j, htor_W j, hW_dom j, hW_tdom j, hFW_open j, (hFW_Vj j).trans (hVj_sub j),
      hinv_cd j, hleft j, hright j, hbase_av j⟩,
    fun j₁ j₂ hne => (hVj_pw hne).mono (hFW_Vj j₁) (hFW_Vj j₂), ?_, ?_⟩
  · intro j θ φ v hθ hφ hθ0 hα hv
    have hle := v2Asm_theta0_le_neg_half hθ hθ0 hα
    have hp : (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
      have hsq : ‖θ - torusBaseE0‖ ^ 2 = 2 - 2 * θ 0 := by
        rw [euc2_norm_sq_expand]; simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
        have hs := euc2_norm_sq_expand θ; rw [hθ] at hs; linarith only [hs]
      nlinarith only [hsq, hle, sq_nonneg ‖φ - torusBaseE0‖]
    exact hthick_mem j θ φ v hθ hφ hp hv
  · intro j θ φ v hθ hφ hφ0 hβ hv
    have hle := v2Asm_theta0_le_neg_half hφ hφ0 hβ
    have hp : (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 := by
      have hsq : ‖φ - torusBaseE0‖ ^ 2 = 2 - 2 * φ 0 := by
        rw [euc2_norm_sq_expand]; simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
        have hs := euc2_norm_sq_expand φ; rw [hφ] at hs; linarith only [hs]
      nlinarith only [hsq, hle, sq_nonneg ‖θ - torusBaseE0‖]
    exact hthick_mem j θ φ v hθ hφ hp hv

end TorusPushOffOpenEmb

/-! ## Part 3 — Exact Polar Coordinates, Wall Bounds & `symBand` Bounds on `extBasisModel4D` -/

section ExtBasisBounds

lemma v2Asm_abs_sin_ge_of_abs_le_eighth {x : ℝ} (hx : |x| ≤ 1 / 8) :
    (15 / 16 : ℝ) * |x| ≤ |Real.sin x| := by
  have hy0 : 0 ≤ |x| := abs_nonneg x
  have hsin_abs : |Real.sin x| = Real.sin |x| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith only [hx, Real.pi_gt_d2, abs_of_nonneg h]))]
    · have hpos_sin : 0 ≤ Real.sin (-x) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h) (by linarith only [hx, Real.pi_gt_d2, abs_of_nonpos h])
      rw [abs_of_nonpos h, ← abs_neg (Real.sin x), ← Real.sin_neg, abs_of_nonneg hpos_sin]
  rw [hsin_abs]
  rcases eq_or_lt_of_le hy0 with h0 | hpos
  · rw [← h0, Real.sin_zero, mul_zero]
  · have hcube := Real.sin_gt_sub_cube hpos
    have hx2 : |x| ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith only [hx, hy0]
    nlinarith only [hcube, hx2, hy0]

/-- Exact polar coordinates, tube-wall disjunction, and `symBand` inequalities on the standardized
exterior collar `extBasisModel4D side (collarLinMap Λ (euc2ProdToEuc4 (u, w)))`. -/
theorem v2Asm_extBasis_collar_bounds (side : Bool) {Λ : ℝ} (hΛ0 : 0 < Λ) (hΛ1 : Λ ≤ 1 / 2)
    {u w : Euc2} (hu_lo : 3 / 4 ≤ ‖u‖) (hu_hi : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    let z := extBasisModel4D side (collarLinMap Λ (euc2ProdToEuc4 (u, w)))
    let r := 1 + Λ * (1 - ‖u‖)
    let dir := ‖u‖⁻¹ • u
    z ∈ torusThickOpenDom ∧
    torusThickInvTheta z = (if side then rotAngle2D (w 0 / 8) torusAntiE0 else dir) ∧
    torusThickInvPhi z = (if side then dir else rotAngle2D (w 0 / 8) torusAntiE0) ∧
    torusThickInvV z = r • rotAngle2D (w 1 / 8) (if side then torusAntiE0 else torusBaseE0) ∧
    ‖torusThickInvV z‖ = r ∧
    (dir 0 < 1 → z ∈ torusPolarAngleImg (if side then (-1 : ℝ) else 1)) ∧
    torusUnitAngle (if side then torusThickInvTheta z else torusThickInvPhi z) = (1 / 8 : ℝ) * w 0 ∧
    Real.arctan ((torusThickInvV z) 1 / (torusThickInvV z) 0) = (1 / 8 : ℝ) * w 1 ∧
    (13 / 16 ≤ ‖w‖ →
      (1 / 22 : ℝ) ≤ |(torusThickInvV z) 1| ∨
      (88 / 1024 : ℝ) ≤ |torusUnitAngle (if side then torusThickInvTheta z else torusThickInvPhi z)|) ∧
    (‖w‖ ≤ 5 / 8 → |w 1| ≤ 1 / 16 →
      |(torusThickInvV z) 1| < 1 / 64 ∧
      |torusUnitAngle (if side then torusThickInvTheta z else torusThickInvPhi z)| ≤ 5 / 64 ∧
      (side = false → (15 / 16 : ℝ) < (torusThickInvV z) 0) ∧
      (side = true → (torusThickInvV z) 0 < -(15 / 16 : ℝ))) := by
  intro z r dir
  have hu_pos : 0 < ‖u‖ := by linarith
  have hcl_norm : ‖(euc4ToEuc2Prod (collarLinMap Λ (euc2ProdToEuc4 (u, w)))).1‖ = 1 - Λ * (1 - ‖u‖) := by
    have h1 : 0 < 1 - Λ * (1 - ‖u‖) := by nlinarith
    have h := collarLinMap_norm_fst (Λ := Λ) (z := euc2ProdToEuc4 (u, w))
      (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu_pos)
      (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using h1)
    simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using h
  have hcl_snd : (euc4ToEuc2Prod (collarLinMap Λ (euc2ProdToEuc4 (u, w)))).2 = w := by
    rw [collarLinMap_snd, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hcl_dir : ‖(euc4ToEuc2Prod (collarLinMap Λ (euc2ProdToEuc4 (u, w)))).1‖⁻¹ •
      (euc4ToEuc2Prod (collarLinMap Λ (euc2ProdToEuc4 (u, w)))).1 = dir := by
    have h1 : 0 < 1 - Λ * (1 - ‖u‖) := by nlinarith
    rw [hcl_norm]
    unfold collarLinMap; simp only [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
    rw [← mul_assoc, inv_mul_cancel₀ h1.ne', one_mul]
  have hr_ge1 : 1 ≤ r := by dsimp only [r]; nlinarith
  have hr_le : r ≤ 9 / 8 := by dsimp only [r]; nlinarith
  have hdir_norm : ‖dir‖ = 1 := by
    dsimp only [dir]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
  have hanti : ‖torusAntiE0‖ = 1 := by
    have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
    nlinarith only [hsq, norm_nonneg torusAntiE0]
  have hcross_norm : ‖rotAngle2D (w 0 / 8) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, hanti]
  have hbase_side_norm : ‖if side then torusAntiE0 else torusBaseE0‖ = 1 := by
    cases side <;> simp [hanti, norm_torusBaseE0]
  have hv_norm : ‖r • rotAngle2D (w 1 / 8) (if side then torusAntiE0 else torusBaseE0)‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), norm_rotAngle2D, hbase_side_norm, mul_one]
  have hz_eq : z = torusThickMap (if side then rotAngle2D (w 0 / 8) torusAntiE0 else dir)
      (if side then dir else rotAngle2D (w 0 / 8) torusAntiE0)
      (r • rotAngle2D (w 1 / 8) (if side then torusAntiE0 else torusBaseE0)) := by
    dsimp only [z, extBasisModel4D]
    rw [hcl_snd, hcl_dir, hcl_norm]
    have hr2 : 2 - (1 - Λ * (1 - ‖u‖)) = r := by dsimp only [r]; ring
    rw [hr2]
  have hz_dom : collarLinMap Λ (euc2ProdToEuc4 (u, w)) ∈ extBasisDom :=
    extBasisDom_of_band (by rw [hcl_norm]; nlinarith) (by rw [hcl_norm]; nlinarith) (by rw [hcl_snd]; exact hw)
  have hinv := extBasisModel4D_torusInv side hz_dom
  have hz_tdom : z ∈ torusThickOpenDom := hinv.1
  have hθ_eq : torusThickInvTheta z = (if side then rotAngle2D (w 0 / 8) torusAntiE0 else dir) := by
    have h := hinv.2.1; simpa only [hcl_snd, hcl_dir] using h
  have hφ_eq : torusThickInvPhi z = (if side then dir else rotAngle2D (w 0 / 8) torusAntiE0) := by
    have h := hinv.2.2.1; simpa only [hcl_snd, hcl_dir] using h
  have hv_eq : torusThickInvV z = r • rotAngle2D (w 1 / 8) (if side then torusAntiE0 else torusBaseE0) := by
    have h := hinv.2.2.2.1
    have hr2 : 2 - (1 - Λ * (1 - ‖u‖)) = r := by dsimp only [r]; ring
    simpa only [hcl_snd, hcl_norm, hr2] using h
  have hvn_eq : ‖torusThickInvV z‖ = r := by rw [hv_eq, hv_norm]
  have hw0_abs : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw
  have hw1_abs : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw
  have hcross_ang : torusUnitAngle (if side then torusThickInvTheta z else torusThickInvPhi z) = (1 / 8 : ℝ) * w 0 := by
    have h1 : (if side then torusThickInvTheta z else torusThickInvPhi z) = rotAngle2D (w 0 / 8) torusAntiE0 := by
      cases side <;> simp [hθ_eq, hφ_eq]
    rw [h1, torusUnitAngle_rotAngle2D (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hw0_abs, Real.pi_gt_d2])]
    ring
  have hcos_pos : 0 < Real.cos (w 1 / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [(abs_le.mp hw1_abs).1, Real.pi_gt_d2],
      by linarith only [(abs_le.mp hw1_abs).2, Real.pi_gt_d2]⟩
  have hv0_eq : (torusThickInvV z) 0 = (if side then -r else r) * Real.cos (w 1 / 8) := by
    rw [hv_eq]; cases side <;> simp [rotAngle2D, torusBaseE0, torusAntiE0]
  have hv1_eq : (torusThickInvV z) 1 = (if side then -r else r) * Real.sin (w 1 / 8) := by
    rw [hv_eq]; cases side <;> simp [rotAngle2D, torusBaseE0, torusAntiE0]
  have harctan : Real.arctan ((torusThickInvV z) 1 / (torusThickInvV z) 0) = (1 / 8 : ℝ) * w 1 := by
    rw [hv1_eq, hv0_eq]
    have hne : (if side then -r else r) ≠ 0 := by cases side <;> simp <;> linarith
    rw [mul_div_mul_left _ _ hne, ← Real.tan_eq_sin_div_cos,
      Real.arctan_tan (by linarith only [(abs_le.mp hw1_abs).1, Real.pi_gt_d2])
        (by linarith only [(abs_le.mp hw1_abs).2, Real.pi_gt_d2])]
    ring
  have hpol : dir 0 < 1 → z ∈ torusPolarAngleImg (if side then (-1 : ℝ) else 1) := fun hdir0 => by
    have hcross0 : (rotAngle2D (w 0 / 8) torusAntiE0) 0 < 1 := by
      simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
      have hc : Real.cos (w 0 / 8) > 0 :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith only [(abs_le.mp hw0_abs).1, Real.pi_gt_d2],
          by linarith only [(abs_le.mp hw0_abs).2, Real.pi_gt_d2]⟩
      linarith
    refine ⟨hz_tdom, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hθ_eq]; cases side
      · simpa using hdir0
      · simpa using hcross0
    · rw [hφ_eq]; cases side
      · simpa using hcross0
      · simpa using hdir0
    · rw [hvn_eq]; linarith
    · rw [hvn_eq]; linarith
    · rw [hv0_eq]; cases side <;> simp only [↓reduceIte, Bool.false_eq_true, mul_neg, neg_mul, neg_neg] <;> nlinarith
  refine ⟨hz_tdom, hθ_eq, hφ_eq, hv_eq, hvn_eq, hpol, hcross_ang, harctan, ?_, ?_⟩
  · intro h13
    by_cases hlt : |(torusThickInvV z) 1| < 1 / 22
    · right
      have hv1_abs : |(torusThickInvV z) 1| = r * |Real.sin (w 1 / 8)| := by
        rw [hv1_eq, abs_mul]; cases side <;> simp [abs_of_pos (by linarith : 0 < r)]
      have harg : |w 1 / 8| ≤ 1 / 8 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hw1_abs]
      have hsin_ge := v2Asm_abs_sin_ge_of_abs_le_eighth harg
      have hsin_lt : |Real.sin (w 1 / 8)| < 1 / 22 := by nlinarith only [hv1_abs, hlt, hr_ge1, abs_nonneg (Real.sin (w 1 / 8))]
      have hw1_lt : |w 1| < 64 / 165 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at hsin_ge; linarith only [hsin_ge, hsin_lt]
      have hw_sq : w 0 ^ 2 + w 1 ^ 2 = ‖w‖ ^ 2 := (euc2_norm_sq_expand w).symm
      have hw1_sq : w 1 ^ 2 < (64 / 165 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [hw1_lt, abs_nonneg (w 1)]
      have hw0_sq : (88 / 128 : ℝ) ^ 2 ≤ w 0 ^ 2 := by
        have h13_sq : (13 / 16 : ℝ) ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith only [h13]
        nlinarith only [hw_sq, hw1_sq, h13_sq]
      have hw0_ge : (88 / 128 : ℝ) ≤ |w 0| := by rw [← sq_abs (w 0)] at hw0_sq; nlinarith only [hw0_sq, abs_nonneg (w 0)]
      rw [hcross_ang, abs_mul, abs_of_pos (by norm_num)]; linarith only [hw0_ge]
    · left; exact not_lt.mp hlt
  · intro hw58 hw116
    have hv1_abs : |(torusThickInvV z) 1| = r * |Real.sin (w 1 / 8)| := by
      rw [hv1_eq, abs_mul]; cases side <;> simp [abs_of_pos (by linarith : 0 < r)]
    have hsin_le : |Real.sin (w 1 / 8)| ≤ |w 1 / 8| := Real.abs_sin_le_abs
    have hw1_8 : |w 1 / 8| ≤ 1 / 128 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hw116]
    have hw0_58 : |w 0| ≤ 5 / 8 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw58
    have hcos_ge : (15 / 16 : ℝ) < Real.cos (w 1 / 8) := by
      have h := Real.one_sub_sq_div_two_le_cos (x := w 1 / 8)
      have hsq : (w 1 / 8) ^ 2 ≤ (1 / 128 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith only [hw1_8, abs_nonneg (w 1 / 8)]
      linarith only [h, hsq]
    refine ⟨by nlinarith only [hv1_abs, hsin_le, hw1_8, hr_le, hr_ge1, abs_nonneg (Real.sin (w 1 / 8))],
      by rw [hcross_ang, abs_mul, abs_of_pos (by norm_num)]; linarith only [hw0_58],
      fun hf => by rw [hv0_eq, hf]; simp only [Bool.false_eq_true, ↓reduceIte]; nlinarith only [hr_ge1, hcos_ge],
      fun ht => by rw [hv0_eq, ht]; simp only [↓reduceIte]; nlinarith only [hr_ge1, hcos_ge]⟩

end ExtBasisBounds

/-! ## Part 4 — Sharp-Range Symmetric Surface-Stage Contraction -/

section SharpSymContract

set_option maxHeartbeats 1200000 in
/-- **Sharp-Range Symmetric Surface-Stage Contraction (`v2Asm_symmetricContractSurfaceStage_sharp`)**:
Same construction as `symmetricContractSurfaceStage`, exporting the EXACT sharp handle-by-handle range
inclusion `Set.range C.disc.framing ⊆ S.baseMap '' puncturedDiscBase ∪
(⋃ j, S.torusMap j '' (W_tor j ∩ {SymTorusInvariant (R_tube j) ∧ B_wall})) ∪ ⋃ C_A.symBand ∪ ⋃ C_B.symBand`
with `S.torusMap j '' W_tor j ⊆ V_amb`! -/
theorem v2Asm_symmetricContractSurfaceStage_sharp
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (C_A : ∀ j : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisA j))
    (hCA_disj : ∀ j : Fin S.toThickened.genus,
      Disjoint ((C_A j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S.toThickened.thickening)
    (C_B : ∀ j : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisB j))
    (hCB_disj : ∀ j : Fin S.toThickened.genus,
      Disjoint ((C_B j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S.toThickened.thickening)
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : ∀ j : Fin S.toThickened.genus, S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K) :
    ∃ (C : SmoothCap4D b) (r_col : ℝ) (R_tube : Fin S.toThickened.genus → ℝ)
      (W_tor : Fin S.toThickened.genus → Set Euc4),
      r_col < 1 ∧
      (∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
        C.disc.framing p = S.baseMap (handleToEuc4 p)) ∧
      (∀ j : Fin S.toThickened.genus, 0 < R_tube j ∧ R_tube j ≤ 1 / 1024) ∧
      (∀ j : Fin S.toThickened.genus,
        IsOpen (W_tor j) ∧ modelPuncturedTorus4D ⊆ W_tor j ∧ W_tor j ⊆ S.torusOpenDom j ∧
        Set.InjOn (S.torusMap j) (W_tor j) ∧ S.torusMap j '' W_tor j ⊆ V_amb) ∧
      Pairwise (fun j₁ j₂ : Fin S.toThickened.genus =>
        Disjoint (S.torusMap j₁ '' W_tor j₁) (S.torusMap j₂ '' W_tor j₂)) ∧
      Set.range C.disc.framing ⊆
        S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) ∪
          (⋃ j : Fin S.toThickened.genus,
            S.torusMap j '' (W_tor j ∩ {w : Euc4 | SymTorusInvariant (R_tube j) w ∧
              (‖torusThickInvV w‖ ≤ 3 / 2 → (torusThickInvPhi w) 0 ≤ -(15 / 16 : ℝ) →
                |(torusThickInvPhi w) 1| ≤ 1 / 64 → (torusThickInvTheta w) 0 < -(1 / 2 : ℝ))})) ∪
          (⋃ j : Fin S.toThickened.genus, (C_A j).symBand) ∪
          (⋃ j : Fin S.toThickened.genus, (C_B j).symBand) ∧
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S.toThickened.thickening \ Set.range b.map) ∪
          (⋃ j : Fin S.toThickened.genus, (C_A j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          (⋃ j : Fin S.toThickened.genus, (C_B j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          V_amb := by
  classical
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  have hb_closed : IsClosed (Set.range b.map) := (isCompact_range b.isEmbedding.continuous).isClosed
  let V_nb : Set M := V_amb ∩ (Set.range b.map)ᶜ
  have hVnb_open : IsOpen V_nb := hVamb_open.inter hb_closed.isOpen_compl
  have hVnb_K : Disjoint V_nb K := hVamb_K.mono_left inter_subset_left
  have hVnb_b : Disjoint V_nb (Set.range b.map) := disjoint_compl_left.mono_left inter_subset_right
  have htor_cpt : IsCompact modelPuncturedTorus4D := by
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
  have htor_disj_bdy : ∀ j : Fin g, Disjoint (S.torusMap j '' modelPuncturedTorus4D) (Set.range b.map) := fun j => by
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
    have hq : S.baseMap (handleToEuc4 (punctureSeamMap g hg j q)) = S.torusMap j w := by rwa [hq_eq]
    have hp_eq : S.baseMap (handleToEuc4 p.1) = S.baseMap (handleToEuc4 (punctureSeamMap g hg j q)) :=
      (S.agrees_b p).trans (hp.trans hq.symm)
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
  have hδ_handle : ∀ j : Fin g, ∃ δ > 0,
      Metric.thickening δ (S.torusMap j '' modelPuncturedTorus4D) ⊆
        V_nb ∩ (⋃ l : {l : Fin g // l ≠ j}, S.torusMap l.1 '' modelPuncturedTorus4D)ᶜ := fun j => by
    have hcl : IsClosed (⋃ l : {l : Fin g // l ≠ j}, S.torusMap l.1 '' modelPuncturedTorus4D) :=
      isClosed_iUnion_of_finite fun l => (hKtor_cpt l.1).isClosed
    refine (hKtor_cpt j).exists_thickening_subset_open (hVnb_open.inter hcl.isOpen_compl) fun y hy => ?_
    refine ⟨⟨hVamb_tor j hy, Set.disjoint_left.mp (htor_disj_bdy j) hy⟩, ?_⟩
    intro hU; rcases mem_iUnion.mp hU with ⟨⟨l, hne⟩, hl⟩
    exact Set.disjoint_left.mp (S.torus_pw_disjoint hne) hl hy
  choose δ_h hδh_pos hδh_sub using hδ_handle
  let sδ : Finset ℝ := Finset.univ.image δ_h
  have hsδ_ne : sδ.Nonempty := (Finset.univ_nonempty_iff.mpr ⟨⟨0, hg⟩⟩).image _
  let δ_all : ℝ := sδ.min' hsδ_ne
  have hδall_pos : 0 < δ_all := by
    dsimp only [δ_all]; rw [Finset.lt_min'_iff]; intro v hv
    rcases Finset.mem_image.mp hv with ⟨j, -, rfl⟩; exact hδh_pos j
  have hδall_le : ∀ j : Fin g, δ_all ≤ δ_h j := fun j =>
    Finset.min'_le sδ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  let V_j : Fin g → Set M := fun j => Metric.thickening (δ_all / 2) (S.torusMap j '' modelPuncturedTorus4D)
  have hVj_open : ∀ j : Fin g, IsOpen (V_j j) := fun _ => Metric.isOpen_thickening
  have hVj_sub_Vnb : ∀ j : Fin g, V_j j ⊆ V_nb := fun j =>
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
  have hVj_tor : ∀ j : Fin g, S.torusMap j '' modelPuncturedTorus4D ⊆ V_j j := fun j =>
    Metric.self_subset_thickening (by positivity) _
  have hps_base : ∀ (j : Fin g) (p : attachingRegion),
      punctureSeamMap g hg j p ∈ puncturedDiscBase g hg := fun j p k => by
    have hdist : ‖(punctureSeamMap g hg j p).1.1 - punctureCenter g j‖ = punctureRadius g := by
      simp only [punctureSeamMap, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (punctureRadius_pos hg), mem_sphere_zero_iff_norm.mp p.2, mul_one]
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
          ‖(punctureSeamMap g hg j p).1.1 - punctureCenter g k‖ +
          ‖(punctureSeamMap g hg j p).1.1 - punctureCenter g j‖ := by
        rw [show punctureCenter g k - punctureCenter g j =
            ((punctureSeamMap g hg j p).1.1 - punctureCenter g j) -
            ((punctureSeamMap g hg j p).1.1 - punctureCenter g k) by abel]
        exact (norm_sub_le _ _).trans (by rw [add_comm])
      linarith only [htri, hdist, hcoord, h1, h2]
  have hmk_seam : ∀ j : Fin g, ∃ b_j : FramedDiskBoundary M K,
      ∀ p : attachingRegion,
        b_j.map p = S.baseMap (affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1)) := fun j => by
    have haff : ∀ p : attachingRegion,
        affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1) =
          handleToEuc4 (punctureSeamMap g hg j p) := fun p => by
      simp [affDisc4D, handleToEuc4, punctureSeamMap, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hcont : Continuous (fun p : attachingRegion =>
        S.baseMap (affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1))) :=
      (S.contMDiffOn_baseMap).continuousOn.comp_continuous
        ((contDiff_affDisc4D _ _).continuous.comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val))
        fun p => by rw [haff p]; exact S.base_subset_dom ⟨_, hps_base j p, rfl⟩
    have hinj : Function.Injective (fun p : attachingRegion =>
        S.baseMap (affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1))) := fun p₁ p₂ hEq => by
      dsimp only at hEq; rw [haff p₁, haff p₂] at hEq
      have h1 := S.injOn_base ⟨_, hps_base j p₁, rfl⟩ ⟨_, hps_base j p₂, rfl⟩ hEq
      have h2 := isEmbedding_handleToEuc4.injective h1
      have h3 := congrArg (fun q : StandardHandle => (q.1 : Euc2)) h2
      have h4 := congrArg Prod.snd h2
      dsimp only [punctureSeamMap] at h3 h4
      have hu : p₁.1.1.1 = p₂.1.1.1 :=
        smul_right_injective Euc2 (punctureRadius_pos hg).ne' (add_left_cancel h3)
      exact Subtype.ext (Prod.ext (Subtype.ext hu) h4)
    refine ⟨{ map := fun p => S.baseMap (affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1))
              isEmbedding := (hcont.isClosedEmbedding hinj).isEmbedding
              disjoint_obstacle := S.toThickened.disjoint_K.mono_left (by
                rintro _ ⟨p, rfl⟩; dsimp only; rw [haff p, S.thickening_eq]
                exact Or.inl ⟨_, ⟨_, hps_base j p, rfl⟩, rfl⟩) }, fun _ => rfl⟩
  choose b_seam hb_seam using hmk_seam
  have hcontract_j : ∀ j : Fin g, ∃ (D : SmoothCap4D (b_seam j)) (W_tor : Set Euc4) (R_tube : ℝ),
      IsOpen W_tor ∧ modelPuncturedTorus4D ⊆ W_tor ∧ W_tor ⊆ S.torusOpenDom j ∧ Set.InjOn (S.torusMap j) W_tor ∧
      S.torusMap j '' W_tor ⊆ V_j j ∧ 0 < R_tube ∧ R_tube ≤ 1 / 1024 ∧
      Set.range D.disc.framing ⊆ (S.torusMap j '' (W_tor ∩ {w | SymTorusInvariant R_tube w ∧
        (‖torusThickInvV w‖ ≤ 3 / 2 → (torusThickInvPhi w) 0 ≤ -(15 / 16 : ℝ) →
          |(torusThickInvPhi w) 1| ≤ 1 / 64 → (torusThickInvTheta w) 0 < -(1 / 2 : ℝ))})) ∪
        (C_A j).symBand ∪ (C_B j).symBand ∧
      Set.range D.disc.framing ⊆ (S.torusMap j '' modelPuncturedTorus4D) ∪ (C_A j).symBand ∪
        (C_B j).symBand ∪ V_j j ∧
      Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) := fun j =>
    contractPuncturedTorusSym S j (C_A j) (hCA_disj j) (C_B j) (hCB_disj j) (b_seam j) (hb_seam j)
      (V_j j) (hVj_open j) (hVj_tor j) (hVnb_K.mono_left (hVj_sub_Vnb j))
  choose D_handle W_tor R_tube hWtor_open htor_sub_W hW_sub_dom htor_injW hW_sub_Vj hR0 hR_le
    hD_rng_inv hD_rng_M hD_disj using hcontract_j
  let W_outer : Fin g → Set Euc4 := fun j =>
    W_tor j ∩ {w : Euc4 | SymTorusInvariant (R_tube j) w} ∩
      (fun w => (torusThickInvPhi w) 0) ⁻¹' Set.Ioi (0 : ℝ)
  have hWouter_open : ∀ j : Fin g, IsOpen (W_outer j) := fun j => by
    have hcont : ContinuousOn (fun w => (torusThickInvPhi w) 0)
        (W_tor j ∩ {w : Euc4 | SymTorusInvariant (R_tube j) w}) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        (((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn)).mono
          (fun _ hw => hw.2.1)
    exact hcont.isOpen_inter_preimage ((hWtor_open j).inter (isOpen_symTorusInvariant (R_tube j))) isOpen_Ioi
  let V_outer : Set M := V_nb ∩ (⋃ j : Fin g, S.torusMap j '' W_outer j)
  have hVouter_open : IsOpen V_outer :=
    hVnb_open.inter (isOpen_iUnion fun j =>
      isOpen_image_of_contMDiffOn_bijective_fderiv (S.isOpen_torusOpenDom j)
        (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j)
        (hWouter_open j) (inter_subset_left.trans (inter_subset_left.trans (hW_sub_dom j))))
  have hVouter_seam : ∀ j : Fin g, Set.range (b_seam j).map ⊆ V_outer := fun j => by
    rintro _ ⟨p, rfl⟩
    rw [hb_seam j p]
    have haff : affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1) =
        handleToEuc4 (punctureSeamMap g hg j p) := by
      simp [affDisc4D, handleToEuc4, punctureSeamMap, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [haff, S.seam_glue j p]
    set θ := (S.seamParam j ⟨p.1.1.1, p.2⟩).1.1
    set φ := (S.seamParam j ⟨p.1.1.1, p.2⟩).1.2
    have hsum : ‖(θ : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16 :=
      (S.seamParam j ⟨p.1.1.1, p.2⟩).2
    have htor : torusThickMap θ.1 φ.1 p.1.2.1 ∈ modelPuncturedTorus4D :=
      ⟨((θ, φ), p.1.2), ⟨le_of_eq hsum.symm, mem_univ _⟩, rfl⟩
    have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp p.1.2.2)
    have hθsq : ‖(θ : Euc2) - torusBaseE0‖ ^ 2 = 2 - 2 * θ.1 0 := by
      rw [euc2_norm_sq_expand]; simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
      have hs := euc2_norm_sq_expand θ.1; rw [mem_sphere_zero_iff_norm.mp θ.2] at hs; linarith only [hs]
    have hφsq : ‖(φ : Euc2) - torusBaseE0‖ ^ 2 = 2 - 2 * φ.1 0 := by
      rw [euc2_norm_sq_expand]; simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
      have hs := euc2_norm_sq_expand φ.1; rw [mem_sphere_zero_iff_norm.mp φ.2] at hs; linarith only [hs]
    have hθ0 : 0 < (torusThickInvTheta (torusThickMap θ.1 φ.1 p.1.2.1)) 0 := by
      rw [hinv.1]; linarith only [hθsq, hsum, sq_nonneg ‖(φ : Euc2) - torusBaseE0‖]
    have hφ0 : 7 / 8 < (torusThickInvPhi (torusThickMap θ.1 φ.1 p.1.2.1)) 0 := by
      rw [hinv.2.1]; linarith only [hφsq, hsum, sq_nonneg ‖(θ : Euc2) - torusBaseE0‖]
    exact ⟨⟨hVamb_tor j ⟨_, htor, rfl⟩, Set.disjoint_left.mp (htor_disj_bdy j) ⟨_, htor, rfl⟩⟩,
      mem_iUnion.mpr ⟨j, _, ⟨⟨htor_sub_W j htor, symTorusInvariant_of_pos_theta_phi78 (hR_le j)
        (modelPuncturedTorus4D_subset_openDom htor) hθ0 hφ0⟩,
        Set.mem_preimage.mpr (Set.mem_Ioi.mpr (by linarith only [hφ0]))⟩, rfl⟩⟩
  have hcr_in : ∀ j : Fin g, ‖punctureCenter g j‖ + punctureRadius g < 1 := fun j => by
    have hlt := punctureCenter_norm_add_radius_lt_quarter hg j; linarith only [hlt]
  have hcr_disj : Pairwise fun j₁ j₂ : Fin g =>
      punctureRadius g + punctureRadius g < ‖punctureCenter g j₁ - punctureCenter g j₂‖ := fun j₁ j₂ hne => by
    have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
    have hne_val : (j₁.1 : ℕ) ≠ j₂.1 := fun h => hne (Fin.ext h)
    have hdiff_ge : (1 : ℝ) ≤ |(j₁.1 : ℝ) - (j₂.1 : ℝ)| := by
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have h1 : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith only [h1])]; linarith only [h1]
      · have h1 : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith only [h1])]; linarith only [h1]
    have hcoord : |(punctureCenter g j₁ - punctureCenter g j₂) 0| ≤ ‖punctureCenter g j₁ - punctureCenter g j₂‖ :=
      Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (0 : Fin 2)
    have hsub0 : (punctureCenter g j₁ - punctureCenter g j₂) 0 = ((j₁.1 : ℝ) - (j₂.1 : ℝ)) / (4 * (g : ℝ)) := by
      simp only [PiLp.sub_apply, punctureCenter, Matrix.cons_val_zero]; field_simp [hg'.ne']; ring
    rw [hsub0, abs_div, abs_of_pos (show (0 : ℝ) < 4 * (g : ℝ) by positivity)] at hcoord
    have h1 : 1 / (4 * (g : ℝ)) ≤ |(j₁.1 : ℝ) - (j₂.1 : ℝ)| / (4 * (g : ℝ)) :=
      div_le_div_of_nonneg_right hdiff_ge (by positivity)
    have h2 : punctureRadius g + punctureRadius g < 1 / (4 * (g : ℝ)) := by
      unfold punctureRadius
      rw [show (1 / (16 * (g : ℝ))) + 1 / (16 * (g : ℝ)) = 1 / (8 * (g : ℝ)) by field_simp [hg'.ne']; ring]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith only [hg']
    linarith only [hcoord, h1, h2]
  have hbase_K : Disjoint (S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) K :=
    S.toThickened.disjoint_K.mono_left (by rw [S.thickening_eq]; exact subset_union_left)
  obtain ⟨C, ε_col, hε_pos, hε_in, hC_far, hC_rng⟩ :=
    glueCapsIntoPuncturedBase4D (punctureCenter g) (fun _ => punctureRadius g)
      (fun _ => punctureRadius_pos hg) hcr_in hcr_disj
      S.baseMap S.baseOpenDom S.isOpen_baseOpenDom S.contMDiffOn_baseMap S.bij_fderiv_baseMap
      S.base_subset_dom S.injOn_base hbase_K S.agrees_b
      b_seam hb_seam D_handle hD_disj V_outer hVouter_open hVouter_seam
      (hVnb_K.mono_left inter_subset_left) (hVnb_b.mono_left inter_subset_left)
  have hC_sharp : Set.range C.disc.framing ⊆
      S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg) ∪
        (⋃ j : Fin g, S.torusMap j '' (W_tor j ∩ {w : Euc4 | SymTorusInvariant (R_tube j) w ∧
          (‖torusThickInvV w‖ ≤ 3 / 2 → (torusThickInvPhi w) 0 ≤ -(15 / 16 : ℝ) →
            |(torusThickInvPhi w) 1| ≤ 1 / 64 → (torusThickInvTheta w) 0 < -(1 / 2 : ℝ))})) ∪
        (⋃ j : Fin g, (C_A j).symBand) ∪ (⋃ j : Fin g, (C_B j).symBand) := by
    intro y hy
    rcases hC_rng hy with (hB | hD) | ⟨_, hV⟩
    · exact Or.inl (Or.inl (Or.inl hB))
    · rcases mem_iUnion.mp hD with ⟨j, hj⟩
      rcases hD_rng_inv j hj with (hWk | hCA) | hCB
      · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hWk⟩)))
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hCA⟩))
      · exact Or.inr (mem_iUnion.mpr ⟨j, hCB⟩)
    · rcases mem_iUnion.mp hV with ⟨j, ⟨w, ⟨⟨hWj, hSj⟩, hφpos⟩, rfl⟩⟩
      exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, w,
        ⟨hWj, hSj, fun _ hφ0 _ => by have hpos : (0 : ℝ) < (torusThickInvPhi w) 0 := hφpos; linarith only [hpos, hφ0]⟩, rfl⟩)))
  have hC_open : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (S.toThickened.thickening \ Set.range b.map) ∪
        (⋃ j : Fin g, (C_A j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
        (⋃ j : Fin g, (C_B j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
        V_amb := by
    intro y hy
    have hy_nb : y ∉ Set.range b.map := Set.disjoint_left.mp C.open_disj_bdy hy
    have hy_rng : y ∈ Set.range C.disc.framing := by rcases hy with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
    rcases hC_sharp hy_rng with ((hB | hW) | hCA) | hCB
    · exact Or.inl (Or.inl (Or.inl ⟨by rw [S.thickening_eq]; exact Or.inl hB, hy_nb⟩))
    · rcases mem_iUnion.mp hW with ⟨j, ⟨w, ⟨hWj, _⟩, rfl⟩⟩
      exact Or.inr ((hVj_sub_Vnb j (hW_sub_Vj j ⟨w, hWj, rfl⟩)).1)
    · rcases mem_iUnion.mp hCA with ⟨j, ⟨p, _, rfl⟩⟩
      by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, p, mem_ball_zero_iff.mpr hlt, rfl⟩)))
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        have hmem := (C_A j).disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        exact Or.inr (hVamb_tor j ((S.basisA_subset_bdry j ⟨_, hmem.symm⟩).1))
    · rcases mem_iUnion.mp hCB with ⟨j, ⟨p, _, rfl⟩⟩
      by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, p, mem_ball_zero_iff.mpr hlt, rfl⟩))
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        have hmem := (C_B j).disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        exact Or.inr (hVamb_tor j ((S.basisB_subset_bdry j ⟨_, hmem.symm⟩).1))
  let sR : Finset ℝ := Finset.univ.image fun j : Fin g => ‖punctureCenter g j‖ + (1 + ε_col) * punctureRadius g
  have hsR_ne : sR.Nonempty := (Finset.univ_nonempty_iff.mpr ⟨⟨0, hg⟩⟩).image _
  let r_col : ℝ := sR.max' hsR_ne
  have hrcol_lt : r_col < 1 := by
    dsimp only [r_col]; rw [Finset.max'_lt_iff]; intro v hv
    rcases Finset.mem_image.mp hv with ⟨j, -, rfl⟩; exact hε_in j
  refine ⟨C, r_col, R_tube, W_tor, hrcol_lt, fun p hp => hC_far p fun j => ?_, fun j => ⟨hR0 j, hR_le j⟩,
    fun j => ⟨hWtor_open j, htor_sub_W j, hW_sub_dom j, htor_injW j, (hW_sub_Vj j).trans ((hVj_sub_Vnb j).trans inter_subset_left)⟩,
    fun j k hjk => (hVj_pw hjk).mono (hW_sub_Vj j) (hW_sub_Vj k), hC_sharp, hC_open⟩
  have hle : ‖punctureCenter g j‖ + (1 + ε_col) * punctureRadius g ≤ r_col :=
    Finset.le_max' sR _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have htri : ‖(p.1 : Euc2)‖ - ‖punctureCenter g j‖ ≤ ‖(p.1 : Euc2) - punctureCenter g j‖ := norm_sub_norm_le _ _
  linarith only [hp, hle, htri]

end SharpSymContract

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.v2Asm_family_transverse_caps
#print axioms Poincare4DModern.Core.v2Asm_torus_pushOff_openEmb
#print axioms Poincare4DModern.Core.v2Asm_extBasis_collar_bounds
#print axioms Poincare4DModern.Core.v2Asm_symmetricContractSurfaceStage_sharp
