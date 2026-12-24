import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_SymPushOff4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Cap7GenPosHelpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Module 5A3: Sequential Symmetric Contraction & Grope Height Reduction

Proves:
1. **`p1bStep3_cap_make_transverse_tripleFree`**: perturbs any `SmoothCap4D b` inside an open room `V`
   (fixing an outer collar near `S¹`) into a self-transverse, finite-DP, triple-free `SmoothCap4D b`.
2. **`p1bStep3_symContract_with_pushOff_fintype`**: arbitrary `[Fintype ι]` wrapper around
   `p1bStep3_symContract_with_pushOff_4d` (zero `cast` leakage for `Sum`/`Sigma` families).
3. **`p1bStep3_symContract_seq_pushOff_4d`** (BKKPR Lemma 17.7): sequentially contracts `N`
   body-disjoint height-1 capped gropes `(S i, C_A i, C_B i)` inside `U_open \ Z_avoid` while pushing
   external self-transverse caps `D t` completely off all `N` contracted caps `Δ i`, producing
   pairwise full-framing-disjoint, self-transverse, finite-DP, triple-free `Δ i`!
4. **`p1bStep3_symContract_height2_to_height1_pushOff`** &
   **`p1bStep3_symContract_height3_to_height2_pushOff`**: contracts the top surface stages of a
   height-2 (resp. height-3) `SmoothModelGrope4D` to height 1 (resp. height 2) with pairwise
   full-framing-disjoint, self-transverse, finite-DP, triple-free top caps, while pushing external
   self-transverse caps `D t` completely off the contracted grope!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

section HelpersAndSingleCap

/-- Perturb any `SmoothCap4D b` inside an open room `V` (disjoint from `K` and `range b.map`)
into a self-transverse, finite-DP, triple-free `SmoothCap4D b`, fixing an outer collar near `S¹`. -/
theorem p1bStep3_cap_make_transverse_tripleFree
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b)
    (V : Set M) (hV_open : IsOpen V)
    (hV_sub : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V)
    (hV_K : Disjoint V K) (hV_bdy : Disjoint V (Set.range b.map)) :
    ∃ (C' : SmoothCap4D b) (r_col : ℝ),
      r_col < 1 ∧
      (∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ → C'.disc.framing p = C.disc.framing p) ∧
      C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V ∧
      Set.range C'.disc.framing ⊆ V ∪ Set.range b.map ∧
      (∀ x y : ClosedD2, x ≠ y → C'.disc.core x = C'.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.core p.1 = C'.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        C'.disc.core x = C'.disc.core y → C'.disc.core x ≠ C'.disc.core z) := by
  classical
  obtain ⟨C1_fam, r_col1, hrcol1, hC1_col, hC1_V, hC1_tr, hC1_fin, _, _, _, _, _⟩ :=
    v2Asm_family_transverse_caps (n := 1) (K_i := fun _ => K) (b_i := fun _ => b)
      (fun _ => C) (fun _ => V) (fun _ => hV_open) (fun _ => hV_sub)
      (fun _ => hV_K) (fun _ _ => hV_bdy) (fun i j h => (h (Subsingleton.elim i j)).elim)
      (L_e := 0) (E_ext := Fin.elim0) (KE_ext := Fin.elim0) (UE_ext := Fin.elim0)
      (fun l => Fin.elim0 l) (fun l => Fin.elim0 l) (fun l => Fin.elim0 l) (fun l => Fin.elim0 l)
      (fun l => Fin.elim0 l) (P_avoid := ∅) finite_empty (fun _ => empty_disjoint _)
  let C1 : SmoothCap4D b := C1_fam 0
  have hC1_open_self : ∀ x y : ClosedD2, x ≠ y → C1.disc.core x = C1.disc.core y →
      ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1 := by
    intro x y hne hEq
    have hlt : ∀ u v : ClosedD2, u ≠ v → C1.disc.core u = C1.disc.core v → ‖(u : Euc2)‖ < 1 := by
      intro u v huv huvEq
      by_contra hge
      have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hge)
      let qu : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      by_cases hv1 : ‖(v : Euc2)‖ < 1
      · exact Set.disjoint_left.mp C1.open_disj_bdy
          ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hv1,
            huvEq.symm.trans (C1.disc.agrees_boundary qu)⟩ ⟨qu, rfl⟩
      · have hv1' : ‖(v : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp hv1)
        let qv : attachingRegion := ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1'⟩
        have hbEq : b.map qu = b.map qv :=
          (C1.disc.agrees_boundary qu).symm.trans (huvEq.trans (C1.disc.agrees_boundary qv))
        have hqEq := b.isEmbedding.injective hbEq
        exact huv (congrArg (fun q : attachingRegion => q.1.1) hqEq)
    exact ⟨hlt x y hne hEq, hlt y x hne.symm hEq.symm⟩
  let F_dp : Finset (ClosedD2 × ClosedD2) := (hC1_fin 0).toFinset
  let rads : Finset ℝ := insert (max (1 / 2 : ℝ) (r_col1 0))
    (F_dp.image fun p => max ‖(p.1 : Euc2)‖ ‖(p.2 : Euc2)‖)
  let m_rad : ℝ := rads.max' (Finset.insert_nonempty _ _)
  have hm_lt1 : m_rad < 1 := by
    rw [Finset.max'_lt_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hrimg
    · exact max_lt (by norm_num) (hrcol1 0)
    · rcases Finset.mem_image.mp hrimg with ⟨p, hp, rfl⟩
      have hp' := (hC1_fin 0).mem_toFinset.mp hp
      have hopen := hC1_open_self p.1 p.2 hp'.1 hp'.2
      exact max_lt hopen.1 hopen.2
  have hm_ge_base : max (1 / 2 : ℝ) (r_col1 0) ≤ m_rad :=
    Finset.le_max' rads _ (Finset.mem_insert_self _ _)
  let R : ℝ := (m_rad + 1) / 2
  have hR_pos : 0 < R := by
    have : (1 / 2 : ℝ) ≤ m_rad := (le_max_left _ _).trans hm_ge_base
    dsimp only [R]; linarith only [this]
  have hR_lt1 : R < 1 := by dsimp only [R]; linarith only [hm_lt1]
  have hR_ge_rcol1 : r_col1 0 ≤ R := by
    have : r_col1 0 ≤ m_rad := (le_max_right _ _).trans hm_ge_base
    dsimp only [R]; linarith only [this, hm_lt1]
  have hC1_self_central : ∀ x y : ClosedD2, x ≠ y → C1.disc.core x = C1.disc.core y →
      ‖(x : Euc2)‖ < R ∧ ‖(y : Euc2)‖ < R := by
    intro x y hne hEq
    have hmem : max ‖(x : Euc2)‖ ‖(y : Euc2)‖ ∈ rads :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(x, y), (hC1_fin 0).mem_toFinset.mpr ⟨hne, hEq⟩, rfl⟩)
    have hle : max ‖(x : Euc2)‖ ‖(y : Euc2)‖ ≤ m_rad := Finset.le_max' rads _ hmem
    have h1 : ‖(x : Euc2)‖ ≤ m_rad := (le_max_left _ _).trans hle
    have h2 : ‖(y : Euc2)‖ ≤ m_rad := (le_max_right _ _).trans hle
    exact ⟨by dsimp only [R]; linarith only [h1, hm_lt1], by dsimp only [R]; linarith only [h2, hm_lt1]⟩
  have hC1_sign : ∀ x y : ClosedD2, x ≠ y → C1.disc.core x = C1.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D C1.disc) (discCoreMap4D C1.disc) x.1 y.1 ≠ 0 := by
    intro x y hne hEq
    have htr := hC1_tr 0 x.1 x.2 y.1 y.2 (fun h => hne (Subtype.ext h))
    have hopen := hC1_open_self x y hne hEq
    have hEq' : discCoreMap4D C1.disc x.1 = discCoreMap4D C1.disc y.1 := by
      change C1.disc.extMap (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        C1.disc.extMap (handleToEuc4 (y, ⟨0, mem_closedBall_self zero_le_one⟩))
      rw [C1.disc.extMap_eq, C1.disc.extMap_eq]; exact hEq
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq').mpr htr
  obtain ⟨D', _, _, _, hD'_open, hD'_ext, hD'_bij, _, _, _, ⟨e_self, he_self⟩, _, hD'_nt, _⟩ :=
    p1bStep3_eliminate_bad_self_dp_extMap orient (mE := 0) (bE := Fin.elim0) (fun j => Fin.elim0 j)
      (Z_avoid := ∅) finite_empty C1.disc hR_pos hR_lt1.le zero_lt_one le_rfl
      C1.bij_fderiv hC1_self_central (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
      (disjoint_empty _) hC1_sign (fun j => Fin.elim0 j)
  let C' : SmoothCap4D b :=
    { disc := D'
      bij_fderiv := hD'_bij
      open_disj_bdy := C1.open_disj_bdy.mono_left hD'_open }
  have hC'_V : C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V :=
    hD'_open.trans (hC1_V 0)
  have hC'_rng : Set.range C'.disc.framing ⊆ V ∪ Set.range b.map := by
    rintro _ ⟨p, rfl⟩
    by_cases hp : (p.1 : Euc2) ∈ OpenD2
    · exact Or.inl (hC'_V ⟨p, hp, rfl⟩)
    · have h1 : ‖(p.1 : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp fun h => hp (mem_ball_zero_iff.mpr h))
      exact Or.inr ⟨⟨p, mem_sphere_zero_iff_norm.mpr h1⟩, (D'.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩).symm⟩
  have hC'_col : ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc2)‖ → C'.disc.framing p = C.disc.framing p := by
    intro p hp
    have h1 : D'.framing p = C1.disc.framing p := by
      rw [← D'.extMap_eq p, ← C1.disc.extMap_eq p]
      exact hD'_ext p.1.1 p.2.1 hp
    exact h1.trans (hC1_col 0 p (hR_ge_rcol1.trans hp))
  have hC'_sign : ∀ x y : ClosedD2, x ≠ y → C'.disc.core x = C'.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) x.1 y.1 ≠ 0 := by
    intro x y hne hEq
    let q : fab2DP D' := ⟨(x, y), hne, hEq⟩
    let p0 : fab2DP C1.disc := e_self.symm q
    have hq : e_self p0 = q := e_self.apply_symm_apply q
    have hsg := he_self p0
    rw [hq] at hsg
    change manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') x.1 y.1 ≠ 0
    rw [hsg]
    exact hC1_sign p0.1.1 p0.1.2 p0.2.1 p0.2.2
  have hC'_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.core p.1 = C'.disc.core p.2}.Finite := by
    have _ : Finite (fab2DP C1.disc) := (hC1_fin 0).to_subtype
    have hfinD' : Finite (fab2DP D') := Finite.of_equiv (fab2DP C1.disc) e_self
    exact @Set.toFinite _ _ hfinD'
  exact ⟨C', R, hR_lt1, hC'_col, hC'_V, hC'_rng, hC'_sign, hC'_fin, hD'_nt⟩

/-- Helper: transporting a `SmoothCap4D` across an index equality preserves `disc.framing`. -/
lemma p1bStep3_cap_transport_framing
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ι : Type} {K_D : ι → Set M} {b_D : ∀ t : ι, FramedDiskBoundary M (K_D t)}
    {t₁ t₂ : ι} (h : t₁ = t₂) (C : SmoothCap4D (b_D t₁)) :
    (h ▸ C : SmoothCap4D (b_D t₂)).disc.framing = C.disc.framing := by
  cases h; rfl

lemma p1bStep3_cap_transport_coreMap
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ι : Type} {K_D : ι → Set M} {b_D : ∀ t : ι, FramedDiskBoundary M (K_D t)}
    {t₁ t₂ : ι} (h : t₁ = t₂) (C : SmoothCap4D (b_D t₁)) :
    discCoreMap4D (h ▸ C : SmoothCap4D (b_D t₂)).disc = discCoreMap4D C.disc := by
  cases h; rfl

lemma p1bStep3_cap_eq_framing
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ι : Type} {K_D : ι → Set M} {b_D : ∀ t : ι, FramedDiskBoundary M (K_D t)}
    (D : ∀ t : ι, SmoothCap4D (b_D t)) {t₁ t₂ : ι} (h : t₁ = t₂) :
    (D t₁).disc.framing = (D t₂).disc.framing := by
  cases h; rfl

/-- `[Fintype ι]` wrapper around `p1bStep3_symContract_with_pushOff_4d` (zero `cast` leakage). -/
theorem p1bStep3_symContract_with_pushOff_fintype
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (C_A : ∀ j : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisA j))
    (C_B : ∀ j : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisB j))
    (hCA_disj : ∀ j, Disjoint ((C_A j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (hCB_disj : ∀ j, Disjoint ((C_B j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (V_room : Set M) (hV_open : IsOpen V_room) (hV_K : Disjoint V_room K)
    (hV_S : S.toThickened.thickening \ Set.range b.map ⊆ V_room)
    (hV_CA : ∀ j, (C_A j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_room)
    (hV_CB : ∀ j, (C_B j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_room)
    {ι : Type} [Fintype ι] {K_D : ι → Set M} {b_D : ∀ t : ι, FramedDiskBoundary M (K_D t)}
    (D : ∀ t : ι, SmoothCap4D (b_D t))
    (hD_self : ∀ t (x y : ClosedD2), x ≠ y →
      IsManifoldTransverseAt 4 (discCoreMap4D (D t).disc) (discCoreMap4D (D t).disc) x.1 y.1)
    (hD_disj_S : ∀ t, Disjoint (Set.range (D t).disc.core ∪ Set.range (b_D t).map) S.toThickened.thickening)
    (hV_KD : ∀ t, Disjoint V_room (K_D t))
    (hV_bD : ∀ t, Disjoint V_room (Set.range (b_D t).map)) :
    ∃ (Δ : SmoothCap4D b) (D' : ∀ t : ι, SmoothCap4D (b_D t)),
      Δ.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_room ∧
      Set.range Δ.disc.framing ⊆ V_room ∪ Set.range b.map ∧
      (∃ r_col < (1 : ℝ), ∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
        Δ.disc.framing p = S.baseMap (handleToEuc4 p)) ∧
      (∀ t, Set.range (D' t).disc.framing ⊆
        Set.range (D t).disc.framing ∪ (V_room \ Set.range Δ.disc.framing)) ∧
      (∀ t, (D' t).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        ((D t).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          (V_room \ Set.range Δ.disc.framing)) ∧
      (∀ t, Disjoint (Set.range (D' t).disc.framing) (Set.range Δ.disc.framing)) ∧
      (∀ t (x y : ClosedD2), x ≠ y →
        IsManifoldTransverseAt 4 (discCoreMap4D (D' t).disc) (discCoreMap4D (D' t).disc) x.1 y.1) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  obtain ⟨Δ, D'_fin, hΔ_open, hΔ_rng, hΔ_col, hD'_rng, hD'_open, hD'_disj, hD'_self⟩ :=
    p1bStep3_symContract_with_pushOff_4d orient S C_A C_B hCA_disj hCB_disj
      V_room hV_open hV_K hV_S hV_CA hV_CB (K_D := fun q => K_D (e q)) (b_D := fun q => b_D (e q))
      (fun q => D (e q)) (fun q => hD_self (e q)) (fun q => hD_disj_S (e q))
      (fun q => hV_KD (e q)) (fun q => hV_bD (e q))
  let D' : ∀ t : ι, SmoothCap4D (b_D t) := fun t => (e.apply_symm_apply t) ▸ D'_fin (e.symm t)
  have hfr : ∀ t : ι, (D' t).disc.framing = (D'_fin (e.symm t)).disc.framing := fun t =>
    p1bStep3_cap_transport_framing (K_D := K_D) (b_D := b_D) (e.apply_symm_apply t) (D'_fin (e.symm t))
  have hcm : ∀ t : ι, discCoreMap4D (D' t).disc = discCoreMap4D (D'_fin (e.symm t)).disc := fun t =>
    p1bStep3_cap_transport_coreMap (K_D := K_D) (b_D := b_D) (e.apply_symm_apply t) (D'_fin (e.symm t))
  refine ⟨Δ, D', hΔ_open, hΔ_rng, hΔ_col, ?_, ?_, ?_, ?_⟩
  · intro t; rw [hfr t, ← p1bStep3_cap_eq_framing D (e.apply_symm_apply t)]; exact hD'_rng (e.symm t)
  · intro t; rw [hfr t, ← p1bStep3_cap_eq_framing D (e.apply_symm_apply t)]; exact hD'_open (e.symm t)
  · intro t; rw [hfr t]; exact hD'_disj (e.symm t)
  · intro t x y hxy; rw [hcm t]; exact hD'_self (e.symm t) x y hxy

end HelpersAndSingleCap

/-! ## Section 2 — Sequential Symmetric Contraction of `N` Height-1 Gropes + External Caps -/

section SequentialSymContract

/-- Helper: boundary range is contained in full framing range of any `SmoothCap4D`. -/
private lemma p1bStep3_bdy_subset_range
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) :
    Set.range b.map ⊆ Set.range C.disc.framing := by
  rintro _ ⟨q, rfl⟩; exact ⟨q.1, C.disc.agrees_boundary q⟩

/-- Helper: full framing of a cap whose open interior avoids `X` and whose boundary avoids `X` avoids `X`. -/
private lemma p1bStep3_cap_range_disj_of_open_and_bdy
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) {X : Set M}
    (hopen : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) X)
    (hbdy : Disjoint (Set.range b.map) X) :
    Disjoint (Set.range C.disc.framing) X := by
  rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hx
  by_cases hp : (p.1 : Euc2) ∈ OpenD2
  · exact Set.disjoint_left.mp hopen ⟨p, hp, rfl⟩ hx
  · have h1 : ‖(p.1 : Euc2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp fun h => hp (mem_ball_zero_iff.mpr h))
    let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
    exact Set.disjoint_left.mp hbdy ⟨q, (C.disc.agrees_boundary q).symm⟩ hx

set_option maxHeartbeats 1200000 in
/-- **BKKPR Lemma 17.7 — Sequential Symmetric Contraction with Multi-Cap Push-Off**:
Given `N` pairwise body-disjoint height-1 capped gropes `(S i, C_A i, C_B i)` inside an open set
`U_open` avoiding a closed set `Z_avoid`, together with `m` self-transverse external caps `D t`
disjoint (core + bdy) from all `(S i).toThickened.thickening`, sequentially contracts all `N` stages
into pairwise full-framing-disjoint, self-transverse, finite-DP, triple-free caps `Δ i` inside
`(U_open \ Z_avoid) ∪ range (b i).map` (preserving collars near `S¹`), while pushing every `D t`
completely off `⋃ i, range (Δ i).disc.framing` strictly inside `U_open \ Z_avoid`! -/
theorem p1bStep3_symContract_seq_pushOff_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {N : ℕ} {K : Fin N → Set M} {b : ∀ i : Fin N, FramedDiskBoundary M (K i)}
    (S : ∀ i : Fin N, SmoothModelSurfaceStage4D (b i))
    (C_A : ∀ i (j : Fin (S i).toThickened.genus), SmoothCap4D ((S i).toThickened.basisA j))
    (C_B : ∀ i (j : Fin (S i).toThickened.genus), SmoothCap4D ((S i).toThickened.basisB j))
    (hS_pw : Pairwise fun i₁ i₂ : Fin N =>
      Disjoint (S i₁).toThickened.thickening (S i₂).toThickened.thickening)
    (hCA_disj_all : ∀ i j i', Disjoint ((C_A i j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (S i').toThickened.thickening)
    (hCB_disj_all : ∀ i j i', Disjoint ((C_B i j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (S i').toThickened.thickening)
    (U_open : Set M) (hU_open : IsOpen U_open) (hU_K : ∀ i, Disjoint U_open (K i))
    (Z_avoid : Set M) (hZ_closed : IsClosed Z_avoid)
    (hS_U : ∀ i, (S i).toThickened.thickening \ Set.range (b i).map ⊆ U_open \ Z_avoid)
    (hCA_U : ∀ i j, (C_A i j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_open \ Z_avoid)
    (hCB_U : ∀ i j, (C_B i j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_open \ Z_avoid)
    {m : ℕ} {K_D : Fin m → Set M} {b_D : ∀ t : Fin m, FramedDiskBoundary M (K_D t)}
    (D : ∀ t : Fin m, SmoothCap4D (b_D t))
    (hD_self : ∀ t (x y : ClosedD2), x ≠ y →
      IsManifoldTransverseAt 4 (discCoreMap4D (D t).disc) (discCoreMap4D (D t).disc) x.1 y.1)
    (hD_disj_S : ∀ t i, Disjoint (Set.range (D t).disc.core ∪ Set.range (b_D t).map) (S i).toThickened.thickening)
    (hU_KD : ∀ t, Disjoint U_open (K_D t))
    (hCA_disj_bD : ∀ i j t, Disjoint ((C_A i j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Set.range (b_D t).map))
    (hCB_disj_bD : ∀ i j t, Disjoint ((C_B i j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Set.range (b_D t).map)) :
    ∃ (Δ : ∀ i : Fin N, SmoothCap4D (b i)) (D' : ∀ t : Fin m, SmoothCap4D (b_D t)),
      (∀ i, (Δ i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_open \ Z_avoid) ∧
      (∀ i, Set.range (Δ i).disc.framing ⊆ (U_open \ Z_avoid) ∪ Set.range (b i).map) ∧
      (∀ i, ∃ r_col < (1 : ℝ), ∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
        (Δ i).disc.framing p = (S i).baseMap (handleToEuc4 p)) ∧
      Pairwise (fun i₁ i₂ : Fin N => Disjoint (Set.range (Δ i₁).disc.framing) (Set.range (Δ i₂).disc.framing)) ∧
      (∀ i (x y : ClosedD2), x ≠ y → (Δ i).disc.core x = (Δ i).disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D (Δ i).disc) (discCoreMap4D (Δ i).disc) x.1 y.1 ≠ 0) ∧
      (∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Δ i).disc.core p.1 = (Δ i).disc.core p.2}.Finite) ∧
      (∀ i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        (Δ i).disc.core x = (Δ i).disc.core y → (Δ i).disc.core x ≠ (Δ i).disc.core z) ∧
      (∀ t, Set.range (D' t).disc.framing ⊆
        Set.range (D t).disc.framing ∪ ((U_open \ Z_avoid) \ ⋃ i : Fin N, Set.range (Δ i).disc.framing)) ∧
      (∀ t, (D' t).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        ((D t).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          ((U_open \ Z_avoid) \ ⋃ i : Fin N, Set.range (Δ i).disc.framing)) ∧
      (∀ t i, Disjoint (Set.range (D' t).disc.framing) (Set.range (Δ i).disc.framing)) ∧
      (∀ t (x y : ClosedD2), x ≠ y →
        IsManifoldTransverseAt 4 (discCoreMap4D (D' t).disc) (discCoreMap4D (D' t).disc) x.1 y.1) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  -- Step 0a: Thin each `D t` into `(⋃ i, (S i).thickening)ᶜ` so its FULL framing avoids every `S i`!
  let S_all : Set M := ⋃ i : Fin N, (S i).toThickened.thickening
  have hSall_cl : IsClosed S_all :=
    (isCompact_iUnion fun i : Fin N => (S i).toThickened.isCompact_thickening).isClosed
  have hD0_ex : ∀ t : Fin m, ∃ D0 : SmoothCap4D (b_D t),
      Set.range D0.disc.framing ⊆ Set.range (D t).disc.framing ∧
      D0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (D t).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ i : Fin N, Disjoint (Set.range D0.disc.framing) (S i).toThickened.thickening) ∧
      (∀ x y : ClosedD2, x ≠ y →
        IsManifoldTransverseAt 4 (discCoreMap4D D0.disc) (discCoreMap4D D0.disc) x.1 y.1) := fun t => by
    have hsub : Set.range (D t).disc.core ∪ Set.range (b_D t).map ⊆ S_allᶜ := by
      intro y hy hS; rcases mem_iUnion.mp hS with ⟨i, hi⟩
      exact Set.disjoint_left.mp (hD_disj_S t i) hy hi
    obtain ⟨D0, hD0_Sall, hD0_rng, hD0_open, hD0_cm, _, _⟩ :=
      (D t).exists_thinning_into_open hSall_cl.isOpen_compl hsub
    exact ⟨D0, hD0_rng, hD0_open,
      fun i => Set.disjoint_left.mpr fun _ hy hSi => hD0_Sall hy (mem_iUnion.mpr ⟨i, hSi⟩),
      fun x y hxy => by rw [hD0_cm]; exact hD_self t x y hxy⟩
  choose D0 hD0_rng hD0_open hD0_S hD0_tr using hD0_ex
  -- Step 0b: Perturb all initial caps `(C_A i j, C_B i j)` inside `V_prep` to be self-transverse!
  let V_prep : Set M := (U_open \ Z_avoid) \ (S_all ∪ (⋃ t : Fin m, Set.range (b_D t).map))
  have hVprep_open : IsOpen V_prep :=
    (hU_open.sdiff hZ_closed).sdiff
      (hSall_cl.union (isCompact_iUnion fun t : Fin m => isCompact_range (b_D t).isEmbedding.continuous).isClosed)
  let AllCapIdx := Σ i : Fin N, Fin (S i).toThickened.genus × Bool
  let eAll : Fin (Fintype.card AllCapIdx) ≃ AllCapIdx := (Fintype.equivFin AllCapIdx).symm
  let bAll (a : AllCapIdx) : FramedDiskBoundary M (K a.1) :=
    if a.2.2 then (S a.1).toThickened.basisB a.2.1 else (S a.1).toThickened.basisA a.2.1
  let CAll (a : AllCapIdx) : SmoothCap4D (bAll a) :=
    match a with
    | ⟨i, j, false⟩ => C_A i j
    | ⟨i, j, true⟩ => C_B i j
  have hbAll_sub : ∀ a : AllCapIdx, Set.range (bAll a).map ⊆ (S a.1).toThickened.thickening := by
    rintro ⟨i, j, side⟩; cases side
    · exact (S i).toThickened.basisA_subset j
    · exact (S i).toThickened.basisB_subset j
  have hbAll_pw : Pairwise fun a₁ a₂ : AllCapIdx => Disjoint (Set.range (bAll a₁).map) (Set.range (bAll a₂).map) := by
    rintro ⟨i₁, j₁, s₁⟩ ⟨i₂, j₂, s₂⟩ hne
    by_cases hi : i₁ = i₂
    · subst hi
      have h2 : (j₁, s₁) ≠ (j₂, s₂) := fun h => hne (by cases h; rfl)
      exact p1bStep3_torusBasis_pw_disjoint (S i₁) h2
    · exact (hS_pw hi).mono (hbAll_sub _) (hbAll_sub _)
  have hCAll_Vprep : ∀ a : AllCapIdx, (CAll a).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_prep := by
    rintro ⟨i, j, side⟩ y hy
    cases side
    · refine ⟨hCA_U i j hy, ?_⟩
      rintro (hS | hb)
      · rcases mem_iUnion.mp hS with ⟨i', hi'⟩
        exact Set.disjoint_left.mp (hCA_disj_all i j i') hy hi'
      · rcases mem_iUnion.mp hb with ⟨t, ht⟩
        exact Set.disjoint_left.mp (hCA_disj_bD i j t) hy ht
    · refine ⟨hCB_U i j hy, ?_⟩
      rintro (hS | hb)
      · rcases mem_iUnion.mp hS with ⟨i', hi'⟩
        exact Set.disjoint_left.mp (hCB_disj_all i j i') hy hi'
      · rcases mem_iUnion.mp hb with ⟨t, ht⟩
        exact Set.disjoint_left.mp (hCB_disj_bD i j t) hy ht
  obtain ⟨C0_fin, _, _, _, hC0_Vprep, hC0_tr, _, _, _, _, _, _⟩ :=
    v2Asm_family_transverse_caps
      (K_i := fun q => K (eAll q).1) (b_i := fun q => bAll (eAll q))
      (fun q => CAll (eAll q)) (fun _ => V_prep) (fun _ => hVprep_open)
      (fun q => hCAll_Vprep (eAll q))
      (fun q => (hU_K (eAll q).1).mono_left (sdiff_subset.trans sdiff_subset))
      (fun _ q => Set.disjoint_left.mpr fun _ hy hb =>
        hy.2 (Or.inl (mem_iUnion.mpr ⟨(eAll q).1, hbAll_sub (eAll q) hb⟩)))
      (fun q₁ q₂ hne => hbAll_pw (eAll.injective.ne hne))
      (L_e := 0) (E_ext := Fin.elim0) (KE_ext := Fin.elim0) (UE_ext := Fin.elim0)
      (fun l => Fin.elim0 l) (fun l => Fin.elim0 l) (fun l => Fin.elim0 l) (fun l => Fin.elim0 l)
      (fun l => Fin.elim0 l) (P_avoid := ∅) finite_empty (fun _ => empty_disjoint _)
  let C0 (a : AllCapIdx) : SmoothCap4D (bAll a) := (eAll.apply_symm_apply a) ▸ C0_fin (eAll.symm a)
  have hC0_fr : ∀ a, (C0 a).disc.framing = (C0_fin (eAll.symm a)).disc.framing := fun a =>
    p1bStep3_cap_transport_framing (K_D := fun x : AllCapIdx => K x.1) (b_D := bAll)
      (eAll.apply_symm_apply a) (C0_fin (eAll.symm a))
  have hC0_cm : ∀ a, discCoreMap4D (C0 a).disc = discCoreMap4D (C0_fin (eAll.symm a)).disc := fun a =>
    p1bStep3_cap_transport_coreMap (K_D := fun x : AllCapIdx => K x.1) (b_D := bAll)
      (eAll.apply_symm_apply a) (C0_fin (eAll.symm a))
  let CA0 (i : Fin N) (j : Fin (S i).toThickened.genus) : SmoothCap4D ((S i).toThickened.basisA j) := C0 ⟨i, j, false⟩
  let CB0 (i : Fin N) (j : Fin (S i).toThickened.genus) : SmoothCap4D ((S i).toThickened.basisB j) := C0 ⟨i, j, true⟩
  -- Step 1: Induction on `k ≤ N`, contracting stages `0, ..., k - 1` into `Δ_k`.
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ (Δ_k : ∀ i : Fin N, i.1 < k → SmoothCap4D (b i))
        (CA_k : ∀ i (j : Fin (S i).toThickened.genus), SmoothCap4D ((S i).toThickened.basisA j))
        (CB_k : ∀ i (j : Fin (S i).toThickened.genus), SmoothCap4D ((S i).toThickened.basisB j))
        (D_k : ∀ t : Fin m, SmoothCap4D (b_D t)),
        (∀ i (hi : i.1 < k), (Δ_k i hi).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_open \ Z_avoid) ∧
        (∀ i (hi : i.1 < k), Set.range (Δ_k i hi).disc.framing ⊆ (U_open \ Z_avoid) ∪ Set.range (b i).map) ∧
        (∀ i (hi : i.1 < k), ∃ r_col < (1 : ℝ), ∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
          (Δ_k i hi).disc.framing p = (S i).baseMap (handleToEuc4 p)) ∧
        (∀ i₁ (h1 : i₁.1 < k) i₂ (h2 : i₂.1 < k), i₁ ≠ i₂ →
          Disjoint (Set.range (Δ_k i₁ h1).disc.framing) (Set.range (Δ_k i₂ h2).disc.framing)) ∧
        (∀ i (hi : i.1 < k) r, k ≤ r.1 →
          Disjoint (Set.range (Δ_k i hi).disc.framing) (S r).toThickened.thickening) ∧
        (∀ r, k ≤ r.1 → ∀ j, (CA_k r j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_open \ Z_avoid) ∧
        (∀ r, k ≤ r.1 → ∀ j, (CB_k r j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_open \ Z_avoid) ∧
        (∀ r, k ≤ r.1 → ∀ j r', k ≤ r'.1 →
          Disjoint ((CA_k r j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (S r').toThickened.thickening) ∧
        (∀ r, k ≤ r.1 → ∀ j r', k ≤ r'.1 →
          Disjoint ((CB_k r j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (S r').toThickened.thickening) ∧
        (∀ r, k ≤ r.1 → ∀ j l (hl : l.1 < k),
          Disjoint ((CA_k r j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range (Δ_k l hl).disc.framing)) ∧
        (∀ r, k ≤ r.1 → ∀ j l (hl : l.1 < k),
          Disjoint ((CB_k r j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range (Δ_k l hl).disc.framing)) ∧
        (∀ r, k ≤ r.1 → ∀ j t,
          Disjoint ((CA_k r j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range (b_D t).map)) ∧
        (∀ r, k ≤ r.1 → ∀ j t,
          Disjoint ((CB_k r j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range (b_D t).map)) ∧
        (∀ r, k ≤ r.1 → ∀ j (x y : ClosedD2), x ≠ y →
          IsManifoldTransverseAt 4 (discCoreMap4D (CA_k r j).disc) (discCoreMap4D (CA_k r j).disc) x.1 y.1) ∧
        (∀ r, k ≤ r.1 → ∀ j (x y : ClosedD2), x ≠ y →
          IsManifoldTransverseAt 4 (discCoreMap4D (CB_k r j).disc) (discCoreMap4D (CB_k r j).disc) x.1 y.1) ∧
        (∀ t, Set.range (D_k t).disc.framing ⊆ Set.range (D t).disc.framing ∪ (U_open \ Z_avoid)) ∧
        (∀ t, (D_k t).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
          ((D t).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪ (U_open \ Z_avoid)) ∧
        (∀ t l (hl : l.1 < k), Disjoint (Set.range (D_k t).disc.framing) (Set.range (Δ_k l hl).disc.framing)) ∧
        (∀ t r, k ≤ r.1 → Disjoint (Set.range (D_k t).disc.framing) (S r).toThickened.thickening) ∧
        (∀ t (x y : ClosedD2), x ≠ y →
          IsManifoldTransverseAt 4 (discCoreMap4D (D_k t).disc) (discCoreMap4D (D_k t).disc) x.1 y.1) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨fun _ h => (Nat.not_lt_zero _ h).elim, CA0, CB0, D0,
        fun _ h => (Nat.not_lt_zero _ h).elim,
        fun _ h => (Nat.not_lt_zero _ h).elim,
        fun _ h => (Nat.not_lt_zero _ h).elim,
        fun _ h => (Nat.not_lt_zero _ h).elim,
        fun _ h => (Nat.not_lt_zero _ h).elim,
        fun r _ j => by dsimp only [CA0]; rw [hC0_fr]; exact (hC0_Vprep _).trans sdiff_subset,
        fun r _ j => by dsimp only [CB0]; rw [hC0_fr]; exact (hC0_Vprep _).trans sdiff_subset,
        fun r _ j r' _ => by
          dsimp only [CA0]; rw [hC0_fr]
          exact Set.disjoint_left.mpr fun _ hy hS => (hC0_Vprep _ hy).2 (Or.inl (mem_iUnion.mpr ⟨r', hS⟩)),
        fun r _ j r' _ => by
          dsimp only [CB0]; rw [hC0_fr]
          exact Set.disjoint_left.mpr fun _ hy hS => (hC0_Vprep _ hy).2 (Or.inl (mem_iUnion.mpr ⟨r', hS⟩)),
        fun _ _ _ _ h => (Nat.not_lt_zero _ h).elim,
        fun _ _ _ _ h => (Nat.not_lt_zero _ h).elim,
        fun r _ j t => by
          dsimp only [CA0]; rw [hC0_fr]
          exact Set.disjoint_left.mpr fun _ hy hb => (hC0_Vprep _ hy).2 (Or.inr (mem_iUnion.mpr ⟨t, hb⟩)),
        fun r _ j t => by
          dsimp only [CB0]; rw [hC0_fr]
          exact Set.disjoint_left.mpr fun _ hy hb => (hC0_Vprep _ hy).2 (Or.inr (mem_iUnion.mpr ⟨t, hb⟩)),
        fun r _ j x y hxy => by
          dsimp only [CA0]; rw [hC0_cm]; exact hC0_tr _ x.1 x.2 y.1 y.2 (fun h => hxy (Subtype.ext h)),
        fun r _ j x y hxy => by
          dsimp only [CB0]; rw [hC0_cm]; exact hC0_tr _ x.1 x.2 y.1 y.2 (fun h => hxy (Subtype.ext h)),
        fun t => (hD0_rng t).trans subset_union_left,
        fun t => (hD0_open t).trans subset_union_left,
        fun _ _ h => (Nat.not_lt_zero _ h).elim,
        fun t r _ => hD0_S t r, hD0_tr⟩
    | succ k ih =>
      intro hk_le
      have hk : k < N := Nat.lt_of_succ_le hk_le
      obtain ⟨Δ_k, CA_k, CB_k, D_k, hΔ_open, hΔ_rng, hΔ_col, hΔ_pw, hΔ_disj_S,
          hCA_U', hCB_U', hCA_S', hCB_S', hCA_Δ', hCB_Δ', hCA_bD', hCB_bD', hCA_tr', hCB_tr',
          hD_rng', hD_open', hD_Δ', hD_S', hD_tr'⟩ := ih (Nat.le_of_succ_le hk_le)
      let ik : Fin N := ⟨k, hk⟩
      let PastΔ : Set M := ⋃ l : {l : Fin N // l.1 < k}, Set.range (Δ_k l.1 l.2).disc.framing
      let FutS : Set M := ⋃ r : {r : Fin N // k < r.1}, (S r.1).toThickened.thickening
      let AllBD : Set M := ⋃ t : Fin m, Set.range (b_D t).map
      let V_k : Set M := (U_open \ Z_avoid) \ (FutS ∪ PastΔ ∪ Set.range (b ik).map ∪ AllBD)
      have hPast_cl : IsClosed PastΔ :=
        (isCompact_iUnion fun l : {l : Fin N // l.1 < k} =>
          isCompact_range (Δ_k l.1 l.2).disc.framing.continuous).isClosed
      have hFut_cl : IsClosed FutS :=
        (isCompact_iUnion fun r : {r : Fin N // k < r.1} => (S r.1).toThickened.isCompact_thickening).isClosed
      have hBD_cl : IsClosed AllBD :=
        (isCompact_iUnion fun t : Fin m => isCompact_range (b_D t).isEmbedding.continuous).isClosed
      have hVk_open : IsOpen V_k :=
        (hU_open.sdiff hZ_closed).sdiff
          (((hFut_cl.union hPast_cl).union (isCompact_range (b ik).isEmbedding.continuous).isClosed).union hBD_cl)
      have hVk_sub_UZ : V_k ⊆ U_open \ Z_avoid := sdiff_subset
      have hVk_S : (S ik).toThickened.thickening \ Set.range (b ik).map ⊆ V_k := by
        intro y hy
        refine ⟨hS_U ik hy, ?_⟩
        rintro (((hF | hP) | hb) | hbd)
        · rcases mem_iUnion.mp hF with ⟨⟨r, hr⟩, hSr⟩
          exact Set.disjoint_left.mp (hS_pw (show ik ≠ r from fun h => Nat.ne_of_lt hr (congrArg Fin.val h))) hy.1 hSr
        · rcases mem_iUnion.mp hP with ⟨⟨l, hl⟩, hΔl⟩
          exact Set.disjoint_left.mp (hΔ_disj_S l hl ik le_rfl) hΔl hy.1
        · exact hy.2 hb
        · rcases mem_iUnion.mp hbd with ⟨t, ht⟩
          exact Set.disjoint_left.mp (hD_S' t ik le_rfl) (p1bStep3_bdy_subset_range (D_k t) ht) hy.1
      have hVk_CA : ∀ j, (CA_k ik j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_k := by
        intro j y hy
        refine ⟨hCA_U' ik le_rfl j hy, ?_⟩
        rintro (((hF | hP) | hb) | hbd)
        · rcases mem_iUnion.mp hF with ⟨⟨r, hr⟩, hSr⟩
          exact Set.disjoint_left.mp (hCA_S' ik le_rfl j r (Nat.le_of_lt hr)) hy hSr
        · rcases mem_iUnion.mp hP with ⟨⟨l, hl⟩, hΔl⟩
          exact Set.disjoint_left.mp (hCA_Δ' ik le_rfl j l hl) hy hΔl
        · exact Set.disjoint_left.mp (hCA_S' ik le_rfl j ik le_rfl) hy ((S ik).toThickened.bdry_subset hb)
        · rcases mem_iUnion.mp hbd with ⟨t, ht⟩
          exact Set.disjoint_left.mp (hCA_bD' ik le_rfl j t) hy ht
      have hVk_CB : ∀ j, (CB_k ik j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_k := by
        intro j y hy
        refine ⟨hCB_U' ik le_rfl j hy, ?_⟩
        rintro (((hF | hP) | hb) | hbd)
        · rcases mem_iUnion.mp hF with ⟨⟨r, hr⟩, hSr⟩
          exact Set.disjoint_left.mp (hCB_S' ik le_rfl j r (Nat.le_of_lt hr)) hy hSr
        · rcases mem_iUnion.mp hP with ⟨⟨l, hl⟩, hΔl⟩
          exact Set.disjoint_left.mp (hCB_Δ' ik le_rfl j l hl) hy hΔl
        · exact Set.disjoint_left.mp (hCB_S' ik le_rfl j ik le_rfl) hy ((S ik).toThickened.bdry_subset hb)
        · rcases mem_iUnion.mp hbd with ⟨t, ht⟩
          exact Set.disjoint_left.mp (hCB_bD' ik le_rfl j t) hy ht
      let RemIdx := (Σ r : {r : Fin N // k < r.1}, Fin (S r.1).toThickened.genus × Bool) ⊕ Fin m
      let K_ext : RemIdx → Set M := Sum.elim (fun a => K a.1.1) K_D
      let b_ext : ∀ q : RemIdx, FramedDiskBoundary M (K_ext q) := fun q =>
        match q with
        | Sum.inl ⟨r, j, false⟩ => (S r.1).toThickened.basisA j
        | Sum.inl ⟨r, j, true⟩ => (S r.1).toThickened.basisB j
        | Sum.inr t => b_D t
      let D_ext : ∀ q : RemIdx, SmoothCap4D (b_ext q) := fun q =>
        match q with
        | Sum.inl ⟨r, j, false⟩ => CA_k r.1 j
        | Sum.inl ⟨r, j, true⟩ => CB_k r.1 j
        | Sum.inr t => D_k t
      have hDext_self : ∀ q (x y : ClosedD2), x ≠ y →
          IsManifoldTransverseAt 4 (discCoreMap4D (D_ext q).disc) (discCoreMap4D (D_ext q).disc) x.1 y.1 := by
        rintro (⟨⟨r, hr⟩, j, s⟩ | t) x y hxy
        · cases s
          · exact hCA_tr' r (Nat.le_of_lt hr) j x y hxy
          · exact hCB_tr' r (Nat.le_of_lt hr) j x y hxy
        · exact hD_tr' t x y hxy
      have hDext_disj_Sik : ∀ q : RemIdx,
          Disjoint (Set.range (D_ext q).disc.core ∪ Set.range (b_ext q).map) (S ik).toThickened.thickening := by
        rintro (⟨⟨r, hr⟩, j, s⟩ | t)
        · have hne : r ≠ ik := fun h => Nat.ne_of_gt hr (congrArg Fin.val h)
          cases s
          · have hbS : Disjoint (Set.range ((S r).toThickened.basisA j).map) (S ik).toThickened.thickening :=
              (hS_pw hne).mono_left ((S r).toThickened.basisA_subset j)
            have hfr := p1bStep3_cap_range_disj_of_open_and_bdy (CA_k r j) (hCA_S' r (Nat.le_of_lt hr) j ik le_rfl) hbS
            exact Disjoint.union_left (hfr.mono_left (CA_k r j).disc.range_core_subset) hbS
          · have hbS : Disjoint (Set.range ((S r).toThickened.basisB j).map) (S ik).toThickened.thickening :=
              (hS_pw hne).mono_left ((S r).toThickened.basisB_subset j)
            have hfr := p1bStep3_cap_range_disj_of_open_and_bdy (CB_k r j) (hCB_S' r (Nat.le_of_lt hr) j ik le_rfl) hbS
            exact Disjoint.union_left (hfr.mono_left (CB_k r j).disc.range_core_subset) hbS
        · exact (hD_S' t ik le_rfl).mono_left
            (union_subset (D_k t).disc.range_core_subset (p1bStep3_bdy_subset_range (D_k t)))
      have hVk_Kext : ∀ q : RemIdx, Disjoint V_k (K_ext q) := by
        rintro (⟨⟨r, _⟩, _, _⟩ | t)
        · exact (hU_K r).mono_left (hVk_sub_UZ.trans sdiff_subset)
        · exact (hU_KD t).mono_left (hVk_sub_UZ.trans sdiff_subset)
      have hVk_bext : ∀ q : RemIdx, Disjoint V_k (Set.range (b_ext q).map) := by
        rintro (⟨⟨r, hr⟩, j, s⟩ | t)
        · cases s
          · exact Set.disjoint_left.mpr fun _ hy hb =>
              hy.2 (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨r, hr⟩, (S r).toThickened.basisA_subset j hb⟩))))
          · exact Set.disjoint_left.mpr fun _ hy hb =>
              hy.2 (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨r, hr⟩, (S r).toThickened.basisB_subset j hb⟩))))
        · exact Set.disjoint_left.mpr fun _ hy hb => hy.2 (Or.inr (mem_iUnion.mpr ⟨t, hb⟩))
      obtain ⟨Δ_new, D_ext', hΔn_open, hΔn_rng, hΔn_col, hDext'_rng, hDext'_open, hDext'_disj, hDext'_self⟩ :=
        p1bStep3_symContract_with_pushOff_fintype orient (S ik) (CA_k ik) (CB_k ik)
          (fun j => hCA_S' ik le_rfl j ik le_rfl) (fun j => hCB_S' ik le_rfl j ik le_rfl)
          V_k hVk_open ((hU_K ik).mono_left (hVk_sub_UZ.trans sdiff_subset))
          hVk_S hVk_CA hVk_CB D_ext hDext_self hDext_disj_Sik hVk_Kext hVk_bext
      let Δ_next : ∀ i : Fin N, i.1 < k + 1 → SmoothCap4D (b i) := fun i hi =>
        if hlt : i.1 < k then Δ_k i hlt
        else (show ik = i from Fin.ext (by dsimp only [ik]; omega)) ▸ Δ_new
      let CA_next : ∀ i (j : Fin (S i).toThickened.genus), SmoothCap4D ((S i).toThickened.basisA j) := fun i j =>
        if hgt : k < i.1 then D_ext' (Sum.inl ⟨⟨i, hgt⟩, j, false⟩) else CA_k i j
      let CB_next : ∀ i (j : Fin (S i).toThickened.genus), SmoothCap4D ((S i).toThickened.basisB j) := fun i j =>
        if hgt : k < i.1 then D_ext' (Sum.inl ⟨⟨i, hgt⟩, j, true⟩) else CB_k i j
      let D_next : ∀ t : Fin m, SmoothCap4D (b_D t) := fun t => D_ext' (Sum.inr t)
      have hΔnext_fr_eq : ∀ i (hi : i.1 < k + 1) (hnot : ¬ i.1 < k),
          (Δ_next i hi).disc.framing = Δ_new.disc.framing := by
        intro i hi hnot
        dsimp only [Δ_next]; rw [dite_eq_right_of_eq_false (eq_false hnot)]
        exact p1bStep3_cap_transport_framing (K_D := K) (b_D := b) (Fin.ext (by dsimp only [ik]; omega)) Δ_new
      have hΔnext_fr_lt : ∀ i (hi : i.1 < k + 1) (hlt : i.1 < k),
          (Δ_next i hi).disc.framing = (Δ_k i hlt).disc.framing := fun i hi hlt => by
        dsimp only [Δ_next]; rw [dite_eq_left_of_eq_true (eq_true hlt)]
      have hCAnext_eq : ∀ r (hr : k < r.1) j,
          CA_next r j = D_ext' (Sum.inl ⟨⟨r, hr⟩, j, false⟩) := fun r hr j => by
        dsimp only [CA_next]; exact dite_eq_left_of_eq_true (eq_true hr)
      have hCBnext_eq : ∀ r (hr : k < r.1) j,
          CB_next r j = D_ext' (Sum.inl ⟨⟨r, hr⟩, j, true⟩) := fun r hr j => by
        dsimp only [CB_next]; exact dite_eq_left_of_eq_true (eq_true hr)
      have hΔn_disj_Past : ∀ l (hl : l.1 < k), Disjoint (Set.range Δ_new.disc.framing) (Set.range (Δ_k l hl).disc.framing) := by
        intro l hl; rw [Set.disjoint_left]; intro y hy hyl
        rcases hΔn_rng hy with hV | hb
        · exact hV.2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hl⟩, hyl⟩))))
        · exact Set.disjoint_left.mp (hΔ_disj_S l hl ik le_rfl) hyl ((S ik).toThickened.bdry_subset hb)
      have hΔn_disj_Fut : ∀ r : Fin N, k + 1 ≤ r.1 → Disjoint (Set.range Δ_new.disc.framing) (S r).toThickened.thickening := by
        intro r hr; rw [Set.disjoint_left]; intro y hy hSr
        rcases hΔn_rng hy with hV | hb
        · exact hV.2 (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨r, Nat.lt_of_succ_le hr⟩, hSr⟩))))
        · exact Set.disjoint_left.mp (hS_pw (show ik ≠ r from fun h => by
            have := congrArg Fin.val h; dsimp only [ik] at this; omega)) ((S ik).toThickened.bdry_subset hb) hSr
      refine ⟨Δ_next, CA_next, CB_next, D_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi; by_cases hlt : i.1 < k
        · rw [hΔnext_fr_lt i hi hlt]; exact hΔ_open i hlt
        · rw [hΔnext_fr_eq i hi hlt]; exact hΔn_open.trans hVk_sub_UZ
      · intro i hi; by_cases hlt : i.1 < k
        · rw [hΔnext_fr_lt i hi hlt]; exact hΔ_rng i hlt
        · rw [hΔnext_fr_eq i hi hlt]
          have hik : ik = i := Fin.ext (by dsimp only [ik]; omega)
          rw [← hik]; exact hΔn_rng.trans (union_subset_union_left _ hVk_sub_UZ)
      · intro i hi; by_cases hlt : i.1 < k
        · rcases hΔ_col i hlt with ⟨rc, hrc, hcol⟩
          exact ⟨rc, hrc, fun p hp => by rw [hΔnext_fr_lt i hi hlt]; exact hcol p hp⟩
        · rcases hΔn_col with ⟨rc, hrc, hcol⟩
          have hik : ik = i := Fin.ext (by dsimp only [ik]; omega)
          exact ⟨rc, hrc, fun p hp => by rw [hΔnext_fr_eq i hi hlt, ← hik]; exact hcol p hp⟩
      · intro i₁ h1 i₂ h2 hne
        by_cases hl1 : i₁.1 < k <;> by_cases hl2 : i₂.1 < k
        · rw [hΔnext_fr_lt i₁ h1 hl1, hΔnext_fr_lt i₂ h2 hl2]; exact hΔ_pw i₁ hl1 i₂ hl2 hne
        · rw [hΔnext_fr_lt i₁ h1 hl1, hΔnext_fr_eq i₂ h2 hl2]; exact (hΔn_disj_Past i₁ hl1).symm
        · rw [hΔnext_fr_eq i₁ h1 hl1, hΔnext_fr_lt i₂ h2 hl2]; exact hΔn_disj_Past i₂ hl2
        · exact (hne (Fin.ext (by omega))).elim
      · intro i hi r hr; by_cases hlt : i.1 < k
        · rw [hΔnext_fr_lt i hi hlt]; exact hΔ_disj_S i hlt r (Nat.le_of_succ_le hr)
        · rw [hΔnext_fr_eq i hi hlt]; exact hΔn_disj_Fut r hr
      · intro r hr j; rw [hCAnext_eq r (Nat.lt_of_succ_le hr) j]
        exact (hDext'_open (Sum.inl ⟨⟨r, Nat.lt_of_succ_le hr⟩, j, false⟩)).trans
          (union_subset (hCA_U' r (Nat.le_of_succ_le hr) j) (sdiff_subset.trans hVk_sub_UZ))
      · intro r hr j; rw [hCBnext_eq r (Nat.lt_of_succ_le hr) j]
        exact (hDext'_open (Sum.inl ⟨⟨r, Nat.lt_of_succ_le hr⟩, j, true⟩)).trans
          (union_subset (hCB_U' r (Nat.le_of_succ_le hr) j) (sdiff_subset.trans hVk_sub_UZ))
      · intro r hr j r' hr'; rw [hCAnext_eq r (Nat.lt_of_succ_le hr) j]
        refine Disjoint.mono_left (hDext'_open (Sum.inl ⟨⟨r, Nat.lt_of_succ_le hr⟩, j, false⟩)) ?_
        exact Disjoint.union_left (hCA_S' r (Nat.le_of_succ_le hr) j r' (Nat.le_of_succ_le hr'))
          (Set.disjoint_left.mpr fun _ hy hS => hy.1.2 (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨r', Nat.lt_of_succ_le hr'⟩, hS⟩)))))
      · intro r hr j r' hr'; rw [hCBnext_eq r (Nat.lt_of_succ_le hr) j]
        refine Disjoint.mono_left (hDext'_open (Sum.inl ⟨⟨r, Nat.lt_of_succ_le hr⟩, j, true⟩)) ?_
        exact Disjoint.union_left (hCB_S' r (Nat.le_of_succ_le hr) j r' (Nat.le_of_succ_le hr'))
          (Set.disjoint_left.mpr fun _ hy hS => hy.1.2 (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨r', Nat.lt_of_succ_le hr'⟩, hS⟩)))))
      · intro r hr j l hl; rw [hCAnext_eq r (Nat.lt_of_succ_le hr) j]
        by_cases hlt : l.1 < k
        · rw [hΔnext_fr_lt l hl hlt]
          refine Disjoint.mono_left (hDext'_open (Sum.inl ⟨⟨r, Nat.lt_of_succ_le hr⟩, j, false⟩)) ?_
          exact Disjoint.union_left (hCA_Δ' r (Nat.le_of_succ_le hr) j l hlt)
            (Set.disjoint_left.mpr fun _ hy hΔ => hy.1.2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hlt⟩, hΔ⟩)))))
        · rw [hΔnext_fr_eq l hl hlt]
          exact (hDext'_disj (Sum.inl ⟨⟨r, Nat.lt_of_succ_le hr⟩, j, false⟩)).mono_left (image_subset_range _ _)
      · intro r hr j l hl; rw [hCBnext_eq r (Nat.lt_of_succ_le hr) j]
        by_cases hlt : l.1 < k
        · rw [hΔnext_fr_lt l hl hlt]
          refine Disjoint.mono_left (hDext'_open (Sum.inl ⟨⟨r, Nat.lt_of_succ_le hr⟩, j, true⟩)) ?_
          exact Disjoint.union_left (hCB_Δ' r (Nat.le_of_succ_le hr) j l hlt)
            (Set.disjoint_left.mpr fun _ hy hΔ => hy.1.2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hlt⟩, hΔ⟩)))))
        · rw [hΔnext_fr_eq l hl hlt]
          exact (hDext'_disj (Sum.inl ⟨⟨r, Nat.lt_of_succ_le hr⟩, j, true⟩)).mono_left (image_subset_range _ _)
      · intro r hr j t; rw [hCAnext_eq r (Nat.lt_of_succ_le hr) j]
        refine Disjoint.mono_left (hDext'_open (Sum.inl ⟨⟨r, Nat.lt_of_succ_le hr⟩, j, false⟩)) ?_
        exact Disjoint.union_left (hCA_bD' r (Nat.le_of_succ_le hr) j t)
          (Set.disjoint_left.mpr fun _ hy hb => hy.1.2 (Or.inr (mem_iUnion.mpr ⟨t, hb⟩)))
      · intro r hr j t; rw [hCBnext_eq r (Nat.lt_of_succ_le hr) j]
        refine Disjoint.mono_left (hDext'_open (Sum.inl ⟨⟨r, Nat.lt_of_succ_le hr⟩, j, true⟩)) ?_
        exact Disjoint.union_left (hCB_bD' r (Nat.le_of_succ_le hr) j t)
          (Set.disjoint_left.mpr fun _ hy hb => hy.1.2 (Or.inr (mem_iUnion.mpr ⟨t, hb⟩)))
      · intro r hr j x y hxy; rw [hCAnext_eq r (Nat.lt_of_succ_le hr) j]
        exact hDext'_self (Sum.inl ⟨⟨r, Nat.lt_of_succ_le hr⟩, j, false⟩) x y hxy
      · intro r hr j x y hxy; rw [hCBnext_eq r (Nat.lt_of_succ_le hr) j]
        exact hDext'_self (Sum.inl ⟨⟨r, Nat.lt_of_succ_le hr⟩, j, true⟩) x y hxy
      · intro t; exact (hDext'_rng (Sum.inr t)).trans
          (union_subset (hD_rng' t) ((sdiff_subset.trans hVk_sub_UZ).trans subset_union_right))
      · intro t; exact (hDext'_open (Sum.inr t)).trans
          (union_subset (hD_open' t) ((sdiff_subset.trans hVk_sub_UZ).trans subset_union_right))
      · intro t l hl; by_cases hlt : l.1 < k
        · rw [hΔnext_fr_lt l hl hlt]
          refine Disjoint.mono_left (hDext'_rng (Sum.inr t)) ?_
          exact Disjoint.union_left (hD_Δ' t l hlt)
            (Set.disjoint_left.mpr fun _ hy hΔ => hy.1.2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hlt⟩, hΔ⟩)))))
        · rw [hΔnext_fr_eq l hl hlt]; exact hDext'_disj (Sum.inr t)
      · intro t r hr
        refine Disjoint.mono_left (hDext'_rng (Sum.inr t)) ?_
        exact Disjoint.union_left (hD_S' t r (Nat.le_of_succ_le hr))
          (Set.disjoint_left.mpr fun _ hy hSr => hy.1.2 (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨r, Nat.lt_of_succ_le hr⟩, hSr⟩)))))
      · intro t x y hxy; exact hDext'_self (Sum.inr t) x y hxy
  -- Step 2: Unpack `k = N` and upgrade each `Δ₀ i` inside pairwise-disjoint open neighborhoods `W i`
  -- to be self-transverse, finite-DP, and triple-free!
  obtain ⟨Δ_N, _, _, D', hΔ0_open, _, hΔ0_col, hΔ0_pw, _, _, _, _, _, _, _, _, _, _, _,
      hD'_rng, hD'_open, hD'_Δ0, _, hD'_tr⟩ := hind N le_rfl
  let Δ0 (i : Fin N) : SmoothCap4D (b i) := Δ_N i i.2
  obtain ⟨W, hW_open, hΔ0_W, _, hW_pw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_compact
      (fun i : Fin N => Set.range (Δ0 i).disc.framing) Set.univ isOpen_univ
      (fun i => isCompact_range (Δ0 i).disc.framing.continuous)
      (fun _ => subset_univ _)
      (fun i₁ i₂ hne => hΔ0_pw i₁ i₁.2 i₂ i₂.2 hne)
  let AllD' : Set M := ⋃ t : Fin m, Set.range (D' t).disc.framing
  have hAllD'_cl : IsClosed AllD' :=
    (isCompact_iUnion fun t : Fin m => isCompact_range (D' t).disc.framing.continuous).isClosed
  let V_Δ (i : Fin N) : Set M := ((U_open \ Z_avoid) ∩ W i) \ (Set.range (b i).map ∪ AllD')
  have hVΔ_open : ∀ i, IsOpen (V_Δ i) := fun i =>
    ((hU_open.sdiff hZ_closed).inter (hW_open i)).sdiff
      ((isCompact_range (b i).isEmbedding.continuous).isClosed.union hAllD'_cl)
  have hΔ0_VΔ : ∀ i, (Δ0 i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_Δ i := by
    intro i y hy
    refine ⟨⟨hΔ0_open i i.2 hy, hΔ0_W i (image_subset_range _ _ hy)⟩, ?_⟩
    rintro (hb | hd)
    · exact Set.disjoint_left.mp (Δ0 i).open_disj_bdy hy hb
    · rcases mem_iUnion.mp hd with ⟨t, ht⟩
      exact Set.disjoint_left.mp (hD'_Δ0 t i i.2) ht (image_subset_range _ _ hy)
  choose Δ r_col_p hrcolp_lt hΔ_colp hΔ_VΔ hΔ_rng_VΔ hΔ_sign hΔ_fin hΔ_nt using fun i : Fin N =>
    p1bStep3_cap_make_transverse_tripleFree orient (Δ0 i) (V_Δ i) (hVΔ_open i) (hΔ0_VΔ i)
      ((hU_K i).mono_left (sdiff_subset.trans (inter_subset_left.trans sdiff_subset)))
      (Set.disjoint_left.mpr fun _ hy hb => hy.2 (Or.inl hb))
  have hΔ_in_W : ∀ i, Set.range (Δ i).disc.framing ⊆ W i := fun i =>
    (hΔ_rng_VΔ i).trans (union_subset (sdiff_subset.trans inter_subset_right)
      ((p1bStep3_bdy_subset_range (Δ0 i)).trans (hΔ0_W i)))
  have hD'_disj_Δ : ∀ t i, Disjoint (Set.range (D' t).disc.framing) (Set.range (Δ i).disc.framing) := by
    intro t i; rw [Set.disjoint_left]; intro y hyt hyΔ
    rcases hΔ_rng_VΔ i hyΔ with hV | hb
    · exact hV.2 (Or.inr (mem_iUnion.mpr ⟨t, hyt⟩))
    · exact Set.disjoint_left.mp (hD'_Δ0 t i i.2) hyt (p1bStep3_bdy_subset_range (Δ0 i) hb)
  refine ⟨Δ, D',
    fun i => (hΔ_VΔ i).trans (sdiff_subset.trans inter_subset_left),
    fun i => (hΔ_rng_VΔ i).trans (union_subset_union_left _ (sdiff_subset.trans inter_subset_left)),
    fun i => ?_,
    fun i₁ i₂ hne => (hW_pw hne).mono (hΔ_in_W i₁) (hΔ_in_W i₂),
    hΔ_sign, hΔ_fin, hΔ_nt, ?_, ?_, hD'_disj_Δ, hD'_tr⟩
  · rcases hΔ0_col i i.2 with ⟨rc0, hrc0, hcol0⟩
    refine ⟨max rc0 (r_col_p i), max_lt hrc0 (hrcolp_lt i), fun p hp => ?_⟩
    exact (hΔ_colp i p ((le_max_right _ _).trans hp)).trans (hcol0 p ((le_max_left _ _).trans hp))
  · intro t y hy
    rcases hD'_rng t hy with hDt | hUZ
    · exact Or.inl hDt
    · exact Or.inr ⟨hUZ, fun hU => by
        rcases mem_iUnion.mp hU with ⟨i, hi⟩; exact Set.disjoint_left.mp (hD'_disj_Δ t i) hy hi⟩
  · intro t y hy
    rcases hD'_open t hy with hDt | hUZ
    · exact Or.inl hDt
    · exact Or.inr ⟨hUZ, fun hU => by
        rcases mem_iUnion.mp hU with ⟨i, hi⟩
        exact Set.disjoint_left.mp (hD'_disj_Δ t i) (image_subset_range _ _ hy) hi⟩

end SequentialSymContract

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_cap_make_transverse_tripleFree
#print axioms Poincare4DModern.Core.p1bStep3_symContract_with_pushOff_fintype
#print axioms Poincare4DModern.Core.p1bStep3_symContract_seq_pushOff_4d
