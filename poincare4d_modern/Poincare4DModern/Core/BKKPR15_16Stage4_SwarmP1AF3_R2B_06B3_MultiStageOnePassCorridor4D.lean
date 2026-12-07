import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_06B2_SingleStageCorridorPushout4D

/-!
# Frontier #3 `Sub3.2` Pass 2B — Module R2B_06B3: Multi-Stage One-Pass Simultaneous Vertical-Corridor Clearance
(`BKKPR15_16Stage4_SwarmP1AF3_R2B_06B3_MultiStageOnePassCorridor4D`)

Combines `R2B_06B2.r2b_single_stage_corridor_pushout_and_caps`, `R2B_06B1.r2b_exists_disj_open_envelopes`,
`R2B_06B1.r2b_compose_disj_pushouts`, `R2B_05A.r2b_exists_distinct_x_shear_parabLens2D`, and
`V0_03A.v0_parabLens_sq_cut_and_cap_vert_corridor` to clear ANY finite family of pairwise-disjoint
`SmoothModelSurfaceStage4D` stages simultaneously in ONE vertical-corridor pass!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval Classical

section MultiStageOnePass

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 1600000 in
/-- **Multi-Stage One-Pass Simultaneous Vertical-Corridor Clearance (`r2b_multi_stage_onePass_corridor_clear`)**:
Clears ANY finite pairwise-disjoint family `st : ∀ a : Fin N_GB, SmoothModelSurfaceStage4D (b a)`
from a `K_bB`-free smooth transverse map `f_sm` on `parabLens2D` in ONE simultaneous pass, preserving
`K_base_init`, `parabLensBdry2D`, `U_shell`, and certifying literal `03D2D` `hf_vert_corridor`! -/
theorem r2b_multi_stage_onePass_corridor_clear
    {N_GB : ℕ} {K_bdy : Fin N_GB → Set M}
    {b : ∀ a : Fin N_GB, FramedDiskBoundary M (K_bdy a)}
    (st : ∀ a : Fin N_GB, SmoothModelSurfaceStage4D (b a))
    (hSt_pw : Pairwise fun a c : Fin N_GB =>
      Disjoint (st a).toThickened.thickening (st c).toThickened.thickening)
    {K_base_init K_bB K_MB U_shell : Set M}
    (hKbase_cl : IsClosed K_base_init) (hKbB_cl : IsClosed K_bB) (hKMB_cl : IsClosed K_MB)
    (hUsh_open : IsOpen U_shell)
    (hSt_sh : ∀ a, (st a).toThickened.thickening ⊆ U_shell)
    (hSt_disj_base : ∀ a, Disjoint ((st a).toThickened.thickening \ Set.range (b a).map) K_base_init)
    (hSt_disj_MB : ∀ a, Disjoint (st a).toThickened.thickening K_MB)
    (hSt_open_nobB : ∀ a, Disjoint ((st a).toThickened.thickening \ Set.range (b a).map) K_bB)
    {f_sm : Euc 2 → M} {U_f : Set (Euc 2)}
    (hUf_open : IsOpen U_f) (hLens_Uf : parabLens2D ⊆ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_sm U_f)
    (hf_avoid : Disjoint (f_sm '' parabLens2D) K_base_init)
    (hf_nobB : Disjoint (f_sm '' parabLens2D) K_bB)
    (hf_shell : f_sm '' parabLens2D ⊆ U_shell)
    (hf_bdry_miss : ∀ a, Disjoint (f_sm '' parabLensBdry2D) (st a).toThickened.thickening)
    -- Interior `K_MB` hits and top parabola `K_MB` clearance:
    {P_MB_int : Set (Euc 2)} (hPMB_fin : P_MB_int.Finite) (hPMB_int : P_MB_int ⊆ parabLensInt2D)
    (hf_MB_cover : ∀ p ∈ parabLensInt2D, f_sm p ∈ K_MB → p ∈ P_MB_int)
    (hf_top_noMB : ∀ p ∈ parabLens2D, |p 0| < 1 → p 1 = 1 - p 0 ^ 2 → f_sm p ∉ K_MB)
    -- Per-stage rim clearance:
    (η_r : Fin N_GB → ℝ) (hηr0 : ∀ a, 0 < η_r a) (hηr_lt : ∀ a, η_r a < 1 / 4)
    (hf_noRim : ∀ a, Disjoint (f_sm '' parabLens2D) ((st a).baseMap '' (euc2ProdToEuc4 ''
      ({u : Euc 2 | ‖u‖ ≤ 1 ∧
        (∀ j₂ : Fin (st a).toThickened.genus,
          punctureRadius (st a).toThickened.genus ≤ ‖u - punctureCenter (st a).toThickened.genus j₂‖) ∧
        1 - 2 * η_r a ≤ ‖u‖} ×ˢ Metric.closedBall (0 : Euc 2) 1))))
    -- Per-stage finite base core hits:
    (N_b : Fin N_GB → ℕ)
    (p_base x_base : ∀ a : Fin N_GB, Fin (N_b a) → Euc 2)
    (hp_b_inj : ∀ a, Function.Injective (p_base a))
    (hp_b_int : ∀ a i, p_base a i ∈ parabLensInt2D)
    (hx_b_strict : ∀ a i, ‖x_base a i‖ < 1 - η_r a ∧
      ∀ j₂ : Fin (st a).toThickened.genus,
        punctureRadius (st a).toThickened.genus < ‖x_base a i - punctureCenter (st a).toThickened.genus j₂‖)
    (hf_b_hit : ∀ a i, f_sm (p_base a i) = (st a).baseMap (euc2ProdToEuc4 (x_base a i, 0)))
    (hf_b_tr : ∀ a i, IsManifoldTransverseAt 4
      (fun u : Euc 2 => (st a).baseMap (euc2ProdToEuc4 (u, 0))) f_sm (x_base a i) (p_base a i))
    (hf_b_cover : ∀ a, ∀ p ∈ parabLens2D, ∀ x : Euc 2, ‖x‖ ≤ 1 →
      (∀ j₂ : Fin (st a).toThickened.genus,
        punctureRadius (st a).toThickened.genus ≤ ‖x - punctureCenter (st a).toThickened.genus j₂‖) →
      f_sm p = (st a).baseMap (euc2ProdToEuc4 (x, 0)) → ∃ i : Fin (N_b a), p = p_base a i)
    -- Per-stage finite torus core hits:
    (N_t : ∀ a : Fin N_GB, Fin (st a).toThickened.genus → ℕ)
    (p_tor : ∀ a : Fin N_GB, ∀ j₂ : Fin (st a).toThickened.genus, Fin (N_t a j₂) → Euc 2)
    (θ_tor φ_tor : ∀ a : Fin N_GB, ∀ j₂ : Fin (st a).toThickened.genus, Fin (N_t a j₂) → BoundaryS1)
    (hp_t_inj : ∀ a j₂, Function.Injective (p_tor a j₂))
    (hp_t_int : ∀ a j₂ i, p_tor a j₂ i ∈ parabLensInt2D)
    (hq_t_strict : ∀ a j₂ i, 1 / 16 < ‖(θ_tor a j₂ i).1 - torusBaseE0‖ ^ 2 + ‖(φ_tor a j₂ i).1 - torusBaseE0‖ ^ 2)
    (hf_t_hit : ∀ a j₂ i, f_sm (p_tor a j₂ i) = (st a).torusMap j₂ (torusThickMap (θ_tor a j₂ i).1 (φ_tor a j₂ i).1 0))
    (hf_t_tr : ∀ a j₂ i, IsManifoldTransverseAt 4
      (fun u : Euc 2 => (st a).torusMap j₂ (r2bTorusLocalMap (θ_tor a j₂ i) (φ_tor a j₂ i) (euc2ProdToEuc4 (u, 0))))
      f_sm 0 (p_tor a j₂ i))
    (hf_t_cover : ∀ a j₂, ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, (θ, φ) ∈ torusPunctured2D →
      f_sm p = (st a).torusMap j₂ (torusThickMap θ.1 φ.1 0) → ∃ i : Fin (N_t a j₂), p = p_tor a j₂ i)
    -- Per-stage corridor cap data avoiding `K_base_init ∪ ⋃ c, (st c).toThickened.thickening`:
    (hCor_base : ∀ (a : Fin N_GB) (i : Fin (N_b a)),
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) = (st a).baseMap (euc2ProdToEuc4 (x_base a i, (1 + r₀) • z.1))) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer)
            (K_base_init ∪ ⋃ c : Fin N_GB, (st c).toThickened.thickening) ∧
          Set.range H_all ∪ Set.range D_outer ⊆ U_shell ∧
          Disjoint (Set.range H_all) K_MB ∧
          Disjoint (Set.range D_outer) K_bB ∧
          (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB))
    (hCor_tor : ∀ (a : Fin N_GB) (j₂ : Fin (st a).toThickened.genus) (i : Fin (N_t a j₂)),
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) =
            (st a).torusMap j₂ (torusThickMap (θ_tor a j₂ i).1 (φ_tor a j₂ i).1 ((1 + r₀) • z.1))) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer)
            (K_base_init ∪ ⋃ c : Fin N_GB, (st c).toThickened.thickening) ∧
          Set.range H_all ∪ Set.range D_outer ⊆ U_shell ∧
          Disjoint (Set.range H_all) K_MB ∧
          Disjoint (Set.range D_outer) K_bB ∧
          (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ K_bB)) :
    ∃ f_core : Euc 2 → M,
      ContinuousOn f_core parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f_core p = f_sm p) ∧
      Disjoint (f_core '' parabLens2D) (K_base_init ∪ ⋃ a : Fin N_GB, (st a).toThickened.thickening) ∧
      f_core '' parabLens2D ⊆ U_shell ∧
      (∀ p ∈ parabLens2D, f_core p ∈ K_MB →
        ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          f_core (parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ K_bB) := by
  classical
  -- Step 1: Tagged finite index type `HitIdx` for ALL base & torus hits across all `N_GB` stages:
  let HitIdx := Σ a : Fin N_GB, Fin (N_b a) ⊕ Σ j₂ : Fin (st a).toThickened.genus, Fin (N_t a j₂)
  let p_orig : HitIdx → Euc 2 := fun h =>
    match h.2 with
    | Sum.inl i => p_base h.1 i
    | Sum.inr ⟨j₂, i⟩ => p_tor h.1 j₂ i
  have hp_orig_int : ∀ h : HitIdx, p_orig h ∈ parabLensInt2D := by
    rintro ⟨a, i | ⟨j₂, i⟩⟩
    · exact hp_b_int a i
    · exact hp_t_int a j₂ i
  have hf_hit_mem_st : ∀ h : HitIdx, f_sm (p_orig h) ∈ (st h.1).toThickened.thickening := by
    rintro ⟨a, i | ⟨j₂, i⟩⟩
    · change f_sm (p_base a i) ∈ (st a).toThickened.thickening
      rw [hf_b_hit a i, (st a).thickening_eq]; left
      let p : StandardHandle :=
        (⟨x_base a i, mem_closedBall_zero_iff.mpr (by linarith [(hx_b_strict a i).1, hηr0 a])⟩,
         ⟨0, mem_closedBall_self zero_le_one⟩)
      exact ⟨handleToEuc4 p, ⟨p, fun j₂ => ((hx_b_strict a i).2 j₂).le, rfl⟩, rfl⟩
    · change f_sm (p_tor a j₂ i) ∈ (st a).toThickened.thickening
      rw [hf_t_hit a j₂ i, (st a).thickening_eq]; right
      exact Set.mem_iUnion.mpr ⟨j₂, torusThickMap (θ_tor a j₂ i).1 (φ_tor a j₂ i).1 0,
        ⟨((θ_tor a j₂ i, φ_tor a j₂ i), ⟨0, mem_closedBall_self zero_le_one⟩),
          ⟨(hq_t_strict a j₂ i).le, trivial⟩, rfl⟩, rfl⟩
  have hp_orig_inj : Function.Injective p_orig := by
    rintro ⟨a₁, s₁⟩ ⟨a₂, s₂⟩ hEq
    have ha_eq : a₁ = a₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (hSt_pw hne)
        (hf_hit_mem_st ⟨a₁, s₁⟩) (by rw [show p_orig ⟨a₁, s₁⟩ = p_orig ⟨a₂, s₂⟩ from hEq]; exact hf_hit_mem_st ⟨a₂, s₂⟩)
    subst ha_eq
    rcases s₁ with i₁ | ⟨j₁, i₁⟩ <;> rcases s₂ with i₂ | ⟨j₂, i₂⟩
    · rw [hp_b_inj a₁ hEq]
    · exfalso
      have hfm : f_sm (p_base a₁ i₁) = f_sm (p_tor a₁ j₂ i₂) := congrArg f_sm hEq
      rw [hf_b_hit a₁ i₁, hf_t_hit a₁ j₂ i₂] at hfm
      exact r2b_stage_base_pt_not_torus (st a₁) (by linarith [(hx_b_strict a₁ i₁).1, hηr0 a₁])
        (hx_b_strict a₁ i₁).2 ⟨0, mem_closedBall_self zero_le_one⟩ j₂
        ⟨torusThickMap (θ_tor a₁ j₂ i₂).1 (φ_tor a₁ j₂ i₂).1 0,
          ⟨((θ_tor a₁ j₂ i₂, φ_tor a₁ j₂ i₂), ⟨0, mem_closedBall_self zero_le_one⟩),
            ⟨(hq_t_strict a₁ j₂ i₂).le, trivial⟩, rfl⟩, hfm.symm⟩
    · exfalso
      have hfm : f_sm (p_base a₁ i₂) = f_sm (p_tor a₁ j₁ i₁) := (congrArg f_sm hEq).symm
      rw [hf_b_hit a₁ i₂, hf_t_hit a₁ j₁ i₁] at hfm
      exact r2b_stage_base_pt_not_torus (st a₁) (by linarith [(hx_b_strict a₁ i₂).1, hηr0 a₁])
        (hx_b_strict a₁ i₂).2 ⟨0, mem_closedBall_self zero_le_one⟩ j₁
        ⟨torusThickMap (θ_tor a₁ j₁ i₁).1 (φ_tor a₁ j₁ i₁).1 0,
          ⟨((θ_tor a₁ j₁ i₁, φ_tor a₁ j₁ i₁), ⟨0, mem_closedBall_self zero_le_one⟩),
            ⟨(hq_t_strict a₁ j₁ i₁).le, trivial⟩, rfl⟩, hfm.symm⟩
    · have hj_eq : j₁ = j₂ := by
        by_contra hne
        have hfm : f_sm (p_tor a₁ j₁ i₁) = f_sm (p_tor a₁ j₂ i₂) := congrArg f_sm hEq
        rw [hf_t_hit a₁ j₁ i₁, hf_t_hit a₁ j₂ i₂] at hfm
        exact Set.disjoint_left.mp ((st a₁).torus_pw_disjoint hne)
          ⟨torusThickMap (θ_tor a₁ j₁ i₁).1 (φ_tor a₁ j₁ i₁).1 0,
            ⟨((θ_tor a₁ j₁ i₁, φ_tor a₁ j₁ i₁), ⟨0, mem_closedBall_self zero_le_one⟩),
              ⟨(hq_t_strict a₁ j₁ i₁).le, trivial⟩, rfl⟩, rfl⟩
          ⟨torusThickMap (θ_tor a₁ j₂ i₂).1 (φ_tor a₁ j₂ i₂).1 0,
            ⟨((θ_tor a₁ j₂ i₂, φ_tor a₁ j₂ i₂), ⟨0, mem_closedBall_self zero_le_one⟩),
              ⟨(hq_t_strict a₁ j₂ i₂).le, trivial⟩, rfl⟩, hfm.symm⟩
      subst hj_eq
      exact by rw [hp_t_inj a₁ j₁ hEq]
  -- Step 2: Shear `P_all := Set.range p_orig ∪ P_MB_int` so all `x`-coordinates are pairwise distinct!
  let P_hits : Set (Euc 2) := Set.range p_orig
  have hPhits_fin : P_hits.Finite := Set.finite_range p_orig
  have hPhits_int : P_hits ⊆ parabLensInt2D := by rintro _ ⟨h, rfl⟩; exact hp_orig_int h
  let P_all : Set (Euc 2) := P_hits ∪ P_MB_int
  have hPall_fin : P_all.Finite := hPhits_fin.union hPMB_fin
  have hPall_int : P_all ⊆ parabLensInt2D := Set.union_subset hPhits_int hPMB_int
  obtain ⟨δ_bdry, ψ, hδb0, hψ_fix, hψ_lens, hψ_int, hψ_injX⟩ :=
    r2b_exists_distinct_x_shear_parabLens2D hPall_fin hPall_int
  have hψ_bdry_fix : ∀ z : Euc 2, z ∈ parabLensBdry2D → ψ.toEquiv z = z := fun z hz =>
    hψ_fix z (Or.inl (Metric.self_subset_thickening hδb0 parabLensBdry2D hz))
  have hψsymm_bdry : ∀ z : Euc 2, z ∈ parabLensBdry2D → ψ.toEquiv.symm z = z := fun z hz =>
    (Equiv.symm_apply_eq ψ.toEquiv).mpr (hψ_bdry_fix z hz).symm
  have hψsymm_lens : ∀ q : Euc 2, q ∈ parabLens2D → ψ.toEquiv.symm q ∈ parabLens2D := fun q hq => by
    rw [hψ_lens]; simpa using hq
  have hψsymm_int : ∀ q : Euc 2, q ∈ parabLensInt2D → ψ.toEquiv.symm q ∈ parabLensInt2D := fun q hq => by
    rw [hψ_int]; simpa using hq
  let U_f' : Set (Euc 2) := ψ.toEquiv.symm ⁻¹' U_f
  have hUf'_open : IsOpen U_f' := hUf_open.preimage ψ.contDiff_invFun.continuous
  have hLens_Uf' : parabLens2D ⊆ U_f' := fun q hq => hLens_Uf (hψsymm_lens q hq)
  let f_sh : Euc 2 → M := fun q => f_sm (ψ.toEquiv.symm q)
  have hfsh_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_sh U_f' :=
    hf_cd.comp ψ.contDiff_invFun.contMDiff.contMDiffOn fun _ h => h
  have hfsh_cont : ContinuousOn f_sh parabLens2D := hfsh_cd.continuousOn.mono hLens_Uf'
  have hfsh_bdry : ∀ q ∈ parabLensBdry2D, f_sh q = f_sm q := fun q hq => by
    dsimp only [f_sh]; rw [hψsymm_bdry q hq]
  have hfsh_img_sub : f_sh '' parabLens2D ⊆ f_sm '' parabLens2D := by
    rintro _ ⟨q, hq, rfl⟩; exact ⟨ψ.toEquiv.symm q, hψsymm_lens q hq, rfl⟩
  -- Step 3: Pairwise-disjoint open envelopes `W_env a ⊇ (st a).toThickened.thickening` inside `U_shell`!
  obtain ⟨W_env, hWenv_open, hWenv_sup, hWenv_sub, hWenv_pw⟩ := r2b_exists_disj_open_envelopes
    (fun a : Fin N_GB => (st a).toThickened.thickening) (fun _ => U_shell)
    (fun a => bdyV2_surfaceStage_thickening_isCompact (st a)) hSt_pw (fun _ => hUsh_open) hSt_sh
  -- Step 4: Choose `r_max h > 0` for every hit `h : HitIdx` separating strips, staying in `parabLensInt2D`,
  -- AND keeping `f_sh '' r2bClosedSq (ψ (p_orig h)) (r_max h) ⊆ W_env h.1`!
  let p_sh : HitIdx → Euc 2 := fun h => ψ.toEquiv (p_orig h)
  have hp_sh_int : ∀ h : HitIdx, p_sh h ∈ parabLensInt2D := fun h => (hψ_int (p_orig h)).mp (hp_orig_int h)
  have hrmax_each : ∀ h : HitIdx, ∃ r_max : ℝ, 0 < r_max ∧
      r2bClosedSq (p_sh h) r_max ⊆ parabLensInt2D ∧
      f_sh '' r2bClosedSq (p_sh h) r_max ⊆ W_env h.1 ∧
      ∀ z ∈ P_all, z ≠ p_orig h → 2 * r_max < |(ψ.toEquiv z) 0 - (p_sh h) 0| := fun h => by
    obtain ⟨r_b, hrb0, hrb_sub⟩ := Metric.isOpen_iff.mp isOpen_parabLensInt2D (p_sh h) (hp_sh_int h)
    have hfsh_at : ContinuousAt f_sh (p_sh h) :=
      hfsh_cd.continuousOn.continuousAt (hUf'_open.mem_nhds (hLens_Uf' (parabLensInt2D_subset_parabLens2D (hp_sh_int h))))
    have hmem_W : f_sh (p_sh h) ∈ W_env h.1 := by
      change f_sm (ψ.toEquiv.symm (ψ.toEquiv (p_orig h))) ∈ W_env h.1
      rw [ψ.toEquiv.symm_apply_apply]; exact hWenv_sup h.1 (hf_hit_mem_st h)
    obtain ⟨r_w, hrw0, hrw_sub⟩ := Metric.eventually_nhds_iff.mp
      (hfsh_at.preimage_mem_nhds ((hWenv_open h.1).mem_nhds hmem_W))
    let S_other : Finset (Euc 2) := hPall_fin.toFinset.erase (p_orig h)
    have hgap : ∃ d_x : ℝ, 0 < d_x ∧ ∀ z ∈ S_other, d_x < |(ψ.toEquiv z) 0 - (p_sh h) 0| := by
      by_cases hne : S_other.Nonempty
      · let gfun : Euc 2 → ℝ := fun z => |(ψ.toEquiv z) 0 - (p_sh h) 0|
        obtain ⟨z_m, hz_m, hmin⟩ := S_other.exists_min_image gfun hne
        have hz_ne : z_m ≠ p_orig h := (Finset.mem_erase.mp hz_m).1
        have hz_all : z_m ∈ P_all := hPall_fin.mem_toFinset.mp (Finset.mem_erase.mp hz_m).2
        have hpos : 0 < gfun z_m := by
          dsimp only [gfun]; rw [abs_pos, sub_ne_zero]
          intro heq; exact hz_ne (hψ_injX hz_all (Or.inl ⟨h, rfl⟩) heq)
        exact ⟨gfun z_m / 2, half_pos hpos, fun z hz => lt_of_lt_of_le (half_lt_self hpos) (hmin z hz)⟩
      · exact ⟨1, zero_lt_one, fun z hz => (hne ⟨z, hz⟩).elim⟩
    obtain ⟨d_x, hdx0, hdx⟩ := hgap
    let r_m : ℝ := min (min (r_b / 4) (r_w / 4)) (d_x / 4)
    have hrm0 : 0 < r_m := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
    have hdist_sq : ∀ q ∈ r2bClosedSq (p_sh h) r_m, dist q (p_sh h) < min r_b r_w := fun q hq => by
      rw [dist_eq_norm]
      have h1 : ‖q - p_sh h‖ ^ 2 = (q 0 - p_sh h 0) ^ 2 + (q 1 - p_sh h 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have h0s : (q 0 - p_sh h 0) ^ 2 ≤ r_m ^ 2 := by rw [← sq_abs]; nlinarith [hq.1, abs_nonneg (q 0 - p_sh h 0)]
      have h1s : (q 1 - p_sh h 1) ^ 2 ≤ r_m ^ 2 := by rw [← sq_abs]; nlinarith [hq.2, abs_nonneg (q 1 - p_sh h 1)]
      have hle_b : r_m ≤ r_b / 4 := (min_le_left _ _).trans (min_le_left _ _)
      have hle_w : r_m ≤ r_w / 4 := (min_le_left _ _).trans (min_le_right _ _)
      exact lt_min (by nlinarith [norm_nonneg (q - p_sh h)]) (by nlinarith [norm_nonneg (q - p_sh h)])
    refine ⟨r_m, hrm0, fun q hq => hrb_sub (lt_of_lt_of_le (hdist_sq q hq) (min_le_left _ _)),
      by rintro _ ⟨q, hq, rfl⟩; exact hrw_sub (lt_of_lt_of_le (hdist_sq q hq) (min_le_right _ _)),
      fun z hz hne => by
        have hzo : z ∈ S_other := Finset.mem_erase.mpr ⟨hne, hPall_fin.mem_toFinset.mpr hz⟩
        linarith [hdx z hzo, min_le_right (min (r_b / 4) (r_w / 4)) (d_x / 4)]⟩
  choose r_max hrmax0 hrmax_int hrmax_W hrmax_gap using hrmax_each
  -- Step 5: Invoke `R2B_06B2.r2b_single_stage_corridor_pushout_and_caps` independently on each `a : Fin N_GB`!
  have hStagePush : ∀ a : Fin N_GB,
      let K_av_a : Set M := K_base_init ∪ ⋃ (c : Fin N_GB) (_ : c ≠ a), (st c).toThickened.thickening
      ∃ (P_st : C(M, M))
        (r_b : Fin (N_b a) → ℝ) (G_b : Fin (N_b a) → Euc 2 → M)
        (r_t : ∀ j₂ : Fin (st a).toThickened.genus, Fin (N_t a j₂) → ℝ)
        (G_t : ∀ j₂ : Fin (st a).toThickened.genus, Fin (N_t a j₂) → Euc 2 → M),
        (∀ x ∉ W_env a, P_st x = x) ∧
        (∀ x ∈ W_env a, P_st x ∈ W_env a) ∧
        (∀ x : M, P_st x = x ∨ (P_st x ∈ U_shell ∧ P_st x ∉ K_av_a ∧ P_st x ∉ K_bB ∧ P_st x ∉ K_MB)) ∧
        (∀ x ∈ K_MB, P_st x = x) ∧
        (∀ x ∈ K_bB, P_st x = x) ∧
        (∀ p ∈ parabLensBdry2D, P_st (f_sh p) = f_sh p) ∧
        (∀ i, 0 < r_b i ∧ r_b i ≤ r_max ⟨a, Sum.inl i⟩ ∧
          ContinuousOn (G_b i) r2bUnitSq ∧
          (∀ u ∈ r2bUnitSqBdry, G_b i u = P_st (f_sh (p_sh ⟨a, Sum.inl i⟩ + r_b i • u))) ∧
          Disjoint (G_b i '' r2bUnitSq) (K_base_init ∪ ⋃ c : Fin N_GB, (st c).toThickened.thickening) ∧
          G_b i '' r2bUnitSq ⊆ U_shell ∧
          (∀ u ∈ r2bUnitSq, G_b i u ∈ K_MB →
            ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G_b i (WithLp.toLp 2 ![u 0, v']) ∉ K_bB)) ∧
        (∀ j₂ i, 0 < r_t j₂ i ∧ r_t j₂ i ≤ r_max ⟨a, Sum.inr ⟨j₂, i⟩⟩ ∧
          ContinuousOn (G_t j₂ i) r2bUnitSq ∧
          (∀ u ∈ r2bUnitSqBdry, G_t j₂ i u = P_st (f_sh (p_sh ⟨a, Sum.inr ⟨j₂, i⟩⟩ + r_t j₂ i • u))) ∧
          Disjoint (G_t j₂ i '' r2bUnitSq) (K_base_init ∪ ⋃ c : Fin N_GB, (st c).toThickened.thickening) ∧
          G_t j₂ i '' r2bUnitSq ⊆ U_shell ∧
          (∀ u ∈ r2bUnitSq, G_t j₂ i u ∈ K_MB →
            ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G_t j₂ i (WithLp.toLp 2 ![u 0, v']) ∉ K_bB)) ∧
        (∀ q ∈ parabLens2D,
          (∀ i : Fin (N_b a), q ∉ r2bOpenSq (p_sh ⟨a, Sum.inl i⟩) (r_b i)) →
          (∀ j₂ (i : Fin (N_t a j₂)), q ∉ r2bOpenSq (p_sh ⟨a, Sum.inr ⟨j₂, i⟩⟩) (r_t j₂ i)) →
          P_st (f_sh q) ∉ (st a).toThickened.thickening) := fun a => by
    let K_av_a : Set M := K_base_init ∪ ⋃ (c : Fin N_GB) (_ : c ≠ a), (st c).toThickened.thickening
    have hKav_cl : IsClosed K_av_a := hKbase_cl.union <|
      isClosed_iUnion_of_finite fun c => isClosed_iUnion_of_finite fun _ =>
        (bdyV2_surfaceStage_thickening_isCompact (st c)).isClosed
    have hKeq : K_av_a ∪ (st a).toThickened.thickening =
        K_base_init ∪ ⋃ c : Fin N_GB, (st c).toThickened.thickening := by
      ext y; constructor
      · rintro ((hb | hfor) | ha)
        · exact Or.inl hb
        · rcases Set.mem_iUnion.mp hfor with ⟨c, hc⟩; rcases Set.mem_iUnion.mp hc with ⟨_, hyc⟩
          exact Or.inr (Set.mem_iUnion.mpr ⟨c, hyc⟩)
        · exact Or.inr (Set.mem_iUnion.mpr ⟨a, ha⟩)
      · rintro (hb | hall)
        · exact Or.inl (Or.inl hb)
        · rcases Set.mem_iUnion.mp hall with ⟨c, hyc⟩
          by_cases hca : c = a
          · subst hca; exact Or.inr hyc
          · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hca, hyc⟩⟩))
    have hSt_disj_av : Disjoint ((st a).toThickened.thickening \ Set.range (b a).map) K_av_a :=
      (hSt_disj_base a).union_right (Set.disjoint_iUnion_right.mpr fun c =>
        Set.disjoint_iUnion_right.mpr fun hca => (hSt_pw (Ne.symm hca)).mono_left Set.sdiff_subset)
    have hfsh_bdry_a : Disjoint (f_sh '' parabLensBdry2D) (st a).toThickened.thickening :=
      (hf_bdry_miss a).mono_left (by rintro _ ⟨q, hq, rfl⟩; rw [hfsh_bdry q hq]; exact ⟨q, hq, rfl⟩)
    obtain ⟨P_st, r_b, G_b, r_t, G_t, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      r2b_single_stage_corridor_pushout_and_caps (st a) hKav_cl hKbB_cl hKMB_cl hUsh_open (hWenv_open a)
        (fun y hy => ⟨hSt_sh a hy, hWenv_sup a hy⟩) hSt_disj_av (hSt_disj_MB a) (hSt_open_nobB a)
        hUf'_open hLens_Uf' hfsh_cd hfsh_bdry_a (hηr0 a) (hηr_lt a)
        ((hf_noRim a).mono_left hfsh_img_sub)
        (fun i => p_sh ⟨a, Sum.inl i⟩) (x_base a) (fun i => r_max ⟨a, Sum.inl i⟩)
        (fun i => hp_sh_int ⟨a, Sum.inl i⟩) (fun i => hrmax0 ⟨a, Sum.inl i⟩)
        (fun i => hrmax_int ⟨a, Sum.inl i⟩) (hx_b_strict a)
        (fun i => by change f_sm (ψ.toEquiv.symm (ψ.toEquiv (p_base a i))) = _; rw [ψ.toEquiv.symm_apply_apply]; exact hf_b_hit a i)
        (fun i => r2b_isManifoldTransverseAt_comp_diffeo hUf_open hf_cd ψ
          (hLens_Uf (parabLensInt2D_subset_parabLens2D (hp_b_int a i))) (hf_b_tr a i))
        (fun q hq x hx1 hxp hfq => by
          obtain ⟨i, hi⟩ := hf_b_cover a (ψ.toEquiv.symm q) (hψsymm_lens q hq) x hx1 hxp hfq
          exact ⟨i, (Equiv.symm_apply_eq ψ.toEquiv).mp hi⟩)
        (N_t a) (fun j₂ i => p_sh ⟨a, Sum.inr ⟨j₂, i⟩⟩) (θ_tor a) (φ_tor a)
        (fun j₂ i => r_max ⟨a, Sum.inr ⟨j₂, i⟩⟩)
        (fun j₂ i => hp_sh_int ⟨a, Sum.inr ⟨j₂, i⟩⟩) (fun j₂ i => hrmax0 ⟨a, Sum.inr ⟨j₂, i⟩⟩)
        (fun j₂ i => hrmax_int ⟨a, Sum.inr ⟨j₂, i⟩⟩) (hq_t_strict a)
        (fun j₂ i => by change f_sm (ψ.toEquiv.symm (ψ.toEquiv (p_tor a j₂ i))) = _; rw [ψ.toEquiv.symm_apply_apply]; exact hf_t_hit a j₂ i)
        (fun j₂ i => r2b_isManifoldTransverseAt_comp_diffeo hUf_open hf_cd ψ
          (hLens_Uf (parabLensInt2D_subset_parabLens2D (hp_t_int a j₂ i))) (hf_t_tr a j₂ i))
        (fun j₂ q hq θ φ hq2D hfq => by
          obtain ⟨i, hi⟩ := hf_t_cover a j₂ (ψ.toEquiv.symm q) (hψsymm_lens q hq) θ φ hq2D hfq
          exact ⟨i, (Equiv.symm_apply_eq ψ.toEquiv).mp hi⟩)
        (fun i => by rw [hKeq]; exact hCor_base a i)
        (fun j₂ i => by rw [hKeq]; exact hCor_tor a j₂ i)
    rw [hKeq] at h7 h8
    exact ⟨P_st, r_b, G_b, r_t, G_t, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  choose P_st r_b G_b r_t G_t hPst_out hPst_in hPst_alt hPst_fixMB hPst_fixbB hPst_fixBdry
    hPst_bCaps hPst_tCaps hPst_clear using hStagePush
  -- Step 6: Compose `P_tot := r2b_compose_disj_pushouts W_env P_st` and define `f_pushed := P_tot ∘ f_sh`!
  obtain ⟨P_tot, hPtot_out, hPtot_in, hPtot_self⟩ :=
    r2b_compose_disj_pushouts W_env hWenv_pw P_st hPst_out hPst_in
  let f_pushed : Euc 2 → M := P_tot ∘ f_sh
  have hfpush_cont : ContinuousOn f_pushed parabLens2D := P_tot.continuous.comp_continuousOn hfsh_cont
  have hfpush_bdry : ∀ q ∈ parabLensBdry2D, f_pushed q = f_sm q := fun q hq => by
    dsimp only [f_pushed, Function.comp_apply]
    by_cases hW : ∃ a : Fin N_GB, f_sh q ∈ W_env a
    · rcases hW with ⟨a, ha⟩; rw [hPtot_in a _ ha, hPst_fixBdry a q hq, hfsh_bdry q hq]
    · push Not at hW; rw [hPtot_out _ hW, hfsh_bdry q hq]
  have hPtot_pres_MB : ∀ x : M, P_tot x ∈ K_MB ↔ x ∈ K_MB := fun x => by
    by_cases hW : ∃ a : Fin N_GB, x ∈ W_env a
    · rcases hW with ⟨a, ha⟩; rw [hPtot_in a x ha]
      constructor
      · intro hM; rcases hPst_alt a x with hsame | hclean
        · rwa [← hsame]
        · exact (hclean.2.2.2 hM).elim
      · intro hM; rw [hPst_fixMB a x hM]; exact hM
    · push Not at hW; rw [hPtot_out x hW]
  have hPtot_pres_bB : ∀ x : M, P_tot x ∈ K_bB ↔ x ∈ K_bB := fun x => by
    by_cases hW : ∃ a : Fin N_GB, x ∈ W_env a
    · rcases hW with ⟨a, ha⟩; rw [hPtot_in a x ha]
      constructor
      · intro hb; rcases hPst_alt a x with hsame | hclean
        · rwa [← hsame]
        · exact (hclean.2.2.1 hb).elim
      · intro hb; rw [hPst_fixbB a x hb]; exact hb
    · push Not at hW; rw [hPtot_out x hW]
  -- Step 7: Re-index `HitIdx ≃ Fin N_tot` and invoke `V0_03A.v0_parabLens_sq_cut_and_cap_vert_corridor` ONCE!
  let eH : Fin (Fintype.card HitIdx) ≃ HitIdx := (Fintype.equivFin HitIdx).symm
  let r_hit : HitIdx → ℝ := fun h =>
    match h with
    | ⟨a, Sum.inl i⟩ => r_b a i
    | ⟨a, Sum.inr ⟨j₂, i⟩⟩ => r_t a j₂ i
  let G_hit : HitIdx → Euc 2 → M := fun h =>
    match h with
    | ⟨a, Sum.inl i⟩ => G_b a i
    | ⟨a, Sum.inr ⟨j₂, i⟩⟩ => G_t a j₂ i
  let p_all : Fin (Fintype.card HitIdx) → Euc 2 := fun k => p_sh (eH k)
  let r_sq : Fin (Fintype.card HitIdx) → ℝ := fun k => r_hit (eH k)
  let G_sq : Fin (Fintype.card HitIdx) → Euc 2 → M := fun k => G_hit (eH k)
  have hrsq0 : ∀ k, 0 < r_sq k := fun k => by
    dsimp only [r_sq, r_hit]; rcases eH k with ⟨a, i | ⟨j₂, i⟩⟩
    · exact (hPst_bCaps a i).1
    · exact (hPst_tCaps a j₂ i).1
  have hrsq_le : ∀ k, r_sq k ≤ r_max (eH k) := fun k => by
    dsimp only [r_sq, r_hit]; rcases eH k with ⟨a, i | ⟨j₂, i⟩⟩
    · exact (hPst_bCaps a i).2.1
    · exact (hPst_tCaps a j₂ i).2.1
  have hSq_int : ∀ k, r2bClosedSq (p_all k) (r_sq k) ⊆ parabLensInt2D := fun k q hq =>
    hrmax_int (eH k) ⟨hq.1.trans (hrsq_le k), hq.2.trans (hrsq_le k)⟩
  have hStrip_pw : Pairwise fun k₁ k₂ : Fin (Fintype.card HitIdx) =>
      Disjoint (Set.Icc (p_all k₁ 0 - r_sq k₁) (p_all k₁ 0 + r_sq k₁))
        (Set.Icc (p_all k₂ 0 - r_sq k₂) (p_all k₂ 0 + r_sq k₂)) := fun k₁ k₂ hne => by
    dsimp only; rw [Set.disjoint_left]; intro x hx1 hx2
    have hpo_ne : p_orig (eH k₁) ≠ p_orig (eH k₂) := fun h => hne (eH.injective (hp_orig_inj h))
    have hg1 := hrmax_gap (eH k₁) (p_orig (eH k₂)) (Or.inl ⟨eH k₂, rfl⟩) hpo_ne.symm
    have hg2 := hrmax_gap (eH k₂) (p_orig (eH k₁)) (Or.inl ⟨eH k₁, rfl⟩) hpo_ne
    have hd : |p_all k₂ 0 - p_all k₁ 0| ≤ r_sq k₁ + r_sq k₂ := by
      rw [abs_le]; constructor <;> linarith [hx1.1, hx1.2, hx2.1, hx2.2]
    have hd' : |p_all k₁ 0 - p_all k₂ 0| ≤ r_sq k₁ + r_sq k₂ := by rwa [abs_sub_comm]
    linarith [hrsq_le k₁, hrsq_le k₂]
  have hfpush_nobB_out : ∀ q ∈ parabLens2D, (∀ k, q ∉ r2bOpenSq (p_all k) (r_sq k)) → f_pushed q ∉ K_bB :=
    fun q hq _ hM => Set.disjoint_left.mp (hf_nobB.mono_left hfsh_img_sub) ⟨q, hq, rfl⟩ ((hPtot_pres_bB _).mp hM)
  have hfpush_noMB_above : ∀ k, ∀ q ∈ parabLens2D,
      |q 0 - p_all k 0| ≤ r_sq k → p_all k 1 + r_sq k ≤ q 1 → f_pushed q ∉ K_MB := by
    intro k q hq hqx hqy hqMB
    have hqMB_sh : f_sh q ∈ K_MB := (hPtot_pres_MB _).mp hqMB
    have hq0_lt : |q 0| < 1 :=
      (hSq_int k (show WithLp.toLp 2 ![q 0, p_all k 1] ∈ r2bClosedSq (p_all k) (r_sq k) from
        ⟨by simpa using hqx, by simp [(hrsq0 k).le]⟩)).1
    have hq_lo : q 0 ^ 2 - 1 < q 1 := by
      have hlt := (hSq_int k (show WithLp.toLp 2 ![q 0, p_all k 1 + r_sq k] ∈ r2bClosedSq (p_all k) (r_sq k) from
        ⟨by simpa using hqx, by simp [abs_of_pos (hrsq0 k)]⟩)).2.1
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hlt; linarith
    by_cases htop : q 1 = 1 - q 0 ^ 2
    · rw [hfsh_bdry q ⟨hq0_lt.le, Or.inr htop⟩] at hqMB_sh
      exact hf_top_noMB q hq hq0_lt htop hqMB_sh
    · have hq_int : q ∈ parabLensInt2D := ⟨hq0_lt, hq_lo, lt_of_le_of_ne hq.2.2 htop⟩
      have hq_orig_MB : ψ.toEquiv.symm q ∈ P_MB_int := hf_MB_cover _ (hψsymm_int q hq_int) hqMB_sh
      have hne : ψ.toEquiv.symm q ≠ p_orig (eH k) := fun h =>
        Set.disjoint_left.mp (hSt_disj_MB (eH k).1) (hf_hit_mem_st (eH k)) (h ▸ hqMB_sh)
      have hgap := hrmax_gap (eH k) (ψ.toEquiv.symm q) (Or.inr hq_orig_MB) hne
      simp only [Equiv.apply_symm_apply] at hgap
      linarith [hrsq_le k, hrmax0 (eH k)]
  have hG_bdry_all : ∀ k, ∀ u ∈ r2bUnitSqBdry, G_sq k u = f_pushed (p_all k + r_sq k • u) := fun k u hu => by
    have hsq_mem : p_all k + r_sq k • u ∈ r2bClosedSq (p_all k) (r_max (eH k)) := by
      have hsq := r2bUnitSqBdry_subset hu
      constructor
      · change |(p_all k 0 + r_sq k * u 0) - p_all k 0| ≤ r_max (eH k)
        rw [add_sub_cancel_left, abs_mul, abs_of_pos (hrsq0 k)]; nlinarith [hsq.1, hrsq_le k, hrsq0 k]
      · change |(p_all k 1 + r_sq k * u 1) - p_all k 1| ≤ r_max (eH k)
        rw [add_sub_cancel_left, abs_mul, abs_of_pos (hrsq0 k)]; nlinarith [hsq.2, hrsq_le k, hrsq0 k]
    have hmemW : f_sh (p_all k + r_sq k • u) ∈ W_env (eH k).1 := hrmax_W (eH k) ⟨_, hsq_mem, rfl⟩
    dsimp only [f_pushed, Function.comp_apply]
    rw [hPtot_in (eH k).1 _ hmemW]
    dsimp only [G_sq, G_hit, r_sq, r_hit, p_all]
    rcases eH k with ⟨a, i | ⟨j₂, i⟩⟩
    · exact (hPst_bCaps a i).2.2.2.1 u hu
    · exact (hPst_tCaps a j₂ i).2.2.2.1 u hu
  obtain ⟨f_core, hfc_cont, _, hfc_bdry, hfc_img, hfc_vert⟩ :=
    v0_parabLens_sq_cut_and_cap_vert_corridor hfpush_cont hrsq0 hSq_int hStrip_pw
      hfpush_nobB_out hfpush_noMB_above G_sq
      (fun k => by
        dsimp only [G_sq, G_hit]
        rcases eH k with ⟨a, i | ⟨j₂, i⟩⟩
        · exact (hPst_bCaps a i).2.2.1
        · exact (hPst_tCaps a j₂ i).2.2.1)
      hG_bdry_all
      (fun k => by
        dsimp only [G_sq, G_hit]
        rcases eH k with ⟨a, i | ⟨j₂, i⟩⟩
        · exact (hPst_bCaps a i).2.2.2.2.2.2
        · exact (hPst_tCaps a j₂ i).2.2.2.2.2.2)
  refine ⟨f_core, hfc_cont, fun q hq => (hfc_bdry q hq).trans (hfpush_bdry q hq), ?_, ?_, hfc_vert⟩
  · rw [Set.disjoint_left]; intro y hy hBad
    rcases hfc_img hy with ⟨q, ⟨hqL, hq_out⟩, rfl⟩ | hU
    · have hnot_b : ∀ a i, q ∉ r2bOpenSq (p_sh ⟨a, Sum.inl i⟩) (r_b a i) := fun a i hmem => by
        let k := eH.symm ⟨a, Sum.inl i⟩
        have hek : eH k = ⟨a, Sum.inl i⟩ := eH.apply_symm_apply _
        refine hq_out (Set.mem_iUnion.mpr ⟨k, ?_⟩)
        have hp : p_all k = p_sh ⟨a, Sum.inl i⟩ := congrArg p_sh hek
        have hr : r_sq k = r_b a i := congrArg r_hit hek
        rwa [hp, hr]
      have hnot_t : ∀ a j₂ i, q ∉ r2bOpenSq (p_sh ⟨a, Sum.inr ⟨j₂, i⟩⟩) (r_t a j₂ i) := fun a j₂ i hmem => by
        let k := eH.symm ⟨a, Sum.inr ⟨j₂, i⟩⟩
        have hek : eH k = ⟨a, Sum.inr ⟨j₂, i⟩⟩ := eH.apply_symm_apply _
        refine hq_out (Set.mem_iUnion.mpr ⟨k, ?_⟩)
        have hp : p_all k = p_sh ⟨a, Sum.inr ⟨j₂, i⟩⟩ := congrArg p_sh hek
        have hr : r_sq k = r_t a j₂ i := congrArg r_hit hek
        rwa [hp, hr]
      dsimp only [f_pushed, Function.comp_apply] at hBad
      by_cases hW : ∃ a : Fin N_GB, f_sh q ∈ W_env a
      · rcases hW with ⟨a, ha⟩
        rw [hPtot_in a _ ha] at hBad
        rcases hBad with hBase | hSt
        · rcases hPst_alt a (f_sh q) with hsame | hcl
          · rw [hsame] at hBase
            exact Set.disjoint_left.mp (hf_avoid.mono_left hfsh_img_sub) ⟨q, hqL, rfl⟩ hBase
          · exact hcl.2.1 (Or.inl hBase)
        · rcases Set.mem_iUnion.mp hSt with ⟨c, hc⟩
          by_cases hca : c = a
          · rw [hca] at hc; exact hPst_clear a q hqL (hnot_b a) (hnot_t a) hc
          · exact Set.disjoint_left.mp (hWenv_pw (Ne.symm hca)) (hPst_in a _ ha) (hWenv_sup c hc)
      · push Not at hW
        rw [hPtot_out _ hW] at hBad
        rcases hBad with hBase | hSt
        · exact Set.disjoint_left.mp (hf_avoid.mono_left hfsh_img_sub) ⟨q, hqL, rfl⟩ hBase
        · rcases Set.mem_iUnion.mp hSt with ⟨c, hc⟩
          exact hW c (hWenv_sup c hc)
    · rcases Set.mem_iUnion.mp hU with ⟨k, hk⟩
      have hdisj_k : Disjoint (G_sq k '' r2bUnitSq) (K_base_init ∪ ⋃ c : Fin N_GB, (st c).toThickened.thickening) := by
        dsimp only [G_sq, G_hit]; rcases eH k with ⟨a, i | ⟨j₂, i⟩⟩
        · exact (hPst_bCaps a i).2.2.2.2.1
        · exact (hPst_tCaps a j₂ i).2.2.2.2.1
      exact Set.disjoint_left.mp hdisj_k hk hBad
  · refine hfc_img.trans (Set.union_subset ?_ (Set.iUnion_subset fun k => ?_))
    · rintro _ ⟨q, ⟨hqL, _⟩, rfl⟩
      dsimp only [f_pushed, Function.comp_apply]
      by_cases hW : ∃ a : Fin N_GB, f_sh q ∈ W_env a
      · rcases hW with ⟨a, ha⟩
        rw [hPtot_in a _ ha]
        exact hWenv_sub a (hPst_in a _ ha)
      · push Not at hW
        rw [hPtot_out _ hW]
        exact hf_shell (hfsh_img_sub ⟨q, hqL, rfl⟩)
    · dsimp only [G_sq, G_hit]; rcases eH k with ⟨a, i | ⟨j₂, i⟩⟩
      · exact (hPst_bCaps a i).2.2.2.2.2.1
      · exact (hPst_tCaps a j₂ i).2.2.2.2.2.1

end MultiStageOnePass

#print axioms r2b_multi_stage_onePass_corridor_clear

end Poincare4DModern.Core
