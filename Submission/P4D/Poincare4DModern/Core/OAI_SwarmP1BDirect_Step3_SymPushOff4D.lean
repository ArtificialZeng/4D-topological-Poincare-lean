import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_SymPushOffPrep4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Module 5A2b: Symmetric Contraction with Multi-Cap Push-Off

Proves **`p1bStep3_symContract_with_pushOff_4d`**:
Given a positive-genus smooth model surface stage `S : SmoothModelSurfaceStage4D b` with `2g`
handle caps `(C_A, C_B)` in an open room `V_room` (disjoint from `K`), and any finite family of
self-transverse external caps `D : ∀ t : Fin m, SmoothCap4D (b_D t)` whose cores and boundaries
avoid `S.toThickened.thickening` (with `V_room` disjoint from `K_D t` and `Set.range (b_D t).map`),
constructs:
1. A symmetrically contracted cap `Δ : SmoothCap4D b` inside `V_room ∪ Set.range b.map`
   (agreeing with `S.baseMap` on a collar near `S¹`), and
2. Updated globally self-transverse caps `D' : ∀ t : Fin m, SmoothCap4D (b_D t)` such that:
   - Each `D' t` is **full-framing disjoint** from `Set.range Δ.disc.framing`,
   - `Set.range (D' t).disc.framing ⊆ Set.range (D t).disc.framing ∪ (V_room \ Set.range Δ.disc.framing)`,
   - `(D' t).openInt ⊆ (D t).openInt ∪ (V_room \ Set.range Δ.disc.framing)`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

section MainSymContractPushOff

/-- Shrink `S.torusOpenDom` to an open `W_big ⊆ S.torusOpenDom` containing `modelPuncturedTorus4D`. -/
abbrev p1bStep3_shrinkTorusDom
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (W_big : Fin S.toThickened.genus → Set Euc4)
    (hW_open : ∀ j, IsOpen (W_big j))
    (hW_tor : ∀ j, modelPuncturedTorus4D ⊆ W_big j)
    (hW_sub : ∀ j, W_big j ⊆ S.torusOpenDom j) :
    SmoothModelSurfaceStage4D b :=
  { S with
    torusOpenDom := W_big
    isOpen_torusOpenDom := hW_open
    contMDiffOn_torusMap := fun j => (S.contMDiffOn_torusMap j).mono (hW_sub j)
    bij_fderiv_torusMap := fun j x hx => S.bij_fderiv_torusMap j x (hW_sub j hx)
    torus_subset_dom := hW_tor }

/-- Compact per-hit boxes, flat fibers, annuli, and far-core sets attached to `P`. -/
private def p1bStep3_Kbox {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {S : SmoothModelSurfaceStage4D b} {V_room : Set M}
    {m : ℕ} {K_D : Fin m → Set M} {b_D : ∀ t : Fin m, FramedDiskBoundary M (K_D t)}
    {D : ∀ t : Fin m, SmoothCap4D (b_D t)} (P : P1BStep3SymPushOffPrep S V_room D)
    (t : Fin m) (i : Fin (P.m_hits t)) : Set M :=
  (P.C2 (P.a_h t i)).disc.extMap '' (euc2ProdToEuc4 ''
    (Metric.closedBall (P.uC_h t i : Euc2) (P.δ_u t i) ×ˢ Metric.closedBall (0 : Euc2) (P.δ_w t i)))

private def p1bStep3_Kfib {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {S : SmoothModelSurfaceStage4D b} {V_room : Set M}
    {m : ℕ} {K_D : Fin m → Set M} {b_D : ∀ t : Fin m, FramedDiskBoundary M (K_D t)}
    {D : ∀ t : Fin m, SmoothCap4D (b_D t)} (P : P1BStep3SymPushOffPrep S V_room D)
    (t : Fin m) (i : Fin (P.m_hits t)) : Set M :=
  (P.C2 (P.a_h t i)).disc.extMap '' (euc2ProdToEuc4 ''
    ({(P.uC_h t i : Euc2)} ×ˢ Metric.closedBall (0 : Euc2) (P.δ_w' t i / 2)))

private def p1bStep3_Kann {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {S : SmoothModelSurfaceStage4D b} {V_room : Set M}
    {m : ℕ} {K_D : Fin m → Set M} {b_D : ∀ t : Fin m, FramedDiskBoundary M (K_D t)}
    {D : ∀ t : Fin m, SmoothCap4D (b_D t)} (P : P1BStep3SymPushOffPrep S V_room D)
    (t : Fin m) (i : Fin (P.m_hits t)) : Set M :=
  P.Ψ_str t i '' ((D t).disc.core ''
    {x : ClosedD2 | P.r_flat' t i ≤ ‖(x : Euc2) - (P.uD_h t i : Euc2)‖ ∧
      ‖(x : Euc2) - (P.uD_h t i : Euc2)‖ ≤ P.r₀ t i / 2})

private def p1bStep3_KDfar {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {S : SmoothModelSurfaceStage4D b} {V_room : Set M}
    {m : ℕ} {K_D : Fin m → Set M} {b_D : ∀ t : Fin m, FramedDiskBoundary M (K_D t)}
    {D : ∀ t : Fin m, SmoothCap4D (b_D t)} (P : P1BStep3SymPushOffPrep S V_room D)
    (t : Fin m) : Set M :=
  (D t).disc.core '' (⋂ i : Fin (P.m_hits t), {x : ClosedD2 | P.r₀ t i / 4 ≤ ‖(x : Euc2) - (P.uD_h t i : Euc2)‖})

/-- Packaged Step-5 thinning data keeping `r_thin, ρ_thin` opaque to Step 6–8 elaborators! -/
private structure P1BStep3ThinData
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {S : SmoothModelSurfaceStage4D b} {V_room : Set M}
    {m : ℕ} {K_D : Fin m → Set M} {b_D : ∀ t : Fin m, FramedDiskBoundary M (K_D t)}
    {D : ∀ t : Fin m, SmoothCap4D (b_D t)} (P : P1BStep3SymPushOffPrep S V_room D) where
  r_thin : ℝ
  ρ_thin : ℝ
  hr_ge34 : (3 / 4 : ℝ) ≤ r_thin
  hr_0 : 0 < r_thin
  hr_1 : r_thin < 1
  hr_δ : ∀ a : Fin S.toThickened.genus × Bool, 1 - P.δ a / 4 ≤ r_thin
  hρ_0 : 0 < ρ_thin
  hρ_1 : ρ_thin ≤ 1
  hρ_δw : ∀ t i, ρ_thin ≤ P.δ_w' t i / 4
  V_tube : ∀ t, Fin (P.m_hits t) → Set M
  U_out_tube : ∀ t, Fin (P.m_hits t) → Set M
  hVtube_open : ∀ t i, IsOpen (V_tube t i)
  hUout_open : ∀ t i, IsOpen (U_out_tube t i)
  hVtube_V : ∀ t i, V_tube t i ⊆ V_room
  hVtube_disj : ∀ t i, Disjoint (V_tube t i) (U_out_tube t i)
  hUout_sub : ∀ t i,
    (D t).disc.core '' {x : ClosedD2 | P.r₀ t i / 4 ≤ ‖(x : Euc2) - (P.uD_h t i : Euc2)‖} ⊆ U_out_tube t i
  U_arc : ∀ t, Fin (P.m_hits t) → Set Euc2
  W_tube : ∀ t, Fin (P.m_hits t) → Set Euc4
  inv_tube : ∀ t, Fin (P.m_hits t) → M → Euc4
  hUarc_open : ∀ t i, IsOpen (U_arc t i)
  hγfull_Uarc : ∀ t i, P.γ_full t i '' Set.Icc (0 : ℝ) 1 ⊆ U_arc t i
  hWt_open : ∀ t i, IsOpen (W_tube t i)
  hFWt_open : ∀ t i, IsOpen (((P.C2 (P.a_h t i)).thinNormal hρ_0 hρ_1 hr_0 hr_1).disc.extMap '' W_tube t i)
  hinvt_cd : ∀ t i, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (inv_tube t i)
    (((P.C2 (P.a_h t i)).thinNormal hρ_0 hρ_1 hr_0 hr_1).disc.extMap '' W_tube t i)
  hleft_t : ∀ t i, ∀ z ∈ W_tube t i,
    inv_tube t i (((P.C2 (P.a_h t i)).thinNormal hρ_0 hρ_1 hr_0 hr_1).disc.extMap z) = z
  hright_t : ∀ t i, ∀ y ∈ ((P.C2 (P.a_h t i)).thinNormal hρ_0 hρ_1 hr_0 hr_1).disc.extMap '' W_tube t i,
    ((P.C2 (P.a_h t i)).thinNormal hρ_0 hρ_1 hr_0 hr_1).disc.extMap (inv_tube t i y) = y
  hUarc_W : ∀ t i, ∀ u ∈ U_arc t i, ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 → euc2ProdToEuc4 (u, w) ∈ W_tube t i
  hUarc_noself : ∀ t i, ∀ z ∈ W_tube t i, (euc4ToEuc2Prod z).1 ∈ U_arc t i →
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → ∀ p : StandardHandle,
    ((P.C2 (P.a_h t i)).thinNormal hρ_0 hρ_1 hr_0 hr_1).disc.extMap z =
      ((P.C2 (P.a_h t i)).thinNormal hρ_0 hρ_1 hr_0 hr_1).disc.framing p → handleToEuc4 p = z
  hTube_in_V : ∀ t i, ∀ u ∈ U_arc t i, ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 →
    ((P.C2 (P.a_h t i)).thinNormal hρ_0 hρ_1 hr_0 hr_1).disc.extMap (euc2ProdToEuc4 (u, w)) ∈ V_tube t i
  hTube_disj_other : ∀ t i (b' : Fin S.toThickened.genus × Bool), b' ≠ P.a_h t i →
    ∀ u ∈ U_arc t i, ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 →
      ((P.C2 (P.a_h t i)).thinNormal hρ_0 hρ_1 hr_0 hr_1).disc.extMap (euc2ProdToEuc4 (u, w)) ∉
        Set.range ((P.C2 b').thinNormal hρ_0 hρ_1 hr_0 hr_1).disc.framing
  hC_off_ann : ∀ (b' : Fin S.toThickened.genus × Bool) t i,
    Set.range ((P.C2 b').thinNormal hρ_0 hρ_1 hr_0 hr_1).disc.framing ⊆ (p1bStep3_Kann P t i)ᶜ
  hC_off_fib : ∀ t i (b' : Fin S.toThickened.genus × Bool), b' ≠ P.a_h t i →
    Set.range ((P.C2 b').thinNormal hρ_0 hρ_1 hr_0 hr_1).disc.framing ⊆ (p1bStep3_Kfib P t i)ᶜ
  hC_self_off_fib : ∀ t i (p : StandardHandle), P.δ_u t i ≤ ‖(p.1 : Euc2) - (P.uC_h t i : Euc2)‖ →
    ((P.C2 (P.a_h t i)).thinNormal hρ_0 hρ_1 hr_0 hr_1).disc.framing p ∉ p1bStep3_Kfib P t i
  hC_off_Dfar : ∀ (b' : Fin S.toThickened.genus × Bool) t,
    Set.range ((P.C2 b').thinNormal hρ_0 hρ_1 hr_0 hr_1).disc.framing ⊆ (p1bStep3_KDfar P t)ᶜ

private lemma p1bStep3_Kann_disj
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {S : SmoothModelSurfaceStage4D b} {V_room : Set M}
    {m : ℕ} {K_D : Fin m → Set M} {b_D : ∀ t : Fin m, FramedDiskBoundary M (K_D t)}
    {D : ∀ t : Fin m, SmoothCap4D (b_D t)} (P : P1BStep3SymPushOffPrep S V_room D)
    (hD_disj_S : ∀ t, Disjoint (Set.range (D t).disc.core ∪ Set.range (b_D t).map) S.toThickened.thickening)
    (t : Fin m) (i : Fin (P.m_hits t)) :
    Disjoint (p1bStep3_Kann P t i)
      (S.toThickened.thickening ∪ ⋃ b' : Fin S.toThickened.genus × Bool,
        (Set.range (P.C2 b').disc.core ∪
          Set.range (if b'.2 then S.toThickened.basisB b'.1 else S.toThickened.basisA b'.1).map)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨x, ⟨hx_lo, hx_hi⟩, rfl⟩, rfl⟩ hbad
  rcases hbad with hS | hC
  · have hEq : (D t).disc.core x = P.Ψ_str t i ((D t).disc.core x) :=
      (P.Ψ_str t i).toHomeomorph.injective (by rw [P.hΨ_fix_S t i _ hS])
    exact Set.disjoint_left.mp (hD_disj_S t) (Or.inl ⟨x, rfl⟩) (hEq.symm ▸ hS)
  · rcases mem_iUnion.mp hC with ⟨b', ⟨z, hz⟩ | hbd⟩
    · have hEq : (D t).disc.core x = (P.C2 b').disc.core z :=
        (P.Ψ_str t i).toHomeomorph.injective (by rw [P.hΨ_fix_C2 t i b' z]; exact hz.symm)
      obtain ⟨j, hxj⟩ := P.hhit_complete t x b' z hEq
      by_cases hji : j = i
      · subst hji; rw [hxj, sub_self, norm_zero] at hx_lo; linarith only [hx_lo, P.hrflat'0 t j]
      · have hsep := P.hr0_sep t hji
        dsimp only at hsep; rw [hxj] at hsep; linarith only [hsep, hx_hi, P.hr0_pos t i, P.hr0_pos t j]
    · have hS : P.Ψ_str t i ((D t).disc.core x) ∈ S.toThickened.thickening :=
        ((p1bStep3_torusBasis_subset_thickening_sdiff_bdy S b'.1 b'.2).trans sdiff_subset) hbd
      have hEq : (D t).disc.core x = P.Ψ_str t i ((D t).disc.core x) :=
        (P.Ψ_str t i).toHomeomorph.injective (by rw [P.hΨ_fix_S t i _ hS])
      exact Set.disjoint_left.mp (hD_disj_S t) (Or.inl ⟨x, rfl⟩) (hEq.symm ▸ hS)

set_option maxHeartbeats 1200000 in
/-- Step 5: Constructs `P1BStep3ThinData P` cleanly as an isolated lemma. -/
private lemma p1bStep3_symPushOff_get_thin
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b)
    (V_room : Set M) (hV_open : IsOpen V_room)
    (hV_S : S.toThickened.thickening \ Set.range b.map ⊆ V_room)
    {m : ℕ} {K_D : Fin m → Set M} {b_D : ∀ t : Fin m, FramedDiskBoundary M (K_D t)}
    (D : ∀ t : Fin m, SmoothCap4D (b_D t))
    (hD_disj_S : ∀ t, Disjoint (Set.range (D t).disc.core ∪ Set.range (b_D t).map) S.toThickened.thickening)
    (P : P1BStep3SymPushOffPrep S V_room D) :
    Nonempty (P1BStep3ThinData P) := by
  classical
  let g := S.toThickened.genus
  let Idx := Fin g × Bool
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  let b_idx (a : Idx) : FramedDiskBoundary M K :=
    if a.2 then S.toThickened.basisB a.1 else S.toThickened.basisA a.1
  have hbidx_sub_th : ∀ a : Idx, Set.range (b_idx a).map ⊆ S.toThickened.thickening := fun a =>
    (p1bStep3_torusBasis_subset_thickening_sdiff_bdy S a.1 a.2).trans sdiff_subset
  have hbidx_sub_V : ∀ a : Idx, Set.range (b_idx a).map ⊆ V_room := fun a =>
    (p1bStep3_torusBasis_subset_thickening_sdiff_bdy S a.1 a.2).trans hV_S
  have hKfib_cpt : ∀ t i, IsCompact (p1bStep3_Kfib P t i) := fun t i =>
    ((isCompact_singleton.prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous).image
      (P.C2 (P.a_h t i)).disc.contMDiff_extMap.continuous
  have hKann_cpt : ∀ t i, IsCompact (p1bStep3_Kann P t i) := fun t i =>
    (((isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).inter
      (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const)).isCompact.image
      (D t).disc.core.continuous).image (P.Ψ_str t i).toHomeomorph.continuous
  have hKDfar_cpt : ∀ t : Fin m, IsCompact (p1bStep3_KDfar P t) := fun t =>
    (isClosed_iInter fun i =>
      isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).isCompact.image
      (D t).disc.core.continuous
  let HitAll := Σ t : Fin m, Fin (P.m_hits t)
  have hVtube_ex : ∀ h : HitAll, ∃ V_tube U_out : Set M,
      IsOpen V_tube ∧ IsOpen U_out ∧ V_tube ⊆ V_room ∧ Disjoint V_tube U_out ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, (P.C2 (P.a_h h.1 h.2)).disc.extMap (euc2ProdToEuc4 (P.γ_full h.1 h.2 τ, 0)) ∈ V_tube) ∧
      (∀ w : Euc2, ‖w‖ ≤ 1 → (P.C2 (P.a_h h.1 h.2)).disc.extMap (euc2ProdToEuc4 (P.γ_full h.1 h.2 1, w)) ∈ V_tube) ∧
      (D h.1).disc.core '' {x : ClosedD2 | P.r₀ h.1 h.2 / 4 ≤ ‖(x : Euc2) - (P.uD_h h.1 h.2 : Euc2)‖} ⊆ U_out := by
    rintro ⟨t, i⟩
    let a := P.a_h t i
    let K_arc : Set M := (P.C2 a).disc.extMap '' (euc2ProdToEuc4 ''
      (((P.γ_full t i '' Set.Icc (0 : ℝ) 1) ×ˢ {(0 : Euc2)}) ∪ ({P.γ_full t i 1} ×ˢ ClosedD2)))
    have hKarc_cpt : IsCompact K_arc :=
      (((isCompact_Icc.image (P.hγfull_props t i).1.continuous).prod isCompact_singleton).union
        (isCompact_singleton.prod (isCompact_closedBall _ _))).image euc2ProdToEuc4CLM.continuous
        |>.image (P.C2 a).disc.contMDiff_extMap.continuous
    let K_Dout : Set M := (D t).disc.core '' {x : ClosedD2 | P.r₀ t i / 4 ≤ ‖(x : Euc2) - (P.uD_h t i : Euc2)‖}
    have hKDout_cpt : IsCompact K_Dout :=
      (isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).isCompact.image
        (D t).disc.core.continuous
    have hdisj : Disjoint K_arc K_Dout := by
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨⟨u, w⟩, h1, rfl⟩, rfl⟩ ⟨v, hv, hvEq⟩
      rcases h1 with ⟨⟨τ, hτ, rfl⟩, rfl⟩ | ⟨rfl, hw⟩
      · exact P.hγfull_no_Dout t i τ hτ v hv hvEq.symm
      · let p : attachingRegion :=
          ⟨(⟨P.γ_full t i 1, mem_closedBall_zero_iff.mpr (P.hγfull_props t i).2.2.2.1.le⟩, ⟨w, hw⟩),
            mem_sphere_zero_iff_norm.mpr (P.hγfull_props t i).2.2.2.1⟩
        have hb : (P.C2 a).disc.extMap (euc2ProdToEuc4 (P.γ_full t i 1, w)) = (b_idx a).map p :=
          ((P.C2 a).disc.extMap_eq p.1).trans ((P.C2 a).disc.agrees_boundary p)
        have hmemS : (D t).disc.core v ∈ S.toThickened.thickening := by
          rw [hvEq, hb]; exact hbidx_sub_th a ⟨p, rfl⟩
        exact Set.disjoint_left.mp (hD_disj_S t) (Or.inl ⟨v, rfl⟩) hmemS
    obtain ⟨U1, U2, hU1, hU2, hK1, hK2, hUdisj⟩ := p1bStep3_disjoint_open_nhds_of_compact hKarc_cpt hKDout_cpt hdisj
    refine ⟨U1 ∩ V_room, U2, hU1.inter hV_open, hU2, inter_subset_right, hUdisj.mono_left inter_subset_left,
      ?_, ?_, hK2⟩
    · intro τ hτ
      refine ⟨hK1 ⟨_, ⟨(P.γ_full t i τ, 0), Or.inl ⟨⟨τ, hτ, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      rcases eq_or_lt_of_le hτ.2 with rfl | hlt
      · let p : attachingRegion :=
          ⟨(⟨P.γ_full t i 1, mem_closedBall_zero_iff.mpr (P.hγfull_props t i).2.2.2.1.le⟩,
            ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr (P.hγfull_props t i).2.2.2.1⟩
        have hb : (P.C2 a).disc.extMap (euc2ProdToEuc4 (P.γ_full t i 1, 0)) = (b_idx a).map p :=
          ((P.C2 a).disc.extMap_eq p.1).trans ((P.C2 a).disc.agrees_boundary p)
        rw [hb]; exact hbidx_sub_V a ⟨p, rfl⟩
      · let p : StandardHandle := (⟨P.γ_full t i τ, P.hγfull_sub_D2 t i τ hτ⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hp : (P.C2 a).disc.extMap (euc2ProdToEuc4 (P.γ_full t i τ, 0)) = (P.C2 a).disc.framing p :=
          (P.C2 a).disc.extMap_eq p
        rw [hp]; exact P.hC2_V a ⟨p, mem_ball_zero_iff.mpr ((P.hγfull_props t i).2.1 τ ⟨hτ.1, hlt⟩), rfl⟩
    · intro w hw
      refine ⟨hK1 ⟨_, ⟨(P.γ_full t i 1, w), Or.inr ⟨rfl, mem_closedBall_zero_iff.mpr hw⟩, rfl⟩, rfl⟩, ?_⟩
      let p : attachingRegion :=
        ⟨(⟨P.γ_full t i 1, mem_closedBall_zero_iff.mpr (P.hγfull_props t i).2.2.2.1.le⟩,
          ⟨w, mem_closedBall_zero_iff.mpr hw⟩), mem_sphere_zero_iff_norm.mpr (P.hγfull_props t i).2.2.2.1⟩
      have hb : (P.C2 a).disc.extMap (euc2ProdToEuc4 (P.γ_full t i 1, w)) = (b_idx a).map p :=
        ((P.C2 a).disc.extMap_eq p.1).trans ((P.C2 a).disc.agrees_boundary p)
      rw [hb]; exact hbidx_sub_V a ⟨p, rfl⟩
  choose V_tube U_out_tube hVtube_open hUout_open hVtube_V hVtube_disj hVtube_core hVtube_bdy hUout_sub using hVtube_ex
  have hT_A : ∀ h : HitAll, ∃ (r_m ρ_m : ℝ) (U_a : Set Euc2),
      0 < r_m ∧ r_m < 1 ∧ 0 < ρ_m ∧ ρ_m ≤ 1 ∧ IsOpen U_a ∧ P.γ_full h.1 h.2 '' Set.Icc (0 : ℝ) 1 ⊆ U_a ∧
      ∀ (r_th ρ_th : ℝ) (hr0 : 0 < r_th) (_ : r_m ≤ r_th) (hr1 : r_th < 1)
        (hρ0 : 0 < ρ_th) (_ : ρ_th ≤ ρ_m) (hρ1 : ρ_th ≤ 1),
        let C' := (P.C2 (P.a_h h.1 h.2)).thinNormal hρ0 hρ1 hr0 hr1
        ∃ (W_t : Set Euc4) (inv_t : M → Euc4),
          IsOpen W_t ∧ IsOpen (C'.disc.extMap '' W_t) ∧
          ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C'.disc.extMap W_t ∧
          ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_t (C'.disc.extMap '' W_t) ∧
          (∀ z ∈ W_t, inv_t (C'.disc.extMap z) = z) ∧
          (∀ y ∈ C'.disc.extMap '' W_t, C'.disc.extMap (inv_t y) = y) ∧
          (∀ u ∈ U_a, ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 → euc2ProdToEuc4 (u, w) ∈ W_t) ∧
          (∀ z ∈ W_t, (euc4ToEuc2Prod z).1 ∈ U_a → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
            ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → ∀ p : StandardHandle,
            C'.disc.extMap z = C'.disc.framing p → handleToEuc4 p = z) := fun h =>
    exists_cap_arc_tube_emb (P.C2 (P.a_h h.1 h.2)) (P.hγfull_props h.1 h.2).1
      (P.hγfull_props h.1 h.2).2.1 (P.hγfull_props h.1 h.2).2.2.2.1 (P.hγfull_no_self h.1 h.2)
  choose rA ρA UA hrA0 hrA1 hρA0 hρA1 hUA_open hUA_sub hTube_emb using hT_A
  have hT_B : ∀ h : HitAll, ∃ (r_m ρ_m : ℝ) (U_b : Set Euc2),
      0 < r_m ∧ r_m < 1 ∧ 0 < ρ_m ∧ ρ_m ≤ 1 ∧ IsOpen U_b ∧ P.γ_full h.1 h.2 '' Set.Icc (0 : ℝ) 1 ⊆ U_b ∧
      ∀ (r_th ρ_th : ℝ) (hr0 : 0 < r_th) (_ : r_m ≤ r_th) (hr1 : r_th < 1)
        (hρ0 : 0 < ρ_th) (_ : ρ_th ≤ ρ_m) (hρ1 : ρ_th ≤ 1),
        ∀ u ∈ U_b, ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 →
          ((P.C2 (P.a_h h.1 h.2)).thinNormal hρ0 hρ1 hr0 hr1).disc.extMap (euc2ProdToEuc4 (u, w)) ∈ V_tube h := fun h =>
    v2Asm_thinNormal_into_open_along_arc (P.C2 (P.a_h h.1 h.2)) (P.hγfull_props h.1 h.2).1
      (P.hγfull_props h.1 h.2).2.1 (hVtube_open h) (hVtube_core h) (hVtube_bdy h)
  choose rB ρB UB hrB0 hrB1 hρB0 hρB1 hUB_open hUB_sub hTube_in_V using hT_B
  let HitOther := Σ h : HitAll, {b' : Idx // b' ≠ P.a_h h.1 h.2}
  have hT_C : ∀ q : HitOther, ∃ (r_m ρ_m : ℝ) (U_c : Set Euc2),
      0 < r_m ∧ r_m < 1 ∧ 0 < ρ_m ∧ ρ_m ≤ 1 ∧ IsOpen U_c ∧ P.γ_full q.1.1 q.1.2 '' Set.Icc (0 : ℝ) 1 ⊆ U_c ∧
      ∀ (r_th ρ_th : ℝ) (hr0 : 0 < r_th) (_ : r_m ≤ r_th) (hr1 : r_th < 1)
        (hρ0 : 0 < ρ_th) (_ : ρ_th ≤ ρ_m) (hρ1 : ρ_th ≤ 1),
        ∀ u ∈ U_c, ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 →
          ((P.C2 (P.a_h q.1.1 q.1.2)).thinNormal hρ0 hρ1 hr0 hr1).disc.extMap (euc2ProdToEuc4 (u, w)) ∉
            Set.range ((P.C2 q.2.1).thinNormal hρ0 hρ1 hr0 hr1).disc.framing := by
    rintro ⟨⟨t, i⟩, ⟨b', hb'⟩⟩
    let a := P.a_h t i
    have hγ1_norm := (P.hγfull_props t i).2.2.2.1
    refine exists_thinNormal_disjoint_of_core_and_bdy_disjoint (P.C2 a) (P.C2 b')
      (P.hγfull_props t i).1 (P.hγfull_props t i).2.1 hγ1_norm
      (P.hγfull_no_other_core t i b' hb') ?_ ?_ ?_
    · intro τ hτ p hEq
      rcases eq_or_lt_of_le hτ.2 with rfl | hlt
      · let pa : attachingRegion :=
          ⟨(⟨P.γ_full t i 1, mem_closedBall_zero_iff.mpr hγ1_norm.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
            mem_sphere_zero_iff_norm.mpr hγ1_norm⟩
        have hba : (P.C2 a).disc.extMap (euc2ProdToEuc4 (P.γ_full t i 1, 0)) = (b_idx a).map pa :=
          ((P.C2 a).disc.extMap_eq pa.1).trans ((P.C2 a).disc.agrees_boundary pa)
        exact Set.disjoint_left.mp (p1bStep3_torusBasis_pw_disjoint S hb'.symm) ⟨pa, rfl⟩ ⟨p, hEq.symm.trans hba⟩
      · let pa : StandardHandle := (⟨P.γ_full t i τ, P.hγfull_sub_D2 t i τ hτ⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hpa : (P.C2 a).disc.extMap (euc2ProdToEuc4 (P.γ_full t i τ, 0)) = (P.C2 a).disc.framing pa :=
          (P.C2 a).disc.extMap_eq pa
        exact Set.disjoint_left.mp (P.hC2_disj a)
          ⟨pa, mem_ball_zero_iff.mpr ((P.hγfull_props t i).2.1 τ ⟨hτ.1, hlt⟩), hpa.symm.trans hEq⟩
          (hbidx_sub_th b' ⟨p, rfl⟩)
    · intro w hw y hy hEq
      let pa : attachingRegion :=
        ⟨(⟨P.γ_full t i 1, mem_closedBall_zero_iff.mpr hγ1_norm.le⟩, ⟨w, hw⟩),
          mem_sphere_zero_iff_norm.mpr hγ1_norm⟩
      have hba : (P.C2 a).disc.extMap (euc2ProdToEuc4 (P.γ_full t i 1, w)) = (b_idx a).map pa :=
        ((P.C2 a).disc.extMap_eq pa.1).trans ((P.C2 a).disc.agrees_boundary pa)
      by_cases hy1 : ‖y‖ < 1
      · let py : StandardHandle := (⟨y, hy⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hpy : (P.C2 b').disc.extMap (euc2ProdToEuc4 (y, 0)) = (P.C2 b').disc.framing py :=
          (P.C2 b').disc.extMap_eq py
        exact Set.disjoint_left.mp (P.hC2_disj b')
          ⟨py, mem_ball_zero_iff.mpr hy1, hpy.symm.trans (hEq.symm.trans hba)⟩ (hbidx_sub_th a ⟨pa, rfl⟩)
      · have hyn : ‖y‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hy) (not_lt.mp hy1)
        let py : attachingRegion := ⟨(⟨y, hy⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hyn⟩
        have hbb : (P.C2 b').disc.extMap (euc2ProdToEuc4 (y, 0)) = (b_idx b').map py :=
          ((P.C2 b').disc.extMap_eq py.1).trans ((P.C2 b').disc.agrees_boundary py)
        exact Set.disjoint_left.mp (p1bStep3_torusBasis_pw_disjoint S hb'.symm)
          ⟨pa, rfl⟩ ⟨py, hbb.symm.trans (hEq.symm.trans hba)⟩
    · intro w hw p hEq
      let pa : attachingRegion :=
        ⟨(⟨P.γ_full t i 1, mem_closedBall_zero_iff.mpr hγ1_norm.le⟩, ⟨w, hw⟩),
          mem_sphere_zero_iff_norm.mpr hγ1_norm⟩
      have hba : (P.C2 a).disc.extMap (euc2ProdToEuc4 (P.γ_full t i 1, w)) = (b_idx a).map pa :=
        ((P.C2 a).disc.extMap_eq pa.1).trans ((P.C2 a).disc.agrees_boundary pa)
      exact Set.disjoint_left.mp (p1bStep3_torusBasis_pw_disjoint S hb'.symm) ⟨pa, rfl⟩ ⟨p, hEq.symm.trans hba⟩
  choose rC ρC UC hrC0 hrC1 hρC0 hρC1 hUC_open hUC_sub hTube_disj_other using hT_C
  have hT_D_ann : ∀ p : Idx × HitAll, ∃ (r_m ρ_m : ℝ),
      0 < r_m ∧ r_m < 1 ∧ 0 < ρ_m ∧ ρ_m ≤ 1 ∧
      ∀ (r_th ρ_th : ℝ) (hr0 : 0 < r_th) (_ : r_m ≤ r_th) (hr1 : r_th < 1)
        (hρ0 : 0 < ρ_th) (_ : ρ_th ≤ ρ_m) (hρ1 : ρ_th ≤ 1),
        Set.range ((P.C2 p.1).thinNormal hρ0 hρ1 hr0 hr1).disc.framing ⊆ (p1bStep3_Kann P p.2.1 p.2.2)ᶜ := fun ⟨b', t, i⟩ =>
    v2Asm_thinNormal_range_into_open (P.C2 b') (hKann_cpt t i).isClosed.isOpen_compl
      (Set.subset_compl_iff_disjoint_left.mpr ((p1bStep3_Kann_disj P hD_disj_S t i).mono_right
        ((subset_iUnion (fun q : Idx => Set.range (P.C2 q).disc.core ∪ Set.range (b_idx q).map) b').trans
          subset_union_right)))
  choose rDa ρDa hrDa0 hrDa1 hρDa0 hρDa1 hC_off_ann using hT_D_ann
  have hT_D_fib : ∀ q : HitOther, ∃ (r_m ρ_m : ℝ),
      0 < r_m ∧ r_m < 1 ∧ 0 < ρ_m ∧ ρ_m ≤ 1 ∧
      ∀ (r_th ρ_th : ℝ) (hr0 : 0 < r_th) (_ : r_m ≤ r_th) (hr1 : r_th < 1)
        (hρ0 : 0 < ρ_th) (_ : ρ_th ≤ ρ_m) (hρ1 : ρ_th ≤ 1),
        Set.range ((P.C2 q.2.1).thinNormal hρ0 hρ1 hr0 hr1).disc.framing ⊆ (p1bStep3_Kfib P q.1.1 q.1.2)ᶜ := by
    rintro ⟨⟨t, i⟩, ⟨b', hb'⟩⟩
    exact v2Asm_thinNormal_range_into_open (P.C2 b') (hKfib_cpt t i).isClosed.isOpen_compl
      (Set.subset_compl_iff_disjoint_left.mpr ((P.hfib_disj t i).mono_right
        (((subset_iUnion (fun q : {q : Idx // q ≠ P.a_h t i} =>
            Set.range (P.C2 q.1).disc.core ∪ Set.range (b_idx q.1).map) ⟨b', hb'⟩).trans
          subset_union_right).trans (subset_union_left.trans subset_union_left))))
  choose rDf ρDf hrDf0 hrDf1 hρDf0 hρDf1 hC_off_fib using hT_D_fib
  have hT_E : ∀ h : HitAll, ∃ (r_m ρ_m : ℝ),
      0 < r_m ∧ r_m < 1 ∧ 0 < ρ_m ∧ ρ_m ≤ 1 ∧
      ∀ (r_th ρ_th : ℝ) (hr0 : 0 < r_th) (_ : r_m ≤ r_th) (hr1 : r_th < 1)
        (hρ0 : 0 < ρ_th) (_ : ρ_th ≤ ρ_m) (hρ1 : ρ_th ≤ 1),
        ∀ p : StandardHandle, P.δ_u h.1 h.2 ≤ ‖(p.1 : Euc2) - (P.uC_h h.1 h.2 : Euc2)‖ →
          ((P.C2 (P.a_h h.1 h.2)).thinNormal hρ0 hρ1 hr0 hr1).disc.framing p ∉ p1bStep3_Kfib P h.1 h.2 := fun ⟨t, i⟩ => by
    let a := P.a_h t i
    let K_u : Set Euc2 := ClosedD2 \ Metric.ball (P.uC_h t i : Euc2) (P.δ_u t i)
    have hKu_cpt : IsCompact K_u := (isCompact_closedBall _ _).diff Metric.isOpen_ball
    obtain ⟨r_m, ρ_m, h1, h2, h3, h4, h5⟩ :=
      v2Asm_thinNormal_subset_into_open (P.C2 a) hKu_cpt sdiff_subset (hKfib_cpt t i).isClosed.isOpen_compl
        (fun u hu => by
          have hge : P.δ_u t i ≤ ‖u - (P.uC_h t i : Euc2)‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hu.2
          let x : ClosedD2 := ⟨u, hu.1⟩
          have hx : (P.C2 a).disc.extMap (euc2ProdToEuc4 (u, 0)) = (P.C2 a).disc.core x :=
            (P.C2 a).disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
          rw [hx]; exact Set.disjoint_right.mp (P.hfib_disj t i) (Or.inr ⟨x, hge, rfl⟩))
        (fun p _ => Set.disjoint_right.mp (P.hfib_disj t i) (Or.inl (Or.inr ⟨p, rfl⟩)))
    exact ⟨r_m, ρ_m, h1, h2, h3, h4, fun r_th ρ_th hr0 hr_ge hr1 hρ0 hρ_le hρ1 p hp =>
      h5 r_th ρ_th hr0 hr_ge hr1 hρ0 hρ_le hρ1 p ⟨p.1.2, by simpa [Metric.mem_ball, dist_eq_norm] using hp⟩⟩
  choose rE ρE hrE0 hrE1 hρE0 hρE1 hC_self_off_fib using hT_E
  have hT_F : ∀ p : Idx × Fin m, ∃ (r_m ρ_m : ℝ),
      0 < r_m ∧ r_m < 1 ∧ 0 < ρ_m ∧ ρ_m ≤ 1 ∧
      ∀ (r_th ρ_th : ℝ) (hr0 : 0 < r_th) (_ : r_m ≤ r_th) (hr1 : r_th < 1)
        (hρ0 : 0 < ρ_th) (_ : ρ_th ≤ ρ_m) (hρ1 : ρ_th ≤ 1),
        Set.range ((P.C2 p.1).thinNormal hρ0 hρ1 hr0 hr1).disc.framing ⊆ (p1bStep3_KDfar P p.2)ᶜ := fun ⟨b', t⟩ =>
    v2Asm_thinNormal_range_into_open (P.C2 b') (hKDfar_cpt t).isClosed.isOpen_compl (by
      rintro _ (⟨z, rfl⟩ | hbd) ⟨x, hx, hxEq⟩
      · obtain ⟨i, hxi⟩ := P.hhit_complete t x b' z hxEq
        have hi : P.r₀ t i / 4 ≤ ‖(x : Euc2) - (P.uD_h t i : Euc2)‖ := mem_iInter.mp hx i
        rw [hxi, sub_self, norm_zero] at hi; linarith only [hi, P.hr0_pos t i]
      · exact Set.disjoint_left.mp (hD_disj_S t) (Or.inl ⟨x, hxEq⟩) (hbidx_sub_th b' hbd))
  choose rF ρF hrF0 hrF1 hρF0 hρF1 hC_off_Dfar using hT_F
  obtain ⟨rA_u, hrAu_b, hrAu_1, hrAu_le⟩ := p1bStep3_exists_r_in_Ico rA hrA1 (base := 3 / 4) (by norm_num)
  obtain ⟨rB_u, hrBu_b, hrBu_1, hrBu_le⟩ := p1bStep3_exists_r_in_Ico rB hrB1 (base := rA_u) hrAu_1
  obtain ⟨rC_u, hrCu_b, hrCu_1, hrCu_le⟩ := p1bStep3_exists_r_in_Ico rC hrC1 (base := rB_u) hrBu_1
  obtain ⟨rDa_u, hrDau_b, hrDau_1, hrDau_le⟩ := p1bStep3_exists_r_in_Ico rDa hrDa1 (base := rC_u) hrCu_1
  obtain ⟨rDf_u, hrDfu_b, hrDfu_1, hrDfu_le⟩ := p1bStep3_exists_r_in_Ico rDf hrDf1 (base := rDa_u) hrDau_1
  obtain ⟨rE_u, hrEu_b, hrEu_1, hrEu_le⟩ := p1bStep3_exists_r_in_Ico rE hrE1 (base := rDf_u) hrDfu_1
  obtain ⟨rF_u, hrFu_b, hrFu_1, hrFu_le⟩ := p1bStep3_exists_r_in_Ico rF hrF1 (base := rE_u) hrEu_1
  obtain ⟨r_thin, hrth_b, hrth_1, hrth_δ⟩ :=
    p1bStep3_exists_r_in_Ico (fun a : Idx => 1 - P.δ a / 4) (fun a => by linarith only [(P.hδΛ a).1]) (base := rF_u) hrFu_1
  have hrth_ge34 : (3 / 4 : ℝ) ≤ r_thin :=
    hrAu_b.trans (hrBu_b.trans (hrCu_b.trans (hrDau_b.trans (hrDfu_b.trans (hrEu_b.trans (hrFu_b.trans hrth_b))))))
  have hrth_0 : 0 < r_thin := by linarith only [hrth_ge34]
  obtain ⟨ρA_u, hρAu0, hρAu_b, hρAu_le⟩ := p1bStep3_exists_pos_le_all ρA hρA0 (base := 1) zero_lt_one
  obtain ⟨ρB_u, hρBu0, hρBu_b, hρBu_le⟩ := p1bStep3_exists_pos_le_all ρB hρB0 (base := ρA_u) hρAu0
  obtain ⟨ρC_u, hρCu0, hρCu_b, hρCu_le⟩ := p1bStep3_exists_pos_le_all ρC hρC0 (base := ρB_u) hρBu0
  obtain ⟨ρDa_u, hρDau0, hρDau_b, hρDau_le⟩ := p1bStep3_exists_pos_le_all ρDa hρDa0 (base := ρC_u) hρCu0
  obtain ⟨ρDf_u, hρDfu0, hρDfu_b, hρDfu_le⟩ := p1bStep3_exists_pos_le_all ρDf hρDf0 (base := ρDa_u) hρDau0
  obtain ⟨ρE_u, hρEu0, hρEu_b, hρEu_le⟩ := p1bStep3_exists_pos_le_all ρE hρE0 (base := ρDf_u) hρDfu0
  obtain ⟨ρF_u, hρFu0, hρFu_b, hρFu_le⟩ := p1bStep3_exists_pos_le_all ρF hρF0 (base := ρE_u) hρEu0
  obtain ⟨ρ_thin, hρth0, hρth_b, hρth_δw⟩ :=
    p1bStep3_exists_pos_le_all (fun h : HitAll => P.δ_w' h.1 h.2 / 4)
      (fun h => by have := P.hδw'0 h.1 h.2; positivity) (base := ρF_u) hρFu0
  have hρth1 : ρ_thin ≤ 1 :=
    hρth_b.trans (hρFu_b.trans (hρEu_b.trans (hρDfu_b.trans (hρDau_b.trans (hρCu_b.trans (hρBu_b.trans hρAu_b))))))
  have hW_ex : ∀ h : HitAll, ∃ (W_t : Set Euc4) (inv_t : M → Euc4),
      IsOpen W_t ∧ IsOpen (((P.C2 (P.a_h h.1 h.2)).thinNormal hρth0 hρth1 hrth_0 hrth_1).disc.extMap '' W_t) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_t
        (((P.C2 (P.a_h h.1 h.2)).thinNormal hρth0 hρth1 hrth_0 hrth_1).disc.extMap '' W_t) ∧
      (∀ z ∈ W_t, inv_t (((P.C2 (P.a_h h.1 h.2)).thinNormal hρth0 hρth1 hrth_0 hrth_1).disc.extMap z) = z) ∧
      (∀ y ∈ ((P.C2 (P.a_h h.1 h.2)).thinNormal hρth0 hρth1 hrth_0 hrth_1).disc.extMap '' W_t,
        ((P.C2 (P.a_h h.1 h.2)).thinNormal hρth0 hρth1 hrth_0 hrth_1).disc.extMap (inv_t y) = y) ∧
      (∀ u ∈ UA h, ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 → euc2ProdToEuc4 (u, w) ∈ W_t) ∧
      (∀ z ∈ W_t, (euc4ToEuc2Prod z).1 ∈ UA h → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → ∀ p : StandardHandle,
        ((P.C2 (P.a_h h.1 h.2)).thinNormal hρth0 hρth1 hrth_0 hrth_1).disc.extMap z =
          ((P.C2 (P.a_h h.1 h.2)).thinNormal hρth0 hρth1 hrth_0 hrth_1).disc.framing p → handleToEuc4 p = z) := fun h => by
    have hr := (hrAu_le h).trans (hrBu_b.trans (hrCu_b.trans (hrDau_b.trans (hrDfu_b.trans (hrEu_b.trans (hrFu_b.trans hrth_b))))))
    have hρ := hρth_b.trans (hρFu_b.trans (hρEu_b.trans (hρDfu_b.trans (hρDau_b.trans (hρCu_b.trans (hρBu_b.trans (hρAu_le h)))))))
    obtain ⟨W_t, inv_t, h1, h2, _, h4, h5, h6, h7, h8⟩ := hTube_emb h r_thin ρ_thin hrth_0 hr hrth_1 hρth0 hρ hρth1
    exact ⟨W_t, inv_t, h1, h2, h4, h5, h6, h7, h8⟩
  choose W_t inv_t hWt_o hFWt_o hinvt_cd hleft_t hright_t hUA_W hUA_noself using hW_ex
  let U_arc (t : Fin m) (i : Fin (P.m_hits t)) : Set Euc2 :=
    UA ⟨t, i⟩ ∩ UB ⟨t, i⟩ ∩ ⋂ b' : {b' : Idx // b' ≠ P.a_h t i}, UC ⟨⟨t, i⟩, b'⟩
  exact ⟨{
    r_thin := r_thin, ρ_thin := ρ_thin, hr_ge34 := hrth_ge34, hr_0 := hrth_0, hr_1 := hrth_1, hr_δ := hrth_δ,
    hρ_0 := hρth0, hρ_1 := hρth1, hρ_δw := fun t i => hρth_δw ⟨t, i⟩,
    V_tube := fun t i => V_tube ⟨t, i⟩, U_out_tube := fun t i => U_out_tube ⟨t, i⟩,
    hVtube_open := fun t i => hVtube_open ⟨t, i⟩, hUout_open := fun t i => hUout_open ⟨t, i⟩,
    hVtube_V := fun t i => hVtube_V ⟨t, i⟩, hVtube_disj := fun t i => hVtube_disj ⟨t, i⟩,
    hUout_sub := fun t i => hUout_sub ⟨t, i⟩,
    U_arc := U_arc, W_tube := fun t i => W_t ⟨t, i⟩, inv_tube := fun t i => inv_t ⟨t, i⟩,
    hUarc_open := fun t i => ((hUA_open ⟨t, i⟩).inter (hUB_open ⟨t, i⟩)).inter
      (isOpen_iInter_of_finite fun b' => hUC_open ⟨⟨t, i⟩, b'⟩),
    hγfull_Uarc := fun t i u hu => ⟨⟨hUA_sub ⟨t, i⟩ hu, hUB_sub ⟨t, i⟩ hu⟩,
      mem_iInter.mpr fun b' => hUC_sub ⟨⟨t, i⟩, b'⟩ hu⟩,
    hWt_open := fun t i => hWt_o ⟨t, i⟩, hFWt_open := fun t i => hFWt_o ⟨t, i⟩,
    hinvt_cd := fun t i => hinvt_cd ⟨t, i⟩, hleft_t := fun t i => hleft_t ⟨t, i⟩,
    hright_t := fun t i => hright_t ⟨t, i⟩,
    hUarc_W := fun t i u hu hu1 w hw1 => hUA_W ⟨t, i⟩ u hu.1.1 hu1 w hw1,
    hUarc_noself := fun t i z hz hzu hu1 hw1 p hp => hUA_noself ⟨t, i⟩ z hz hzu.1.1 hu1 hw1 p hp,
    hTube_in_V := fun t i u hu hu1 w hw1 =>
      hTube_in_V ⟨t, i⟩ r_thin ρ_thin hrth_0
        ((hrBu_le ⟨t, i⟩).trans (hrCu_b.trans (hrDau_b.trans (hrDfu_b.trans (hrEu_b.trans (hrFu_b.trans hrth_b))))))
        hrth_1 hρth0
        (hρth_b.trans (hρFu_b.trans (hρEu_b.trans (hρDfu_b.trans (hρDau_b.trans (hρCu_b.trans (hρBu_le ⟨t, i⟩)))))))
        hρth1 u hu.1.2 hu1 w hw1,
    hTube_disj_other := fun t i b' hb' u hu hu1 w hw1 =>
      hTube_disj_other ⟨⟨t, i⟩, ⟨b', hb'⟩⟩ r_thin ρ_thin hrth_0
        ((hrCu_le ⟨⟨t, i⟩, ⟨b', hb'⟩⟩).trans (hrDau_b.trans (hrDfu_b.trans (hrEu_b.trans (hrFu_b.trans hrth_b)))))
        hrth_1 hρth0
        (hρth_b.trans (hρFu_b.trans (hρEu_b.trans (hρDfu_b.trans (hρDau_b.trans (hρCu_le ⟨⟨t, i⟩, ⟨b', hb'⟩⟩))))))
        hρth1 u (mem_iInter.mp hu.2 ⟨b', hb'⟩) hu1 w hw1,
    hC_off_ann := fun b' t i =>
      hC_off_ann (b', ⟨t, i⟩) r_thin ρ_thin hrth_0
        ((hrDau_le (b', ⟨t, i⟩)).trans (hrDfu_b.trans (hrEu_b.trans (hrFu_b.trans hrth_b)))) hrth_1 hρth0
        (hρth_b.trans (hρFu_b.trans (hρEu_b.trans (hρDfu_b.trans (hρDau_le (b', ⟨t, i⟩)))))) hρth1,
    hC_off_fib := fun t i b' hb' =>
      hC_off_fib ⟨⟨t, i⟩, ⟨b', hb'⟩⟩ r_thin ρ_thin hrth_0
        ((hrDfu_le ⟨⟨t, i⟩, ⟨b', hb'⟩⟩).trans (hrEu_b.trans (hrFu_b.trans hrth_b))) hrth_1 hρth0
        (hρth_b.trans (hρFu_b.trans (hρEu_b.trans (hρDfu_le ⟨⟨t, i⟩, ⟨b', hb'⟩⟩)))) hρth1,
    hC_self_off_fib := fun t i p hp =>
      hC_self_off_fib ⟨t, i⟩ r_thin ρ_thin hrth_0
        ((hrEu_le ⟨t, i⟩).trans (hrFu_b.trans hrth_b)) hrth_1 hρth0
        (hρth_b.trans (hρFu_b.trans (hρEu_le ⟨t, i⟩))) hρth1 p hp,
    hC_off_Dfar := fun b' t =>
      hC_off_Dfar (b', t) r_thin ρ_thin hrth_0
        ((hrFu_le (b', t)).trans hrth_b) hrth_1 hρth0 (hρth_b.trans (hρFu_le (b', t))) hρth1
  }⟩

/-- Step 6 packaged output: sharp contraction `Δ` and torus-shell data purely in terms of `S` and `C3`. -/
private structure P1BStep3ContractData
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b)
    (V_room : Set M)
    {m : ℕ} {K_D : Fin m → Set M} {b_D : ∀ t : Fin m, FramedDiskBoundary M (K_D t)}
    (D : ∀ t : Fin m, SmoothCap4D (b_D t))
    (P : P1BStep3SymPushOffPrep S V_room D)
    (T : P1BStep3ThinData P)
    (C3 : ∀ a : Fin S.toThickened.genus × Bool,
      SmoothCap4D (if a.2 then S.toThickened.basisB a.1 else S.toThickened.basisA a.1)) where
  V_tor : Set M
  U_avoid_tor : Set M
  hVtor_open : IsOpen V_tor
  hUav_open : IsOpen U_avoid_tor
  hVtor_V : V_tor ⊆ V_room
  hVtor_Uav_disj : Disjoint V_tor U_avoid_tor
  hZext_Uav : ∀ t, Set.range (D t).disc.core ∪ Set.range (b_D t).map ⊆ U_avoid_tor
  hKann_Uav : ∀ t i, p1bStep3_Kann P t i ⊆ U_avoid_tor
  hKfib_Uav : ∀ t i, p1bStep3_Kfib P t i ⊆ U_avoid_tor
  W_big : Fin S.toThickened.genus → Set Euc4
  inv_big : Fin S.toThickened.genus → M → Euc4
  r'_A : Fin S.toThickened.genus → ℝ
  r'_B : Fin S.toThickened.genus → ℝ
  ρ₀ : ℝ
  hρ0_pos : 0 < ρ₀
  hρ0_16 : ρ₀ ≤ 1 / 16
  hr'_bds : ∀ j, (1 + T.r_thin) / 2 ≤ r'_A j ∧ r'_A j < 1 ∧ (1 + T.r_thin) / 2 ≤ r'_B j ∧ r'_B j < 1
  hρ0_col : ∀ j, ρ₀ ≤ (1 / 2) * P.Λ (j, false) * (1 - r'_A j) ∧ ρ₀ ≤ (1 / 2) * P.Λ (j, true) * (1 - r'_B j)
  hW_prop : ∀ j, IsOpen (W_big j) ∧ modelPuncturedTorus4D ⊆ W_big j ∧
    W_big j ⊆ S.torusOpenDom j ∧ W_big j ⊆ torusThickOpenDom ∧
    IsOpen (S.torusMap j '' W_big j) ∧ S.torusMap j '' W_big j ⊆ V_tor ∧
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (inv_big j) (S.torusMap j '' W_big j) ∧
    (∀ z ∈ W_big j, inv_big j (S.torusMap j z) = z) ∧
    (∀ y ∈ S.torusMap j '' W_big j, S.torusMap j (inv_big j y) = y) ∧
    (∀ w ∈ W_big j, ((torusThickInvTheta w) 0 ≤ -(1 / 2 : ℝ) ∨ (torusThickInvPhi w) 0 ≤ 0) →
      S.torusMap j w ∉ S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos))
  hW_pw : Pairwise (fun j₁ j₂ => Disjoint (S.torusMap j₁ '' W_big j₁) (S.torusMap j₂ '' W_big j₂))
  hcov_th : ∀ j (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → θ 0 < 1 →
    |torusUnitAngle θ| ≤ 1 / 4 → ‖v‖ ≤ 1 + ρ₀ → torusThickMap θ φ v ∈ W_big j
  hcov_ph : ∀ j (θ φ v : Euc2), ‖θ‖ = 1 → ‖φ‖ = 1 → φ 0 < 1 →
    |torusUnitAngle φ| ≤ 1 / 4 → ‖v‖ ≤ 1 + ρ₀ → torusThickMap θ φ v ∈ W_big j
  hCA_col_W : ∀ j (u w : Euc2), r'_A j ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖w‖ ≤ 1 →
    extBasisModel4D false (collarLinMap (P.Λ (j, false)) (euc2ProdToEuc4 (u, w))) ∈ W_big j
  hCB_col_W : ∀ j (u w : Euc2), r'_B j ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖w‖ ≤ 1 →
    extBasisModel4D true (collarLinMap (P.Λ (j, true)) (euc2ProdToEuc4 (u, w))) ∈ W_big j
  hCA_in_av : ∀ j l, Disjoint ((C3 (l, false)).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r'_A l})
    (S.torusMap j '' {w : Euc4 | w ∈ W_big j ∧ ‖torusThickInvV w‖ < 1 + ρ₀})
  hCB_in_av : ∀ j l, Disjoint ((C3 (l, true)).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r'_B l})
    (S.torusMap j '' {w : Euc4 | w ∈ W_big j ∧ ‖torusThickInvV w‖ < 1 + ρ₀})
  Δ : SmoothCap4D b
  r_col_Δ : ℝ
  hrcolΔ_lt : r_col_Δ < 1
  hΔ_col : ∀ p : StandardHandle, r_col_Δ ≤ ‖(p.1 : Euc2)‖ → Δ.disc.framing p = S.baseMap (handleToEuc4 p)
  R_tube : Fin S.toThickened.genus → ℝ
  hR_bds : ∀ j, 0 < R_tube j ∧ R_tube j ≤ 1 / 1024
  hΔ_open_V : Δ.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_room
  hΔ_range_Vb : Set.range Δ.disc.framing ⊆ V_room ∪ Set.range b.map
  hΔ_decomp : Set.range Δ.disc.framing ⊆
    S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) ∪
      (⋃ j : Fin S.toThickened.genus, S.torusMap j '' {w : Euc4 | w ∈ W_big j ∧ ‖torusThickInvV w‖ < 1 + ρ₀}) ∪
      (⋃ j : Fin S.toThickened.genus, (C3 (j, false)).symBand) ∪
      (⋃ j : Fin S.toThickened.genus, (C3 (j, true)).symBand)
  hΔ_in_shell : ∀ (j : Fin S.toThickened.genus) (side : Bool) (w : Euc4),
    w ∈ W_big j → ‖torusThickInvV w‖ < 1 + ρ₀ → S.torusMap j w ∈ Set.range Δ.disc.framing →
    S.torusMap j w ∈ S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) ∨
    (‖torusThickInvV w‖ < 1 + 3 * ρ₀ / 4 ∧ SymTorusInvariant (R_tube j) w ∧
      (‖torusThickInvV w‖ ≤ 3 / 2 → (torusThickInvPhi w) 0 ≤ -(15 / 16 : ℝ) →
        |(torusThickInvPhi w) 1| ≤ 1 / 64 → (torusThickInvTheta w) 0 < -(1 / 2 : ℝ))) ∨
    S.torusMap j w ∈ (C3 (j, side)).symBand ∨
    S.torusMap j w ∈ (C3 (j, !side)).symBand
  hC3_disj_other_shell : ∀ (j l : Fin S.toThickened.genus) (s : Bool), l ≠ j →
    Disjoint (Set.range (C3 (l, s)).disc.framing)
      (S.torusMap j '' {w : Euc4 | w ∈ W_big j ∧ ‖torusThickInvV w‖ < 1 + ρ₀})

set_option maxHeartbeats 800000 in
/-- Step 6 isolated: builds `P1BStep3ContractData` purely in terms of `S` and `C3`. -/
private lemma p1bStep3_symPushOff_contract
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b)
    (V_room : Set M) (hV_open : IsOpen V_room) (hV_K : Disjoint V_room K)
    (hV_S : S.toThickened.thickening \ Set.range b.map ⊆ V_room)
    {m : ℕ} {K_D : Fin m → Set M} {b_D : ∀ t : Fin m, FramedDiskBoundary M (K_D t)}
    (D : ∀ t : Fin m, SmoothCap4D (b_D t))
    (hD_disj_S : ∀ t, Disjoint (Set.range (D t).disc.core ∪ Set.range (b_D t).map) S.toThickened.thickening)
    (P : P1BStep3SymPushOffPrep S V_room D)
    (T : P1BStep3ThinData P)
    (C3 : ∀ a : Fin S.toThickened.genus × Bool,
      SmoothCap4D (if a.2 then S.toThickened.basisB a.1 else S.toThickened.basisA a.1))
    (hC3_disj : ∀ a, Disjoint ((C3 a).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (hC3_V : ∀ a, (C3 a).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_room)
    (hC3_col : ∀ a (p : StandardHandle), (1 + T.r_thin) / 2 ≤ ‖(p.1 : Euc2)‖ →
      (C3 a).disc.framing p = S.torusMap a.1 (extBasisModel4D a.2 (collarLinMap (P.Λ a) (handleToEuc4 p)))) :
    Nonempty (P1BStep3ContractData S V_room D P T C3) := by
  classical
  let g := S.toThickened.genus
  let HitAll := Σ t : Fin m, Fin (P.m_hits t)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  have hKfib_cpt : ∀ t i, IsCompact (p1bStep3_Kfib P t i) := fun t i =>
    ((isCompact_singleton.prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous).image
      (P.C2 (P.a_h t i)).disc.contMDiff_extMap.continuous
  have hKann_cpt : ∀ t i, IsCompact (p1bStep3_Kann P t i) := fun t i =>
    (((isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).inter
      (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const)).isCompact.image
      (D t).disc.core.continuous).image (P.Ψ_str t i).toHomeomorph.continuous
  let r_col3 : ℝ := (1 + T.r_thin) / 2
  have hrcol3_lo : 3 / 4 ≤ r_col3 := by dsimp only [r_col3]; linarith only [T.hr_ge34]
  have hrcol3_lt : r_col3 < 1 := by dsimp only [r_col3]; linarith only [T.hr_1]
  let Z_ext : Set M := ⋃ t : Fin m, (Set.range (D t).disc.core ∪ Set.range (b_D t).map)
  let K_bad_tor : Set M := Z_ext ∪ (⋃ h : HitAll, p1bStep3_Kann P h.1 h.2) ∪ (⋃ h : HitAll, p1bStep3_Kfib P h.1 h.2)
  have hKbad_cpt : IsCompact K_bad_tor :=
    ((isCompact_iUnion fun (t : Fin m) => (isCompact_range (D t).disc.core.continuous).union
      (isCompact_range (b_D t).isEmbedding.continuous)).union
      (isCompact_iUnion fun (h : HitAll) => hKann_cpt h.1 h.2)).union
      (isCompact_iUnion fun (h : HitAll) => hKfib_cpt h.1 h.2)
  have hKbad_disj_S : Disjoint S.toThickened.thickening K_bad_tor := by
    refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
    · exact disjoint_iUnion_right.mpr fun t => (hD_disj_S t).symm
    · exact disjoint_iUnion_right.mpr fun h => ((p1bStep3_Kann_disj P hD_disj_S h.1 h.2).mono_right subset_union_left).symm
    · exact disjoint_iUnion_right.mpr fun h =>
        ((P.hfib_disj h.1 h.2).mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left))).symm
  obtain ⟨V_tor0, U_avoid_tor, hVtor0_open, hUav_open, hS_Vtor0, hKbad_Uav, hVtor_Uav_disj⟩ :=
    p1bStep3_disjoint_open_nhds_of_compact S.toThickened.isCompact_thickening hKbad_cpt hKbad_disj_S
  let V_tor : Set M := V_tor0 ∩ V_room
  have hVtor_open : IsOpen V_tor := hVtor0_open.inter hV_open
  have hVtor_tor : ∀ j : Fin g, S.torusMap j '' modelPuncturedTorus4D ⊆ V_tor := fun j y hy => by
    have hS : y ∈ S.toThickened.thickening := by rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hy⟩)
    exact ⟨hS_Vtor0 hS, hV_S ⟨hS, Set.disjoint_left.mp (torusMap_disjoint_bdy S j) hy⟩⟩
  obtain ⟨W_big, inv_big, r'_A, r'_B, ρ₀, hρ0_pos, hρ0_16, hr'_bds, hρ0_col, hW_prop, hW_pw,
      hcov_th, hcov_ph, hCA_col_W, hCB_col_W, hCA_in_av, hCB_in_av⟩ :=
    v2Asm_torus_pushOff_openEmb_with_collar S (fun j => C3 (j, false)) (fun j => C3 (j, true))
      (fun j => hC3_disj (j, false)) (fun j => hC3_disj (j, true))
      (fun _ => r_col3) (fun j => P.Λ (j, false)) (fun _ => r_col3) (fun j => P.Λ (j, true))
      (fun _ => hrcol3_lo) (fun _ => hrcol3_lt)
      (fun j => (P.hδΛ (j, false)).2.2.1) (fun j => (P.hδΛ (j, false)).2.2.2)
      (fun _ => hrcol3_lo) (fun _ => hrcol3_lt)
      (fun j => (P.hδΛ (j, true)).2.2.1) (fun j => (P.hδΛ (j, true)).2.2.2)
      (fun j p hp => hC3_col (j, false) p hp) (fun j p hp => hC3_col (j, true) p hp)
      V_tor hVtor_open hVtor_tor
  have hV_cont : Continuous torusThickInvV := by
    unfold torusThickInvV
    have h1 : Continuous (fun z : Euc4 => 4 * (‖(euc4ToEuc2Prod z).1‖ - 1)) :=
      continuous_const.mul ((euc4FstCLM.continuous.norm).sub continuous_const)
    have h2 : Continuous (fun z : Euc4 => 4 * (‖(euc4ToEuc2Prod z).2‖ - 1)) :=
      continuous_const.mul ((euc4SndCLM.continuous.norm).sub continuous_const)
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i; exact h1; exact h2)
  let W_amb (j : Fin g) : Set Euc4 := W_big j ∩ {w : Euc4 | ‖torusThickInvV w‖ < 1 + 3 * ρ₀ / 4}
  have hWamb_open : ∀ j, IsOpen (W_amb j) := fun j =>
    (hW_prop j).1.inter (isOpen_lt hV_cont.norm continuous_const)
  let V_amb : Set M := ⋃ j : Fin g, S.torusMap j '' W_amb j
  have hVamb_open : IsOpen V_amb := isOpen_iUnion fun j => by
    have heq : S.torusMap j '' W_amb j = (S.torusMap j '' W_big j) ∩ inv_big j ⁻¹' W_amb j := by
      ext y; constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨w, hw.1, rfl⟩, by
          change inv_big j (S.torusMap j w) ∈ W_amb j
          rw [(hW_prop j).2.2.2.2.2.2.2.1 w hw.1]; exact hw⟩
      · rintro ⟨hy, hinv⟩; exact ⟨inv_big j y, hinv, (hW_prop j).2.2.2.2.2.2.2.2.1 y hy⟩
    rw [heq]
    exact (hW_prop j).2.2.2.2.2.2.1.continuousOn.isOpen_inter_preimage (hW_prop j).2.2.2.2.1 (hWamb_open j)
  have hVamb_sub_Vtor : V_amb ⊆ V_tor := iUnion_subset fun j =>
    (image_mono inter_subset_left).trans (hW_prop j).2.2.2.2.2.1
  have hVamb_tor : ∀ j : Fin g, S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb := fun j => by
    refine Subset.trans ?_ (subset_iUnion (fun l : Fin g => S.torusMap l '' W_amb l) j)
    refine image_mono fun w hw => ⟨(hW_prop j).2.1 hw, ?_⟩
    rcases hw with ⟨⟨⟨θ, φ⟩, v⟩, _, rfl⟩
    have hv := (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)).2.2
    show ‖torusThickInvV (torusThickMap θ.1 φ.1 v.1)‖ < 1 + 3 * ρ₀ / 4
    rw [hv]; have hv1 : ‖(v : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2; linarith only [hv1, hρ0_pos]
  let S_shrunk := p1bStep3_shrinkTorusDom S W_big
    (fun j => (hW_prop j).1) (fun j => (hW_prop j).2.1) (fun j => (hW_prop j).2.2.1)
  obtain ⟨Δ, r_col_Δ, R_tube, W_tor, hrcolΔ_lt, hΔ_col, hR_bds, hWtor_prop, _, hΔ_range, hΔ_open⟩ :=
    v2Asm_symmetricContractSurfaceStage_sharp S_shrunk
      (fun j => C3 (j, false)) (fun j => hC3_disj (j, false))
      (fun j => C3 (j, true)) (fun j => hC3_disj (j, true))
      V_amb hVamb_open hVamb_tor (hV_K.mono_left (hVamb_sub_Vtor.trans inter_subset_right))
  have hΔ_open_V : Δ.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_room := by
    refine hΔ_open.trans (union_subset (union_subset (union_subset hV_S ?_) ?_) (hVamb_sub_Vtor.trans inter_subset_right))
    · exact iUnion_subset fun j => hC3_V (j, false)
    · exact iUnion_subset fun j => hC3_V (j, true)
  have hΔ_range_Vb : Set.range Δ.disc.framing ⊆ V_room ∪ Set.range b.map := by
    rintro _ ⟨p, rfl⟩
    by_cases hp : (p.1 : Euc2) ∈ OpenD2
    · exact Or.inl (hΔ_open_V ⟨p, hp, rfl⟩)
    · have h1 : ‖(p.1 : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp fun h => hp (mem_ball_zero_iff.mpr h))
      let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
      exact Or.inr ⟨q, (Δ.disc.agrees_boundary q).symm⟩
  have hC3_disj_other_shell : ∀ (j l : Fin g) (s : Bool), l ≠ j →
      Disjoint (Set.range (C3 (l, s)).disc.framing)
        (S.torusMap j '' {w : Euc4 | w ∈ W_big j ∧ ‖torusThickInvV w‖ < 1 + ρ₀}) := by
    intro j l s hlj; rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hy
    let r_lim : ℝ := if s then r'_B l else r'_A l
    by_cases hp : ‖(p.1 : Euc2)‖ ≤ r_lim
    · cases s
      · exact Set.disjoint_left.mp (hCA_in_av j l) ⟨p, hp, rfl⟩ hy
      · exact Set.disjoint_left.mp (hCB_in_av j l) ⟨p, hp, rfl⟩ hy
    · push Not at hp
      have hge3 : r_col3 ≤ ‖(p.1 : Euc2)‖ := by
        cases s
        · exact (hr'_bds l).1.trans hp.le
        · exact (hr'_bds l).2.2.1.trans hp.le
      rw [hC3_col (l, s) p hge3] at hy
      have hmem_Wl : extBasisModel4D s (collarLinMap (P.Λ (l, s)) (handleToEuc4 p)) ∈ W_big l := by
        cases s
        · exact hCA_col_W l p.1.1 p.2.1 hp.le (mem_closedBall_zero_iff.mp p.1.2) (mem_closedBall_zero_iff.mp p.2.2)
        · exact hCB_col_W l p.1.1 p.2.1 hp.le (mem_closedBall_zero_iff.mp p.1.2) (mem_closedBall_zero_iff.mp p.2.2)
      rcases hy with ⟨w, ⟨hwW, _⟩, hwEq⟩
      exact Set.disjoint_left.mp (hW_pw hlj) ⟨_, hmem_Wl, rfl⟩ ⟨w, hwW, hwEq⟩
  have hΔ_decomp : Set.range Δ.disc.framing ⊆
      S.baseMap '' (handleToEuc4 '' puncturedDiscBase g S.genus_pos) ∪
        (⋃ j : Fin g, S.torusMap j '' {w : Euc4 | w ∈ W_big j ∧ ‖torusThickInvV w‖ < 1 + ρ₀}) ∪
        (⋃ j : Fin g, (C3 (j, false)).symBand) ∪
        (⋃ j : Fin g, (C3 (j, true)).symBand) := by
    intro y hy
    rcases hΔ_range hy with ((hbase | htor) | hA) | hB
    · exact Or.inl (Or.inl (Or.inl hbase))
    · rcases mem_iUnion.mp htor with ⟨l, wl, ⟨hwlW, _⟩, rfl⟩
      rcases mem_iUnion.mp ((hWtor_prop l).2.2.2.2 ⟨wl, hwlW, rfl⟩) with ⟨l', wl', ⟨hwl'W, hwl'v⟩, hEq⟩
      exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l', wl', ⟨hwl'W, by
        have hlt : ‖torusThickInvV wl'‖ < 1 + 3 * ρ₀ / 4 := hwl'v
        linarith only [hlt, hρ0_pos]⟩, hEq⟩)))
    · exact Or.inl (Or.inr hA)
    · exact Or.inr hB
  have hΔ_in_shell : ∀ (j : Fin g) (side : Bool) (w : Euc4),
      w ∈ W_big j → ‖torusThickInvV w‖ < 1 + ρ₀ → S.torusMap j w ∈ Set.range Δ.disc.framing →
      S.torusMap j w ∈ S.baseMap '' (handleToEuc4 '' puncturedDiscBase g S.genus_pos) ∨
      (‖torusThickInvV w‖ < 1 + 3 * ρ₀ / 4 ∧ SymTorusInvariant (R_tube j) w ∧
        (‖torusThickInvV w‖ ≤ 3 / 2 → (torusThickInvPhi w) 0 ≤ -(15 / 16 : ℝ) →
          |(torusThickInvPhi w) 1| ≤ 1 / 64 → (torusThickInvTheta w) 0 < -(1 / 2 : ℝ))) ∨
      S.torusMap j w ∈ (C3 (j, side)).symBand ∨
      S.torusMap j w ∈ (C3 (j, !side)).symBand := by
    intro j side w hwW hwv hyΔ
    rcases hΔ_range hyΔ with ((hbase | htor) | hA) | hB
    · exact Or.inl hbase
    · rcases mem_iUnion.mp htor with ⟨j', w', ⟨hw'W, hw'Inv⟩, hw'Eq⟩
      have hw'_Wbig : w' ∈ W_big j' := (hWtor_prop j').2.2.1 hw'W
      have hj' : j' = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hW_pw hne) ⟨w', hw'_Wbig, rfl⟩ ⟨w, hwW, hw'Eq.symm⟩
      subst hj'
      have hww' : w' = w := by
        have h1 := congrArg (inv_big j') hw'Eq
        rwa [(hW_prop j').2.2.2.2.2.2.2.1 w' hw'_Wbig, (hW_prop j').2.2.2.2.2.2.2.1 w hwW] at h1
      have hmem_Vamb : S.torusMap j' w ∈ V_amb := by rw [← hw'Eq]; exact (hWtor_prop j').2.2.2.2 ⟨w', hw'W, rfl⟩
      rcases mem_iUnion.mp hmem_Vamb with ⟨j'', w'', ⟨hw''W, hw''v⟩, hw''Eq⟩
      have hj'' : j'' = j' := by
        by_contra hne
        exact Set.disjoint_left.mp (hW_pw hne) ⟨w'', hw''W, rfl⟩ ⟨w, hwW, hw''Eq.symm⟩
      subst hj''
      have hww'' : w'' = w := by
        have h1 := congrArg (inv_big j'') hw''Eq
        rwa [(hW_prop j'').2.2.2.2.2.2.2.1 w'' hw''W, (hW_prop j'').2.2.2.2.2.2.2.1 w hwW] at h1
      exact Or.inr (Or.inl ⟨hww'' ▸ hw''v, hww' ▸ hw'Inv⟩)
    · rcases mem_iUnion.mp hA with ⟨l, hl⟩
      by_cases hlj : l = j
      · subst hlj; cases side
        · exact Or.inr (Or.inr (Or.inl hl))
        · exact Or.inr (Or.inr (Or.inr hl))
      · exact (Set.disjoint_left.mp (hC3_disj_other_shell j l false hlj)
          ((C3 (l, false)).symBand_subset_range hl) ⟨w, ⟨hwW, hwv⟩, rfl⟩).elim
    · rcases mem_iUnion.mp hB with ⟨l, hl⟩
      by_cases hlj : l = j
      · subst hlj; cases side
        · exact Or.inr (Or.inr (Or.inr hl))
        · exact Or.inr (Or.inr (Or.inl hl))
      · exact (Set.disjoint_left.mp (hC3_disj_other_shell j l true hlj)
          ((C3 (l, true)).symBand_subset_range hl) ⟨w, ⟨hwW, hwv⟩, rfl⟩).elim
  exact ⟨{
    V_tor := V_tor, U_avoid_tor := U_avoid_tor, hVtor_open := hVtor_open, hUav_open := hUav_open,
    hVtor_V := inter_subset_right, hVtor_Uav_disj := hVtor_Uav_disj.mono_left inter_subset_left,
    hZext_Uav := fun t => (subset_iUnion (fun q : Fin m => Set.range (D q).disc.core ∪ Set.range (b_D q).map) t).trans
      ((subset_union_left.trans subset_union_left).trans hKbad_Uav),
    hKann_Uav := fun t i => (subset_iUnion (fun h : HitAll => p1bStep3_Kann P h.1 h.2) ⟨t, i⟩).trans
      ((subset_union_right.trans subset_union_left).trans hKbad_Uav),
    hKfib_Uav := fun t i => (subset_iUnion (fun h : HitAll => p1bStep3_Kfib P h.1 h.2) ⟨t, i⟩).trans
      (subset_union_right.trans hKbad_Uav),
    W_big := W_big, inv_big := inv_big, r'_A := r'_A, r'_B := r'_B, ρ₀ := ρ₀,
    hρ0_pos := hρ0_pos, hρ0_16 := hρ0_16, hr'_bds := hr'_bds, hρ0_col := hρ0_col,
    hW_prop := hW_prop, hW_pw := hW_pw, hcov_th := hcov_th, hcov_ph := hcov_ph,
    hCA_col_W := hCA_col_W, hCB_col_W := hCB_col_W, hCA_in_av := hCA_in_av, hCB_in_av := hCB_in_av,
    Δ := Δ, r_col_Δ := r_col_Δ, hrcolΔ_lt := hrcolΔ_lt, hΔ_col := hΔ_col, R_tube := R_tube, hR_bds := hR_bds,
    hΔ_open_V := hΔ_open_V, hΔ_range_Vb := hΔ_range_Vb, hΔ_decomp := hΔ_decomp,
    hΔ_in_shell := hΔ_in_shell, hC3_disj_other_shell := hC3_disj_other_shell
  }⟩

set_option maxHeartbeats 800000 in
/-- Step 7 isolated: constructs per-hit push-off diffeomorphism `Φ_tot t i`. -/
private lemma p1bStep3_symPushOff_hitDiffeo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b)
    (V_room : Set M)
    {m : ℕ} {K_D : Fin m → Set M} {b_D : ∀ t : Fin m, FramedDiskBoundary M (K_D t)}
    (D : ∀ t : Fin m, SmoothCap4D (b_D t))
    (P : P1BStep3SymPushOffPrep S V_room D)
    (T : P1BStep3ThinData P)
    (C3 : ∀ a : Fin S.toThickened.genus × Bool,
      SmoothCap4D (if a.2 then S.toThickened.basisB a.1 else S.toThickened.basisA a.1))
    (hC3_eq : ∀ a, C3 a = (P.C2 a).thinNormal T.hρ_0 T.hρ_1 T.hr_0 T.hr_1)
    (hC3_disj : ∀ a, Disjoint ((C3 a).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (hC3_col : ∀ a (p : StandardHandle), (1 + T.r_thin) / 2 ≤ ‖(p.1 : Euc2)‖ →
      (C3 a).disc.framing p = S.torusMap a.1 (extBasisModel4D a.2 (collarLinMap (P.Λ a) (handleToEuc4 p))))
    (Q : P1BStep3ContractData S V_room D P T C3)
    (t : Fin m) (i : Fin (P.m_hits t)) :
    ∃ Φ_tot : SmoothDiffeo4D M,
      (∀ x : M, (x ∉ T.V_tube t i ∨ x ∉ Set.range (C3 (P.a_h t i)).disc.framing) → x ∉ Q.V_tor → Φ_tot x = x) ∧
      (∀ w : Euc2, ‖w‖ ≤ 1 →
        Φ_tot ((C3 (P.a_h t i)).disc.extMap (euc2ProdToEuc4 (P.uC_h t i, w))) ∉ Set.range Q.Δ.disc.framing) := by
  classical
  let g := S.toThickened.genus
  let r_col3 : ℝ := (1 + T.r_thin) / 2
  have hrcol3_lo : 3 / 4 ≤ r_col3 := by dsimp only [r_col3]; linarith only [T.hr_ge34]
  let a := P.a_h t i
  let j : Fin g := a.1
  let side : Bool := a.2
  have haEq : P.a_h t i = (j, side) := rfl
  let r_col_s : ℝ := if side then Q.r'_B j else Q.r'_A j
  let r_col_o : ℝ := if side then Q.r'_A j else Q.r'_B j
  have hrcs_ge3 : r_col3 ≤ r_col_s := by dsimp only [r_col_s]; cases side <;> [exact (Q.hr'_bds j).1; exact (Q.hr'_bds j).2.2.1]
  have hrco_ge3 : r_col3 ≤ r_col_o := by dsimp only [r_col_o]; cases side <;> [exact (Q.hr'_bds j).2.2.1; exact (Q.hr'_bds j).1]
  have hrcs_lt : r_col_s < 1 := by dsimp only [r_col_s]; cases side <;> [exact (Q.hr'_bds j).2.1; exact (Q.hr'_bds j).2.2.2]
  have hρ_col_s : Q.ρ₀ ≤ (1 / 2) * P.Λ (j, side) * (1 - r_col_s) := by
    dsimp only [r_col_s]; cases side <;> [exact (Q.hρ0_col j).1; exact (Q.hρ0_col j).2]
  have hCs_in_av : Disjoint ((C3 (j, side)).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r_col_s})
      (S.torusMap j '' {w : Euc4 | w ∈ Q.W_big j ∧ ‖torusThickInvV w‖ < 1 + Q.ρ₀}) := by
    dsimp only [r_col_s]; cases side <;> [exact Q.hCA_in_av j j; exact Q.hCB_in_av j j]
  have hCo_in_av : Disjoint ((C3 (j, !side)).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r_col_o})
      (S.torusMap j '' {w : Euc4 | w ∈ Q.W_big j ∧ ‖torusThickInvV w‖ < 1 + Q.ρ₀}) := by
    dsimp only [r_col_o]; cases side <;> [exact Q.hCB_in_av j j; exact Q.hCA_in_av j j]
  have hCs_col_W : ∀ u w : Euc2, r_col_s ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖w‖ ≤ 1 →
      extBasisModel4D side (collarLinMap (P.Λ (j, side)) (euc2ProdToEuc4 (u, w))) ∈ Q.W_big j := by
    dsimp only [r_col_s]; cases side <;> [exact Q.hCA_col_W j; exact Q.hCB_col_W j]
  have hCo_col_W : ∀ u w : Euc2, r_col_o ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖w‖ ≤ 1 →
      extBasisModel4D (!side) (collarLinMap (P.Λ (j, !side)) (euc2ProdToEuc4 (u, w))) ∈ Q.W_big j := by
    dsimp only [r_col_o]; cases side <;> [exact Q.hCB_col_W j; exact Q.hCA_col_W j]
  have hr1_lt_rcs : P.r₁ a < r_col_s := by
    have h1 := (P.hr1_bounds a).2.2.1; have h2 := T.hr_δ a
    dsimp only [r_col3] at hrcs_ge3; linarith only [h1, h2, hrcs_ge3, T.hr_1]
  have hΔ_in_tube : ∀ u ∈ T.U_arc t i, ‖u‖ < 1 → ∀ w : Euc2, ‖w‖ ≤ 1 →
      (C3 (j, side)).disc.extMap (euc2ProdToEuc4 (u, w)) ∉
        S.torusMap j '' {w' : Euc4 | w' ∈ Q.W_big j ∧ ‖torusThickInvV w'‖ < 1 + Q.ρ₀} →
      (C3 (j, side)).disc.extMap (euc2ProdToEuc4 (u, w)) ∈ Set.range Q.Δ.disc.framing →
      (C3 (j, side)).disc.extMap (euc2ProdToEuc4 (u, w)) ∈ (C3 (j, side)).symBand := by
    intro u hu hu1 w hw1 hnot_sh hyΔ
    let pu : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, ⟨w, mem_closedBall_zero_iff.mpr hw1⟩)
    have hpu_eq : (C3 (j, side)).disc.extMap (euc2ProdToEuc4 (u, w)) = (C3 (j, side)).disc.framing pu :=
      (C3 (j, side)).disc.extMap_eq pu
    rcases Q.hΔ_decomp hyΔ with ((hbase | htor) | hA) | hB
    · exact (Set.disjoint_left.mp (hC3_disj (j, side))
        ⟨pu, mem_ball_zero_iff.mpr hu1, hpu_eq.symm⟩ (by rw [S.thickening_eq]; exact Or.inl hbase)).elim
    · rcases mem_iUnion.mp htor with ⟨l', hsh⟩
      by_cases hlj : l' = j
      · subst hlj; exact (hnot_sh hsh).elim
      · exact (Set.disjoint_left.mp (Q.hC3_disj_other_shell l' j side (Ne.symm hlj))
          ⟨pu, hpu_eq.symm⟩ hsh).elim
    · rcases mem_iUnion.mp hA with ⟨l, hl⟩
      by_cases hEq : (l, false) = (j, side)
      · rwa [hEq] at hl
      · have hdis := T.hTube_disj_other t i (l, false) hEq u hu hu1.le w hw1
        rw [← hC3_eq (P.a_h t i), ← hC3_eq (l, false)] at hdis
        exact (hdis ((C3 (l, false)).symBand_subset_range hl)).elim
    · rcases mem_iUnion.mp hB with ⟨l, hl⟩
      by_cases hEq : (l, true) = (j, side)
      · rwa [hEq] at hl
      · have hdis := T.hTube_disj_other t i (l, true) hEq u hu hu1.le w hw1
        rw [← hC3_eq (P.a_h t i), ← hC3_eq (l, true)] at hdis
        exact (hdis ((C3 (l, true)).symBand_subset_range hl)).elim
  have hFWt_o' : IsOpen ((C3 (j, side)).disc.extMap '' T.W_tube t i) := by
    have h := T.hFWt_open t i; rwa [← hC3_eq (P.a_h t i)] at h
  have hinvt_cd' : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (T.inv_tube t i)
      ((C3 (j, side)).disc.extMap '' T.W_tube t i) := by
    have h := T.hinvt_cd t i; rwa [← hC3_eq (P.a_h t i)] at h
  have hleft_t' : ∀ z ∈ T.W_tube t i, T.inv_tube t i ((C3 (j, side)).disc.extMap z) = z := by
    have h := T.hleft_t t i; rwa [← hC3_eq (P.a_h t i)] at h
  have hright_t' : ∀ y ∈ (C3 (j, side)).disc.extMap '' T.W_tube t i,
      (C3 (j, side)).disc.extMap (T.inv_tube t i y) = y := by
    have h := T.hright_t t i; rwa [← hC3_eq (P.a_h t i)] at h
  have hnoself' : ∀ z ∈ T.W_tube t i, (euc4ToEuc2Prod z).1 ∈ T.U_arc t i →
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → ∀ p : StandardHandle,
      (C3 (j, side)).disc.extMap z = (C3 (j, side)).disc.framing p → handleToEuc4 p = z := by
    have h := T.hUarc_noself t i; rwa [← hC3_eq (P.a_h t i)] at h
  obtain ⟨Φ_tot, hΦ_fix, hΦ_clear⟩ :=
    v2Asm_flatFiber_pushOff_preSlide_diffeo S j side (C3 (j, side)) (C3 (j, !side))
      (hrcol3_lo.trans hrcs_ge3) hrcs_lt (P.hδΛ (j, side)).2.2.1 (P.hδΛ (j, side)).2.2.2
      (hrcol3_lo.trans hrco_ge3) (P.hδΛ (j, !side)).2.2.1 (P.hδΛ (j, !side)).2.2.2
      (fun p hp => hC3_col (j, side) p (hrcs_ge3.trans hp))
      (fun p hp => hC3_col (j, !side) p (hrco_ge3.trans hp))
      (Q.hW_prop j).1 (Q.hW_prop j).2.2.1 (Q.hW_prop j).2.2.2.1 (Q.hW_prop j).2.2.2.2.1
      (Q.hW_prop j).2.2.2.2.2.2.1 (Q.hW_prop j).2.2.2.2.2.2.2.1 (Q.hW_prop j).2.2.2.2.2.2.2.2.1
      (Q.hW_prop j).2.2.2.2.2.2.2.2.2 (Q.hcov_th j) (Q.hcov_ph j)
      (Q.hR_bds j).1 (Q.hR_bds j).2 Q.hρ0_pos Q.hρ0_16 hρ_col_s
      hCs_in_av hCo_in_av hCs_col_W hCo_col_W
      (Set.range Q.Δ.disc.framing) (Q.hΔ_in_shell j side)
      (T.hWt_open t i) hFWt_o' hinvt_cd' hleft_t' hright_t' (T.hUarc_open t i)
      (T.hUarc_W t i) hnoself' hΔ_in_tube (P.hr1_bounds a).1 hr1_lt_rcs
      (P.hγ1_cd t i) (P.hγ1_inj t i) (P.hγ1_imm t i) (P.hγ1_0 t i) (P.hγ1_1 t i) (P.hγ1_le t i)
      (Subset.trans (by rw [(P.hγfull_props t i).2.2.2.2]; exact subset_union_left) (T.hγfull_Uarc t i))
      (fun r hr1 hr2 => by
        apply T.hγfull_Uarc t i; rw [(P.hγfull_props t i).2.2.2.2]; right
        have hden : 0 < 1 - P.r₁ a := by linarith only [(P.hr1_bounds a).2.2.2]
        refine ⟨(r - P.r₁ a) / (1 - P.r₁ a), ⟨div_nonneg (by linarith only [hr1]) hden.le,
          (div_le_one hden).mpr (by linarith only [hr2])⟩, ?_⟩
        unfold v2AsmRadialRay; congr 1; field_simp [hden.ne']; ring)
  refine ⟨Φ_tot, fun x hx_t hx_tor => hΦ_fix x ?_ ?_, hΦ_clear⟩
  · rintro ⟨z, ⟨_, hzU, hz1, hz2⟩, rfl⟩
    rcases hx_t with hxV | hxR
    · have hin := T.hTube_in_V t i _ hzU hz1 _ hz2
      rw [← hC3_eq (P.a_h t i), euc2ProdToEuc4_euc4ToEuc2Prod] at hin
      exact hxV hin
    · let pz : StandardHandle :=
        (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz1⟩,
         ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz2⟩)
      have hpz : (C3 (j, side)).disc.extMap z = (C3 (j, side)).disc.framing pz := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]; exact (C3 (j, side)).disc.extMap_eq pz
      exact hxR ⟨pz, hpz.symm⟩
  · rintro ⟨w, ⟨hwW, _⟩, rfl⟩; exact hx_tor ((Q.hW_prop j).2.2.2.2.2.1 ⟨w, hwW, rfl⟩)

set_option maxHeartbeats 800000 in
/-- Step 8 isolated: clean per-cap push-off + full-framing thinning! -/
private lemma p1bStep3_symPushOff_finish
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (V_room : Set M) (hV_open : IsOpen V_room) (hV_K : Disjoint V_room K)
    (hV_S : S.toThickened.thickening \ Set.range b.map ⊆ V_room)
    {m : ℕ} {K_D : Fin m → Set M} {b_D : ∀ t : Fin m, FramedDiskBoundary M (K_D t)}
    (D : ∀ t : Fin m, SmoothCap4D (b_D t))
    (hD_self : ∀ t (x y : ClosedD2), x ≠ y →
      IsManifoldTransverseAt 4 (discCoreMap4D (D t).disc) (discCoreMap4D (D t).disc) x.1 y.1)
    (hD_disj_S : ∀ t, Disjoint (Set.range (D t).disc.core ∪ Set.range (b_D t).map) S.toThickened.thickening)
    (hV_KD : ∀ t, Disjoint V_room (K_D t))
    (hV_bD : ∀ t, Disjoint V_room (Set.range (b_D t).map))
    (P : P1BStep3SymPushOffPrep S V_room D)
    (T : P1BStep3ThinData P) :
    ∃ (Δ : SmoothCap4D b) (D' : ∀ t : Fin m, SmoothCap4D (b_D t)),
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
  classical
  let g := S.toThickened.genus
  let Idx := Fin g × Bool
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let C3 : ∀ a : Idx, SmoothCap4D (if a.2 then S.toThickened.basisB a.1 else S.toThickened.basisA a.1) :=
    fun a => (P.C2 a).thinNormal T.hρ_0 T.hρ_1 T.hr_0 T.hr_1
  have hC3_disj : ∀ a : Idx,
      Disjoint ((C3 a).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S.toThickened.thickening := fun a => (P.hC2_disj a).mono_left ((P.C2 a).thinNormal_open_subset _ _ _ _)
  have hC3_V : ∀ a : Idx,
      (C3 a).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_room := fun a =>
    ((P.C2 a).thinNormal_open_subset _ _ _ _).trans (P.hC2_V a)
  have hC3_col : ∀ a (p : StandardHandle), (1 + T.r_thin) / 2 ≤ ‖(p.1 : Euc2)‖ →
      (C3 a).disc.framing p = S.torusMap a.1 (extBasisModel4D a.2 (collarLinMap (P.Λ a) (handleToEuc4 p))) := by
    intro a p hp
    have hge_δ : 1 - P.δ a / 4 ≤ ‖(p.1 : Euc2)‖ := by have h1 := T.hr_δ a; linarith only [h1, hp, T.hr_1]
    have heq : (C3 a).disc.framing p = (P.C2 a).disc.framing p := by
      rw [← (C3 a).disc.extMap_eq p, ← (P.C2 a).disc.extMap_eq p]
      change (P.C2 a).disc.extMap (thinNormalMap4D T.ρ_thin T.r_thin (handleToEuc4 p)) = _
      rw [thinNormalMap4D_eq_id_of_ge T.hr_1 (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp)]
    rw [heq]; exact P.hC2_col a p hge_δ
  obtain ⟨Q⟩ := p1bStep3_symPushOff_contract S V_room hV_open hV_K hV_S D hD_disj_S P T C3 hC3_disj hC3_V hC3_col
  choose Φ_tot hΦtot_fix hΦtot_clear using fun t i =>
    p1bStep3_symPushOff_hitDiffeo S V_room D P T C3 (fun _ => rfl) hC3_disj hC3_col Q t i
  let Δ_set : Set M := Set.range Q.Δ.disc.framing
  have hΔ_cl : IsClosed Δ_set := (isCompact_range Q.Δ.disc.framing.continuous).isClosed
  have hKbox_cpt : ∀ t i, IsCompact (p1bStep3_Kbox P t i) := fun t i =>
    (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous).image
      (P.C2 (P.a_h t i)).disc.contMDiff_extMap.continuous
  have hD'_ex : ∀ t : Fin m, ∃ D_fin : SmoothCap4D (b_D t),
      Set.range D_fin.disc.framing ⊆ Set.range (D t).disc.framing ∪ (V_room \ Δ_set) ∧
      D_fin.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        ((D t).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪ (V_room \ Δ_set) ∧
      Disjoint (Set.range D_fin.disc.framing) Δ_set ∧
      (∀ u v : ClosedD2, u ≠ v →
        IsManifoldTransverseAt 4 (discCoreMap4D D_fin.disc) (discCoreMap4D D_fin.disc) u.1 v.1) := by
    intro t
    let Φ (i : Fin (P.m_hits t)) : SmoothDiffeo4D M := (P.Ψ_str t i).trans (Φ_tot t i)
    let O_fix (i : Fin (P.m_hits t)) : Set M := (p1bStep3_Kbox P t i)ᶜ ∩ T.U_out_tube t i ∩ Q.U_avoid_tor
    have hOfix_open : ∀ i, IsOpen (O_fix i) := fun i =>
      ((hKbox_cpt t i).isClosed.isOpen_compl.inter (T.hUout_open t i)).inter Q.hUav_open
    have hD_out_Δ : ∀ u : ClosedD2, (∀ i, P.r₀ t i / 4 ≤ ‖(u : Euc2) - (P.uD_h t i : Euc2)‖) →
        (D t).disc.core u ∉ Δ_set := by
      intro u hu hΔ
      rcases Q.hΔ_decomp hΔ with ((hbase | htor) | hA) | hB
      · exact Set.disjoint_left.mp (hD_disj_S t) (Or.inl ⟨u, rfl⟩) (by rw [S.thickening_eq]; exact Or.inl hbase)
      · rcases mem_iUnion.mp htor with ⟨l, wl, ⟨hwlW, _⟩, hwlEq⟩
        have hV : (D t).disc.core u ∈ Q.V_tor := hwlEq ▸ (Q.hW_prop l).2.2.2.2.2.1 ⟨wl, hwlW, rfl⟩
        exact Set.disjoint_left.mp Q.hVtor_Uav_disj hV (Q.hZext_Uav t (Or.inl ⟨u, rfl⟩))
      · rcases mem_iUnion.mp hA with ⟨l, hl⟩
        exact T.hC_off_Dfar (l, false) t ((C3 (l, false)).symBand_subset_range hl) ⟨u, mem_iInter.mpr hu, rfl⟩
      · rcases mem_iUnion.mp hB with ⟨l, hl⟩
        exact T.hC_off_Dfar (l, true) t ((C3 (l, true)).symBand_subset_range hl) ⟨u, mem_iInter.mpr hu, rfl⟩
    have hΦ_clear : ∀ i (u : ClosedD2), ‖(u : Euc2) - (P.uD_h t i : Euc2)‖ ≤ P.r₀ t i / 2 →
        Φ i ((D t).disc.core u) ∉ Δ_set := by
      intro i u hu
      change Φ_tot t i (P.Ψ_str t i ((D t).disc.core u)) ∉ Δ_set
      let a := P.a_h t i
      by_cases hfl : P.r_flat' t i ≤ ‖(u : Euc2) - (P.uD_h t i : Euc2)‖
      · set y := P.Ψ_str t i ((D t).disc.core u)
        have hy_ann : y ∈ p1bStep3_Kann P t i := ⟨(D t).disc.core u, ⟨u, ⟨hfl, hu⟩, rfl⟩, rfl⟩
        have hy_not_Vtor : y ∉ Q.V_tor := fun h =>
          Set.disjoint_left.mp Q.hVtor_Uav_disj h (Q.hKann_Uav t i hy_ann)
        have hy_not_C3 : ∀ b' : Idx, y ∉ Set.range (C3 b').disc.framing := fun b' hy =>
          T.hC_off_ann b' t i hy hy_ann
        rw [hΦtot_fix t i y (Or.inr (hy_not_C3 a)) hy_not_Vtor]
        intro hΔ
        rcases Q.hΔ_decomp hΔ with ((hbase | htor) | hA) | hB
        · exact Set.disjoint_left.mp (p1bStep3_Kann_disj P hD_disj_S t i) hy_ann
            (Or.inl (by rw [S.thickening_eq]; exact Or.inl hbase))
        · rcases mem_iUnion.mp htor with ⟨l, wl, ⟨hwlW, _⟩, hwlEq⟩
          exact hy_not_Vtor (hwlEq ▸ (Q.hW_prop l).2.2.2.2.2.1 ⟨wl, hwlW, rfl⟩)
        · rcases mem_iUnion.mp hA with ⟨l, hl⟩
          exact hy_not_C3 (l, false) ((C3 (l, false)).symBand_subset_range hl)
        · rcases mem_iUnion.mp hB with ⟨l, hl⟩
          exact hy_not_C3 (l, true) ((C3 (l, true)).symBand_subset_range hl)
      · push Not at hfl
        obtain ⟨w, hw_lt, hΨ_eq⟩ := P.hΨ_flat t i u hfl.le
        rw [hΨ_eq]
        by_cases hwρ : ‖w‖ ≤ T.ρ_thin
        · let w' : Euc2 := T.ρ_thin⁻¹ • w
          have hw'1 : ‖w'‖ ≤ 1 := by
            dsimp only [w']; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos T.hρ_0, inv_mul_le_iff₀ T.hρ_0, mul_one]
            exact hwρ
          have huC_le : ‖(P.uC_h t i : Euc2)‖ ≤ T.r_thin := by
            have h1 := P.hhit_uC_lt t i; have h2 := T.hr_δ a; have h3 := (P.hδΛ a).1; linarith only [h1, h2, h3]
          have hC3_eq : (C3 a).disc.extMap (euc2ProdToEuc4 (P.uC_h t i, w')) =
              (P.C2 a).disc.extMap (euc2ProdToEuc4 (P.uC_h t i, w)) := by
            change (P.C2 a).disc.extMap (thinNormalMap4D T.ρ_thin T.r_thin (euc2ProdToEuc4 (P.uC_h t i, w'))) = _
            rw [thinNormalMap4D_eq_scaleV4D_of_le T.hr_1 (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact huC_le)]
            unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            dsimp only [w']; rw [smul_smul, mul_inv_cancel₀ T.hρ_0.ne', one_smul]
          rw [← hC3_eq]; exact hΦtot_clear t i w' hw'1
        · push Not at hwρ
          set y := (P.C2 a).disc.extMap (euc2ProdToEuc4 (P.uC_h t i, w))
          have hy_fib : y ∈ p1bStep3_Kfib P t i :=
            ⟨_, ⟨(P.uC_h t i, w), ⟨rfl, mem_closedBall_zero_iff.mpr hw_lt.le⟩, rfl⟩, rfl⟩
          have hy_not_Vtor : y ∉ Q.V_tor := fun h =>
            Set.disjoint_left.mp Q.hVtor_Uav_disj h (Q.hKfib_Uav t i hy_fib)
          have hy_not_C3 : ∀ b' : Idx, y ∉ Set.range (C3 b').disc.framing := by
            intro b'; rintro ⟨p, hpEq⟩
            by_cases hba : b' = a
            · subst hba
              by_cases hpu : ‖(p.1 : Euc2) - (P.uC_h t i : Euc2)‖ < P.δ_u t i
              · have hp_box := P.hbox_prop t i p.1.1 (T.ρ_thin • p.2.1) hpu.le (by
                  rw [norm_smul, Real.norm_eq_abs, abs_of_pos T.hρ_0]
                  have h1 := mem_closedBall_zero_iff.mp p.2.2
                  have h2 := T.hρ_δw t i; have h3 := P.hδw'_le t i; nlinarith only [h1, h2, h3, T.hρ_0, P.hδw'0 t i])
                have hp_r : ‖(p.1 : Euc2)‖ ≤ T.r_thin := by
                  have h1 := T.hr_δ a; have h2 := (P.hδΛ a).1; linarith only [h1, h2, hp_box.2.1]
                have hfp : (C3 a).disc.framing p = (P.C2 a).disc.extMap (euc2ProdToEuc4 (p.1.1, T.ρ_thin • p.2.1)) := by
                  rw [(P.C2 a).thinNormal_framing_of_le T.hρ_0 T.hρ_1 T.hr_0 T.hr_1 p hp_r]; rfl
                have hw_box := P.hbox_prop t i (P.uC_h t i).1 w (by rw [sub_self, norm_zero]; exact (P.hδu0 t i).le)
                  (by linarith only [hw_lt, P.hδw'_le t i, P.hδw'0 t i])
                have hinvEq := congrArg (P.inv_loc t i) (hfp.symm.trans hpEq)
                rw [P.hWl_left t i _ hp_box.1, P.hWl_left t i _ hw_box.1] at hinvEq
                have hwEq : T.ρ_thin • p.2.1 = w :=
                  (Prod.mk.inj (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg euc4ToEuc2Prod hinvEq)).2
                have hwn : ‖w‖ ≤ T.ρ_thin := by
                  rw [← hwEq, norm_smul, Real.norm_eq_abs, abs_of_pos T.hρ_0]
                  nlinarith only [mem_closedBall_zero_iff.mp p.2.2, T.hρ_0]
                linarith only [hwn, hwρ]
              · exact T.hC_self_off_fib t i p (not_lt.mp hpu) (hpEq.symm ▸ hy_fib)
            · exact T.hC_off_fib t i b' hba ⟨p, hpEq⟩ hy_fib
          rw [hΦtot_fix t i y (Or.inr (hy_not_C3 a)) hy_not_Vtor]
          intro hΔ
          rcases Q.hΔ_decomp hΔ with ((hbase | htor) | hA) | hB
          · exact Set.disjoint_left.mp (P.hfib_disj t i) hy_fib
              (Or.inl (Or.inl (Or.inl (by rw [S.thickening_eq]; exact Or.inl hbase))))
          · rcases mem_iUnion.mp htor with ⟨l, wl, ⟨hwlW, _⟩, hwlEq⟩
            exact hy_not_Vtor (hwlEq ▸ (Q.hW_prop l).2.2.2.2.2.1 ⟨wl, hwlW, rfl⟩)
          · rcases mem_iUnion.mp hA with ⟨l, hl⟩
            exact hy_not_C3 (l, false) ((C3 (l, false)).symBand_subset_range hl)
          · rcases mem_iUnion.mp hB with ⟨l, hl⟩
            exact hy_not_C3 (l, true) ((C3 (l, true)).symBand_subset_range hl)
    obtain ⟨D_clean, _, hDc_rng, hDc_open, hDc_disj, hDc_self⟩ :=
      v2Asm_pushOff_singleCap_clean (D t) (hD_self t) Δ_set hΔ_cl V_room hV_open (hV_KD t) (hV_bD t)
        (fun i => (P.uD_h t i : Euc2)) (P.r₀ t) (P.hr0_pos t) (P.hr0_in t) (P.hr0_sep t)
        (P.hr0_V t) (P.hr0_nodp t) hD_out_Δ Φ O_fix hOfix_open
        (fun i u hu => ⟨⟨fun hbox => Set.disjoint_left.mp (P.hbox_disj_Dout t i) hbox ⟨u, hu, rfl⟩,
          T.hUout_sub t i ⟨u, hu, rfl⟩⟩, Q.hZext_Uav t (Or.inl ⟨u, rfl⟩)⟩)
        (fun i y hy => by
          change Φ_tot t i (P.Ψ_str t i y) = y
          rw [P.hΨ_out_box t i y hy.1.1]
          exact hΦtot_fix t i y (Or.inl (Set.disjoint_right.mp (T.hVtube_disj t i) hy.1.2))
            (fun hV => Set.disjoint_left.mp Q.hVtor_Uav_disj hV hy.2))
        (fun i y hy => by
          change Φ_tot t i (P.Ψ_str t i y) ∈ V_room
          by_contra hnot
          have h1 : P.Ψ_str t i y ∈ V_room := by
            by_contra hnot1
            have hEq : P.Ψ_str t i (P.Ψ_str t i y) = P.Ψ_str t i y := P.hΨ_out_V t i _ hnot1
            exact hnot1 (((P.Ψ_str t i).toHomeomorph.injective hEq).symm ▸ hy)
          have h3 : (Φ_tot t i) (Φ_tot t i (P.Ψ_str t i y)) = Φ_tot t i (P.Ψ_str t i y) :=
            hΦtot_fix t i _ (Or.inl fun hv => hnot (T.hVtube_V t i hv)) (fun hv => hnot (Q.hVtor_V hv))
          exact hnot (((Φ_tot t i).toHomeomorph.injective h3).symm ▸ h1))
        hΦ_clear
    have hDc_sub_compl : Set.range D_clean.disc.core ∪ Set.range (b_D t).map ⊆ Δ_setᶜ := by
      rintro y (hy | hy) hΔ
      · exact Set.disjoint_left.mp hDc_disj hy hΔ
      · rcases Q.hΔ_range_Vb hΔ with hV | hb
        · exact Set.disjoint_left.mp (hV_bD t) hV hy
        · exact Set.disjoint_left.mp (hD_disj_S t) (Or.inr hy) (S.toThickened.bdry_subset hb)
    obtain ⟨D_fin, hDf_disj, hDf_sub, hDf_open, hDf_cm, _, _⟩ :=
      D_clean.exists_thinning_into_open hΔ_cl.isOpen_compl hDc_sub_compl
    exact ⟨D_fin, hDf_sub.trans hDc_rng, hDf_open.trans hDc_open,
      disjoint_compl_left.mono_left hDf_disj, fun u v huv => by rw [hDf_cm]; exact hDc_self u v huv⟩
  choose D' hD'_rng hD'_open hD'_disj hD'_self using hD'_ex
  exact ⟨Q.Δ, D', Q.hΔ_open_V, Q.hΔ_range_Vb, ⟨Q.r_col_Δ, Q.hrcolΔ_lt, Q.hΔ_col⟩, hD'_rng, hD'_open, hD'_disj, hD'_self⟩

/-- **Symmetric Contraction with Simultaneous Multi-Cap Push-Off (`p1bStep3_symContract_with_pushOff_4d`)**:
Contracts a positive-genus smooth model surface stage `S : SmoothModelSurfaceStage4D b` with `2g`
caps `(C_A, C_B)` inside `V_room`, while pushing any finite family of self-transverse external caps
`D : ∀ t : Fin m, SmoothCap4D (b_D t)` completely off the contracted cap `Δ : SmoothCap4D b`
(full-framing disjoint!), keeping each `D' t` globally self-transverse and modifying `D t` ONLY
inside `V_room \ Set.range Δ.disc.framing`! -/
theorem p1bStep3_symContract_with_pushOff_4d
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
    {m : ℕ} {K_D : Fin m → Set M} {b_D : ∀ t : Fin m, FramedDiskBoundary M (K_D t)}
    (D : ∀ t : Fin m, SmoothCap4D (b_D t))
    (hD_self : ∀ t (x y : ClosedD2), x ≠ y →
      IsManifoldTransverseAt 4 (discCoreMap4D (D t).disc) (discCoreMap4D (D t).disc) x.1 y.1)
    (hD_disj_S : ∀ t, Disjoint (Set.range (D t).disc.core ∪ Set.range (b_D t).map) S.toThickened.thickening)
    (hV_KD : ∀ t, Disjoint V_room (K_D t))
    (hV_bD : ∀ t, Disjoint V_room (Set.range (b_D t).map)) :
    ∃ (Δ : SmoothCap4D b) (D' : ∀ t : Fin m, SmoothCap4D (b_D t)),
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
  obtain ⟨P⟩ := p1bStep3_symPushOff_prepare orient S C_A C_B hCA_disj hCB_disj
    V_room hV_open hV_K hV_S hV_CA hV_CB D hD_self hD_disj_S hV_bD
  obtain ⟨T⟩ := p1bStep3_symPushOff_get_thin S V_room hV_open hV_S D hD_disj_S P
  exact p1bStep3_symPushOff_finish S V_room hV_open hV_K hV_S D hD_self hD_disj_S hV_KD hV_bD P T

end MainSymContractPushOff

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_symContract_with_pushOff_4d
