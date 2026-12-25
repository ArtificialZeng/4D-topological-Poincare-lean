import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_SymPushOff_MultiSetup4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 2e-i): Multi-Surface Hit Isolation & Global Thinning
(`OAI_SwarmP1BDirect_Step1_SymPushOff_MultiThin4D`)

Executes Stages 4–6 of multi-surface symmetric push-off on top of `Step1MultiPrepData`:
- Isolates all core hits between every `D_tf β` and all `C_std c` into pairwise-disjoint interior balls,
- Builds per-hit straightening diffeomorphisms `Φ_str`, arc-tubes `(W_tube, inv_tube)`, and avoidance bounds,
- Computes a finite-minimum thinning scale `ρ_fin c ∈ (0, 1]` for every handle cap `c` yielding `C' c`
  with all per-hit, cross-cap, ball, and outside-core avoidance guarantees simultaneously satisfied!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

section MultiThinning

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

lemma step1_disc_extMap_core {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (x : ClosedD2) :
    C.disc.extMap (euc2ProdToEuc4 (x.1, 0)) = C.disc.core x :=
  C.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)

lemma step1_disc_extMap_fr {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (p : StandardHandle) :
    C.disc.extMap (euc2ProdToEuc4 (p.1.1, p.2.1)) = C.disc.framing p :=
  C.disc.extMap_eq p

lemma step1_thinNormal_framing_same_u
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {ρ r_thin : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hrt0 : 0 < r_thin) (hrt1 : r_thin < 1)
    (p : StandardHandle) :
    ∃ w' : ClosedD2,
      (C.thinNormal hρ0 hρ1 hrt0 hrt1).disc.framing p = C.disc.framing (p.1, w') := by
  let s : ℝ := thinNormalScale ρ r_thin ‖(p.1 : Euc2)‖
  have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
  have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
  have hw' : ‖s • (p.2 : Euc2)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    nlinarith only [hs0, hs1, mem_closedBall_zero_iff.mp p.2.2]
  refine ⟨⟨s • (p.2 : Euc2), mem_closedBall_zero_iff.mpr hw'⟩, ?_⟩
  rw [← (C.thinNormal hρ0 hρ1 hrt0 hrt1).disc.extMap_eq p, ← C.disc.extMap_eq]
  change C.disc.extMap (thinNormalMap4D ρ r_thin (handleToEuc4 p)) =
    C.disc.extMap (euc2ProdToEuc4 (p.1.1, s • p.2.1))
  unfold thinNormalMap4D handleToEuc4
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

lemma step1_thinNormal_framing_eq_of_ge
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {ρ r_thin : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hrt0 : 0 < r_thin) (hrt1 : r_thin < 1)
    {p : StandardHandle} (hge : (1 + r_thin) / 2 ≤ ‖(p.1 : Euc2)‖) :
    (C.thinNormal hρ0 hρ1 hrt0 hrt1).disc.framing p = C.disc.framing p := by
  rw [← (C.thinNormal hρ0 hρ1 hrt0 hrt1).disc.extMap_eq p, ← C.disc.extMap_eq p]
  change C.disc.extMap (thinNormalMap4D ρ r_thin (handleToEuc4 p)) = C.disc.extMap (handleToEuc4 p)
  rw [thinNormalMap4D_eq_id_of_ge hrt1 (by rw [euc4ToEuc2Prod_handleToEuc4]; exact hge)]

lemma step1_thinNormal_range_subset
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {ρ r_thin : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hrt0 : 0 < r_thin) (hrt1 : r_thin < 1) :
    Set.range (C.thinNormal hρ0 hρ1 hrt0 hrt1).disc.framing ⊆ Set.range C.disc.framing := by
  rintro _ ⟨p, rfl⟩
  obtain ⟨w', hw'⟩ := step1_thinNormal_framing_same_u C hρ0 hρ1 hrt0 hrt1 p
  exact ⟨(p.1, w'), hw'.symm⟩

lemma step1_thinNormal_open_subset
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {ρ r_thin : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hrt0 : 0 < r_thin) (hrt1 : r_thin < 1) :
    (C.thinNormal hρ0 hρ1 hrt0 hrt1).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨w', hw'⟩ := step1_thinNormal_framing_same_u C hρ0 hρ1 hrt0 hrt1 p
  exact ⟨(p.1, w'), hp, hw'.symm⟩

lemma step1_thinNormal_le_subset
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {ρ r_thin R : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hrt0 : 0 < r_thin) (hrt1 : r_thin < 1) :
    (C.thinNormal hρ0 hρ1 hrt0 hrt1).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ R} ⊆
      C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ R} := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨w', hw'⟩ := step1_thinNormal_framing_same_u C hρ0 hρ1 hrt0 hrt1 p
  exact ⟨(p.1, w'), hp, hw'.symm⟩

/-- Packaged output of Stages 4–6 on top of `P : Step1MultiPrepData`. -/
structure Step1MultiThinnedData
    {K : Set M} {A B : Type}
    {b_S : A → FramedDiskBoundary M K} {S : ∀ α : A, SmoothModelSurfaceStage4D (b_S α)}
    {V_S : A → Set M} {V_C : ∀ α : A, Fin (S α).toThickened.genus → Bool → Set M}
    {b_D : B → FramedDiskBoundary M K} {V_D : B → Set M} {Z_avoid : Set M}
    (P : Step1MultiPrepData S V_S V_C b_D V_D Z_avoid) where
  ρ_fin : (Σ α : A, Fin (S α).toThickened.genus × Bool) → ℝ
  hρ0 : ∀ c, 0 < ρ_fin c
  hρ1 : ∀ c, ρ_fin c ≤ 1
  m_hit : B → ℕ
  x_hit : ∀ β : B, Fin (m_hit β) → Euc2
  r_hit : B → ℝ
  c_hit : ∀ β : B, Fin (m_hit β) → (Σ α : A, Fin (S α).toThickened.genus × Bool)
  u_hit : ∀ β : B, Fin (m_hit β) → Euc2
  γ₁ : ∀ β : B, Fin (m_hit β) → ℝ → Euc2
  δ_u : ∀ β : B, Fin (m_hit β) → ℝ
  r_max : ∀ β : B, Fin (m_hit β) → ℝ
  Φ_str : ∀ β : B, Fin (m_hit β) → SmoothDiffeo4D M
  hr0 : ∀ β, 0 < r_hit β
  hx_in : ∀ β i, ‖x_hit β i‖ + 2 * r_hit β < 1
  hx_sep : ∀ β, Pairwise fun i j : Fin (m_hit β) => 2 * r_hit β + 2 * r_hit β < ‖x_hit β i - x_hit β j‖
  hx_VD : ∀ β i (u : ClosedD2), ‖(u : Euc2) - x_hit β i‖ ≤ 2 * r_hit β → (P.D_tf β).disc.core u ∈ V_D β
  hx_nodp : ∀ β i (u : ClosedD2), ‖(u : Euc2) - x_hit β i‖ ≤ 2 * r_hit β →
    ∀ v : ClosedD2, u ≠ v → (P.D_tf β).disc.core u ≠ (P.D_tf β).disc.core v
  hcu : ∀ β i, ‖u_hit β i‖ < 1 - P.δ (c_hit β i).1 (c_hit β i).2.1 (c_hit β i).2.2 ∧
    (P.D_tf β).disc.extMap (euc2ProdToEuc4 (x_hit β i, 0)) =
      (P.C_std (c_hit β i).1 (c_hit β i).2.1 (c_hit β i).2.2).disc.extMap (euc2ProdToEuc4 (u_hit β i, 0))
  hγ₁_cd : ∀ β i, ContDiff ℝ ∞ (γ₁ β i)
  hγ₁_inj : ∀ β i, Function.Injective (γ₁ β i)
  hγ₁_imm : ∀ β i t, deriv (γ₁ β i) t ≠ 0
  hγ₁_0 : ∀ β i, γ₁ β i 0 = u_hit β i
  hγ₁_1 : ∀ β i, γ₁ β i 1 = (1 - 7 * P.δ (c_hit β i).1 (c_hit β i).2.1 (c_hit β i).2.2 / 8) • torusAntiE0
  hγ₁_le : ∀ β i, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ₁ β i t‖ ≤ 1 - 7 * P.δ (c_hit β i).1 (c_hit β i).2.1 (c_hit β i).2.2 / 8
  hδu0 : ∀ β i, 0 < δ_u β i
  hrmax0 : ∀ β i, 0 < r_max β i
  hBstr_safe : ∀ β i,
    (P.C_std (c_hit β i).1 (c_hit β i).2.1 (c_hit β i).2.2).disc.extMap ''
      Metric.closedBall (euc2ProdToEuc4 (u_hit β i, 0)) (r_max β i) ⊆
      (V_D β ∪ ⋃ (α : A) (_ : (V_D β ∩ ((S α).toThickened.thickening ∪ V_S α ∪
        ⋃ (j : Fin (S α).toThickened.genus) (s : Bool), V_C α j s)).Nonempty),
          (P.V_tor α ∪ ⋃ (j : Fin (S α).toThickened.genus) (s : Bool), V_C α j s))
  hBstr_disj_Kout : ∀ β i,
    Disjoint
      ((P.C_std (c_hit β i).1 (c_hit β i).2.1 (c_hit β i).2.2).disc.extMap ''
        Metric.closedBall (euc2ProdToEuc4 (u_hit β i, 0)) (r_max β i))
      (discCoreMap4D (P.D_tf β).disc '' (ClosedD2 \ Metric.ball (x_hit β i) (r_hit β / 4)))
  hBstr_disj_BS : ∀ β i α,
    Disjoint
      ((P.C_std (c_hit β i).1 (c_hit β i).2.1 (c_hit β i).2.2).disc.extMap ''
        Metric.closedBall (euc2ProdToEuc4 (u_hit β i, 0)) (r_max β i))
      ((S α).toThickened.thickening ∪ closure (P.U_tor α))
  hStr_fix : ∀ β i y,
    y ∉ (P.C_std (c_hit β i).1 (c_hit β i).2.1 (c_hit β i).2.2).disc.extMap ''
      Metric.closedBall (euc2ProdToEuc4 (u_hit β i, 0)) (r_max β i) → Φ_str β i y = y
  hStr_pres : ∀ β i y,
    y ∈ (P.C_std (c_hit β i).1 (c_hit β i).2.1 (c_hit β i).2.2).disc.extMap ''
      Metric.closedBall (euc2ProdToEuc4 (u_hit β i, 0)) (r_max β i) →
    Φ_str β i y ∈ (P.C_std (c_hit β i).1 (c_hit β i).2.1 (c_hit β i).2.2).disc.extMap ''
      Metric.closedBall (euc2ProdToEuc4 (u_hit β i, 0)) (r_max β i)
  hStr_hit : ∀ β i (x : Euc2), ‖x - x_hit β i‖ ≤ r_hit β / 2 →
    let c₀ := c_hit β i
    let C' := (P.C_std c₀.1 c₀.2.1 c₀.2.2).thinNormal (r₀ := 1 - 3 * P.δ c₀.1 c₀.2.1 c₀.2.2 / 4) (hρ0 c₀) (hρ1 c₀)
      (by linarith [(P.hC_bounds c₀.1 c₀.2.1 c₀.2.2).2.1]) (by linarith [(P.hC_bounds c₀.1 c₀.2.1 c₀.2.2).1])
    Φ_str β i ((P.D_tf β).disc.extMap (euc2ProdToEuc4 (x, 0))) ∈ Set.range C'.disc.framing →
    ∃ w : Euc2, ‖w‖ ≤ 1 ∧
      Φ_str β i ((P.D_tf β).disc.extMap (euc2ProdToEuc4 (x, 0))) = C'.disc.extMap (euc2ProdToEuc4 (u_hit β i, w))
  hTube : ∀ β i,
    let c₀ := c_hit β i
    let C' := (P.C_std c₀.1 c₀.2.1 c₀.2.2).thinNormal (r₀ := 1 - 3 * P.δ c₀.1 c₀.2.1 c₀.2.2 / 4) (hρ0 c₀) (hρ1 c₀)
      (by linarith [(P.hC_bounds c₀.1 c₀.2.1 c₀.2.2).2.1]) (by linarith [(P.hC_bounds c₀.1 c₀.2.1 c₀.2.2).1])
    let A_arc := (γ₁ β i '' Set.Icc (0 : ℝ) 1) ∪
      ((fun r : ℝ => r • torusAntiE0) '' Set.Icc (1 - 7 * P.δ c₀.1 c₀.2.1 c₀.2.2 / 8) 1)
    ∃ (W_tube : Set Euc4) (inv_tube : M → Euc4),
      IsOpen W_tube ∧ IsOpen (C'.disc.extMap '' W_tube) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_tube (C'.disc.extMap '' W_tube) ∧
      (∀ z ∈ W_tube, inv_tube (C'.disc.extMap z) = z) ∧
      (∀ y ∈ C'.disc.extMap '' W_tube, C'.disc.extMap (inv_tube y) = y) ∧
      (∀ u ∈ Metric.thickening (δ_u β i) A_arc, ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 → euc2ProdToEuc4 (u, w) ∈ W_tube) ∧
      (∀ z ∈ W_tube, (euc4ToEuc2Prod z).1 ∈ Metric.thickening (δ_u β i) A_arc →
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → ∀ p : StandardHandle,
        C'.disc.extMap z = C'.disc.framing p → handleToEuc4 p = z)
  hAvoid_Kout : ∀ β i,
    let c₀ := c_hit β i
    let C' := (P.C_std c₀.1 c₀.2.1 c₀.2.2).thinNormal (r₀ := 1 - 3 * P.δ c₀.1 c₀.2.1 c₀.2.2 / 4) (hρ0 c₀) (hρ1 c₀)
      (by linarith [(P.hC_bounds c₀.1 c₀.2.1 c₀.2.2).2.1]) (by linarith [(P.hC_bounds c₀.1 c₀.2.1 c₀.2.2).1])
    let A_arc := (γ₁ β i '' Set.Icc (0 : ℝ) 1) ∪
      ((fun r : ℝ => r • torusAntiE0) '' Set.Icc (1 - 7 * P.δ c₀.1 c₀.2.1 c₀.2.2 / 8) 1)
    ∀ u ∈ Metric.thickening (δ_u β i) A_arc, ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 →
      C'.disc.extMap (euc2ProdToEuc4 (u, w)) ∉
        discCoreMap4D (P.D_tf β).disc '' (ClosedD2 \ Metric.ball (x_hit β i) (r_hit β / 4))
  hAvoid_otherC_tube : ∀ β i (c' : Σ α : A, Fin (S α).toThickened.genus × Bool),
    c' ≠ c_hit β i →
    let c₀ := c_hit β i
    let C' := (P.C_std c₀.1 c₀.2.1 c₀.2.2).thinNormal (r₀ := 1 - 3 * P.δ c₀.1 c₀.2.1 c₀.2.2 / 4) (hρ0 c₀) (hρ1 c₀)
      (by linarith [(P.hC_bounds c₀.1 c₀.2.1 c₀.2.2).2.1]) (by linarith [(P.hC_bounds c₀.1 c₀.2.1 c₀.2.2).1])
    let C'_oth := (P.C_std c'.1 c'.2.1 c'.2.2).thinNormal (r₀ := 1 - 3 * P.δ c'.1 c'.2.1 c'.2.2 / 4) (hρ0 c') (hρ1 c')
      (by linarith [(P.hC_bounds c'.1 c'.2.1 c'.2.2).2.1]) (by linarith [(P.hC_bounds c'.1 c'.2.1 c'.2.2).1])
    let A_arc := (γ₁ β i '' Set.Icc (0 : ℝ) 1) ∪
      ((fun r : ℝ => r • torusAntiE0) '' Set.Icc (1 - 7 * P.δ c₀.1 c₀.2.1 c₀.2.2 / 8) 1)
    ∀ u ∈ Metric.thickening (δ_u β i) A_arc, ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 →
      C'.disc.extMap (euc2ProdToEuc4 (u, w)) ∉ Set.range C'_oth.disc.framing
  hAvoid_ball_otherC : ∀ β i (c' : Σ α : A, Fin (S α).toThickened.genus × Bool),
    c' ≠ c_hit β i →
    let C'_oth := (P.C_std c'.1 c'.2.1 c'.2.2).thinNormal (r₀ := 1 - 3 * P.δ c'.1 c'.2.1 c'.2.2 / 4) (hρ0 c') (hρ1 c')
      (by linarith [(P.hC_bounds c'.1 c'.2.1 c'.2.2).2.1]) (by linarith [(P.hC_bounds c'.1 c'.2.1 c'.2.2).1])
    Disjoint (Set.range C'_oth.disc.framing)
      (((P.C_std (c_hit β i).1 (c_hit β i).2.1 (c_hit β i).2.2).disc.extMap ''
          Metric.closedBall (euc2ProdToEuc4 (u_hit β i, 0)) (r_max β i)) ∪
        (discCoreMap4D (P.D_tf β).disc '' Metric.closedBall (x_hit β i) (r_hit β / 2)))
  hAvoid_out_all : ∀ β (c : Σ α : A, Fin (S α).toThickened.genus × Bool),
    let C'_c := (P.C_std c.1 c.2.1 c.2.2).thinNormal (r₀ := 1 - 3 * P.δ c.1 c.2.1 c.2.2 / 4) (hρ0 c) (hρ1 c)
      (by linarith [(P.hC_bounds c.1 c.2.1 c.2.2).2.1]) (by linarith [(P.hC_bounds c.1 c.2.1 c.2.2).1])
    Disjoint (Set.range C'_c.disc.framing)
      (discCoreMap4D (P.D_tf β).disc '' (ClosedD2 \ ⋃ i : Fin (m_hit β), Metric.ball (x_hit β i) (r_hit β / 4)))

set_option maxHeartbeats 1200000 in
/-- Executes Stages 4–6 cleanly on top of `P : Step1MultiPrepData`. -/
theorem step1_multi_prep_stages456
    {K : Set M} {Z_avoid : Set M} (hZ_closed : IsClosed Z_avoid)
    {A B : Type}
    {b_S : A → FramedDiskBoundary M K} {S : ∀ α : A, SmoothModelSurfaceStage4D (b_S α)}
    {V_S : A → Set M} (hVS_Z : ∀ α, Disjoint (V_S α) Z_avoid)
    {V_C : ∀ α : A, Fin (S α).toThickened.genus → Bool → Set M}
    (hVC_open : ∀ α j s, IsOpen (V_C α j s))
    (hVC_Z : ∀ α j s, Disjoint (V_C α j s) Z_avoid)
    {b_D : B → FramedDiskBoundary M K} {V_D : B → Set M}
    (hVD_open : ∀ β, IsOpen (V_D β))
    (hVD_Z : ∀ β, Disjoint (V_D β) Z_avoid)
    (hVD_S : ∀ β α, Disjoint (V_D β) (S α).toThickened.thickening)
    (hVC_bdyD : ∀ α j s β, Disjoint (V_C α j s) (Set.range (b_D β).map))
    (hD_bdy_S : ∀ β α, Disjoint (Set.range (b_D β).map) (S α).toThickened.thickening)
    (hLF_S : LocallyFinite (fun α : A =>
      (S α).toThickened.thickening ∪ V_S α ∪ ⋃ (j : Fin (S α).toThickened.genus) (s : Bool), V_C α j s))
    (hLF_D : LocallyFinite (fun β : B => V_D β ∪ Set.range (b_D β).map))
    (P : Step1MultiPrepData S V_S V_C b_D V_D Z_avoid) :
    Nonempty (Step1MultiThinnedData P) := by
  classical
  let RoomS : A → Set M := fun α =>
    (S α).toThickened.thickening ∪ V_S α ∪ ⋃ (j : Fin (S α).toThickened.genus) (s : Bool), V_C α j s
  let IdxC := Σ α : A, Fin (S α).toThickened.genus × Bool
  let C_std : ∀ c : IdxC, SmoothCap4D (if c.2.2 = true then (S c.1).toThickened.basisB c.2.1
      else (S c.1).toThickened.basisA c.2.1) := fun c => P.C_std c.1 c.2.1 c.2.2
  let r_cl : IdxC → ℝ := fun c => 1 - P.δ c.1 c.2.1 c.2.2
  let r₁_c : IdxC → ℝ := fun c => 1 - 7 * P.δ c.1 c.2.1 c.2.2 / 8
  let r_th : IdxC → ℝ := fun c => 1 - 3 * P.δ c.1 c.2.1 c.2.2 / 4
  have hrcl0 : ∀ c : IdxC, 0 < r_cl c := fun c => by dsimp only [r_cl]; linarith [(P.hC_bounds c.1 c.2.1 c.2.2).2.1]
  have hrcl_r1 : ∀ c : IdxC, r_cl c < r₁_c c := fun c => by dsimp only [r_cl, r₁_c]; linarith [(P.hC_bounds c.1 c.2.1 c.2.2).1]
  have hr1_rth : ∀ c : IdxC, r₁_c c < r_th c := fun c => by dsimp only [r₁_c, r_th]; linarith [(P.hC_bounds c.1 c.2.1 c.2.2).1]
  have hrth1 : ∀ c : IdxC, r_th c < 1 := fun c => by dsimp only [r_th]; linarith [(P.hC_bounds c.1 c.2.1 c.2.2).1]
  have hCstd_sub_VC_Vtor : ∀ c : IdxC, Set.range (C_std c).disc.framing ⊆ V_C c.1 c.2.1 c.2.2 ∪ P.V_tor c.1 := by
    rintro ⟨α, j, s⟩ _ ⟨p, rfl⟩
    rcases step1_cap_range_subset_open_union_bdy (P.C_std α j s) ⟨p, rfl⟩ with hO | hB
    · exact P.hC_open α j s hO
    · right
      have htor : Set.range (if s = true then (S α).toThickened.basisB j else (S α).toThickened.basisA j).map ⊆
          (S α).torusMap j '' modelPuncturedTorus4D := by
        cases s
        · exact (S α).basisA_subset_bdry j |>.trans sdiff_subset
        · exact (S α).basisB_subset_bdry j |>.trans sdiff_subset
      rcases htor hB with ⟨w, hw, hwEq⟩
      exact P.hUtor_cl_sub α (subset_closure ((P.hWbig α j).2.2.2.2.2.1 ⟨w, (P.hWbig α j).2.1 hw, hwEq⟩))
  have hCstd_sub_R : ∀ c : IdxC, Set.range (C_std c).disc.framing ⊆ RoomS c.1 := fun ⟨α, j, s⟩ y hy => by
    rcases hCstd_sub_VC_Vtor ⟨α, j, s⟩ hy with hVC | hVt
    · exact Or.inr (mem_iUnion₂.mpr ⟨j, s, hVC⟩)
    · exact Or.inl (Or.inr (P.hVtor_sub α hVt))
  have hDtf_sub : ∀ β : B, Set.range (P.D_tf β).disc.framing ⊆ V_D β ∪ Set.range (b_D β).map := fun β =>
    (step1_cap_range_subset_open_union_bdy (P.D_tf β)).trans (union_subset_union_left _ (P.hD_open β))
  have hCstd_fin_hits : ∀ {L : Set M}, IsCompact L →
      {c : IdxC | (Set.range (C_std c).disc.framing ∩ L).Nonempty}.Finite := fun {L} hL => by
    have hA_fin : {α : A | (RoomS α ∩ L).Nonempty}.Finite := step1_locallyFinite_finite_hits hLF_S hL
    have hImg : (⋃ α ∈ {α : A | (RoomS α ∩ L).Nonempty},
        (fun p : Fin (S α).toThickened.genus × Bool => (⟨α, p⟩ : IdxC)) '' Set.univ).Finite :=
      hA_fin.biUnion fun α _ => Set.finite_univ.image _
    refine hImg.subset ?_
    rintro ⟨α, j, s⟩ ⟨y, hyC, hyL⟩
    exact mem_iUnion₂.mpr ⟨α, ⟨y, hCstd_sub_R ⟨α, j, s⟩ hyC, hyL⟩, (j, s), trivial, rfl⟩
  have hDtf_fin_hits : ∀ {L : Set M}, IsCompact L →
      {β : B | (Set.range (P.D_tf β).disc.framing ∩ L).Nonempty}.Finite := fun {L} hL =>
    (step1_locallyFinite_finite_hits hLF_D hL).subset fun β ⟨y, hyD, hyL⟩ => ⟨y, hDtf_sub β hyD, hyL⟩
  let AllBodyShell : Set M := ⋃ α : A, ((S α).toThickened.thickening ∪ closure (P.U_tor α))
  have hAllBS_cl : IsClosed AllBodyShell :=
    (hLF_S.subset fun α => union_subset (subset_union_left.trans subset_union_left)
      ((P.hUtor_cl_sub α).trans ((P.hVtor_sub α).trans (subset_union_right.trans subset_union_left)))).isClosed_iUnion
      fun α => (step1_isCompact_surfaceThickening (S α)).isClosed.union isClosed_closure
  have hAllBS_disj_D : ∀ β : B, Disjoint AllBodyShell (Set.range (P.D_tf β).disc.framing) := fun β =>
    disjoint_iUnion_left.mpr fun α => Disjoint.union_left
      (Disjoint.mono_right (hDtf_sub β) (Disjoint.union_right (hVD_S β α).symm (hD_bdy_S β α).symm))
      ((P.hVtor_disj_D α β).mono_left (P.hUtor_cl_sub α))
  let V_safe : B → Set M := fun β =>
    V_D β ∪ ⋃ (α : A) (_ : (V_D β ∩ RoomS α).Nonempty),
      (P.V_tor α ∪ ⋃ (j : Fin (S α).toThickened.genus) (s : Bool), V_C α j s)
  have hVsafe_open : ∀ β, IsOpen (V_safe β) := fun β =>
    (hVD_open β).union (isOpen_iUnion fun α => isOpen_iUnion fun _ =>
      (P.hVtor_open α).union (isOpen_iUnion fun j => isOpen_iUnion fun s => hVC_open α j s))
  -- Stage 4: Isolate all core hits of `D_tf β` against all `C_std c` in pairwise-disjoint balls.
  have hHitBalls_ex : ∀ β : B, ∃ (m : ℕ) (x : Fin m → Euc2) (r₀ : ℝ)
      (c_h : Fin m → IdxC) (u_h : Fin m → Euc2),
      0 < r₀ ∧ Function.Injective x ∧
      (∀ i, ‖x i‖ + 2 * r₀ < 1) ∧
      (Pairwise fun i j => 2 * r₀ + 2 * r₀ < ‖x i - x j‖) ∧
      (∀ i (u : ClosedD2), ‖(u : Euc2) - x i‖ ≤ 2 * r₀ → (P.D_tf β).disc.core u ∈ V_D β) ∧
      (∀ i (u : ClosedD2), ‖(u : Euc2) - x i‖ ≤ 2 * r₀ → ∀ v : ClosedD2, u ≠ v →
        (P.D_tf β).disc.core u ≠ (P.D_tf β).disc.core v) ∧
      (∀ i, ‖u_h i‖ < r_cl (c_h i) ∧
        (P.D_tf β).disc.extMap (euc2ProdToEuc4 (x i, 0)) = (C_std (c_h i)).disc.extMap (euc2ProdToEuc4 (u_h i, 0))) ∧
      (∀ (u : ClosedD2) (c : IdxC) (v : ClosedD2),
        (P.D_tf β).disc.core u = (C_std c).disc.core v →
        ∃ i : Fin m, (u : Euc2) = x i ∧ c = c_h i ∧ (v : Euc2) = u_h i) := fun β => by
    let H_hit : Set Euc2 := {x : Euc2 | ∃ (hx : x ∈ ClosedD2) (c : IdxC) (v : ClosedD2),
      (P.D_tf β).disc.core ⟨x, hx⟩ = (C_std c).disc.core v}
    let S_c : Set IdxC := {c : IdxC | (Set.range (C_std c).disc.framing ∩ Set.range (P.D_tf β).disc.framing).Nonempty}
    have hSc_fin : S_c.Finite := hCstd_fin_hits (step1_isCompact_capRange (P.D_tf β))
    have hH_fin : H_hit.Finite := by
      refine (hSc_fin.biUnion fun c _ => (P.hCD_fin c.1 c.2.1 c.2.2 β).image (fun p => (p.1 : Euc2))).subset ?_
      rintro x ⟨hx, c, v, hEq⟩
      have hcS : c ∈ S_c := ⟨(C_std c).disc.core v, (C_std c).disc.range_core_subset ⟨v, rfl⟩,
        (P.D_tf β).disc.range_core_subset ⟨⟨x, hx⟩, hEq⟩⟩
      exact mem_iUnion₂.mpr ⟨c, hcS, (⟨x, hx⟩, v), hEq, rfl⟩
    let F_dp : Set Euc2 := (fun p : ClosedD2 × ClosedD2 => (p.1 : Euc2)) ''
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (P.D_tf β).disc.core p.1 = (P.D_tf β).disc.core p.2}
    have hFdp_fin : F_dp.Finite := (P.hD_self_fin β).image _
    let O_D : Set Euc2 := (discCoreMap4D (P.D_tf β).disc) ⁻¹' V_D β
    have hOD_open : IsOpen O_D := (hVD_open β).preimage
      ((P.D_tf β).disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)))
    have hH_open : ∀ x ∈ H_hit, ‖x‖ < 1 := by
      rintro x ⟨hx, c, v, hEq⟩
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp hx) fun hx1 => ?_
      let q : attachingRegion := ⟨(⟨x, hx⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hx1⟩
      have hmem : (C_std c).disc.core v ∈ Set.range (b_D β).map := ⟨q, ((P.D_tf β).disc.agrees_boundary q).symm.trans hEq⟩
      rcases hCstd_sub_VC_Vtor c ((C_std c).disc.range_core_subset ⟨v, rfl⟩) with hVC | hVt
      · exact Set.disjoint_left.mp (hVC_bdyD c.1 c.2.1 c.2.2 β) hVC hmem
      · exact Set.disjoint_left.mp (P.hVtor_disj_D c.1 β) hVt ((P.D_tf β).disc.range_core_subset ⟨⟨x, hx⟩, hEq⟩)
    have hH_OD : H_hit ⊆ O_D := by
      rintro x ⟨hx, c, v, hEq⟩
      show (P.D_tf β).disc.extMap (euc2ProdToEuc4 (x, 0)) ∈ V_D β
      rw [step1_disc_extMap_core (P.D_tf β) ⟨x, hx⟩]
      exact P.hD_open β ⟨(⟨x, hx⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr (hH_open x ⟨hx, c, v, hEq⟩), rfl⟩
    have hHF_disj : Disjoint H_hit F_dp := by
      rw [Set.disjoint_left]; rintro x ⟨hx, c, v, hEq⟩ ⟨⟨x', y'⟩, ⟨hne, hEq'⟩, rfl⟩
      exact P.hNoTriple_Dself c β x' y' v (by convert hEq using 2) hne hEq'
    obtain ⟨m, x, r₀, hr₀0, hx_inj, hx_rng, hx_in, hx_sep, hx_OD, hx_noF⟩ :=
      step1_finite_hit_balls hH_fin hFdp_fin hOD_open hH_open hH_OD hHF_disj
    have hcu_ex : ∀ i : Fin m, ∃ (c : IdxC) (u : Euc2), ‖u‖ < r_cl c ∧
        (P.D_tf β).disc.extMap (euc2ProdToEuc4 (x i, 0)) = (C_std c).disc.extMap (euc2ProdToEuc4 (u, 0)) := fun i => by
      have hiH : x i ∈ H_hit := hx_rng ▸ ⟨i, rfl⟩
      rcases hiH with ⟨hx, c, v, hEq⟩
      have hv_lt : ‖(v : Euc2)‖ < r_cl c := by
        by_contra hge; push Not at hge
        exact Set.disjoint_left.mp (P.hC_col_disj_D c.1 c.2.1 c.2.2 β)
          ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩
          ((P.D_tf β).disc.range_core_subset ⟨⟨x i, hx⟩, hEq⟩)
      refine ⟨c, v.1, hv_lt, ?_⟩
      rw [step1_disc_extMap_core (P.D_tf β) ⟨x i, hx⟩, step1_disc_extMap_core (C_std c) v]
      exact hEq
    choose c_h u_h hcu using hcu_ex
    refine ⟨m, x, r₀, c_h, u_h, hr₀0, hx_inj, hx_in, hx_sep, ?_, ?_, hcu, ?_⟩
    · intro i u hu
      have h1 : discCoreMap4D (P.D_tf β).disc u.1 ∈ V_D β := hx_OD i (mem_closedBall_iff_norm.mpr hu)
      rwa [show discCoreMap4D (P.D_tf β).disc u.1 = (P.D_tf β).disc.core u from
        step1_disc_extMap_core (P.D_tf β) u] at h1
    · intro i u hu v huv hEq
      exact Set.disjoint_left.mp (hx_noF i) (mem_closedBall_iff_norm.mpr hu) ⟨(u, v), ⟨huv, hEq⟩, rfl⟩
    · intro u c v hEq
      have huH : (u : Euc2) ∈ H_hit := ⟨u.2, c, v, hEq⟩
      rcases (Set.ext_iff.mp hx_rng u.1).mpr huH with ⟨i, hi⟩
      have hEq_i : (P.D_tf β).disc.core u = (C_std (c_h i)).disc.core
          ⟨u_h i, mem_closedBall_zero_iff.mpr (by linarith [(hcu i).1, (P.hC_bounds (c_h i).1 (c_h i).2.1 (c_h i).2.2).1])⟩ := by
        have h1 := (hcu i).2
        rw [hi] at h1
        rw [← step1_disc_extMap_core (P.D_tf β) u, ← step1_disc_extMap_core (C_std (c_h i)) ⟨u_h i, _⟩]
        exact h1
      by_contra hnot
      have hne : (c_h i, (⟨u_h i, mem_closedBall_zero_iff.mpr (by linarith [(hcu i).1, (P.hC_bounds (c_h i).1 (c_h i).2.1 (c_h i).2.2).1])⟩ : ClosedD2)) ≠ (c, v) := by
        intro h; apply hnot; refine ⟨i, hi.symm, (Prod.mk.inj h).1.symm, (congrArg Subtype.val (Prod.mk.inj h).2).symm⟩
      exact P.hNoTriple_CDC (c_h i) c β u _ v hEq_i hne hEq
  choose m_hit x_hit r_hit c_hit u_hit hr_hit0 _ hx_in hx_sep hx_VD hx_nodp hcu_hit hHit_uniq using hHitBalls_ex
  -- Stage 5a: Per-hit straightening, arc-tube, closed-avoidance, and overlapping-cap-avoidance!
  let OvC (c : IdxC) : Set IdxC := {c' : IdxC | c' ≠ c ∧
    (Set.range (C_std c').disc.framing ∩ Set.range (C_std c).disc.framing).Nonempty}
  have hOvC_fin : ∀ c : IdxC, (OvC c).Finite := fun c =>
    (hCstd_fin_hits (step1_isCompact_capRange (C_std c))).subset fun _ h => h.2
  let CoreCol (c : IdxC) : Set M :=
    Set.range (C_std c).disc.core ∪
      (C_std c).disc.framing '' {p : StandardHandle | r_cl c ≤ ‖(p.1 : Euc2)‖}
  have hCoreCol_cpt : ∀ c : IdxC, IsCompact (CoreCol c) := fun c => by
    let _ : CompactSpace StandardHandle := inferInstance
    exact (step1_isCompact_capCore (C_std c)).union
      (((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact).image
        (C_std c).disc.framing.continuous)
  have hHitPrep_ex : ∀ (β : B) (i : Fin (m_hit β)),
      let c₀ := c_hit β i
      let K_out : Set M := discCoreMap4D (P.D_tf β).disc '' (ClosedD2 \ Metric.ball (x_hit β i) (r_hit β / 4))
      let Z_cl : Set M := Z_avoid ∪ K_out
      let Z_oth : Set M := ⋃ (c' : IdxC) (_ : c' ∈ OvC c₀), CoreCol c'
      ∃ (γ₁ : ℝ → Euc2) (δ_u r_max ρ_hit : ℝ) (Φ_str : SmoothDiffeo4D M),
        ContDiff ℝ ∞ γ₁ ∧ Function.Injective γ₁ ∧ (∀ t : ℝ, deriv γ₁ t ≠ 0) ∧
        γ₁ 0 = u_hit β i ∧ γ₁ 1 = r₁_c c₀ • torusAntiE0 ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ₁ t‖ ≤ r₁_c c₀) ∧
        0 < δ_u ∧ 0 < r_max ∧ ‖u_hit β i‖ + r_max < r_th c₀ ∧ 0 < ρ_hit ∧ ρ_hit ≤ 1 ∧
        (C_std c₀).disc.extMap '' Metric.closedBall (euc2ProdToEuc4 (u_hit β i, 0)) r_max ⊆
          V_safe β ∩ (Z_cl ∪ AllBodyShell ∪ Z_oth)ᶜ ∧
        (∀ y ∉ (C_std c₀).disc.extMap '' Metric.closedBall (euc2ProdToEuc4 (u_hit β i, 0)) r_max, Φ_str y = y) ∧
        (∀ y ∈ (C_std c₀).disc.extMap '' Metric.closedBall (euc2ProdToEuc4 (u_hit β i, 0)) r_max,
          Φ_str y ∈ (C_std c₀).disc.extMap '' Metric.closedBall (euc2ProdToEuc4 (u_hit β i, 0)) r_max) ∧
        (∀ {ρ : ℝ} (hρ0 : 0 < ρ), ρ ≤ ρ_hit → ∀ (hρ1 : ρ ≤ 1),
          let C' := (C_std c₀).thinNormal hρ0 hρ1 ((hrcl0 c₀).trans ((hrcl_r1 c₀).trans (hr1_rth c₀))) (hrth1 c₀)
          (∀ x : Euc2, ‖x - x_hit β i‖ ≤ r_hit β / 2 →
            Φ_str ((P.D_tf β).disc.extMap (euc2ProdToEuc4 (x, 0))) ∈ Set.range C'.disc.framing →
            ∃ w : Euc2, ‖w‖ ≤ 1 ∧
              Φ_str ((P.D_tf β).disc.extMap (euc2ProdToEuc4 (x, 0))) = C'.disc.extMap (euc2ProdToEuc4 (u_hit β i, w))) ∧
          (∃ (W_tube : Set Euc4) (inv_tube : M → Euc4),
            IsOpen W_tube ∧ IsOpen (C'.disc.extMap '' W_tube) ∧
            ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_tube (C'.disc.extMap '' W_tube) ∧
            (∀ z ∈ W_tube, inv_tube (C'.disc.extMap z) = z) ∧
            (∀ y ∈ C'.disc.extMap '' W_tube, C'.disc.extMap (inv_tube y) = y) ∧
            (∀ u ∈ Metric.thickening δ_u ((γ₁ '' Set.Icc (0 : ℝ) 1) ∪
                ((fun r : ℝ => r • torusAntiE0) '' Set.Icc (r₁_c c₀) 1)),
              ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 → euc2ProdToEuc4 (u, w) ∈ W_tube) ∧
            (∀ z ∈ W_tube, (euc4ToEuc2Prod z).1 ∈ Metric.thickening δ_u ((γ₁ '' Set.Icc (0 : ℝ) 1) ∪
                ((fun r : ℝ => r • torusAntiE0) '' Set.Icc (r₁_c c₀) 1)) →
              ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → ∀ p : StandardHandle,
              C'.disc.extMap z = C'.disc.framing p → handleToEuc4 p = z)) ∧
          (∀ u ∈ Metric.thickening δ_u ((γ₁ '' Set.Icc (0 : ℝ) 1) ∪
              ((fun r : ℝ => r • torusAntiE0) '' Set.Icc (r₁_c c₀) 1)),
            ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 → C'.disc.extMap (euc2ProdToEuc4 (u, w)) ∉ Z_cl) ∧
          (∀ (c' : IdxC) (_ : c' ∈ OvC c₀) {ρ_q : ℝ} (hρq0 : 0 < ρ_q), ρ_q ≤ ρ_hit → ∀ (hρq1 : ρ_q ≤ 1),
            ∀ u ∈ Metric.thickening δ_u ((γ₁ '' Set.Icc (0 : ℝ) 1) ∪
                ((fun r : ℝ => r • torusAntiE0) '' Set.Icc (r₁_c c₀) 1)),
              ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 →
              C'.disc.extMap (euc2ProdToEuc4 (u, w)) ∉
                Set.range ((C_std c').thinNormal hρq0 hρq1
                  ((hrcl0 c').trans ((hrcl_r1 c').trans (hr1_rth c'))) (hrth1 c')).disc.framing)) := by
    intro β i; dsimp only
    let c₀ := c_hit β i
    let K_out : Set M := discCoreMap4D (P.D_tf β).disc '' (ClosedD2 \ Metric.ball (x_hit β i) (r_hit β / 4))
    have hKout_cl : IsClosed K_out :=
      (((isCompact_closedBall (0 : Euc2) 1).diff Metric.isOpen_ball).image
        ((P.D_tf β).disc.contMDiff_extMap.continuous.comp
          (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)))).isClosed
    let Z_cl : Set M := Z_avoid ∪ K_out
    have hZcl_cl : IsClosed Z_cl := hZ_closed.union hKout_cl
    let Z_oth : Set M := ⋃ (c' : IdxC) (_ : c' ∈ OvC c₀), CoreCol c'
    have hZoth_cl : IsClosed Z_oth :=
      (hOvC_fin c₀).isClosed_biUnion fun c' _ => (hCoreCol_cpt c').isClosed
    let Ω_hit : Set M := V_safe β ∩ (Z_cl ∪ AllBodyShell ∪ Z_oth)ᶜ
    have hΩ_open : IsOpen Ω_hit := (hVsafe_open β).inter ((hZcl_cl.union hAllBS_cl).union hZoth_cl).isOpen_compl
    have hx_lt1 : ‖x_hit β i‖ < 1 := by linarith [hx_in β i, hr_hit0 β]
    have hx_D2 : x_hit β i ∈ ClosedD2 := mem_closedBall_zero_iff.mpr hx_lt1.le
    have hu_D2 : u_hit β i ∈ ClosedD2 := mem_closedBall_zero_iff.mpr
      (by linarith [(hcu_hit β i).1, (P.hC_bounds c₀.1 c₀.2.1 c₀.2.2).1])
    have hHit_core : (P.D_tf β).disc.core ⟨x_hit β i, hx_D2⟩ = (C_std c₀).disc.core ⟨u_hit β i, hu_D2⟩ := by
      rw [← step1_disc_extMap_core (P.D_tf β) ⟨x_hit β i, hx_D2⟩, ← step1_disc_extMap_core (C_std c₀) ⟨u_hit β i, hu_D2⟩]
      exact (hcu_hit β i).2
    have hHit_in_VD : (C_std c₀).disc.extMap (euc2ProdToEuc4 (u_hit β i, 0)) ∈ V_D β := by
      rw [← (hcu_hit β i).2, step1_disc_extMap_core (P.D_tf β) ⟨x_hit β i, hx_D2⟩]
      exact hx_VD β i ⟨x_hit β i, hx_D2⟩ (by rw [sub_self, norm_zero]; exact mul_nonneg (by norm_num) (hr_hit0 β).le)
    have hHit_Ω : (C_std c₀).disc.extMap (euc2ProdToEuc4 (u_hit β i, 0)) ∈ Ω_hit := by
      refine ⟨Or.inl hHit_in_VD, ?_⟩
      rintro (((hZ | hKout) | hBS) | hOth)
      · exact Set.disjoint_left.mp (hVD_Z β) hHit_in_VD hZ
      · rcases hKout with ⟨x', hx', hx'Eq⟩
        have hne : (⟨x', hx'.1⟩ : ClosedD2) ≠ ⟨x_hit β i, hx_D2⟩ := fun h => hx'.2 <| by
          rw [show x' = x_hit β i from congrArg Subtype.val h]; exact Metric.mem_ball_self (div_pos (hr_hit0 β) (by norm_num))
        have hEq' : (P.D_tf β).disc.core ⟨x', hx'.1⟩ = (C_std c₀).disc.core ⟨u_hit β i, hu_D2⟩ := by
          rw [← step1_disc_extMap_core (P.D_tf β) ⟨x', hx'.1⟩, ← step1_disc_extMap_core (C_std c₀) ⟨u_hit β i, hu_D2⟩]
          exact hx'Eq
        exact P.hNoTriple_DDC c₀ β ⟨x_hit β i, hx_D2⟩ ⟨x', hx'.1⟩ ⟨u_hit β i, hu_D2⟩ hHit_core hne.symm hEq'
      · exact Set.disjoint_left.mp (hAllBS_disj_D β) hBS
          (by rw [← (hcu_hit β i).2, step1_disc_extMap_core (P.D_tf β) ⟨x_hit β i, hx_D2⟩]
              exact (P.D_tf β).disc.range_core_subset ⟨_, rfl⟩)
      · rcases mem_iUnion₂.mp hOth with ⟨c', hc'ov, hcore | hcol⟩
        · rcases hcore with ⟨v, hv⟩
          have hEq' : (P.D_tf β).disc.core ⟨x_hit β i, hx_D2⟩ = (C_std c').disc.core v := by
            rw [hHit_core, ← step1_disc_extMap_core (C_std c₀) ⟨u_hit β i, hu_D2⟩]
            exact hv.symm
          exact P.hNoTriple_CDC c₀ c' β ⟨x_hit β i, hx_D2⟩ ⟨u_hit β i, hu_D2⟩ v hHit_core
            (fun h => hc'ov.1 (Prod.mk.inj h).1.symm) hEq'
        · exact Set.disjoint_left.mp (P.hC_col_disj_D c'.1 c'.2.1 c'.2.2 β) hcol
            (by rw [← (hcu_hit β i).2, step1_disc_extMap_core (P.D_tf β) ⟨x_hit β i, hx_D2⟩]
                exact (P.D_tf β).disc.range_core_subset ⟨_, rfl⟩)
    let F_self : Set Euc2 := (fun p : ClosedD2 × ClosedD2 => (p.1 : Euc2)) ''
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (C_std c₀).disc.core p.1 = (C_std c₀).disc.core p.2}
    have hFself_fin : F_self.Finite := (P.hC_self_fin c₀.1 c₀.2.1 c₀.2.2).image _
    have hu₀_Fself : u_hit β i ∉ F_self := by
      rintro ⟨⟨u₁, u₂⟩, ⟨hne, hEq⟩, hu1⟩
      have h1 : (P.D_tf β).disc.core ⟨x_hit β i, hx_D2⟩ = (C_std c₀).disc.core u₁ := by
        rw [hHit_core]; congr 1; exact Subtype.ext hu1.symm
      exact P.hNoTriple_CDC c₀ c₀ β ⟨x_hit β i, hx_D2⟩ u₁ u₂ h1 (fun h => hne (Prod.mk.inj h).2) (h1.trans hEq)
    let F_Z : Set Euc2 := (fun p : ClosedD2 × ClosedD2 => (p.2 : Euc2)) ''
      {p : ClosedD2 × ClosedD2 | (p.1 : Euc2) ∉ Metric.ball (x_hit β i) (r_hit β / 4) ∧
        (P.D_tf β).disc.core p.1 = (C_std c₀).disc.core p.2}
    have hFZ_fin : F_Z.Finite := ((P.hCD_fin c₀.1 c₀.2.1 c₀.2.2 β).subset fun _ h => (by exact h.2)).image _
    have hu₀_FZ : u_hit β i ∉ F_Z := by
      rintro ⟨⟨x', u'⟩, ⟨hx'out, hEq⟩, hu'⟩
      have hne : (⟨x_hit β i, hx_D2⟩ : ClosedD2) ≠ x' := fun h => hx'out <| by
        rw [show x'.1 = x_hit β i from congrArg Subtype.val h.symm]; exact Metric.mem_ball_self (div_pos (hr_hit0 β) (by norm_num))
      have hEq' : (P.D_tf β).disc.core x' = (C_std c₀).disc.core ⟨u_hit β i, hu_D2⟩ := by
        rw [hEq]; congr 1; exact Subtype.ext hu'
      exact P.hNoTriple_DDC c₀ β ⟨x_hit β i, hx_D2⟩ x' ⟨u_hit β i, hu_D2⟩ hHit_core hne hEq'
    let sOv : Finset IdxC := (hOvC_fin c₀).toFinset
    let n_oth : ℕ := sOv.card
    let eOv : Fin n_oth ≃ sOv := (Fintype.equivFinOfCardEq (by simp [n_oth])).symm
    let c_o : Fin n_oth → IdxC := fun q => (eOv q).1
    have hco_ov : ∀ q, c_o q ∈ OvC c₀ := fun q => (hOvC_fin c₀).mem_toFinset.mp (eOv q).2
    let F_oth : Fin n_oth → Set Euc2 := fun q => (fun p : ClosedD2 × ClosedD2 => (p.1 : Euc2)) ''
      {p : ClosedD2 × ClosedD2 | (C_std c₀).disc.core p.1 = (C_std (c_o q)).disc.core p.2}
    obtain ⟨γ₁, δ_u, r_max, ρ_hit, Φ_str, hγ1, hγ2, hγ3, hγ4, hγ5, hγ6, hδu0, hrmax0, hurm, hρh0, hρh1,
      hBstr_Ω, hStr_fix, hStr_pres, hPrep⟩ :=
      step1_single_hit_prep (C_std c₀) (P.D_tf β) (hrcl0 c₀) (hrcl_r1 c₀) (hr1_rth c₀) (hrth1 c₀)
        (P.hC_col_inj c₀.1 c₀.2.1 c₀.2.2) (P.hC_col_disj_in c₀.1 c₀.2.1 c₀.2.2)
        (hcu_hit β i).1 hx_lt1 (hcu_hit β i).2
        (P.hCD_tr c₀.1 c₀.2.1 c₀.2.2 β ⟨x_hit β i, hx_D2⟩ ⟨u_hit β i, hu_D2⟩)
        (fun x hx hne y hy hEq => by
          have hxD2 : x ∈ ClosedD2 := mem_closedBall_zero_iff.mpr <| by
            have h1 : ‖x - x_hit β i‖ ≤ r_hit β / 2 := mem_closedBall_iff_norm.mp hx
            have htri : ‖x‖ ≤ ‖x_hit β i‖ + ‖x - x_hit β i‖ := by simpa [add_sub_cancel] using norm_add_le (x_hit β i) (x - x_hit β i)
            linarith [hx_in β i, hr_hit0 β]
          have hEq' : (P.D_tf β).disc.core ⟨x, hxD2⟩ = (C_std c₀).disc.core ⟨y, hy⟩ := by
            rw [← step1_disc_extMap_core (P.D_tf β) ⟨x, hxD2⟩, ← step1_disc_extMap_core (C_std c₀) ⟨y, hy⟩]
            exact hEq
          obtain ⟨j, hj, -, -⟩ := hHit_uniq β ⟨x, hxD2⟩ c₀ ⟨y, hy⟩ hEq'
          by_cases hji : j = i
          · subst hji; exact hne hj
          · have hsep := hx_sep β hji
            have h1 : ‖x - x_hit β i‖ ≤ r_hit β / 2 := mem_closedBall_iff_norm.mp hx
            dsimp only at hj; rw [hj] at h1; linarith [hr_hit0 β])
        (fun x hx p hp hEq => by
          have hxD2 : x ∈ ClosedD2 := mem_closedBall_zero_iff.mpr <| by
            have h1 : ‖x - x_hit β i‖ ≤ r_hit β / 2 := mem_closedBall_iff_norm.mp hx
            have htri : ‖x‖ ≤ ‖x_hit β i‖ + ‖x - x_hit β i‖ := by simpa [add_sub_cancel] using norm_add_le (x_hit β i) (x - x_hit β i)
            linarith [hx_in β i, hr_hit0 β]
          exact Set.disjoint_left.mp (P.hC_col_disj_D c₀.1 c₀.2.1 c₀.2.2 β) ⟨p, hp, rfl⟩
            ⟨(⟨x, hxD2⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
              (step1_disc_extMap_core (P.D_tf β) ⟨x, hxD2⟩).symm.trans hEq⟩)
        hFself_fin hu₀_Fself
        (fun _ ⟨⟨u₁, u₂⟩, ⟨hne, hEq⟩, huEq⟩ => huEq ▸ (P.hC_self_in c₀.1 c₀.2.1 c₀.2.2 u₁ u₂ hne hEq).1)
        (fun u hu y hy hne hEq => ⟨(⟨u, hu⟩, ⟨y, hy⟩), ⟨fun h => hne (congrArg Subtype.val h), by
          rw [← step1_disc_extMap_core (C_std c₀) ⟨u, hu⟩, ← step1_disc_extMap_core (C_std c₀) ⟨y, hy⟩]
          exact hEq⟩, rfl⟩)
        hZcl_cl hFZ_fin hu₀_FZ
        (fun _ ⟨⟨x', u'⟩, ⟨_, hEq⟩, huEq⟩ => by
          rw [← huEq]; by_contra hge; push Not at hge
          exact Set.disjoint_left.mp (P.hC_col_disj_D c₀.1 c₀.2.1 c₀.2.2 β)
            ⟨(u', ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩
            ((P.D_tf β).disc.range_core_subset ⟨x', hEq⟩))
        (fun u hu hmem => by
          rcases hmem with hZ | ⟨x', hx', hx'Eq⟩
          · exfalso
            have h1 : (C_std c₀).disc.framing (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ Z_avoid := by
              rw [← step1_disc_extMap_fr (C_std c₀)]; exact hZ
            rcases hCstd_sub_VC_Vtor c₀ ⟨_, rfl⟩ with hVC | hVt
            · exact Set.disjoint_left.mp (hVC_Z c₀.1 c₀.2.1 c₀.2.2) hVC h1
            · exact Set.disjoint_left.mp (hVS_Z c₀.1) (P.hVtor_sub c₀.1 hVt) h1
          · refine ⟨(⟨x', hx'.1⟩, ⟨u, hu⟩), ⟨hx'.2, ?_⟩, rfl⟩
            rw [← step1_disc_extMap_core (P.D_tf β) ⟨x', hx'.1⟩, ← step1_disc_extMap_core (C_std c₀) ⟨u, hu⟩]
            exact hx'Eq)
        (fun u hu hrc w hw hmem => by
          let p : StandardHandle := (⟨u, hu⟩, ⟨w, hw⟩)
          have hpEq : (C_std c₀).disc.extMap (euc2ProdToEuc4 (u, w)) = (C_std c₀).disc.framing p :=
            step1_disc_extMap_fr (C_std c₀) p
          rw [hpEq] at hmem
          rcases hmem with hZ | ⟨x', hx', hx'Eq⟩
          · exact Set.disjoint_left.mp (P.hC_col_disj_Z c₀.1 c₀.2.1 c₀.2.2) ⟨p, hrc, rfl⟩ hZ
          · exact Set.disjoint_left.mp (P.hC_col_disj_D c₀.1 c₀.2.1 c₀.2.2 β) ⟨p, hrc, rfl⟩
              ⟨(⟨x', hx'.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
                (step1_disc_extMap_core (P.D_tf β) ⟨x', hx'.1⟩).symm.trans hx'Eq⟩)
        hΩ_open hHit_Ω
        (fun q => if (c_o q).2.2 = true then (S (c_o q).1).toThickened.basisB (c_o q).2.1
          else (S (c_o q).1).toThickened.basisA (c_o q).2.1)
        (fun q => C_std (c_o q)) (fun q => r_cl (c_o q)) (fun q => r_th (c_o q))
        (fun q => hrcl0 (c_o q)) (fun q => (hrcl_r1 (c_o q)).trans (hr1_rth (c_o q))) (fun q => hrth1 (c_o q))
        F_oth (fun q => (P.hC_pair_fin c₀ (c_o q) (hco_ov q).1.symm).image _)
        (fun q ⟨⟨u₁, u₂⟩, hEq, hu1⟩ => by
          have h1 : (P.D_tf β).disc.core ⟨x_hit β i, hx_D2⟩ = (C_std c₀).disc.core u₁ := by
            rw [hHit_core]; congr 1; exact Subtype.ext hu1.symm
          exact P.hNoTriple_CDC c₀ (c_o q) β ⟨x_hit β i, hx_D2⟩ u₁ u₂ h1
            (fun h => (hco_ov q).1 (Prod.mk.inj h).1.symm) (h1.trans hEq))
        (fun q _ ⟨⟨u₁, u₂⟩, hEq, huEq⟩ => by
          rw [← huEq]; by_contra hge; push Not at hge
          exact Set.disjoint_left.mp (P.hC_col_disj_otherC c₀ (c_o q) (hco_ov q).1.symm)
            ⟨(u₁, ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩
            ((C_std (c_o q)).disc.range_core_subset ⟨u₂, hEq.symm⟩))
        (fun q u hu y hy hEq => ⟨(⟨u, hu⟩, ⟨y, hy⟩), by
          show (C_std c₀).disc.core ⟨u, hu⟩ = (C_std (c_o q)).disc.core ⟨y, hy⟩
          rw [← step1_disc_extMap_core (C_std c₀) ⟨u, hu⟩, ← step1_disc_extMap_core (C_std (c_o q)) ⟨y, hy⟩]
          exact hEq, rfl⟩)
        (fun q u hu y hy hrc w₂ hw₂ hEq => Set.disjoint_left.mp (P.hC_col_disj_otherC (c_o q) c₀ (hco_ov q).1)
          ⟨(⟨y, hy⟩, ⟨w₂, hw₂⟩), hrc, rfl⟩
          ⟨(⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
            (step1_disc_extMap_core (C_std c₀) ⟨u, hu⟩).symm.trans (hEq.trans (step1_disc_extMap_fr (C_std (c_o q)) (⟨y, hy⟩, ⟨w₂, hw₂⟩)))⟩)
        (fun q u hu hrc w₁ hw₁ y hy hEq => Set.disjoint_left.mp (P.hC_col_disj_otherC c₀ (c_o q) (hco_ov q).1.symm)
          ⟨(⟨u, hu⟩, ⟨w₁, hw₁⟩), hrc, rfl⟩
          ⟨(⟨y, hy⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
            (step1_disc_extMap_core (C_std (c_o q)) ⟨y, hy⟩).symm.trans (hEq.symm.trans (step1_disc_extMap_fr (C_std c₀) (⟨u, hu⟩, ⟨w₁, hw₁⟩)))⟩)
        (fun q u hu hrc₁ w₁ hw₁ y hy _ w₂ hw₂ hEq => Set.disjoint_left.mp (P.hC_col_disj_otherC c₀ (c_o q) (hco_ov q).1.symm)
          ⟨(⟨u, hu⟩, ⟨w₁, hw₁⟩), hrc₁, rfl⟩
          ⟨(⟨y, hy⟩, ⟨w₂, hw₂⟩),
            (step1_disc_extMap_fr (C_std (c_o q)) (⟨y, hy⟩, ⟨w₂, hw₂⟩)).symm.trans (hEq.symm.trans (step1_disc_extMap_fr (C_std c₀) (⟨u, hu⟩, ⟨w₁, hw₁⟩)))⟩)
    refine ⟨γ₁, δ_u, r_max, ρ_hit, Φ_str, hγ1, hγ2, hγ3, hγ4, hγ5, hγ6, hδu0, hrmax0, hurm, hρh0, hρh1,
      hBstr_Ω, hStr_fix, hStr_pres, fun hρ0 hρle hρ1 => ?_⟩
    obtain ⟨hP1, hP2, hP3, hP4⟩ := hPrep hρ0 hρle hρ1
    refine ⟨hP1, hP2, hP3, fun c' hc'ov ρ_q hρq0 hρqle hρq1 u hu hu1 w hw => ?_⟩
    let q : Fin n_oth := eOv.symm ⟨c', (hOvC_fin c₀).mem_toFinset.mpr hc'ov⟩
    have hcq : c_o q = c' := by simp [c_o, q]
    have htr : ∀ c'' : IdxC, c_o q = c'' →
        ((C_std c₀).thinNormal hρ0 hρ1 ((hrcl0 c₀).trans ((hrcl_r1 c₀).trans (hr1_rth c₀))) (hrth1 c₀)).disc.extMap
          (euc2ProdToEuc4 (u, w)) ∉
        Set.range ((C_std c'').thinNormal hρq0 hρq1
          ((hrcl0 c'').trans ((hrcl_r1 c'').trans (hr1_rth c''))) (hrth1 c'')).disc.framing := by
      rintro _ rfl; exact hP4 q hρq0 hρqle hρq1 u hu hu1 w hw
    exact htr c' hcq
  choose γ₁ δ_u r_max ρ_hit Φ_str hγ₁_cd hγ₁_inj hγ₁_imm hγ₁_0 hγ₁_1 hγ₁_le hδu0 hrmax0 hurm hρhit0 _
    hBstr_Ω hStr_fix hStr_pres hPrep using hHitPrep_ex
  -- Stage 5b: Other-cap thinning off `B_str β i ∪ BallD β i` and off `K_out_all β`!
  let B_str : ∀ β : B, Fin (m_hit β) → Set M := fun β i =>
    (C_std (c_hit β i)).disc.extMap '' Metric.closedBall (euc2ProdToEuc4 (u_hit β i, 0)) (r_max β i)
  let BallD : ∀ β : B, Fin (m_hit β) → Set M := fun β i =>
    discCoreMap4D (P.D_tf β).disc '' Metric.closedBall (x_hit β i) (r_hit β / 2)
  have hBstr_sub_Cstd : ∀ β i, B_str β i ⊆ Set.range (C_std (c_hit β i)).disc.framing := by
    rintro β i _ ⟨z, hz, rfl⟩
    have h1 : ‖z - euc2ProdToEuc4 (u_hit β i, 0)‖ ≤ r_max β i := mem_closedBall_iff_norm.mp hz
    have hu1 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 := by
      have h2 : ‖(euc4ToEuc2Prod z).1 - u_hit β i‖ ≤ ‖z - euc2ProdToEuc4 (u_hit β i, 0)‖ := by
        have h3 : (euc4ToEuc2Prod (z - euc2ProdToEuc4 (u_hit β i, 0))).1 = (euc4ToEuc2Prod z).1 - u_hit β i := by
          ext k; fin_cases k <;> simp [euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc4_apply_0, mkEuc4_apply_1,
            mkEuc2_apply_0, mkEuc2_apply_1]
        rw [← h3]; exact step1_norm_fst_le_euc4 _
      have htri : ‖(euc4ToEuc2Prod z).1‖ ≤ ‖u_hit β i‖ + ‖(euc4ToEuc2Prod z).1 - u_hit β i‖ := by
        simpa [add_sub_cancel] using norm_add_le (u_hit β i) ((euc4ToEuc2Prod z).1 - u_hit β i)
      linarith [hurm β i, hrth1 (c_hit β i)]
    have hw1 : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := by
      have h2 : ‖(euc4ToEuc2Prod z).2‖ ≤ ‖z - euc2ProdToEuc4 (u_hit β i, 0)‖ := by
        have h3 : (euc4ToEuc2Prod (z - euc2ProdToEuc4 (u_hit β i, 0))).2 = (euc4ToEuc2Prod z).2 := by
          ext k; fin_cases k <;> simp [euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc4_apply_2, mkEuc4_apply_3,
            mkEuc2_apply_0, mkEuc2_apply_1]
        rw [← h3]; exact step1_norm_snd_le_euc4 _
      linarith [hurm β i, hrth1 (c_hit β i), norm_nonneg (u_hit β i)]
    let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu1⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hw1⟩)
    exact ⟨p, ((C_std (c_hit β i)).disc.extMap_eq p).symm.trans (congrArg _ (euc2ProdToEuc4_euc4ToEuc2Prod z))⟩
  have hBallAvoid_ex : ∀ (β : B) (i : Fin (m_hit β)) (c' : IdxC), c' ≠ c_hit β i →
      ∃ ρ_b : ℝ, 0 < ρ_b ∧ ρ_b ≤ 1 ∧
        ∀ {ρ : ℝ} (hρ0 : 0 < ρ), ρ ≤ ρ_b → ∀ (hρ1 : ρ ≤ 1),
          Disjoint (Set.range ((C_std c').thinNormal hρ0 hρ1
            ((hrcl0 c').trans ((hrcl_r1 c').trans (hr1_rth c'))) (hrth1 c')).disc.framing)
            (B_str β i ∪ BallD β i) := fun β i c' hne => by
    by_cases hov : (Set.range (C_std c').disc.framing ∩ (B_str β i ∪ BallD β i)).Nonempty
    · have hBstr_cl : IsClosed (B_str β i) :=
        ((isCompact_closedBall _ _).image (C_std (c_hit β i)).disc.contMDiff_extMap.continuous).isClosed
      have hBallD_cl : IsClosed (BallD β i) :=
        ((isCompact_closedBall _ _).image ((P.D_tf β).disc.contMDiff_extMap.continuous.comp
          (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)))).isClosed
      have hBstr_disj_CC : Disjoint (B_str β i) (CoreCol c') := by
        by_cases hc'ov : c' ∈ OvC (c_hit β i)
        · rw [Set.disjoint_left]; intro y hyB hyC
          exact (hBstr_Ω β i hyB).2 (Or.inr (mem_iUnion₂.mpr ⟨c', hc'ov, hyC⟩))
        · rw [Set.disjoint_left]; intro y hyB hyC
          have hyR' : y ∈ Set.range (C_std c').disc.framing := by
            rcases hyC with ⟨v, rfl⟩ | ⟨p, _, rfl⟩
            · exact (C_std c').disc.range_core_subset ⟨v, rfl⟩
            · exact ⟨p, rfl⟩
          exact hc'ov ⟨hne, ⟨y, hyR', hBstr_sub_Cstd β i hyB⟩⟩
      obtain ⟨ρ_b, δ_b, hρb0, hρb1, hδb0, hAvoid⟩ :=
        step1_thinNormal_disjoint_closed_fixed (C_std c') (hrcl0 c') ((hrcl_r1 c').trans (hr1_rth c')) (hrth1 c')
          (isCompact_closedBall (0 : Euc2) 1) (hBstr_cl.union hBallD_cl)
          (fun u hu hmem => by
            rcases hmem with hB | ⟨x, hx, hxEq⟩
            · exact Set.disjoint_left.mp hBstr_disj_CC hB
                (Or.inl ⟨⟨u, hu⟩, (step1_disc_extMap_core (C_std c') ⟨u, hu⟩).symm⟩)
            · have hxD2 : x ∈ ClosedD2 := mem_closedBall_zero_iff.mpr <| by
                have h1 : ‖x - x_hit β i‖ ≤ r_hit β / 2 := mem_closedBall_iff_norm.mp hx
                have htri : ‖x‖ ≤ ‖x_hit β i‖ + ‖x - x_hit β i‖ := by simpa [add_sub_cancel] using norm_add_le (x_hit β i) (x - x_hit β i)
                linarith [hx_in β i, hr_hit0 β]
              have hEq' : (P.D_tf β).disc.core ⟨x, hxD2⟩ = (C_std c').disc.core ⟨u, hu⟩ := by
                rw [← step1_disc_extMap_core (P.D_tf β) ⟨x, hxD2⟩, ← step1_disc_extMap_core (C_std c') ⟨u, hu⟩]
                exact hxEq
              obtain ⟨j, hj, hcEq, -⟩ := hHit_uniq β ⟨x, hxD2⟩ c' ⟨u, hu⟩ hEq'
              by_cases hji : j = i
              · subst hji; exact hne hcEq
              · have hsep := hx_sep β hji
                have h1 : ‖x - x_hit β i‖ ≤ r_hit β / 2 := mem_closedBall_iff_norm.mp hx
                dsimp only at hj; rw [hj] at h1; linarith [hr_hit0 β])
          (fun u hu hrc w hw hmem => by
            let p : StandardHandle := (⟨u, hu⟩, ⟨w, hw⟩)
            rw [step1_disc_extMap_fr (C_std c') p] at hmem
            rcases hmem with hB | ⟨x, hx, hxEq⟩
            · exact Set.disjoint_left.mp hBstr_disj_CC hB (Or.inr ⟨p, hrc, rfl⟩)
            · have hxD2 : x ∈ ClosedD2 := mem_closedBall_zero_iff.mpr <| by
                have h1 : ‖x - x_hit β i‖ ≤ r_hit β / 2 := mem_closedBall_iff_norm.mp hx
                have htri : ‖x‖ ≤ ‖x_hit β i‖ + ‖x - x_hit β i‖ := by simpa [add_sub_cancel] using norm_add_le (x_hit β i) (x - x_hit β i)
                linarith [hx_in β i, hr_hit0 β]
              exact Set.disjoint_left.mp (P.hC_col_disj_D c'.1 c'.2.1 c'.2.2 β) ⟨p, hrc, rfl⟩
                ⟨(⟨x, hxD2⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
                  (step1_disc_extMap_core (P.D_tf β) ⟨x, hxD2⟩).symm.trans hxEq⟩)
      refine ⟨ρ_b, hρb0, hρb1, fun hρ0 hρle hρ1 => ?_⟩
      rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hy
      rw [← step1_disc_extMap_fr ((C_std c').thinNormal hρ0 hρ1 _ _) p] at hy
      exact hAvoid hρ0 hρle hρ1 p.1.1 (Metric.self_subset_thickening hδb0 ClosedD2 p.1.2)
        (mem_closedBall_zero_iff.mp p.1.2) p.2.1 (mem_closedBall_zero_iff.mp p.2.2) hy
    · refine ⟨1, one_pos, le_rfl, fun hρ0 _ hρ1 => ?_⟩
      rw [Set.disjoint_left]; intro y hyC hyZ
      exact hov ⟨y, step1_thinNormal_range_subset (C_std c') hρ0 hρ1 _ _ hyC, hyZ⟩
  choose ρ_ball hρball0 _ hBallAvoid using hBallAvoid_ex
  let K_out_all : B → Set M := fun β =>
    discCoreMap4D (P.D_tf β).disc '' (ClosedD2 \ ⋃ i : Fin (m_hit β), Metric.ball (x_hit β i) (r_hit β / 4))
  have hOutAvoid_ex : ∀ (β : B) (c : IdxC),
      ∃ ρ_out : ℝ, 0 < ρ_out ∧ ρ_out ≤ 1 ∧
        ∀ {ρ : ℝ} (hρ0 : 0 < ρ), ρ ≤ ρ_out → ∀ (hρ1 : ρ ≤ 1),
          Disjoint (Set.range ((C_std c).thinNormal hρ0 hρ1
            ((hrcl0 c).trans ((hrcl_r1 c).trans (hr1_rth c))) (hrth1 c)).disc.framing)
            (K_out_all β) := fun β c => by
    by_cases hov : (Set.range (C_std c).disc.framing ∩ Set.range (P.D_tf β).disc.framing).Nonempty
    · have hKout_cl : IsClosed (K_out_all β) :=
        (((isCompact_closedBall (0 : Euc2) 1).diff (isOpen_iUnion fun _ => Metric.isOpen_ball)).image
          ((P.D_tf β).disc.contMDiff_extMap.continuous.comp
            (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)))).isClosed
      obtain ⟨ρ_out, δ_out, hρo0, hρo1, hδo0, hAvoid⟩ :=
        step1_thinNormal_disjoint_closed_fixed (C_std c) (hrcl0 c) ((hrcl_r1 c).trans (hr1_rth c)) (hrth1 c)
          (isCompact_closedBall (0 : Euc2) 1) hKout_cl
          (fun u hu ⟨x, ⟨hxD2, hxNot⟩, hxEq⟩ => by
            have hEq' : (P.D_tf β).disc.core ⟨x, hxD2⟩ = (C_std c).disc.core ⟨u, hu⟩ := by
              rw [← step1_disc_extMap_core (P.D_tf β) ⟨x, hxD2⟩, ← step1_disc_extMap_core (C_std c) ⟨u, hu⟩]
              exact hxEq
            obtain ⟨i, hi, -, -⟩ := hHit_uniq β ⟨x, hxD2⟩ c ⟨u, hu⟩ hEq'
            exact hxNot (mem_iUnion.mpr ⟨i, hi.symm ▸ Metric.mem_ball_self (div_pos (hr_hit0 β) (by norm_num))⟩))
          (fun u hu hrc w hw ⟨x, ⟨hxD2, _⟩, hxEq⟩ => by
            let p : StandardHandle := (⟨u, hu⟩, ⟨w, hw⟩)
            exact Set.disjoint_left.mp (P.hC_col_disj_D c.1 c.2.1 c.2.2 β) ⟨p, hrc, rfl⟩
              ⟨(⟨x, hxD2⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
                (step1_disc_extMap_core (P.D_tf β) ⟨x, hxD2⟩).symm.trans (hxEq.trans (step1_disc_extMap_fr (C_std c) p))⟩)
      refine ⟨ρ_out, hρo0, hρo1, fun hρ0 hρle hρ1 => ?_⟩
      rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hy
      rw [← step1_disc_extMap_fr ((C_std c).thinNormal hρ0 hρ1 _ _) p] at hy
      exact hAvoid hρ0 hρle hρ1 p.1.1 (Metric.self_subset_thickening hδo0 ClosedD2 p.1.2)
        (mem_closedBall_zero_iff.mp p.1.2) p.2.1 (mem_closedBall_zero_iff.mp p.2.2) hy
    · refine ⟨1, one_pos, le_rfl, fun hρ0 _ hρ1 => ?_⟩
      rw [Set.disjoint_left]; intro y hyC ⟨x, ⟨hxD2, _⟩, hxEq⟩
      exact hov ⟨y, step1_thinNormal_range_subset (C_std c) hρ0 hρ1 _ _ hyC,
        ⟨(⟨x, hxD2⟩, ⟨0, mem_closedBall_self zero_le_one⟩), (step1_disc_extMap_core (P.D_tf β) ⟨x, hxD2⟩).symm.trans hxEq⟩⟩
  choose ρ_out hρout0 _ hOutAvoid using hOutAvoid_ex
  -- Stage 6: Finite minimum `ρ_fin c ∈ (0, 1]` for every `c : IdxC`!
  have hρ_final_ex : ∀ c : IdxC, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      (∀ (β : B) (i : Fin (m_hit β)), c_hit β i = c → ρ ≤ ρ_hit β i) ∧
      (∀ (β : B) (i : Fin (m_hit β)), c ∈ OvC (c_hit β i) → ρ ≤ ρ_hit β i) ∧
      (∀ (β : B) (i : Fin (m_hit β)) (hne : c ≠ c_hit β i),
        (Set.range (C_std c).disc.framing ∩ (B_str β i ∪ BallD β i)).Nonempty → ρ ≤ ρ_ball β i c hne) ∧
      (∀ (β : B), (Set.range (C_std c).disc.framing ∩ Set.range (P.D_tf β).disc.framing).Nonempty →
        ρ ≤ ρ_out β c) := fun c => by
    let NearC : Set IdxC := {c} ∪ OvC c
    have hNearC_fin : NearC.Finite := (finite_singleton c).union (hOvC_fin c)
    let RelB : Set B := ⋃ c₀ ∈ NearC, {β : B | (Set.range (P.D_tf β).disc.framing ∩ Set.range (C_std c₀).disc.framing).Nonempty}
    have hRelB_fin : RelB.Finite := hNearC_fin.biUnion fun c₀ _ => hDtf_fin_hits (step1_isCompact_capRange (C_std c₀))
    let RelHit : Set (Σ β : B, Fin (m_hit β)) := ⋃ β ∈ RelB, (fun i : Fin (m_hit β) => (⟨β, i⟩ : Σ β, Fin (m_hit β))) '' Set.univ
    have hRelHit_fin : RelHit.Finite := hRelB_fin.biUnion fun β _ => Set.finite_univ.image _
    let f_ρ : (Σ β : B, Fin (m_hit β)) → ℝ := fun p =>
      min (ρ_hit p.1 p.2) (if h : c ≠ c_hit p.1 p.2 then ρ_ball p.1 p.2 c h else 1)
    have hf_pos : ∀ p, 0 < f_ρ p := fun p => lt_min (hρhit0 p.1 p.2) (by split_ifs with h; exact hρball0 p.1 p.2 c h; exact one_pos)
    let sVals : Finset ℝ := insert 1 ((hRelHit_fin.toFinset.image f_ρ) ∪ (hRelB_fin.toFinset.image fun β => ρ_out β c))
    have hsNe : sVals.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
    let ρ : ℝ := sVals.min' hsNe
    have hρ0 : 0 < ρ := by
      dsimp only [ρ]; rw [Finset.lt_min'_iff]; intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hmem
      · exact one_pos
      · rcases Finset.mem_union.mp hmem with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨p, -, rfl⟩; exact hf_pos p
        · rcases Finset.mem_image.mp h2 with ⟨β, -, rfl⟩; exact hρout0 β c
    have hρ1 : ρ ≤ 1 := Finset.min'_le sVals 1 (Finset.mem_insert_self 1 _)
    have hρ_le_f : ∀ p ∈ RelHit, ρ ≤ f_ρ p := fun p hp =>
      Finset.min'_le sVals (f_ρ p) (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨p, hRelHit_fin.mem_toFinset.mpr hp, rfl⟩)))
    have hρ_le_out : ∀ β ∈ RelB, ρ ≤ ρ_out β c := fun β hβ =>
      Finset.min'_le sVals (ρ_out β c) (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨β, hRelB_fin.mem_toFinset.mpr hβ, rfl⟩)))
    have hhit_mem_C : ∀ (β : B) (i : Fin (m_hit β)),
        (Set.range (P.D_tf β).disc.framing ∩ Set.range (C_std (c_hit β i)).disc.framing).Nonempty := fun β i => by
      have hxD2 : x_hit β i ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by linarith [hx_in β i, hr_hit0 β])
      have huD2 : u_hit β i ∈ ClosedD2 := mem_closedBall_zero_iff.mpr
        (by linarith [(hcu_hit β i).1, (P.hC_bounds (c_hit β i).1 (c_hit β i).2.1 (c_hit β i).2.2).1])
      refine ⟨(P.D_tf β).disc.extMap (euc2ProdToEuc4 (x_hit β i, 0)),
        ⟨(⟨x_hit β i, hxD2⟩, ⟨0, mem_closedBall_self zero_le_one⟩), (step1_disc_extMap_core (P.D_tf β) ⟨x_hit β i, hxD2⟩).symm⟩,
        ⟨(⟨u_hit β i, huD2⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
          (step1_disc_extMap_core (C_std (c_hit β i)) ⟨u_hit β i, huD2⟩).symm.trans (hcu_hit β i).2.symm⟩⟩
    refine ⟨ρ, hρ0, hρ1, ?_, ?_, ?_, ?_⟩
    · intro β i hEq
      have hβ : β ∈ RelB := mem_iUnion₂.mpr ⟨c, Or.inl rfl, hEq ▸ hhit_mem_C β i⟩
      exact (hρ_le_f ⟨β, i⟩ (mem_iUnion₂.mpr ⟨β, hβ, i, trivial, rfl⟩)).trans (min_le_left _ _)
    · intro β i hov
      have hc₀_near : c_hit β i ∈ NearC := Or.inr ⟨hov.1.symm, hov.2.mono fun _ h => ⟨(by exact h.2), (by exact h.1)⟩⟩
      have hβ : β ∈ RelB := mem_iUnion₂.mpr ⟨c_hit β i, hc₀_near, hhit_mem_C β i⟩
      exact (hρ_le_f ⟨β, i⟩ (mem_iUnion₂.mpr ⟨β, hβ, i, trivial, rfl⟩)).trans (min_le_left _ _)
    · intro β i hne hov
      have hβ : β ∈ RelB := by
        rcases hov with ⟨y, hyC, hyB | hyD⟩
        · exact mem_iUnion₂.mpr ⟨c_hit β i, Or.inr ⟨hne.symm, ⟨y, hBstr_sub_Cstd β i hyB, hyC⟩⟩, hhit_mem_C β i⟩
        · rcases hyD with ⟨x, hx, rfl⟩
          have hxD2 : x ∈ ClosedD2 := mem_closedBall_zero_iff.mpr <| by
            have h1 : ‖x - x_hit β i‖ ≤ r_hit β / 2 := mem_closedBall_iff_norm.mp hx
            have htri : ‖x‖ ≤ ‖x_hit β i‖ + ‖x - x_hit β i‖ := by simpa [add_sub_cancel] using norm_add_le (x_hit β i) (x - x_hit β i)
            linarith [hx_in β i, hr_hit0 β]
          exact mem_iUnion₂.mpr ⟨c, Or.inl rfl, ⟨discCoreMap4D (P.D_tf β).disc x,
            ⟨(⟨x, hxD2⟩, ⟨0, mem_closedBall_self zero_le_one⟩), (step1_disc_extMap_core (P.D_tf β) ⟨x, hxD2⟩).symm⟩, hyC⟩⟩
      have h1 := (hρ_le_f ⟨β, i⟩ (mem_iUnion₂.mpr ⟨β, hβ, i, trivial, rfl⟩)).trans (min_le_right _ _)
      rwa [dite_eq_left hne] at h1
    · intro β hov
      exact hρ_le_out β (mem_iUnion₂.mpr ⟨c, Or.inl rfl, hov.mono fun _ h => ⟨(by exact h.2), (by exact h.1)⟩⟩)
  choose ρ_fin hρfin0 hρfin1 hρfin_self hρfin_ov hρfin_ball hρfin_out using hρ_final_ex
  refine ⟨{
    ρ_fin := ρ_fin, hρ0 := hρfin0, hρ1 := hρfin1,
    m_hit := m_hit, x_hit := x_hit, r_hit := r_hit, c_hit := c_hit, u_hit := u_hit,
    γ₁ := γ₁, δ_u := δ_u, r_max := r_max, Φ_str := Φ_str,
    hr0 := hr_hit0, hx_in := hx_in, hx_sep := hx_sep, hx_VD := hx_VD, hx_nodp := hx_nodp, hcu := hcu_hit,
    hγ₁_cd := hγ₁_cd, hγ₁_inj := hγ₁_inj, hγ₁_imm := hγ₁_imm, hγ₁_0 := hγ₁_0, hγ₁_1 := hγ₁_1, hγ₁_le := hγ₁_le,
    hδu0 := hδu0, hrmax0 := hrmax0,
    hBstr_safe := fun β i => (hBstr_Ω β i).trans inter_subset_left,
    hBstr_disj_Kout := fun β i => Set.disjoint_left.mpr fun _ hyB hyK => (hBstr_Ω β i hyB).2 (Or.inl (Or.inl (Or.inr hyK))),
    hBstr_disj_BS := fun β i α => Set.disjoint_left.mpr fun _ hyB hyBS =>
      (hBstr_Ω β i hyB).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨α, hyBS⟩))),
    hStr_fix := hStr_fix, hStr_pres := hStr_pres,
    hStr_hit := fun β i x hx hmem =>
      (hPrep β i (hρfin0 _) (hρfin_self _ β i rfl) (hρfin1 _)).1 x hx hmem,
    hTube := fun β i => (hPrep β i (hρfin0 _) (hρfin_self _ β i rfl) (hρfin1 _)).2.1,
    hAvoid_Kout := fun β i u hu hu1 w hw hK =>
      (hPrep β i (hρfin0 _) (hρfin_self _ β i rfl) (hρfin1 _)).2.2.1 u hu hu1 w hw (Or.inr hK),
    hAvoid_otherC_tube := fun β i c' hne u hu hu1 w hw hmem => by
      let c₀ := c_hit β i
      have hov : c' ∈ OvC c₀ := ⟨hne, ⟨_, step1_thinNormal_range_subset (C_std c') _ _ _ _ hmem,
        step1_thinNormal_range_subset (C_std c₀) _ _ _ _
          ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨w, mem_closedBall_zero_iff.mpr hw⟩),
            (step1_disc_extMap_fr ((C_std c₀).thinNormal _ _ _ _) _).symm⟩⟩⟩
      exact (hPrep β i (hρfin0 c₀) (hρfin_self c₀ β i rfl) (hρfin1 c₀)).2.2.2 c' hov
        (hρfin0 c') (hρfin_ov c' β i hov) (hρfin1 c') u hu hu1 w hw hmem,
    hAvoid_ball_otherC := fun β i c' hne => by
      rw [Set.disjoint_left]; intro y hyC hyZ
      have hov : (Set.range (C_std c').disc.framing ∩ (B_str β i ∪ BallD β i)).Nonempty :=
        ⟨y, step1_thinNormal_range_subset (C_std c') _ _ _ _ hyC, hyZ⟩
      exact Set.disjoint_left.mp (hBallAvoid β i c' hne (hρfin0 c') (hρfin_ball c' β i hne hov) (hρfin1 c')) hyC hyZ,
    hAvoid_out_all := fun β c => by
      rw [Set.disjoint_left]; intro y hyC hyK
      rcases hyK with ⟨x, ⟨hxD2, hxNot⟩, hxEq⟩
      have hov : (Set.range (C_std c).disc.framing ∩ Set.range (P.D_tf β).disc.framing).Nonempty :=
        ⟨y, step1_thinNormal_range_subset (C_std c) _ _ _ _ hyC,
          ⟨(⟨x, hxD2⟩, ⟨0, mem_closedBall_self zero_le_one⟩), (step1_disc_extMap_core (P.D_tf β) ⟨x, hxD2⟩).symm.trans hxEq⟩⟩
      exact Set.disjoint_left.mp (hOutAvoid β c (hρfin0 c) (hρfin_out c β hov) (hρfin1 c)) hyC ⟨x, ⟨hxD2, hxNot⟩, hxEq⟩
  }⟩

end MultiThinning

end Poincare4DModern.Core
