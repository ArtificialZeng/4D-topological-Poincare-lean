import Poincare4DModern.Core.OAI_SwarmSep_AltBdyTwist_TwistStep4D
import Poincare4DModern.Core.OAI_SwarmSep_Hybrid_HandleCross4D
import Poincare4DModern.Core.OAI_SwarmSep_V2Assembly_ExteriorCaps4D
import Poincare4DModern.Core.OAI_SwarmSep_CrossShell_SingleGrope4D
import Poincare4DModern.Core.OAI_SwarmSep_CrossShell_ExteriorTube4D
import Poincare4DModern.Core.OAIV3TripleFreeCaps4D

/-!
# Alternating-Boundary Twist Engine (Part 3) — Unconditional Single-Grope Balancing (`discSelfInterSignSum = 0`) & Local Core Separation

Completes the AGY #23 single-grope exterior balancing pipeline for Frontier #4
(`P1BHeight2CoreCapSeparationV3_v2`), building purely on our hot compiled modules
`OAI_SwarmSep_AltBdyTwist_DiagGuide4D`, `OAI_SwarmSep_AltBdyTwist_TwistStep4D`,
`OAI_SwarmSep_Hybrid_HandleCross4D`, `OAI_SwarmSep_V2Assembly_ExteriorCaps4D`,
`OAI_SwarmSep_CrossShell_SingleGrope4D`, and `OAI_SwarmSep_CrossShell_ExteriorTube4D`
without ever touching `Q.dual` (so `cap_dual` holds automatically) and bypassing
`NormalExit4D` / `FactoryClearance4D` via exterior collars and the exterior linking torus:

1. **Cross-Balanced Genus-1 Contraction & Exterior Dual Contraction**
   (`altBdy_contractGenus1_crossBalanced`, `exists_v3_exterior_dual_crossBalanced_ST`):
   Upgrades `exists_v3_exterior_dual_contraction_ST` by making `K_A` generic against fixed
   `D_self_std` (`hybrid_make_KA_generic_vs_self`), contracting genus-1 `P₂` via
   `hybrid_contractHandle_crossBalanced`, collar-zooming via
   `hybrid_exists_collar_inj_and_disj_half`, and gluing via `glueCapsIntoPuncturedBase4D_exact`
   inside a seam room avoiding `range D_self_std.disc.core`. Every crossing of `D_self_std`
   with `D_contr` is forced into puncture `0`, yielding both `discSelfInterSignSum D_contr = 0`
   AND exact zero cross-intersection sign sum `∑ sign(D_self_std, D_contr) = 0`.
2. **Unconditional Arbitrary-Step Balancing on Any V3 Stage-2 Cap**
   (`exists_v3_stage2_altBdyTwist_pm_one_4d`, `exists_v3_stage2_cap_balanced_4d`):
   Combines `exists_v3_exterior_dual_crossBalanced_ST` with
   `exists_altBdyTwist_pm_one_crossBalanced_4d` to shift `discSelfInterSignSum P.orient D_self.disc`
   by any `δ_sgn ∈ {1, -1}` strictly inside `U_amb \ AllBodies`, and inducts on `natAbs` to
   unconditionally achieve `discSelfInterSignSum P.orient D_bal.disc = 0`.
3. **Balance-Preserving Joint Triple-Free Preparation & Unconditional Single-Grope Balancing**
   (`exists_tripleFree_transverse_balanced_capFamily_4d`,
    `exists_v3_singleGrope_allCaps_balanced_4d`,
    `exists_v3_singleGrope_balanced_and_localCoreSeparated_4d`,
    `exists_swarmSepSingleGropeBalancedCaps_of_withinBodyClearSep_4d`):
   - Unconditionally balances EVERY Stage-2 cap `i : Height2CapIndex (G_W k)` of any fixed
     grope `k : OG.κ` from `(Q, Cgen, Ctf)` inside `altBdySingleGropeRoom Q k ⊆ interior (N₀ k) ∩ OG.obstacleWExtᶜ`,
     preserving full `cap_open_body`, `cap_foreign_body`, `cap_dual`, joint transversality,
     joint finiteness, and joint triple-freeness, with `∀ i, discSelfInterSignSum P.orient (D i).disc = 0`.
   - Unconditionally composes with `swarm_crossShell_finiteCorePush_preserves_balance` inside
     `altBdySingleGropeRoom Q k \ (G_W k).stage1.toThickened.thickening` to produce pairwise
     core-disjoint, balanced (`discSelfInterSignSum = 0`), Stage-1/foreign-body/dual/obstacle-clear
     caps inside `interior (N₀ k)`.
   - Exports the clean adapter into AGY #24's `SwarmSepSingleGropeBalancedCaps Q k`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Part 1 — Cross-Balanced Genus-1 Contraction & Exterior Dual Contraction -/

section CrossBalancedExteriorDual

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma altBdy_core_eq_discCoreMap4D {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (u : ClosedD2) :
    D.core u = discCoreMap4D D u.1 :=
  (D.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm

private lemma altBdy_sum_toFinset_eq_fintype_sum {α : Type*} {S : Set α} (hS : S.Finite)
    (f : α → ℤ) :
    let _ : Fintype S := hS.fintype
    ∑ x ∈ hS.toFinset, f x = ∑ x : S, f x.1 := by
  intro _
  rw [← Finset.sum_coe_sort hS.toFinset]
  exact Finset.sum_equiv (Equiv.subtypeEquivRight fun x => hS.mem_toFinset)
    (fun _ => by simp) (fun _ _ => rfl)

private lemma altBdy_discCore_diffAt {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (m : M) (x : Euc2)
    (hm : discCoreMap4D D x ∈ (chartAt Euc4 m).source) :
    DifferentiableAt ℝ (chartAt Euc4 m ∘ discCoreMap4D D) x := by
  let e := chartAt Euc4 m
  have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (discCoreMap4D D x) :=
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      (e.open_source.mem_nhds hm)
  have hcm : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D) x :=
    D.contMDiff_extMap.contMDiffAt.comp x
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
  exact (contMDiffAt_iff_contDiffAt.mp (hch.comp x hcm)).differentiableAt (by simp)

/-- `SmoothCap4D.radZoom` preserves cross-transversality, cross-finiteness, joint
triple-freeness, and zero cross-intersection sign sum against any fixed external cap `D_self`. -/
private lemma altBdy_radZoom_cross_props
    (orient : SmoothOrientation4D M) {K : Set M} {b b_self : FramedDiskBoundary M K}
    (D_self : SmoothCap4D b_self) (D₀ : SmoothCap4D b) {a : ℝ} (ha : 1 ≤ a)
    (hCr_tr : ∀ x u : ClosedD2, D_self.disc.core x = D₀.disc.core u →
      manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D₀.disc) x.1 u.1 ≠ 0)
    (hCr_fin : {p : ClosedD2 × ClosedD2 | D_self.disc.core p.1 = D₀.disc.core p.2}.Finite)
    (hNT_self : ∀ x₁ x₂ u : ClosedD2, x₁ ≠ x₂ → D_self.disc.core x₁ = D_self.disc.core x₂ →
      D_self.disc.core x₁ ≠ D₀.disc.core u)
    (hNT_D : ∀ x u₁ u₂ : ClosedD2, u₁ ≠ u₂ → D₀.disc.core u₁ = D₀.disc.core u₂ →
      D₀.disc.core u₁ ≠ D_self.disc.core x)
    (hCr_zero : ∃ hfin_cr : {p : ClosedD2 × ClosedD2 | D_self.disc.core p.1 = D₀.disc.core p.2}.Finite,
      ∑ q ∈ hfin_cr.toFinset,
        manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D₀.disc) q.1.1 q.2.1 = 0) :
    let D_h := D₀.radZoom ha
    (∀ x u : ClosedD2, D_self.disc.core x = D_h.disc.core u →
      manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_h.disc) x.1 u.1 ≠ 0) ∧
    {p : ClosedD2 × ClosedD2 | D_self.disc.core p.1 = D_h.disc.core p.2}.Finite ∧
    (∀ x₁ x₂ u : ClosedD2, x₁ ≠ x₂ → D_self.disc.core x₁ = D_self.disc.core x₂ →
      D_self.disc.core x₁ ≠ D_h.disc.core u) ∧
    (∀ x u₁ u₂ : ClosedD2, u₁ ≠ u₂ → D_h.disc.core u₁ = D_h.disc.core u₂ →
      D_h.disc.core u₁ ≠ D_self.disc.core x) ∧
    (∃ hfin_cr : {p : ClosedD2 × ClosedD2 | D_self.disc.core p.1 = D_h.disc.core p.2}.Finite,
      ∑ q ∈ hfin_cr.toFinset,
        manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_h.disc) q.1.1 q.2.1 = 0) := by
  classical
  intro D_h
  let rz : ClosedD2 → ClosedD2 := fun u =>
    ⟨radZoom2D a u.1, mem_closedBall_zero_iff.mpr ((radZoom2D_norm_le_one_iff ha u.1).mpr
      (mem_closedBall_zero_iff.mp u.2))⟩
  have hrz_dom : ∀ w : ClosedD2, (a - 1) * ‖(w : Euc2)‖ ^ 2 < a := fun w => by
    have h1 : ‖(w : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
    have hsq : ‖(w : Euc2)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (w : Euc2)]
    nlinarith
  let rzInv : ClosedD2 → ClosedD2 := fun w =>
    ⟨radZoomInv2D a w.1, mem_closedBall_zero_iff.mpr ((radZoom2D_norm_le_one_iff ha _).mp
      (by rw [radZoom2D_rightInv ha (hrz_dom w)]; exact mem_closedBall_zero_iff.mp w.2))⟩
  have hrz_left : ∀ u : ClosedD2, rzInv (rz u) = u := fun u => Subtype.ext (radZoom2D_leftInv ha u.1)
  have hrz_right : ∀ w : ClosedD2, rz (rzInv w) = w := fun w => Subtype.ext (radZoom2D_rightInv ha (hrz_dom w))
  have hrz_inj : Function.Injective rz := Function.LeftInverse.injective hrz_left
  have hcore_rz : ∀ u : ClosedD2, D_h.disc.core u = D₀.disc.core (rz u) := fun _ => rfl
  have hcoreMap_rz : discCoreMap4D D_h.disc = discCoreMap4D D₀.disc ∘ radZoom2D a := by
    funext u; exact (D₀.radZoom_core_props orient ha).1 u
  have hsign_rz : ∀ x u : ClosedD2, D_self.disc.core x = D_h.disc.core u →
      manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_h.disc) x.1 u.1 =
        manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D₀.disc) x.1 (rz u).1 := by
    intro x u hEq
    have hEq' : discCoreMap4D D_self.disc x.1 = discCoreMap4D D₀.disc (radZoom2D a u.1) := by
      rw [← altBdy_core_eq_discCoreMap4D D_self.disc x, ← altBdy_core_eq_discCoreMap4D D₀.disc (rz u)]
      exact hEq
    rw [hcoreMap_rz, manifoldTransverseSign4D_comp_diffeo_right orient
      (altBdy_discCore_diffAt D₀.disc _ (radZoom2D a u.1) (hEq' ▸ mem_chart_source Euc4 _))
      ((contDiff_radZoom2D ha).differentiable (by simp) u.1)
      (det_fderiv_radZoom2D_pos ha u.1).ne',
      ite_eq_left (det_fderiv_radZoom2D_pos ha u.1), one_mul]
  let S₀ : Set (ClosedD2 × ClosedD2) := {p | D_self.disc.core p.1 = D₀.disc.core p.2}
  let S_h : Set (ClosedD2 × ClosedD2) := {p | D_self.disc.core p.1 = D_h.disc.core p.2}
  let e_cr : S_h ≃ S₀ :=
    { toFun := fun q => ⟨(q.1.1, rz q.1.2), q.2⟩
      invFun := fun q => ⟨(q.1.1, rzInv q.1.2), by
        change D_self.disc.core q.1.1 = D₀.disc.core (rz (rzInv q.1.2))
        rw [hrz_right]; exact q.2⟩
      left_inv := fun q => Subtype.ext (Prod.ext rfl (hrz_left q.1.2))
      right_inv := fun q => Subtype.ext (Prod.ext rfl (hrz_right q.1.2)) }
  have hSh_fin : S_h.Finite := by
    let _ : Fintype S₀ := hCr_fin.fintype
    exact Set.finite_coe_iff.mp (Finite.of_equiv S₀ e_cr.symm)
  refine ⟨fun x u hEq => by rw [hsign_rz x u hEq]; exact hCr_tr x (rz u) hEq,
    hSh_fin,
    fun x₁ x₂ u h12 hEq => hNT_self x₁ x₂ (rz u) h12 hEq,
    fun x u₁ u₂ h12 hEq => hNT_D x (rz u₁) (rz u₂) (fun h => h12 (hrz_inj h)) hEq,
    ⟨hSh_fin, ?_⟩⟩
  obtain ⟨hfin0, hsum0⟩ := hCr_zero
  let _ : Fintype S₀ := hfin0.fintype
  let _ : Fintype S_h := hSh_fin.fintype
  rw [altBdy_sum_toFinset_eq_fintype_sum hSh_fin, ← hsum0,
    altBdy_sum_toFinset_eq_fintype_sum hfin0, ← Equiv.sum_comp e_cr]
  exact Finset.sum_congr rfl fun q _ => hsign_rz q.1.1 q.1.2 q.2

set_option maxHeartbeats 3200000 in
/-- **Cross-Balanced Genus-1 Asymmetric Surface Contraction (`altBdy_contractGenus1_crossBalanced`)**:
Contracts a genus-1 `SmoothModelSurfaceStage4D b` along `C_A` against an external cap `D_self`
(disjoint from `S.toThickened.thickening`, jointly transverse/finite/triple-free with `C_A`)
inside an open room `V_amb`, producing a balanced (`discSelfInterSignSum = 0`), self-transverse,
finite, triple-free contraction cap `C : SmoothCap4D b` whose intersections with `D_self` are
ALSO transverse, finite, jointly triple-free, and sum to `0` (`∑ sign(D_self, C) = 0`)! -/
theorem altBdy_contractGenus1_crossBalanced
    (orient : SmoothOrientation4D M)
    {K : Set M} {b b_self : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (hS_g1 : S.toThickened.genus = 1)
    (C_A : SmoothCap4D (S.toThickened.basisA ⟨0, S.genus_pos⟩))
    (hCA_disj : Disjoint (C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (hCA_transv : ∀ x y : ClosedD2, x ≠ y → C_A.disc.core x = C_A.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D C_A.disc) (discCoreMap4D C_A.disc) x.1 y.1 ≠ 0)
    (hCA_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C_A.disc.core p.1 = C_A.disc.core p.2}.Finite)
    (hCA_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      C_A.disc.core x = C_A.disc.core y → C_A.disc.core x ≠ C_A.disc.core z)
    (D_self : SmoothCap4D b_self)
    (hS_disj_self : Disjoint S.toThickened.thickening (range D_self.disc.core))
    (hCA_disj_bSelf : Disjoint (range C_A.disc.framing) (range b_self.map))
    (hSelf_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_self.disc.core p.1 = D_self.disc.core p.2}.Finite)
    (hCross_tr : ∀ x y : ClosedD2, D_self.disc.core x = C_A.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D C_A.disc) x.1 y.1 ≠ 0)
    (hCross_fin : {p : ClosedD2 × ClosedD2 | D_self.disc.core p.1 = C_A.disc.core p.2}.Finite)
    (hNT_self : ∀ x₁ x₂ y : ClosedD2, x₁ ≠ x₂ → D_self.disc.core x₁ = D_self.disc.core x₂ →
      D_self.disc.core x₁ ≠ C_A.disc.core y)
    (hNT_CA : ∀ x y₁ y₂ : ClosedD2, y₁ ≠ y₂ → C_A.disc.core y₁ = C_A.disc.core y₂ →
      C_A.disc.core y₁ ≠ D_self.disc.core x)
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : S.torusMap ⟨0, S.genus_pos⟩ '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K) :
    ∃ (C : SmoothCap4D b) (r_col : ℝ),
      r_col < 1 ∧
      (∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ → C.disc.framing p = S.baseMap (handleToEuc4 p)) ∧
      range C.disc.framing ⊆ S.toThickened.thickening ∪ range C_A.disc.framing ∪ V_amb ∧
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S.toThickened.thickening \ range b.map) ∪
          (C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪ V_amb ∧
      (∀ x y : ClosedD2, x ≠ y → C.disc.core x = C.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        C.disc.core x = C.disc.core y → C.disc.core x ≠ C.disc.core z) ∧
      discSelfInterSignSum orient C.disc = 0 ∧
      (∀ x u : ClosedD2, D_self.disc.core x = C.disc.core u →
        manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D C.disc) x.1 u.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | D_self.disc.core p.1 = C.disc.core p.2}.Finite ∧
      (∀ x₁ x₂ u : ClosedD2, x₁ ≠ x₂ → D_self.disc.core x₁ = D_self.disc.core x₂ →
        D_self.disc.core x₁ ≠ C.disc.core u) ∧
      (∀ x u₁ u₂ : ClosedD2, u₁ ≠ u₂ → C.disc.core u₁ = C.disc.core u₂ →
        C.disc.core u₁ ≠ D_self.disc.core x) ∧
      (∃ hfin_cr : {p : ClosedD2 × ClosedD2 | D_self.disc.core p.1 = C.disc.core p.2}.Finite,
        ∑ q ∈ hfin_cr.toFinset,
          manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D C.disc) q.1.1 q.2.1 = 0) := by
  classical
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  let j0 : Fin g := ⟨0, hg⟩
  have hFin_eq0 : ∀ j : Fin g, j = j0 := fun j => Fin.ext (by omega)
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let _ : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  have hb_closed : IsClosed (range b.map) := (isCompact_range b.isEmbedding.continuous).isClosed
  have hSelf_closed : IsClosed (range D_self.disc.core) :=
    (isCompact_range D_self.disc.core.continuous).isClosed
  have hTor_sub_S : S.torusMap j0 '' modelPuncturedTorus4D ⊆ S.toThickened.thickening := by
    rw [S.thickening_eq]
    exact (subset_iUnion (fun t => S.torusMap t '' modelPuncturedTorus4D) j0).trans subset_union_right
  have hSelf_disj_tor : Disjoint (range D_self.disc.core) (S.torusMap j0 '' modelPuncturedTorus4D) :=
    hS_disj_self.symm.mono_right hTor_sub_S
  -- Open neighborhood `V_0` of the torus handle avoiding `range b.map` AND `range D_self.disc.core`!
  let V_0 : Set M := (V_amb ∩ (range b.map)ᶜ) ∩ (range D_self.disc.core)ᶜ
  have hV0_open : IsOpen V_0 := (hVamb_open.inter hb_closed.isOpen_compl).inter hSelf_closed.isOpen_compl
  have hV0_tor : S.torusMap j0 '' modelPuncturedTorus4D ⊆ V_0 := fun y hy =>
    ⟨⟨hVamb_tor hy, Set.disjoint_left.mp (torusMap_disjoint_bdy S j0) hy⟩,
     fun hs => Set.disjoint_left.mp hSelf_disj_tor hs hy⟩
  have hV0_K : Disjoint V_0 K := hVamb_K.mono_left (inter_subset_left.trans inter_subset_left)
  -- Construct puncture seam boundary `b_seam` on puncture `j0`:
  have hps_base : ∀ p : attachingRegion, punctureSeamMap g hg j0 p ∈ puncturedDiscBase g hg := fun p k => by
    have hk : k = j0 := hFin_eq0 k
    subst hk
    have hdist : ‖(punctureSeamMap g hg j0 p).1.1 - punctureCenter g j0‖ = punctureRadius g := by
      simp only [punctureSeamMap, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (punctureRadius_pos hg), mem_sphere_zero_iff_norm.mp p.2, mul_one]
    exact le_of_eq hdist.symm
  have haff_eq : ∀ p : attachingRegion,
      affDisc4D (punctureCenter g j0) (punctureRadius g) (handleToEuc4 p.1) =
        handleToEuc4 (punctureSeamMap g hg j0 p) := fun p => by
    simp [affDisc4D, handleToEuc4, punctureSeamMap, euc4ToEuc2Prod_euc2ProdToEuc4]
  let b_seam : FramedDiskBoundary M K :=
    { map := fun p => S.baseMap (affDisc4D (punctureCenter g j0) (punctureRadius g) (handleToEuc4 p.1))
      isEmbedding := by
        have hcont : Continuous (fun p : attachingRegion =>
            S.baseMap (affDisc4D (punctureCenter g j0) (punctureRadius g) (handleToEuc4 p.1))) :=
          S.contMDiffOn_baseMap.continuousOn.comp_continuous
            ((contDiff_affDisc4D _ _).continuous.comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val))
            fun p => by rw [haff_eq p]; exact S.base_subset_dom ⟨_, hps_base p, rfl⟩
        have hinj : Function.Injective (fun p : attachingRegion =>
            S.baseMap (affDisc4D (punctureCenter g j0) (punctureRadius g) (handleToEuc4 p.1))) := fun p₁ p₂ hEq => by
          dsimp only at hEq; rw [haff_eq p₁, haff_eq p₂] at hEq
          have h1 := S.injOn_base ⟨_, hps_base p₁, rfl⟩ ⟨_, hps_base p₂, rfl⟩ hEq
          have h2 := isEmbedding_handleToEuc4.injective h1
          have h3 := congrArg (fun q : StandardHandle => (q.1 : Euc2)) h2
          have h4 := congrArg Prod.snd h2
          dsimp only [punctureSeamMap] at h3 h4
          have hu : p₁.1.1.1 = p₂.1.1.1 :=
            smul_right_injective Euc2 (punctureRadius_pos hg).ne' (add_left_cancel h3)
          exact Subtype.ext (Prod.ext (Subtype.ext hu) h4)
        exact (hcont.isClosedEmbedding hinj).isEmbedding
      disjoint_obstacle := S.toThickened.disjoint_K.mono_left (by
        rintro _ ⟨p, rfl⟩; dsimp only; rw [haff_eq p, S.thickening_eq]
        exact Or.inl ⟨_, ⟨_, hps_base p, rfl⟩, rfl⟩) }
  have hb_seam_sub_S : range b_seam.map ⊆ S.toThickened.thickening := by
    rintro _ ⟨p, rfl⟩
    change S.baseMap (affDisc4D (punctureCenter g j0) (punctureRadius g) (handleToEuc4 p.1)) ∈ _
    rw [haff_eq p, S.thickening_eq]
    exact Or.inl ⟨_, ⟨_, hps_base p, rfl⟩, rfl⟩
  -- Step 1: Cross-balanced contraction of handle `j0` via `hybrid_contractHandle_crossBalanced`!
  obtain ⟨D₀, hD0_rng, hD0_disj_base, hD0_tr, hD0_fin, hD0_nt, ⟨hD0_ord_fin, hD0_ord_sum⟩,
      hD0_cr_tr, hD0_cr_fin, hD0_nt_self, hD0_nt_D, hD0_cr_zero, _⟩ :=
    hybrid_contractHandle_crossBalanced orient S j0 C_A hCA_disj hCA_transv hCA_fin hCA_nt
      D_self hSelf_disj_tor hCA_disj_bSelf hSelf_fin hCross_tr hCross_fin hNT_self hNT_CA
      b_seam (fun _ => rfl) V_0 hV0_open hV0_tor hV0_K
  -- Step 2: Collar-injective AND `D_self`-collar-disjoint radial zoom `D_h := D₀.radZoom ha_j`!
  obtain ⟨a_j, ha_j, hDh_col, hDh_col_disj_self, hDh_tr, hDh_fin, hDh_nt⟩ :=
    hybrid_exists_collar_inj_and_disj_half orient D₀ hD0_tr hD0_fin hD0_nt
      (range D_self.disc.core) hSelf_closed (hS_disj_self.symm.mono_right hb_seam_sub_S)
  let D_h : SmoothCap4D b_seam := D₀.radZoom ha_j
  have hDh_ord_fin : (orderedDPSet4D (discCoreMap4D D_h.disc)).Finite := by
    refine (hDh_fin.image fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1)).subset ?_
    rintro ⟨x, y⟩ ⟨hx, hy, hxy, hEq⟩
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), ⟨fun h => hxy (congrArg Subtype.val h), by
      rw [altBdy_core_eq_discCoreMap4D, altBdy_core_eq_discCoreMap4D]; exact hEq⟩, rfl⟩
  have hDh_ord_sum : ∑ q ∈ hDh_ord_fin.toFinset,
      manifoldTransverseSign4D orient (discCoreMap4D D_h.disc) (discCoreMap4D D_h.disc) q.1 q.2 = 0 := by
    have hD0_bal : discSelfInterSignSum orient D₀.disc = 0 :=
      discSelfInterSignSum_eq_zero_of_sum_zero orient D₀.disc hD0_ord_fin hD0_ord_sum
    have hDh_bal : discSelfInterSignSum orient D_h.disc = 0 :=
      (D₀.radZoom_signSum orient ha_j hD0_ord_fin).trans hD0_bal
    have hDef : discSelfInterSignSum orient D_h.disc =
        (∑ q ∈ hDh_ord_fin.toFinset,
          manifoldTransverseSign4D orient (discCoreMap4D D_h.disc) (discCoreMap4D D_h.disc) q.1 q.2) / 2 := by
      unfold discSelfInterSignSum selfInterSignSum4D
      rw [show (fun x : Euc2 => D_h.disc.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D D_h.disc from rfl,
        dite_eq_left_of_eq_true (eq_true hDh_ord_fin)]
    rcases orderedDPSet4D_sum_even orient (discCoreMap4D D_h.disc) hDh_ord_fin with ⟨m, hm⟩
    rw [hDef, hm] at hDh_bal
    omega
  obtain ⟨hDh_cr_tr, hDh_cr_fin, hDh_nt_self, hDh_nt_D, hDh_cr_zero⟩ :=
    altBdy_radZoom_cross_props orient D_self D₀ ha_j hD0_cr_tr hD0_cr_fin hD0_nt_self hD0_nt_D hD0_cr_zero
  have hDh_rng : range D_h.disc.framing ⊆ (S.torusMap j0 '' modelPuncturedTorus4D) ∪ range C_A.disc.framing ∪ V_0 := by
    rw [D₀.radZoom_range_eq ha_j]; exact hD0_rng
  have hDh_disj_base : Disjoint (D_h.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) := by
    rw [D₀.radZoom_open_eq ha_j]; exact hD0_disj_base
  -- Step 3: Glue `D_h` into `S.baseMap` via `glueCapsIntoPuncturedBase4D_exact`!
  have hcr_in : ∀ j : Fin g, ‖punctureCenter g j‖ + punctureRadius g < 1 := fun j => by
    have hlt := punctureCenter_norm_add_radius_lt_quarter hg j; linarith
  have hcr_disj : Pairwise fun j₁ j₂ : Fin g =>
      punctureRadius g + punctureRadius g < ‖punctureCenter g j₁ - punctureCenter g j₂‖ :=
    fun j₁ j₂ hne => absurd ((hFin_eq0 j₁).trans (hFin_eq0 j₂).symm) hne
  have hV0_seam : range b_seam.map ⊆ V_0 := by
    rintro _ ⟨p, rfl⟩
    change S.baseMap (affDisc4D (punctureCenter g j0) (punctureRadius g) (handleToEuc4 p.1)) ∈ V_0
    rw [haff_eq p, S.seam_glue j0 p]
    exact hV0_tor ⟨_, ⟨((S.seamParam j0 ⟨p.1.1.1, p.2⟩).1, p.1.2),
      ⟨le_of_eq (S.seamParam j0 ⟨p.1.1.1, p.2⟩).2.symm, mem_univ _⟩, rfl⟩, rfl⟩
  have hbase_K : Disjoint (S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) K :=
    S.toThickened.disjoint_K.mono_left (by rw [S.thickening_eq]; exact subset_union_left)
  let b_fam : Fin g → FramedDiskBoundary M K := fun _ => b_seam
  let D_fam : ∀ j : Fin g, SmoothCap4D (b_fam j) := fun _ => D_h
  let V_fam : Fin g → Set M := fun _ => V_0
  obtain ⟨C, ε_col, hε_pos, hε_in, hC_far, hC_rng, hC_core_ev, hC_noncore_inj⟩ :=
    glueCapsIntoPuncturedBase4D_exact (punctureCenter g) (fun _ => punctureRadius g)
      (fun _ => punctureRadius_pos hg) hcr_in hcr_disj
      S.baseMap S.baseOpenDom S.isOpen_baseOpenDom S.contMDiffOn_baseMap S.bij_fderiv_baseMap
      S.base_subset_dom S.injOn_base hbase_K S.agrees_b
      b_fam (fun j p => by rw [hFin_eq0 j]) D_fam
      (fun _ => hDh_disj_base) (fun _ => hDh_col)
      (fun j l hjl => absurd ((hFin_eq0 j).trans (hFin_eq0 l).symm) hjl)
      V_fam (fun _ => hV0_open) (fun _ => hV0_seam) (fun _ => hV0_K)
      (fun j l hjl => absurd ((hFin_eq0 j).trans (hFin_eq0 l).symm) hjl)
      (fun j l hjl => absurd ((hFin_eq0 j).trans (hFin_eq0 l).symm) hjl)
  -- Step 4: Range, open interior, and outer collar properties of `C`:
  have hC_rng' : range C.disc.framing ⊆ S.toThickened.thickening ∪ range C_A.disc.framing ∪ V_amb := by
    intro y hy
    rcases hC_rng hy with (hB | hD) | hV
    · exact Or.inl (Or.inl (by rw [S.thickening_eq]; exact Or.inl hB))
    · rcases mem_iUnion.mp hD with ⟨j, hj⟩
      rcases hDh_rng hj with (hT | hCA) | hV0
      · exact Or.inl (Or.inl (hTor_sub_S hT))
      · exact Or.inl (Or.inr hCA)
      · exact Or.inr hV0.1.1
    · rcases mem_iUnion.mp hV with ⟨j, hj⟩; exact Or.inr hj.1.1
  have hC_open' : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (S.toThickened.thickening \ range b.map) ∪
        (C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪ V_amb := by
    intro y hy
    have hy_nb : y ∉ range b.map := Set.disjoint_left.mp C.open_disj_bdy hy
    have hy_rng : y ∈ range C.disc.framing := by rcases hy with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
    rcases hC_rng' hy_rng with (hTh | hCA) | hV
    · exact Or.inl (Or.inl ⟨hTh, hy_nb⟩)
    · rcases hCA with ⟨p, rfl⟩
      by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exact Or.inl (Or.inr ⟨p, mem_ball_zero_iff.mpr hlt, rfl⟩)
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        have hmem := C_A.disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        exact Or.inr (hVamb_tor ((S.basisA_subset_bdry j0 ⟨_, hmem.symm⟩).1))
    · exact Or.inr hV
  let c0 : Euc2 := punctureCenter g j0
  let r0 : ℝ := punctureRadius g
  have hr0_pos : 0 < r0 := punctureRadius_pos hg
  let r_col : ℝ := ‖c0‖ + (1 + ε_col) * r0
  have hrcol_lt : r_col < 1 := hε_in j0
  have hC_far' : ∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ → C.disc.framing p = S.baseMap (handleToEuc4 p) := by
    intro p hp
    refine hC_far p fun j => ?_
    rw [hFin_eq0 j]
    have htri : ‖(p.1 : Euc2)‖ - ‖c0‖ ≤ ‖(p.1 : Euc2) - c0‖ := norm_sub_norm_le _ _
    linarith
  -- Step 5: Exact affine core germ on `‖u - c0‖ < (1/2) * r0`:
  have hC_core_germ : ∀ u : Euc2, ‖u - c0‖ < (1 / 2) * r0 →
      discCoreMap4D C.disc =ᶠ[𝓝 u] fun x => discCoreMap4D D_h.disc (r0⁻¹ • (x - c0)) := fun u hu => by
    have h4 := hC_core_ev j0 (euc2ProdToEuc4 (u, 0))
      (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu) (by simp [euc4ToEuc2Prod_euc2ProdToEuc4])
    have hcont : Continuous (fun x : Euc2 => euc2ProdToEuc4 (x, 0)) :=
      euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)
    refine (h4.comp_tendsto hcont.continuousAt.tendsto).mono fun x hx => ?_
    simpa [discCoreMap4D, affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4] using hx
  -- Step 6: Self-DPs of `C` correspond bijectively & sign-preservingly to self-DPs of `D_h`:
  have hDh_dp_lt_half : ∀ p : orderedDPSet4D (discCoreMap4D D_h.disc), ‖p.1.1‖ < 1 / 2 ∧ ‖p.1.2‖ < 1 / 2 := fun p => by
    let q₁ : StandardHandle := (⟨p.1.1, p.2.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    let q₂ : StandardHandle := (⟨p.1.2, p.2.2.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hqEq : D_h.disc.framing q₁ = D_h.disc.framing q₂ := by
      rw [← D_h.disc.extMap_eq, ← D_h.disc.extMap_eq]; exact p.2.2.2.2
    constructor
    · by_contra hge
      exact p.2.2.2.1 (congrArg (fun q : StandardHandle => (q.1 : Euc2)) (hDh_col q₁ q₂ (not_lt.mp hge) hqEq))
    · by_contra hge
      exact p.2.2.2.1 (congrArg (fun q : StandardHandle => (q.1 : Euc2)) (hDh_col q₂ q₁ (not_lt.mp hge) hqEq.symm)).symm
  have hC_dp_in_hole : ∀ u₁ u₂ : Euc2, u₁ ∈ ClosedD2 → u₂ ∈ ClosedD2 → u₁ ≠ u₂ →
      discCoreMap4D C.disc u₁ = discCoreMap4D C.disc u₂ →
      ‖u₁ - c0‖ < (1 / 2) * r0 ∧ ‖u₂ - c0‖ < (1 / 2) * r0 ∧
        (r0⁻¹ • (u₁ - c0), r0⁻¹ • (u₂ - c0)) ∈ orderedDPSet4D (discCoreMap4D D_h.disc) := by
    intro u₁ u₂ hu₁ hu₂ hne hEq
    let p₁ : StandardHandle := (⟨u₁, hu₁⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    let p₂ : StandardHandle := (⟨u₂, hu₂⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hpEq : C.disc.framing p₁ = C.disc.framing p₂ := by
      rw [← C.disc.extMap_eq, ← C.disc.extMap_eq]; exact hEq
    have h1 : ‖u₁ - c0‖ < (1 / 2) * r0 := by
      by_contra hge
      exact hne (congrArg (fun p : StandardHandle => (p.1 : Euc2))
        (hC_noncore_inj p₁ p₂ (fun j => by rw [hFin_eq0 j]; exact not_lt.mp hge) hpEq))
    have h2 : ‖u₂ - c0‖ < (1 / 2) * r0 := by
      by_contra hge
      exact hne (congrArg (fun p : StandardHandle => (p.1 : Euc2))
        (hC_noncore_inj p₂ p₁ (fun j => by rw [hFin_eq0 j]; exact not_lt.mp hge) hpEq.symm)).symm
    have hn1 : ‖r0⁻¹ • (u₁ - c0)‖ < 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0_pos, inv_mul_lt_iff₀ hr0_pos]; linarith
    have hn2 : ‖r0⁻¹ • (u₂ - c0)‖ < 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0_pos, inv_mul_lt_iff₀ hr0_pos]; linarith
    refine ⟨h1, h2, mem_closedBall_zero_iff.mpr (by linarith), mem_closedBall_zero_iff.mpr (by linarith),
      fun h => hne (sub_left_injective (smul_right_injective Euc2 (inv_ne_zero hr0_pos.ne') h)),
      ((hC_core_germ u₁ h1).self_of_nhds).symm.trans (hEq.trans (hC_core_germ u₂ h2).self_of_nhds)⟩
  let e_self : orderedDPSet4D (discCoreMap4D D_h.disc) ≃ orderedDPSet4D (discCoreMap4D C.disc) :=
    { toFun := fun p =>
        let hlt := hDh_dp_lt_half p
        let u₁ := c0 + r0 • p.1.1; let u₂ := c0 + r0 • p.1.2
        have hd1 : ‖u₁ - c0‖ < (1 / 2) * r0 := by
          dsimp only [u₁]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr0_pos]; nlinarith
        have hd2 : ‖u₂ - c0‖ < (1 / 2) * r0 := by
          dsimp only [u₂]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr0_pos]; nlinarith
        have hu1 : ‖u₁‖ < 1 := by
          calc ‖u₁‖ = ‖c0 + (u₁ - c0)‖ := by rw [add_sub_cancel]
            _ ≤ ‖c0‖ + ‖u₁ - c0‖ := norm_add_le _ _
            _ < ‖c0‖ + r0 := by linarith
            _ < 1 := hcr_in j0
        have hu2 : ‖u₂‖ < 1 := by
          calc ‖u₂‖ = ‖c0 + (u₂ - c0)‖ := by rw [add_sub_cancel]
            _ ≤ ‖c0‖ + ‖u₂ - c0‖ := norm_add_le _ _
            _ < ‖c0‖ + r0 := by linarith
            _ < 1 := hcr_in j0
        ⟨(u₁, u₂), mem_closedBall_zero_iff.mpr hu1.le, mem_closedBall_zero_iff.mpr hu2.le,
          fun h => p.2.2.2.1 (smul_right_injective Euc2 hr0_pos.ne' (add_left_cancel h)),
          by
            rw [(hC_core_germ u₁ hd1).self_of_nhds, (hC_core_germ u₂ hd2).self_of_nhds]
            simp only [u₁, u₂, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr0_pos.ne', one_smul]
            exact p.2.2.2.2⟩
      invFun := fun z => ⟨(r0⁻¹ • (z.1.1 - c0), r0⁻¹ • (z.1.2 - c0)),
        (hC_dp_in_hole z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2).2.2⟩
      left_inv := fun p => Subtype.ext (Prod.ext
        (by dsimp only; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr0_pos.ne', one_smul])
        (by dsimp only; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr0_pos.ne', one_smul]))
      right_inv := fun z => Subtype.ext (Prod.ext
        (by dsimp only; rw [smul_smul, mul_inv_cancel₀ hr0_pos.ne', one_smul, add_sub_cancel])
        (by dsimp only; rw [smul_smul, mul_inv_cancel₀ hr0_pos.ne', one_smul, add_sub_cancel])) }
  have hsign_self : ∀ p : orderedDPSet4D (discCoreMap4D D_h.disc),
      manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) (e_self p).1.1 (e_self p).1.2 =
        manifoldTransverseSign4D orient (discCoreMap4D D_h.disc) (discCoreMap4D D_h.disc) p.1.1 p.1.2 := by
    intro p
    have hlt := hDh_dp_lt_half p
    set u₁ := c0 + r0 • p.1.1; set u₂ := c0 + r0 • p.1.2
    have hd1 : ‖u₁ - c0‖ < (1 / 2) * r0 := by
      dsimp only [u₁]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr0_pos]; nlinarith
    have hd2 : ‖u₂ - c0‖ < (1 / 2) * r0 := by
      dsimp only [u₂]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr0_pos]; nlinarith
    change manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) u₁ u₂ = _
    rw [manifoldTransverseSign4D_congr_nhds orient (hC_core_germ u₁ hd1) (hC_core_germ u₂ hd2)]
    let aff : Euc2 → Euc2 := fun x => r0⁻¹ • (x - c0)
    have haff_diff : ∀ x : Euc2, DifferentiableAt ℝ aff x := fun x =>
      ((differentiableAt_id).sub_const c0).const_smul r0⁻¹
    have haff_det : ∀ x : Euc2, 0 < LinearMap.det (fderiv ℝ aff x).toLinearMap := fun x =>
      det_fderiv_affInv2D_pos c0 hr0_pos x
    have haff1 : aff u₁ = p.1.1 := by simp [aff, u₁, smul_smul, inv_mul_cancel₀ hr0_pos.ne']
    have haff2 : aff u₂ = p.1.2 := by simp [aff, u₂, smul_smul, inv_mul_cancel₀ hr0_pos.ne']
    have hEq_core : discCoreMap4D D_h.disc (aff u₁) = discCoreMap4D D_h.disc (aff u₂) := by
      rw [haff1, haff2]; exact p.2.2.2.2
    change manifoldTransverseSign4D orient (discCoreMap4D D_h.disc ∘ aff) (discCoreMap4D D_h.disc ∘ aff) u₁ u₂ = _
    rw [manifoldTransverseSign4D_comp_diffeo_left orient
      (altBdy_discCore_diffAt D_h.disc _ (aff u₁) (mem_chart_source Euc4 _)) (haff_diff u₁) (haff_det u₁).ne',
      ite_eq_left (haff_det u₁), one_mul]
    rw [manifoldTransverseSign4D_comp_diffeo_right orient
      (altBdy_discCore_diffAt D_h.disc _ (aff u₂) (hEq_core ▸ mem_chart_source Euc4 _)) (haff_diff u₂) (haff_det u₂).ne',
      ite_eq_left (haff_det u₂), one_mul, haff1, haff2]
  have hC_ord_fin : (orderedDPSet4D (discCoreMap4D C.disc)).Finite := by
    let _ : Fintype (orderedDPSet4D (discCoreMap4D D_h.disc)) := hDh_ord_fin.fintype
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ e_self)
  have hC_ord_sum : ∑ q ∈ hC_ord_fin.toFinset,
      manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) q.1 q.2 = 0 := by
    let _ : Fintype (orderedDPSet4D (discCoreMap4D D_h.disc)) := hDh_ord_fin.fintype
    let _ : Fintype (orderedDPSet4D (discCoreMap4D C.disc)) := hC_ord_fin.fintype
    rw [altBdy_sum_toFinset_eq_fintype_sum hC_ord_fin, ← hDh_ord_sum,
      altBdy_sum_toFinset_eq_fintype_sum hDh_ord_fin, ← Equiv.sum_comp e_self]
    exact Finset.sum_congr rfl fun p _ => hsign_self p
  -- Step 7: EVERY crossing `(x, u)` of `D_self` with `C` lies strictly inside `‖u - c0‖ < (1/2) * r0`!
  have hCr_in_hole : ∀ x u : ClosedD2, D_self.disc.core x = C.disc.core u → ‖(u : Euc2) - c0‖ < (1 / 2) * r0 := by
    intro x u hEq
    by_contra hge
    let p₁ : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hp1_in_self : C.disc.framing p₁ ∈ range D_self.disc.core := ⟨x, hEq⟩
    rcases hC_rng ⟨p₁, rfl⟩ with (hB | hD) | hV
    · exact Set.disjoint_left.mp hS_disj_self (by rw [S.thickening_eq]; exact Or.inl hB) hp1_in_self
    · rcases mem_iUnion.mp hD with ⟨j, ⟨q, hqEq⟩⟩
      have hq_lt : ‖(q.1 : Euc2)‖ < 1 / 2 := by
        by_contra hqge
        exact Set.disjoint_left.mp hDh_col_disj_self ⟨q, not_lt.mp hqge, hqEq⟩ hp1_in_self
      have hu2_dist : ‖(c0 + r0 • q.1.1) - c0‖ < (1 / 2) * r0 := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr0_pos]; nlinarith
      have hu2_lt1 : ‖c0 + r0 • q.1.1‖ < 1 := by
        calc ‖c0 + r0 • q.1.1‖ ≤ ‖c0‖ + ‖r0 • q.1.1‖ := norm_add_le _ _
          _ = ‖c0‖ + r0 * ‖q.1.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0_pos]
          _ < ‖c0‖ + r0 := by nlinarith
          _ < 1 := hcr_in j0
      let p₂ : StandardHandle := (⟨c0 + r0 • q.1.1, mem_closedBall_zero_iff.mpr hu2_lt1.le⟩, q.2)
      have hp2_ev := (hC_core_ev j0 (handleToEuc4 p₂)
        (by simpa [p₂, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, c0, r0] using hu2_dist)
        (by simpa [p₂, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp q.2.2)).self_of_nhds
      have haff_p2 : affDisc4DInv c0 r0 (handleToEuc4 p₂) = handleToEuc4 q := by
        simp [affDisc4DInv, p₂, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hr0_pos.ne']
      have hp12_eq : C.disc.framing p₁ = C.disc.framing p₂ := by
        rw [← C.disc.extMap_eq p₂, hp2_ev]
        change C.disc.framing p₁ = D_h.disc.extMap (affDisc4DInv c0 r0 (handleToEuc4 p₂))
        rw [haff_p2, D_h.disc.extMap_eq q]; exact hqEq.symm
      have hp_eq := hC_noncore_inj p₁ p₂ (fun j' => by rw [hFin_eq0 j']; exact not_lt.mp hge) hp12_eq
      have hu_eq : u.1 = c0 + r0 • q.1.1 := congrArg (fun p : StandardHandle => (p.1 : Euc2)) hp_eq
      rw [hu_eq] at hge
      exact hge hu2_dist
    · rcases mem_iUnion.mp hV with ⟨j, hj⟩
      exact hj.2 hp1_in_self
  have hDh_cr_lt_half : ∀ x w : ClosedD2, D_self.disc.core x = D_h.disc.core w → ‖(w : Euc2)‖ < 1 / 2 := by
    intro x w hEq
    by_contra hge
    exact Set.disjoint_left.mp hDh_col_disj_self
      ⟨(w, ⟨0, mem_closedBall_self zero_le_one⟩), not_lt.mp hge, rfl⟩ ⟨x, hEq⟩
  let Cr_Dh : Set (ClosedD2 × ClosedD2) := {p | D_self.disc.core p.1 = D_h.disc.core p.2}
  let Cr_C : Set (ClosedD2 × ClosedD2) := {p | D_self.disc.core p.1 = C.disc.core p.2}
  let e_cr : Cr_Dh ≃ Cr_C :=
    { toFun := fun q =>
        let w := q.1.2
        have hw : ‖(w : Euc2)‖ < 1 / 2 := hDh_cr_lt_half q.1.1 w q.2
        have hd : ‖(c0 + r0 • w.1) - c0‖ < (1 / 2) * r0 := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr0_pos]; nlinarith
        have hu1 : ‖c0 + r0 • w.1‖ < 1 := by
          calc ‖c0 + r0 • w.1‖ ≤ ‖c0‖ + ‖r0 • w.1‖ := norm_add_le _ _
            _ = ‖c0‖ + r0 * ‖w.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0_pos]
            _ < ‖c0‖ + r0 := by nlinarith
            _ < 1 := hcr_in j0
        ⟨(q.1.1, ⟨c0 + r0 • w.1, mem_closedBall_zero_iff.mpr hu1.le⟩), by
          change D_self.disc.core q.1.1 = C.disc.core ⟨c0 + r0 • w.1, mem_closedBall_zero_iff.mpr hu1.le⟩
          rw [altBdy_core_eq_discCoreMap4D C.disc ⟨c0 + r0 • w.1, mem_closedBall_zero_iff.mpr hu1.le⟩]
          dsimp only
          rw [(hC_core_germ (c0 + r0 • w.1) hd).self_of_nhds]
          simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr0_pos.ne', one_smul]
          rw [← altBdy_core_eq_discCoreMap4D D_h.disc w]; exact q.2⟩
      invFun := fun q =>
        have hd : ‖(q.1.2 : Euc2) - c0‖ < (1 / 2) * r0 := hCr_in_hole q.1.1 q.1.2 q.2
        have hw : ‖r0⁻¹ • ((q.1.2 : Euc2) - c0)‖ < 1 / 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0_pos, inv_mul_lt_iff₀ hr0_pos]; linarith
        let w : ClosedD2 := ⟨r0⁻¹ • ((q.1.2 : Euc2) - c0), mem_closedBall_zero_iff.mpr (by linarith)⟩
        ⟨(q.1.1, w),
          q.2.trans ((altBdy_core_eq_discCoreMap4D C.disc q.1.2).trans
            (((hC_core_germ q.1.2.1 hd).self_of_nhds).trans
              (altBdy_core_eq_discCoreMap4D D_h.disc w).symm))⟩
      left_inv := fun q => Subtype.ext (Prod.ext rfl (Subtype.ext (by
        dsimp only; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr0_pos.ne', one_smul])))
      right_inv := fun q => Subtype.ext (Prod.ext rfl (Subtype.ext (by
        dsimp only; rw [smul_smul, mul_inv_cancel₀ hr0_pos.ne', one_smul, add_sub_cancel]))) }
  have hsign_cr : ∀ q : Cr_Dh,
      manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D C.disc) (e_cr q).1.1.1 (e_cr q).1.2.1 =
        manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_h.disc) q.1.1.1 q.1.2.1 := by
    intro q
    have hw : ‖(q.1.2 : Euc2)‖ < 1 / 2 := hDh_cr_lt_half q.1.1 q.1.2 q.2
    set u := c0 + r0 • q.1.2.1
    have hd : ‖u - c0‖ < (1 / 2) * r0 := by
      dsimp only [u]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr0_pos]; nlinarith
    change manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D C.disc) q.1.1.1 u = _
    rw [manifoldTransverseSign4D_congr_nhds orient Filter.EventuallyEq.rfl (hC_core_germ u hd)]
    let aff : Euc2 → Euc2 := fun x => r0⁻¹ • (x - c0)
    have haff_u : aff u = q.1.2.1 := by simp [aff, u, smul_smul, inv_mul_cancel₀ hr0_pos.ne']
    have hEq_core : discCoreMap4D D_self.disc q.1.1.1 = discCoreMap4D D_h.disc (aff u) := by
      rw [haff_u, ← altBdy_core_eq_discCoreMap4D D_self.disc q.1.1, ← altBdy_core_eq_discCoreMap4D D_h.disc q.1.2]
      exact q.2
    change manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_h.disc ∘ aff) q.1.1.1 u = _
    rw [manifoldTransverseSign4D_comp_diffeo_right orient
      (altBdy_discCore_diffAt D_h.disc _ (aff u) (hEq_core ▸ mem_chart_source Euc4 _))
      (((differentiableAt_id).sub_const c0).const_smul r0⁻¹)
      (det_fderiv_affInv2D_pos c0 hr0_pos u).ne',
      ite_eq_left (det_fderiv_affInv2D_pos c0 hr0_pos u), one_mul, haff_u]
  have hCrC_fin : Cr_C.Finite := by
    let _ : Fintype Cr_Dh := hDh_cr_fin.fintype
    exact Set.finite_coe_iff.mp (Finite.of_equiv Cr_Dh e_cr)
  have hCrC_sum : ∑ q ∈ hCrC_fin.toFinset,
      manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D C.disc) q.1.1 q.2.1 = 0 := by
    obtain ⟨hfin_dh, hsum_dh⟩ := hDh_cr_zero
    let _ : Fintype Cr_Dh := hfin_dh.fintype
    let _ : Fintype Cr_C := hCrC_fin.fintype
    rw [altBdy_sum_toFinset_eq_fintype_sum hCrC_fin, ← hsum_dh,
      altBdy_sum_toFinset_eq_fintype_sum hfin_dh, ← Equiv.sum_comp e_cr]
    exact Finset.sum_congr rfl fun q _ => hsign_cr q
  -- Assemble all conclusions!
  refine ⟨C, r_col, hrcol_lt, hC_far', hC_rng', hC_open', ?_, ?_, ?_,
    discSelfInterSignSum_eq_zero_of_sum_zero orient C.disc hC_ord_fin hC_ord_sum,
    ?_, hCrC_fin, ?_, ?_, ⟨hCrC_fin, hCrC_sum⟩⟩
  · -- Self-transversality of `C`:
    intro x y hxy hEq
    have hmem : (x.1, y.1) ∈ orderedDPSet4D (discCoreMap4D C.disc) :=
      ⟨x.2, y.2, fun h => hxy (Subtype.ext h), by rw [← altBdy_core_eq_discCoreMap4D, ← altBdy_core_eq_discCoreMap4D]; exact hEq⟩
    obtain ⟨p, hpEq⟩ := e_self.surjective ⟨(x.1, y.1), hmem⟩
    have hx1 : (e_self p).1.1 = x.1 := congrArg (fun z => z.1.1) hpEq
    have hy1 : (e_self p).1.2 = y.1 := congrArg (fun z => z.1.2) hpEq
    rw [← hx1, ← hy1, hsign_self p]
    refine hDh_tr ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2.1⟩ (fun h => p.2.2.2.1 (congrArg Subtype.val h)) ?_
    rw [altBdy_core_eq_discCoreMap4D, altBdy_core_eq_discCoreMap4D]; exact p.2.2.2.2
  · -- Finiteness of self-DPs of `C`:
    refine (hC_ord_fin.preimage (f := fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1))
      fun _ _ _ _ h => Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)).subset ?_
    rintro ⟨x, y⟩ ⟨hxy, hEq⟩
    exact ⟨x.2, y.2, fun h => hxy (Subtype.ext h), by rw [← altBdy_core_eq_discCoreMap4D, ← altBdy_core_eq_discCoreMap4D]; exact hEq⟩
  · -- Self triple-freeness of `C`:
    intro x y z hxy hxz hyz h12 h13
    have hc12 : discCoreMap4D C.disc x.1 = discCoreMap4D C.disc y.1 := by
      rw [← altBdy_core_eq_discCoreMap4D, ← altBdy_core_eq_discCoreMap4D]; exact h12
    have hc13 : discCoreMap4D C.disc x.1 = discCoreMap4D C.disc z.1 := by
      rw [← altBdy_core_eq_discCoreMap4D, ← altBdy_core_eq_discCoreMap4D]; exact h13
    obtain ⟨_, _, hdp12⟩ := hC_dp_in_hole x.1 y.1 x.2 y.2 (fun h => hxy (Subtype.ext h)) hc12
    obtain ⟨_, _, hdp13⟩ := hC_dp_in_hole x.1 z.1 x.2 z.2 (fun h => hxz (Subtype.ext h)) hc13
    let a : ClosedD2 := ⟨r0⁻¹ • (x.1 - c0), hdp12.1⟩
    let b' : ClosedD2 := ⟨r0⁻¹ • (y.1 - c0), hdp12.2.1⟩
    let c' : ClosedD2 := ⟨r0⁻¹ • (z.1 - c0), hdp13.2.1⟩
    have hab : a ≠ b' := fun h => hxy (Subtype.ext (sub_left_injective (smul_right_injective Euc2 (inv_ne_zero hr0_pos.ne') (congrArg Subtype.val h))))
    have hac : a ≠ c' := fun h => hxz (Subtype.ext (sub_left_injective (smul_right_injective Euc2 (inv_ne_zero hr0_pos.ne') (congrArg Subtype.val h))))
    have hbc : b' ≠ c' := fun h => hyz (Subtype.ext (sub_left_injective (smul_right_injective Euc2 (inv_ne_zero hr0_pos.ne') (congrArg Subtype.val h))))
    exact hDh_nt a b' c' hab hac hbc
      (by rw [altBdy_core_eq_discCoreMap4D, altBdy_core_eq_discCoreMap4D]; exact hdp12.2.2.2)
      (by rw [altBdy_core_eq_discCoreMap4D, altBdy_core_eq_discCoreMap4D]; exact hdp13.2.2.2)
  · -- Cross-transversality of `(D_self, C)`:
    intro x u hEq
    obtain ⟨q, hqEq⟩ := e_cr.surjective ⟨(x, u), hEq⟩
    rw [← congrArg (fun z => z.1.1.1) hqEq, ← congrArg (fun z => z.1.2.1) hqEq, hsign_cr q]
    exact hDh_cr_tr q.1.1 q.1.2 q.2
  · -- No self-DP of `D_self` hits `C`:
    intro x₁ x₂ u h12 hEq hHit
    let q : Cr_Dh := e_cr.symm ⟨(x₁, u), hHit⟩
    exact hDh_nt_self x₁ x₂ q.1.2 h12 hEq q.2
  · -- No self-DP of `C` hits `D_self`:
    intro x u₁ u₂ h12 hEq hHit
    have hc12 : discCoreMap4D C.disc u₁.1 = discCoreMap4D C.disc u₂.1 := by
      rw [← altBdy_core_eq_discCoreMap4D, ← altBdy_core_eq_discCoreMap4D]; exact hEq
    obtain ⟨h1, h2, hdp12⟩ := hC_dp_in_hole u₁.1 u₂.1 u₁.2 u₂.2 (fun h => h12 (Subtype.ext h)) hc12
    let w₁ : ClosedD2 := ⟨r0⁻¹ • (u₁.1 - c0), hdp12.1⟩
    let w₂ : ClosedD2 := ⟨r0⁻¹ • (u₂.1 - c0), hdp12.2.1⟩
    have hw12 : w₁ ≠ w₂ := fun h => h12 (Subtype.ext (sub_left_injective (smul_right_injective Euc2 (inv_ne_zero hr0_pos.ne') (congrArg Subtype.val h))))
    have hwEq : D_h.disc.core w₁ = D_h.disc.core w₂ := by
      rw [altBdy_core_eq_discCoreMap4D, altBdy_core_eq_discCoreMap4D]; exact hdp12.2.2.2
    have hwHit : D_h.disc.core w₁ = D_self.disc.core x :=
      (altBdy_core_eq_discCoreMap4D D_h.disc w₁).trans
        (((hC_core_germ u₁.1 h1).self_of_nhds).symm.trans
          ((altBdy_core_eq_discCoreMap4D C.disc u₁).symm.trans hHit))
    exact hDh_nt_D x w₁ w₂ hw12 hwEq hwHit

set_option maxHeartbeats 3200000 in
/-- **Cross-Balanced Exterior Dual Contraction (`exists_v3_exterior_dual_crossBalanced_ST`)**:
Upgrades `exists_v3_exterior_dual_contraction_ST` so that the exterior contraction cap `D_contr`
is BOTH self-balanced (`discSelfInterSignSum P.orient D_contr.disc = 0`) AND **cross-balanced**
against `D_self_std` (cross-transverse, cross-finite, jointly triple-free, with
`∑ sign(D_self_std, D_contr) = 0`)! -/
theorem exists_v3_exterior_dual_crossBalanced_ST
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (k : OG.κ) (i : Height2CapIndex (G_W k))
    (D_self : SmoothCap4D (height2CapBoundary (G_W k) i))
    (D_dual : SmoothCap4D (height2CapBoundary (G_W k) (height2CapDualIndex (G_W k) i)))
    (hSelf_body : ∀ l, Disjoint (D_self.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hDual_body : ∀ l, Disjoint (D_dual.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hSelf_sign : ∀ x y : ClosedD2, x ≠ y → D_self.disc.core x = D_self.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_self.disc) (discCoreMap4D D_self.disc) x.1 y.1 ≠ 0)
    (hSelf_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_self.disc.core p.1 = D_self.disc.core p.2}.Finite)
    (hSelf_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_self.disc.core x = D_self.disc.core y → D_self.disc.core x ≠ D_self.disc.core z)
    (hDual_sign : ∀ x y : ClosedD2, x ≠ y → D_dual.disc.core x = D_dual.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_dual.disc) (discCoreMap4D D_dual.disc) x.1 y.1 ≠ 0)
    (hDual_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_dual.disc.core p.1 = D_dual.disc.core p.2}.Finite)
    (hDual_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_dual.disc.core x = D_dual.disc.core y → D_dual.disc.core x ≠ D_dual.disc.core z)
    (U_amb : Set M) (hUamb_open : IsOpen U_amb)
    (hUamb_core : extCoreBody (G_W k) ⊆ U_amb)
    (hUamb_K : Disjoint U_amb OG.obstacleW)
    (hUamb_foreign : ∀ l, l ≠ k → Disjoint U_amb (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hSelf_open_U : D_self.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb)
    (hDual_open_U : D_dual.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb) :
    ∃ (D_self_std : SmoothCap4D (height2CapBoundary (G_W k) i))
      (b_merid : FramedDiskBoundary M OG.obstacleW)
      (P₂ : SmoothModelSurfaceStage4D b_merid)
      (D_merid : SmoothCap4D b_merid)
      (D_contr : SmoothCap4D b_merid),
      D_self_std.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb ∧
      (∀ l, Disjoint (D_self_std.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ x y : ClosedD2, x ≠ y → D_self_std.disc.core x = D_self_std.disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D D_self_std.disc) (discCoreMap4D D_self_std.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_self_std.disc.core p.1 = D_self_std.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D_self_std.disc.core x = D_self_std.disc.core y → D_self_std.disc.core x ≠ D_self_std.disc.core z) ∧
      discSelfInterSignSum P.orient D_self_std.disc = discSelfInterSignSum P.orient D_self.disc ∧
      P₂.toThickened.thickening ⊆ U_amb ∧
      (∀ l, Disjoint P₂.toThickened.thickening (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      Disjoint P₂.toThickened.thickening (range D_self_std.disc.core) ∧
      range D_merid.disc.framing ⊆ U_amb ∧
      (∀ l, Disjoint (range D_merid.disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      Injective D_merid.disc.framing ∧
      range D_contr.disc.framing ⊆ U_amb ∧
      (∀ l, Disjoint (range D_contr.disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      Disjoint (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      (∃ u_hit : ClosedD2, (u_hit : Euc2) ∈ OpenD2 ∧
        (∀ u q : ClosedD2, D_self_std.disc.core u = D_merid.disc.core q ↔
          u = u_hit ∧ q = ⟨0, mem_closedBall_self zero_le_one⟩) ∧
        IsManifoldTransverseAt 4 (discCoreMap4D D_self_std.disc) (discCoreMap4D D_merid.disc) u_hit.1 0 ∧
        |manifoldTransverseSign4D P.orient (discCoreMap4D D_self_std.disc) (discCoreMap4D D_merid.disc) u_hit.1 0| = 1) ∧
      (∀ x y : ClosedD2, x ≠ y → D_contr.disc.core x = D_contr.disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D D_contr.disc) (discCoreMap4D D_contr.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_contr.disc.core p.1 = D_contr.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D_contr.disc.core x = D_contr.disc.core y → D_contr.disc.core x ≠ D_contr.disc.core z) ∧
      discSelfInterSignSum P.orient D_contr.disc = 0 ∧
      (∀ x u : ClosedD2, D_self_std.disc.core x = D_contr.disc.core u →
        manifoldTransverseSign4D P.orient (discCoreMap4D D_self_std.disc) (discCoreMap4D D_contr.disc) x.1 u.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | D_self_std.disc.core p.1 = D_contr.disc.core p.2}.Finite ∧
      (∀ x₁ x₂ u : ClosedD2, x₁ ≠ x₂ → D_self_std.disc.core x₁ = D_self_std.disc.core x₂ →
        D_self_std.disc.core x₁ ≠ D_contr.disc.core u) ∧
      (∀ x u₁ u₂ : ClosedD2, u₁ ≠ u₂ → D_contr.disc.core u₁ = D_contr.disc.core u₂ →
        D_contr.disc.core u₁ ≠ D_self_std.disc.core x) ∧
      (∃ hfin_cr : {p : ClosedD2 × ClosedD2 | D_self_std.disc.core p.1 = D_contr.disc.core p.2}.Finite,
        ∑ q ∈ hfin_cr.toFinset,
          manifoldTransverseSign4D P.orient (discCoreMap4D D_self_std.disc) (discCoreMap4D D_contr.disc) q.1.1 q.2.1 = 0) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let _ : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  let S := height2BranchStage (G_W k) i.1
  let h := height2CapHandle (G_W k) i
  let side := height2CapSide (G_W k) i
  let i_dual := height2CapDualIndex (G_W k) i
  have hTorSubS : S.torusMap h '' modelPuncturedTorus4D ⊆ S.toThickened.thickening := by
    rw [S.thickening_eq]
    exact (subset_iUnion (fun t => S.torusMap t '' modelPuncturedTorus4D) h).trans subset_union_right
  -- Step 1: Standardize `D_self` and `D_dual` collars cleanly inside `U_amb`.
  obtain ⟨D_self_std, δ_s, Λ_s, hδs0, hδs8, hΛs0, hΛs1, _, hSeCol, _, hSeOpenU, hSeBody,
      _, _, _, hSeDP, hSeSignEq, hSeSum⟩ :=
    exists_v3_standardized_extCollar_cap k i D_self hSelf_body U_amb hUamb_open hUamb_core
      hUamb_K hUamb_foreign hSelf_open_U ∅ isClosed_empty (Set.empty_disjoint _)
  obtain ⟨D_dual_std, δ_d, Λ_d, hδd0, hδd8, hΛd0, hΛd1, _, hDuCol, _, hDuOpenU, hDuBody,
      _, _, _, hDuDP, hDuSignEq, _⟩ :=
    exists_v3_standardized_extCollar_cap k i_dual D_dual hDual_body U_amb hUamb_open hUamb_core
      hUamb_K hUamb_foreign hDual_open_U ∅ isClosed_empty (Set.empty_disjoint _)
  have hSelfStd_sign : ∀ x y : ClosedD2, x ≠ y → D_self_std.disc.core x = D_self_std.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_self_std.disc) (discCoreMap4D D_self_std.disc) x.1 y.1 ≠ 0 := by
    intro x y hxy hEq
    rw [hSeSignEq P.orient x y hxy hEq]
    exact hSelf_sign x y hxy ((hSeDP x y hxy).mp hEq)
  have hSelfStd_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_self_std.disc.core p.1 = D_self_std.disc.core p.2}.Finite :=
    hSelf_fin.subset fun p hp => ⟨hp.1, (hSeDP p.1 p.2 hp.1).mp hp.2⟩
  have hSelfStd_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_self_std.disc.core x = D_self_std.disc.core y → D_self_std.disc.core x ≠ D_self_std.disc.core z := by
    intro x y z hxy hxz hyz h12 h13
    exact hSelf_nt x y z hxy hxz hyz ((hSeDP x y hxy).mp h12) ((hSeDP x z hxz).mp h13)
  have hDuCol' : ∀ p : StandardHandle, 1 - δ_d / 4 ≤ ‖(p.1 : Euc2)‖ →
      D_dual_std.disc.framing p = S.torusMap h (extBasisModel4D (!side) (collarLinMap Λ_d (handleToEuc4 p))) := by
    intro p hp
    have h1 := hDuCol p hp
    have hEqH : height2CapHandle (G_W k) i_dual = h := height2CapHandle_dual (G_W k) i
    have hEqS : height2CapSide (G_W k) i_dual = !side := height2CapSide_dual (G_W k) i
    change D_dual_std.disc.framing p =
      S.torusMap (height2CapHandle (G_W k) i_dual)
        (extBasisModel4D (height2CapSide (G_W k) i_dual) (collarLinMap Λ_d (handleToEuc4 p))) at h1
    rwa [hEqH, hEqS] at h1
  have hDualStd_sign : ∀ x y : ClosedD2, x ≠ y → D_dual_std.disc.core x = D_dual_std.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_dual_std.disc) (discCoreMap4D D_dual_std.disc) x.1 y.1 ≠ 0 := by
    intro x y hxy hEq
    rw [hDuSignEq P.orient x y hxy hEq]
    exact hDual_sign x y hxy ((hDuDP x y hxy).mp hEq)
  -- Step 2: Build exterior torus stage `P₂`, embedded `D_merid0`, and `K_A`!
  let RestBody : Set M := (G_W k).stage1.toThickened.thickening ∪
    ⋃ br' : {br' : Fin (G_W k).stage1.toThickened.genus ⊕ Fin (G_W k).stage1.toThickened.genus // br' ≠ i.1},
      (height2BranchStage (G_W k) br'.1).toThickened.thickening
  have hRest_closed : IsClosed RestBody := isClosed_rest_of_body (G_W k) i.1
  let V_ext : Set M := U_amb ∩ RestBodyᶜ
  have hVext_open : IsOpen V_ext := hUamb_open.inter hRest_closed.isOpen_compl
  have hVext_tor : S.torusMap h '' modelPuncturedTorus4D ⊆ V_ext := fun x hx =>
    ⟨hUamb_core (by
        rcases i with ⟨br, _⟩
        cases br with
        | inl j => exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hTorSubS hx⟩))
        | inr j => exact Or.inr (mem_iUnion.mpr ⟨j, hTorSubS hx⟩)),
      fun hr => Set.disjoint_left.mp (stage2_torus_disjoint_rest_of_body (G_W k) i.1 h) hx hr⟩
  have hVext_K : Disjoint V_ext OG.obstacleW := hUamb_K.mono_left inter_subset_left
  have hVext_sdiff_body : ∀ l, Disjoint (V_ext \ S.toThickened.thickening) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := by
    intro l
    by_cases hlk : l = k
    · subst hlk
      refine (Disjoint.union_right disjoint_sdiff_left ?_).mono_right
        (bodyCarrier_subset_branch_union_rest (G_W l) i.1)
      exact disjoint_compl_left.mono_left (sdiff_subset.trans inter_subset_right)
    · exact (hUamb_foreign l hlk).mono_left (sdiff_subset.trans inter_subset_left)
  obtain ⟨b_merid, P₂, D_merid0, K_A, ε, η, hP2g, _hε0, _hη0, _hηε, _hεhi, _hP2img, _hP2bB,
      hP2_sub, hM0_sub, hM0_inj, hM0_disj_P2, hP2_disj_self, hM0_disj_KA,
      _hKA_rng_sub, hKA_open_sub, hKA_disj_P2, hHit0, hKA_sign, _hKA_fin, _hKA_nt⟩ :=
    exists_exterior_torus_stage_ST S h side D_self_std D_dual_std
      hδs0 hδs8 hΛs0 hΛs1 hδd0 hδd8 hΛd0 hΛd1
      hSeCol hDuCol'
      ((hSeBody k).mono_right (sepHeight2_branch_subset_body (G_W k) i.1))
      ((hDuBody k).mono_right (sepHeight2_branch_subset_body (G_W k) i.1))
      V_ext hVext_open hVext_tor hVext_K
  have hKA_open_body : ∀ l, Disjoint (K_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := fun l => (hDuBody l).mono_left hKA_open_sub
  have hKA_bdy_sub_P2 : range (P₂.toThickened.basisA ⟨0, P₂.genus_pos⟩).map ⊆ P₂.toThickened.thickening :=
    P₂.toThickened.basisA_subset ⟨0, P₂.genus_pos⟩
  have hKA_full_body : ∀ l, Disjoint (range K_A.disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := fun l =>
    ((hKA_open_body l).union_left ((hVext_sdiff_body l).mono_left (hKA_bdy_sub_P2.trans hP2_sub))).mono_left
      (sepCap_range_subset_open_union_boundary K_A)
  have hKA_full_U : range K_A.disc.framing ⊆ U_amb :=
    (sepCap_range_subset_open_union_boundary K_A).trans
      (union_subset (hKA_open_sub.trans hDuOpenU)
        (hKA_bdy_sub_P2.trans (hP2_sub.trans (sdiff_subset.trans inter_subset_left))))
  -- Step 3: Thin `K_A` off `range D_merid0.disc.core`, THEN perturb `K_A'` generically against `D_self_std`!
  have hM0_core_closed : IsClosed (range D_merid0.disc.core) :=
    (isCompact_range D_merid0.disc.core.continuous).isClosed
  have hP2_tor_disj_M0core : Disjoint (P₂.torusMap ⟨0, P₂.genus_pos⟩ '' modelPuncturedTorus4D)
      (range D_merid0.disc.core) := by
    rw [Set.disjoint_left]
    rintro x hxT ⟨u, rfl⟩
    by_cases hu : (u : Euc2) ∈ OpenD2
    · have hMemP2 : D_merid0.disc.core u ∈ P₂.toThickened.thickening := by
        rw [P₂.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨⟨0, P₂.genus_pos⟩, hxT⟩)
      exact Set.disjoint_left.mp hM0_disj_P2 ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩ hMemP2
    · have hu1 : ‖(u : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt fun hlt => hu (mem_ball_zero_iff.mpr hlt))
      let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy P₂ ⟨0, P₂.genus_pos⟩) hxT
        ⟨q, (D_merid0.disc.agrees_boundary q).symm⟩
  have hKA_coreBdy_sub : range K_A.disc.core ∪ range (P₂.toThickened.basisA ⟨0, P₂.genus_pos⟩).map ⊆
      (range D_merid0.disc.core)ᶜ :=
    union_subset (fun x hx hM => Set.disjoint_left.mp hM0_disj_KA hM hx)
      (fun x hx hM => Set.disjoint_left.mp hP2_tor_disj_M0core ((P₂.basisA_subset_bdry ⟨0, P₂.genus_pos⟩ hx).1) hM)
  obtain ⟨K_A', hKA'_M0, hKA'_rng, hKA'_open, hKA'_coreMap, hKA'_coreEq, _⟩ :=
    K_A.exists_thinning_into_open hM0_core_closed.isOpen_compl hKA_coreBdy_sub
  have hSelfStd_disj_bKA : Disjoint (range D_self_std.disc.core ∪ range (height2CapBoundary (G_W k) i).map)
      (range (P₂.toThickened.basisA ⟨0, P₂.genus_pos⟩).map) :=
    Disjoint.union_left
      (hP2_disj_self.symm.mono_right hKA_bdy_sub_P2)
      (((hVext_sdiff_body k).mono_left (hKA_bdy_sub_P2.trans hP2_sub)).symm.mono_left
        (height2CapBoundary_subset_body (G_W k) i))
  have hKA'_disj_bSelf : Disjoint (range K_A'.disc.framing) (range (height2CapBoundary (G_W k) i).map) :=
    ((hKA_full_body k).mono_left hKA'_rng).mono_right (height2CapBoundary_subset_body (G_W k) i)
  have hKA'_sign : ∀ x y : ClosedD2, x ≠ y → K_A'.disc.core x = K_A'.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D K_A'.disc) (discCoreMap4D K_A'.disc) x.1 y.1 ≠ 0 := by
    intro x y hxy hEq
    rw [hKA'_coreMap]; rw [hKA'_coreEq x, hKA'_coreEq y] at hEq
    exact hKA_sign P.orient x y hxy hEq hDualStd_sign
  obtain ⟨K_A'', hKA''_rng, hKA''_open, _, hKA''_sign, hKA''_fin, hKA''_nt,
      hKA''_cr_tr, hKA''_cr_fin, hKA''_nt_self, hKA''_nt_KA⟩ :=
    hybrid_make_KA_generic_vs_self P.orient D_self_std hSelfStd_fin hSelfStd_disj_bKA
      K_A' hKA'_disj_bSelf hKA'_sign ∅ Set.finite_empty (Set.empty_disjoint _)
  -- Step 4: Cross-balanced genus-1 contraction of `P₂` along `K_A''` inside `V_P2`!
  have hS_closed : IsClosed S.toThickened.thickening := S.toThickened.isCompact_thickening.isClosed
  let V_P2 : Set M := (V_ext ∩ S.toThickened.thickeningᶜ) ∩ (range D_merid0.disc.core)ᶜ
  have hVP2_open : IsOpen V_P2 := (hVext_open.inter hS_closed.isOpen_compl).inter hM0_core_closed.isOpen_compl
  have hVP2_tor : P₂.torusMap ⟨0, P₂.genus_pos⟩ '' modelPuncturedTorus4D ⊆ V_P2 := fun x hx =>
    ⟨hP2_sub (by rw [P₂.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨⟨0, P₂.genus_pos⟩, hx⟩)),
     fun hM => Set.disjoint_left.mp hP2_tor_disj_M0core hx hM⟩
  have hVP2_K : Disjoint V_P2 OG.obstacleW := hVext_K.mono_left (inter_subset_left.trans inter_subset_left)
  obtain ⟨D_contr, r_col, hr_col, hContr_col, hContr_rng, hContr_open,
      hContr_sign, hContr_fin, hContr_nt, hContr_bal,
      hContr_cr_tr, hContr_cr_fin, hContr_nt_self, hContr_nt_contr, hContr_cr_zero⟩ :=
    altBdy_contractGenus1_crossBalanced P.orient P₂ hP2g K_A''
      (hKA_disj_P2.mono_left (hKA''_open.trans hKA'_open))
      hKA''_sign hKA''_fin hKA''_nt D_self_std hP2_disj_self
      (hKA'_disj_bSelf.mono_left hKA''_rng) hSelfStd_fin
      hKA''_cr_tr hKA''_cr_fin hKA''_nt_self hKA''_nt_KA
      V_P2 hVP2_open hVP2_tor hVP2_K
  have hContr_U : range D_contr.disc.framing ⊆ U_amb :=
    hContr_rng.trans (union_subset
      (union_subset (hP2_sub.trans (sdiff_subset.trans inter_subset_left))
        (hKA''_rng.trans (hKA'_rng.trans hKA_full_U)))
      (inter_subset_left.trans (inter_subset_left.trans inter_subset_left)))
  have hContr_body : ∀ l, Disjoint (range D_contr.disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := fun l =>
    (Disjoint.union_left
      (Disjoint.union_left ((hVext_sdiff_body l).mono_left hP2_sub)
        ((hKA_full_body l).mono_left (hKA''_rng.trans hKA'_rng)))
      ((hVext_sdiff_body l).mono_left inter_subset_left)).mono_left hContr_rng
  -- Step 5: Thin `D_merid0` via `thinNormal` off `D_contr`'s compact interior `{‖p.1‖ ≤ max (1/2) r_col}`!
  let r_cut : ℝ := max (1 / 2) r_col
  have hr_cut_lt : r_cut < 1 := max_lt (by norm_num) hr_col
  let K_cin : Set M := D_contr.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r_cut}
  have hKcin_closed : IsClosed K_cin :=
    ((isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))
      continuous_const).isCompact.image D_contr.disc.framing.continuous).isClosed
  have hKcin_sub_open : K_cin ⊆ D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, mem_ball_zero_iff.mpr (lt_of_le_of_lt hp hr_cut_lt), rfl⟩
  have hContrOpen_disj_M0core : Disjoint
      (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (range D_merid0.disc.core) := by
    refine (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_).mono_left hContr_open
    · rw [Set.disjoint_left]
      rintro x ⟨hxP2, hxNb⟩ ⟨u, rfl⟩
      by_cases hu : (u : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp hM0_disj_P2 ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩ hxP2
      · have hu1 : ‖(u : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt fun hlt => hu (mem_ball_zero_iff.mpr hlt))
        let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
        exact hxNb ⟨q, (D_merid0.disc.agrees_boundary q).symm⟩
    · exact disjoint_compl_left.mono_left (((image_subset_range _ _).trans hKA''_rng).trans hKA'_M0)
    · exact disjoint_compl_left.mono_left inter_subset_right
  have hBdy_sub_pre : {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1} ⊆ D_merid0.disc.framing ⁻¹' K_cinᶜ := by
    intro p hp
    let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp⟩
    change D_merid0.disc.framing p ∉ K_cin
    rw [D_merid0.disc.agrees_boundary q]
    exact fun hK => Set.disjoint_left.mp D_contr.open_disj_bdy (hKcin_sub_open hK) ⟨q, rfl⟩
  let S_att_H : Set StandardHandle := {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1}
  have hSatt_cpt : IsCompact S_att_H :=
    (isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const).isCompact
  obtain ⟨η_b, hηb_pos, hηb_sub⟩ := hSatt_cpt.exists_thickening_subset_open
    (hKcin_closed.isOpen_compl.preimage D_merid0.disc.framing.continuous) hBdy_sub_pre
  let R_m : ℝ := max (1 / 2) (1 - η_b / 2)
  have hRm0 : 0 < R_m := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hRm1 : R_m < 1 := max_lt (by norm_num) (by linarith)
  have hCol_avoid : ∀ p : StandardHandle, R_m ≤ ‖(p.1 : Euc2)‖ → D_merid0.disc.framing p ∉ K_cin := by
    intro p hp
    have hp_pos : 0 < ‖(p.1 : Euc2)‖ := by linarith [hRm0]
    let u₁ : Euc2 := ‖(p.1 : Euc2)‖⁻¹ • (p.1 : Euc2)
    have hu₁ : ‖u₁‖ = 1 := by
      dsimp only [u₁]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp_pos, inv_mul_cancel₀ hp_pos.ne']
    let q : StandardHandle := (⟨u₁, mem_closedBall_zero_iff.mpr hu₁.le⟩, p.2)
    have hdist : dist p q < η_b := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq, dist_eq_norm]
      have hsub : (p.1 : Euc2) - u₁ = (‖(p.1 : Euc2)‖ - 1) • u₁ := by
        dsimp only [u₁]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, hu₁, mul_one,
        abs_of_nonpos (by linarith [mem_closedBall_zero_iff.mp p.1.2])]
      have : 1 - η_b / 2 ≤ R_m := le_max_right _ _
      linarith
    exact hηb_sub (Metric.mem_thickening_iff.mpr ⟨q, hu₁, hdist⟩)
  let L_m : Set Euc4 := euc2ProdToEuc4 '' (closedBall (0 : Euc2) R_m ×ˢ {(0 : Euc2)})
  have hLm_cpt : IsCompact L_m :=
    ((isCompact_closedBall _ _).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hLm_sub : L_m ⊆ D_merid0.disc.extMap ⁻¹' K_cinᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hv0 : v = 0 := hv; subst v
    let a : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hu).trans hRm1.le)⟩
    change D_merid0.disc.extMap (handleToEuc4 (a, ⟨0, mem_closedBall_self zero_le_one⟩)) ∉ K_cin
    rw [D_merid0.disc.extMap_eq]
    exact fun hK => Set.disjoint_left.mp hContrOpen_disj_M0core (hKcin_sub_open hK) ⟨a, rfl⟩
  obtain ⟨η_m, hηm_pos, hηm_sub⟩ := hLm_cpt.exists_thickening_subset_open
    (hKcin_closed.isOpen_compl.preimage D_merid0.disc.contMDiff_extMap.continuous) hLm_sub
  let ρ_m : ℝ := min 1 (η_m / 2)
  have hρm0 : 0 < ρ_m := lt_min zero_lt_one (by positivity)
  have hρm1 : ρ_m ≤ 1 := min_le_left _ _
  let D_merid : SmoothCap4D b_merid := D_merid0.thinNormal hρm0 hρm1 hRm0 hRm1
  have hM_rng : range D_merid.disc.framing ⊆ range D_merid0.disc.framing :=
    D_merid0.thinNormal_range_subset hρm0 hρm1 hRm0 hRm1
  have hM_open : D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      D_merid0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
    D_merid0.thinNormal_open_subset hρm0 hρm1 hRm0 hRm1
  have hM_coreEq : ∀ u : ClosedD2, D_merid.disc.core u = D_merid0.disc.core u :=
    D_merid0.thinNormal_core_eq hρm0 hρm1 hRm0 hRm1
  have hM_coreMap : discCoreMap4D D_merid.disc = discCoreMap4D D_merid0.disc := by
    funext u
    change D_merid0.disc.extMap (thinNormalMap4D ρ_m R_m (euc2ProdToEuc4 (u, 0))) = _
    rw [thinNormalMap4D_core]; rfl
  have hM_inj : Injective D_merid.disc.framing := by
    intro p₁ p₂ hEq
    have h1 : D_merid.disc.extMap (handleToEuc4 p₁) = D_merid.disc.extMap (handleToEuc4 p₂) := by
      rw [D_merid.disc.extMap_eq, D_merid.disc.extMap_eq, hEq]
    change D_merid0.disc.extMap (thinNormalMap4D ρ_m R_m (handleToEuc4 p₁)) =
      D_merid0.disc.extMap (thinNormalMap4D ρ_m R_m (handleToEuc4 p₂)) at h1
    let mkH : StandardHandle → StandardHandle := fun p =>
      let s : ℝ := thinNormalScale ρ_m R_m ‖(p.1 : Euc2)‖
      (p.1, ⟨s • p.2.1, by
        have hs0 : 0 ≤ s := le_trans hρm0.le (thinNormalScale_bounds hρm1 _).1
        have hs1 : s ≤ 1 := (thinNormalScale_bounds hρm1 _).2
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
    have hmk : ∀ p : StandardHandle, thinNormalMap4D ρ_m R_m (handleToEuc4 p) = handleToEuc4 (mkH p) := fun p => by
      simp [thinNormalMap4D, mkH, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hmk p₁, hmk p₂, D_merid0.disc.extMap_eq, D_merid0.disc.extMap_eq] at h1
    have hmkEq := hM0_inj h1
    have hT := (hmk p₁).trans ((congrArg handleToEuc4 hmkEq).trans (hmk p₂).symm)
    have hinv := congrArg (thinNormalInv4D ρ_m R_m) hT
    rw [thinNormalMap4D_leftInv hρm0 hρm1, thinNormalMap4D_leftInv hρm0 hρm1] at hinv
    exact isEmbedding_handleToEuc4.injective hinv
  have hM_disj_Kcin : Disjoint (range D_merid.disc.framing) K_cin := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hK
    by_cases hpr : ‖(p.1 : Euc2)‖ ≤ R_m
    · rw [D_merid0.thinNormal_framing_of_le hρm0 hρm1 hRm0 hRm1 p hpr] at hK
      have hth : scaleV4D ρ_m (handleToEuc4 p) ∈ Metric.thickening η_m L_m := by
        refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
          ⟨(p.1.1, 0), ⟨mem_closedBall_zero_iff.mpr hpr, rfl⟩, rfl⟩, ?_⟩
        rw [dist_eq_norm]; unfold scaleV4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hle := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ_m • p.2.1) p.1.1 0
        rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρm0] at hle
        have hρle : ρ_m ≤ η_m / 2 := min_le_right _ _
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]
      exact hηm_sub hth hK
    · let s : ℝ := thinNormalScale ρ_m R_m ‖(p.1 : Euc2)‖
      have hs0 : 0 ≤ s := le_trans hρm0.le (thinNormalScale_bounds hρm1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρm1 _).2
      let q : StandardHandle := (p.1, ⟨s • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
      exact hCol_avoid q (le_of_not_ge hpr) hK
  have hM_open_disj_Contr_open : Disjoint
      (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
    rw [Set.disjoint_left]
    rintro x hxM ⟨p, hp, rfl⟩
    by_cases hpr : ‖(p.1 : Euc2)‖ ≤ r_cut
    · exact Set.disjoint_left.mp hM_disj_Kcin (image_subset_range _ _ hxM) ⟨p, hpr, rfl⟩
    · have hp_gt : r_cut < ‖(p.1 : Euc2)‖ := lt_of_not_ge hpr
      have hEqP2 : D_contr.disc.framing p = P₂.baseMap (handleToEuc4 p) :=
        hContr_col p ((le_max_right _ _).trans hp_gt.le)
      have hp_punc : p ∈ puncturedDiscBase P₂.toThickened.genus P₂.genus_pos := fun j => by
        by_contra hlt
        have hlt14 := punctureBall_norm_lt_quarter P₂.genus_pos j (le_of_not_ge hlt)
        have hge12 : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc2)‖ := (le_max_left _ _).trans hp_gt.le
        linarith
      exact Set.disjoint_left.mp hM0_disj_P2 (hM_open hxM)
        (by rw [hEqP2, P₂.thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hp_punc, rfl⟩, rfl⟩)
  obtain ⟨u_hit, hu_open, hu_iff, hu_tr, hu_sign⟩ := hHit0
  refine ⟨D_self_std, b_merid, P₂, D_merid, D_contr,
    hSeOpenU, hSeBody, hSelfStd_sign, hSelfStd_fin, hSelfStd_nt, hSeSum P.orient,
    hP2_sub.trans (sdiff_subset.trans inter_subset_left),
    fun l => (hVext_sdiff_body l).mono_left hP2_sub, hP2_disj_self,
    hM_rng.trans (hM0_sub.trans (sdiff_subset.trans inter_subset_left)),
    fun l => (hVext_sdiff_body l).mono_left (hM_rng.trans hM0_sub), hM_inj,
    hContr_U, hContr_body, hM_open_disj_Contr_open,
    ⟨u_hit, hu_open,
      fun u q => (Iff.of_eq (congrArg (D_self_std.disc.core u = ·) (hM_coreEq q))).trans (hu_iff u q),
      by
        have hEqTr : IsManifoldTransverseAt 4 (discCoreMap4D D_self_std.disc) (discCoreMap4D D_merid.disc) u_hit.1 0 =
            IsManifoldTransverseAt 4 (discCoreMap4D D_self_std.disc) (discCoreMap4D D_merid0.disc) u_hit.1 0 :=
          congrArg (fun f => IsManifoldTransverseAt 4 (discCoreMap4D D_self_std.disc) f u_hit.1 0) hM_coreMap
        exact hEqTr.mpr hu_tr,
      by
        have hEqSign : |manifoldTransverseSign4D P.orient (discCoreMap4D D_self_std.disc)
              (discCoreMap4D D_merid.disc) u_hit.1 0| =
            |manifoldTransverseSign4D P.orient (discCoreMap4D D_self_std.disc)
              (discCoreMap4D D_merid0.disc) u_hit.1 0| :=
          congrArg (fun f => |manifoldTransverseSign4D P.orient (discCoreMap4D D_self_std.disc) f u_hit.1 0|) hM_coreMap
        exact hEqSign.trans (hu_sign P.orient)⟩,
    hContr_sign, hContr_fin, hContr_nt, hContr_bal,
    hContr_cr_tr, hContr_cr_fin, hContr_nt_self, hContr_nt_contr, hContr_cr_zero⟩

end CrossBalancedExteriorDual

/-! ## Part 2 — Unconditional `±1` Twist & Exact Zero-Sign-Sum Balancing on Any V3 Stage-2 Cap -/

section Stage2CapBalancing

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- **Unconditional Single-Step `±1` Twist on Any V3 Stage-2 Cap
(`exists_v3_stage2_altBdyTwist_pm_one_4d`)**:
Given a Stage-2 top cap `D_self` and its dual partner `D_dual` inside an open ambient room
`U_amb ⊇ extCoreBody (G_W k)` (avoiding `OG.obstacleW` and all foreign bodies `l ≠ k`),
and any `δ_sgn ∈ {1, -1}`, constructs `D_out` at the EXACT same boundary inside `U_amb`,
body-clear for ALL `l`, self-transverse, finite, triple-free, with:
`discSelfInterSignSum P.orient D_out.disc = discSelfInterSignSum P.orient D_self.disc + δ_sgn`! -/
theorem exists_v3_stage2_altBdyTwist_pm_one_4d
    (k : OG.κ) (i : Height2CapIndex (G_W k))
    (D_self : SmoothCap4D (height2CapBoundary (G_W k) i))
    (D_dual : SmoothCap4D (height2CapBoundary (G_W k) (height2CapDualIndex (G_W k) i)))
    (hSelf_body : ∀ l, Disjoint (D_self.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hDual_body : ∀ l, Disjoint (D_dual.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hSelf_sign : ∀ x y : ClosedD2, x ≠ y → D_self.disc.core x = D_self.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_self.disc) (discCoreMap4D D_self.disc) x.1 y.1 ≠ 0)
    (hSelf_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_self.disc.core p.1 = D_self.disc.core p.2}.Finite)
    (hSelf_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_self.disc.core x = D_self.disc.core y → D_self.disc.core x ≠ D_self.disc.core z)
    (hDual_sign : ∀ x y : ClosedD2, x ≠ y → D_dual.disc.core x = D_dual.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_dual.disc) (discCoreMap4D D_dual.disc) x.1 y.1 ≠ 0)
    (hDual_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_dual.disc.core p.1 = D_dual.disc.core p.2}.Finite)
    (hDual_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_dual.disc.core x = D_dual.disc.core y → D_dual.disc.core x ≠ D_dual.disc.core z)
    (U_amb : Set M) (hUamb_open : IsOpen U_amb)
    (hUamb_core : extCoreBody (G_W k) ⊆ U_amb)
    (hUamb_K : Disjoint U_amb OG.obstacleW)
    (hUamb_foreign : ∀ l, l ≠ k → Disjoint U_amb (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hSelf_open_U : D_self.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb)
    (hDual_open_U : D_dual.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb)
    (δ_sgn : ℤ) (hδ_pm : δ_sgn = 1 ∨ δ_sgn = -1) :
    ∃ D_out : SmoothCap4D (height2CapBoundary (G_W k) i),
      range D_out.disc.framing ⊆ U_amb ∧
      D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb ∧
      (∀ l, Disjoint (D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ x y : ClosedD2, x ≠ y → D_out.disc.core x = D_out.disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D D_out.disc) (discCoreMap4D D_out.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_out.disc.core p.1 = D_out.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D_out.disc.core x = D_out.disc.core y → D_out.disc.core x ≠ D_out.disc.core z) ∧
      discSelfInterSignSum P.orient D_out.disc = discSelfInterSignSum P.orient D_self.disc + δ_sgn := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  obtain ⟨D_self_std, b_merid, P₂, D_merid, D_contr,
      hSeOpenU, hSeBody, hSeSign, hSeFin, hSeNt, hSeSum,
      _hP2U, _hP2Body, hP2_disj_self,
      hM_U, hM_body, hM_inj, hContr_U, hContr_body, hM_disj_Contr,
      ⟨u_hit, hu_open, hu_iff, hu_tr, hu_sign⟩,
      hContr_sign, hContr_fin, hContr_nt, hContr_bal,
      hCr_tr, hCr_fin, hNT_self, hNT_contr, hCr_zero⟩ :=
    exists_v3_exterior_dual_crossBalanced_ST k i D_self D_dual hSelf_body hDual_body
      hSelf_sign hSelf_fin hSelf_nt hDual_sign hDual_fin hDual_nt
      U_amb hUamb_open hUamb_core hUamb_K hUamb_foreign hSelf_open_U hDual_open_U
  let Body_k : Set M := (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
  have hBody_k_cl : IsClosed Body_k := (G_W k).isCompact_bodyCarrier_v2.isClosed
  let U_room : Set M := U_amb \ Body_k
  have hUroom_open : IsOpen U_room := hUamb_open.sdiff hBody_k_cl
  have hUroom_K : Disjoint U_room OG.obstacleW := hUamb_K.mono_left sdiff_subset
  have hSelf_closed : IsClosed (range D_self_std.disc.core) :=
    (isCompact_range D_self_std.disc.core.continuous).isClosed
  let V_seam : Set M := U_room \ range D_self_std.disc.core
  have hVseam_open : IsOpen V_seam := hUroom_open.sdiff hSelf_closed
  have hbM_sub_P2 : range b_merid.map ⊆ P₂.toThickened.thickening := P₂.toThickened.bdry_subset
  have hbM_sub_M : range b_merid.map ⊆ range D_merid.disc.framing := by
    rintro _ ⟨q, rfl⟩; exact ⟨q.1, D_merid.disc.agrees_boundary q⟩
  have hVseam_bdy : range b_merid.map ⊆ V_seam := fun x hx =>
    ⟨⟨hM_U (hbM_sub_M hx), fun hbk => Set.disjoint_left.mp (hM_body k) (hbM_sub_M hx) hbk⟩,
     fun hs => Set.disjoint_left.mp hP2_disj_self (hbM_sub_P2 hx) hs⟩
  have hBself_sub_Body : range (height2CapBoundary (G_W k) i).map ⊆ Body_k :=
    height2CapBoundary_subset_body (G_W k) i
  obtain ⟨D_out, hDout_open_room, _, _, hDout_sign, hDout_fin, hDout_nt, hDout_shift⟩ :=
    exists_altBdyTwist_pm_one_crossBalanced_4d P.orient D_self_std hSeSign hSeFin hSeNt
      D_merid hM_inj D_contr hM_disj_Contr.symm hContr_sign hContr_fin hContr_nt hContr_bal
      hu_open hu_iff hu_tr hu_sign
      hCr_tr hCr_fin hNT_self hNT_contr hCr_zero
      V_seam hVseam_open hVseam_bdy (hUroom_K.mono_left sdiff_subset)
      disjoint_sdiff_right
      ((hContr_body k).symm.mono_left hBself_sub_Body)
      ((hM_body k).symm.mono_left hBself_sub_Body)
      (disjoint_sdiff_right.mono_right (sdiff_subset : V_seam ⊆ U_room) |>.mono_left hBself_sub_Body)
      isCompact_empty (Set.notMem_empty _) (Set.disjoint_empty _)
      hUroom_open hUroom_K
      (fun x hx => ⟨hSeOpenU hx, fun hbk => Set.disjoint_left.mp (hSeBody k) hx hbk⟩)
      (fun x hx => ⟨hContr_U hx, fun hbk => Set.disjoint_left.mp (hContr_body k) hx hbk⟩)
      (fun x hx => ⟨hM_U hx, fun hbk => Set.disjoint_left.mp (hM_body k) hx hbk⟩)
      sdiff_subset δ_sgn hδ_pm
  have hDout_open_U : D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb :=
    hDout_open_room.trans sdiff_subset
  have hDout_rng_U : range D_out.disc.framing ⊆ U_amb :=
    (sepCap_range_subset_open_union_boundary D_out).trans
      (union_subset hDout_open_U ((height2CapBoundary_subset_extCoreBody (G_W k) i).trans hUamb_core))
  have hDout_body : ∀ l, Disjoint (D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := fun l => by
    by_cases hlk : l = k
    · subst hlk; exact disjoint_sdiff_left.mono_left hDout_open_room
    · exact (hUamb_foreign l hlk).mono_left hDout_open_U
  refine ⟨D_out, hDout_rng_U, hDout_open_U, hDout_body, hDout_sign, hDout_fin, hDout_nt, ?_⟩
  rw [hDout_shift, hSeSum]

/-- **Unconditional Exact Zero-Sign-Sum Balancing on Any V3 Stage-2 Cap
(`exists_v3_stage2_cap_balanced_4d`)**:
Inducts on `(discSelfInterSignSum P.orient D_self.disc).natAbs` via
`exists_v3_stage2_altBdyTwist_pm_one_4d` (keeping the dual cap `D_dual` fixed throughout) to
produce `D_bal : SmoothCap4D (height2CapBoundary (G_W k) i)` strictly inside `U_amb`,
body-clear for ALL `l`, self-transverse, finite, triple-free, with
**`discSelfInterSignSum P.orient D_bal.disc = 0`**! -/
theorem exists_v3_stage2_cap_balanced_4d
    (k : OG.κ) (i : Height2CapIndex (G_W k))
    (D_self : SmoothCap4D (height2CapBoundary (G_W k) i))
    (D_dual : SmoothCap4D (height2CapBoundary (G_W k) (height2CapDualIndex (G_W k) i)))
    (hSelf_body : ∀ l, Disjoint (D_self.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hDual_body : ∀ l, Disjoint (D_dual.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hSelf_sign : ∀ x y : ClosedD2, x ≠ y → D_self.disc.core x = D_self.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_self.disc) (discCoreMap4D D_self.disc) x.1 y.1 ≠ 0)
    (hSelf_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_self.disc.core p.1 = D_self.disc.core p.2}.Finite)
    (hSelf_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_self.disc.core x = D_self.disc.core y → D_self.disc.core x ≠ D_self.disc.core z)
    (hDual_sign : ∀ x y : ClosedD2, x ≠ y → D_dual.disc.core x = D_dual.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_dual.disc) (discCoreMap4D D_dual.disc) x.1 y.1 ≠ 0)
    (hDual_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_dual.disc.core p.1 = D_dual.disc.core p.2}.Finite)
    (hDual_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_dual.disc.core x = D_dual.disc.core y → D_dual.disc.core x ≠ D_dual.disc.core z)
    (U_amb : Set M) (hUamb_open : IsOpen U_amb)
    (hUamb_core : extCoreBody (G_W k) ⊆ U_amb)
    (hUamb_K : Disjoint U_amb OG.obstacleW)
    (hUamb_foreign : ∀ l, l ≠ k → Disjoint U_amb (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hSelf_open_U : D_self.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb)
    (hDual_open_U : D_dual.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb) :
    ∃ D_bal : SmoothCap4D (height2CapBoundary (G_W k) i),
      range D_bal.disc.framing ⊆ U_amb ∧
      D_bal.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb ∧
      (∀ l, Disjoint (D_bal.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ x y : ClosedD2, x ≠ y → D_bal.disc.core x = D_bal.disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D D_bal.disc) (discCoreMap4D D_bal.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_bal.disc.core p.1 = D_bal.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D_bal.disc.core x = D_bal.disc.core y → D_bal.disc.core x ≠ D_bal.disc.core z) ∧
      discSelfInterSignSum P.orient D_bal.disc = 0 := by
  suffices hInd : ∀ n : ℕ, ∀ D : SmoothCap4D (height2CapBoundary (G_W k) i),
      (discSelfInterSignSum P.orient D.disc).natAbs = n →
      (∀ l, Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) →
      (∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) x.1 y.1 ≠ 0) →
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}.Finite →
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D.disc.core x = D.disc.core y → D.disc.core x ≠ D.disc.core z) →
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb →
      ∃ D_bal : SmoothCap4D (height2CapBoundary (G_W k) i),
        range D_bal.disc.framing ⊆ U_amb ∧
        D_bal.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb ∧
        (∀ l, Disjoint (D_bal.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
        (∀ x y : ClosedD2, x ≠ y → D_bal.disc.core x = D_bal.disc.core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D D_bal.disc) (discCoreMap4D D_bal.disc) x.1 y.1 ≠ 0) ∧
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_bal.disc.core p.1 = D_bal.disc.core p.2}.Finite ∧
        (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
          D_bal.disc.core x = D_bal.disc.core y → D_bal.disc.core x ≠ D_bal.disc.core z) ∧
        discSelfInterSignSum P.orient D_bal.disc = 0 by
    exact hInd _ D_self rfl hSelf_body hSelf_sign hSelf_fin hSelf_nt hSelf_open_U
  intro n
  induction n with
  | zero =>
    intro D hn hB hS hF hNT hU
    have hRng : range D.disc.framing ⊆ U_amb :=
      (sepCap_range_subset_open_union_boundary D).trans
        (union_subset hU ((height2CapBoundary_subset_extCoreBody (G_W k) i).trans hUamb_core))
    exact ⟨D, hRng, hU, hB, hS, hF, hNT, Int.natAbs_eq_zero.mp hn⟩
  | succ n ih =>
    intro D hn hB hS hF hNT hU
    let s : ℤ := discSelfInterSignSum P.orient D.disc
    let δ_sgn : ℤ := if 0 < s then -1 else 1
    have hδ_pm : δ_sgn = 1 ∨ δ_sgn = -1 := by dsimp only [δ_sgn]; split_ifs <;> simp
    have hstep_abs : (s + δ_sgn).natAbs = n := by dsimp only [δ_sgn, s] at *; split_ifs <;> omega
    obtain ⟨D₁, _, hU1, hB1, hS1, hF1, hNT1, hSum1⟩ :=
      exists_v3_stage2_altBdyTwist_pm_one_4d k i D D_dual hB hDual_body hS hF hNT
        hDual_sign hDual_fin hDual_nt U_amb hUamb_open hUamb_core hUamb_K hUamb_foreign hU hDual_open_U
        δ_sgn hδ_pm
    exact ih D₁ (by rw [hSum1]; exact hstep_abs) hB1 hS1 hF1 hNT1 hU1

end Stage2CapBalancing

/-! ## Part 3 — Balance-Preserving Joint Triple-Free Preparation, Unconditional Single-Grope Balancing & Local Core Separation -/

section BalancePreservingTripleFree

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma altBdy_discSelfInterSignSum_eq_of_dp_equiv
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    {D D' : CInfFramedDisc b}
    (hfin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2}.Finite)
    (e : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2} ≃
         {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2})
    (hsign : ∀ p,
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') (e p).1.1.1 (e p).1.2.1 =
        manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1.1 p.1.2.1) :
    discSelfInterSignSum orient D' = discSelfInterSignSum orient D := by
  classical
  let toOrd (E : CInfFramedDisc b) :
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ E.core p.1 = E.core p.2} ≃ orderedDPSet4D (discCoreMap4D E) :=
    { toFun := fun p => ⟨(p.1.1.1, p.1.2.1), p.1.1.2, p.1.2.2,
        fun h => p.2.1 (Subtype.ext h), by rw [← altBdy_core_eq_discCoreMap4D, ← altBdy_core_eq_discCoreMap4D]; exact p.2.2⟩
      invFun := fun q => ⟨(⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2.1⟩),
        fun h => q.2.2.2.1 (congrArg Subtype.val h),
        by rw [altBdy_core_eq_discCoreMap4D, altBdy_core_eq_discCoreMap4D]; exact q.2.2.2.2⟩
      left_inv := fun p => Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))
      right_inv := fun q => Subtype.ext (Prod.ext rfl rfl) }
  let e_ord : orderedDPSet4D (discCoreMap4D D) ≃ orderedDPSet4D (discCoreMap4D D') :=
    (toOrd D).symm.trans (e.trans (toOrd D'))
  let _ : Fintype {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2} := hfin.fintype
  have hOrd : (orderedDPSet4D (discCoreMap4D D)).Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ (toOrd D))
  have hOrd' : (orderedDPSet4D (discCoreMap4D D')).Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ (toOrd D |>.trans e_ord))
  let _ : Fintype (orderedDPSet4D (discCoreMap4D D)) := hOrd.fintype
  let _ : Fintype (orderedDPSet4D (discCoreMap4D D')) := hOrd'.fintype
  unfold discSelfInterSignSum selfInterSignSum4D
  rw [show (fun x : Euc2 => D'.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D D' from rfl,
    show (fun x : Euc2 => D.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D D from rfl,
    dite_eq_left_of_eq_true (eq_true hOrd'), dite_eq_left_of_eq_true (eq_true hOrd)]
  congr 1
  rw [altBdy_sum_toFinset_eq_fintype_sum hOrd', altBdy_sum_toFinset_eq_fintype_sum hOrd,
    ← Equiv.sum_comp e_ord]
  exact Finset.sum_congr rfl fun q _ => hsign ((toOrd D).symm q)

private lemma altBdy_pair_core_hit_open
    {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (D₁ : CInfFramedDisc b₁) (D₂ : CInfFramedDisc b₂)
    (h₁ : Disjoint (range D₁.framing) (range b₂.map))
    (h₂ : Disjoint (range D₂.framing) (range b₁.map))
    (x y : ClosedD2) (heq : D₁.core x = D₂.core y) :
    ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1 := by
  constructor
  · refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.2) fun h1 => ?_
    let p : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
    exact Set.disjoint_left.mp h₂ (D₂.range_core_subset ⟨y, rfl⟩)
      ⟨p, (D₁.agrees_boundary p).symm.trans heq⟩
  · refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp y.2) fun h1 => ?_
    let p : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
    exact Set.disjoint_left.mp h₁ (D₁.range_core_subset ⟨x, rfl⟩)
      ⟨p, (D₂.agrees_boundary p).symm.trans heq.symm⟩

set_option maxHeartbeats 800000 in
/-- **Balance-Preserving Joint Triple-Free Disc Family Preparation
(`exists_tripleFree_transverse_balanced_discFamily_4d`)**:
Upgrades `exists_tripleFree_transverse_discFamily` using the sign-preserving double-point
equivalences already exported by `disc_make_transverse_to_discs_and_avoid` and
`disc_eliminate_bad_self_dp`, proving `∀ i, discSelfInterSignSum orient (C i) = discSelfInterSignSum orient (D i)`. -/
private theorem exists_tripleFree_transverse_balanced_discFamily_4d
    (orient : SmoothOrientation4D M) {K : Set M} (n : ℕ)
    (b : Fin n → FramedDiskBoundary M K) (D : ∀ i, CInfFramedDisc (b i))
    (hDbij : ∀ i (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((D i).extMap (handleToEuc4 p)) ∘ (D i).extMap) (handleToEuc4 p)))
    (hDint : ∀ i, Disjoint ((D i).framing '' handleInterior) (range (b i).map))
    (hDbdy : ∀ i j, i ≠ j → Disjoint (range (D i).framing) (range (b j).map))
    (hDopen : ∀ i (x y : ClosedD2), x ≠ y → (D i).core x = (D i).core y →
      ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1)
    (hDself : ∀ i (x y : ClosedD2), x ≠ y → (D i).core x = (D i).core y →
      manifoldTransverseSign4D orient (discCoreMap4D (D i)) (discCoreMap4D (D i)) x.1 y.1 ≠ 0)
    (hDfin : ∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (D i).core p.1 = (D i).core p.2}.Finite) :
    ∃ C : ∀ i, CInfFramedDisc (b i),
      (∀ i, range (C i).framing ⊆ range (D i).framing) ∧
      (∀ i, (C i).framing '' handleInterior ⊆ (D i).framing '' handleInterior) ∧
      (∀ i (p : StandardHandle), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((C i).extMap (handleToEuc4 p)) ∘ (C i).extMap) (handleToEuc4 p))) ∧
      (∀ i (x y : ClosedD2), x ≠ y → (C i).core x = (C i).core y →
        ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1) ∧
      (∀ i j (x y : ClosedD2), (i, x) ≠ (j, y) → (C i).core x = (C j).core y →
        manifoldTransverseSign4D orient (discCoreMap4D (C i)) (discCoreMap4D (C j)) x.1 y.1 ≠ 0) ∧
      (∀ i j, {p : ClosedD2 × ClosedD2 | (i, p.1) ≠ (j, p.2) ∧
        (C i).core p.1 = (C j).core p.2}.Finite) ∧
      (∀ i j k (x y z : ClosedD2), (i, x) ≠ (j, y) → (i, x) ≠ (k, z) → (j, y) ≠ (k, z) →
        (C i).core x = (C j).core y → (C i).core x ≠ (C k).core z) ∧
      (∀ i, discSelfInterSignSum orient (C i) = discSelfInterSignSum orient (D i)) := by
  classical
  induction n with
  | zero =>
    refine ⟨D, fun _ => Subset.rfl, fun _ => Subset.rfl, hDbij, hDopen, ?_, ?_, ?_, fun i => Fin.elim0 i⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  | succ n ih =>
    let bE : Fin n → FramedDiskBoundary M K := fun i => b i.castSucc
    let Dold : ∀ i, CInfFramedDisc (bE i) := fun i => D i.castSucc
    obtain ⟨E, hEsub, hEint, hEbij, hEopen, hEsign, hEfin, hEtriple, hEbal⟩ :=
      ih bE Dold
        (fun i => hDbij i.castSucc) (fun i => hDint i.castSucc)
        (fun i j h => hDbdy i.castSucc j.castSucc (fun he => h (Fin.castSucc_injective n he)))
        (fun i => hDopen i.castSucc) (fun i => hDself i.castSucc) (fun i => hDfin i.castSucc)
    let d := D (Fin.last n)
    let Z : Set M := ⋃ i : Fin n, ⋃ j : Fin n,
      (fun p : ClosedD2 × ClosedD2 => (E i).core p.1) ''
        {p | (i, p.1) ≠ (j, p.2) ∧ (E i).core p.1 = (E j).core p.2}
    have hZfin : Z.Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun j => (hEfin i j).image _
    have hE_bdy : ∀ j : Fin n, Disjoint (range (E j).framing) (range (b (Fin.last n)).map) :=
      fun j => (hDbdy j.castSucc (Fin.last n) (Fin.castSucc_ne_last j)).mono_left (hEsub j)
    have hd_bdyE : ∀ j : Fin n, Disjoint (range d.framing) (range (bE j).map) :=
      fun j => hDbdy (Fin.last n) j.castSucc (Fin.castSucc_ne_last j).symm
    have hZbdy : Disjoint Z (range (b (Fin.last n)).map) := by
      rw [Set.disjoint_left]
      intro q hq hbq
      obtain ⟨i, hi⟩ := mem_iUnion.mp hq
      obtain ⟨j, hj⟩ := mem_iUnion.mp hi
      obtain ⟨p, _, rfl⟩ := hj
      exact Set.disjoint_left.mp (hE_bdy i) ((E i).range_core_subset ⟨p.1, rfl⟩) hbq
    let S : Fin 0 → CInfFramedSphere M K := Fin.elim0
    obtain ⟨D₂, hD₂sub, hD₂int, hD₂bij, hD₂open, hD₂Z, ⟨e₂, he₂⟩, _, hD₂pair⟩ :=
      disc_make_transverse_to_discs_and_avoid orient orient.chartSign_locallyConstant S E
        hZfin hZbdy (fun l => Fin.elim0 l) hE_bdy d (hDbij (Fin.last n)) (hDint (Fin.last n))
        hd_bdyE (hDopen (Fin.last n)) (hDself (Fin.last n)) (fun l => Fin.elim0 l)
    have hD₂self : ∀ x y : ClosedD2, x ≠ y → D₂.core x = D₂.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂) x.1 y.1 ≠ 0 := by
      intro x y hne heq
      let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₂.core p.1 = D₂.core p.2} := ⟨(x, y), hne, heq⟩
      have h := he₂ (e₂.symm q)
      rw [Equiv.apply_symm_apply] at h
      change manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂) x.1 y.1 = _ at h
      rw [h]; exact hDself (Fin.last n) _ _ (e₂.symm q).2.1 (e₂.symm q).2.2
    obtain ⟨D₃, hD₃sub, hD₃int, hD₃bij, hD₃open, hD₃Z, ⟨e₃, he₃⟩, _, hD₃pairEq, hD₃no3, _, hD₃noE⟩ :=
      disc_eliminate_bad_self_dp orient orient.chartSign_locallyConstant S E hZfin
        (fun l => Fin.elim0 l) hE_bdy D₂ hD₂bij ((hDint (Fin.last n)).mono_left hD₂int)
        (fun j => (hd_bdyE j).mono_left hD₂sub) hD₂open hD₂Z hD₂self (fun l => Fin.elim0 l) hD₂pair
    have hD₃bal : discSelfInterSignSum orient D₃ = discSelfInterSignSum orient d :=
      altBdy_discSelfInterSignSum_eq_of_dp_equiv orient (hDfin (Fin.last n)) (e₂.trans e₃)
        (fun p => (he₃ (e₂ p)).trans (he₂ p))
    have hD₃self : ∀ x y : ClosedD2, x ≠ y → D₃.core x = D₃.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D₃) (discCoreMap4D D₃) x.1 y.1 ≠ 0 := by
      intro x y hne heq
      let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₃.core p.1 = D₃.core p.2} := ⟨(x, y), hne, heq⟩
      have h := he₃ (e₃.symm q)
      rw [Equiv.apply_symm_apply] at h
      change manifoldTransverseSign4D orient (discCoreMap4D D₃) (discCoreMap4D D₃) x.1 y.1 = _ at h
      rw [h]; exact hD₂self _ _ (e₃.symm q).2.1 (e₃.symm q).2.2
    have hD₃pair : ∀ (j : Fin n) (x y : ClosedD2), D₃.core x = (E j).core y →
        manifoldTransverseSign4D orient (discCoreMap4D D₃) (discCoreMap4D (E j)) x.1 y.1 ≠ 0 := by
      intro j x y heq
      obtain ⟨e, he⟩ := hD₃pairEq j
      let q : {p : ClosedD2 × ClosedD2 | D₃.core p.1 = (E j).core p.2} := ⟨(x, y), heq⟩
      have h := he (e.symm q)
      rw [Equiv.apply_symm_apply] at h
      change manifoldTransverseSign4D orient (discCoreMap4D D₃) (discCoreMap4D (E j)) x.1 y.1 = _ at h
      rw [h]; exact hD₂pair j _ _ (e.symm q).2
    have hAvoidOldPair : ∀ i j (x y z : ClosedD2), (i, x) ≠ (j, y) →
        (E i).core x = (E j).core y → D₃.core z ≠ (E i).core x := by
      intro i j x y z hne heq hbad
      have hz : (E i).core x ∈ Z := mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, ⟨(x, y), ⟨hne, heq⟩, rfl⟩⟩⟩
      exact Set.disjoint_left.mp hD₃Z ⟨z, hbad⟩ hz
    let C : ∀ i, CInfFramedDisc (b i) := Fin.lastCases D₃ E
    have hClast : C (Fin.last n) = D₃ := Fin.lastCases_last
    have hCold (i : Fin n) : C i.castSucc = E i := Fin.lastCases_castSucc i
    have hCsub : ∀ i, range (C i).framing ⊆ range (D i).framing := fun i =>
      Fin.lastCases (by rw [hClast]; exact hD₃sub.trans hD₂sub) (fun j => by rw [hCold]; exact hEsub j) i
    have hCint : ∀ i, (C i).framing '' handleInterior ⊆ (D i).framing '' handleInterior := fun i =>
      Fin.lastCases (by rw [hClast]; exact hD₃int.trans hD₂int) (fun j => by rw [hCold]; exact hEint j) i
    have hCbij : ∀ i (p : StandardHandle), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((C i).extMap (handleToEuc4 p)) ∘ (C i).extMap) (handleToEuc4 p)) := fun i =>
      Fin.lastCases (by rw [hClast]; exact hD₃bij) (fun j => by rw [hCold]; exact hEbij j) i
    have hCopen : ∀ i (x y : ClosedD2), x ≠ y → (C i).core x = (C i).core y →
        ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1 := fun i =>
      Fin.lastCases (by rw [hClast]; exact hD₃open) (fun j => by rw [hCold]; exact hEopen j) i
    have hcastPairNe {i j : Fin n} {x y : ClosedD2}
        (h : (i.castSucc, x) ≠ (j.castSucc, y)) : (i, x) ≠ (j, y) :=
      fun hh => h (congrArg (fun q : Fin n × ClosedD2 => (q.1.castSucc, q.2)) hh)
    have hCsign : ∀ i j (x y : ClosedD2), (i, x) ≠ (j, y) → (C i).core x = (C j).core y →
        manifoldTransverseSign4D orient (discCoreMap4D (C i)) (discCoreMap4D (C j)) x.1 y.1 ≠ 0 := by
      intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro x y hne heq; rw [hClast] at heq ⊢; exact hD₃self x y (fun hh => hne (Prod.ext rfl hh)) heq
        · intro x y _ heq; simp only [hClast, hCold] at heq ⊢; exact hD₃pair j' x y heq
      · intro j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro x y _ heq
          simp only [hCold, hClast] at heq ⊢
          have hEq : discCoreMap4D D₃ y.1 = discCoreMap4D (E i') x.1 := by
            rw [← altBdy_core_eq_discCoreMap4D, ← altBdy_core_eq_discCoreMap4D]; exact heq.symm
          rw [manifoldTransverseSign4D_swap orient hEq]; exact hD₃pair i' y x heq.symm
        · intro x y hne heq; simp only [hCold] at heq ⊢; exact hEsign i' j' x y (hcastPairNe hne) heq
    have hCfin : ∀ i j, {p : ClosedD2 × ClosedD2 | (i, p.1) ≠ (j, p.2) ∧
        (C i).core p.1 = (C j).core p.2}.Finite := by
      intro i j
      by_cases hij : i = j
      · subst j
        have hf := (disc_pert_transverse_stability_self orient orient.chartSign_locallyConstant
          (C i) (hCbij i) (hCopen i) (fun x y hne heq => hCsign i i x y
            (fun hh => hne (congrArg Prod.snd hh)) heq)).1
        exact hf.subset fun p hp => ⟨fun hh => hp.1 (Prod.ext rfl hh), hp.2⟩
      · have hf := (disc_pert_transverse_stability_disc orient orient.chartSign_locallyConstant
          (C i) (hCbij i) (C j)
          (altBdy_pair_core_hit_open (C i) (C j) ((hDbdy i j hij).mono_left (hCsub i))
            ((hDbdy j i (Ne.symm hij)).mono_left (hCsub j)))
          (fun x y heq => hCsign i j x y (fun hh => hij (congrArg Prod.fst hh)) heq)).1
        exact hf.subset fun p hp => hp.2
    have hCtriple : ∀ i j k (x y z : ClosedD2), (i, x) ≠ (j, y) → (i, x) ≠ (k, z) → (j, y) ≠ (k, z) →
        (C i).core x = (C j).core y → (C i).core x ≠ (C k).core z := by
      intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro k
          refine Fin.lastCases ?_ (fun k' => ?_) k
          · intro x y z h12 h13 h23 heq
            simp only [hClast] at heq ⊢
            exact hD₃no3 x y z (fun hh => h12 (Prod.ext rfl hh)) (fun hh => h13 (Prod.ext rfl hh))
              (fun hh => h23 (Prod.ext rfl hh)) heq
          · intro x y z h12 _ _ heq
            simp only [hClast, hCold] at heq ⊢
            exact hD₃noE k' x y z (fun hh => h12 (Prod.ext rfl hh)) heq
        · intro k
          refine Fin.lastCases ?_ (fun k' => ?_) k
          · intro x y z _ h13 _ heq heq2
            simp only [hClast, hCold] at heq heq2
            exact hD₃noE j' x z y (fun hh => h13 (Prod.ext rfl hh)) heq2 heq
          · intro x y z _ _ h23 heq heq2
            simp only [hClast, hCold] at heq heq2
            exact hAvoidOldPair j' k' y z x (hcastPairNe h23) (heq.symm.trans heq2) heq
      · intro j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro k
          refine Fin.lastCases ?_ (fun k' => ?_) k
          · intro x y z _ _ h23 heq heq2
            simp only [hClast, hCold] at heq heq2
            exact hD₃noE i' y z x (fun hh => h23 (Prod.ext rfl hh)) (heq.symm.trans heq2) heq.symm
          · intro x y z _ h13 _ heq heq2
            simp only [hClast, hCold] at heq heq2
            exact hAvoidOldPair i' k' x z y (hcastPairNe h13) heq2 heq.symm
        · intro k
          refine Fin.lastCases ?_ (fun k' => ?_) k
          · intro x y z h12 _ _ heq heq2
            simp only [hClast, hCold] at heq heq2
            exact hAvoidOldPair i' j' x y z (hcastPairNe h12) heq heq2.symm
          · intro x y z h12 h13 h23 heq
            simp only [hCold] at heq ⊢
            exact hEtriple i' j' k' x y z (hcastPairNe h12) (hcastPairNe h13) (hcastPairNe h23) heq
    have hCbal : ∀ i, discSelfInterSignSum orient (C i) = discSelfInterSignSum orient (D i) := fun i =>
      Fin.lastCases (by rw [hClast]; exact hD₃bal) (fun j => by rw [hCold]; exact hEbal j) i
    exact ⟨C, hCsub, hCint, hCbij, hCopen, hCsign, hCfin, hCtriple, hCbal⟩

/-- **Balance-Preserving Joint Triple-Free Smooth-Cap Family Preparation
(`exists_tripleFree_transverse_balanced_capFamily_4d`)**:
Upgrades `sepFiniteTripleFreeCaps` so that any finite family of self-transverse, finite smooth
caps `C j` (with frames disjoint from other attaching boundaries) is perturbed strictly inside
each `range (C j).disc.framing` and `(C j).open` to a jointly transverse, jointly finite,
jointly triple-free family `E j` preserving **`discSelfInterSignSum orient (E j).disc = discSelfInterSignSum orient (C j).disc`**! -/
theorem exists_tripleFree_transverse_balanced_capFamily_4d
    (orient : SmoothOrientation4D M)
    {K : Set M} {J : Type} [Finite J] (b : J → FramedDiskBoundary M K)
    (C : ∀ j, SmoothCap4D (b j))
    (hBdy : ∀ i j, i ≠ j → Disjoint (range (C i).disc.framing) (range (b j).map))
    (hSelf : ∀ i (x y : ClosedD2), x ≠ y → (C i).disc.core x = (C i).disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D (C i).disc) (discCoreMap4D (C i).disc) x.1 y.1 ≠ 0)
    (hFin : ∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (C i).disc.core p.1 = (C i).disc.core p.2}.Finite) :
    ∃ E : ∀ j, SmoothCap4D (b j),
      (∀ j, range (E j).disc.framing ⊆ range (C j).disc.framing) ∧
      (∀ j, (E j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (C j).disc.framing '' handleInterior) ∧
      (∀ i j (x y : ClosedD2), (i, x) ≠ (j, y) → (E i).disc.core x = (E j).disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D (E i).disc) (discCoreMap4D (E j).disc) x.1 y.1 ≠ 0) ∧
      (∀ i j, {p : ClosedD2 × ClosedD2 | (i, p.1) ≠ (j, p.2) ∧
        (E i).disc.core p.1 = (E j).disc.core p.2}.Finite) ∧
      (∀ i j k (x y z : ClosedD2), (i, x) ≠ (j, y) → (i, x) ≠ (k, z) → (j, y) ≠ (k, z) →
        (E i).disc.core x = (E j).disc.core y → (E i).disc.core x ≠ (E k).disc.core z) ∧
      (∀ j, discSelfInterSignSum orient (E j).disc = discSelfInterSignSum orient (C j).disc) := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  let e := Fintype.equivFin J
  let b' (i : Fin (Fintype.card J)) := b (e.symm i)
  let D (i : Fin (Fintype.card J)) : CInfFramedDisc (b' i) := (C (e.symm i)).disc
  have hOpen (i : J) (x y : ClosedD2) (hne : x ≠ y) (heq : (C i).disc.core x = (C i).disc.core y) :
      ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1 := by
    suffices hs : ∀ a c : ClosedD2, a ≠ c → (C i).disc.core a = (C i).disc.core c → ‖(a : Euc2)‖ < 1 from
      ⟨hs x y hne heq, hs y x hne.symm heq.symm⟩
    intro a c hne' heq'
    by_contra h
    have ha : ‖(a : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp a.2) (le_of_not_gt h)
    have hh : (C i).zeroSheetPush a.1 = (C i).zeroSheetPush c.1 :=
      ((C i).zeroSheetPush_eq_core a).trans (heq'.trans ((C i).zeroSheetPush_eq_core c).symm)
    exact hne' (Subtype.ext ((C i).zeroSheetPush_boundary_unique ha c.2 hh).symm)
  obtain ⟨E, hEsub, hEint, hEbij, _, hEsign, hEfin, hEno3, hEbal⟩ :=
    exists_tripleFree_transverse_balanced_discFamily_4d orient (Fintype.card J) b' D
      (fun i => (C (e.symm i)).bij_fderiv)
      (fun i => (C (e.symm i)).open_disj_bdy.mono_left (image_mono (fun _ h => h.1)))
      (fun i j h => hBdy (e.symm i) (e.symm j) (e.symm.injective.ne h))
      (fun i => hOpen (e.symm i)) (fun i => hSelf (e.symm i)) (fun i => hFin (e.symm i))
  choose R hRsub hRopen hRbij _hRatt hRzero hRcore using fun i =>
    (E i).exists_coreFixed_strictNormalThinning (hEbij i)
  have hRold_open (i : Fin (Fintype.card J)) :
      (R i).framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ (D i).framing '' handleInterior :=
    (hRopen i).trans (hEint i)
  let A (i : Fin (Fintype.card J)) : SmoothCap4D (b' i) :=
    ⟨R i, hRbij i, (C (e.symm i)).open_disj_bdy.mono_left
      ((hRold_open i).trans (image_mono (fun _ h => h.1)))⟩
  have transport (b₀ b₁ : FramedDiskBoundary M K) (h : b₀ = b₁) (C₀ : SmoothCap4D b₀) :
      let C₁ : SmoothCap4D b₁ := h ▸ C₀
      C₁.disc.framing = C₀.disc.framing ∧ C₁.disc.extMap = C₀.disc.extMap ∧ C₁.disc.core = C₀.disc.core := by
    subst b₁; exact ⟨rfl, rfl, rfl⟩
  let hEq (i : J) : b' (e i) = b i := by simp [b']
  let F (i : J) : SmoothCap4D (b i) := hEq i ▸ A (e i)
  have hFr (i : J) : (F i).disc.framing = (R (e i)).framing := (transport _ _ (hEq i) (A (e i))).1
  have hExt (i : J) : (F i).disc.extMap = (R (e i)).extMap := (transport _ _ (hEq i) (A (e i))).2.1
  have hCo (i : J) : (F i).disc.core = (R (e i)).core := (transport _ _ (hEq i) (A (e i))).2.2
  have hCore (i : J) (x : ClosedD2) : (F i).disc.core x = (E (e i)).core x := by
    rw [hCo i, hRcore (e i) x]
  have hCoreMap (i : J) : discCoreMap4D (F i).disc = discCoreMap4D (E (e i)) := by
    funext u; change (F i).disc.extMap (euc2ProdToEuc4 (u, 0)) = _; rw [hExt i]; exact congrFun (hRzero (e i)) u
  have hFbal (i : J) : discSelfInterSignSum orient (F i).disc = discSelfInterSignSum orient (C i).disc := by
    have h1 : discSelfInterSignSum orient (F i).disc = discSelfInterSignSum orient (E (e i)) := by
      unfold discSelfInterSignSum selfInterSignSum4D
      rw [show (fun x : Euc2 => (F i).disc.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D (F i).disc from rfl,
        show (fun x : Euc2 => (E (e i)).extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D (E (e i)) from rfl,
        hCoreMap i]
    have h2 : discSelfInterSignSum orient (E (e i)) = discSelfInterSignSum orient (D (e i)) := hEbal (e i)
    have h3 : discSelfInterSignSum orient (D (e i)) = discSelfInterSignSum orient (C i).disc := by
      have hgen : ∀ j : J, j = i →
          discSelfInterSignSum orient (C j).disc = discSelfInterSignSum orient (C i).disc := by
        rintro _ rfl; rfl
      exact hgen (e.symm (e i)) (e.symm_apply_apply i)
    exact h1.trans (h2.trans h3)
  refine ⟨F, ?_, ?_, ?_, ?_, ?_, hFbal⟩
  · intro i; rw [hFr i]
    have h := (hRsub (e i)).trans (hEsub (e i))
    change range (R (e i)).framing ⊆ range (C (e.symm (e i))).disc.framing at h
    rwa [e.symm_apply_apply] at h
  · intro i; rw [hFr i]
    have h := hRold_open (e i)
    change (R (e i)).framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (C (e.symm (e i))).disc.framing '' handleInterior at h
    rwa [e.symm_apply_apply] at h
  · intro i j x y hne heq
    rw [hCore i x, hCore j y] at heq
    rw [hCoreMap i, hCoreMap j]
    exact hEsign (e i) (e j) x y
      (fun h => hne (Prod.ext (e.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2)) heq
  · intro i j
    refine (hEfin (e i) (e j)).subset ?_
    rintro ⟨x, y⟩ ⟨hne, heq⟩
    rw [hCore i x, hCore j y] at heq
    exact ⟨fun h => hne (Prod.ext (e.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2), heq⟩
  · intro i j k x y z h12 h13 h23 heq heq2
    rw [hCore i x, hCore j y] at heq
    rw [hCore i x, hCore k z] at heq2
    exact hEno3 (e i) (e j) (e k) x y z
      (fun h => h12 (Prod.ext (e.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2))
      (fun h => h13 (Prod.ext (e.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2))
      (fun h => h23 (Prod.ext (e.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2))
      heq heq2

end BalancePreservingTripleFree

section SingleGropeBalancingAndAdapters

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- The canonical open single-grope balancing room for `k : OG.κ`:
strictly inside `interior (N₀ k) ∩ OG.obstacleWExtᶜ`, avoiding EVERY dual framing
`Q.dual l` and EVERY foreign grope body `(G_W l).bodyCarrier` (`l ≠ k`), while containing
`extCoreBody (G_W k)` and every prepared top cap interior of `G_W k`. -/
def altBdySingleGropeRoom (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ) : Set M :=
  (interior (N₀ k) ∩ OG.obstacleWExtᶜ) \
    ((⋃ l : OG.κ, range (Q.dual l).framing) ∪
     (⋃ l : {l : OG.κ // l ≠ k}, (G_W l.1).toEmbeddedCappedGrope4D.bodyCarrier))

lemma isOpen_altBdySingleGropeRoom
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hGW_sub : ∀ l, (G_W l).toEmbeddedCappedGrope4D.carrier ⊆ N₀ l)
    (hlf : LocallyFinite N₀) (k : OG.κ) :
    IsOpen (altBdySingleGropeRoom Q k) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hDual_cl : IsClosed (⋃ l : OG.κ, range (Q.dual l).framing) :=
    (hlf.subset fun l => (Q.dual_sub l).trans interior_subset).isClosed_iUnion
      fun l => (isCompact_range (Q.dual l).framing.continuous).isClosed
  have hFor_cl : IsClosed (⋃ l : {l : OG.κ // l ≠ k}, (G_W l.1).toEmbeddedCappedGrope4D.bodyCarrier) := by
    have hlf' : LocallyFinite (fun l : {l : OG.κ // l ≠ k} => (G_W l.1).toEmbeddedCappedGrope4D.bodyCarrier) :=
      (hlf.comp_injective Subtype.val_injective).subset fun l =>
        (G_W l.1).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans (hGW_sub l.1)
    exact hlf'.isClosed_iUnion fun l => (G_W l.1).isCompact_bodyCarrier_v2.isClosed
  exact (isOpen_interior.inter OG.isClosed_obstacleWExt.isOpen_compl).sdiff (hDual_cl.union hFor_cl)

lemma extCoreBody_subset_altBdySingleGropeRoom
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hN₀_disj : ∀ l, Disjoint (N₀ l) OG.obstacleW)
    (hN₀_outer : ∀ k₁ l, Disjoint (N₀ k₁) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k₁ l, k₁ ≠ l → Disjoint (N₀ k₁) (range (OG.outerCollar l).collarMap))
    (hGW_sub : ∀ l, (G_W l).toEmbeddedCappedGrope4D.carrier ⊆ N₀ l)
    (hGW_int : ∀ l, (G_W l).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W l).map ⊆ interior (N₀ l))
    (hBody_pw : Pairwise (fun k₁ k₂ => Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
    (k : OG.κ) :
    extCoreBody (G_W k) ⊆ altBdySingleGropeRoom Q k := by
  intro x hx
  refine ⟨⟨extCoreBody_subset_interior_N0 hGW_int k hx,
    Set.disjoint_left.mp (extCoreBody_disjoint_obstacleWExt hN₀_disj hN₀_outer hN₀_other hGW_sub k) hx⟩, ?_⟩
  rintro (hD | hF)
  · rcases mem_iUnion.mp hD with ⟨l, hl⟩
    exact Set.disjoint_left.mp (extCoreBody_disjoint_dual Q k l) hx hl
  · rcases mem_iUnion.mp hF with ⟨⟨l, hne⟩, hl⟩
    exact Set.disjoint_left.mp (extCoreBody_disjoint_foreign_body hBody_pw hne.symm) hx hl

lemma altBdySingleGropeRoom_disjoint_obstacleW
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ) :
    Disjoint (altBdySingleGropeRoom Q k) OG.obstacleW :=
  Set.disjoint_left.mpr fun _ hx hW => hx.1.2 (Or.inl hW)

lemma altBdySingleGropeRoom_disjoint_dual
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k l : OG.κ) :
    Disjoint (altBdySingleGropeRoom Q k) (range (Q.dual l).framing) :=
  Set.disjoint_left.mpr fun _ hx hD => hx.2 (Or.inl (mem_iUnion.mpr ⟨l, hD⟩))

lemma altBdySingleGropeRoom_disjoint_foreign_body
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) {k l : OG.κ} (hlk : l ≠ k) :
    Disjoint (altBdySingleGropeRoom Q k) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier :=
  Set.disjoint_left.mpr fun _ hx hB => hx.2 (Or.inr (mem_iUnion.mpr ⟨⟨l, hlk⟩, hB⟩))

/-- **FLAGSHIP #1 — Unconditional Single-Grope All-Cap Balancing (`exists_v3_singleGrope_allCaps_balanced_4d`)**:
Given ANY fixed grope `k : OG.κ`, `Q : P1BGeometricHandoffV3 OG N₀ G_W`,
`Cgen : V3PreparedTransverseCaps Q k`, and `Ctf : V3PreparedTripleFreeCaps Cgen`
(under the standard V3 handoff controls, with NO extra topological or embeddedness hypotheses!),
constructs a **balanced (`discSelfInterSignSum P.orient (D i).disc = 0`)**, jointly transverse,
jointly finite, jointly triple-free, body-clear, foreign-body-clear, dual-clear, obstacle-clear
Stage-2 cap family `D : ∀ i : Height2CapIndex (G_W k), SmoothCap4D (height2CapBoundary (G_W k) i)`
living strictly inside `altBdySingleGropeRoom Q k ⊆ interior (N₀ k) ∩ OG.obstacleWExtᶜ`! -/
theorem exists_v3_singleGrope_allCaps_balanced_4d
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hN₀_disj : ∀ l, Disjoint (N₀ l) OG.obstacleW)
    (hN₀_outer : ∀ k₁ l, Disjoint (N₀ k₁) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k₁ l, k₁ ≠ l → Disjoint (N₀ k₁) (range (OG.outerCollar l).collarMap))
    (hGW_sub : ∀ l, (G_W l).toEmbeddedCappedGrope4D.carrier ⊆ N₀ l)
    (hGW_int : ∀ l, (G_W l).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W l).map ⊆ interior (N₀ l))
    (hBody_pw : Pairwise (fun k₁ k₂ => Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
    (hlf : LocallyFinite N₀)
    (k : OG.κ) (Cgen : V3PreparedTransverseCaps Q k) (Ctf : V3PreparedTripleFreeCaps Cgen) :
    ∃ D : ∀ i : Height2CapIndex (G_W k), SmoothCap4D (height2CapBoundary (G_W k) i),
      (∀ i, range (D i).disc.framing ⊆ altBdySingleGropeRoom Q k) ∧
      (∀ i, range (D i).disc.framing ⊆ N₀ k) ∧
      (∀ i, (D i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior (N₀ k)) ∧
      (∀ i, (D i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ OG.obstacleWExtᶜ) ∧
      (∀ i l, Disjoint ((D i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ i l, k ≠ l → Disjoint (range (D i).disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ i l, Disjoint (range (D i).disc.framing) (range (Q.dual l).framing)) ∧
      (∀ i j (x y : ClosedD2), (i, x) ≠ (j, y) → (D i).disc.core x = (D j).disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D (D i).disc) (discCoreMap4D (D j).disc) x.1 y.1 ≠ 0) ∧
      (∀ i j, {p : ClosedD2 × ClosedD2 | (i, p.1) ≠ (j, p.2) ∧
        (D i).disc.core p.1 = (D j).disc.core p.2}.Finite) ∧
      (∀ i j l (x y z : ClosedD2), (i, x) ≠ (j, y) → (i, x) ≠ (l, z) → (j, y) ≠ (l, z) →
        (D i).disc.core x = (D j).disc.core y → (D i).disc.core x ≠ (D l).disc.core z) ∧
      (∀ i, discSelfInterSignSum P.orient (D i).disc = 0) := by
  classical
  let U_k : Set M := altBdySingleGropeRoom Q k
  have hUk_open : IsOpen U_k := isOpen_altBdySingleGropeRoom Q hGW_sub hlf k
  have hUk_core : extCoreBody (G_W k) ⊆ U_k :=
    extCoreBody_subset_altBdySingleGropeRoom Q hN₀_disj hN₀_outer hN₀_other hGW_sub hGW_int hBody_pw k
  have hUk_K : Disjoint U_k OG.obstacleW := altBdySingleGropeRoom_disjoint_obstacleW Q k
  have hUk_for : ∀ l, l ≠ k → Disjoint U_k (G_W l).toEmbeddedCappedGrope4D.bodyCarrier :=
    fun l hlk => altBdySingleGropeRoom_disjoint_foreign_body Q hlk
  have hCtf_open_Uk : ∀ i, (Ctf.cap i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_k := by
    intro i x hx
    refine ⟨⟨Ctf.cap_open_int i hx, Ctf.cap_open_ext i hx⟩, ?_⟩
    rintro (hD | hF)
    · rcases mem_iUnion.mp hD with ⟨l, hl⟩
      exact Set.disjoint_left.mp (Ctf.cap_dual i l) (image_subset_range _ _ hx) hl
    · rcases mem_iUnion.mp hF with ⟨⟨l, hne⟩, hl⟩
      exact Set.disjoint_left.mp (Ctf.cap_open_body i l) hx hl
  -- Step 1: Balance every cap `i : Height2CapIndex (G_W k)` unconditionally inside `U_k`!
  have hBalEach : ∀ i : Height2CapIndex (G_W k),
      ∃ D₀ : SmoothCap4D (height2CapBoundary (G_W k) i),
        range D₀.disc.framing ⊆ U_k ∧
        D₀.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_k ∧
        (∀ l, Disjoint (D₀.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
        (∀ x y : ClosedD2, x ≠ y → D₀.disc.core x = D₀.disc.core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D D₀.disc) (discCoreMap4D D₀.disc) x.1 y.1 ≠ 0) ∧
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₀.disc.core p.1 = D₀.disc.core p.2}.Finite ∧
        (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
          D₀.disc.core x = D₀.disc.core y → D₀.disc.core x ≠ D₀.disc.core z) ∧
        discSelfInterSignSum P.orient D₀.disc = 0 := fun i =>
    exists_v3_stage2_cap_balanced_4d k i (Ctf.cap i) (Ctf.cap (height2CapDualIndex (G_W k) i))
      (Ctf.cap_open_body i) (Ctf.cap_open_body (height2CapDualIndex (G_W k) i))
      (fun x y hxy hEq => Ctf.cap_sign i i x y (fun h => hxy (congrArg Prod.snd h)) hEq)
      ((Ctf.cap_finite i i).subset fun p hp => ⟨fun h => hp.1 (congrArg Prod.snd h), hp.2⟩)
      (fun x y z h12 h13 h23 hEq => Ctf.cap_no_triple i i i x y z
        (fun h => h12 (congrArg Prod.snd h)) (fun h => h13 (congrArg Prod.snd h))
        (fun h => h23 (congrArg Prod.snd h)) hEq)
      (fun x y hxy hEq => Ctf.cap_sign _ _ x y (fun h => hxy (congrArg Prod.snd h)) hEq)
      ((Ctf.cap_finite _ _).subset fun p hp => ⟨fun h => hp.1 (congrArg Prod.snd h), hp.2⟩)
      (fun x y z h12 h13 h23 hEq => Ctf.cap_no_triple _ _ _ x y z
        (fun h => h12 (congrArg Prod.snd h)) (fun h => h13 (congrArg Prod.snd h))
        (fun h => h23 (congrArg Prod.snd h)) hEq)
      U_k hUk_open hUk_core hUk_K hUk_for (hCtf_open_Uk i) (hCtf_open_Uk _)
  choose D₀ hD0_rng hD0_open hD0_body hD0_sign hD0_fin _hD0_nt hD0_bal using hBalEach
  -- Step 2: Upgrade `D₀` to a jointly transverse, jointly finite, jointly triple-free family
  -- `D` strictly inside `range (D₀ i).disc.framing`, preserving `discSelfInterSignSum = 0`!
  have hD0_bdy_other : ∀ i j : Height2CapIndex (G_W k), i ≠ j →
      Disjoint (range (D₀ i).disc.framing) (range (height2CapBoundary (G_W k) j).map) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hbj
    by_cases hp : (p.1 : Euc2) ∈ OpenD2
    · exact Set.disjoint_left.mp (hD0_body i k) ⟨p, hp, rfl⟩ (height2CapBoundary_subset_body (G_W k) j hbj)
    · have h1 : ‖(p.1 : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (le_of_not_gt fun hlt => hp (mem_ball_zero_iff.mpr hlt))
      let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
      exact Set.disjoint_left.mp (height2CapBoundaries_pairwise (G_W k) hij)
        ⟨q, ((D₀ i).disc.agrees_boundary q).symm⟩ hbj
  obtain ⟨D, hD_rng, hD_open, hD_sign, hD_fin, hD_no3, hD_balEq⟩ :=
    exists_tripleFree_transverse_balanced_capFamily_4d P.orient (height2CapBoundary (G_W k)) D₀
      hD0_bdy_other hD0_sign hD0_fin
  have hD_rng_Uk : ∀ i, range (D i).disc.framing ⊆ U_k := fun i => (hD_rng i).trans (hD0_rng i)
  have hD_open_D0 : ∀ i, (D i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (D₀ i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := fun i =>
    (hD_open i).trans (image_mono fun _ hp => hp.1)
  refine ⟨D, hD_rng_Uk,
    fun i => (hD_rng_Uk i).trans (sdiff_subset.trans (inter_subset_left.trans interior_subset)),
    fun i => ((image_subset_range _ _).trans (hD_rng_Uk i)).trans (sdiff_subset.trans inter_subset_left),
    fun i => ((image_subset_range _ _).trans (hD_rng_Uk i)).trans (sdiff_subset.trans inter_subset_right),
    fun i l => (hD0_body i l).mono_left (hD_open_D0 i),
    fun i l hkl => (altBdySingleGropeRoom_disjoint_foreign_body Q hkl.symm).mono_left (hD_rng_Uk i),
    fun i l => (altBdySingleGropeRoom_disjoint_dual Q k l).mono_left (hD_rng_Uk i),
    hD_sign, hD_fin, hD_no3, fun i => (hD_balEq i).trans (hD0_bal i)⟩

/-- **FLAGSHIP #2 — Unconditional Single-Grope Balanced & Pairwise Core-Separated Caps
(`exists_v3_singleGrope_balanced_and_localCoreSeparated_4d`)**:
Composes `exists_v3_singleGrope_allCaps_balanced_4d` with
`swarm_crossShell_finiteCorePush_preserves_balance` inside the open room
`altBdySingleGropeRoom Q k \ (G_W k).stage1.toThickened.thickening`, producing
**unconditionally** a Stage-2 cap family `E : ∀ i, SmoothCap4D (height2CapBoundary (G_W k) i)`
that is simultaneously:
- **pairwise core-disjoint** (`Pairwise (fun i i' => Disjoint (range (E i).disc.core) (range (E i').disc.core))`),
- **algebraically balanced** (`∀ i, discSelfInterSignSum P.orient (E i).disc = 0`),
- self-transverse, finite, and self-triple-free,
- strictly inside `interior (N₀ k) ∩ OG.obstacleWExtᶜ`,
- disjoint from `(G_W k).stage1.toThickened.thickening`, ALL foreign bodies `(G_W l).bodyCarrier` (`l ≠ k`),
  and ALL dual framings `(Q.dual l).framing`! -/
theorem exists_v3_singleGrope_balanced_and_localCoreSeparated_4d
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hN₀_disj : ∀ l, Disjoint (N₀ l) OG.obstacleW)
    (hN₀_outer : ∀ k₁ l, Disjoint (N₀ k₁) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hN₀_other : ∀ k₁ l, k₁ ≠ l → Disjoint (N₀ k₁) (range (OG.outerCollar l).collarMap))
    (hGW_sub : ∀ l, (G_W l).toEmbeddedCappedGrope4D.carrier ⊆ N₀ l)
    (hGW_int : ∀ l, (G_W l).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W l).map ⊆ interior (N₀ l))
    (hBody_pw : Pairwise (fun k₁ k₂ => Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
    (hlf : LocallyFinite N₀)
    (k : OG.κ) (Cgen : V3PreparedTransverseCaps Q k) (Ctf : V3PreparedTripleFreeCaps Cgen) :
    ∃ E : ∀ i : Height2CapIndex (G_W k), SmoothCap4D (height2CapBoundary (G_W k) i),
      Pairwise (fun i i' : Height2CapIndex (G_W k) =>
        Disjoint (range (E i).disc.core) (range (E i').disc.core)) ∧
      (∀ i, range (E i).disc.framing ⊆ N₀ k) ∧
      (∀ i, (E i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior (N₀ k)) ∧
      (∀ i, (E i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ OG.obstacleWExtᶜ) ∧
      (∀ i, Disjoint (range (E i).disc.framing) (G_W k).stage1.toThickened.thickening) ∧
      (∀ i l, k ≠ l → Disjoint (range (E i).disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ i l, Disjoint (range (E i).disc.framing) (range (Q.dual l).framing)) ∧
      (∀ i (u v : ClosedD2), u ≠ v → (E i).disc.core u = (E i).disc.core v →
        manifoldTransverseSign4D P.orient (discCoreMap4D (E i).disc) (discCoreMap4D (E i).disc) u.1 v.1 ≠ 0) ∧
      (∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (E i).disc.core p.1 = (E i).disc.core p.2}.Finite) ∧
      (∀ i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        (E i).disc.core x = (E i).disc.core y → (E i).disc.core x ≠ (E i).disc.core z) ∧
      (∀ i, discSelfInterSignSum P.orient (E i).disc = 0) := by
  classical
  obtain ⟨D, hD_Uk, _, _, _, hD_body, _, _, hD_sign, hD_fin, hD_no3, hD_bal⟩ :=
    exists_v3_singleGrope_allCaps_balanced_4d Q hN₀_disj hN₀_outer hN₀_other hGW_sub hGW_int
      hBody_pw hlf k Cgen Ctf
  let N_room : Set M := altBdySingleGropeRoom Q k \ (G_W k).stage1.toThickened.thickening
  have hN_open : IsOpen N_room :=
    (isOpen_altBdySingleGropeRoom Q hGW_sub hlf k).sdiff
      (G_W k).stage1.toThickened.isCompact_thickening.isClosed
  have hN_K : Disjoint N_room OG.obstacleW :=
    (altBdySingleGropeRoom_disjoint_obstacleW Q k).mono_left sdiff_subset
  have hD_in_N : ∀ i, range (D i).disc.framing ⊆ N_room := by
    intro i x hx
    refine ⟨hD_Uk i hx, fun hs1 => ?_⟩
    rcases sepCap_range_subset_open_union_boundary (D i) hx with hopen | hbdy
    · exact Set.disjoint_left.mp (hD_body i k) hopen (Or.inl (Or.inl hs1))
    · have hb_tor : x ∈ (height2BranchStage (G_W k) i.1).torusMap (height2CapHandle (G_W k) i) '' modelPuncturedTorus4D := by
        rcases i with ⟨br, a⟩
        cases a with
        | inl l => exact ((height2BranchStage (G_W k) br).basisA_subset_bdry l hbdy).1
        | inr l => exact ((height2BranchStage (G_W k) br).basisB_subset_bdry l hbdy).1
      exact Set.disjoint_left.mp (stage2_torus_disjoint_rest_of_body (G_W k) i.1 (height2CapHandle (G_W k) i))
        hb_tor (Or.inl hs1)
  have hBoundary : ∀ i j : Height2CapIndex (G_W k), i ≠ j →
      Disjoint (range (D i).disc.core) (range (height2CapBoundary (G_W k) j).map) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ hbj
    by_cases hu : (u : Euc2) ∈ OpenD2
    · exact Set.disjoint_left.mp (hD_body i k) ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩
        (height2CapBoundary_subset_body (G_W k) j hbj)
    · have h1 : ‖(u : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt fun hlt => hu (mem_ball_zero_iff.mpr hlt))
      let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
      exact Set.disjoint_left.mp (height2CapBoundaries_pairwise (G_W k) hij)
        ⟨q, ((D i).disc.agrees_boundary q).symm⟩ hbj
  have hSelfFin : ∀ i, {u : Euc2 | u ∈ ClosedD2 ∧ ∃ v ∈ ClosedD2, v ≠ u ∧
      (D i).zeroSheetPush u = (D i).zeroSheetPush v}.Finite := fun i => by
    refine ((hD_fin i i).image fun p : ClosedD2 × ClosedD2 => (p.1 : Euc2)).subset ?_
    rintro u ⟨hu, v, hv, hvu, hEq⟩
    refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => hvu (congrArg (fun p : Height2CapIndex (G_W k) × ClosedD2 => (p.2 : Euc2)) h).symm, ?_⟩, rfl⟩
    rw [← (D i).zeroSheetPush_eq_core ⟨u, hu⟩, ← (D i).zeroSheetPush_eq_core ⟨v, hv⟩]; exact hEq
  have hCrossFin : ∀ i j, i ≠ j → {u : Euc2 | u ∈ ClosedD2 ∧
      (D i).zeroSheetPush u ∈ range (D j).disc.core}.Finite := fun i j hij => by
    refine ((hD_fin i j).image fun p : ClosedD2 × ClosedD2 => (p.1 : Euc2)).subset ?_
    rintro u ⟨hu, ⟨v, hvEq⟩⟩
    refine ⟨(⟨u, hu⟩, v), ⟨fun h => hij (congrArg Prod.fst h), ?_⟩, rfl⟩
    rw [← (D i).zeroSheetPush_eq_core ⟨u, hu⟩]; exact hvEq.symm
  have hSingle : ∀ i j, i ≠ j → ∀ u ∈ ClosedD2, (D i).zeroSheetPush u ∈ range (D j).disc.core →
      ∀ v ∈ ClosedD2, (D i).zeroSheetPush u = (D i).zeroSheetPush v → v = u := by
    intro i j hij u hu ⟨w, hwEq⟩ v hv hEq
    by_contra hvu
    have h1 : (D i).disc.core ⟨u, hu⟩ = (D i).disc.core ⟨v, hv⟩ := by
      rw [← (D i).zeroSheetPush_eq_core ⟨u, hu⟩, ← (D i).zeroSheetPush_eq_core ⟨v, hv⟩]; exact hEq
    have h2 : (D i).disc.core ⟨u, hu⟩ = (D j).disc.core w := by
      rw [← (D i).zeroSheetPush_eq_core ⟨u, hu⟩]; exact hwEq.symm
    exact hD_no3 i i j ⟨u, hu⟩ ⟨v, hv⟩ w
      (fun h => hvu (congrArg (fun p : Height2CapIndex (G_W k) × ClosedD2 => (p.2 : Euc2)) h).symm)
      (fun h => hij (congrArg Prod.fst h))
      (fun h => hij (congrArg Prod.fst h)) h1 h2
  have hNoTriple : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      Disjoint (range (D i).disc.core ∩ range (D j).disc.core) (range (D l).disc.core) := by
    intro i j l hij hil hjl
    rw [Set.disjoint_left]
    rintro _ ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩ ⟨z, hz⟩
    exact hD_no3 i j l x y z (fun h => hij (congrArg Prod.fst h))
      (fun h => hil (congrArg Prod.fst h)) (fun h => hjl (congrArg Prod.fst h)) hy.symm hz.symm
  obtain ⟨E, _, hE_pw, hE_N, _, _, hE_sign, hE_fin, hE_nt, hE_bal⟩ :=
    swarm_crossShell_finiteCorePush_preserves_balance P.orient (height2CapBoundary (G_W k)) D
      hN_open hN_K hD_in_N hBoundary hSelfFin hCrossFin hSingle hNoTriple
      (fun i u v huv hEq => hD_sign i i u v (fun h => huv (congrArg Prod.snd h)) hEq)
      (fun i => (hD_fin i i).subset fun p hp => ⟨fun h => hp.1 (congrArg Prod.snd h), hp.2⟩)
      (fun i x y z h12 h13 h23 hEq => hD_no3 i i i x y z
        (fun h => h12 (congrArg Prod.snd h)) (fun h => h13 (congrArg Prod.snd h))
        (fun h => h23 (congrArg Prod.snd h)) hEq)
      hD_bal
  have hE_Uk : ∀ i, range (E i).disc.framing ⊆ altBdySingleGropeRoom Q k :=
    fun i => (hE_N i).trans sdiff_subset
  exact ⟨E, hE_pw,
    fun i => (hE_Uk i).trans (sdiff_subset.trans (inter_subset_left.trans interior_subset)),
    fun i => ((image_subset_range _ _).trans (hE_Uk i)).trans (sdiff_subset.trans inter_subset_left),
    fun i => ((image_subset_range _ _).trans (hE_Uk i)).trans (sdiff_subset.trans inter_subset_right),
    fun i => disjoint_sdiff_left.mono_left (hE_N i),
    fun i l hkl => (altBdySingleGropeRoom_disjoint_foreign_body Q hkl.symm).mono_left (hE_Uk i),
    fun i l => (altBdySingleGropeRoom_disjoint_dual Q k l).mono_left (hE_Uk i),
    hE_sign, hE_fin, hE_nt, hE_bal⟩

/-- **Adapter into AGY #24 (`SwarmSepSingleGropeBalancedCaps Q k`)**:
Packages any within-grope core-separated, Stage-2 body-clear, balanced Stage-2 cap lift inside
`altBdySingleGropeRoom Q k` directly into `Nonempty (SwarmSepSingleGropeBalancedCaps Q k)` for
direct consumption by the cross-shell global separation engine
`OAI_SwarmSep_CrossShell_SingleGrope4D`. -/
theorem exists_swarmSepSingleGropeBalancedCaps_of_withinBodyClearSep_4d
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hBody_pw : Pairwise (fun k₁ k₂ => Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
    (k : OG.κ)
    (hWithin : ∃ E : ∀ i : Height2CapIndex (G_W k), SmoothCap4D (height2CapBoundary (G_W k) i),
      (∀ i, range (E i).disc.framing ⊆ altBdySingleGropeRoom Q k) ∧
      (∀ i, Disjoint ((E i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W k).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      Pairwise (fun i i' : Height2CapIndex (G_W k) =>
        Disjoint (range (E i).disc.core) (range (E i').disc.core)) ∧
      (∀ i (u v : ClosedD2), u ≠ v → (E i).disc.core u = (E i).disc.core v →
        manifoldTransverseSign4D P.orient (discCoreMap4D (E i).disc) (discCoreMap4D (E i).disc) u.1 v.1 ≠ 0) ∧
      (∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (E i).disc.core p.1 = (E i).disc.core p.2}.Finite) ∧
      (∀ i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        (E i).disc.core x = (E i).disc.core y → (E i).disc.core x ≠ (E i).disc.core z) ∧
      (∀ i, discSelfInterSignSum P.orient (E i).disc = 0)) :
    Nonempty (SwarmSepSingleGropeBalancedCaps Q k) := by
  obtain ⟨E, hE_Uk, hE_bodyK, hE_pw, hE_sign, hE_fin, hE_nt, hE_bal⟩ := hWithin
  refine ⟨SwarmSepSingleGropeBalancedCaps.mkOfOpenBody hBody_pw E
    (fun i => (hE_Uk i).trans (sdiff_subset.trans (inter_subset_left.trans interior_subset)))
    (fun i => ((image_subset_range _ _).trans (hE_Uk i)).trans (sdiff_subset.trans inter_subset_left))
    (fun i => ((image_subset_range _ _).trans (hE_Uk i)).trans (sdiff_subset.trans inter_subset_right))
    (fun i l => by
      by_cases hlk : l = k
      · subst hlk; exact hE_bodyK i
      · exact (altBdySingleGropeRoom_disjoint_foreign_body Q hlk).mono_left ((image_subset_range _ _).trans (hE_Uk i)))
    (fun i l => (altBdySingleGropeRoom_disjoint_dual Q k l).mono_left (hE_Uk i))
    hE_pw hE_sign hE_fin hE_nt hE_bal⟩

end SingleGropeBalancingAndAdapters

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.altBdy_contractGenus1_crossBalanced
#print axioms Poincare4DModern.Core.exists_v3_exterior_dual_crossBalanced_ST
#print axioms Poincare4DModern.Core.exists_v3_stage2_altBdyTwist_pm_one_4d
#print axioms Poincare4DModern.Core.exists_v3_stage2_cap_balanced_4d
#print axioms Poincare4DModern.Core.exists_tripleFree_transverse_balanced_capFamily_4d
#print axioms Poincare4DModern.Core.exists_v3_singleGrope_allCaps_balanced_4d
#print axioms Poincare4DModern.Core.exists_v3_singleGrope_balanced_and_localCoreSeparated_4d
#print axioms Poincare4DModern.Core.exists_swarmSepSingleGropeBalancedCaps_of_withinBodyClearSep_4d
