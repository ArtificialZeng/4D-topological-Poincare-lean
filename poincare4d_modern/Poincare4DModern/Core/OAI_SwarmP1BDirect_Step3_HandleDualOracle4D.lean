import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_GropeOpsAndCopies4D

/-!
# Pillar 1B Direct V2 Step 3 — Module 5B3: Handle Dual Oracle (`p1bStep3_build_cleanDualOracle_of_handle`)

Given any collar-standardized disjoint handle-cap pair `(D_self, D_dual)` on handle `j` of a smooth
model surface stage `S : SmoothModelSurfaceStage4D b` (with `D_dual` self-transverse, finite-DP,
triple-free), constructs a `CrossShellCleanDualOracle orient D_self U_open (Z_avoid ∪ S.toThickened.thickening)`
ready to plug directly into `swarm_crossShell_eliminate_all_crossings_balanced_ST` or single-crossing
tubing (`swarm_crossShell_exterior_eliminate_crossing_balanced_radius_ST`)!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

section HandleDualOracle

set_option maxHeartbeats 1200000 in
/-- **Clean Dual Oracle for Any Collar-Standardized Disjoint Handle Pair**:
Given ANY `S : SmoothModelSurfaceStage4D b`, handle `j`, side `side : Bool`, collar-standardized
disjoint caps `(D_self, D_dual)` (with `D_dual` self-transverse, finite, triple-free), open room
`U_open` containing `S.torusMap j '' modelPuncturedTorus4D` and `D_dual.openInt`, and ANY closed
`Z_avoid` avoiding `S.torusMap j '' modelPuncturedTorus4D` and `range D_dual.disc.framing`,
builds a `CrossShellCleanDualOracle orient D_self U_open (Z_avoid ∪ S.toThickened.thickening)`! -/
theorem p1bStep3_build_cleanDualOracle_of_handle
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) (side : Bool)
    {b_self b_dual : FramedDiskBoundary M K}
    (D_self : SmoothCap4D b_self) (D_dual : SmoothCap4D b_dual)
    {δ_s Λ_s δ_d Λ_d : ℝ}
    (hδs0 : 0 < δ_s) (hδs8 : δ_s ≤ 1 / 8) (hΛs0 : 0 < Λ_s) (hΛs1 : Λ_s ≤ 1 / 2)
    (hδd0 : 0 < δ_d) (hδd8 : δ_d ≤ 1 / 8) (hΛd0 : 0 < Λ_d) (hΛd1 : Λ_d ≤ 1 / 2)
    (hself_col : ∀ p : StandardHandle, 1 - δ_s / 4 ≤ ‖(p.1 : Euc2)‖ →
      D_self.disc.framing p = S.torusMap j (extBasisModel4D side (collarLinMap Λ_s (handleToEuc4 p))))
    (hdual_col : ∀ p : StandardHandle, 1 - δ_d / 4 ≤ ‖(p.1 : Euc2)‖ →
      D_dual.disc.framing p = S.torusMap j (extBasisModel4D (!side) (collarLinMap Λ_d (handleToEuc4 p))))
    (hself_disj_S : Disjoint (D_self.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (hdual_disj_S : Disjoint (D_dual.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (hself_disj_dual : Disjoint (Set.range D_self.disc.framing) (Set.range D_dual.disc.framing))
    (hdual_sign : ∀ x y : ClosedD2, x ≠ y → D_dual.disc.core x = D_dual.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D_dual.disc) (discCoreMap4D D_dual.disc) x.1 y.1 ≠ 0)
    (hdual_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_dual.disc.core p.1 = D_dual.disc.core p.2}.Finite)
    (hdual_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_dual.disc.core x = D_dual.disc.core y → D_dual.disc.core x ≠ D_dual.disc.core z)
    (U_open : Set M) (hU_open : IsOpen U_open) (hU_K : Disjoint U_open K)
    (hU_tor : S.torusMap j '' modelPuncturedTorus4D ⊆ U_open)
    (hU_dual : D_dual.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_open)
    (Z_avoid : Set M) (hZ_cl : IsClosed Z_avoid)
    (hZ_tor : Disjoint Z_avoid (S.torusMap j '' modelPuncturedTorus4D))
    (hZ_dual : Disjoint Z_avoid (Set.range D_dual.disc.framing)) :
    CrossShellCleanDualOracle orient D_self U_open (Z_avoid ∪ S.toThickened.thickening) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let V_ext : Set M := U_open \ Z_avoid
  have hVext_open : IsOpen V_ext := hU_open.sdiff hZ_cl
  have hVext_tor : S.torusMap j '' modelPuncturedTorus4D ⊆ V_ext := fun y hy =>
    ⟨hU_tor hy, Set.disjoint_right.mp hZ_tor hy⟩
  have hVext_K : Disjoint V_ext K := hU_K.mono_left sdiff_subset
  obtain ⟨b_merid, P₂, D_merid0, K_A0, _, _, hP2_g, _, _, _, _, _, _, hP2_sub, hM0_sub,
      hM0_inj, hM0_disj_P2, hP2_disj_self, hM0_disj_KA0, hKA0_rng, hKA0_open, hKA0_disj_P2,
      ⟨u_hit, hu_open, hu_iff, _, hu_sign⟩, hKA0_sign, hKA0_fin, hKA0_nt⟩ :=
    exists_exterior_torus_stage_ST S j side D_self D_dual
      hδs0 hδs8 hΛs0 hΛs1 hδd0 hδd8 hΛd0 hΛd1 hself_col hdual_col hself_disj_S hdual_disj_S
      V_ext hVext_open hVext_tor hVext_K
  -- Thin `K_A0` into `(range D_merid0.disc.core)ᶜ` so its FULL framing avoids `D_merid0.disc.core`!
  have hKA0_bdy_disj_M0core : Disjoint (Set.range (P₂.toThickened.basisA ⟨0, P₂.genus_pos⟩).map)
      (Set.range D_merid0.disc.core) := by
    rw [Set.disjoint_left]; rintro y hyb ⟨u, huEq⟩
    have hP : y ∈ P₂.toThickened.thickening := P₂.toThickened.basisA_subset ⟨0, P₂.genus_pos⟩ hyb
    by_cases hu : (u : Euc2) ∈ OpenD2
    · exact Set.disjoint_left.mp hM0_disj_P2 ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, huEq⟩ hP
    · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
      let qu : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy P₂ ⟨0, P₂.genus_pos⟩)
        ((P₂.basisA_subset_bdry ⟨0, P₂.genus_pos⟩ hyb).1) ⟨qu, (D_merid0.disc.agrees_boundary qu).symm.trans huEq⟩
  obtain ⟨K_A, hKA_disj_M0core, hKA_sub_rng, hKA_sub_open, hKA_cm, hKA_core, _⟩ :=
    K_A0.exists_thinning_into_open (isCompact_range D_merid0.disc.core.continuous).isClosed.isOpen_compl
      (Set.disjoint_left.mp (Disjoint.union_left hM0_disj_KA0.symm hKA0_bdy_disj_M0core))
  have hKA_rng : Set.range K_A.disc.framing ⊆ Set.range D_dual.disc.framing := hKA_sub_rng.trans hKA0_rng
  have hKA_open : K_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      D_dual.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := hKA_sub_open.trans hKA0_open
  have hKA_disj_P2 : Disjoint (K_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      P₂.toThickened.thickening := hKA0_disj_P2.mono_left hKA_sub_open
  -- Open room `V_P2` around `P₂` avoiding `S`, `Z_avoid`, `D_self.core`, and `D_merid0.core`!
  let V_P2 : Set M := V_ext \ (S.toThickened.thickening ∪ Set.range D_self.disc.core ∪ Set.range D_merid0.disc.core)
  have hVP2_open : IsOpen V_P2 := hVext_open.sdiff
    ((S.toThickened.isCompact_thickening.isClosed.union (isCompact_range D_self.disc.core.continuous).isClosed).union
      (isCompact_range D_merid0.disc.core.continuous).isClosed)
  have hVP2_tor : ∀ l, P₂.torusMap l '' modelPuncturedTorus4D ⊆ V_P2 := fun l y hy => by
    have hP : y ∈ P₂.toThickened.thickening := by rw [P₂.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨l, hy⟩)
    refine ⟨(hP2_sub hP).1, ?_⟩
    rintro ((hS | hSelf) | ⟨u, huEq⟩)
    · exact (hP2_sub hP).2 hS
    · exact Set.disjoint_left.mp hP2_disj_self hP hSelf
    · by_cases hu : (u : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp hM0_disj_P2 ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, huEq⟩ hP
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        let qu : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
        exact Set.disjoint_left.mp (torusMap_disjoint_bdy P₂ l) hy ⟨qu, (D_merid0.disc.agrees_boundary qu).symm.trans huEq⟩
  let CA_fam : ∀ l : Fin P₂.toThickened.genus, SmoothCap4D (P₂.toThickened.basisA l) := fun l =>
    (show (⟨0, P₂.genus_pos⟩ : Fin P₂.toThickened.genus) = l from Fin.ext (by omega)) ▸ K_A
  have hCA_fr : ∀ l, (CA_fam l).disc.framing = K_A.disc.framing := fun l =>
    p1bStep3_cap_transport_framing (K_D := fun _ => K) (b_D := P₂.toThickened.basisA) (Fin.ext (by omega)) K_A
  have hCA_core : ∀ l, (CA_fam l).disc.core = K_A0.disc.core := fun l =>
    (ContinuousMap.ext fun u => congrArg (fun f : C(StandardHandle, M) => f (u, ⟨0, mem_closedBall_self zero_le_one⟩)) (hCA_fr l)).trans
      (ContinuousMap.ext hKA_core)
  have hCA_cm : ∀ l, discCoreMap4D (CA_fam l).disc = discCoreMap4D K_A0.disc := fun l =>
    (p1bStep3_cap_transport_coreMap (K_D := fun _ => K) (b_D := P₂.toThickened.basisA) (Fin.ext (by omega)) K_A).trans hKA_cm
  obtain ⟨D_contr, r_col, hrcol_lt, hContr_col, hContr_rng, hContr_open,
      hContr_sign, hContr_fin, hContr_nt, hContr_bal⟩ :=
    asymmetricContractSurfaceStageA_balanced orient P₂ CA_fam
      (fun l => by rw [hCA_fr l]; exact hKA_disj_P2)
      (fun l₁ l₂ hne => absurd (Fin.ext (by omega)) hne)
      (fun l x y hxy hEq => by rw [hCA_cm l]; rw [hCA_core l] at hEq; exact hKA0_sign orient x y hxy hEq hdual_sign)
      (fun l => by rw [hCA_core l]; exact hKA0_fin hdual_fin)
      (fun l x y z h1 h2 h3 hEq => by rw [hCA_core l] at hEq ⊢; exact hKA0_nt hdual_nt x y z h1 h2 h3 hEq)
      V_P2 hVP2_open hVP2_tor (hVext_K.mono_left sdiff_subset)
  have hKA_sub_VextS : Set.range K_A.disc.framing ⊆ V_ext \ S.toThickened.thickening := by
    rintro y ⟨p, rfl⟩
    have hnotZ : K_A.disc.framing p ∉ Z_avoid := Set.disjoint_right.mp hZ_dual (hKA_rng ⟨p, rfl⟩)
    by_cases hp : (p.1 : Euc2) ∈ OpenD2
    · have ho := hKA_open ⟨p, hp, rfl⟩
      exact ⟨⟨hU_dual ho, hnotZ⟩, Set.disjoint_left.mp hdual_disj_S ho⟩
    · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp fun h => hp (mem_ball_zero_iff.mpr h))
      let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
      exact hP2_sub (P₂.toThickened.basisA_subset ⟨0, P₂.genus_pos⟩ ⟨q, (K_A.disc.agrees_boundary q).symm⟩)
  have hContr_sub_VextS : Set.range D_contr.disc.framing ⊆ V_ext \ S.toThickened.thickening :=
    hContr_rng.trans (union_subset (union_subset hP2_sub (iUnion_subset fun l => by rw [hCA_fr l]; exact hKA_sub_VextS))
      (fun _ h => ⟨h.1, fun hS => h.2 (Or.inl (Or.inl hS))⟩))
  have hContr_disj_self : Disjoint (Set.range D_contr.disc.framing) (Set.range D_self.disc.core) :=
    Disjoint.mono_left hContr_rng (Disjoint.union_left (Disjoint.union_left hP2_disj_self
      (disjoint_iUnion_left.mpr fun l => by
        rw [hCA_fr l]; exact hself_disj_dual.symm.mono hKA_rng D_self.disc.range_core_subset))
      (Set.disjoint_left.mpr fun _ h hSelf => h.2 (Or.inl (Or.inr hSelf))))
  have hContr_open_disj_M0core : Disjoint (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Set.range D_merid0.disc.core) := by
    refine Disjoint.mono_left hContr_open (Disjoint.union_left (Disjoint.union_left ?_ ?_)
      (Set.disjoint_left.mpr fun _ h hM => h.2 (Or.inr hM)))
    · rw [Set.disjoint_left]; rintro y ⟨hP, hnb⟩ ⟨u, huEq⟩
      by_cases hu : (u : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp hM0_disj_P2 ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, huEq⟩ hP
      · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        let qu : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
        exact hnb ⟨qu, (D_merid0.disc.agrees_boundary qu).symm.trans huEq⟩
    · refine disjoint_iUnion_left.mpr fun l => ?_
      rw [hCA_fr l]
      exact (disjoint_compl_left.mono_left hKA_disj_M0core).mono_left (image_subset_range _ _)
  -- Thin `D_merid0` first off `D_contr.openInt`, then its `{2/3 ≤ ‖p.1‖}` collar off `range D_self.disc.core`!
  obtain ⟨D_merid1, hM1_rng, hM1_open, hM1_core, hM1_cm, hM1_inj, hContr_disj_M1⟩ :=
    p1bStep3_thinMerid_disjoint_of_stageCollar P₂ D_merid0 hM0_inj hM0_disj_P2
      D_contr hrcol_lt hContr_col hContr_open_disj_M0core
  obtain ⟨D_merid, hM_inj, hM_rng1, hM_open1, hM_core1, hM_cm1, hM_col_self⟩ :=
    p1bStep3_thinMerid_avoid_closed_annulus D_merid1 hM1_inj (2 / 3 : ℝ) (by norm_num)
      (Set.range D_self.disc.core) (isCompact_range D_self.disc.core.continuous).isClosed
      (fun u hu hSelf => by
        rcases hSelf with ⟨w, hwEq⟩
        have hq0 : u = ⟨0, mem_closedBall_self zero_le_one⟩ := ((hu_iff w u).mp (hwEq.trans (hM1_core u))).2
        rw [hq0] at hu; simp at hu; linarith)
      (hP2_disj_self.mono_left P₂.toThickened.bdry_subset)
  have hM_sub_VextS : Set.range D_merid.disc.framing ⊆ V_ext \ S.toThickened.thickening :=
    (hM_rng1.trans hM1_rng).trans hM0_sub
  have hM_core_eq : ∀ u : ClosedD2, D_merid.disc.core u = D_merid0.disc.core u :=
    fun u => (hM_core1 u).trans (hM1_core u)
  have hM_cm_eq : discCoreMap4D D_merid.disc = discCoreMap4D D_merid0.disc := hM_cm1.trans hM1_cm
  let V_seam : Set M := V_ext \ (S.toThickened.thickening ∪ Set.range D_self.disc.core)
  have hVs_open : IsOpen V_seam :=
    hVext_open.sdiff (S.toThickened.isCompact_thickening.isClosed.union (isCompact_range D_self.disc.core.continuous).isClosed)
  have hVs_bdy : Set.range b_merid.map ⊆ V_seam := fun y hy =>
    ⟨(hP2_sub (P₂.toThickened.bdry_subset hy)).1, fun h =>
      h.elim (hP2_sub (P₂.toThickened.bdry_subset hy)).2 (Set.disjoint_left.mp hP2_disj_self (P₂.toThickened.bdry_subset hy))⟩
  have hsign_ne : manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_merid.disc) u_hit.1 0 ≠ 0 := by
    rw [hM_cm_eq]; intro h0; have h1 := hu_sign orient; rw [h0] at h1; norm_num at h1
  exact ⟨b_merid, D_merid, D_contr, V_seam,
    hM_sub_VextS.trans (sdiff_subset.trans sdiff_subset),
    Set.disjoint_left.mpr fun _ hy hZS => hZS.elim (hM_sub_VextS hy).1.2 (hM_sub_VextS hy).2,
    hM_inj, hM_col_self,
    hContr_sub_VextS.trans (sdiff_subset.trans sdiff_subset),
    Set.disjoint_left.mpr fun _ hy hZS => hZS.elim (hContr_sub_VextS hy).1.2 (hContr_sub_VextS hy).2,
    hContr_disj_self, hContr_disj_M1.mono_right hM_open1,
    hVs_open, hVs_bdy, sdiff_subset.trans sdiff_subset, hVext_K.mono_left sdiff_subset,
    Set.disjoint_left.mpr fun _ hV hZS => hZS.elim hV.1.2 (fun hS => hV.2 (Or.inl hS)),
    Set.disjoint_left.mpr fun _ hV hSelf => hV.2 (Or.inr hSelf),
    ⟨u_hit, hu_open, fun u q => by rw [hM_core_eq q]; exact hu_iff u q, hsign_ne⟩,
    hContr_sign, hContr_fin, hContr_nt, hContr_bal⟩

end HandleDualOracle

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_build_cleanDualOracle_of_handle
