import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_03A_SeamRadialStrip4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_03B_SeamNormalHomotopy4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_06A0_TrimTorusAndSeamStrip4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B1_Stage1BaseCaps4D

/-!
# Frontier #3 `Sub3.2` Step C — Module BdyV2_03C2: Unconditional Stage-1 Punctured-Torus Meridian Caps
(`BKKPR15_16Stage4_SwarmP1AF3_BdyV2_03C2_Stage1TorusCaps4D`)

Combines compiled `BdyV2_03A` (`bdyV2_seam_radial_strip_avoids_torus`),
`BdyV2_03B` (`bdyV2_seam_normal_homotopy_clear`),
`BdyV2_03C1` (`bdyV2_torus_collar_avoids_base`), and
`R2B_05B1` (`r2b_stage1_retainedBase_meridian_cap_uncond`) to export:
- `bdyV2_stage1_torus_meridian_cap_uncond_of_path` (arbitrary safe path `γ` to the seam!)
- `bdyV2_stage1_torus_meridian_cap_uncond` (arbitrary `(θ₀, φ₀) ∈ torusPunctured2D`!)

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff InnerProductSpace Classical
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop

namespace Poincare4DModern.Core

section Stage1FullMeridianCaps

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1200000 in
/-- **Unconditional Stage-1 Punctured-Torus Meridian Cap Along Any Safe Path (`bdyV2_stage1_torus_meridian_cap_uncond_of_path`)**:
Given ANY path `γ : C(unitInterval, BoundaryS1 × BoundaryS1)` inside `torusPunctured2D` from `(θ₀, φ₀)` to
the seam `torusPuncturedBdry` whose image `(S1.t l).torusMap j (torusThickMap (γ s).1 (γ s).2 w)` lies in
`U_shell \ K_avoid`, produces `ε₀ > 0` such that for ALL `0 < ε ≤ ε₀`, there is a continuous meridian cap
`D_tor : C(ClosedD2, M)` with boundary `w ↦ (S1.t l).torusMap j (torusThickMap θ₀ φ₀ ((1+ε)•w))` avoiding
**ALL of `K_avoid ∪ (S1.T l).stage.toThickened.thickening`** inside `U_shell`!
Works BOTH for Stage 1 (arbitrary `(θ₀, φ₀)`) AND for Stage-2 commutator anchors `(s32cOrthoS1, torusBaseE0)` /
`(torusBaseE0, s32cOrthoS1)` where `K_avoid` includes all Stage-2 bodies (which only meet `S1.T l` on `basisA ∪ basisB`)! -/
theorem bdyV2_stage1_torus_meridian_cap_uncond_of_path
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (θ₀ φ₀ : BoundaryS1)
    (γ : C(unitInterval, BoundaryS1 × BoundaryS1))
    (hγ0 : γ 0 = (θ₀, φ₀)) (hγ1 : γ 1 ∈ torusPuncturedBdry) (hγ_mem : ∀ s, γ s ∈ torusPunctured2D)
    {K_avoid U_shell : Set M} (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_avoid)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hRet_avoid : Disjoint (S1.B.swarmRetainedBase S1.ρ l) K_avoid)
    (hRet_shell : S1.B.swarmRetainedBase S1.ρ l ⊆ U_shell)
    (hγ_ok : ∀ (s : unitInterval) (w : BoundaryS1),
      (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 w.1) ∉ K_avoid ∧
      (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 w.1) ∈ U_shell) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_tor : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) =
            (S1.t l).torusMap j (torusThickMap θ₀.1 φ₀.1 ((1 + ε) • w.1))) ∧
          Disjoint (Set.range D_tor) (K_avoid ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_tor ⊆ U_shell := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let F := (S1.B.base l).F (S1.ρ l)
  let UF := (S1.B.base l).UF (S1.ρ l)
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  let G := (S1.t l).torusMap j
  let UG := (S1.t l).torusOpenDom j
  let θ_s : BoundaryS1 := (γ 1).1
  let φ_s : BoundaryS1 := (γ 1).2
  let α_s : BoundaryS1 := ((S1.t l).seamParam j).symm ⟨(θ_s, φ_s), hγ1⟩
  have hsp_s : (S1.t l).seamParam j α_s = ⟨(θ_s, φ_s), hγ1⟩ := ((S1.t l).seamParam j).apply_symm_apply _
  let u_c : Euc 2 := (S1.C l).u j
  let δ_c : ℝ := (S1.δ l).1 j
  have hδc0 : 0 < δ_c := (S1.C l).size_pos (S1.δ l) j
  let e_rad : Euc 2 := α_s.1
  have herad : ‖e_rad‖ = 1 := norm_eq_one_of_boundaryS1 α_s
  let u_s : Euc 2 := u_c + δ_c • e_rad
  -- Basic retained base compact sets:
  let A_ret : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖u - (S1.C l).u m‖}
  have hAret_cl : IsClosed A_ret :=
    (isClosed_le continuous_norm continuous_const).inter
      (by
        rw [show (fun u : Euc 2 => ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖u - (S1.C l).u m‖) =
            ⋂ m : Fin (S1.C l).g, {u : Euc 2 | (S1.δ l).1 m ≤ ‖u - (S1.C l).u m‖} from
          Set.ext fun u => by simp [Set.mem_iInter]; exact Iff.rfl]
        exact isClosed_iInter fun m => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hAret_cpt : IsCompact A_ret :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hAret_cl fun _ hu => mem_closedBall_zero_iff.mpr hu.1
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKret_eq : K_ret = handleToEuc4 '' {p : StandardHandle |
      ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖} := by
    ext z; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hum⟩, hv1⟩, rfl⟩
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv1⟩), hum, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩
  have hRet_eq : S1.B.swarmRetainedBase S1.ρ l = F '' K_ret := by rw [hKret_eq]; rfl
  have hKret_cpt : IsCompact K_ret :=
    (hAret_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hKret_sub : K_ret ⊆ UF := by rw [hKret_eq]; exact hOK.2.2.2.1
  have hKret_inj : Set.InjOn F K_ret := by rw [hKret_eq]; exact hOK.2.2.2.2.1
  obtain ⟨r_F, hrF0, hrF_sub, hrF_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hOK.1 hKret_cpt hKret_sub hOK.2.1 hOK.2.2.1 hKret_inj
  -- Closed union of ALL OTHER Stage-1 tori `j' ≠ j`:
  let K_other : Set M := ⋃ (j' : Fin (S1.C l).g) (_ : j' ≠ j), (S1.t l).torusMap j' '' modelPuncturedTorus4D
  have hMod_cpt : IsCompact modelPuncturedTorus4D := by
    have hP_cl : IsClosed torusPunctured2D :=
      isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    exact (hP_cl.isCompact.prod isCompact_univ).image
      (s32c_torusThickMap_continuous.comp
        ((((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd)))
  have hKother_cl : IsClosed K_other := isClosed_iUnion_of_finite fun j' =>
    isClosed_iUnion_of_finite fun _ =>
      (hMod_cpt.image_of_continuousOn (((S1.t l).htor_cd j').continuousOn.mono ((S1.t l).htor_dom j'))).isClosed
  -- Seam gluing helper on `u_c + δ_c • α`:
  have hseam_in_Aret : ∀ α : BoundaryS1, u_c + δ_c • α.1 ∈ A_ret ∧ ‖u_c + δ_c • α.1‖ < 1 ∧
      ∀ m : Fin (S1.C l).g, m ≠ j → (S1.δ l).1 m < ‖(u_c + δ_c • α.1) - (S1.C l).u m‖ := fun α => by
    have h1 : ‖u_c + δ_c • α.1‖ < 1 := by
      calc ‖u_c + δ_c • α.1‖ ≤ ‖u_c‖ + ‖δ_c • α.1‖ := norm_add_le _ _
        _ = ‖u_c‖ + δ_c := by rw [norm_smul, Real.norm_of_nonneg hδc0.le, norm_eq_one_of_boundaryS1 α, mul_one]
        _ < 1 := (S1.C l).size_in (S1.δ l) j
    have hdist_j : ‖(u_c + δ_c • α.1) - u_c‖ = δ_c := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδc0.le, norm_eq_one_of_boundaryS1 α, mul_one]
    have hm_gt : ∀ m : Fin (S1.C l).g, m ≠ j → (S1.δ l).1 m < ‖(u_c + δ_c • α.1) - (S1.C l).u m‖ := fun m hmj => by
      have hgap := (S1.C l).size_gap (S1.δ l) hmj
      have htri : ‖(S1.C l).u m - u_c‖ - ‖(u_c + δ_c • α.1) - u_c‖ ≤
          ‖((S1.C l).u m - u_c) - ((u_c + δ_c • α.1) - u_c)‖ := norm_sub_norm_le _ _
      rw [show ((S1.C l).u m - u_c) - ((u_c + δ_c • α.1) - u_c) = (S1.C l).u m - (u_c + δ_c • α.1) by abel,
        norm_sub_rev ((S1.C l).u m) (u_c + δ_c • α.1), hdist_j] at htri
      dsimp only [δ_c, u_c] at htri ⊢
      have hgap' : (S1.δ l).1 m + (S1.δ l).1 j < ‖(S1.C l).u m - (S1.C l).u j‖ := hgap
      linarith [hgap', htri]
    refine ⟨⟨h1.le, fun m => ?_⟩, h1, hm_gt⟩
    by_cases hmj : m = j
    · subst hmj; exact hdist_j.ge
    · exact (hm_gt m hmj).le
  have hglue_all : ∀ (α : BoundaryS1) (v : ClosedD2),
      u_c + δ_c • α.1 ∈ A_ret ∧
      F (euc2ProdToEuc4 (u_c + δ_c • α.1, v.1)) =
        G (torusThickMap ((S1.t l).seamParam j α).1.1.1 ((S1.t l).seamParam j α).1.2.1 v.1) := fun α v => by
    let p_att : attachingRegion := ⟨(⟨α.1, sphere_subset_closedBall α.2⟩, v), α.2⟩
    exact ⟨(hseam_in_Aret α).1, (S1.t l).hseam_glue j p_att⟩
  have hAret_local : ∀ α : BoundaryS1, ∃ r_loc > 0,
      ∀ u : Euc 2, dist u (u_c + δ_c • α.1) < r_loc → δ_c ≤ ‖u - u_c‖ → u ∈ A_ret := fun α => by
    let O : Set (Euc 2) := {u : Euc 2 | ‖u‖ < 1 ∧ ∀ m : Fin (S1.C l).g, m ≠ j → (S1.δ l).1 m < ‖u - (S1.C l).u m‖}
    have hO_open : IsOpen O :=
      (isOpen_lt continuous_norm continuous_const).inter
        (by
          rw [show (fun u : Euc 2 => ∀ m : Fin (S1.C l).g, m ≠ j → (S1.δ l).1 m < ‖u - (S1.C l).u m‖) =
              ⋂ m : Fin (S1.C l).g, ⋂ (_ : m ≠ j), {u : Euc 2 | (S1.δ l).1 m < ‖u - (S1.C l).u m‖} from
            Set.ext fun u => by simp [Set.mem_iInter]; exact Iff.rfl]
          exact isOpen_iInter_of_finite fun m => isOpen_iInter_of_finite fun _ =>
            isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
    obtain ⟨r_loc, hrl0, hrl_sub⟩ := Metric.isOpen_iff.mp hO_open _ ⟨(hseam_in_Aret α).2.1, (hseam_in_Aret α).2.2⟩
    refine ⟨r_loc, hrl0, fun u hu hdj => ?_⟩
    have hmem := hrl_sub hu
    refine ⟨hmem.1.le, fun m => ?_⟩
    by_cases hmj : m = j
    · subst hmj; exact hdj
    · exact (hmem.2 m hmj).le
  -- Find `t_max > 0` so `u_s + t • e_rad` (`0 < t ≤ t_max`) stays strictly inside open retained base!
  obtain ⟨r_s_loc, hrsl0, hrsl_sub⟩ := hAret_local α_s
  let O_s : Set (Euc 2) := {u : Euc 2 | ‖u‖ < 1 ∧ ∀ m : Fin (S1.C l).g, m ≠ j → (S1.δ l).1 m < ‖u - (S1.C l).u m‖}
  have hOs_open : IsOpen O_s :=
    (isOpen_lt continuous_norm continuous_const).inter
      (by
        rw [show (fun u : Euc 2 => ∀ m : Fin (S1.C l).g, m ≠ j → (S1.δ l).1 m < ‖u - (S1.C l).u m‖) =
            ⋂ m : Fin (S1.C l).g, ⋂ (_ : m ≠ j), {u : Euc 2 | (S1.δ l).1 m < ‖u - (S1.C l).u m‖} from
          Set.ext fun u => by simp [Set.mem_iInter]; exact Iff.rfl]
        exact isOpen_iInter_of_finite fun m => isOpen_iInter_of_finite fun _ =>
          isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
  obtain ⟨r_o, hro0, hro_sub⟩ := Metric.isOpen_iff.mp hOs_open u_s ⟨(hseam_in_Aret α_s).2.1, (hseam_in_Aret α_s).2.2⟩
  let t_max : ℝ := r_o / 2
  have htmax0 : 0 < t_max := half_pos hro0
  have hray_in : ∀ t : ℝ, 0 ≤ t → t ≤ t_max →
      u_s + t • e_rad ∈ O_s ∧ u_s + t • e_rad ∈ A_ret ∧ ‖(u_s + t • e_rad) - u_c‖ = δ_c + t := fun t ht0 ht_le => by
    have hdist_u : dist (u_s + t • e_rad) u_s < r_o := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0, herad, mul_one]
      dsimp only [t_max] at ht_le; linarith
    have hOs := hro_sub hdist_u
    have hdc : ‖(u_s + t • e_rad) - u_c‖ = δ_c + t := by
      rw [show (u_s + t • e_rad) - u_c = (δ_c + t) • e_rad by dsimp only [u_s]; module,
        norm_smul, Real.norm_of_nonneg (by linarith), herad, mul_one]
    refine ⟨hOs, ⟨hOs.1.le, fun m => ?_⟩, hdc⟩
    by_cases hmj : m = j
    · subst hmj; rw [hdc]; linarith
    · exact (hOs.2 m hmj).le
  have houtside : ∀ t : ℝ, 0 < t → t ≤ t_max → ∀ v : ClosedD2,
      euc2ProdToEuc4 (u_c + (δ_c + t) • e_rad, v.1) ∈ UF ∧
      F (euc2ProdToEuc4 (u_c + (δ_c + t) • e_rad, v.1)) ∉ G '' modelPuncturedTorus4D := fun t ht0 ht_le v => by
    have hu_eq : u_c + (δ_c + t) • e_rad = u_s + t • e_rad := by dsimp only [u_s]; module
    rw [hu_eq]
    have hri := hray_in t ht0.le ht_le
    have hzK : euc2ProdToEuc4 (u_s + t • e_rad, v.1) ∈ K_ret := ⟨(_, v.1), ⟨hri.2.1, v.2⟩, rfl⟩
    refine ⟨hKret_sub hzK, fun hmemG => ?_⟩
    have hmem_inter : F (euc2ProdToEuc4 (u_s + t • e_rad, v.1)) ∈
        (F '' (handleToEuc4 '' {p : StandardHandle | ∀ m, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖})) ∩
          (G '' modelPuncturedTorus4D) :=
      ⟨⟨_, by rw [← hKret_eq]; exact hzK, rfl⟩, hmemG⟩
    rw [(S1.t l).hbase_inter_torus j] at hmem_inter
    rcases hmem_inter with ⟨_, ⟨p, hpj, rfl⟩, hEq⟩
    have hz2 : handleToEuc4 p ∈ K_ret := by
      rw [hKret_eq]; refine ⟨p, fun m => ?_, rfl⟩
      by_cases hmj : m = j
      · subst hmj; exact hpj.ge
      · have hgap := (S1.C l).size_gap (S1.δ l) hmj
        have htri : ‖(S1.C l).u m - u_c‖ - ‖(p.1 : Euc 2) - u_c‖ ≤
            ‖((S1.C l).u m - u_c) - ((p.1 : Euc 2) - u_c)‖ := norm_sub_norm_le _ _
        rw [show ((S1.C l).u m - u_c) - ((p.1 : Euc 2) - u_c) = (S1.C l).u m - (p.1 : Euc 2) by abel,
          norm_sub_rev ((S1.C l).u m) p.1, hpj] at htri
        linarith
    have huEq : (p.1 : Euc 2) = u_s + t • e_rad := by
      have := congrArg (fun z => (euc4ToEuc2Prod z).1) (hKret_inj hz2 hzK hEq)
      simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
    change ‖(p.1 : Euc 2) - u_c‖ = δ_c at hpj
    rw [huEq, hri.2.2] at hpj; linarith
  have hinter : ∀ (θ φ : BoundaryS1) (v : ClosedD2),
      (θ, φ) ∈ torusPunctured2D → (θ, φ) ∉ torusPuncturedBdry →
      G (torusThickMap θ.1 φ.1 v.1) ∉ F '' K_ret := fun θ φ v hmem hnotB hmemF => by
    have hmem_inter : G (torusThickMap θ.1 φ.1 v.1) ∈
        (F '' (handleToEuc4 '' {p : StandardHandle | ∀ m, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖})) ∩
          (G '' modelPuncturedTorus4D) :=
      ⟨by rw [← hKret_eq]; exact hmemF, ⟨_, ⟨((θ, φ), v), ⟨hmem, trivial⟩, rfl⟩, rfl⟩⟩
    rw [(S1.t l).hbase_inter_torus j] at hmem_inter
    rcases hmem_inter with ⟨_, ⟨p, hpj, rfl⟩, hEq⟩
    let α_p : BoundaryS1 := ⟨δ_c⁻¹ • ((p.1 : Euc 2) - u_c), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδc0.le), hpj, inv_mul_cancel₀ hδc0.ne']⟩
    have hup : (p.1 : Euc 2) = u_c + δ_c • α_p.1 := by
      dsimp only [α_p]; rw [smul_smul, mul_inv_cancel₀ hδc0.ne', one_smul, add_sub_cancel]
    have hgl_p := (hglue_all α_p p.2).2
    rw [← hup] at hgl_p
    have hGeq : G (torusThickMap ((S1.t l).seamParam j α_p).1.1.1 ((S1.t l).seamParam j α_p).1.2.1 p.2.1) =
        G (torusThickMap θ.1 φ.1 v.1) := hgl_p.symm.trans hEq
    have hM1 : torusThickMap ((S1.t l).seamParam j α_p).1.1.1 ((S1.t l).seamParam j α_p).1.2.1 p.2.1 ∈ modelPuncturedTorus4D :=
      ⟨(((S1.t l).seamParam j α_p).1, p.2), ⟨le_of_eq ((S1.t l).seamParam j α_p).2.symm, trivial⟩, rfl⟩
    have hM2 : torusThickMap θ.1 φ.1 v.1 ∈ modelPuncturedTorus4D := ⟨((θ, φ), v), ⟨hmem, trivial⟩, rfl⟩
    have hzeq := (S1.t l).htor_inj j hM1 hM2 hGeq
    have hv0a : -4 < p.2.1 0 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.2.2); linarith [(abs_le.mp this).1]
    have hv1a : -4 < p.2.1 1 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.2.2); linarith [(abs_le.mp this).1]
    have hv0b : -4 < v.1 0 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2); linarith [(abs_le.mp this).1]
    have hv1b : -4 < v.1 1 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2); linarith [(abs_le.mp this).1]
    obtain ⟨_, _, hθa, hφa⟩ := r2bTorusUnpack_torusThickMap (θ := ((S1.t l).seamParam j α_p).1.1) (φ := ((S1.t l).seamParam j α_p).1.2) hv0a hv1a
    obtain ⟨_, _, hθb, hφb⟩ := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) hv0b hv1b
    have hQeq := congrArg r2bTorusQ hzeq
    simp only [r2bTorusQ, hθa, hφa, hθb, hφb] at hQeq
    exact hnotB (hQeq.symm.trans ((S1.t l).seamParam j α_p).2)
  -- Invoke the 4 building blocks:
  -- (1) Radial strip `[0, t₀]` along `u_s + t • e_rad` avoiding `G '' modelPuncturedTorus4D`:
  obtain ⟨t₀, ε_st, ht00, ht0_le, hεst0, hStrip_G⟩ :=
    bdyV2_seam_radial_strip_avoids_torus hOK.1 ((S1.t l).htor_open j) hOK.2.1 ((S1.t l).htor_cd j)
      hOK.2.2.1 ((S1.t l).htor_bij j) ((S1.t l).htor_dom j) ((S1.t l).htor_inj j)
      hδc0 herad (fun α v => ⟨hKret_sub ⟨(_, v.1), ⟨(hglue_all α v).1, v.2⟩, rfl⟩, (hglue_all α v).2⟩)
      htmax0 houtside
  -- (2) Retained-base meridian cap at `u₁ := u_s + t₀ • e_rad` (strictly in open retained base!):
  let u₁ : Euc 2 := u_s + t₀ • e_rad
  have hu₁_ray := hray_in t₀ ht00.le ht0_le
  have hu₁_ret : ∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u₁ - (S1.C l).u m‖ := fun m => by
    by_cases hmj : m = j
    · subst hmj; rw [hu₁_ray.2.2]; linarith
    · exact hu₁_ray.1.2 m hmj
  obtain ⟨ε_u1, hεu10, hCap_u1⟩ :=
    r2b_stage1_retainedBase_meridian_cap_uncond Qv hLift S1 S2_r1 S' l hK_cl hU_open
      hSph_avoid hSph_shell hRet_avoid hRet_shell ⟨hu₁_ray.1.1, hu₁_ret⟩
  -- (3) Seam normal homotopy between `G(torusThickMap θ_s φ_s ((1+ε)•w))` and `F(u_s, (1+ε)•w)` avoiding `K_avoid ∪ K_other ∪ F''K_ret ∪ G''M`:
  have hSeam_ok_ext : ∀ w : BoundaryS1,
      F (euc2ProdToEuc4 (u_s, w.1)) ∉ (K_avoid ∪ K_other) ∧ F (euc2ProdToEuc4 (u_s, w.1)) ∈ U_shell := fun w => by
    have hzK : euc2ProdToEuc4 (u_s, w.1) ∈ K_ret := ⟨(u_s, w.1), ⟨(hseam_in_Aret α_s).1, sphere_subset_closedBall w.2⟩, rfl⟩
    refine ⟨?_, hRet_shell (by rw [hRet_eq]; exact ⟨_, hzK, rfl⟩)⟩
    rintro (hK | hKo)
    · exact Set.disjoint_left.mp hRet_avoid (by rw [hRet_eq]; exact ⟨_, hzK, rfl⟩) hK
    · rcases Set.mem_iUnion.mp hKo with ⟨j', hj'⟩; rcases Set.mem_iUnion.mp hj' with ⟨hj'ne, hj'm⟩
      have hmem_inter : F (euc2ProdToEuc4 (u_s, w.1)) ∈
          (F '' (handleToEuc4 '' {p : StandardHandle | ∀ m, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖})) ∩
            ((S1.t l).torusMap j' '' modelPuncturedTorus4D) :=
        ⟨⟨_, by rw [← hKret_eq]; exact hzK, rfl⟩, hj'm⟩
      rw [(S1.t l).hbase_inter_torus j'] at hmem_inter
      rcases hmem_inter with ⟨_, ⟨p, hpj', rfl⟩, hEq⟩
      have hz2 : handleToEuc4 p ∈ K_ret := by
        rw [hKret_eq]; refine ⟨p, fun m => ?_, rfl⟩
        by_cases hmj' : m = j'
        · subst hmj'; exact hpj'.ge
        · have hgap := (S1.C l).size_gap (S1.δ l) hmj'
          have htri : ‖(S1.C l).u m - (S1.C l).u j'‖ - ‖(p.1 : Euc 2) - (S1.C l).u j'‖ ≤
              ‖((S1.C l).u m - (S1.C l).u j') - ((p.1 : Euc 2) - (S1.C l).u j')‖ := norm_sub_norm_le _ _
          rw [show ((S1.C l).u m - (S1.C l).u j') - ((p.1 : Euc 2) - (S1.C l).u j') = (S1.C l).u m - (p.1 : Euc 2) by abel,
            norm_sub_rev ((S1.C l).u m) p.1, hpj'] at htri
          linarith
      have huEq : (p.1 : Euc 2) = u_s := by
        have := congrArg (fun z => (euc4ToEuc2Prod z).1) (hKret_inj hz2 hzK hEq)
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      change ‖(p.1 : Euc 2) - (S1.C l).u j'‖ = (S1.δ l).1 j' at hpj'
      rw [huEq] at hpj'
      linarith [(hseam_in_Aret α_s).2.2 j' hj'ne]
  obtain ⟨ε_sm, hεsm0, hSeam_H⟩ :=
    bdyV2_seam_normal_homotopy_clear hOK.1 ((S1.t l).htor_open j) hOK.2.1 ((S1.t l).htor_cd j)
      hOK.2.2.1 ((S1.t l).htor_bij j) hAret_cpt hKret_sub hKret_inj
      ((S1.t l).htor_dom j) ((S1.t l).htor_inj j) hγ1 (hseam_in_Aret α_s).1
      (fun v => by have h := (hglue_all α_s v).2; rw [hsp_s] at h; exact h)
      (hK_cl.union hKother_cl) hU_open hSeam_ok_ext
  -- (4) Global punctured-torus normal collar avoiding `F '' K_ret ∪ G '' modelPuncturedTorus4D`:
  have hbase_inter_sub :
      (F '' (euc2ProdToEuc4 '' (A_ret ×ˢ ClosedD2))) ∩ (G '' modelPuncturedTorus4D) ⊆
        F '' (euc2ProdToEuc4 '' ({u ∈ A_ret | ‖u - u_c‖ = δ_c} ×ˢ ClosedD2)) := by
    rintro y ⟨hyF, hyG⟩
    have hyF' : y ∈ F '' (handleToEuc4 '' {p : StandardHandle | ∀ m, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖}) := by
      change y ∈ F '' K_ret at hyF; rwa [hKret_eq] at hyF
    have hmem : y ∈ (F '' (handleToEuc4 '' {p : StandardHandle | ∀ m, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖})) ∩
        (G '' modelPuncturedTorus4D) := ⟨hyF', hyG⟩
    rw [(S1.t l).hbase_inter_torus j] at hmem
    rcases hmem with ⟨_, ⟨p, hpj, rfl⟩, rfl⟩
    refine ⟨euc2ProdToEuc4 (p.1.1, p.2.1), ⟨(p.1.1, p.2.1), ⟨⟨⟨mem_closedBall_zero_iff.mp p.1.2, fun m => ?_⟩, hpj⟩, p.2.2⟩, rfl⟩, rfl⟩
    by_cases hmj : m = j
    · subst hmj; exact hpj.ge
    · have hgap := (S1.C l).size_gap (S1.δ l) hmj
      have htri : ‖(S1.C l).u m - (S1.C l).u j‖ - ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤
          ‖((S1.C l).u m - (S1.C l).u j) - ((p.1 : Euc 2) - (S1.C l).u j)‖ := norm_sub_norm_le _ _
      rw [show ((S1.C l).u m - (S1.C l).u j) - ((p.1 : Euc 2) - (S1.C l).u j) = (S1.C l).u m - (p.1 : Euc 2) by abel,
        norm_sub_rev ((S1.C l).u m) p.1, hpj] at htri
      linarith
  have hstrip_rad_all : ∀ z : BoundaryS1, ∃ t_m > 0, ∀ t : ℝ, 0 < t → t ≤ t_m →
      u_c + (δ_c + t) • z.1 ∈ A_ret := fun z => by
    obtain ⟨r_loc, hrl0, hrl⟩ := hAret_local z
    refine ⟨r_loc / 2, half_pos hrl0, fun t ht0 htle => hrl _ ?_ ?_⟩
    · rw [dist_eq_norm, show u_c + (δ_c + t) • z.1 - (u_c + δ_c • z.1) = t • z.1 by module,
        norm_smul, Real.norm_of_nonneg ht0.le, norm_eq_one_of_boundaryS1 z, mul_one]
      linarith
    · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 z, mul_one]
      linarith
  obtain ⟨ε_nb, hεnb0, hCol_base⟩ :=
    s32c_torus_normal_shell_avoids_base hOK.1 ((S1.t l).htor_open j) hOK.2.1 ((S1.t l).htor_cd j)
      hOK.2.2.1 ((S1.t l).htor_bij j) hAret_cpt hKret_sub hKret_inj
      ((S1.t l).htor_dom j) ((S1.t l).htor_inj j) ((S1.t l).seamParam j)
      hδc0 (fun u hu => hu.2 j) (fun z => (hseam_in_Aret z).1)
      (fun z v hv => (hglue_all z ⟨v, mem_closedBall_zero_iff.mpr hv⟩).2)
      hbase_inter_sub hstrip_rad_all
  obtain ⟨r_Ginj, hrGinj0, _, hrGinj⟩ :=
    r2b_injOn_open_nhds_of_compact ((S1.t l).htor_open j) s32c_isCompact_modelPuncturedTorus4D
      ((S1.t l).htor_dom j) ((S1.t l).htor_cd j) ((S1.t l).htor_bij j) ((S1.t l).htor_inj j)
  let ε_col : ℝ := min ε_nb (min (r_Ginj / 2) (1 / 2))
  have hεcol0 : 0 < ε_col := lt_min hεnb0 (lt_min (half_pos hrGinj0) (by norm_num))
  have hCol_G : ∀ s : ℝ, 0 < s → s ≤ ε_col →
      ∀ (θ φ : BoundaryS1), (θ, φ) ∈ torusPunctured2D → ∀ w : BoundaryS1,
        torusThickMap θ.1 φ.1 ((1 + s) • w.1) ∈ UG ∧
        G (torusThickMap θ.1 φ.1 ((1 + s) • w.1)) ∉ F '' K_ret ∪ G '' modelPuncturedTorus4D := by
    intro s hs0 hsle θ φ hq w
    have hcb := hCol_base (θ, φ) hq w s hs0 (hsle.trans (min_le_left _ _))
    refine ⟨hcb.1, ?_⟩
    rintro (hF | ⟨zm, hzm, hEq⟩)
    · exact hcb.2 hF
    · have hmem_th : torusThickMap θ.1 φ.1 ((1 + s) • w.1) ∈ Metric.thickening r_Ginj modelPuncturedTorus4D := by
        refine Metric.mem_thickening_iff.mpr ⟨torusThickMap θ.1 φ.1 w.1,
          ⟨((θ, φ), boundaryS1ToD2 w), ⟨hq, trivial⟩, rfl⟩, ?_⟩
        rw [dist_eq_norm]
        have hθ1 := EuclideanSpace.norm_sq_eq θ.1
        have hφ1 := EuclideanSpace.norm_sq_eq φ.1
        have hw1 := EuclideanSpace.norm_sq_eq w.1
        rw [norm_eq_one_of_boundaryS1 θ, one_pow, Fin.sum_univ_two] at hθ1
        rw [norm_eq_one_of_boundaryS1 φ, one_pow, Fin.sum_univ_two] at hφ1
        rw [norm_eq_one_of_boundaryS1 w, one_pow, Fin.sum_univ_two] at hw1
        have hsq : ‖torusThickMap θ.1 φ.1 ((1 + s) • w.1) - torusThickMap θ.1 φ.1 w.1‖ ^ 2 = ((1 / 4 : ℝ) * s) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp [torusThickMap, euc2ProdToEuc4, Real.norm_eq_abs] at hθ1 hφ1 hw1 ⊢
          linear_combination -(s ^ 2 * w.1.ofLp 0 ^ 2 / 16) * hθ1 - (s ^ 2 * w.1.ofLp 1 ^ 2 / 16) * hφ1 - (s ^ 2 / 16) * hw1
        have hsr : s ≤ r_Ginj / 2 := hsle.trans ((min_le_right _ _).trans (min_le_left _ _))
        nlinarith [norm_nonneg (torusThickMap θ.1 φ.1 ((1 + s) • w.1) - torusThickMap θ.1 φ.1 w.1)]
      have hzeq := hrGinj hmem_th (Metric.self_subset_thickening hrGinj0 _ hzm) hEq.symm
      rcases hzm with ⟨⟨⟨θm, φm⟩, vm⟩, _, rfl⟩
      have hs_half : s ≤ 1 / 2 := hsle.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hw_norm : ‖(1 + s) • w.1‖ = 1 + s := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w, mul_one]
      have hwa0 : -4 < ((1 + s) • w.1) 0 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 + s) • w.1) (0 : Fin 2)).trans hw_norm.le; linarith [(abs_le.mp this).1]
      have hwa1 : -4 < ((1 + s) • w.1) 1 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 + s) • w.1) (1 : Fin 2)).trans hw_norm.le; linarith [(abs_le.mp this).1]
      have hvm0 : -4 < vm.1 0 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vm.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp vm.2); linarith [(abs_le.mp this).1]
      have hvm1 : -4 < vm.1 1 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vm.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp vm.2); linarith [(abs_le.mp this).1]
      have hv_eq := congrArg r2bTorusUnpackV hzeq
      rw [(r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) hwa0 hwa1).2.1,
        (r2bTorusUnpack_torusThickMap (θ := θm) (φ := φm) hvm0 hvm1).2.1] at hv_eq
      have hnv := congrArg norm hv_eq
      rw [hw_norm] at hnv
      linarith [mem_closedBall_zero_iff.mp vm.2]
  -- (5) Compact clearance on the radial strip `[0, t₀]` (against `K_avoid ∪ K_other` & `V_F`, inside `U_shell`)
  --     AND on the torus path `γ` (against `K_avoid ∪ K_other`, inside `U_shell`):
  let K_strip_0 : Set Euc4 := (fun p : unitInterval × BoundaryS1 =>
    euc2ProdToEuc4 (u_s + ((p.1 : ℝ) * t₀) • e_rad, p.2.1)) '' Set.univ
  have hKstrip_cpt : IsCompact K_strip_0 := isCompact_univ.image
    (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_const.add (((continuous_subtype_val.comp continuous_fst).mul continuous_const).smul continuous_const)).prodMk
        (continuous_subtype_val.comp continuous_snd)))
  let W_strip : Set Euc4 := Metric.thickening r_F K_ret ∩ F ⁻¹' (U_shell ∩ (K_avoid ∪ K_other)ᶜ)
  have hWstrip_open : IsOpen W_strip :=
    (hOK.2.1.continuousOn.mono hrF_sub).isOpen_inter_preimage Metric.isOpen_thickening
      (hU_open.inter (hK_cl.union hKother_cl).isOpen_compl)
  have hKstrip_sub : K_strip_0 ⊆ W_strip := by
    rintro _ ⟨⟨s, w⟩, _, rfl⟩
    have hst0 : 0 ≤ (s : ℝ) * t₀ := mul_nonneg s.2.1 ht00.le
    have hst_le : (s : ℝ) * t₀ ≤ t_max := (mul_le_of_le_one_left ht00.le s.2.2).trans ht0_le
    have hri := hray_in ((s : ℝ) * t₀) hst0 hst_le
    have hzK : euc2ProdToEuc4 (u_s + ((s : ℝ) * t₀) • e_rad, w.1) ∈ K_ret :=
      ⟨(_, w.1), ⟨hri.2.1, sphere_subset_closedBall w.2⟩, rfl⟩
    refine ⟨Metric.self_subset_thickening hrF0 K_ret hzK,
      hRet_shell (by rw [hRet_eq]; exact ⟨_, hzK, rfl⟩), ?_⟩
    rintro (hK | hKo)
    · exact Set.disjoint_left.mp hRet_avoid (by rw [hRet_eq]; exact ⟨_, hzK, rfl⟩) hK
    · rcases Set.mem_iUnion.mp hKo with ⟨j', hj'⟩; rcases Set.mem_iUnion.mp hj' with ⟨hj'ne, hj'm⟩
      have hmem_inter : F (euc2ProdToEuc4 (u_s + ((s : ℝ) * t₀) • e_rad, w.1)) ∈
          (F '' (handleToEuc4 '' {p : StandardHandle | ∀ m, (S1.δ l).1 m ≤ ‖(p.1 : Euc 2) - (S1.C l).u m‖})) ∩
            ((S1.t l).torusMap j' '' modelPuncturedTorus4D) :=
        ⟨⟨_, by rw [← hKret_eq]; exact hzK, rfl⟩, hj'm⟩
      rw [(S1.t l).hbase_inter_torus j'] at hmem_inter
      rcases hmem_inter with ⟨_, ⟨p, hpj', rfl⟩, hEq⟩
      have hz2 : handleToEuc4 p ∈ K_ret := by
        rw [hKret_eq]; refine ⟨p, fun m => ?_, rfl⟩
        by_cases hmj' : m = j'
        · subst hmj'; exact hpj'.ge
        · have hgap := (S1.C l).size_gap (S1.δ l) hmj'
          have htri : ‖(S1.C l).u m - (S1.C l).u j'‖ - ‖(p.1 : Euc 2) - (S1.C l).u j'‖ ≤
              ‖((S1.C l).u m - (S1.C l).u j') - ((p.1 : Euc 2) - (S1.C l).u j')‖ := norm_sub_norm_le _ _
          rw [show ((S1.C l).u m - (S1.C l).u j') - ((p.1 : Euc 2) - (S1.C l).u j') = (S1.C l).u m - (p.1 : Euc 2) by abel,
            norm_sub_rev ((S1.C l).u m) p.1, hpj'] at htri
          linarith
      have huEq : (p.1 : Euc 2) = u_s + ((s : ℝ) * t₀) • e_rad := by
        have := congrArg (fun z => (euc4ToEuc2Prod z).1) (hKret_inj hz2 hzK hEq)
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      change ‖(p.1 : Euc 2) - (S1.C l).u j'‖ = (S1.δ l).1 j' at hpj'
      rw [huEq] at hpj'; linarith [hri.1.2 j' hj'ne]
  obtain ⟨r_st, hrst0, hrst_sub⟩ := hKstrip_cpt.exists_thickening_subset_open hWstrip_open hKstrip_sub
  let K_γ_0 : Set Euc4 := (fun p : unitInterval × BoundaryS1 =>
    torusThickMap (γ p.1).1.1 (γ p.1).2.1 p.2.1) '' Set.univ
  have hKγ_cpt : IsCompact K_γ_0 := isCompact_univ.image
    (s32c_torusThickMap_continuous.comp
      ((((continuous_subtype_val.comp (continuous_fst.comp (γ.continuous.comp continuous_fst))).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp (γ.continuous.comp continuous_fst)))).prodMk
          (continuous_subtype_val.comp continuous_snd))))
  let W_γ : Set Euc4 := UG ∩ G ⁻¹' (U_shell ∩ (K_avoid ∪ K_other)ᶜ)
  have hWγ_open : IsOpen W_γ :=
    ((S1.t l).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t l).htor_open j)
      (hU_open.inter (hK_cl.union hKother_cl).isOpen_compl)
  have hKγ_sub : K_γ_0 ⊆ W_γ := by
    rintro _ ⟨⟨s, w⟩, _, rfl⟩
    refine ⟨(S1.t l).htor_dom j ⟨(γ s, boundaryS1ToD2 w), ⟨hγ_mem s, trivial⟩, rfl⟩,
      (hγ_ok s w).2, ?_⟩
    rintro (hK | hKo)
    · exact (hγ_ok s w).1 hK
    · rcases Set.mem_iUnion.mp hKo with ⟨j', hj'⟩; rcases Set.mem_iUnion.mp hj' with ⟨hj'ne, hj'm⟩
      exact Set.disjoint_left.mp ((S1.t l).htor_pw hj'ne.symm)
        ⟨_, ⟨(γ s, boundaryS1ToD2 w), ⟨hγ_mem s, trivial⟩, rfl⟩, rfl⟩ hj'm
  obtain ⟨r_γ, hrγ0, hrγ_sub⟩ := hKγ_cpt.exists_thickening_subset_open hWγ_open hKγ_sub
  -- Assemble the final `ε₀ > 0` and glue `H_path` + `H_seam` + `H_strip` + `D_u1`!
  let ε₀ : ℝ := min (min (min ε_st ε_u1) (min ε_sm ε_col)) (min (r_st / 2) (r_γ / 2))
  have hε0_pos : 0 < ε₀ :=
    lt_min (lt_min (lt_min hεst0 hεu10) (lt_min hεsm0 hεcol0)) (lt_min (by positivity) (by positivity))
  refine ⟨ε₀, hε0_pos, fun ε hε0 hε_le => ?_⟩
  have hε_st : ε ≤ ε_st := hε_le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hε_u1 : ε ≤ ε_u1 := hε_le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hε_sm : ε ≤ ε_sm := hε_le.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hε_col : ε ≤ ε_col := hε_le.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hε_rst : ε ≤ r_st / 2 := hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_rγ : ε ≤ r_γ / 2 := hε_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨D_u1, hDu1_bdry, hDu1_avoid, hDu1_shell⟩ := hCap_u1 ε hε0 hε_u1
  obtain ⟨H_seam, hHsm0, hHsm1, hHsm_avoid, hHsm_shell⟩ := hSeam_H ε hε0 hε_sm
  have hHst_ok : ∀ p : unitInterval × BoundaryS1,
      euc2ProdToEuc4 (u_s + ((p.1 : ℝ) * t₀) • e_rad, (1 + ε) • p.2.1) ∈ W_strip := fun p => by
    refine hrst_sub (Metric.mem_thickening_iff.mpr
      ⟨euc2ProdToEuc4 (u_s + ((p.1 : ℝ) * t₀) • e_rad, p.2.1), ⟨p, trivial, rfl⟩, ?_⟩)
    rw [dist_eq_norm, show euc2ProdToEuc4 (u_s + ((p.1 : ℝ) * t₀) • e_rad, (1 + ε) • p.2.1) -
        euc2ProdToEuc4 (u_s + ((p.1 : ℝ) * t₀) • e_rad, p.2.1) = euc2ProdToEuc4 (0, ε • p.2.1) by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4] <;> ring]
    have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), ε • p.2.1)‖ ^ 2 = ε ^ 2 := by
      have hp1 := EuclideanSpace.norm_sq_eq p.2.1
      rw [norm_eq_one_of_boundaryS1 p.2, one_pow, Fin.sum_univ_two] at hp1
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, mul_pow] at hp1 ⊢
      linear_combination -(ε ^ 2) * hp1
    nlinarith [norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), ε • p.2.1))]
  have hHγ_ok : ∀ p : unitInterval × BoundaryS1,
      torusThickMap (γ p.1).1.1 (γ p.1).2.1 ((1 + ε) • p.2.1) ∈ W_γ := fun p => by
    refine hrγ_sub (Metric.mem_thickening_iff.mpr
      ⟨torusThickMap (γ p.1).1.1 (γ p.1).2.1 p.2.1, ⟨p, trivial, rfl⟩, ?_⟩)
    rw [dist_eq_norm]
    have hsq : ‖torusThickMap (γ p.1).1.1 (γ p.1).2.1 ((1 + ε) • p.2.1) -
        torusThickMap (γ p.1).1.1 (γ p.1).2.1 p.2.1‖ ^ 2 = ((1 / 4 : ℝ) * ε) ^ 2 := by
      have hθ1 := EuclideanSpace.norm_sq_eq (γ p.1).1.1
      have hφ1 := EuclideanSpace.norm_sq_eq (γ p.1).2.1
      have hw1 := EuclideanSpace.norm_sq_eq p.2.1
      rw [norm_eq_one_of_boundaryS1 (γ p.1).1, one_pow, Fin.sum_univ_two] at hθ1
      rw [norm_eq_one_of_boundaryS1 (γ p.1).2, one_pow, Fin.sum_univ_two] at hφ1
      rw [norm_eq_one_of_boundaryS1 p.2, one_pow, Fin.sum_univ_two] at hw1
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [torusThickMap, euc2ProdToEuc4, Real.norm_eq_abs] at hθ1 hφ1 hw1 ⊢
      linear_combination -(ε ^ 2 * p.2.1.ofLp 0 ^ 2 / 16) * hθ1 - (ε ^ 2 * p.2.1.ofLp 1 ^ 2 / 16) * hφ1 - (ε ^ 2 / 16) * hw1
    nlinarith [norm_nonneg (torusThickMap (γ p.1).1.1 (γ p.1).2.1 ((1 + ε) • p.2.1) -
      torusThickMap (γ p.1).1.1 (γ p.1).2.1 p.2.1)]
  let H_strip : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => F (euc2ProdToEuc4 (u_s + ((p.1 : ℝ) * t₀) • e_rad, (1 + ε) • p.2.1)),
     (hOK.2.1.continuousOn.mono hrF_sub).comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         ((continuous_const.add (((continuous_subtype_val.comp continuous_fst).mul continuous_const).smul continuous_const)).prodMk
           ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε))))
       fun p => (hHst_ok p).1⟩
  let H_path : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => G (torusThickMap (γ p.1).1.1 (γ p.1).2.1 ((1 + ε) • p.2.1)),
     ((S1.t l).htor_cd j).continuousOn.comp_continuous
       (s32c_torusThickMap_continuous.comp
         ((((continuous_subtype_val.comp (continuous_fst.comp (γ.continuous.comp continuous_fst))).prodMk
           (continuous_subtype_val.comp (continuous_snd.comp (γ.continuous.comp continuous_fst)))).prodMk
             ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε)))))
       fun p => (hHγ_ok p).1⟩
  obtain ⟨H_12, hH12_0, hH12_1, hH12_sub⟩ := r2b_homotopy_trans H_path H_seam (fun w => by
    rw [hHsm0 w]; rfl)
  obtain ⟨H_all, hHall_0, hHall_1, hHall_sub⟩ := r2b_homotopy_trans H_12 H_strip (fun w => by
    rw [hH12_1 w, hHsm1 w]; change F (euc2ProdToEuc4 (u_s, (1 + ε) • w.1)) =
      F (euc2ProdToEuc4 (u_s + ((0 : ℝ) * t₀) • e_rad, (1 + ε) • w.1)); simp)
  let γ_in : C(BoundaryS1, M) :=
    ⟨fun w => G (torusThickMap θ₀.1 φ₀.1 ((1 + ε) • w.1)),
     (H_path.continuous.comp (continuous_const.prodMk continuous_id)).congr fun w => by
       change G (torusThickMap (γ 0).1.1 (γ 0).2.1 ((1 + ε) • w.1)) = _; rw [hγ0]⟩
  obtain ⟨D_tor, hDtor_bdry, hDtor_sub⟩ := swarm_glue_disc_and_boundary_homotopy D_u1 γ_in H_all
    (fun w => by rw [hHall_0 w, hH12_0 w]; change G (torusThickMap (γ 0).1.1 (γ 0).2.1 _) = _; rw [hγ0]; rfl)
    (fun w => by
      rw [hHall_1 w, hDu1_bdry w]
      change F (euc2ProdToEuc4 (u_s + ((1 : ℝ) * t₀) • e_rad, (1 + ε) • w.1)) = _
      rw [one_mul])
  have hAvoid_piece : ∀ y, (∃ p, H_path p = y) ∨ (∃ p, H_seam p = y) ∨ (∃ p, H_strip p = y) →
      y ∉ (K_avoid ∪ (S1.T l).stage.toThickened.thickening) ∧ y ∈ U_shell := by
    rintro y (⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩)
    · refine ⟨?_, (hHγ_ok p).2.1⟩
      rw [S1.stage1_thickening_eq l]
      rintro (hK | hRet | hKt)
      · exact (hHγ_ok p).2.2 (Or.inl hK)
      · exact (hCol_G ε hε0 hε_col (γ p.1).1 (γ p.1).2 (hγ_mem p.1) p.2).2 (Or.inl (hRet_eq ▸ hRet))
      · rcases Set.mem_iUnion.mp hKt with ⟨j', hj'⟩
        by_cases hjj : j' = j
        · subst hjj
          exact (hCol_G ε hε0 hε_col (γ p.1).1 (γ p.1).2 (hγ_mem p.1) p.2).2 (Or.inr hj')
        · exact (hHγ_ok p).2.2 (Or.inr (Set.mem_iUnion.mpr ⟨j', Set.mem_iUnion.mpr ⟨hjj, hj'⟩⟩))
    · refine ⟨?_, hHsm_shell ⟨p, rfl⟩⟩
      rw [S1.stage1_thickening_eq l]
      rintro (hK | hRet | hKt)
      · exact Set.disjoint_left.mp hHsm_avoid ⟨p, rfl⟩ (Or.inl (Or.inl (Or.inl hK)))
      · exact Set.disjoint_left.mp hHsm_avoid ⟨p, rfl⟩ (Or.inl (Or.inr (hRet_eq ▸ hRet)))
      · rcases Set.mem_iUnion.mp hKt with ⟨j', hj'⟩
        by_cases hjj : j' = j
        · subst hjj; exact Set.disjoint_left.mp hHsm_avoid ⟨p, rfl⟩ (Or.inr hj')
        · exact Set.disjoint_left.mp hHsm_avoid ⟨p, rfl⟩
            (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j', Set.mem_iUnion.mpr ⟨hjj, hj'⟩⟩))))
    · refine ⟨?_, (hHst_ok p).2.1⟩
      rw [S1.stage1_thickening_eq l]
      rintro (hK | hRet | hKt)
      · exact (hHst_ok p).2.2 (Or.inl hK)
      · rw [hRet_eq] at hRet; rcases hRet with ⟨z_r, hzr_K, hEq⟩
        have hzeq := hrF_inj (hHst_ok p).1 (Metric.self_subset_thickening hrF0 K_ret hzr_K) hEq.symm
        rcases hzr_K with ⟨⟨u_r, v_r⟩, ⟨_, hvr⟩, rfl⟩
        have hveq : (1 + ε) • p.2.1 = v_r := by
          have := congrArg (fun z => (euc4ToEuc2Prod z).2) hzeq
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
        have := congrArg norm hveq
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 p.2, mul_one] at this
        linarith [mem_closedBall_zero_iff.mp hvr]
      · rcases Set.mem_iUnion.mp hKt with ⟨j', hj'⟩
        by_cases hjj : j' = j
        · subst hjj
          exact (hStrip_G ((p.1 : ℝ) * t₀) (mul_nonneg p.1.2.1 ht00.le)
            (mul_le_of_le_one_left ht00.le p.1.2.2) ε hε0 hε_st p.2).2 hj'
        · exact (hHst_ok p).2.2 (Or.inr (Set.mem_iUnion.mpr ⟨j', Set.mem_iUnion.mpr ⟨hjj, hj'⟩⟩))
  refine ⟨D_tor, hDtor_bdry, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨w, rfl⟩ hbad
    rcases hDtor_sub w with ⟨w', hw'⟩ | ⟨p, hp⟩
    · exact Set.disjoint_left.mp hDu1_avoid ⟨w', hw'⟩ hbad
    · rcases hHall_sub ⟨p, rfl⟩ with ⟨q, hq⟩ | ⟨q, hq⟩
      · rcases hH12_sub ⟨q, rfl⟩ with ⟨q', hq'⟩ | ⟨q', hq'⟩
        · exact (hAvoid_piece _ (Or.inl ⟨q', hq'.trans (hq.trans hp)⟩)).1 hbad
        · exact (hAvoid_piece _ (Or.inr (Or.inl ⟨q', hq'.trans (hq.trans hp)⟩))).1 hbad
      · exact (hAvoid_piece _ (Or.inr (Or.inr ⟨q, hq.trans hp⟩))).1 hbad
  · rintro _ ⟨w, rfl⟩
    rcases hDtor_sub w with ⟨w', hw'⟩ | ⟨p, hp⟩
    · exact hDu1_shell ⟨w', hw'⟩
    · rcases hHall_sub ⟨p, rfl⟩ with ⟨q, hq⟩ | ⟨q, hq⟩
      · rcases hH12_sub ⟨q, rfl⟩ with ⟨q', hq'⟩ | ⟨q', hq'⟩
        · exact (hAvoid_piece _ (Or.inl ⟨q', hq'.trans (hq.trans hp)⟩)).2
        · exact (hAvoid_piece _ (Or.inr (Or.inl ⟨q', hq'.trans (hq.trans hp)⟩))).2
      · exact (hAvoid_piece _ (Or.inr (Or.inr ⟨q, hq.trans hp⟩))).2

/-- **Unconditional Stage-1 Punctured-Torus Meridian Cap (`bdyV2_stage1_torus_meridian_cap_uncond`)**:
Wrapper for ANY `(θ₀, φ₀) ∈ torusPunctured2D` when `K_avoid` avoids the full Stage-1 thickening `(S1.T l).stage.toThickened.thickening`! -/
theorem bdyV2_stage1_torus_meridian_cap_uncond
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (θ₀ φ₀ : BoundaryS1) (hmem : (θ₀, φ₀) ∈ torusPunctured2D)
    {K_avoid U_shell : Set M} (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_avoid)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hS1_avoid : Disjoint (S1.T l).stage.toThickened.thickening K_avoid)
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆ U_shell) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_tor : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) =
            (S1.t l).torusMap j (torusThickMap θ₀.1 φ₀.1 ((1 + ε) • w.1))) ∧
          Disjoint (Set.range D_tor) (K_avoid ∪ (S1.T l).stage.toThickened.thickening) ∧
          Set.range D_tor ⊆ U_shell := by
  obtain ⟨-, -, -, γ, -, -, -, -, -, -, -, -, -, hγ0, hγ1, hγ_mem⟩ :=
    s32c_puncturedTorus_path_to_seam θ₀ φ₀ hmem
  have hRet_sub : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq l]; exact subset_union_left
  refine bdyV2_stage1_torus_meridian_cap_uncond_of_path Qv hLift S1 S2_r1 S' l j θ₀ φ₀ γ hγ0 hγ1 hγ_mem
    hK_cl hU_open hSph_avoid hSph_shell (hS1_avoid.mono_left hRet_sub) (hRet_sub.trans hS1_shell)
    (fun s w => ?_)
  have hpt_S1 : (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 w.1) ∈
      (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq l]
    exact Or.inr (Set.mem_iUnion.mpr ⟨j, ⟨_, ⟨(γ s, boundaryS1ToD2 w), ⟨hγ_mem s, trivial⟩, rfl⟩, rfl⟩⟩)
  exact ⟨Set.disjoint_left.mp hS1_avoid hpt_S1, hS1_shell hpt_S1⟩

end Stage1FullMeridianCaps

#print axioms bdyV2_stage1_torus_meridian_cap_uncond_of_path
#print axioms bdyV2_stage1_torus_meridian_cap_uncond

end Poincare4DModern.Core
