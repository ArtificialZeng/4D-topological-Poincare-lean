-- AUTO-GENERATED W4 V5 PORT from `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_03A_PushedBranchEngine.lean`
-- by AGY #60 (`../tmp/port_torus_v5.py`). Targets `P1AStage4TorusAttachments_v5_canon`.

import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusOblig2B_02_Stage1ExactClearance_V5

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Obligation 2B — Module 03: Repaired, Non-Vacuous Pushed-Down Tubing Engine & Branch Assembler
(`BKKPR15_16Stage4_SwarmTorusOblig2B_03_PushedDownTubingEngine`)

Completely repairs **Obstructions 1, 2, and 3** (proved in Module `01`) with 100% genuine smooth 4D
surgery engines that accurately match BKKPR Proposition 16.2 Step 3:

1. **Obstruction 3 Repair (`swarm_oblig2B_stage2_branch_of_pushedDown_punctured_cap`,
   `SwarmOblig2BPushedCapBranchData`)**:
   Replaces the unpunctured `hC_open_lower` condition of `SwarmTwoRoundCapBranchData.punctured` with
   the **punctured-base** lower clearance
   `Disjoint (C.disc.framing '' {p | p.1 ∈ OpenD2 ∧ ∀ j, δ j ≤ ‖p.1 - u j‖}) S_lower`, permitting
   arbitrary transverse own-Stage-1 push-down hits `C.disc.core (u j) ∈ S_lower`!
2. **Obstruction 1 & 3b Repair (`close3HollowGuideBox`, `SwarmOblig2BPushedPunctureRoute`,
   `swarm_oblig2B_pushed_capBranch_of_routes`)**:
   Replaces the vacuous filled-box `hBox_disj_cap_far` / `hEnv_lower` with the **hollow guide-box
   shell** `close3HollowGuideBox L R_cap ε_cap := {p ∈ close3GuideBox L R_cap ε_cap | (euc4ToEuc2Prod p).1 ≠ 0}`,
   leveraging `Close3GluedNeckTorus.himage_cases`'s `y_min ≤ ‖(euc4ToEuc2Prod pE).1‖` (`0 < y_min`)
   so the centerline `x = 0` (including `E(0) = C.disc.core u_s`) is excluded from the tube wall!
3. **Obstruction 2 Repair (`SwarmOblig2BBranchResolution`, `swarm_oblig2B_stage2_of_pushedDown_branches`,
   `SwarmOblig2BPushedRoutedSpec`, `swarm_oblig2B_branchResolution_of_pushedRoutes`)**:
   Replaces `parOpenCaps_disj_parBodies` (which omitted `x ≠ y` and killed `.embedded`!) with
   `parOpenCaps_disj_otherParBodies` strictly for **distinct** branches `x ≠ y`, discharging the
   diagonal `x = y` automatically from `SmoothModelGrope4D.child_openCaps_disj_body` (`hOpenAvoidSelf`)!
   Both `.embedded` and `.punctured` branches are now 100% live, inhabitable, and freely mixable!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section PushedDownTubingEngine

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma oblig2B_torusBasisAMap_mem (p : attachingRegion) :
    torusBasisAMap p ∈ modelPuncturedTorus4D := by
  have hrot_anti_dist : ∀ x : ℝ, |x| ≤ 1 →
      (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * x) torusAntiE0 - torusBaseE0‖ ^ 2 := fun x hx => by
    rw [euc2_norm_sq_expand]
    simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero, add_zero]
    have hcs := Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * x)
    have hcos : 0 < Real.cos ((1 / 8 : ℝ) * x) := by
      apply Real.cos_pos_of_mem_Ioo
      have ha : |(1 / 8 : ℝ) * x| ≤ 1 / 8 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
      have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
      constructor <;> linarith [abs_le.mp ha]
    nlinarith
  refine ⟨((⟨p.1.1.1, p.2⟩, ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩),
    ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0, by
      rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩), ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ _ + _
  have hx0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  linarith [hrot_anti_dist ((p.1.2 : Euc 2) 0) hx0, sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]

private lemma oblig2B_torusBasisBMap_mem (p : attachingRegion) :
    torusBasisBMap p ∈ modelPuncturedTorus4D := by
  have hrot_anti_dist : ∀ x : ℝ, |x| ≤ 1 →
      (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * x) torusAntiE0 - torusBaseE0‖ ^ 2 := fun x hx => by
    rw [euc2_norm_sq_expand]
    simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero, add_zero]
    have hcs := Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * x)
    have hcos : 0 < Real.cos ((1 / 8 : ℝ) * x) := by
      apply Real.cos_pos_of_mem_Ioo
      have ha : |(1 / 8 : ℝ) * x| ≤ 1 / 8 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
      have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
      constructor <;> linarith [abs_le.mp ha]
    nlinarith
  refine ⟨((⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩, ⟨p.1.1.1, p.2⟩),
    ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0, by
      rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusAntiE0]⟩), ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ _ + _
  have hx0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  linarith [hrot_anti_dist ((p.1.2 : Euc 2) 0) hx0, sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]

/-! ### Section 1: Obstruction 3 Repair — Pushed-Down Punctured Stage-2 Branch Engine -/

omit [SecondCountableTopology M] in
/-- **Repaired Pushed-Down Multi-Puncture Stage-2 Branch Engine
(`swarm_oblig2B_stage2_branch_of_pushedDown_punctured_cap`)**:
Repairs Obstruction 3 in `swarm_guide_stage2_branch_of_punctured_cap`: replaces unpunctured
`hC_open_lower` with **punctured-base** lower clearance `hC_punc_lower`, permitting arbitrary
own-Stage-1 push-down intersections `C.disc.core (u j) ∈ S_lower` inside the removed puncture balls! -/
theorem swarm_oblig2B_stage2_branch_of_pushedDown_punctured_cap
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b)
    {g : ℕ} (hg : 1 ≤ g)
    (u : Fin g → Euc2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j) (hu_in : ∀ j, ‖u j‖ + δ j < 1)
    (hu_disj : Pairwise fun j₁ j₂ => δ j₁ + δ j₂ < ‖u j₁ - u j₂‖)
    (hC_inj : Set.InjOn C.disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖}))
    (torusMap : Fin g → Euc4 → M) (torusOpenDom : Fin g → Set Euc4)
    (htor_open : ∀ j, IsOpen (torusOpenDom j))
    (htor_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap j) (torusOpenDom j))
    (htor_bij : ∀ j, ∀ x ∈ torusOpenDom j,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap j x) ∘ torusMap j) x))
    (htor_dom : ∀ j, modelPuncturedTorus4D ⊆ torusOpenDom j)
    (htor_inj : ∀ j, Set.InjOn (torusMap j) modelPuncturedTorus4D)
    (htor_pw : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint (torusMap j₁ '' modelPuncturedTorus4D) (torusMap j₂ '' modelPuncturedTorus4D))
    (htor_K : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) K_obs)
    (seamParam : Fin g → (BoundaryS1 ≃ₜ torusPuncturedBdry))
    (hseam_glue : ∀ (j : Fin g) (p : attachingRegion),
      C.disc.extMap (handleToEuc4 (⟨u j + δ j • (p.1.1 : Euc2), by
        rw [mem_closedBall_zero_iff]
        calc ‖u j + δ j • (p.1.1 : Euc2)‖ ≤ ‖u j‖ + ‖δ j • (p.1.1 : Euc2)‖ := norm_add_le _ _
          _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_of_nonneg (hδ0 j).le,
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := (hu_in j).le⟩, p.1.2)) =
      torusMap j (torusThickMap
        (seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
        (seamParam j ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1))
    (hbase_inter_torus : ∀ j : Fin g,
      (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc2) - u l‖})) ∩
        (torusMap j '' modelPuncturedTorus4D) =
      C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - u j‖ = δ j}))
    (hseam_open : ∀ (j : Fin g) (p : StandardHandle),
      ‖(p.1 : Euc2) - u j‖ = δ j → (p.2 : Euc2) ∈ OpenD2 →
      ∃ W : Set M, IsOpen W ∧ C.disc.extMap (handleToEuc4 p) ∈ W ∧
        W ⊆ C.disc.extMap '' (handleToEuc4 '' (handleInterior ∩
              {q : StandardHandle | ∀ l : Fin g, δ l < ‖(q.1 : Euc2) - u l‖})) ∪
            (torusMap j '' modelPuncturedTorus4DInt) ∪
            C.disc.extMap '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc2) - u j‖ = δ j} ∩
              {q : StandardHandle | (q.2 : Euc2) ∈ OpenD2})))
    (bA bB : Fin g → FramedDiskBoundary M K_obs)
    (hbA_eq : ∀ j (p : attachingRegion), (bA j).map p = torusMap j (torusBasisAMap p))
    (hbB_eq : ∀ j (p : attachingRegion), (bB j).map p = torusMap j (torusBasisBMap p))
    (CA : ∀ j, SmoothCap4D (bA j)) (CB : ∀ j, SmoothCap4D (bB j))
    (hCA_disj : ∀ j, Disjoint ((CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc2) - u l‖}) ∪
        ⋃ l : Fin g, torusMap l '' modelPuncturedTorus4D))
    (hCB_disj : ∀ j, Disjoint ((CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc2) - u l‖}) ∪
        ⋃ l : Fin g, torusMap l '' modelPuncturedTorus4D))
    (hCA_fin : ∀ j, (CA j).disc.doublePoints.Finite)
    (hCB_fin : ∀ j, (CB j).disc.doublePoints.Finite)
    {S_lower : Set M} (hb_sub : Set.range b.map ⊆ S_lower)
    -- Repaired punctured-base lower clearance: only the RETAINED punctured open disc must avoid `S_lower`!
    (hC_punc_lower : Disjoint
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2 ∧ ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖})
      S_lower)
    (htor_lower : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) S_lower) :
    ∃ G : SmoothModelGrope4D b 1,
      G.bodyCarrier =
        C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖} ∪
        ⋃ j : Fin g, torusMap j '' modelPuncturedTorus4D ∧
      G.bodyCarrier ∩ S_lower = Set.range b.map ∧
      G.openCapsCarrier =
        (⋃ j : Fin g, (CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
        (⋃ j : Fin g, (CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      (∀ l, (G.childA l).disc.doublePoints.Finite) ∧
      (∀ l, (G.childB l).disc.doublePoints.Finite) := by
  classical
  obtain ⟨U_bij, hUbij_open, hUbij_sub, hUbij⟩ := C.exists_open_bij_nhds
  have hDom : handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖} ⊆ U_bij := by
    rintro _ ⟨p, _, rfl⟩; exact hUbij_sub ⟨p, trivial, rfl⟩
  have hBaseEq :
      C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖}) =
        C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖} := by
    ext y; constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, (C.disc.extMap_eq p).symm⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, C.disc.extMap_eq p⟩
  have hC_K : Disjoint
      (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖})) K_obs := by
    rw [hBaseEq]; exact C.disc.disjoint_K.mono_left (Set.image_subset_range _ _)
  have hC_b : ∀ p : attachingRegion, C.disc.extMap (handleToEuc4 p.1) = b.map p := fun p =>
    (C.disc.extMap_eq p.1).trans (C.disc.agrees_boundary p)
  let S_sub := SmoothModelSurfaceStage4D.ofMultiPuncturedBase hg u δ hδ0 hu_in hu_disj
    C.disc.extMap U_bij hUbij_open C.disc.contMDiff_extMap.contMDiffOn hUbij hDom hC_inj hC_K hC_b
    torusMap torusOpenDom htor_open htor_cd htor_bij htor_dom htor_inj htor_pw htor_K
    seamParam hseam_glue hbase_inter_torus hseam_open
  let S : SmoothModelSurfaceStage4D b := S_sub.val
  obtain ⟨hG_eq, hThick_eq, hBasisA_eq, hBasisB_eq⟩ := S_sub.property
  have hCastA (j : Fin S.toThickened.genus) : bA (j.cast hG_eq) = S.toThickened.basisA j := by
    apply framedDiskBoundary_ext_map; funext p
    have h1 := hbA_eq (j.cast hG_eq) p
    have h2 := hBasisA_eq (j.cast hG_eq) p
    have hcast : (j.cast hG_eq).cast hG_eq.symm = j := Fin.ext rfl
    rw [hcast] at h2; exact h1.trans h2.symm
  have hCastB (j : Fin S.toThickened.genus) : bB (j.cast hG_eq) = S.toThickened.basisB j := by
    apply framedDiskBoundary_ext_map; funext p
    have h1 := hbB_eq (j.cast hG_eq) p
    have h2 := hBasisB_eq (j.cast hG_eq) p
    have hcast : (j.cast hG_eq).cast hG_eq.symm = j := Fin.ext rfl
    rw [hcast] at h2; exact h1.trans h2.symm
  let CA' (j : Fin S.toThickened.genus) : SmoothCap4D (S.toThickened.basisA j) :=
    swarmGuideCapCastBoundary (hCastA j) (CA (j.cast hG_eq))
  let CB' (j : Fin S.toThickened.genus) : SmoothCap4D (S.toThickened.basisB j) :=
    swarmGuideCapCastBoundary (hCastB j) (CB (j.cast hG_eq))
  have hCA'_disj (j : Fin S.toThickened.genus) :
      Disjoint ((CA' j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S.toThickened.thickening := by
    rw [hThick_eq, swarmGuideCapCastBoundary_framing]; exact hCA_disj (j.cast hG_eq)
  have hCB'_disj (j : Fin S.toThickened.genus) :
      Disjoint ((CB' j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S.toThickened.thickening := by
    rw [hThick_eq, swarmGuideCapCastBoundary_framing]; exact hCB_disj (j.cast hG_eq)
  let G : SmoothModelGrope4D b 1 := smoothModelGropeOne_of_basis_caps S CA' CB' hCA'_disj hCB'_disj
  have hBodyEq : G.bodyCarrier =
      C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖} ∪
      ⋃ j : Fin g, torusMap j '' modelPuncturedTorus4D := by
    rw [swarmGuide_height1_bodyCarrier_eq]; change S.toThickened.thickening = _; rw [hThick_eq, hBaseEq]
  refine ⟨G, hBodyEq, ?_, ?_,
    fun l => by simpa only [G, smoothModelGropeOne_of_basis_caps, CA', swarmGuideCapCastBoundary_doublePoints]
      using hCA_fin (l.cast hG_eq),
    fun l => by simpa only [G, smoothModelGropeOne_of_basis_caps, CB', swarmGuideCapCastBoundary_doublePoints]
      using hCB_fin (l.cast hG_eq)⟩
  · refine subset_antisymm ?_ ?_
    · rintro y ⟨hyB, hyS⟩
      rw [hBodyEq] at hyB
      rcases hyB with ⟨p, hp_punc, rfl⟩ | hyTor
      · by_cases hp : (p.1 : Euc2) ∈ OpenD2
        · exact (Set.disjoint_left.mp hC_punc_lower ⟨p, ⟨hp, hp_punc⟩, rfl⟩ hyS).elim
        · have hpn : ‖(p.1 : Euc2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
              (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
          let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hpn⟩
          exact ⟨q, (C.disc.agrees_boundary q).symm⟩
      · rcases mem_iUnion.mp hyTor with ⟨j, hj⟩
        exact (Set.disjoint_left.mp (htor_lower j) hj hyS).elim
    · intro y hy
      exact ⟨(G.stage.toThickened.bdry_subset.trans (subset_union_left.trans subset_union_left)) hy, hb_sub hy⟩
  · change (⋃ j : Fin S.toThickened.genus,
        (CA' j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
      (⋃ j : Fin S.toThickened.genus,
        (CB' j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) = _
    congr 1
    · ext y; simp only [mem_iUnion, CA', swarmGuideCapCastBoundary_framing]
      constructor
      · rintro ⟨j, hj⟩; exact ⟨j.cast hG_eq, hj⟩
      · rintro ⟨j, hj⟩
        refine ⟨j.cast hG_eq.symm, ?_⟩
        have hcast : (j.cast hG_eq.symm).cast hG_eq = j := Fin.ext rfl
        rwa [hcast]
    · ext y; simp only [mem_iUnion, CB', swarmGuideCapCastBoundary_framing]
      constructor
      · rintro ⟨j, hj⟩; exact ⟨j.cast hG_eq, hj⟩
      · rintro ⟨j, hj⟩
        refine ⟨j.cast hG_eq.symm, ?_⟩
        have hcast : (j.cast hG_eq.symm).cast hG_eq = j := Fin.ext rfl
        rwa [hcast]

/-! ### Section 2: Repaired Per-Branch Data (`SwarmOblig2BPushedCapBranchData`) -/

/-- Repaired per-branch Stage-2 data supporting BOTH `.embedded` AND own-Stage-1 pushed-down
`.punctured` caps (via punctured-base `hC_punc_lower`)! -/
inductive SwarmOblig2BPushedCapBranchData {K_obs : Set M}
    (b : FramedDiskBoundary M K_obs) (S_lower : Set M) where
  | embedded
      (C : SmoothCap4D b)
      (hInj : Function.Injective C.disc.framing)
      (hOpen_lower : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) S_lower)
  | punctured
      (C : SmoothCap4D b) (g : ℕ) (hg : 1 ≤ g)
      (u : Fin g → Euc2) (δ : Fin g → ℝ)
      (hδ0 : ∀ j, 0 < δ j) (hu_in : ∀ j, ‖u j‖ + δ j < 1)
      (hu_disj : Pairwise fun j₁ j₂ => δ j₁ + δ j₂ < ‖u j₁ - u j₂‖)
      (hC_inj : Set.InjOn C.disc.extMap
        (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖}))
      (torusMap : Fin g → Euc4 → M) (torusOpenDom : Fin g → Set Euc4)
      (htor_open : ∀ j, IsOpen (torusOpenDom j))
      (htor_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap j) (torusOpenDom j))
      (htor_bij : ∀ j, ∀ x ∈ torusOpenDom j,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap j x) ∘ torusMap j) x))
      (htor_dom : ∀ j, modelPuncturedTorus4D ⊆ torusOpenDom j)
      (htor_inj : ∀ j, Set.InjOn (torusMap j) modelPuncturedTorus4D)
      (htor_pw : Pairwise fun j₁ j₂ : Fin g =>
        Disjoint (torusMap j₁ '' modelPuncturedTorus4D) (torusMap j₂ '' modelPuncturedTorus4D))
      (htor_K : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) K_obs)
      (seamParam : Fin g → (BoundaryS1 ≃ₜ torusPuncturedBdry))
      (hseam_glue : ∀ (j : Fin g) (p : attachingRegion),
        C.disc.extMap (handleToEuc4 (⟨u j + δ j • (p.1.1 : Euc2), by
          rw [mem_closedBall_zero_iff]
          calc ‖u j + δ j • (p.1.1 : Euc2)‖ ≤ ‖u j‖ + ‖δ j • (p.1.1 : Euc2)‖ := norm_add_le _ _
            _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_of_nonneg (hδ0 j).le,
                mem_sphere_zero_iff_norm.mp p.2, mul_one]
            _ ≤ 1 := (hu_in j).le⟩, p.1.2)) =
        torusMap j (torusThickMap
          (seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
          (seamParam j ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1))
      (hbase_inter_torus : ∀ j : Fin g,
        (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc2) - u l‖})) ∩
          (torusMap j '' modelPuncturedTorus4D) =
        C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - u j‖ = δ j}))
      (hseam_open : ∀ (j : Fin g) (p : StandardHandle),
        ‖(p.1 : Euc2) - u j‖ = δ j → (p.2 : Euc2) ∈ OpenD2 →
        ∃ W : Set M, IsOpen W ∧ C.disc.extMap (handleToEuc4 p) ∈ W ∧
          W ⊆ C.disc.extMap '' (handleToEuc4 '' (handleInterior ∩
                {q : StandardHandle | ∀ l : Fin g, δ l < ‖(q.1 : Euc2) - u l‖})) ∪
              (torusMap j '' modelPuncturedTorus4DInt) ∪
              C.disc.extMap '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc2) - u j‖ = δ j} ∩
                {q : StandardHandle | (q.2 : Euc2) ∈ OpenD2})))
      (bA bB : Fin g → FramedDiskBoundary M K_obs)
      (hbA_eq : ∀ j (p : attachingRegion), (bA j).map p = torusMap j (torusBasisAMap p))
      (hbB_eq : ∀ j (p : attachingRegion), (bB j).map p = torusMap j (torusBasisBMap p))
      (CA : ∀ j, SmoothCap4D (bA j)) (CB : ∀ j, SmoothCap4D (bB j))
      (hCA_disj : ∀ j, Disjoint ((CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc2) - u l‖}) ∪
          ⋃ l : Fin g, torusMap l '' modelPuncturedTorus4D))
      (hCB_disj : ∀ j, Disjoint ((CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, δ l ≤ ‖(p.1 : Euc2) - u l‖}) ∪
          ⋃ l : Fin g, torusMap l '' modelPuncturedTorus4D))
      (hCA_fin : ∀ j, (CA j).disc.doublePoints.Finite)
      (hCB_fin : ∀ j, (CB j).disc.doublePoints.Finite)
      (hC_punc_lower : Disjoint
        (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2 ∧ ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖})
        S_lower)
      (htor_lower : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) S_lower)

namespace SwarmOblig2BPushedCapBranchData

def bodyEnv {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {S_lower : Set M}
    (B : SwarmOblig2BPushedCapBranchData b S_lower) : Set M :=
  match B with
  | .embedded C _ _ => Set.range C.disc.framing
  | .punctured C _ _ u δ _ _ _ _ torusMap .. =>
      C.disc.framing '' {p : StandardHandle | ∀ j, δ j ≤ ‖(p.1 : Euc2) - u j‖} ∪
      ⋃ j, torusMap j '' modelPuncturedTorus4D

def openCapsEnv {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {S_lower : Set M}
    (B : SwarmOblig2BPushedCapBranchData b S_lower) : Set M :=
  match B with
  | .embedded C _ _ => C.disc.framing '' handleInterior
  | .punctured _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CA CB .. =>
      (⋃ j, (CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
      (⋃ j, (CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})

omit [SecondCountableTopology M] in
theorem build {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {S_lower : Set M}
    (B : SwarmOblig2BPushedCapBranchData b S_lower) (hb_sub : Set.range b.map ⊆ S_lower) :
    ∃ G : SmoothModelGrope4D b 1,
      G.bodyCarrier ⊆ B.bodyEnv ∧
      G.openCapsCarrier ⊆ B.openCapsEnv ∧
      G.bodyCarrier ∩ S_lower = Set.range b.map ∧
      (∀ l, (G.childA l).disc.doublePoints.Finite) ∧
      (∀ l, (G.childB l).disc.doublePoints.Finite) := by
  cases B with
  | embedded C hInj hOpen =>
    obtain ⟨G, hCar, hSeam, hOpenSub, hfA, hfB⟩ :=
      swarm_guide_stage2_branch_of_embedded_cap C hInj hb_sub hOpen
    exact ⟨G, subset_union_left.trans hCar, hOpenSub, hSeam, hfA, hfB⟩
  | punctured C g hg u δ hδ0 hu_in hu_disj hC_inj torusMap torusOpenDom htor_open htor_cd
      htor_bij htor_dom htor_inj htor_pw htor_K seamParam hseam_glue hbase_inter hseam_open
      bA bB hbA hbB CA CB hCA hCB hfA hfB hC_punc htor_low =>
    obtain ⟨G, hBody, hSeam, hOpen, hfa, hfb⟩ :=
      swarm_oblig2B_stage2_branch_of_pushedDown_punctured_cap C hg u δ hδ0 hu_in hu_disj hC_inj
        torusMap torusOpenDom htor_open htor_cd htor_bij htor_dom htor_inj htor_pw htor_K
        seamParam hseam_glue hbase_inter hseam_open bA bB hbA hbB CA CB hCA hCB hfA hfB
        hb_sub hC_punc htor_low
    exact ⟨G, hBody.subset, hOpen.subset, hSeam, hfa, hfb⟩

omit [SecondCountableTopology M] in
theorem small_of_pieces {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {S_lower : Set M}
    {η_branch : ControlRadius} (B : SwarmOblig2BPushedCapBranchData b S_lower)
    (hSmall : match B with
      | .embedded C _ _ => HasControlDiameter r η_branch (Set.range C.disc.framing)
      | .punctured C _ _ u δ _ _ _ _ torusMap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CA CB .. =>
          HasControlDiameter r (swarmTwoRoundBranchSubRadius η_branch)
            (C.disc.framing '' {p : StandardHandle | ∀ j, δ j ≤ ‖(p.1 : Euc2) - u j‖}) ∧
          (∀ j, HasControlDiameter r (swarmTwoRoundTopCapRadius η_branch)
            (torusMap j '' modelPuncturedTorus4D)) ∧
          (∀ j, HasControlDiameter r (swarmTwoRoundTopCapRadius η_branch)
            (Set.range (CA j).disc.framing)) ∧
          (∀ j, HasControlDiameter r (swarmTwoRoundTopCapRadius η_branch)
            (Set.range (CB j).disc.framing))) :
    HasControlDiameter r η_branch (B.bodyEnv ∪ B.openCapsEnv) := by
  cases B with
  | embedded C hInj hOpen =>
    exact hSmall.mono (union_subset Subset.rfl (Set.image_subset_range _ _))
  | punctured C g hg u δ hδ0 hu_in hu_disj hC_inj torusMap torusOpenDom htor_open htor_cd
      htor_bij htor_dom htor_inj htor_pw htor_K seamParam hseam_glue hbase_inter hseam_open
      bA bB hbA hbB CA CB hCA hCB hfA hfB hC_punc htor_low =>
    obtain ⟨hBase, hTor, hCA_sm, hCB_sm⟩ := hSmall
    let baseSet : Set M :=
      C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc2) - u j‖}
    let cluster (j : Fin g) : Set M :=
      torusMap j '' modelPuncturedTorus4D ∪
        Set.range (CA j).disc.framing ∪ Set.range (CB j).disc.framing
    have hCluster_small (j : Fin g) :
        HasControlDiameter r (swarmTwoRoundBranchSubRadius η_branch) (cluster j) := by
      let sub : Bool → Set M := fun isB =>
        if isB then Set.range (CB j).disc.framing else Set.range (CA j).disc.framing
      have hSub_sm : ∀ isB : Bool, HasControlDiameter r (swarmTwoRoundTopCapRadius η_branch) (sub isB) := by
        rintro (_ | _); exact hCA_sm j; exact hCB_sm j
      have hSub_meet : ∀ isB : Bool, (torusMap j '' modelPuncturedTorus4D ∩ sub isB).Nonempty := by
        let p₀ : attachingRegion :=
          ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
        rintro (_ | _)
        · refine ⟨(bA j).map p₀, ?_, ⟨p₀.1, (CA j).disc.agrees_boundary p₀⟩⟩
          rw [hbA j p₀]; exact ⟨torusBasisAMap p₀, oblig2B_torusBasisAMap_mem p₀, rfl⟩
        · refine ⟨(bB j).map p₀, ?_, ⟨p₀.1, (CB j).disc.agrees_boundary p₀⟩⟩
          rw [hbB j p₀]; exact ⟨torusBasisBMap p₀, oblig2B_torusBasisBMap_mem p₀, rfl⟩
      refine (hasControlDiameter_star_union (hTor j) hSub_sm hSub_meet).mono ?_
      rintro y ((hyT | hyA) | hyB)
      · exact Or.inl hyT
      · exact Or.inr (mem_iUnion.mpr ⟨false, hyA⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨true, hyB⟩)
    have hCluster_meet (j : Fin g) : (baseSet ∩ cluster j).Nonempty := by
      let p₀ : attachingRegion :=
        ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
      let q : StandardHandle :=
        (⟨u j + δ j • (p₀.1.1 : Euc2), by
          rw [mem_closedBall_zero_iff]
          calc ‖u j + δ j • (p₀.1.1 : Euc2)‖ ≤ ‖u j‖ + ‖δ j • (p₀.1.1 : Euc2)‖ := norm_add_le _ _
            _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_of_nonneg (hδ0 j).le,
                mem_sphere_zero_iff_norm.mp p₀.2, mul_one]
            _ ≤ 1 := (hu_in j).le⟩, p₀.1.2)
      have hq_base : C.disc.extMap (handleToEuc4 q) ∈
          C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - u j‖ = δ j}) := by
        refine ⟨handleToEuc4 q, ⟨q, ?_, rfl⟩, rfl⟩
        change ‖u j + δ j • (p₀.1.1 : Euc2) - u j‖ = δ j
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hδ0 j).le,
          mem_sphere_zero_iff_norm.mp p₀.2, mul_one]
      rw [← hbase_inter j] at hq_base
      refine ⟨C.disc.extMap (handleToEuc4 q), ?_, Or.inl (Or.inl hq_base.2)⟩
      rcases hq_base.1 with ⟨_, ⟨p, hp, rfl⟩, hEq⟩
      exact ⟨p, hp, (C.disc.extMap_eq p).symm.trans hEq⟩
    refine (hasControlDiameter_star_union hBase hCluster_small hCluster_meet).mono ?_
    rintro y ((hyB | hyTor) | (hOA | hOB))
    · exact Or.inl hyB
    · rcases mem_iUnion.mp hyTor with ⟨j, hj⟩
      exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl (Or.inl hj)⟩)
    · rcases mem_iUnion.mp hOA with ⟨j, ⟨p, _, rfl⟩⟩
      exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl (Or.inr ⟨p, rfl⟩)⟩)
    · rcases mem_iUnion.mp hOB with ⟨j, ⟨p, _, rfl⟩⟩
      exact Or.inr (mem_iUnion.mpr ⟨j, Or.inr ⟨p, rfl⟩⟩)

end SwarmOblig2BPushedCapBranchData

/-! ### Section 3: Obstruction 1 & 3b Repair — Hollow-Shell Multi-Puncture Tubing Engine -/

/-- Hollow guide-box shell excluding the 2D centerline `(euc4ToEuc2Prod p).1 = 0` (including
`0 ∈ close3GuideBox`, where `E 0 = C.disc.core u_s`!). Every `Close3GluedNeckTorus` neck image
lies strictly inside `E '' close3HollowGuideBox L R_cap ε_cap` via `himage_cases` (`0 < y_min`)! -/
def close3HollowGuideBox (L R_cap ε_cap : ℝ) : Set Euc4 :=
  {p ∈ close3GuideBox L R_cap ε_cap | (euc4ToEuc2Prod p).1 ≠ 0}

/-- Hollow-shell puncture route repairing Obstruction 1 (`hHollowBox_disj_cap_far` excludes the
centerline `x = 0` so `E 0 = C.disc.core u_s` is NOT forced off `C` or `S_lower`!). -/
structure SwarmOblig2BPushedPunctureRoute
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (C : SmoothCap4D b) where
  l_t : Qv.Q.S.κ
  α : ℝ
  ρ_par : ℝ
  hα0 : 0 < α
  hα : α ≤ 1 / 200
  hρ0 : 0 < ρ_par
  hρ : ρ_par ≤ α / 8
  E : Euc4 → M
  U_E : Set Euc4
  hUE_open : IsOpen U_E
  hE_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E U_E
  hE_bij : ∀ p ∈ U_E, Function.Bijective (fderiv ℝ (chartAt Euc4 (E p) ∘ E) p)
  hE_inj : Set.InjOn E U_E
  L : ℝ
  R_cap : ℝ
  ε_cap : ℝ
  r_H : ℝ
  r_start_max : ℝ
  ρ_max_in : ℝ
  hL : 0 < L
  hRcap : 0 < R_cap
  hεcap : 0 < ε_cap
  hrH0 : 0 < r_H
  hrH_lt : r_H < 1 / 4
  hrs_max : 0 < r_start_max
  hρ_max_in : 0 < ρ_max_in
  hBox_sub : close3GuideBox L R_cap ε_cap ⊆ U_E
  u_s : Euc 2
  hu_s_rH : ‖u_s‖ + r_H / 2 < 1
  H_start : Euc4 → Euc4
  H_end : Euc4 → Euc4
  hHs_cd : ContDiffOn ℝ ∞ H_start (Metric.ball (0 : Euc4) r_H)
  hHs0 : H_start 0 = 0
  hHs_bij : Function.Bijective (fderiv ℝ H_start 0)
  hAs_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_start 0).comp (euc2ProdToEuc4CLM.comp
    ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))))
  hHs_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
    (euc4ToEuc2Prod (H_start (euc2ProdToEuc4 (u, 0)))).1 ≠ 0
  hHs_sub : ∀ z ∈ Metric.ball (0 : Euc4) r_H, H_start z ∈ U_E
  hHs_eq : ∀ u v : Euc 2, euc2ProdToEuc4 (u, v) ∈ Metric.ball (0 : Euc4) r_H →
    E (H_start (euc2ProdToEuc4 (u, v))) = C.disc.extMap (euc2ProdToEuc4 (u_s + u, v))
  hHe_cd : ContDiffOn ℝ ∞ H_end (Metric.ball (0 : Euc4) r_H)
  hHe0 : H_end 0 = 0
  hHe_bij : Function.Bijective (fderiv ℝ H_end 0)
  hAe_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_end 0).comp (euc2ProdToEuc4CLM.comp
    ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))))
  hHe_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
    (euc4ToEuc2Prod (H_end (euc2ProdToEuc4 (u, 0)))).1 ≠ 0
  hHe_sub : ∀ z ∈ Metric.ball (0 : Euc4) r_H,
    euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0]) + H_end z ∈ U_E
  hHe_eq : ∀ u v : Euc 2, euc2ProdToEuc4 (u, v) ∈ Metric.ball (0 : Euc4) r_H →
    E (euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0]) + H_end (euc2ProdToEuc4 (u, v))) =
      (swarmLiftParTorus Qv hLift l_t false
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap
        (torusChordMap (euc2ProdToEuc4 (u, tgReflX2D false v)))
  hBox_disj_far : Disjoint (E '' close3GuideBox L R_cap ε_cap)
    ((swarmLiftParTorus Qv hLift l_t false
      (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap ''
        (swarmFullThickTorus4D \ close3ChordBall (r_H / 2)))
  /-- Hollow-shell far-cap clearance: excludes the centerline `x = 0`, repairing Obstruction 1! -/
  hHollowBox_disj_cap_far : Disjoint
    (C.disc.framing '' {p : StandardHandle | r_H / 2 < ‖(p.1 : Euc 2) - u_s‖})
    (E '' close3HollowGuideBox L R_cap ε_cap)
  hTorus_disj_cap : Disjoint
    (Set.range C.disc.framing)
    ((swarmLiftParTorus Qv hLift l_t false
      (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap ''
        swarmFullThickTorus4D)

namespace SwarmOblig2BPushedPunctureRoute

def hollowEnv
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {C : SmoothCap4D b} (R : SwarmOblig2BPushedPunctureRoute Qv hLift C) : Set M :=
  R.E '' close3HollowGuideBox R.L R.R_cap R.ε_cap ∪
    (swarmLiftParTorus Qv hLift R.l_t false
      (show |R.α| ≤ 1 / 16 by rw [abs_of_pos R.hα0]; linarith [R.hα]) R.hρ0
      (by linarith [R.hα, R.hρ])).torusMap '' swarmFullThickTorus4D

lemma parTorus_image_eq_false
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {C : SmoothCap4D b} (R : SwarmOblig2BPushedPunctureRoute Qv hLift C) (sgn : Bool) :
    let hα16 : |R.α| ≤ 1 / 16 := by rw [abs_of_pos R.hα0]; linarith [R.hα]
    let hρ32 : R.ρ_par ≤ 1 / 32 := by linarith [R.hα, R.hρ]
    (swarmLiftParTorus Qv hLift R.l_t sgn hα16 R.hρ0 hρ32).torusMap '' swarmFullThickTorus4D =
    (swarmLiftParTorus Qv hLift R.l_t false hα16 R.hρ0 hρ32).torusMap '' swarmFullThickTorus4D := by
  intro hα16 hρ32
  have hEq : swarmParTorusMap sgn R.α R.ρ_par '' swarmFullThickTorus4D =
      swarmParTorusMap false R.α R.ρ_par '' swarmFullThickTorus4D := by
    have h0 := swarmParTorusMap_far_image_eq sgn R.α R.ρ_par 0
    have hempty : close3ChordBall (0 : ℝ) = ∅ := by
      ext z; simp only [close3ChordBall, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _; exact norm_nonneg _
    simpa [hempty] using h0
  change ((Qv.Q.cornerChart R.l_t).chart.scaledEmbed ∘ swarmParTorusMap sgn R.α R.ρ_par) '' swarmFullThickTorus4D =
    ((Qv.Q.cornerChart R.l_t).chart.scaledEmbed ∘ swarmParTorusMap false R.α R.ρ_par) '' swarmFullThickTorus4D
  rw [Set.image_comp, Set.image_comp, hEq]

end SwarmOblig2BPushedPunctureRoute

/-- **Repaired Hollow-Shell Multi-Puncture Tubing Theorem (`swarm_oblig2B_pushed_capBranch_of_routes`)**:
Repairs Obstructions 1, 3, and 3b simultaneously using `close3HollowGuideBox` and punctured-base
lower clearance `hC_punc_lower`, emitting a literal `.punctured` `SwarmOblig2BPushedCapBranchData`! -/
theorem swarm_oblig2B_pushed_capBranch_of_routes
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {S_lower : Set M}
    (C : SmoothCap4D b) {g : ℕ} (hg : 1 ≤ g)
    (R : Fin g → SwarmOblig2BPushedPunctureRoute Qv hLift C)
    (hu_gap_max : Pairwise fun j₁ j₂ => (R j₁).r_start_max + (R j₂).r_start_max < ‖(R j₁).u_s - (R j₂).u_s‖)
    (hCore_inj_off : Set.InjOn C.disc.core {u : ClosedD2 | ∀ j : Fin g, (u : Euc 2) ≠ (R j).u_s})
    (hEnv_pw : Pairwise fun j₁ j₂ : Fin g => Disjoint (R j₁).hollowEnv (R j₂).hollowEnv)
    (hEnv_K : ∀ j, Disjoint (R j).hollowEnv (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hC_punc_lower : Disjoint
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, (p.1 : Euc 2) ≠ (R j).u_s})
      S_lower)
    (hEnv_lower : ∀ j, Disjoint (R j).hollowEnv S_lower)
    (CA : ∀ (j : Fin g) (sgn : Bool),
      SmoothCap4D ((preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
        (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc sgn
        (offset := 8 * (R j).α)
        (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
        (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])))
    (CB : ∀ (j : Fin g) (sgn : Bool),
      SmoothCap4D ((preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
        (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc sgn
        (offset := -(8 * (R j).α))
        (by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
        (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])))
    (hCA_fin : ∀ j sgn, (CA j sgn).disc.doublePoints.Finite)
    (hCB_fin : ∀ j sgn, (CB j sgn).disc.doublePoints.Finite)
    (hCA_disj_env : ∀ j sgn, Disjoint (swarmTwoRoundOpenCap (CA j sgn)) (Set.range C.disc.framing ∪ ⋃ l, (R l).hollowEnv))
    (hCB_disj_env : ∀ j sgn, Disjoint (swarmTwoRoundOpenCap (CB j sgn)) (Set.range C.disc.framing ∪ ⋃ l, (R l).hollowEnv))
    (hCA_sm : ∀ j sgn, HasControlDiameter r (swarmTwoRoundTopCapRadius η_branch) (Set.range (CA j sgn).disc.framing))
    (hCB_sm : ∀ j sgn, HasControlDiameter r (swarmTwoRoundTopCapRadius η_branch) (Set.range (CB j sgn).disc.framing))
    (hC_small : HasControlDiameter r (swarmTwoRoundBranchSubRadius η_branch) (Set.range C.disc.framing))
    (hEnv_small : ∀ j, HasControlDiameter r (swarmTwoRoundTopCapRadius η_branch) (R j).hollowEnv) :
    ∃ (B : SwarmOblig2BPushedCapBranchData b S_lower) (sgn : Fin g → Bool),
      B.bodyEnv ⊆ Set.range C.disc.framing ∪ ⋃ j, (R j).hollowEnv ∧
      B.openCapsEnv = (⋃ j, swarmTwoRoundOpenCap (CA j (sgn j))) ∪ (⋃ j, swarmTwoRoundOpenCap (CB j (sgn j))) ∧
      HasControlDiameter r η_branch (B.bodyEnv ∪ B.openCapsEnv) := by
  classical
  have hFam (j : Fin g) :=
    exists_close3_glued_parTorus_family Qv hLift (R j).l_t (R j).hα0 (R j).hα (R j).hρ0 (R j).hρ
      (R j).hUE_open (R j).hE_cd (R j).hE_bij (R j).hE_inj
      (R j).hL (R j).hRcap (R j).hεcap (R j).hrH0 (R j).hrH_lt (R j).hrs_max (R j).hρ_max_in
      (R j).hBox_sub (R j).hHs_cd (R j).hHs0 (R j).hHs_bij (R j).hAs_bij (R j).hHs_axis
      (R j).hHs_sub (R j).hHs_eq (R j).hHe_cd (R j).hHe0 (R j).hHe_bij (R j).hAe_bij
      (R j).hHe_axis (R j).hHe_sub (R j).hHe_eq (R j).hBox_disj_far
  choose sgn r_punc ρ_nmax y_min hrp0 hrp_max hrp_rH hρn0 hρn_in hρn_le1 hρn_rH hymin hGlue using hFam
  let K_base : Set ClosedD2 := {u : ClosedD2 | ∀ j : Fin g, r_punc j ≤ ‖(u : Euc 2) - (R j).u_s‖}
  have hKbase_cl : IsClosed K_base := by
    have hEq : K_base = ⋂ j : Fin g, {u : ClosedD2 | r_punc j ≤ ‖(u : Euc 2) - (R j).u_s‖} := by
      ext u; simp [K_base]
    rw [hEq]
    exact isClosed_iInter fun j =>
      isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)
  have hKbase_inj : Set.InjOn C.disc.core K_base :=
    hCore_inj_off.mono (by
      intro u hu j heq
      have hle := hu j; rw [heq, sub_self, norm_zero] at hle; linarith [hrp0 j])
  obtain ⟨r_inj, ρ_inj, hrinj0, hrinj1, hρinj0, hρinj1, hThinInj⟩ :=
    C.exists_thinNormal_injOn_punctured_v5 hKbase_cl hKbase_inj
  have hFin_ne : (Finset.univ : Finset (Fin g)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  let ρ' : ℝ := min ρ_inj (Finset.univ.inf' hFin_ne ρ_nmax)
  have hρ'0 : 0 < ρ' := lt_min hρinj0 ((Finset.lt_inf'_iff hFin_ne).mpr fun j _ => hρn0 j)
  have hρ'_le_inj : ρ' ≤ ρ_inj := min_le_left _ _
  have hρ'1 : ρ' ≤ 1 := hρ'_le_inj.trans hρinj1
  have hρ'_le_nmax : ∀ j : Fin g, ρ' ≤ ρ_nmax j := fun j =>
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
  let m_rad : ℝ := Finset.univ.sup' hFin_ne fun j => ‖(R j).u_s‖ + (R j).r_H / 2
  have hm_lt1 : m_rad < 1 := (Finset.sup'_lt_iff hFin_ne).mpr fun j _ => (R j).hu_s_rH
  let r₀ : ℝ := max r_inj ((m_rad + 1) / 2)
  have hr0_pos : 0 < r₀ := lt_of_lt_of_le hrinj0 (le_max_left _ _)
  have hr0_lt1 : r₀ < 1 := max_lt hrinj1 (by linarith)
  have hr_inj_le : r_inj ≤ r₀ := le_max_left _ _
  have hu_rH_lt_r0 : ∀ j : Fin g, ‖(R j).u_s‖ + (R j).r_H / 2 < r₀ := fun j => by
    have hle : ‖(R j).u_s‖ + (R j).r_H / 2 ≤ m_rad :=
      Finset.le_sup' (f := fun j => ‖(R j).u_s‖ + (R j).r_H / 2) (Finset.mem_univ j)
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hu_65_lt_r0 : ∀ j : Fin g, ‖(R j).u_s‖ + (65 / 64 : ℝ) * r_punc j < r₀ := fun j => by
    linarith [hrp0 j, hrp_rH j, hu_rH_lt_r0 j, (R j).hrH0]
  have hu_in : ∀ j : Fin g, ‖(R j).u_s‖ + r_punc j < 1 := fun j => by
    have := hu_65_lt_r0 j; have := hrp0 j; linarith
  have hu_gap : Pairwise fun j₁ j₂ => r_punc j₁ + r_punc j₂ < ‖(R j₁).u_s - (R j₂).u_s‖ :=
    fun j₁ j₂ hne => by linarith [hu_gap_max hne, hrp_max j₁, hrp_max j₂]
  let C' : SmoothCap4D b := C.thinNormal hρ'0 hρ'1 hr0_pos hr0_lt1
  let G (j : Fin g) := Classical.choice (hGlue j ρ' hρ'0 (hρ'_le_nmax j))
  -- Exact hollow-shell image containment via `himage_subset` and `0 < y_min j`!
  have hG_sub_env (j : Fin g) : (G j).torusMap '' modelPuncturedTorus4D ⊆ (R j).hollowEnv := by
    have hsub_hol :
        {p ∈ close3GuideBox (R j).L (R j).R_cap (R j).ε_cap | y_min j ≤ ‖(euc4ToEuc2Prod p).1‖} ⊆
        close3HollowGuideBox (R j).L (R j).R_cap (R j).ε_cap :=
      fun _ hp => ⟨hp.1, norm_pos_iff.mp (lt_of_lt_of_le (hymin j) hp.2)⟩
    refine (G j).himage_subset.trans (union_subset ((Set.image_mono hsub_hol).trans subset_union_left) ?_)
    refine ((Set.image_mono sdiff_subset).trans ?_).trans subset_union_right
    rw [(R j).parTorus_image_eq_false (sgn j)]
  have hC'_sub : Set.range C'.disc.framing ⊆ Set.range C.disc.framing :=
    C.thinNormal_range_subset hρ'0 hρ'1 hr0_pos hr0_lt1
  have hseam_glue' : ∀ (j : Fin g) (p : attachingRegion),
      C'.disc.extMap (handleToEuc4 (⟨(R j).u_s + r_punc j • (p.1.1 : Euc 2), by
        rw [mem_closedBall_zero_iff]
        calc ‖(R j).u_s + r_punc j • (p.1.1 : Euc 2)‖
            ≤ ‖(R j).u_s‖ + ‖r_punc j • (p.1.1 : Euc 2)‖ := norm_add_le _ _
          _ = ‖(R j).u_s‖ + r_punc j := by rw [norm_smul, Real.norm_of_nonneg (hrp0 j).le,
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := (hu_in j).le⟩, p.1.2)) =
      (G j).torusMap (torusThickMap
        ((G j).seamParam ⟨p.1.1.1, p.2⟩).1.1.1 ((G j).seamParam ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1) := by
    intro j p
    have hnorm_le : ‖(R j).u_s + r_punc j • (p.1.1 : Euc 2)‖ ≤ r₀ := by
      have h1 : ‖(R j).u_s + r_punc j • (p.1.1 : Euc 2)‖ ≤ ‖(R j).u_s‖ + r_punc j := by
        calc ‖(R j).u_s + r_punc j • (p.1.1 : Euc 2)‖
            ≤ ‖(R j).u_s‖ + ‖r_punc j • (p.1.1 : Euc 2)‖ := norm_add_le _ _
          _ = ‖(R j).u_s‖ + r_punc j := by rw [norm_smul, Real.norm_of_nonneg (hrp0 j).le,
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
      linarith [hu_65_lt_r0 j, hrp0 j]
    change C'.disc.extMap (euc2ProdToEuc4 ((R j).u_s + r_punc j • (p.1.1 : Euc 2), p.1.2.1)) = _
    rw [r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hnorm_le]
    exact (G j).hseam_glue p
  have hbase_inter : ∀ j : Fin g,
      (C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, r_punc l ≤ ‖(p.1 : Euc 2) - (R l).u_s‖})) ∩
        ((G j).torusMap '' modelPuncturedTorus4D) =
      C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - (R j).u_s‖ = r_punc j}) := by
    intro j; ext y; constructor
    · rintro ⟨⟨_, ⟨p, hp_all, rfl⟩, rfl⟩, ⟨z, hz_dom, hz_eq⟩⟩
      rcases (G j).himage_cases z hz_dom with ⟨hz_cd, hq_lo, hq_hi, pE, hpE_box, hpE_ymin, hz_E⟩ | ⟨w, hw_diff, _, hz_par⟩
      · rcases eq_or_lt_of_le hq_lo with hq_eq | hq_gt
        · obtain ⟨u, v, hu1, hv1, hz_st⟩ := (G j).hbdry_eq_start z hz_dom hz_cd hq_eq.symm
          have hu_le_r0 : ‖(R j).u_s + r_punc j • u‖ ≤ r₀ := by
            have h1 : ‖(R j).u_s + r_punc j • u‖ ≤ ‖(R j).u_s‖ + r_punc j := by
              calc ‖(R j).u_s + r_punc j • u‖ ≤ ‖(R j).u_s‖ + ‖r_punc j • u‖ := norm_add_le _ _
                _ = ‖(R j).u_s‖ + r_punc j := by rw [norm_smul, Real.norm_of_nonneg (hrp0 j).le, hu1, mul_one]
            linarith [hu_65_lt_r0 j, hrp0 j]
          let qH : StandardHandle :=
            (⟨(R j).u_s + r_punc j • u, mem_closedBall_zero_iff.mpr (hu_le_r0.trans hr0_lt1.le)⟩,
             ⟨v, mem_closedBall_zero_iff.mpr hv1⟩)
          refine ⟨handleToEuc4 qH, ⟨qH, ?_, rfl⟩, ?_⟩
          · change ‖(R j).u_s + r_punc j • u - (R j).u_s‖ = r_punc j
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hrp0 j).le, hu1, mul_one]
          · change C'.disc.extMap (euc2ProdToEuc4 ((R j).u_s + r_punc j • u, v)) = _
            rw [r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hu_le_r0, ← hz_st, hz_eq]
        · exfalso
          by_cases hnear : ‖(p.1 : Euc 2) - (R j).u_s‖ ≤ (R j).r_H / 2
          · have hp_le_r0 : ‖(p.1 : Euc 2)‖ ≤ r₀ := by
              have htri := norm_add_le (R j).u_s ((p.1 : Euc 2) - (R j).u_s)
              rw [add_sub_cancel] at htri; linarith [hu_rH_lt_r0 j]
            have hp_ext : C'.disc.extMap (handleToEuc4 p) =
                C.disc.extMap (euc2ProdToEuc4 ((R j).u_s + ((p.1 : Euc 2) - (R j).u_s), ρ' • (p.2 : Euc 2))) := by
              rw [add_sub_cancel]; exact r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hp_le_r0
            have hws : ‖ρ' • (p.2 : Euc 2)‖ ≤ ρ' := by
              rw [norm_smul, Real.norm_of_nonneg hρ'0.le]
              exact mul_le_of_le_one_right hρ'0.le (mem_closedBall_zero_iff.mp p.2.2)
            exact (G j).hneck_disj_start_near z hz_dom hz_cd hq_gt hq_hi
              ((p.1 : Euc 2) - (R j).u_s) (ρ' • (p.2 : Euc 2)) (hp_all j) hnear hws (hz_eq.trans hp_ext)
          · push Not at hnear
            have hp_in_C : C'.disc.extMap (handleToEuc4 p) ∈
                C.disc.framing '' {q : StandardHandle | (R j).r_H / 2 < ‖(q.1 : Euc 2) - (R j).u_s‖} := by
              rw [C'.disc.extMap_eq p]
              let s : ℝ := thinNormalScale ρ' r₀ ‖(p.1 : Euc 2)‖
              have hs0 : 0 ≤ s := le_trans hρ'0.le (thinNormalScale_bounds hρ'1 _).1
              have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ'1 _).2
              exact ⟨(p.1, ⟨s • (p.2 : Euc 2), by
                rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
                nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩), hnear, rfl⟩
            have hpE_hol : pE ∈ close3HollowGuideBox (R j).L (R j).R_cap (R j).ε_cap :=
              ⟨hpE_box, norm_pos_iff.mp (lt_of_lt_of_le (hymin j) hpE_ymin)⟩
            exact Set.disjoint_left.mp (R j).hHollowBox_disj_cap_far hp_in_C ⟨pE, hpE_hol, hz_E.symm.trans hz_eq⟩
      · exfalso
        have hp_in_C : C'.disc.extMap (handleToEuc4 p) ∈ Set.range C.disc.framing := by
          rw [C'.disc.extMap_eq p]; exact hC'_sub ⟨p, rfl⟩
        have hz_in_T : (G j).torusMap z ∈
            (swarmLiftParTorus Qv hLift (R j).l_t false
              (show |(R j).α| ≤ 1 / 16 by rw [abs_of_pos (R j).hα0]; linarith [(R j).hα]) (R j).hρ0
              (by linarith [(R j).hα, (R j).hρ])).torusMap '' swarmFullThickTorus4D := by
          rw [← (R j).parTorus_image_eq_false (sgn j), hz_par]; exact ⟨w, hw_diff.1, rfl⟩
        exact Set.disjoint_left.mp (R j).hTorus_disj_cap hp_in_C (hz_eq ▸ hz_in_T)
    · rintro ⟨_, ⟨p, hp_eq, rfl⟩, rfl⟩
      have hp_eq' : ‖(p.1 : Euc 2) - (R j).u_s‖ = r_punc j := hp_eq
      refine ⟨?_, ?_⟩
      · refine ⟨handleToEuc4 p, ⟨p, fun l => ?_, rfl⟩, rfl⟩
        by_cases hlj : l = j
        · subst hlj; exact hp_eq'.ge
        · have hgap := hu_gap hlj
          have htri := norm_sub_le ((p.1 : Euc 2) - (R l).u_s) ((p.1 : Euc 2) - (R j).u_s)
          rw [show ((p.1 : Euc 2) - (R l).u_s) - ((p.1 : Euc 2) - (R j).u_s) = (R j).u_s - (R l).u_s by abel,
            norm_sub_rev (R j).u_s (R l).u_s] at htri; linarith [hp_eq']
      · let u' : Euc 2 := (r_punc j)⁻¹ • ((p.1 : Euc 2) - (R j).u_s)
        have hu'_norm : ‖u'‖ = 1 := by
          dsimp only [u']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hrp0 j).le), hp_eq',
            inv_mul_cancel₀ (hrp0 j).ne']
        obtain ⟨z, hz_dom, -, hz_eq⟩ := (G j).hseam_collar_eq u' (p.2 : Euc 2)
          (by rw [hu'_norm]; norm_num) hu'_norm.le (mem_closedBall_zero_iff.mp p.2.2)
        have hp_le_r0 : ‖(p.1 : Euc 2)‖ ≤ r₀ := by
          have htri := norm_add_le (R j).u_s ((p.1 : Euc 2) - (R j).u_s)
          rw [add_sub_cancel] at htri; linarith [hp_eq', hu_65_lt_r0 j, hrp0 j]
        refine ⟨z, hz_dom, ?_⟩
        rw [hz_eq]
        have hu_rec : (R j).u_s + r_punc j • u' = (p.1 : Euc 2) := by
          dsimp only [u']; rw [smul_smul, mul_inv_cancel₀ (hrp0 j).ne', one_smul, add_sub_cancel]
        rw [hu_rec]
        exact (r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hp_le_r0).symm
  have hC'_punc_sub :
      C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, r_punc j ≤ ‖(p.1 : Euc 2) - (R j).u_s‖} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, (p.1 : Euc 2) ≠ (R j).u_s} := by
    rintro _ ⟨p, ⟨hp_open, hp_punc⟩, rfl⟩
    let s : ℝ := thinNormalScale ρ' r₀ ‖(p.1 : Euc 2)‖
    have hs0 : 0 ≤ s := le_trans hρ'0.le (thinNormalScale_bounds hρ'1 _).1
    have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ'1 _).2
    refine ⟨(p.1, ⟨s • (p.2 : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩), ⟨hp_open, fun j heq => ?_⟩, rfl⟩
    have hle := hp_punc j; rw [heq, sub_self, norm_zero] at hle; linarith [hrp0 j]
  have hBodySub :
      C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, r_punc l ≤ ‖(p.1 : Euc 2) - (R l).u_s‖}) ∪
        (⋃ l : Fin g, (G l).torusMap '' modelPuncturedTorus4D) ⊆
      Set.range C.disc.framing ∪ ⋃ l, (R l).hollowEnv := by
    refine union_subset ?_ ((iUnion_mono hG_sub_env).trans subset_union_right)
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; rw [C'.disc.extMap_eq p]; exact Or.inl (hC'_sub ⟨p, rfl⟩)
  let bA (j : Fin g) :=
    (preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
      (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc (sgn j)
      (offset := 8 * (R j).α)
      (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
      (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])
  let bB (j : Fin g) :=
    (preparedCapBoundary (Qv.Q.transverseSurface (R j).l_t)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubDisc (sgn j)
      (offset := -(8 * (R j).α))
      (by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
      (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])
  let B : SwarmOblig2BPushedCapBranchData b S_lower :=
    .punctured C' g hg (fun j => (R j).u_s) r_punc hrp0 hu_in hu_gap
      (hThinInj hρ'0 hρ'1 hr0_pos hr0_lt1 hr_inj_le hρ'_le_inj)
      (fun j => (G j).torusMap) (fun j => (G j).torusOpenDom)
      (fun j => (G j).htor_open) (fun j => (G j).htor_cd) (fun j => (G j).htor_bij)
      (fun j => (G j).htor_dom) (fun j => (G j).htor_inj)
      (fun j₁ j₂ hne => (hEnv_pw hne).mono (hG_sub_env j₁) (hG_sub_env j₂))
      (fun j => (hEnv_K j).mono_left (hG_sub_env j))
      (fun j => (G j).seamParam) hseam_glue' hbase_inter
      (fun j p hp hpv => r2p_seam_open_of_close3 C hρ'0 hρ'1 hr0_pos hr0_lt1
        (fun l => (R l).u_s) r_punc hrp0 hu_65_lt_r0 hu_gap j (G j).hseam_collar_eq p hp hpv)
      bA bB
      (fun j p => ((Qv.capSmooth (R j).l_t (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubCap
        (sgn j) (offset := 8 * (R j).α)
        (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
        (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])).disc.agrees_boundary p |>.symm.trans ((G j).hbasisA p).symm)
      (fun j p => ((Qv.capSmooth (R j).l_t (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one (R j).l_t).symm))).swarmParSubCap
        (sgn j) (offset := -(8 * (R j).α))
        (by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos (R j).hα0]; linarith [(R j).hα])
        (R j).hρ0 (by linarith [(R j).hα, (R j).hρ])).disc.agrees_boundary p |>.symm.trans ((G j).hbasisB p).symm)
      (fun j => CA j (sgn j)) (fun j => CB j (sgn j))
      (fun j => (hCA_disj_env j (sgn j)).mono_right hBodySub)
      (fun j => (hCB_disj_env j (sgn j)).mono_right hBodySub)
      (fun j => hCA_fin j (sgn j)) (fun j => hCB_fin j (sgn j))
      (hC_punc_lower.mono_left hC'_punc_sub)
      (fun j => (hEnv_lower j).mono_left (hG_sub_env j))
  refine ⟨B, sgn, ?_, rfl, ?_⟩
  · refine union_subset (((Set.image_subset_range _ _).trans hC'_sub).trans subset_union_left)
      ((iUnion_mono hG_sub_env).trans subset_union_right)
  · exact B.small_of_pieces
      ⟨hC_small.mono ((Set.image_subset_range _ _).trans hC'_sub),
       fun j => (hEnv_small j).mono (hG_sub_env j),
       fun j => hCA_sm j (sgn j), fun j => hCB_sm j (sgn j)⟩

end PushedDownTubingEngine



end SwarmV5

end Poincare4DModern.Core



