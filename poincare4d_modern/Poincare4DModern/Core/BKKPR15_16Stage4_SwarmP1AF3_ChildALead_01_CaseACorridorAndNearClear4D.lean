import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_29_ReservedOriginalBody4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09C_CloseChildAConcrete4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_10A_CloseChildAPiece2_4D

/-!
# Frontier #3 `Sub2.5` `ChildA` Lead — Module 01: Case-A Base Clearance, Universal Corridor & Pre-Thinning
(`BKKPR15_16Stage4_SwarmP1AF3_ChildALead_01_CaseACorridorAndNearClear4D`)

Self-contained geometric foundation (zero uncompiled imports!) for Case-A `ChildA` (`sep.M_B1 l`)
C-curve continuation and full-fiber clearance against the actual selected Stage-2 wide body:

1. **Section 1 — Parallel-Torus Normal Gap & Pairwise Seam Disjointness**:
   - `childALead_parTorus_alpha_gap`: distinct Stage-1 parallel tori `t₁ ≠ t₂` sharing label `l`
     satisfy `ρ₁ + ρ₂ < |8 * α₁ - 8 * α₂|`.
   - `childALead_parBdry_pw_disj`: distinct parallel branches `x ≠ y` have disjoint attaching
     regions `Set.range (s2bParBdry x).map` and `Set.range (s2bParBdry y).map`.
2. **Section 2 — Unconditional Case-A Base Clearance (`ChildALeadCaseABaseClear`)**:
   - `childALead_exists_caseABaseClear`: for every label `l`, constructs `r_near l ∈ [3/4, 1)`,
     `δ_in l > 0`, and `δ_cap l ∈ (0, 1/4]` satisfying:
     - `G.r_col x < r_near l` and `δ_cap l < 8 * α_x` for every `B`-branch `x` over `l`,
     - both inner-core clearance halves (`hNear_clear_inner` of `R2BSub25ChildAShellSpec`),
     - disjointness of `(sep.M_B1 l) '' {r_near l ≤ ‖p.1‖ ∧ ‖p.2‖ ≤ 3/4}` from all foreign
       `G.C x` cores and inner same-parent `G.C x` cores (`‖u‖ ≤ G.r_col x`),
     - full foreign-core-and-seam clearance of `(G.C y_opp) '' {r_near l ≤ ‖p.1‖}` for every
       Case-A opposite branch `y_opp` (`y_opp.2.1.isRight = true`) and every `z ≠ y_opp`!
3. **Section 3 — Universal Closed Case-A Corridor & Foreign-OppCollar Pre-Thinning**:
   - `childALead_caseA_globalCorridor`: locally-finite closed corridor union
     `⋃ l, (sep.M_B1 l) '' {r_lo l ≤ ‖p.1‖ ≤ r_hi l, ‖p.2‖ ≤ 3/4, η₀ l ≤ p.2 0 ∨ |p.2 1| ≤ δ_cap l}`,
     unconditionally disjoint from every Stage-1 thickening AND `cdxUltra25_genericCoreSeamUnion G`.
   - `childALead_prethin_generic_disj_foreign_oppCollar`: pre-thins `G → G₁` (preserving all cores
     and `Sel`) so for EVERY Case-A opposite branch `y_opp` and EVERY `z ≠ y_opp`,
     `Disjoint (Set.range (G₁.C z).disc.framing) ((G.C y_opp).disc.framing '' {r_near ≤ ‖p.1‖})`!
4. **Section 4 — Case-A Parallel Room, 3-Leg `C`-Curve Containment & Reserved Wide Body**:
   - `childALead_caseA_parRoom` and `childALead_caseA_cCurve_thick_subset_corridor`.
   - `childALead_exists_reserved_body_with_corridor_and_nearClear`: combines `G → G₁` and
     `Cdx25P1_29` to produce a literal `Extra05ESub25BodyData G` carrying `Sub25SealOutCorBodyCert`,
     `hNear_clear_inner`, universal corridor disjointness, AND foreign-oppCollar framing clearance!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Parallel-Torus Normal Gap & Pairwise Attaching-Region Disjointness -/

section ChildALeadParTorusGeom

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma childALead_parTorus_basisA_eq
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hj : S1.isParTorus k j) (p : attachingRegion) :
    let l := S1.parTorusLabel k j hj
    let sgn := S1.parTorusSgn k j hj
    let α := S1.parTorusAlpha k j hj
    have hb := S1.parTorus_bounds k j hj
    (S1.t k).torusMap j (torusBasisAMap p) =
      ((Qv.capSmooth l (extra05_capAIdx Qv l)).swarmParSubCap sgn
        (show |8 * α| ≤ 1 / 2 by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith [hb.1])
        hb.2.1 hb.2.2).disc.framing p.1 := by
  cases hk : S1.kind k j with
  | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hj
  | parallelTorus l₀ sgn₀ α₀ ρ₀ hα₀ hρ₀0 hρ₀ hbasisA _ =>
    obtain ⟨hl, hsgn, hα, hρ⟩ := S1.parTorus_eq_of_kind k j hk hj
    subst l₀; subst sgn₀; subst α₀; subst ρ₀; exact hbasisA p

/-- Distinct Stage-1 parallel tori `t₁ ≠ t₂` targeting the same Clifford torus `l` have strictly
disjoint normal bands: `ρ₁ + ρ₂ < |8 * α₁ - 8 * α₂|`. -/
theorem childALead_parTorus_alpha_gap
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {t₁ t₂ : SwarmV5.SwarmStage1ParPunctureIdx S1} (hne : t₁ ≠ t₂)
    (hl : S1.parTorusLabel t₁.1 t₁.2.1 t₁.2.2 = S1.parTorusLabel t₂.1 t₂.2.1 t₂.2.2) :
    S1.parTorusRho t₁.1 t₁.2.1 t₁.2.2 + S1.parTorusRho t₂.1 t₂.2.1 t₂.2.2 <
      |8 * S1.parTorusAlpha t₁.1 t₁.2.1 t₁.2.2 - 8 * S1.parTorusAlpha t₂.1 t₂.2.1 t₂.2.2| := by
  by_contra hle
  push Not at hle
  set α₁ := S1.parTorusAlpha t₁.1 t₁.2.1 t₁.2.2
  set α₂ := S1.parTorusAlpha t₂.1 t₂.2.1 t₂.2.2
  set ρ₁ := S1.parTorusRho t₁.1 t₁.2.1 t₁.2.2
  set ρ₂ := S1.parTorusRho t₂.1 t₂.2.1 t₂.2.2
  set sgn₁ := S1.parTorusSgn t₁.1 t₁.2.1 t₁.2.2
  set sgn₂ := S1.parTorusSgn t₂.1 t₂.2.1 t₂.2.2
  have hb₁ := S1.parTorus_bounds t₁.1 t₁.2.1 t₁.2.2
  have hb₂ := S1.parTorus_bounds t₂.1 t₂.2.1 t₂.2.2
  have hρ1 : 0 < ρ₁ := hb₁.2.1
  have hρ2 : 0 < ρ₂ := hb₂.2.1
  have hsum_pos : 0 < ρ₁ + ρ₂ := by linarith
  let y_mid : ℝ := (ρ₂ * (8 * α₁) + ρ₁ * (8 * α₂)) / (ρ₁ + ρ₂)
  let s1 : ℝ := if sgn₁ then -1 else 1
  let s2 : ℝ := if sgn₂ then -1 else 1
  have hs1_sq : s1 * s1 = 1 := by dsimp only [s1]; cases sgn₁ <;> norm_num
  have hs2_sq : s2 * s2 = 1 := by dsimp only [s2]; cases sgn₂ <;> norm_num
  have habs_s1 : |s1| = 1 := by dsimp only [s1]; cases sgn₁ <;> norm_num
  have habs_s2 : |s2| = 1 := by dsimp only [s2]; cases sgn₂ <;> norm_num
  let v1 : ℝ := s1 * ((y_mid - 8 * α₁) / ρ₁)
  let v2 : ℝ := s2 * ((y_mid - 8 * α₂) / ρ₂)
  have hv1_abs : |v1| ≤ 1 := by
    dsimp only [v1, y_mid]
    rw [abs_mul, habs_s1, one_mul, abs_div, abs_of_pos hρ1, div_le_one hρ1]
    have hdiff : (ρ₂ * (8 * α₁) + ρ₁ * (8 * α₂)) / (ρ₁ + ρ₂) - 8 * α₁ =
        -(ρ₁ * (8 * α₁ - 8 * α₂)) / (ρ₁ + ρ₂) := by field_simp [hsum_pos.ne']; ring
    rw [hdiff, abs_div, abs_neg, abs_mul, abs_of_pos hρ1, abs_of_pos hsum_pos, div_le_iff₀ hsum_pos]
    nlinarith
  have hv2_abs : |v2| ≤ 1 := by
    dsimp only [v2, y_mid]
    rw [abs_mul, habs_s2, one_mul, abs_div, abs_of_pos hρ2, div_le_one hρ2]
    have hdiff : (ρ₂ * (8 * α₁) + ρ₁ * (8 * α₂)) / (ρ₁ + ρ₂) - 8 * α₂ =
        (ρ₂ * (8 * α₁ - 8 * α₂)) / (ρ₁ + ρ₂) := by field_simp [hsum_pos.ne']; ring
    rw [hdiff, abs_div, abs_mul, abs_of_pos hρ2, abs_of_pos hsum_pos, div_le_iff₀ hsum_pos]
    nlinarith
  let mkAtt (v : ℝ) (hv : |v| ≤ 1) : attachingRegion :=
    ⟨(⟨torusBaseE0, mem_closedBall_zero_iff.mpr norm_torusBaseE0.le⟩,
      ⟨WithLp.toLp 2 ![(0 : ℝ), v], mem_closedBall_zero_iff.mpr (by
        have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), v] : Euc 2)‖ ^ 2 = v ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
        have hv2 : v ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg v]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), v] : Euc 2)])⟩),
     mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
  let p₁ := mkAtt v1 hv1_abs
  let p₂ := mkAtt v2 hv2_abs
  have hEq1 := childALead_parTorus_basisA_eq S1 t₁.1 t₁.2.1 t₁.2.2 p₁
  have hEq2 := childALead_parTorus_basisA_eq S1 t₂.1 t₂.2.1 t₂.2.2 p₂
  have h8_1 : |8 * α₁| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith [hb₁.1]
  have h8_2 : |8 * α₂| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith [hb₂.1]
  have hcoord :
      swarmParAttachingCoord sgn₁ h8_1 hb₁.2.1 hb₁.2.2 p₁ =
      swarmParAttachingCoord sgn₂ h8_2 hb₂.2.1 hb₂.2.2 p₂ := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · apply Subtype.ext; ext i; fin_cases i
      · simp [swarmParAttachingCoord, p₁, p₂, mkAtt]
      · simp only [swarmParAttachingCoord, p₁, p₂, mkAtt, Matrix.cons_val_one]
        have h1 : 8 * α₁ + (if sgn₁ then -ρ₁ else ρ₁) * v1 = y_mid := by
          have : (if sgn₁ then -ρ₁ else ρ₁) = s1 * ρ₁ := by dsimp only [s1]; cases sgn₁ <;> simp
          rw [this]; dsimp only [v1]
          have : s1 * ρ₁ * (s1 * ((y_mid - 8 * α₁) / ρ₁)) = (s1 * s1) * (ρ₁ * ((y_mid - 8 * α₁) / ρ₁)) := by ring
          rw [this, hs1_sq, one_mul, mul_div_cancel₀ _ hρ1.ne']; ring
        have h2 : 8 * α₂ + (if sgn₂ then -ρ₂ else ρ₂) * v2 = y_mid := by
          have : (if sgn₂ then -ρ₂ else ρ₂) = s2 * ρ₂ := by dsimp only [s2]; cases sgn₂ <;> simp
          rw [this]; dsimp only [v2]
          have : s2 * ρ₂ * (s2 * ((y_mid - 8 * α₂) / ρ₂)) = (s2 * s2) * (ρ₂ * ((y_mid - 8 * α₂) / ρ₂)) := by ring
          rw [this, hs2_sq, one_mul, mul_div_cancel₀ _ hρ2.ne']; ring
        exact h1.trans h2.symm
  have hPt_eq : (S1.t t₁.1).torusMap t₁.2.1 (torusBasisAMap p₁) =
      (S1.t t₂.1).torusMap t₂.2.1 (torusBasisAMap p₂) := by
    rw [hEq1, hEq2, ((Qv.capSmooth _ _).swarmParSubCap _ _ _ _).disc.agrees_boundary p₁,
      ((Qv.capSmooth _ _).swarmParSubCap _ _ _ _).disc.agrees_boundary p₂]
    change (preparedCapBoundary (Qv.Q.transverseSurface (S1.parTorusLabel t₁.1 t₁.2.1 t₁.2.2))
        (extra05_capAIdx Qv _)).map (swarmParAttachingCoord sgn₁ h8_1 hb₁.2.1 hb₁.2.2 p₁) =
      (preparedCapBoundary (Qv.Q.transverseSurface (S1.parTorusLabel t₂.1 t₂.2.1 t₂.2.2))
        (extra05_capAIdx Qv _)).map (swarmParAttachingCoord sgn₂ h8_2 hb₂.2.1 hb₂.2.2 p₂)
    rw [hcoord]
    have hmap_eq : ∀ {l₁ l₂ : Qv.Q.S.κ} (_ : l₁ = l₂) (q : attachingRegion),
        (preparedCapBoundary (Qv.Q.transverseSurface l₁) (extra05_capAIdx Qv l₁)).map q =
          (preparedCapBoundary (Qv.Q.transverseSurface l₂) (extra05_capAIdx Qv l₂)).map q := by
      rintro l₁ _ rfl q; rfl
    exact hmap_eq hl _
  have hdisj : Disjoint ((S1.t t₁.1).torusMap t₁.2.1 '' modelPuncturedTorus4D)
      ((S1.t t₂.1).torusMap t₂.2.1 '' modelPuncturedTorus4D) := by
    by_cases hk : t₁.1 = t₂.1
    · rcases t₁ with ⟨k₁, ⟨j₁, hj₁⟩⟩; rcases t₂ with ⟨k₂, ⟨j₂, hj₂⟩⟩
      dsimp only at hk; subst hk
      have hjne : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
      exact (S1.t k₁).htor_pw hjne
    · refine (S1.stage1_pw hk).mono ?_ ?_
      · intro y hy; change y ∈ (S1.T t₁.1).stage.toThickened.thickening; rw [S1.stage1_thickening_eq t₁.1]; exact Or.inr (mem_iUnion.mpr ⟨t₁.2.1, hy⟩)
      · intro y hy; change y ∈ (S1.T t₂.1).stage.toThickened.thickening; rw [S1.stage1_thickening_eq t₂.1]; exact Or.inr (mem_iUnion.mpr ⟨t₂.2.1, hy⟩)
  exact Set.disjoint_left.mp hdisj
    ⟨torusBasisAMap p₁, s2bCollarOutPt_mem_model false p₁, rfl⟩
    ⟨torusBasisAMap p₂, s2bCollarOutPt_mem_model false p₂, hPt_eq.symm⟩

/-- Distinct Stage-1 parallel-branch attaching regions `x ≠ y` are pairwise disjoint. -/
theorem childALead_parBdry_pw_disj
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq} (hne : x ≠ y) :
    Disjoint (Set.range (s2bParBdry x).map) (Set.range (s2bParBdry y).map) :=
  s2b_parBdry_pw S1 (hG_eq := sep.hG_eq) hne

end ChildALeadParTorusGeom

/-! ## Section 2: Unconditional Case-A Base Clearance (`ChildALeadCaseABaseClear`) -/

section ChildALeadBaseClearSection

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
/-- Compactness helper: if `Z` is closed and disjoint from `C.disc.framing '' {‖p.1‖ = 1, ‖p.2‖ ≤ c}`,
then there exists `r_cl ∈ [max r_lo (3/4), 1)` with `C '' {r_cl ≤ ‖p.1‖, ‖p.2‖ ≤ c}` disjoint from `Z`. -/
lemma childALead_outerCollar_disj_closed_of_bdy_disj
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {Z : Set M} (hZ_cl : IsClosed Z)
    {r_lo c_bound : ℝ} (hrlo_lt1 : r_lo < 1)
    (hBdy : Disjoint (C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ = 1 ∧ ‖(p.2 : Euc 2)‖ ≤ c_bound}) Z) :
    ∃ r_cl : ℝ, max r_lo (3 / 4 : ℝ) ≤ r_cl ∧ r_cl < 1 ∧
      Disjoint (C.disc.framing '' {p : StandardHandle | r_cl ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ c_bound}) Z := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let K_att : Set StandardHandle := {p : StandardHandle | ‖(p.1 : Euc 2)‖ = 1 ∧ ‖(p.2 : Euc 2)‖ ≤ c_bound}
  have hKatt_cpt : IsCompact K_att :=
    ((isClosed_eq continuous_subtype_val.norm continuous_const).isCompact).prod
      ((isClosed_le continuous_subtype_val.norm continuous_const).isCompact)
  have hU_open : IsOpen (C.disc.framing ⁻¹' Zᶜ) := hZ_cl.isOpen_compl.preimage C.disc.framing.continuous
  have hKatt_U : K_att ⊆ C.disc.framing ⁻¹' Zᶜ := fun p hp hZ =>
    Set.disjoint_left.mp hBdy ⟨p, hp, rfl⟩ hZ
  obtain ⟨δ, hδ0, hδ_sub⟩ := hKatt_cpt.exists_thickening_subset_open hU_open hKatt_U
  let r_cl : ℝ := max (max r_lo (3 / 4 : ℝ)) (1 - δ / 2)
  refine ⟨r_cl, le_max_left _ _, max_lt (max_lt hrlo_lt1 (by norm_num)) (by linarith), ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩ hZ
  have hp_pos : 0 < ‖(p.1 : Euc 2)‖ := by
    have : (3 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := ((le_max_right r_lo (3 / 4)).trans (le_max_left _ _)).trans hp1
    linarith
  let u1 : ClosedD2 := ⟨‖(p.1 : Euc 2)‖⁻¹ • (p.1 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le),
      inv_mul_cancel₀ hp_pos.ne']⟩
  have hu1_n : ‖(u1 : Euc 2)‖ = 1 := by
    change ‖‖(p.1 : Euc 2)‖⁻¹ • (p.1 : Euc 2)‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le), inv_mul_cancel₀ hp_pos.ne']
  have hp_mem : p ∈ C.disc.framing ⁻¹' Zᶜ := by
    refine hδ_sub (Metric.mem_thickening_iff.mpr ⟨(u1, p.2), ⟨hu1_n, hp2⟩, ?_⟩)
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    change dist (p.1 : Euc 2) (‖(p.1 : Euc 2)‖⁻¹ • (p.1 : Euc 2)) < δ
    rw [dist_eq_norm, show (p.1 : Euc 2) - ‖(p.1 : Euc 2)‖⁻¹ • (p.1 : Euc 2) =
        (1 - ‖(p.1 : Euc 2)‖⁻¹) • (p.1 : Euc 2) by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
    have hle1 : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    have hinv_ge : 1 ≤ ‖(p.1 : Euc 2)‖⁻¹ := (one_le_inv₀ hp_pos).mpr hle1
    rw [abs_of_nonpos (by linarith)]
    have hmul : (‖(p.1 : Euc 2)‖⁻¹ - 1) * ‖(p.1 : Euc 2)‖ = 1 - ‖(p.1 : Euc 2)‖ := by
      rw [sub_mul, inv_mul_cancel₀ hp_pos.ne', one_mul]
    rw [show -(1 - ‖(p.1 : Euc 2)‖⁻¹) * ‖(p.1 : Euc 2)‖ = 1 - ‖(p.1 : Euc 2)‖ by linarith [hmul]]
    linarith [(le_max_right (max r_lo (3 / 4 : ℝ)) (1 - δ / 2)).trans hp1]
  exact hp_mem hZ

/-- Self-contained per-label Case-A clearance data built purely from compiled `sep` and `G`. -/
structure ChildALeadCaseABaseClear
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)) where
  r_near : Qv.Q.S.κ → ℝ
  δ_in : Qv.Q.S.κ → ℝ
  δ_cap : Qv.Q.S.κ → ℝ
  hr_near_ge : ∀ l, (3 / 4 : ℝ) ≤ r_near l
  hr_near_lt1 : ∀ l, r_near l < 1
  hδ_in_pos : ∀ l, 0 < δ_in l
  hδ_cap_bounds : ∀ l, 0 < δ_cap l ∧ δ_cap l ≤ 1 / 4
  hr_col_lt_near : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
    x.2.1.isRight = true → G.r_col x < r_near (r2bChildATargetLabel sep x)
  hδ_cap_lt_alpha : ∀ t : SwarmV5.SwarmStage1ParPunctureIdx S1,
    δ_cap (S1.parTorusLabel t.1 t.2.1 t.2.2) < 8 * S1.parTorusAlpha t.1 t.2.1 t.2.2
  hNear_MB1 : ∀ l m : Qv.Q.S.κ,
    Disjoint
      ((sep.M_B1 l).disc.framing '' {p : StandardHandle | r_near l ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4})
      ((sep.M_B1 m).disc.core '' {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ 1 / 2})
  hNear_self : ∀ l : Qv.Q.S.κ,
    Disjoint
      ((sep.M_B1 l).disc.framing '' {p : StandardHandle | r_near l ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4})
      ((sep.M_B1 l).disc.framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(q.2 : Euc 2)‖ ≤ δ_in l})
  hForG : ∀ (l : Qv.Q.S.κ) (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
    (r2bChildATargetLabel sep x ≠ l ∨ x.2.1.isRight = false) →
    Disjoint
      ((sep.M_B1 l).disc.framing '' {p : StandardHandle | r_near l ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4})
      (Set.range (G.C x).disc.core)
  hSameInG : ∀ (l : Qv.Q.S.κ) (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
    r2bChildATargetLabel sep x = l → x.2.1.isRight = true →
    Disjoint
      ((sep.M_B1 l).disc.framing '' {p : StandardHandle | r_near l ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4})
      ((G.C x).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ G.r_col x})
  hForeign_oppCollar : ∀ (y_opp z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
    y_opp.2.1.isRight = true → z ≠ y_opp →
    Disjoint
      ((G.C y_opp).disc.framing '' {p : StandardHandle | r_near (r2bChildATargetLabel sep y_opp) ≤ ‖(p.1 : Euc 2)‖})
      (Set.range (G.C z).disc.core ∪ Set.range (s2bParBdry z).map)

private lemma childALead_sameB_branches_finite
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) :
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq |
      r2bChildATargetLabel sep x = l ∧ x.2.1.isRight = true}.Finite := by
  have hInj : Set.InjOn s2bParBranchTorusIdx
      {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq |
        r2bChildATargetLabel sep x = l ∧ x.2.1.isRight = true} := by
    rintro ⟨k₁, ⟨j₁ | j₁, h₁⟩⟩ ⟨_, hr₁⟩ ⟨k₂, ⟨j₂ | j₂, h₂⟩⟩ ⟨_, hr₂⟩ hEq
    · simp at hr₁
    · simp at hr₁
    · simp at hr₂
    · have hk : k₁ = k₂ := congrArg Sigma.fst hEq
      subst hk
      have hj' : j₁.cast (sep.hG_eq k₁) = j₂.cast (sep.hG_eq k₁) :=
        congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hEq).2)
      have hj : j₁ = j₂ := Fin.ext (by simpa using congrArg Fin.val hj')
      subst hj; rfl
  exact ((S1.parTorus_finite_fiber l).subset (by
    rintro _ ⟨x, ⟨hlx, _⟩, rfl⟩; exact hlx)).of_finite_image hInj

set_option maxHeartbeats 1200000 in
private lemma childALead_G_core_outer_eval
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (w : ClosedD2) (hw_col : G.r_col z ≤ ‖(w : Euc 2)‖) (hw_half : (1 / 2 : ℝ) ≤ ‖(w : Euc 2)‖) :
    let t := s2bParBranchTorusIdx z
    let l := r2bChildATargetLabel sep z
    let α := S1.parTorusAlpha t.1 t.2.1 t.2.2
    let o : ℝ := if z.2.1.isRight then -(8 * α) else 8 * α
    ∃ q : StandardHandle,
      ‖(q.1 : Euc 2)‖ = ‖(w : Euc 2)‖ ∧
      (q.2 : Euc 2) = WithLp.toLp 2 ![(0 : ℝ), o] ∧
      (G.C z).disc.core w =
        (if z.2.1.isRight then (sep.M_B1 l).disc.framing q else (sep.M_A1 l).disc.framing q) := by
  dsimp only
  set t := s2bParBranchTorusIdx z
  set l := r2bChildATargetLabel sep z
  set α := S1.parTorusAlpha t.1 t.2.1 t.2.2
  set o : ℝ := if z.2.1.isRight then -(8 * α) else 8 * α
  have hb := S1.parTorus_bounds t.1 t.2.1 t.2.2
  have ho_le : |o| ≤ 1 / 2 := by
    dsimp only [o]
    cases z.2.1.isRight
    · simp only [Bool.false_eq_true, ↓reduceIte, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith [hb.1]
    · simp only [↓reduceIte, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith [hb.1]
  have hq2_n : ‖(WithLp.toLp 2 ![(0 : ℝ), o] : Euc 2)‖ ≤ 1 := by
    have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), o] : Euc 2)‖ ^ 2 = |o| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), o] : Euc 2), abs_nonneg o]
  let q : StandardHandle :=
    (⟨swarmPuncDiskDiffeo2D.toEquiv w.1, by
        rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp w.2⟩,
     ⟨WithLp.toLp 2 ![(0 : ℝ), o], mem_closedBall_zero_iff.mpr hq2_n⟩)
  refine ⟨q, by change ‖swarmPuncDiskDiffeo2D.toEquiv w.1‖ = _; rw [norm_swarmPuncDiskDiffeo2D], rfl, ?_⟩
  have hcol := r2b_C_opp_collar_eq_Mcap_parSubCap sep G z (w, ⟨0, mem_closedBall_self zero_le_one⟩) hw_col hw_half
  change (G.C z).disc.core w = _ at hcol
  have hpar : ∀ {K_obs : Set M} {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
      (sgnV1 : Bool) {off ρ : ℝ} (hoff : |off| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
      (hOffEq : off = o),
      (C.swarmParSubCap sgnV1 hoff hρ0 hρ).disc.framing (w, ⟨0, mem_closedBall_self zero_le_one⟩) =
        C.disc.framing q := by
    intro K_obs b C sgnV1 off ρ hoff hρ0 hρ hOffEq
    rw [← (C.swarmParSubCap sgnV1 hoff hρ0 hρ).disc.extMap_eq, ← C.disc.extMap_eq q]
    change C.disc.extMap (childA_A_par sgnV1 off ρ (handleToEuc4 (w, ⟨0, mem_closedBall_self zero_le_one⟩))) =
      C.disc.extMap (handleToEuc4 q)
    congr 1
    ext i; fin_cases i <;>
      simp [childA_A_par, handleToEuc4, euc2ProdToEuc4, euc4ToEuc2Prod, euc4FstCLM, euc4SndCLM,
        mkEuc2, mkEuc4, q, hOffEq]
  rw [hcol]
  cases hz : z.2.1.isRight
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hpar (sep.M_A1 l) _ _ _ _ (by simp [o, hz, α, t, s2bParBranchTorusIdx])
  · simp only [↓reduceIte]
    exact hpar (sep.M_B1 l) _ _ _ _ (by simp [o, hz, α, t, s2bParBranchTorusIdx])

set_option maxHeartbeats 2400000 in
/-- **Unconditional Existence of `ChildALeadCaseABaseClear`**:
Constructs per-label `(r_near, δ_in, δ_cap)` with ZERO uncompiled imports! -/
theorem childALead_exists_caseABaseClear
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)) :
    Nonempty (ChildALeadCaseABaseClear sep G) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  let Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  -- Step 1: Per-label `δ_cap l ∈ (0, 1/4]` strictly below `8 * α_t` for every `t` over `l`.
  let targFin (l : Qv.Q.S.κ) : Finset (SwarmV5.SwarmStage1ParPunctureIdx S1) :=
    (S1.parTorus_finite_fiber l).toFinset
  let δ_cap (l : Qv.Q.S.κ) : ℝ :=
    if hne : (targFin l).Nonempty then
      min (1 / 4 : ℝ) ((targFin l).inf' hne (fun t => 4 * S1.parTorusAlpha t.1 t.2.1 t.2.2))
    else 1 / 4
  have hδcap_b (l : Qv.Q.S.κ) : 0 < δ_cap l ∧ δ_cap l ≤ 1 / 4 := by
    dsimp only [δ_cap]
    split_ifs with hne
    · refine ⟨lt_min (by norm_num) ((Finset.lt_inf'_iff hne).mpr fun t _ => ?_), min_le_left _ _⟩
      linarith [(hClear.1 t).1]
    · norm_num
  have hδcap_lt (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :
      δ_cap (S1.parTorusLabel t.1 t.2.1 t.2.2) < 8 * S1.parTorusAlpha t.1 t.2.1 t.2.2 := by
    let l := S1.parTorusLabel t.1 t.2.1 t.2.2
    have ht : t ∈ targFin l := (S1.parTorus_finite_fiber l).mem_toFinset.mpr rfl
    have hne : (targFin l).Nonempty := ⟨t, ht⟩
    have hle : δ_cap l ≤ 4 * S1.parTorusAlpha t.1 t.2.1 t.2.2 := by
      dsimp only [δ_cap]; rw [dite_eq_left hne]
      exact (min_le_right _ _).trans (Finset.inf'_le (fun q => 4 * S1.parTorusAlpha q.1 q.2.1 q.2.2) ht)
    linarith [(hClear.1 t).1]
  -- Step 2: For each label `l`, build `r_near l` and `δ_in l` clearing inner cores & away `G.C` cores!
  have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
  have hLabel_ex (l : Qv.Q.S.κ) :
      ∃ (r_near δ_in : ℝ), (3 / 4 : ℝ) ≤ r_near ∧ r_near < 1 ∧ 0 < δ_in ∧
        (∀ x : Idx, r2bChildATargetLabel sep x = l → x.2.1.isRight = true → G.r_col x < r_near) ∧
        (∀ m : Qv.Q.S.κ,
          Disjoint
            ((sep.M_B1 l).disc.framing '' {p : StandardHandle | r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4})
            ((sep.M_B1 m).disc.core '' {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ 1 / 2})) ∧
        Disjoint
          ((sep.M_B1 l).disc.framing '' {p : StandardHandle | r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4})
          ((sep.M_B1 l).disc.framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(q.2 : Euc 2)‖ ≤ δ_in}) ∧
        (∀ x : Idx, (r2bChildATargetLabel sep x ≠ l ∨ x.2.1.isRight = false) →
          Disjoint
            ((sep.M_B1 l).disc.framing '' {p : StandardHandle | r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4})
            (Set.range (G.C x).disc.core)) ∧
        (∀ x : Idx, r2bChildATargetLabel sep x = l → x.2.1.isRight = true →
          Disjoint
            ((sep.M_B1 l).disc.framing '' {p : StandardHandle | r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4})
            ((G.C x).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ G.r_col x})) := by
    let F_same : Set Idx := {x : Idx | r2bChildATargetLabel sep x = l ∧ x.2.1.isRight = true}
    have hFsame_fin : F_same.Finite := childALead_sameB_branches_finite sep l
    let F_fin : Finset Idx := hFsame_fin.toFinset
    let r_col_max : ℝ :=
      if hne : F_fin.Nonempty then (F_fin.sup' hne G.r_col + 1) / 2 else 3 / 4
    have hrcol_lt1 : r_col_max < 1 := by
      dsimp only [r_col_max]
      split_ifs with hne
      · have hsup : F_fin.sup' hne G.r_col < 1 :=
          (Finset.sup'_lt_iff hne).mpr fun x _ => (G.hr_col x).2
        linarith
      · norm_num
    have hrcol_gt : ∀ x : Idx, r2bChildATargetLabel sep x = l → x.2.1.isRight = true → G.r_col x < r_col_max := by
      intro x hlx hrx
      have hx_mem : x ∈ F_fin := hFsame_fin.mem_toFinset.mpr ⟨hlx, hrx⟩
      have hne : F_fin.Nonempty := ⟨x, hx_mem⟩
      dsimp only [r_col_max]; rw [dite_eq_left hne]
      have hle : G.r_col x ≤ F_fin.sup' hne G.r_col := Finset.le_sup' G.r_col hx_mem
      have hsup : F_fin.sup' hne G.r_col < 1 := (Finset.sup'_lt_iff hne).mpr fun y _ => (G.hr_col y).2
      linarith
    -- Build `δ_in > 0` for `M_B1 l` inner core tube avoiding `v0AllCapBdy Qv`.
    let K58 : Set ClosedD2 := {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 5 / 8}
    have hK58_cpt : IsCompact K58 := (isClosed_le continuous_subtype_val.norm continuous_const).isCompact
    obtain ⟨δ_in, hδin0, _, hMB_in_bdy⟩ :=
      r2b_smoothCap_tube_disj_closed (sep.M_B1 l) hK58_cpt (v0AllCapBdy_isClosed Qv) (r2b_MB1_inner58_clear_capBdy sep l)
    -- Assemble closed obstacle `Z_all` avoided by `(sep.M_B1 l) '' {‖p.1‖ = 1, ‖p.2‖ ≤ 3/4}`!
    let Z_MB_in : Set M := ⋃ m : Qv.Q.S.κ, (sep.M_B1 m).disc.core '' {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ 1 / 2}
    have hZMBin_cl : IsClosed Z_MB_in :=
      ((extra05E_sep_MB1_lf sep).subset fun m =>
        (Set.image_subset_range _ _).trans (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
        fun m => ((isClosed_le continuous_subtype_val.norm continuous_const).isCompact.image
          (sep.M_B1 m).disc.core.continuous).isClosed
    let Z_self_in : Set M :=
      (sep.M_B1 l).disc.framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(q.2 : Euc 2)‖ ≤ δ_in}
    have hZself_cl : IsClosed Z_self_in :=
      (((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
        (isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const)).isCompact.image
        (sep.M_B1 l).disc.framing.continuous).isClosed
    let Z_G_part (x : Idx) : Set M :=
      if x ∈ F_same then (G.C x).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ G.r_col x}
      else Set.range (G.C x).disc.core
    let Z_G_away : Set M := ⋃ x : Idx, Z_G_part x
    have hZG_cl : IsClosed Z_G_away := by
      refine (G.lf.subset fun x => ?_).isClosed_iUnion fun x => ?_
      · dsimp only [Z_G_part]; split_ifs
        · exact (Set.image_subset_range _ _).trans (G.C x).disc.range_core_subset
        · exact (G.C x).disc.range_core_subset
      · dsimp only [Z_G_part]; split_ifs
        · exact ((isClosed_le continuous_subtype_val.norm continuous_const).isCompact.image
            (G.C x).disc.core.continuous).isClosed
        · exact (isCompact_range (G.C x).disc.core.continuous).isClosed
    have hBdy_sub_all : (sep.M_B1 l).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ = 1 ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4} ⊆
        v0AllCapBdy Qv := by
      rintro _ ⟨p, ⟨hp1, _⟩, rfl⟩
      let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
      rw [(sep.M_B1 l).disc.agrees_boundary pa]
      exact mem_iUnion.mpr ⟨l, Or.inr ⟨pa, rfl⟩⟩
    have hBdy_sub_Zopen : (sep.M_B1 l).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ = 1 ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4} ⊆
        extra05E_sub25_Zopen Qv S1 :=
      hBdy_sub_all.trans (subset_union_right.trans (subset_union_left.trans
        (subset_union_right.trans subset_union_left)))
    have hBdy_disj : Disjoint
        ((sep.M_B1 l).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ = 1 ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4})
        (Z_MB_in ∪ Z_self_in ∪ Z_G_away) := by
      refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
      · refine disjoint_iUnion_right.mpr fun m => ?_
        exact ((r2b_MB1_inner58_clear_capBdy sep m).mono
          (Set.image_mono fun (w : ClosedD2) (hw : ‖(w : Euc 2)‖ ≤ 1 / 2) => show ‖(w : Euc 2)‖ ≤ 5 / 8 by linarith)
          hBdy_sub_all).symm
      · exact (hMB_in_bdy.mono
          (Set.image_mono fun (q : StandardHandle) (hq : ‖(q.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(q.2 : Euc 2)‖ ≤ δ_in) =>
            show ‖(q.1 : Euc 2)‖ ≤ 5 / 8 ∧ ‖(q.2 : Euc 2)‖ ≤ δ_in from ⟨by linarith [hq.1], hq.2⟩)
          hBdy_sub_all).symm
      · refine disjoint_iUnion_right.mpr fun x => ?_
        rw [Set.disjoint_left]
        rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩ hxmem
        have hp_zopen : (sep.M_B1 l).disc.framing p ∈ extra05E_sub25_Zopen Qv S1 :=
          hBdy_sub_Zopen ⟨p, ⟨hp1, hp2⟩, rfl⟩
        have hp_half : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := by linarith
        dsimp only [Z_G_part] at hxmem
        split_ifs at hxmem with hxs
        · rcases hxmem with ⟨u, hu_le, huEq⟩
          have hu_open : (u : Euc 2) ∈ OpenD2 := mem_ball_zero_iff.mpr (hu_le.trans_lt (G.hr_col x).2)
          exact G.open_disj x u hu_open (huEq ▸ hp_zopen)
        · rcases hxmem with ⟨u, huEq⟩
          by_cases hu_lt : ‖(u : Euc 2)‖ < 1
          · exact G.open_disj x u (mem_ball_zero_iff.mpr hu_lt) (huEq ▸ hp_zopen)
          · have hu1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt hu_lt)
            have hu_col : G.r_col x ≤ ‖(u : Euc 2)‖ := (G.hr_col x).2.le.trans_eq hu1.symm
            have hu_half : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ := by linarith
            obtain ⟨q, hq1, _, hGq⟩ := childALead_G_core_outer_eval sep G x u hu_col hu_half
            have hq_half : (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖ := by linarith
            set lx := r2bChildATargetLabel sep x
            by_cases hll : lx = l
            · have hxr : x.2.1.isRight = false :=
                Bool.eq_false_iff.mpr fun hrt => hxs ⟨hll, hrt⟩
              have hInA : (G.C x).disc.core u ∈
                  (outCaps.toF3S2.clean.capA l).disc.framing '' {q' : StandardHandle | 1 / 2 ≤ ‖(q'.1 : Euc 2)‖} := by
                rw [hGq]; simp only [hxr, Bool.false_eq_true, ↓reduceIte]
                rw [hll, sep.hMA1_collar l q hq_half]
                exact ⟨q, hq_half, rfl⟩
              have hInB : (sep.M_B1 l).disc.framing p ∈ Set.range (outCaps.toF3S2.clean.capB l).disc.framing := by
                rw [sep.validMB1.hCollar l p hp_half, ← outCaps.toF3S2.clean.capB_outer_eq l p hp_half]
                exact ⟨p, rfl⟩
              exact Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_ownCapB l) (huEq ▸ hInA) hInB
            · have hInB : (sep.M_B1 l).disc.framing p ∈ (Qv.Q.cornerChart l).chart.imgBall := by
                rw [sep.validMB1.hCollar l p hp_half]
                exact (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
                  ⟨_, h24 (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩), rfl⟩
              have hInX : (G.C x).disc.core u ∈ (Qv.Q.cornerChart lx).chart.imgBall := by
                rw [hGq]
                cases hxr : x.2.1.isRight
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [sep.hMA1_collar lx q hq_half]
                  exact outCaps.toF3S2.capA_outer_mem_imgBall lx q hq_half
                · simp only [↓reduceIte]
                  rw [sep.validMB1.hCollar lx q hq_half]
                  exact (Qv.Q.cornerChart lx).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart lx).scale_four.le
                    ⟨_, h24 (swarmModelMeridianB_framing_subset_ball2 ⟨q, rfl⟩), rfl⟩
              exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hll) (huEq ▸ hInX) hInB
    obtain ⟨r_near, hrn_ge, hrn_lt1, hrn_disj⟩ :=
      childALead_outerCollar_disj_closed_of_bdy_disj (sep.M_B1 l)
        ((hZMBin_cl.union hZself_cl).union hZG_cl) hrcol_lt1 hBdy_disj
    refine ⟨r_near, δ_in, (le_max_right _ _).trans hrn_ge, hrn_lt1, hδin0,
      fun x hlx hrx => (hrcol_gt x hlx hrx).trans_le ((le_max_left _ _).trans hrn_ge),
      fun m => hrn_disj.mono_right ((Set.subset_iUnion (fun m' => (sep.M_B1 m').disc.core '' {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ 1 / 2}) m).trans
        (subset_union_left.trans subset_union_left)),
      hrn_disj.mono_right (subset_union_right.trans subset_union_left),
      fun x hfor => hrn_disj.mono_right ?_,
      fun x hlx hrx => hrn_disj.mono_right ?_⟩
    · refine ((?_ : Set.range (G.C x).disc.core ⊆ Z_G_part x).trans
        (Set.subset_iUnion Z_G_part x)).trans subset_union_right
      have hnot : x ∉ F_same := fun ⟨hl, hr⟩ => hfor.elim (fun h => h hl) (fun h => by rw [hr] at h; exact Bool.false_ne_true h.symm)
      dsimp only [Z_G_part]; rw [ite_eq_right hnot]
    · refine ((?_ : (G.C x).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ G.r_col x} ⊆ Z_G_part x).trans
        (Set.subset_iUnion Z_G_part x)).trans subset_union_right
      dsimp only [Z_G_part]; rw [ite_eq_left ⟨hlx, hrx⟩]
  choose r_near δ_in hrn_ge hrn_lt1 hδin0 hrcol_lt hNear_MB hNear_self hForG hSameInG using hLabel_ex
  -- Step 3: Prove `hForeign_oppCollar` using `hForG`, `hSameInG`, `childALead_parTorus_alpha_gap`, and `childALead_parBdry_pw_disj`!
  have hForeign_oppCollar : ∀ (y_opp z : Idx), y_opp.2.1.isRight = true → z ≠ y_opp →
      Disjoint
        ((G.C y_opp).disc.framing '' {p : StandardHandle | r_near (r2bChildATargetLabel sep y_opp) ≤ ‖(p.1 : Euc 2)‖})
        (Set.range (G.C z).disc.core ∪ Set.range (s2bParBdry z).map) := by
    intro y_opp z hyR hzy
    set l := r2bChildATargetLabel sep y_opp
    set ty := s2bParBranchTorusIdx y_opp
    set αy := S1.parTorusAlpha ty.1 ty.2.1 ty.2.2
    set ρy := S1.parTorusRho ty.1 ty.2.1 ty.2.2
    set sgny := S1.parTorusSgn ty.1 ty.2.1 ty.2.2
    have hby := S1.parTorus_bounds ty.1 ty.2.1 ty.2.2
    have hρy0 : 0 < ρy := hby.2.1
    have hEval_y (p : StandardHandle) (hp : r_near l ≤ ‖(p.1 : Euc 2)‖) :
        ∃ qy : StandardHandle,
          ‖(qy.1 : Euc 2)‖ = ‖(p.1 : Euc 2)‖ ∧
          ‖(qy.2 : Euc 2)‖ ≤ 3 / 4 ∧
          |(qy.2 : Euc 2) 1 - (-(8 * αy))| ≤ ρy ∧
          (G.C y_opp).disc.framing p = (sep.M_B1 l).disc.framing qy := by
      have hp_col : G.r_col y_opp ≤ ‖(p.1 : Euc 2)‖ := (hrcol_lt l y_opp rfl hyR).le.trans hp
      have hp_half : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := by linarith [hrn_ge l]
      have hcol := r2b_C_opp_collar_eq_Mcap_parSubCap sep G y_opp p hp_col hp_half
      simp only [hyR, ↓reduceIte] at hcol
      let v2 : Euc 2 := WithLp.toLp 2 ![ρy * (p.2 : Euc 2) 0, -(8 * αy) + (if sgny then -ρy else ρy) * (p.2 : Euc 2) 1]
      have hv2_norm : ‖v2‖ ≤ 3 / 4 := by
        have hp20 : |(p.2 : Euc 2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp p.2.2)
        have hp21 : |(p.2 : Euc 2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans (mem_closedBall_zero_iff.mp p.2.2)
        have h0 : |ρy * (p.2 : Euc 2) 0| ≤ 1 / 16 := by rw [abs_mul, abs_of_pos hρy0]; nlinarith [hby.2.2]
        have h1 : |-(8 * αy) + (if sgny then -ρy else ρy) * (p.2 : Euc 2) 1| ≤ 5 / 8 := by
          have ht := abs_add_le (-(8 * αy)) ((if sgny then -ρy else ρy) * (p.2 : Euc 2) 1)
          have hs : |(if sgny then -ρy else ρy) * (p.2 : Euc 2) 1| ≤ ρy := by
            rw [abs_mul]; cases sgny
            · simp only [Bool.false_eq_true, ↓reduceIte, abs_of_pos hρy0]; nlinarith [hρy0]
            · simp only [↓reduceIte, abs_neg, abs_of_pos hρy0]; nlinarith [hρy0]
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at ht
          linarith [hby.1, hby.2.2]
        have hsq : ‖v2‖ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [v2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
          nlinarith [abs_nonneg (ρy * (p.2 : Euc 2) 0),
            abs_nonneg (-(8 * αy) + (if sgny then -ρy else ρy) * (p.2 : Euc 2) 1)]
        nlinarith [norm_nonneg v2]
      let qy : StandardHandle :=
        (⟨swarmPuncDiskDiffeo2D.toEquiv p.1.1, by
            rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp p.1.2⟩,
         ⟨v2, mem_closedBall_zero_iff.mpr (hv2_norm.trans (by norm_num))⟩)
      refine ⟨qy, by change ‖swarmPuncDiskDiffeo2D.toEquiv p.1.1‖ = _; rw [norm_swarmPuncDiskDiffeo2D],
        hv2_norm, ?_, ?_⟩
      · change |(-(8 * αy) + (if sgny then -ρy else ρy) * (p.2 : Euc 2) 1) - (-(8 * αy))| ≤ ρy
        rw [add_sub_cancel_left, abs_mul]
        have hp21 : |(p.2 : Euc 2) 1| ≤ 1 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans (mem_closedBall_zero_iff.mp p.2.2)
        cases sgny
        · simp only [Bool.false_eq_true, ↓reduceIte, abs_of_pos hρy0]; nlinarith [hρy0]
        · simp only [↓reduceIte, abs_neg, abs_of_pos hρy0]; nlinarith [hρy0]
      · rw [hcol]
        change ((sep.M_B1 l).swarmParSubCap sgny _ _ _).disc.framing p = (sep.M_B1 l).disc.framing qy
        rw [← ((sep.M_B1 l).swarmParSubCap _ _ _ _).disc.extMap_eq p, ← (sep.M_B1 l).disc.extMap_eq qy]
        change (sep.M_B1 l).disc.extMap (childA_A_par sgny (-(8 * αy)) ρy (handleToEuc4 p)) =
          (sep.M_B1 l).disc.extMap (handleToEuc4 qy)
        congr 1; ext i; fin_cases i <;>
          simp [childA_A_par, handleToEuc4, euc2ProdToEuc4, euc4ToEuc2Prod, euc4FstCLM, euc4SndCLM,
            mkEuc2, mkEuc4, qy, v2]
    refine Disjoint.union_right ?_ ?_
    · -- Core of `G.C z` (`z ≠ y_opp`)
      rw [Set.disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ ⟨u, huEq⟩
      have hp_ge : r_near l ≤ ‖(p.1 : Euc 2)‖ := hp
      obtain ⟨qy, hqy1, hqy2, hqy_band, hEq_y⟩ := hEval_y p hp_ge
      have hqy_mem : (sep.M_B1 l).disc.framing qy ∈
          (sep.M_B1 l).disc.framing '' {q : StandardHandle | r_near l ≤ ‖(q.1 : Euc 2)‖ ∧ ‖(q.2 : Euc 2)‖ ≤ 3 / 4} :=
        ⟨qy, ⟨hqy1.symm ▸ hp_ge, hqy2⟩, rfl⟩
      by_cases hMatch : r2bChildATargetLabel sep z = l ∧ z.2.1.isRight = true
      · by_cases hu_col : ‖(u : Euc 2)‖ ≤ G.r_col z
        · exact Set.disjoint_left.mp (hSameInG l z hMatch.1 hMatch.2) hqy_mem ⟨u, hu_col, huEq.trans hEq_y⟩
        · push Not at hu_col
          have hu_half : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ := (G.hr_col z).1.trans hu_col.le
          obtain ⟨qz, hqz1, hqz2, hGz⟩ := childALead_G_core_outer_eval sep G z u hu_col.le hu_half
          simp only [hMatch.2, ↓reduceIte] at hGz
          rw [hMatch.1] at hGz
          have hq_eq : qz = qy := r2b_10a_Mopp_outer_inj sep l false
            (by linarith) (by linarith [hrn_ge l, hqy1, hp_ge]) (fun h => Bool.false_ne_true h |>.elim)
            (fun h => Bool.false_ne_true h |>.elim) (hGz.symm.trans (huEq.trans hEq_y))
          have htz_ne : s2bParBranchTorusIdx z ≠ ty := fun ht => hzy (by
            rcases z with ⟨kz, ⟨jz | jz, hz⟩⟩ <;> rcases y_opp with ⟨ky, ⟨jy | jy, hy⟩⟩
            · simp at hMatch
            · simp at hMatch
            · simp at hyR
            · have hk : kz = ky := congrArg Sigma.fst ht; subst hk
              have hj' : jz.cast (sep.hG_eq kz) = jy.cast (sep.hG_eq kz) :=
                congrArg Subtype.val (eq_of_heq (Sigma.mk.inj ht).2)
              have hj : jz = jy := Fin.ext (by simpa using congrArg Fin.val hj')
              subst hj; rfl)
          have hgap := childALead_parTorus_alpha_gap S1 htz_ne hMatch.1
          have h1_eq : (qy.2 : Euc 2) 1 = -(8 * S1.parTorusAlpha (s2bParBranchTorusIdx z).1
              (s2bParBranchTorusIdx z).2.1 (s2bParBranchTorusIdx z).2.2) := by
            rw [← hq_eq, hqz2]; simp [hMatch.2]
          rw [h1_eq] at hqy_band
          have habs : |-(8 * S1.parTorusAlpha (s2bParBranchTorusIdx z).1
              (s2bParBranchTorusIdx z).2.1 (s2bParBranchTorusIdx z).2.2) - -(8 * αy)| =
              |8 * S1.parTorusAlpha (s2bParBranchTorusIdx z).1
                (s2bParBranchTorusIdx z).2.1 (s2bParBranchTorusIdx z).2.2 - 8 * αy| := by
            rw [show -(8 * S1.parTorusAlpha (s2bParBranchTorusIdx z).1
              (s2bParBranchTorusIdx z).2.1 (s2bParBranchTorusIdx z).2.2) - -(8 * αy) =
              -(8 * S1.parTorusAlpha (s2bParBranchTorusIdx z).1
                (s2bParBranchTorusIdx z).2.1 (s2bParBranchTorusIdx z).2.2 - 8 * αy) by ring, abs_neg]
          rw [habs] at hqy_band
          have hρz0 : 0 < S1.parTorusRho (s2bParBranchTorusIdx z).1 (s2bParBranchTorusIdx z).2.1
              (s2bParBranchTorusIdx z).2.2 := (S1.parTorus_bounds _ _ _).2.1
          linarith
      · have hFor : r2bChildATargetLabel sep z ≠ l ∨ z.2.1.isRight = false := by
          by_cases hl : r2bChildATargetLabel sep z = l
          · right; exact Bool.eq_false_iff.mpr fun hR => hMatch ⟨hl, hR⟩
          · exact Or.inl hl
        exact Set.disjoint_left.mp (hForG l z hFor) hqy_mem ⟨u, huEq.trans hEq_y⟩
    · -- Attaching region `s2bParBdry z` (`z ≠ y_opp`)
      rw [Set.disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ hzBdy
      have hp_ge : r_near l ≤ ‖(p.1 : Euc 2)‖ := hp
      by_cases hp1 : ‖(p.1 : Euc 2)‖ = 1
      · let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        exact Set.disjoint_left.mp (s2b_parBdry_pw S1 (hG_eq := sep.hG_eq) hzy.symm)
          ⟨pa, ((G.C y_opp).disc.agrees_boundary pa).symm⟩ hzBdy
      · have hp_lt1 : ‖(p.1 : Euc 2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) hp1
        obtain ⟨qy, hqy1, _, _, hEq_y⟩ := hEval_y p hp_ge
        have hStage : (G.C y_opp).disc.framing p ∈ (S1.T z.1).stage.toThickened.thickening := by
          rcases z with ⟨kz, ⟨jz | jz, hz⟩⟩
          · exact (S1.T kz).stage.toThickened.basisA_subset jz hzBdy
          · exact (S1.T kz).stage.toThickened.basisB_subset jz hzBdy
        rw [hEq_y] at hStage
        exact (r2b_10a_Mopp_outerOpen_clear_stage1_and_ext hClear sep l false qy
          (by linarith [hrn_ge l, hqy1, hp_ge]) (mem_ball_zero_iff.mpr (hqy1.symm ▸ hp_lt1))).1 z.1 hStage
  exact ⟨{
    r_near := r_near, δ_in := δ_in, δ_cap := δ_cap
    hr_near_ge := hrn_ge, hr_near_lt1 := hrn_lt1
    hδ_in_pos := hδin0, hδ_cap_bounds := hδcap_b
    hr_col_lt_near := fun x hR => hrcol_lt _ x rfl hR, hδ_cap_lt_alpha := hδcap_lt
    hNear_MB1 := hNear_MB, hNear_self := hNear_self
    hForG := hForG, hSameInG := hSameInG
    hForeign_oppCollar := hForeign_oppCollar
  }⟩

end ChildALeadBaseClearSection

/-! ## Section 3: Universal Closed Case-A Corridor & Foreign-OppCollar Pre-Thinning -/

section ChildALeadUniversalCorridor

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Single-label Case-A universal `C`-curve corridor inside `sep.M_B1 l`:
`{r_lo ≤ ‖p.1‖ ≤ r_hi, ‖p.2‖ ≤ 3/4, η₀ ≤ p.2 0 ∨ |p.2 1| ≤ δ_cap}`. -/
def childALead_caseA_labelCorridor
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) (r_lo r_hi η₀ δ_cap : ℝ) : Set M :=
  (sep.M_B1 l).disc.framing ''
    {p : StandardHandle |
      r_lo ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_hi ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4 ∧
      (η₀ ≤ (p.2 : Euc 2) 0 ∨ |(p.2 : Euc 2) 1| ≤ δ_cap)}

/-- Global Case-A universal `C`-curve corridor union across all labels `l : Qv.Q.S.κ`. -/
def childALead_caseA_globalCorridor
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (r_lo r_hi η₀ δ_cap : Qv.Q.S.κ → ℝ) : Set M :=
  ⋃ l : Qv.Q.S.κ, childALead_caseA_labelCorridor sep l (r_lo l) (r_hi l) (η₀ l) (δ_cap l)

lemma childALead_caseA_labelCorridor_isCompact
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) (r_lo r_hi η₀ δ_cap : ℝ) :
    IsCompact (childALead_caseA_labelCorridor sep l r_lo r_hi η₀ δ_cap) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  have hcl : IsClosed {p : StandardHandle |
      r_lo ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_hi ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4 ∧
      (η₀ ≤ (p.2 : Euc 2) 0 ∨ |(p.2 : Euc 2) 1| ≤ δ_cap)} := by
    refine ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
      ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
        ((isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const).inter ?_)))
    exact (isClosed_le continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp continuous_snd))).union
      (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)).abs) continuous_const)
  exact hcl.isCompact.image (sep.M_B1 l).disc.framing.continuous

lemma childALead_caseA_globalCorridor_isClosed
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (r_lo r_hi η₀ δ_cap : Qv.Q.S.κ → ℝ) :
    IsClosed (childALead_caseA_globalCorridor sep r_lo r_hi η₀ δ_cap) := by
  have hlf : LocallyFinite fun l : Qv.Q.S.κ =>
      childALead_caseA_labelCorridor sep l (r_lo l) (r_hi l) (η₀ l) (δ_cap l) :=
    (s2b_sep_MB1_lf sep).subset fun l => Set.image_subset_range _ _
  exact hlf.isClosed_iUnion fun l => (childALead_caseA_labelCorridor_isCompact sep l _ _ _ _).isClosed

/-- **Unconditional Stage-1 Clearance of `childALead_caseA_globalCorridor`**. -/
theorem childALead_caseA_globalCorridor_disj_stage1
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hS1_clear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    {r_lo r_hi η₀ δ_cap : Qv.Q.S.κ → ℝ}
    (hrlo : ∀ l, (1 / 2 : ℝ) ≤ r_lo l) (hrhi : ∀ l, r_hi l < 1)
    (k : Qv.Q.S.κ) :
    Disjoint (childALead_caseA_globalCorridor sep r_lo r_hi η₀ δ_cap)
      (S1.T k).stage.toThickened.thickening := by
  refine disjoint_iUnion_left.mpr fun l => ?_
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩
  exact (r2b_10a_Mopp_outerOpen_clear_stage1_and_ext hS1_clear sep l false p
    ((hrlo l).trans hp.1) (mem_ball_zero_iff.mpr (hp.2.1.trans_lt (hrhi l)))).1 k

/-- **Unconditional Generic Core-Seam Clearance of `childALead_caseA_globalCorridor`**. -/
theorem childALead_caseA_globalCorridor_disj_genericCoreSeam
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hS1_clear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (BC : ChildALeadCaseABaseClear sep G)
    {r_lo r_hi η₀ δ_cap : Qv.Q.S.κ → ℝ}
    (hrlo : ∀ l, BC.r_near l ≤ r_lo l) (hrhi : ∀ l, r_hi l < 1)
    (hη0 : ∀ l, 0 < η₀ l) (hδcap : ∀ l, δ_cap l ≤ BC.δ_cap l) :
    Disjoint (childALead_caseA_globalCorridor sep r_lo r_hi η₀ δ_cap)
      (cdxUltra25_genericCoreSeamUnion G) := by
  have hrlo_half : ∀ l, (1 / 2 : ℝ) ≤ r_lo l := fun l =>
    (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4).trans ((BC.hr_near_ge l).trans (hrlo l))
  have hStage := childALead_caseA_globalCorridor_disj_stage1 hS1_clear sep
    (η₀ := η₀) (δ_cap := δ_cap) hrlo_half hrhi
  rw [Set.disjoint_left]
  intro y hyZ hyG
  rcases mem_iUnion.mp hyG with ⟨x, hxCore | hxSeam⟩
  · rcases mem_iUnion.mp hyZ with ⟨l, p, hp, rfl⟩
    rcases hxCore with ⟨u, huEq⟩
    by_cases hMatch : r2bChildATargetLabel sep x = l ∧ x.2.1.isRight = true
    · rcases hMatch with ⟨hl_eq, hR_eq⟩
      by_cases hu_col : ‖(u : Euc 2)‖ ≤ G.r_col x
      · exact Set.disjoint_left.mp (BC.hSameInG l x hl_eq hR_eq)
          ⟨p, ⟨(hrlo l).trans hp.1, hp.2.2.1⟩, rfl⟩ ⟨u, hu_col, huEq⟩
      · push Not at hu_col
        have hu_half : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ := (G.hr_col x).1.trans hu_col.le
        obtain ⟨q, hq1, hq2, hGq⟩ := childALead_G_core_outer_eval sep G x u hu_col.le hu_half
        simp only [hR_eq, ↓reduceIte] at hGq
        rw [hl_eq] at hGq
        have hqp : q = p := r2b_10a_Mopp_outer_inj sep l false (by linarith) ((hrlo_half l).trans hp.1)
          (fun h => Bool.false_ne_true h |>.elim) (fun h => Bool.false_ne_true h |>.elim)
          (hGq.symm.trans huEq)
        have hp2_0 : (p.2 : Euc 2) 0 = 0 := by
          have := congrArg (fun z : StandardHandle => (z.2 : Euc 2) 0) hqp.symm
          rw [this, hq2]; simp
        have hp2_1 : (p.2 : Euc 2) 1 = -(8 * S1.parTorusAlpha (s2bParBranchTorusIdx x).1
            (s2bParBranchTorusIdx x).2.1 (s2bParBranchTorusIdx x).2.2) := by
          have := congrArg (fun z : StandardHandle => (z.2 : Euc 2) 1) hqp.symm
          rw [this, hq2]; simp [hR_eq]
        rcases hp.2.2.2 with h0ge | h1le
        · rw [hp2_0] at h0ge; linarith [hη0 l]
        · have hα_pos : 0 < S1.parTorusAlpha (s2bParBranchTorusIdx x).1
              (s2bParBranchTorusIdx x).2.1 (s2bParBranchTorusIdx x).2.2 := (hS1_clear.1 _).1
          rw [hp2_1, abs_neg, abs_of_pos (by linarith)] at h1le
          have hlt := BC.hδ_cap_lt_alpha (s2bParBranchTorusIdx x)
          change BC.δ_cap (r2bChildATargetLabel sep x) < _ at hlt
          rw [hl_eq] at hlt
          linarith [hδcap l]
    · have hFor : r2bChildATargetLabel sep x ≠ l ∨ x.2.1.isRight = false := by
        by_cases hl : r2bChildATargetLabel sep x = l
        · right; exact Bool.eq_false_iff.mpr fun hR => hMatch ⟨hl, hR⟩
        · exact Or.inl hl
      exact Set.disjoint_left.mp (BC.hForG l x hFor)
        ⟨p, ⟨(hrlo l).trans hp.1, hp.2.2.1⟩, rfl⟩ ⟨u, huEq⟩
  · have hSeam_sub : y ∈ (S1.T x.1).stage.toThickened.thickening := by
      rcases x with ⟨k, ⟨j | j, hpar⟩⟩
      · exact (S1.T k).stage.toThickened.basisA_subset j hxSeam
      · exact (S1.T k).stage.toThickened.basisB_subset j hxSeam
    exact Set.disjoint_left.mp (hStage x.1) hyZ hSeam_sub

set_option maxHeartbeats 2400000 in
/-- **Foreign-OppCollar Generic Pre-Thinning (`childALead_prethin_generic_disj_foreign_oppCollar`)**:
Simultaneously thins every generic cap `G.C z` off the locally-finite closed union of ALL OTHER
Case-A opposite collars `(G.C y_opp) '' {BC.r_near l ≤ ‖p.1‖}` (`y_opp ≠ z, y_opp.2.1.isRight = true`),
preserving every core map and `Sel` identically!
Every foreign kept base `Base(z)` (`z ≠ y_opp`) AND every Case-A finger neck `K_neck(q)` (since
`(Sel.partner q).1.2.1.isRight = false ≠ true`) automatically clears `(G.C y_opp) '' {BC.r_near l ≤ ‖p.1‖}`
ALL THE WAY TO `‖p.1‖ = 1`! -/
theorem childALead_prethin_generic_disj_foreign_oppCollar
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (BC : ChildALeadCaseABaseClear sep G) :
    ∃ G₁ : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep),
      (∀ x, G.r_col x ≤ G₁.r_col x) ∧
      (∀ x, (G₁.C x).disc.core = (G.C x).disc.core) ∧
      (∀ x, discCoreMap4D (G₁.C x).disc = discCoreMap4D (G.C x).disc) ∧
      (∀ x, Set.range (G₁.C x).disc.framing ⊆ Set.range (G.C x).disc.framing) ∧
      (∀ y_opp z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        y_opp.2.1.isRight = true → z ≠ y_opp →
        Disjoint (Set.range (G₁.C z).disc.framing)
          ((G.C y_opp).disc.framing '' {p : StandardHandle | BC.r_near (r2bChildATargetLabel sep y_opp) ≤ ‖(p.1 : Euc 2)‖})) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  let I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  let K_opp (y : I) : Set M :=
    if y.2.1.isRight = true then
      (G.C y).disc.framing '' {p : StandardHandle | BC.r_near (r2bChildATargetLabel sep y) ≤ ‖(p.1 : Euc 2)‖}
    else ∅
  have hKopp_cl (y : I) : IsClosed (K_opp y) := by
    dsimp only [K_opp]; split_ifs
    · exact (((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact).image
        (G.C y).disc.framing.continuous).isClosed
    · exact isClosed_empty
  have hKopp_sub (y : I) : K_opp y ⊆ Set.range (G.C y).disc.framing := by
    dsimp only [K_opp]; split_ifs
    · exact Set.image_subset_range _ _
    · exact empty_subset _
  let Z_for (z : I) : Set M := ⋃ y : {y : I // y ≠ z}, K_opp y.1
  have hZfor_cl (z : I) : IsClosed (Z_for z) :=
    ((G.lf.subset hKopp_sub).comp_injective Subtype.val_injective).isClosed_iUnion fun y => hKopp_cl y.1
  have hh (z : I) :
      ∃ C : SmoothCap4D (s2bParBdry z), ∃ a : ℝ,
        G.r_col z ≤ a ∧ a < 1 ∧
        C.disc.core = (G.C z).disc.core ∧
        discCoreMap4D C.disc = discCoreMap4D (G.C z).disc ∧
        Set.range C.disc.framing ⊆ Set.range (G.C z).disc.framing ∧
        (∀ p : StandardHandle, a ≤ ‖(p.1 : Euc 2)‖ → C.disc.framing p = (G.C z).disc.framing p) ∧
        Disjoint (Set.range C.disc.framing) (Z_for z) := by
    have hCore : Disjoint ((G.C z).disc.core '' (Set.univ : Set ClosedD2)) (Z_for z) := by
      refine disjoint_iUnion_right.mpr fun ⟨y, hyz⟩ => ?_
      dsimp only [K_opp]; split_ifs with hyR
      · exact (BC.hForeign_oppCollar y z hyR hyz.symm).symm.mono_left
          ((Set.image_subset_range _ _).trans subset_union_left)
      · exact disjoint_empty _
    have hBdy : Disjoint (Set.range (s2bParBdry z).map) (Z_for z) := by
      refine disjoint_iUnion_right.mpr fun ⟨y, hyz⟩ => ?_
      dsimp only [K_opp]; split_ifs with hyR
      · exact (BC.hForeign_oppCollar y z hyR hyz.symm).symm.mono_left subset_union_right
      · exact disjoint_empty _
    obtain ⟨a, ρ, ha, ha1, hρ, hρ1, hThin⟩ :=
      s2b_exists_thinNormal_disj_closed (G.C z) isClosed_univ (hZfor_cl z) hCore hBdy
    have ha0 : 0 < a := by linarith
    let C := (G.C z).thinNormal hρ hρ1 ha0 ha1
    let t := max (G.r_col z) ((1 + a) / 2)
    refine ⟨C, t, le_max_left _ _, max_lt (G.hr_col z).2 (by linarith),
      ContinuousMap.ext ((G.C z).thinNormal_core_eq hρ hρ1 ha0 ha1), ?_,
      (G.C z).thinNormal_range_subset hρ hρ1 ha0 ha1, ?_, ?_⟩
    · funext u
      change (G.C z).disc.extMap (thinNormalMap4D ρ a (euc2ProdToEuc4 (u, 0))) = _
      rw [thinNormalMap4D_core]; rfl
    · intro p hp
      rw [← C.disc.extMap_eq, ← (G.C z).disc.extMap_eq]
      change (G.C z).disc.extMap (thinNormalMap4D ρ a (handleToEuc4 p)) = _
      rw [thinNormalMap4D_eq_id_of_ge ha1]
      have hle : (1 + a) / 2 ≤ ‖(p.1 : Euc 2)‖ := (le_max_right _ _).trans hp
      change (1 + a) / 2 ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖
      simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hle
    · rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ hZp
      exact Set.disjoint_left.mp (hThin hρ hρ1 ha0 ha1 le_rfl le_rfl) ⟨p, trivial, rfl⟩ hZp
  choose C t ht ht1 hcore hmap hsub hcol hdisj using hh
  let G₁ : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep) := {
    C := C, r_col := t
    hr_col := fun x => ⟨(G.hr_col x).1.trans (ht x), ht1 x⟩
    sub := fun x => (hsub x).trans (G.sub x)
    collar := fun x p hp => (hcol x p hp).trans (G.collar x p ((ht x).trans hp))
    open_disj := by intro x u hu; rw [hcore]; exact G.open_disj x u hu
    core_disj := fun x => by rw [hcore]; exact G.core_disj x
    self_tr := by intro x u v hne h; rw [hcore] at h; rw [hmap]; exact G.self_tr x u v hne h
    pair_tr := by intro x y hne u v h; rw [hcore, hcore] at h; rw [hmap, hmap]; exact G.pair_tr x y hne u v h
    no_triple := by
      intro x y z u v w hxy hxz hyz he
      rw [hcore, hcore] at he; rw [hcore, hcore]; exact G.no_triple x y z u v w hxy hxz hyz he
    self_fin := by intro x; simp only [hcore]; exact G.self_fin x
    pair_fin := by intro x y hxy; simp only [hcore]; exact G.pair_fin x y hxy
    hit_lt_rcol_self := by
      intro x u v hne h; rw [hcore] at h
      exact ⟨(G.hit_lt_rcol_self x u v hne h).1.trans_le (ht x), (G.hit_lt_rcol_self x u v hne h).2.trans_le (ht x)⟩
    hit_lt_rcol_pair := by
      intro x y hne u v h; rw [hcore, hcore] at h
      exact ⟨(G.hit_lt_rcol_pair x y hne u v h).1.trans_le (ht x), (G.hit_lt_rcol_pair x y hne u v h).2.trans_le (ht y)⟩
    lf := G.lf.subset hsub, enum := G.enum, enum_inj := G.enum_inj }
  refine ⟨G₁, ht, hcore, hmap, hsub, fun y_opp z hyR hzy => ?_⟩
  refine (hdisj z).mono_right ?_
  have hmem : K_opp y_opp ⊆ Z_for z := Set.subset_iUnion (fun y : {y : I // y ≠ z} => K_opp y.1) ⟨y_opp, hzy.symm⟩
  simpa only [K_opp, hyR, ↓reduceIte] using hmem

end ChildALeadUniversalCorridor

/-! ## Section 4: Case-A Parallel Room, 3-Leg `C`-Curve Containment & Reserved Body -/

section ChildALeadCCurveAndReservedBody

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Pure Case-A normal-room algebra (`c₀ = 1/2`, `c_bound = 3/4`): discharges `v0_s < c₀`,
`‖A_par‖ ≤ 3/4`, strict negative 2nd coordinate on `‖w‖ < 15/16`, and
`c₀² + max(v1_s², δ_t_max²) < (3/4)²`. -/
theorem childALead_caseA_parRoom
    {α ρ τ s δ_t_max : ℝ} (sgn : Bool)
    (hα0 : 0 < α) (hα : α ≤ 1 / 200)
    (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    (hτ0 : 0 < τ) (hτ : |τ| ≤ 1 / 32)
    (hs : |s| ≤ 1 / 64)
    (hδmax0 : 0 < δ_t_max) (hδmax_le : δ_t_max ≤ 1 / 4) :
    let o_y : ℝ := -(8 * α)
    let v0_s : ℝ := ρ * (8 * τ)
    let v1_s : ℝ := o_y + (if sgn then -ρ else ρ) * (8 * s)
    0 < v0_s ∧ v0_s < 1 / 2 ∧ v1_s < 0 ∧ |v1_s| < 1 / 16 ∧
    (∀ w : Euc 2, ‖w‖ < 15 / 16 →
      ‖(WithLp.toLp 2 ![ρ * w 0, o_y + (if sgn then -ρ else ρ) * w 1] : Euc 2)‖ ≤ 3 / 4) ∧
    (∀ w : Euc 2, ‖w‖ < 15 / 16 →
      o_y + (if sgn then -ρ else ρ) * w 1 < 0) ∧
    ((1 / 2 : ℝ) ^ 2 + max (v1_s ^ 2) (δ_t_max ^ 2) < (3 / 4 : ℝ) ^ 2) := by
  intro o_y v0_s v1_s
  have hv0_pos : 0 < v0_s := by dsimp only [v0_s]; positivity
  have hv0_lt : v0_s < 1 / 2 := by
    have hτ_le : τ ≤ 1 / 32 := (abs_le.mp hτ).2
    dsimp only [v0_s]; nlinarith
  have hsgn_abs : ∀ t : ℝ, |(if sgn then -ρ else ρ) * t| = ρ * |t| := fun t => by
    rw [abs_mul]; cases sgn <;> simp [abs_of_pos hρ0]
  have hv1_term : |(if sgn then -ρ else ρ) * (8 * s)| ≤ ρ / 8 := by
    rw [hsgn_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; nlinarith
  have hv1_neg : v1_s < 0 := by
    dsimp only [v1_s, o_y]; linarith [(abs_le.mp hv1_term).2]
  have hv1_abs : |v1_s| < 1 / 16 := by
    dsimp only [v1_s, o_y]
    have h1 := abs_add_le (-(8 * α)) ((if sgn then -ρ else ρ) * (8 * s))
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hα0] at h1
    linarith
  have hPar_bd : ∀ w : Euc 2, ‖w‖ < 15 / 16 →
      ‖(WithLp.toLp 2 ![ρ * w 0, o_y + (if sgn then -ρ else ρ) * w 1] : Euc 2)‖ ≤ 3 / 4 := by
    intro w hw
    have hw0 : |w 0| ≤ 1 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw.le).trans (by norm_num)
    have hw1 : |w 1| ≤ 1 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw.le).trans (by norm_num)
    have h0 : |ρ * w 0| ≤ 1 / 16 := by rw [abs_mul, abs_of_pos hρ0]; nlinarith
    have h1 : |o_y + (if sgn then -ρ else ρ) * w 1| ≤ 1 / 16 := by
      have ht := abs_add_le o_y ((if sgn then -ρ else ρ) * w 1)
      rw [hsgn_abs] at ht
      have ho : |o_y| = 8 * α := by dsimp only [o_y]; rw [abs_neg, abs_mul, abs_of_pos (by norm_num), abs_of_pos hα0]
      rw [ho] at ht; nlinarith
    have hsq : ‖(WithLp.toLp 2 ![ρ * w 0, o_y + (if sgn then -ρ else ρ) * w 1] : Euc 2)‖ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
      nlinarith [abs_nonneg (ρ * w 0), abs_nonneg (o_y + (if sgn then -ρ else ρ) * w 1)]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![ρ * w 0, o_y + (if sgn then -ρ else ρ) * w 1] : Euc 2)]
  have hPar_neg : ∀ w : Euc 2, ‖w‖ < 15 / 16 → o_y + (if sgn then -ρ else ρ) * w 1 < 0 := by
    intro w hw
    have hw1 : |w 1| ≤ 1 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw.le).trans (by norm_num)
    have hterm : |(if sgn then -ρ else ρ) * w 1| ≤ ρ := by rw [hsgn_abs]; nlinarith
    dsimp only [o_y]; linarith [(abs_le.mp hterm).2]
  have hSq : (1 / 2 : ℝ) ^ 2 + max (v1_s ^ 2) (δ_t_max ^ 2) < (3 / 4 : ℝ) ^ 2 := by
    have hv1_sq : v1_s ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg v1_s]
    have hδ_sq : δ_t_max ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
    have hm : max (v1_s ^ 2) (δ_t_max ^ 2) ≤ (1 / 4 : ℝ) ^ 2 := max_le (by linarith) hδ_sq
    linarith
  exact ⟨hv0_pos, hv0_lt, hv1_neg, hv1_abs, hPar_bd, hPar_neg, hSq⟩

/-- Every point in a small `δ_cor`-thickening of the Case-A 3-leg `C`-curve
`r2bChildACCurve2D false v0_s v1_s (1/2) δ_t` lies in `{‖v‖ ≤ 3/4, η₀ ≤ v 0 ∨ |v 1| ≤ δ_cap}`! -/
theorem childALead_caseA_cCurve_thick_subset_corridor
    {v0_s v1_s η₀ δ_t δ_cap : ℝ}
    (hη0 : 0 < η₀) (hη_lt : η₀ < v0_s) (hv0_le : v0_s ≤ 1 / 2)
    (hv1_abs : |v1_s| < 1 / 16)
    (hδt0 : 0 < δ_t) (hδt_lt : δ_t < δ_cap) (hδcap_le : δ_cap ≤ 1 / 4) :
    let δ_cor : ℝ := min ((v0_s - η₀) / 2) (min ((δ_cap - δ_t) / 2) (1 / 16))
    0 < δ_cor ∧
    ∀ v : Euc 2, v ∈ Metric.thickening δ_cor (r2bChildACCurve2D false v0_s v1_s (1 / 2) δ_t) →
      ‖v‖ ≤ 3 / 4 ∧ (η₀ ≤ v 0 ∨ |v 1| ≤ δ_cap) := by
  intro δ_cor
  have hδcor0 : 0 < δ_cor :=
    lt_min (half_pos (by linarith)) (lt_min (half_pos (by linarith)) (by norm_num))
  have hδ1 : δ_cor ≤ (v0_s - η₀) / 2 := min_le_left _ _
  have hδ2 : δ_cor ≤ (δ_cap - δ_t) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ_cor ≤ 1 / 16 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨hδcor0, fun v hv => ?_⟩
  rcases Metric.mem_thickening_iff.mp hv with ⟨w, hwC, hdist⟩
  have hdiff0 : |v 0 - w 0| < δ_cor := by
    have h := Real.norm_eq_abs (v 0 - w 0) ▸ PiLp.norm_apply_le (v - w) 0
    exact h.trans_lt (dist_eq_norm v w ▸ hdist)
  have hdiff1 : |v 1 - w 1| < δ_cor := by
    have h := Real.norm_eq_abs (v 1 - w 1) ▸ PiLp.norm_apply_le (v - w) 1
    exact h.trans_lt (dist_eq_norm v w ▸ hdist)
  have hw_bounds : |w 0| ≤ 1 / 2 ∧ |w 1| ≤ 1 / 4 := by
    rcases hwC with ⟨⟨h0a, h0b⟩, h1eq⟩ | ⟨h0eq, ⟨h1a, h1b⟩⟩ | ⟨⟨h0a, h0b⟩, h1eq⟩ | ⟨hF, _⟩
    · refine ⟨abs_le.mpr ⟨by linarith, h0b⟩, ?_⟩; rw [h1eq]; linarith
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1a h1b
      refine ⟨by rw [h0eq]; norm_num, abs_le.mpr ⟨?_, ?_⟩⟩
      · have hlo : -(1 / 4 : ℝ) ≤ min v1_s (-δ_t) :=
          le_min (by linarith [(abs_le.mp hv1_abs.le).1]) (by linarith)
        linarith
      · have hhi : max v1_s (-δ_t) ≤ 1 / 4 :=
          max_le (by linarith [(abs_le.mp hv1_abs.le).2]) (by linarith)
        linarith
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1eq
      refine ⟨abs_le.mpr ⟨by linarith, h0b⟩, ?_⟩
      rw [h1eq, abs_neg, abs_of_pos hδt0]; linarith
    · exact False.elim (Bool.false_ne_true hF)
  have hw_norm : ‖w‖ ≤ 5 / 8 := by
    have hsq : ‖w‖ ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs]
      nlinarith [abs_nonneg (w 0), abs_nonneg (w 1), hw_bounds.1, hw_bounds.2]
    nlinarith [norm_nonneg w]
  have hv_norm : ‖v‖ ≤ 3 / 4 := by
    have htri := norm_add_le (v - w) w
    rw [sub_add_cancel] at htri
    have hdn : ‖v - w‖ < δ_cor := dist_eq_norm v w ▸ hdist
    linarith
  refine ⟨hv_norm, ?_⟩
  rcases hwC with ⟨⟨h0a, _⟩, _⟩ | ⟨h0eq, _⟩ | ⟨_, h1eq⟩ | ⟨hF, _⟩
  · left; linarith [(abs_le.mp hdiff0.le).1]
  · left; rw [h0eq] at hdiff0; linarith [(abs_le.mp hdiff0.le).1]
  · right
    simp only [Bool.false_eq_true, ↓reduceIte] at h1eq
    have h1 : |v 1| ≤ |v 1 - w 1| + |w 1| := by
      have := abs_add_le (v 1 - w 1) (w 1); rwa [sub_add_cancel] at this
    rw [h1eq] at hdiff1
    rw [h1eq, abs_neg, abs_of_pos hδt0] at h1
    linarith
  · exact False.elim (Bool.false_ne_true hF)

set_option maxHeartbeats 2400000 in
/-- **Reserved Selected-Wide Body with Universal Case-A Corridor, `hNear_clear_inner`, and Foreign-OppCollar Pre-Thinning**:
Combines `childALead_exists_caseABaseClear`, `childALead_prethin_generic_disj_foreign_oppCollar`,
and `Cdx25P1_29.cdx25p1_exists_original_body_reserve_childA` into a single original-`G` body package! -/
theorem childALead_exists_reserved_body_with_corridor_and_nearClear
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {outCaps : Sub24OutwardCaps Qv hLift}
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hExt : V0Stage1ExtClear S1)
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Cdx25p1CorridorGenericFamily sep}
    {Sel : Extra05EPunctureSelection G}
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (η₀ : Qv.Q.S.κ → ℝ) (hη0 : ∀ l, 0 < η₀ l)
    (r_hi_extra : Qv.Q.S.κ → ℝ) (hrhi_lt1 : ∀ l, r_hi_extra l < 1)
    (b : Cdx25p1CorridorGenericFamily sep → SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ)
    (hb : ∀ G' t, 0 < b G' t) :
    ∃ (BC : ChildALeadCaseABaseClear sep G) (r_cor_hi : Qv.Q.S.κ → ℝ),
      (∀ l, BC.r_near l < r_cor_hi l ∧ r_hi_extra l ≤ r_cor_hi l ∧ r_cor_hi l < 1) ∧
      ∃ (G' : Cdx25p1CorridorGenericFamily sep)
        (hr : ∀ x, G.r_col x ≤ G'.r_col x)
        (hc : ∀ x, (G'.C x).disc.core = (G.C x).disc.core)
        (hm : ∀ x, discCoreMap4D (G'.C x).disc = discCoreMap4D (G.C x).disc)
        (hsub : ∀ x, Set.range (G'.C x).disc.framing ⊆ Set.range (G.C x).disc.framing),
        (∀ y_opp z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
          y_opp.2.1.isRight = true → z ≠ y_opp →
          Disjoint (Set.range (G'.C z).disc.framing)
            ((G.C y_opp).disc.framing '' {p : StandardHandle | BC.r_near (r2bChildATargetLabel sep y_opp) ≤ ‖(p.1 : Euc 2)‖})) ∧
        let Sel' := cdx25p1_transport_selection_coreEq Sel hr hc hm
        ∃ D : CdxUltra25SelectedWideBodyData Sel',
          let Body := cdx25p1_forget_generic_prethin hsub D.Body
          Nonempty (Sub25SealOutCorBodyCert Body) ∧
          (∀ p, D.W.old.ε_s p < b G' (s2bParBranchTorusIdx (Sel'.partner p.1 p.2).1)) ∧
          Disjoint
            (childALead_caseA_globalCorridor sep BC.r_near r_cor_hi η₀ BC.δ_cap)
            (⋃ x, (Body.branch x).bodyEnv) := by
  classical
  obtain ⟨BC⟩ := childALead_exists_caseABaseClear hFull hClear sep G
  let r_cor_hi : Qv.Q.S.κ → ℝ := fun l => max (r_hi_extra l) ((BC.r_near l + 1) / 2)
  have hrcor_gt : ∀ l, BC.r_near l < r_cor_hi l := fun l =>
    lt_of_lt_of_le (by linarith [BC.hr_near_lt1 l]) (le_max_right _ _)
  have hrcor_ge : ∀ l, r_hi_extra l ≤ r_cor_hi l := fun l => le_max_left _ _
  have hrcor_lt1 : ∀ l, r_cor_hi l < 1 := fun l =>
    max_lt (hrhi_lt1 l) (by linarith [BC.hr_near_lt1 l])
  obtain ⟨G₁, hr1, hc1, hm1, hsub1, hFor1⟩ := childALead_prethin_generic_disj_foreign_oppCollar G BC
  let Sel₁ := cdx25p1_transport_selection_coreEq Sel hr1 hc1 hm1
  let Z : Set M := childALead_caseA_globalCorridor sep BC.r_near r_cor_hi η₀ BC.δ_cap
  have hZ_cl : IsClosed Z := childALead_caseA_globalCorridor_isClosed sep BC.r_near r_cor_hi η₀ BC.δ_cap
  have hZ_stage : ∀ k, Disjoint Z (S1.T k).stage.toThickened.thickening :=
    childALead_caseA_globalCorridor_disj_stage1 hClear sep
      (fun l => (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4).trans (BC.hr_near_ge l)) hrcor_lt1
  have hZ_core : Disjoint Z (cdxUltra25_genericCoreSeamUnion G₁) := by
    have hEq : cdxUltra25_genericCoreSeamUnion G₁ = cdxUltra25_genericCoreSeamUnion G := by
      ext pt; simp only [cdxUltra25_genericCoreSeamUnion, mem_iUnion, mem_union]
      refine exists_congr fun i => or_congr (Iff.intro ?_ ?_) Iff.rfl
      · intro h; change pt ∈ Set.range (G₁.C i).disc.core at h; rwa [hc1 i] at h
      · intro h; change pt ∈ Set.range (G₁.C i).disc.core; rwa [hc1 i]
    rw [hEq]
    exact childALead_caseA_globalCorridor_disj_genericCoreSeam hClear sep BC
      (fun _ => le_rfl) hrcor_lt1 hη0 (fun _ => le_rfl)
  obtain ⟨G', hr2, hc2, hm2, hsub2, D, hCert1, hSmall, hDisj1⟩ :=
    cdx25p1_exists_original_body_reserve_childA (G := G₁) (Sel := Sel₁)
      hFull subset_union_right hClear hExt hGuard hCaseA Z hZ_cl hZ_stage hZ_core b hb
  have hr : ∀ x, G.r_col x ≤ G'.r_col x := fun x => (hr1 x).trans (hr2 x)
  have hc : ∀ x, (G'.C x).disc.core = (G.C x).disc.core := fun x => (hc2 x).trans (hc1 x)
  have hm : ∀ x, discCoreMap4D (G'.C x).disc = discCoreMap4D (G.C x).disc := fun x => (hm2 x).trans (hm1 x)
  have hsub : ∀ x, Set.range (G'.C x).disc.framing ⊆ Set.range (G.C x).disc.framing :=
    fun x => (hsub2 x).trans (hsub1 x)
  have hSelEq : cdx25p1_transport_selection_coreEq Sel₁ hr2 hc2 hm2 =
      cdx25p1_transport_selection_coreEq Sel hr hc hm := rfl
  refine ⟨BC, r_cor_hi, fun l => ⟨hrcor_gt l, hrcor_ge l, hrcor_lt1 l⟩,
    G', hr, hc, hm, hsub,
    fun y_opp z hyR hzy => (hFor1 y_opp z hyR hzy).mono_left (hsub2 z),
    D, ?_, hSmall, ?_⟩
  · obtain ⟨Cert1⟩ := hCert1
    have hBodyEq : cdx25p1_forget_generic_prethin hsub D.Body =
        cdx25p1_forget_generic_prethin hsub1 (cdx25p1_forget_generic_prethin hsub2 D.Body) := by
      cases hD : D.Body with | mk br pw =>
      simp only [cdx25p1_forget_generic_prethin]
      congr 1; funext x
      cases br x <;> rfl
    rw [hBodyEq]
    exact ⟨cdx25p1_forget_generic_prethin_cert hsub1 _ Cert1⟩
  · simpa only [cdx25p1_forget_generic_prethin_env] using hDisj1

end ChildALeadCCurveAndReservedBody

#print axioms Poincare4DModern.Core.childALead_parTorus_alpha_gap
#print axioms Poincare4DModern.Core.childALead_parBdry_pw_disj
#print axioms Poincare4DModern.Core.childALead_exists_caseABaseClear
#print axioms Poincare4DModern.Core.childALead_caseA_globalCorridor_isClosed
#print axioms Poincare4DModern.Core.childALead_caseA_globalCorridor_disj_stage1
#print axioms Poincare4DModern.Core.childALead_caseA_globalCorridor_disj_genericCoreSeam
#print axioms Poincare4DModern.Core.childALead_prethin_generic_disj_foreign_oppCollar
#print axioms Poincare4DModern.Core.childALead_caseA_parRoom
#print axioms Poincare4DModern.Core.childALead_caseA_cCurve_thick_subset_corridor
#print axioms Poincare4DModern.Core.childALead_exists_reserved_body_with_corridor_and_nearClear

end Poincare4DModern.Core
