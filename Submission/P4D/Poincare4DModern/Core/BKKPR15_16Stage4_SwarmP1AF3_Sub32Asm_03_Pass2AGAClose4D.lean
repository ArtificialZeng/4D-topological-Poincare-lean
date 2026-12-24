import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_02_Pass1Close4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_06B1_Stage2GAPushDown4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_05_Stage1AndStage2TubedPushDown4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` V3 Dedicated Closer — Module 03: Unconditional Closure of `P₃` (Pass-2A `GA` Clear)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_03_Pass2AGAClose4D`)

Eliminates `Sub32AsmP3_Pass2AGAClear` unconditionally via `BdyV2_06B1.bdyV2_stage2_GA_family_pushdown_nobB`
+ `S32C_05.s32c_stage2_body_stage1_sphere_in_nine_twentieths_shell` + `S32C_04.s32c_finite_stage1_stage2_in_shell`,
reducing:
- `Sub32AsmV3Sub32WithOwnProbe` / `Sub32AsmV3Sub3WithOwnProbe` from `k = 2` to **`k = 1`** (`P₄` ONLY!!),
- `V0BdyV2Sub32FinWhitneyV3` / `V0Sub3_Round2ExactCoreUpdateExt` from `k = 3` to **`k = 2`** (`P₁, P₄`).

Also exports shared Stage-2 obstacle-avoidance and finite-shell helpers reused directly by
`Sub32Asm_04_Pass2BGBOnePassClose4D`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core.Sub32Asm

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Shared Stage-2 Avoidance & Finite-Shell Helpers -/

section SharedStage2Helpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Every `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m` is contained in
`SwarmV5.swarmRound2ExactDualCore Qv m (W.M_B m)`. -/
lemma sub32Asm_exactNeckAndSlab_subset_dualCore
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1)
    (m : Qv.Q.S.κ) :
    SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆
      SwarmV5.swarmRound2ExactDualCore Qv m (W.M_B m) := by
  rintro y (hNeck | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
  · exact Or.inl (Or.inl hNeck)
  · exact Or.inl (Or.inr ⟨p, hp, W.validMB.hCollar m p hp.1⟩)

/-- Every Stage-2 branch body `(S2_r1.GA/GB l j').bodyCarrier` is disjoint from
`v0Stage4Obs_noCapBdy Qv` AND from `v6StepDKMB Qv W.M_B`. -/
lemma sub32Asm_stage2_body_avoid_obs_and_KMB
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j' : Fin (S1.T l).stage.toThickened.genus) (isB : Bool) :
    let B_s2 : Set M := if isB then (S2_r1.GB l j').bodyCarrier else (S2_r1.GA l j').bodyCarrier
    Disjoint B_s2 (v0Stage4Obs_noCapBdy Qv) ∧ Disjoint B_s2 (v6StepDKMB Qv W.M_B) := by
  constructor
  · rw [Set.disjoint_left]; rintro y hy ((hK | hCol) | hNS)
    · cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte] at hy
        rw [bdyV2_height1_bodyCarrier_eq] at hy
        exact Set.disjoint_left.mp (S2_r1.GA l j').stage.toThickened.disjoint_K hy hK
      · simp only [↓reduceIte] at hy
        rw [bdyV2_height1_bodyCarrier_eq] at hy
        exact Set.disjoint_left.mp (S2_r1.GB l j').stage.toThickened.disjoint_K hy hK
    · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
      by_cases hml : m = l
      · subst hml
        cases isB
        · exact Set.disjoint_left.mp (S2_r1.branchOwnCollar m (Sum.inl j')) (Or.inl hy) hm
        · exact Set.disjoint_left.mp (S2_r1.branchOwnCollar m (Sum.inr j')) (Or.inl hy) hm
      · cases isB
        · exact Set.disjoint_left.mp (S2_r1.branchForeignCollar l m (Ne.symm hml) (Sum.inl j'))
            (Or.inl hy) (Set.image_subset_range _ _ hm)
        · exact Set.disjoint_left.mp (S2_r1.branchForeignCollar l m (Ne.symm hml) (Sum.inr j'))
            (Or.inl hy) (Set.image_subset_range _ _ hm)
    · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
      have hsub := sub32Asm_exactNeckAndSlab_subset_dualCore Qv hLift S1 S2_r1 W m hm
      cases isB
      · exact Set.disjoint_left.mp (W.hS2Body_clear_exact m l j').1 hy hsub
      · exact Set.disjoint_left.mp (W.hS2Body_clear_exact m l j').2 hy hsub
  · rw [Set.disjoint_left]; rintro y hy hMB
    rcases Set.mem_iUnion.mp hMB with ⟨m, hm⟩
    cases isB
    · exact Set.disjoint_left.mp (W.hS2Body_clear_exact m l j').1 hy (Or.inr hm)
    · exact Set.disjoint_left.mp (W.hS2Body_clear_exact m l j').2 hy (Or.inr hm)

/-- Every second sphere `S'.sphere l` avoids `v0Stage4Obs_noCapBdy Qv` and every foreign Stage-1
thickening `(S1.T m).stage.toThickened.thickening` (`m ≠ l`). -/
lemma sub32Asm_sphere_avoid_obs_and_forS1
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    {M_B : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))}
    (S' : V0SecondSphereFamilyForeignBaseGen η_r1 Qv hLift S1 S2_r1 M_B)
    (l : Qv.Q.S.κ) :
    Disjoint (Set.range (S'.sphere l).core) (v0Stage4Obs_noCapBdy Qv) ∧
    ∀ m : Qv.Q.S.κ, m ≠ l →
      Disjoint (Set.range (S'.sphere l).core) (S1.T m).stage.toThickened.thickening := by
  constructor
  · rw [Set.disjoint_left]; rintro y hy ((hK | hCol) | hNS)
    · exact Set.disjoint_left.mp (S'.sphere l).disjoint_K ((S'.sphere l).range_core_subset hy) hK
    · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
      exact Set.disjoint_left.mp (S'.hDisj_collar l m) hy (Set.image_subset_range _ _ hm)
    · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
      exact Set.disjoint_left.mp (S'.hDisj_neckSlab l m) hy hm
  · intro m hml
    rw [Set.disjoint_left]; rintro y hy hS1
    rw [S1.stage1_thickening_eq m] at hS1
    rcases hS1 with hret | htor
    · exact Set.disjoint_left.mp (S'.hDisj_foreignBase l m (Ne.symm hml)) hy hret
    · rcases Set.mem_iUnion.mp htor with ⟨j, hj⟩
      exact Set.disjoint_left.mp (S'.hDisj_tor l m j) hy hj

/-- On `‖u‖ < 1` in the open retained base of `S1.B.base l`, any hit with `v0Stage4Obs_noCapBdy Qv`
must lie in own-label `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l`. -/
lemma sub32Asm_stage1_base_avoid_obs_noOwn
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) {u : Euc 2} (hu : ‖u‖ < 1)
    (hret : ∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) (v : ClosedD2)
    (hmem : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ v0Stage4Obs_noCapBdy Qv) :
    (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l := by
  have hno := r2b_stage1_base_lt1_avoid_obs_noOwnNeck Qv hLift S1 S2_r1 W l hu (fun m => (hret m).le) v
  rcases hmem with (hK | hCol) | hNS
  · exact (hno.1 hK).elim
  · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
    exact (hno.2.1 m hm).elim
  · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
    by_cases hml : m = l
    · subst hml; exact hm
    · exact (hno.2.2.1 m hml hm).elim

/-- Every Stage-1 punctured torus `(S1.t l).torusMap j '' modelPuncturedTorus4D` avoids
`v0Stage4Obs_noCapBdy Qv`. -/
lemma sub32Asm_stage1_torus_avoid_obs
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hTorNS : ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
    Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) (v0Stage4Obs_noCapBdy Qv) := by
  rw [Set.disjoint_left]; rintro y hy ((hK | hCol) | hNS)
  · exact Set.disjoint_left.mp ((S1.t l).htor_K j) hy hK
  · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
    by_cases hml : m = l
    · subst hml; exact Set.disjoint_left.mp (S1.torus_own_collar m j) hy hm
    · exact Set.disjoint_left.mp (S1.torus_foreign_collar l m (Ne.symm hml) j) hy
        (Set.image_subset_range _ _ hm)
  · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
    exact Set.disjoint_left.mp (hTorNS m l j) hy hm

/-- Only finitely many Stage-2 branch pairs `(l, j)` (`isB = false` for `GA`, `true` for `GB`)
intersect `{y : M | dist (r p₀) (r y) < (11 / 100) * R}`. -/
lemma sub32Asm_finite_near_stage2_branches
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (p₀ : M) (isB : Bool) :
    {x : Σ l : Qv.Q.S.κ, Fin (S1.C l).g |
      let j' := x.2.cast (S1.stage1_basis_props x.1).1.symm
      let B_s2 := if isB then (S2_r1.GB x.1 j').bodyCarrier else (S2_r1.GA x.1 j').bodyCarrier
      (B_s2 ∩ {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)}).Nonempty}.Finite := by
  have hR0 : 0 < extra05_r2WhitRadius η_fill (r p₀) := (extra05_r2WhitRadius η_fill).pos (r p₀)
  have hL_fin := s32c_finite_stage1_stage2_in_shell Qv hLift S1 S2_r1 p₀
  refine (hL_fin.biUnion fun l _ =>
    (Set.finite_univ : (Set.univ : Set (Fin (S1.C l).g)).Finite).image
      (fun j : Fin (S1.C l).g => (⟨l, j⟩ : Σ m : Qv.Q.S.κ, Fin (S1.C m).g))).subset ?_
  rintro ⟨l, j⟩ ⟨y, hyB, hySh⟩
  let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
  have hySh' : dist (r p₀) (r y) < (11 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p₀) := hySh
  refine Set.mem_iUnion₂.mpr ⟨l, ⟨y, ?_, show dist (r p₀) (r y) ≤ (9 / 20 : ℝ) * _ by linarith⟩, j, trivial, rfl⟩
  cases isB
  · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j', hyB⟩))
  · exact Or.inr (Set.mem_iUnion.mpr ⟨j', hyB⟩)

/-- Monotone radius upgrade of `V0Round1WitnessV3Gen` from `extra05_r1CapRadius η_fill` (`r2Whit / 12`)
to `chainControlRadius (extra05_r2WhitRadius η_fill) 2 _` (`r2Whit / 8`), matching `V0SecondSphereFamily`. -/
def sub32Asm_witnessV3_to_sphereRadius
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
    (W3 : V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) :
    V0Round1WitnessV3Gen (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega))
      (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega)) Qv hLift S1 S2_r1 :=
  have hle : ∀ t : HalfLine,
      extra05_r1CapRadius η_fill t ≤ chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega) t := fun t => by
    have h1 : extra05_r1CapRadius η_fill t = extra05_r2WhitRadius η_fill t / 12 := by
      unfold extra05_r1CapRadius
      rw [chainControlRadius_eq_div_of_one_lipschitz _ (s32c_r2Whit_one_lipschitz η_fill)]
      norm_num
    rw [h1, s32c_chain2_r2Whit_eq_div]
    linarith [(extra05_r2WhitRadius η_fill).pos t]
  { toV2 :=
      { W3.toV2 with
        validMB := { W3.toV2.validMB with
          hSmall := fun k => hasControlDiameter_mono_radius hle (W3.toV2.validMB.hSmall k) }
        hTop_small := fun t => hasControlDiameter_mono_radius hle (W3.toV2.hTop_small t)
        hTop_pair := fun k t =>
          let ⟨pair, hfill⟩ := W3.toV2.hTop_pair k t
          ⟨{ pair with fill := fun p =>
              let ⟨D, hb, hd, hs⟩ := pair.fill p
              ⟨D, hb, hd, hasControlDiameter_mono_radius hle hs⟩ },
           fun p =>
            let ⟨D, hb, hz, hs⟩ := hfill p
            ⟨D, hb, hz, hasControlDiameter_mono_radius hle hs⟩⟩ }
    hGA_openBody_clear_bB := W3.hGA_openBody_clear_bB
    hGB_openBody_clear_bB := W3.hGB_openBody_clear_bB }

end SharedStage2Helpers

/-! ## Section 2: Unconditional Closure of `P₃` (Pass-2A `GA` Clear) -/

section Pass2AGAClose

set_option maxHeartbeats 800000 in
/-- **Unconditional Closure of `P₃` (`sub32Asm_P3_pass2AGAClear_uncond`)**:
discharges `Sub32AsmP3_Pass2AGAClear` directly from `BdyV2_06B1.bdyV2_stage2_GA_family_pushdown_nobB`! -/
theorem sub32Asm_P3_pass2AGAClear_uncond : Sub32AsmP3_Pass2AGAClear := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hCorner_pw ownProbe S1 hS1_own hTorNS hKind hExt
    S2_r1 W3 S' hCapClear p₀ ρ_c hρc0 hρc1 Φ_col hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
    R K_S2_far K_GB_far f₁ hf₁_cont hf₁_bdry hf₁_disj hf₁_shell
  have hRpos : 0 < R := (extra05_r2WhitRadius η_fill).pos (r p₀)
  let hlf := s32c_stage1_and_s2_body_lf Qv hLift S1 S2_r1
  have hS1_lf : LocallyFinite fun m : Qv.Q.S.κ => (S1.T m).stage.toThickened.thickening :=
    hlf.subset fun m => subset_union_left.trans subset_union_left
  have hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier :=
    hlf.subset fun m => by
      rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨j', hA | hB⟩
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j', hA⟩))
      · exact Or.inr (Set.mem_iUnion.mpr ⟨j', hB⟩)
  -- Enumerate all finitely many near `GA` branches `idx : Fin N → Σ l, Fin (S1.C l).g`:
  let GA_near_set : Set (Σ l : Qv.Q.S.κ, Fin (S1.C l).g) :=
    {x | ((S2_r1.GA x.1 (x.2.cast (S1.stage1_basis_props x.1).1.symm)).bodyCarrier ∩
      {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty}
  have hGA_fin : GA_near_set.Finite :=
    sub32Asm_finite_near_stage2_branches Qv hLift S1 S2_r1 p₀ false
  let GA_fin : Finset (Σ l : Qv.Q.S.κ, Fin (S1.C l).g) := hGA_fin.toFinset
  let eGA : Fin GA_fin.card ≃ GA_fin := GA_fin.equivFin.symm
  let idx : Fin GA_fin.card → Σ l : Qv.Q.S.κ, Fin (S1.C l).g := fun a => (eGA a).1
  have hIdx_inj : Function.Injective idx := fun a b h => eGA.injective (Subtype.ext h)
  have hIdx_near : ∀ a : Fin GA_fin.card, idx a ∈ GA_near_set := fun a =>
    hGA_fin.mem_toFinset.mp (eGA a).2
  have hKS2_far_cl : IsClosed K_S2_far := by
    have hEq : K_S2_far = ⋃ l : Qv.Q.S.κ,
        (⋃ (j : Fin (S1.T l).stage.toThickened.genus) (isB : Bool),
          let B_s2 := if isB then (S2_r1.GB l j).bodyCarrier else (S2_r1.GA l j).bodyCarrier
          if (B_s2 ∩ {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty then ∅ else B_s2) := rfl
    rw [hEq]
    refine (hlf.subset fun l => ?_).isClosed_iUnion fun l =>
      isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun isB => ?_
    · rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨j, hj⟩; rcases Set.mem_iUnion.mp hj with ⟨isB, hb⟩
      cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte] at hb
        split_ifs at hb
        · exact hb.elim
        · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, hb⟩))
      · simp only [↓reduceIte] at hb
        split_ifs at hb
        · exact hb.elim
        · exact Or.inr (Set.mem_iUnion.mpr ⟨j, hb⟩)
    · cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · exact isClosed_empty
        · exact (bdyV2_height1_bodyCarrier_isCompact _).isClosed
      · simp only [↓reduceIte]
        split_ifs
        · exact isClosed_empty
        · exact (bdyV2_height1_bodyCarrier_isCompact _).isClosed
  have hInit_sub : ∀ a : Fin GA_fin.card, K_S2_far ⊆ ⋃ (x : Σ m : Qv.Q.S.κ,
        Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus)
      (_ : x ≠ ⟨(idx a).1, Sum.inl ((idx a).2.cast (S1.stage1_basis_props (idx a).1).1.symm)⟩),
      Sum.elim (fun j'' => (S2_r1.GA x.1 j'').bodyCarrier)
        (fun j'' => (S2_r1.GB x.1 j'').bodyCarrier) x.2 := by
    intro a y hy
    rcases Set.mem_iUnion.mp hy with ⟨m, hm⟩
    rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
    rcases Set.mem_iUnion.mp hj'' with ⟨isB, hb⟩
    cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte] at hb
      split_ifs at hb with hne
      · exact hb.elim
      · refine Set.mem_iUnion.mpr ⟨⟨m, Sum.inl j''⟩, Set.mem_iUnion.mpr ⟨fun hEq => ?_, hb⟩⟩
        have hm_eq : m = (idx a).1 := congrArg Sigma.fst hEq
        subst hm_eq
        have hj_eq : j'' = (idx a).2.cast (S1.stage1_basis_props (idx a).1).1.symm := by
          have h2 := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
          injection h2
        rw [hj_eq] at hne
        exact hne (hIdx_near a)
    · simp only [↓reduceIte] at hb
      split_ifs at hb with hne
      · exact hb.elim
      · refine Set.mem_iUnion.mpr ⟨⟨m, Sum.inr j''⟩, Set.mem_iUnion.mpr ⟨fun hEq => ?_, hb⟩⟩
        have hm_eq : m = (idx a).1 := congrArg Sigma.fst hEq
        subst hm_eq
        have h2 := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
        exact Sum.inr_ne_inl h2
  -- Shell bounds for every near `GA` branch `(idx a)` via `s32c_stage2_body_stage1_sphere_in_nine_twentieths_shell`:
  have hNearShell : ∀ a : Fin GA_fin.card,
      let j' := (idx a).2.cast (S1.stage1_basis_props (idx a).1).1.symm
      (∀ y ∈ (S2_r1.GA (idx a).1 j').bodyCarrier, dist (r p₀) (r y) < (9 / 20 : ℝ) * R) ∧
      (∀ y ∈ (S1.T (idx a).1).stage.toThickened.thickening, dist (r p₀) (r y) < (9 / 20 : ℝ) * R) ∧
      (∀ y ∈ Set.range (S'.sphere (idx a).1).core, dist (r p₀) (r y) < (9 / 20 : ℝ) * R) := fun a => by
    obtain ⟨y₁, hy₁_GA, hy₁_sh⟩ := hIdx_near a
    obtain ⟨hGA_24, hS1_241, hSph_37⟩ := s32c_stage2_body_stage1_sphere_in_nine_twentieths_shell
      Qv hLift S1 S2_r1 W3.toV2 S'.toV0SecondSphereFamilyGen (idx a).1
      ((idx a).2.cast (S1.stage1_basis_props (idx a).1).1.symm) false hy₁_GA hy₁_sh
    exact ⟨fun y hy => (hGA_24 y hy).trans (by dsimp only [R]; linarith),
      fun y hy => (hS1_241 y hy).trans (by dsimp only [R]; linarith),
      fun y hy => (hSph_37 y hy).trans (by dsimp only [R]; linarith)⟩
  -- Invoke `BdyV2_06B1.bdyV2_stage2_GA_family_pushdown_nobB`!
  let W3_sph := sub32Asm_witnessV3_to_sphereRadius W3
  obtain ⟨f₂, hf₂_c, hf₂_b, hf₂_av, hf₂_sh⟩ := bdyV2_stage2_GA_family_pushdown_nobB
    P.continuous_r (by norm_num : (0 : ℝ) < 9 / 20) (by norm_num : (0 : ℝ) ≤ 1 / 12)
    s32c_shell_param_ok (s32c_r2Whit_lipschitz η_fill)
    Qv hLift hCorner_pw ownProbe S1 hS1_own hKind hExt S2_r1 W3_sph S'.toV0SecondSphereFamilyGen hCapClear
    hS1_lf hS2_lf idx hIdx_inj (v0Stage4Obs_noCapBdy_isClosed Qv hLift) hKS2_far_cl hInit_sub
    (fun a => (sub32Asm_sphere_avoid_obs_and_forS1 Qv hLift S1 S2_r1 S' (idx a).1).1)
    (fun a m hml => (sub32Asm_sphere_avoid_obs_and_forS1 Qv hLift S1 S2_r1 S' (idx a).1).2 m hml)
    (fun a => (hNearShell a).2.2)
    (fun a u hu hret v hmem => sub32Asm_stage1_base_avoid_obs_noOwn Qv hLift S1 S2_r1 W3.toV2 (idx a).1 hu hret v hmem)
    (fun a => sub32Asm_stage1_torus_avoid_obs Qv hLift S1 hTorNS (idx a).1 (idx a).2)
    (fun a => (hNearShell a).2.1)
    (fun a => (sub32Asm_stage2_body_avoid_obs_and_KMB Qv hLift S1 S2_r1 W3.toV2 (idx a).1
      ((idx a).2.cast (S1.stage1_basis_props (idx a).1).1.symm) false).1)
    (fun a => (hNearShell a).1)
    hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij
    (fun y hy => (hΦ_shell y hy).trans (by linarith))
    (hΦ_disj.mono_right (by
      rintro y (((hobs | hbB) | hS1) | hfar)
      · exact Or.inr (Or.inl (Or.inl hobs))
      · exact Or.inl (Or.inl (Or.inr (by
          rcases Set.mem_iUnion.mp hbB with ⟨m, hm⟩
          exact Set.mem_iUnion.mpr ⟨m, Or.inr hm⟩)))
      · exact Or.inr (Or.inl (Or.inr hS1))
      · rcases Set.mem_iUnion.mp hfar with ⟨m, hm⟩
        rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
        rcases Set.mem_iUnion.mp hj'' with ⟨isB, hb⟩
        cases isB
        · simp only [Bool.false_eq_true, ↓reduceIte] at hb
          split_ifs at hb; · exact hb.elim
          exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inl (Set.mem_iUnion.mpr ⟨j'', hb⟩)⟩))
        · simp only [↓reduceIte] at hb
          split_ifs at hb; · exact hb.elim
          exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inr (Set.mem_iUnion.mpr ⟨j'', hb⟩)⟩))))
    (fun a => hΦ_disj.mono_right fun y hy =>
      Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨(idx a).1, Or.inl (Set.mem_iUnion.mpr
        ⟨(idx a).2.cast (S1.stage1_basis_props (idx a).1).1.symm, hy⟩)⟩)))
    hf₁_cont hf₁_bdry hf₁_disj (fun p hp => (hf₁_shell p hp).trans (by dsimp only [R]; linarith))
  refine ⟨f₂, hf₂_c, hf₂_b, hf₂_av.mono_right ?_, hf₂_sh⟩
  rintro y ((((hobs | hbB) | hS1) | hGA) | hGBfar)
  · exact Or.inl (Or.inl (Or.inl (Or.inl hobs)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr hbB)))
  · exact Or.inl (Or.inl (Or.inr hS1))
  · rcases Set.mem_iUnion.mp hGA with ⟨l, hl⟩
    rcases Set.mem_iUnion.mp hl with ⟨j', hyGA⟩
    by_cases hnear : ((S2_r1.GA l j').bodyCarrier ∩ {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty
    · let j : Fin (S1.C l).g := j'.cast (S1.stage1_basis_props l).1
      have hj_eq : j.cast (S1.stage1_basis_props l).1.symm = j' := Fin.ext rfl
      have hmem_set : (⟨l, j⟩ : Σ m : Qv.Q.S.κ, Fin (S1.C m).g) ∈ GA_near_set := by
        show ((S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ∩ _).Nonempty
        rw [hj_eq]; exact hnear
      let a : Fin GA_fin.card := eGA.symm ⟨⟨l, j⟩, hGA_fin.mem_toFinset.mpr hmem_set⟩
      have ha_eq : idx a = ⟨l, j⟩ := by dsimp only [idx, a]; simp
      right; refine Set.mem_iUnion.mpr ⟨a, ?_⟩
      have : (S2_r1.GA (idx a).1 ((idx a).2.cast (S1.stage1_basis_props (idx a).1).1.symm)).bodyCarrier =
          (S2_r1.GA l j').bodyCarrier := by
        cases h : idx a with | mk la ja =>
        rw [h] at ha_eq
        have h1 : la = l := congrArg Sigma.fst ha_eq
        subst h1
        have h2 : ja = j := eq_of_heq (Sigma.mk.inj_iff.mp ha_eq).2
        subst h2; rw [hj_eq]
      rw [this]; exact hyGA
    · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j', Set.mem_iUnion.mpr ⟨false, by
        simpa [hnear] using hyGA⟩⟩⟩))
  · rcases Set.mem_iUnion.mp hGBfar with ⟨l, hl⟩
    rcases Set.mem_iUnion.mp hl with ⟨j', hyGB⟩
    exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j', Set.mem_iUnion.mpr ⟨true, hyGB⟩⟩⟩))

/-- **Reduced `ownProbe`-Explicit `Sub3.2` Assembly (`k = 1`: ONLY `P₄` remains!!)** -/
theorem sub32V3_withOwnProbe_of_P4
    (hP4 : Sub32AsmP4_Pass2BGBOnePassClear) :
    Sub32AsmV3Sub32WithOwnProbe SwarmP1AStage3ExtraFullPred :=
  sub32V3_withOwnProbe_of_P3_P4 sub32Asm_P3_pass2AGAClear_uncond hP4

/-- **Reduced `ownProbe`-Explicit `F3-Sub3` Assembly (`k = 1`: ONLY `P₄` remains!!)** -/
theorem f3_sub3_v3_withOwnProbe_of_P4
    (hP4 : Sub32AsmP4_Pass2BGBOnePassClear) :
    Sub32AsmV3Sub3WithOwnProbe SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  f3_sub3_v3_withOwnProbe_of_P3_P4 sub32Asm_P3_pass2AGAClear_uncond hP4

/-- **Reduced Strict `V0_03B` `Sub3.2` Assembly (`k = 2`: only `P₁, P₄` remain)** -/
theorem sub32V3_of_P1_P4
    (hP1 : Sub32AsmP1_OwnBaseProbeClear)
    (hP4 : Sub32AsmP4_Pass2BGBOnePassClear) :
    V0BdyV2Sub32FinWhitneyV3 SwarmP1AStage3ExtraFullPred :=
  sub32V3_of_P1_P3_P4 hP1 sub32Asm_P3_pass2AGAClear_uncond hP4

/-- **Reduced Strict `V0_03B` `F3-Sub3` Assembly (`k = 2`: only `P₁, P₄` remain)** -/
theorem f3_sub3_v3_of_P1_P4
    (hP1 : Sub32AsmP1_OwnBaseProbeClear)
    (hP4 : Sub32AsmP4_Pass2BGBOnePassClear) :
    V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  f3_sub3_v3_of_P1_P3_P4 hP1 sub32Asm_P3_pass2AGAClear_uncond hP4

end Pass2AGAClose

#print axioms sub32Asm_P3_pass2AGAClear_uncond
#print axioms sub32V3_withOwnProbe_of_P4
#print axioms f3_sub3_v3_withOwnProbe_of_P4
#print axioms sub32V3_of_P1_P4
#print axioms f3_sub3_v3_of_P1_P4

end Poincare4DModern.Core.Sub32Asm
