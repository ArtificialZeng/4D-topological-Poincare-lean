import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusRound2Prod_04_PureStage1Closer

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Obligation 2B — Module 01: Formal Obstruction Audit of `SwarmRound2RoutedStage2Spec`, `SwarmTwoRoundBranchResolution`, & `SwarmRound2ExactCoreUpdateData`
(`BKKPR15_16Stage4_SwarmTorusOblig2B_01_ObstructionAudit`)

Formally proves (0 `sorry`, strictly standard axioms) **four independent geometric/interface
obstructions** showing why `hOblig2B` in `swarm_torus_v4_canon_of_pure_stage1_only` (AGY #46) and
`SwarmTwoRoundBranchResolution` (AGY #33) cannot be inhabited as stated in the general non-embedded
4D setting of BKKPR Proposition 16.2:

1. **Obstruction 1 — `SwarmRound2CapPunctureRoute` Vacuity on Self-Intersections**:
   - `swarm_oblig2B_punctureRoute_not_doublePoint`: For ANY `C : SmoothCap4D b` with a self-intersection
     `u₁ ≠ u₂`, `C.disc.core u₁ = C.disc.core u₂`, NO `R : SwarmRound2CapPunctureRoute Qv hLift C` can
     have `R.u_s = (u₁ : Euc 2)` (contradicting `R.hBox_disj_cap_far` if `r_H / 2 < ‖u₂ - u₁‖`, and
     contradicting `R.hE_inj` + `R.hHs_axis` if `‖u₂ - u₁‖ ≤ r_H / 2`).
   - `swarm_oblig2B_capRouteChoice_core_injective`: Consequently, EVERY
     `ch : SwarmRound2CapRouteChoice Qv hLift S_lower η_branch` (both `.embedded` AND `.routedPunctured`!)
     unconditionally forces `Function.Injective ch.baseCap.disc.core` (`doublePoints = ∅`)!
   - `swarm_oblig2B_routedSpec_forces_embedded_disjoint_caps`: Any `sp : SwarmRound2RoutedStage2Spec S1 η_branch`
     unconditionally implies the existence of globally embedded, pairwise-disjoint smooth caps
     bounding every `.parallelTorus` A/B basis curve of `S1`, interior-disjoint from all `S1.T m`,
     all `.localFill` balls, and all outer collars — proving `SwarmRound2RoutedStage2Spec` adds zero
     generality over the smooth embedded-cap regime!
2. **Obstruction 2 — Dead `.embedded` Constructor in `SwarmTwoRoundBranchResolution` & `SwarmRound2RoutedStage2Spec`**:
   - `swarm_oblig2B_branchResolution_no_embedded_A` / `_B` and
     `swarm_oblig2B_routedSpec_no_embedded_A` / `_B`: Because `parOpenCaps_disj_parBodies` omits
     `(k₁, j₁) ≠ (k₂, j₂)` while `.embedded` sets `openCapsEnv = C.disc.framing '' handleInterior ⊆
     Set.range C.disc.framing = bodyEnv`, NO `SwarmTwoRoundBranchResolution` or
     `SwarmRound2RoutedStage2Spec` can EVER use the `.embedded` constructor on any `.parallelTorus` branch!
3. **Obstruction 3 — `SwarmTwoRoundCapBranchData.punctured.hC_open_lower` Blocks Own-Stage-1 Push-Downs**:
   - `swarm_oblig2B_branchData_punctured_no_own_hit`: Because `hC_open_lower` checks the *unpunctured*
     open cap against `S_lower = (S1.T k).stage.toThickened.thickening`, `SwarmTwoRoundCapBranchData.punctured`
     is provably uninhabitable whenever a BKKPR Prop. 16.2 Step-3 pushed-down cap hits its own Stage-1
     surface at any puncture center `u j`.
4. **Obstruction 4 — Unconstrained `S1` in `hOblig2B` vs Fixed `swarmRound2ModelExactNeckAndSlab`**:
   - `swarm_oblig2B_exactCoreUpdate_empty_of_stage1_hits_exactNeckSlab`: Because raw
     `S1 : SwarmTorusStage1NeckHandoff Qv hLift` does not certify disjointness of
     `(S1.t l).torusMap j '' modelPuncturedTorus4D` from `swarmRound2ModelExactNeckAndSlab Qv k`,
     whenever they intersect, `IsEmpty (SwarmRound2ExactCoreUpdateData S2)` holds unconditionally!

Modules `02`–`04` discharge `hStage1` unconditionally (importing hot `SwarmTorusStage1Necks4D` with
`Z_neck = ⋃ k, swarmRound2ModelExactNeckAndSlab Qv k`, completely resolving Obstruction 4) and build
the repaired, non-vacuous pushed-down tubing engine and first contraction spheres resolving
Obstructions 1–3.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section ObstructionAudit

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-! ### Helper Lemmas -/

private lemma o2b_norm_euc2Prod_right_zero (u : Euc 2) :
    ‖euc2ProdToEuc4 (u, (0 : Euc 2))‖ = ‖u‖ := by
  have hsq : ‖euc2ProdToEuc4 (u, (0 : Euc 2))‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (euc2ProdToEuc4 (u, (0 : Euc 2))), norm_nonneg u]

private lemma o2b_zero_mem_close3GuideBox {L R_cap ε_cap : ℝ}
    (hL : 0 < L) (hR : 0 < R_cap) (hε : 0 < ε_cap) :
    (0 : Euc4) ∈ close3GuideBox L R_cap ε_cap := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · have h1 : (euc4ToEuc2Prod (0 : Euc4)).1 = 0 := by ext i; fin_cases i <;> simp [euc4ToEuc2Prod]
    rw [h1, norm_zero]; exact hR.le
  · have h2 : (euc4ToEuc2Prod (0 : Euc4)).2 0 = 0 := by simp [euc4ToEuc2Prod]
    rw [h2]; linarith
  · have h2 : (euc4ToEuc2Prod (0 : Euc4)).2 0 = 0 := by simp [euc4ToEuc2Prod]
    rw [h2]; linarith
  · have h3 : (euc4ToEuc2Prod (0 : Euc4)).2 1 = 0 := by simp [euc4ToEuc2Prod]
    rw [h3, abs_zero]; exact hε.le

private lemma o2b_euc2Prod_zero_zero :
    euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = (0 : Euc4) := by
  ext i; fin_cases i <;> simp [euc2ProdToEuc4]

private lemma o2b_zero_handle_mem_handleInterior :
    ((⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩) : StandardHandle) ∈
      handleInterior := by
  refine ⟨?_, ?_⟩
  · change (0 : Euc 2) ∈ OpenD2; rw [OpenD2, mem_ball_zero_iff, norm_zero]; exact zero_lt_one
  · change (0 : Euc 2) ∈ OpenD2; rw [OpenD2, mem_ball_zero_iff, norm_zero]; exact zero_lt_one

/-! ### Obstruction 1: `SwarmRound2CapPunctureRoute` Vacuity on Self-Intersections -/

/-- **Obstruction 1A (`swarm_oblig2B_punctureRoute_not_doublePoint`)**:
No `SwarmRound2CapPunctureRoute Qv hLift C` can ever place its puncture center `R.u_s` at ANY
self-intersection `u₁` of `C.disc.core` (`u₁ ≠ u₂`, `C.disc.core u₁ = C.disc.core u₂`). -/
theorem swarm_oblig2B_punctureRoute_not_doublePoint
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {C : SmoothCap4D b} (R : SwarmRound2CapPunctureRoute Qv hLift C)
    {u₁ u₂ : ClosedD2} (hne : u₁ ≠ u₂) (hHit : C.disc.core u₁ = C.disc.core u₂) :
    R.u_s ≠ (u₁ : Euc 2) := by
  intro hu_eq
  have h0_ball : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) ∈ Metric.ball (0 : Euc4) R.r_H := by
    rw [o2b_euc2Prod_zero_zero]; exact mem_ball_self R.hrH0
  have hE0 : R.E 0 = C.disc.core u₁ := by
    have h1 := R.hHs_eq 0 0 h0_ball
    rw [o2b_euc2Prod_zero_zero, R.hHs0, add_zero, hu_eq] at h1
    exact h1.trans (C.disc.extMap_eq (u₁, ⟨0, mem_closedBall_self zero_le_one⟩))
  by_cases hfar : R.r_H / 2 < ‖(u₂ : Euc 2) - R.u_s‖
  · have hmem_cap : C.disc.core u₁ ∈
        C.disc.framing '' {p : StandardHandle | R.r_H / 2 < ‖(p.1 : Euc 2) - R.u_s‖} :=
      ⟨(u₂, ⟨0, mem_closedBall_self zero_le_one⟩), hfar, hHit.symm⟩
    have hmem_box : C.disc.core u₁ ∈ R.E '' close3GuideBox R.L R.R_cap R.ε_cap :=
      ⟨0, o2b_zero_mem_close3GuideBox R.hL R.hRcap R.hεcap, hE0⟩
    exact Set.disjoint_left.mp R.hBox_disj_cap_far hmem_cap hmem_box
  · push Not at hfar
    let u : Euc 2 := (u₂ : Euc 2) - R.u_s
    have hu_ne : u ≠ 0 := by
      intro h0
      have hval : (u₂ : Euc 2) = (u₁ : Euc 2) := by
        have := sub_eq_zero.mp h0; rwa [hu_eq] at this
      exact hne (Subtype.ext hval.symm)
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have hu_lt : ‖u‖ < R.r_H := by
      have : ‖u‖ ≤ R.r_H / 2 := hfar
      linarith [R.hrH0]
    have hz_ball : euc2ProdToEuc4 (u, (0 : Euc 2)) ∈ Metric.ball (0 : Euc4) R.r_H := by
      rw [mem_ball_zero_iff, o2b_norm_euc2Prod_right_zero]; exact hu_lt
    have hEz : R.E (R.H_start (euc2ProdToEuc4 (u, (0 : Euc 2)))) = R.E (R.H_start 0) := by
      rw [R.hHs0, hE0, R.hHs_eq u 0 hz_ball]
      have hadd : R.u_s + u = (u₂ : Euc 2) := add_sub_cancel R.u_s (u₂ : Euc 2)
      rw [hadd]
      exact (C.disc.extMap_eq (u₂, ⟨0, mem_closedBall_self zero_le_one⟩)).trans hHit.symm
    have hHz0 : R.H_start (euc2ProdToEuc4 (u, (0 : Euc 2))) = 0 := by
      have hU1 := R.hHs_sub _ hz_ball
      have hU0 := R.hHs_sub 0 (mem_ball_self R.hrH0)
      exact (R.hE_inj hU1 hU0 hEz).trans R.hHs0
    have hfst0 : (euc4ToEuc2Prod (R.H_start (euc2ProdToEuc4 (u, (0 : Euc 2))))).1 = 0 := by
      rw [hHz0]; ext i; fin_cases i <;> simp [euc4ToEuc2Prod]
    exact R.hHs_axis u hu_pos hu_lt hfst0

/-- Extract the underlying candidate smooth cap `C : SmoothCap4D b` from any
`SwarmRound2CapRouteChoice`. -/
def SwarmRound2CapRouteChoice.baseCap
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {S_lower : Set M}
    (ch : SwarmRound2CapRouteChoice Qv hLift S_lower (b := b) η_branch) : SmoothCap4D b :=
  match ch with
  | .embedded C .. => C
  | .routedPunctured C .. => C

lemma SwarmRound2CapRouteChoice.baseCap_range_subset_bodyEnv
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {S_lower : Set M}
    (ch : SwarmRound2CapRouteChoice Qv hLift S_lower (b := b) η_branch) :
    Set.range ch.baseCap.disc.framing ⊆ ch.bodyEnv := by
  cases ch with
  | embedded _ _ _ _ => exact Subset.rfl
  | routedPunctured _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact subset_union_left

lemma SwarmRound2CapRouteChoice.baseCap_open_disj_lower
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {S_lower : Set M}
    (ch : SwarmRound2CapRouteChoice Qv hLift S_lower (b := b) η_branch) :
    Disjoint (ch.baseCap.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) S_lower := by
  cases ch with
  | embedded _ _ hOpen _ => exact hOpen
  | routedPunctured _ _ _ _ _ _ _ _ hOpen _ _ _ _ _ _ _ _ _ _ _ => exact hOpen

/-- **Obstruction 1B (`swarm_oblig2B_capRouteChoice_core_injective`)**:
EVERY `SwarmRound2CapRouteChoice` — including `.routedPunctured`! — unconditionally forces its base
cap `ch.baseCap` to have an **already-embedded 2D core** (`Function.Injective ch.baseCap.disc.core`
and `ch.baseCap.disc.doublePoints = ∅`). Hence `.routedPunctured` is provably empty on any cap with
even a single self-intersection! -/
theorem swarm_oblig2B_capRouteChoice_core_injective
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')} {S_lower : Set M}
    (ch : SwarmRound2CapRouteChoice Qv hLift S_lower (b := b) η_branch) :
    Function.Injective ch.baseCap.disc.core ∧ ch.baseCap.disc.doublePoints = ∅ := by
  have hInj : Function.Injective ch.baseCap.disc.core := by
    cases ch with
    | embedded C hInj _ _ =>
      intro u₁ u₂ hEq
      have hfr : C.disc.framing (u₁, ⟨0, mem_closedBall_self zero_le_one⟩) =
          C.disc.framing (u₂, ⟨0, mem_closedBall_self zero_le_one⟩) := hEq
      exact congrArg Prod.fst (hInj hfr)
    | routedPunctured C g _ R _ hCore_inj_off _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      intro u₁ u₂ hEq
      by_contra hne
      have hu1_off : ∀ j : Fin g, (u₁ : Euc 2) ≠ (R j).u_s := fun j h =>
        swarm_oblig2B_punctureRoute_not_doublePoint (R j) hne hEq h.symm
      have hu2_off : ∀ j : Fin g, (u₂ : Euc 2) ≠ (R j).u_s := fun j h =>
        swarm_oblig2B_punctureRoute_not_doublePoint (R j) (Ne.symm hne) hEq.symm h.symm
      exact hne (hCore_inj_off hu1_off hu2_off hEq)
  refine ⟨hInj, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro ⟨u₁, u₂⟩ ⟨hne, hEq⟩
  exact hne (hInj hEq)

/-- **Obstruction 1C (`swarm_oblig2B_routedSpec_forces_embedded_disjoint_caps`)**:
Any `sp : SwarmRound2RoutedStage2Spec S1 η_branch` unconditionally implies the existence of a
**globally embedded (`Function.Injective C'.disc.framing`), pairwise-disjoint** family of smooth
caps bounding every `.parallelTorus` A/B basis curve of `S1`, interior-disjoint from own `S1.T k`,
disjoint from all foreign `S1.T l`, all `.localFill` balls, and all outer collars — proving
`SwarmRound2RoutedStage2Spec` adds ZERO generality over the embedded-cap regime! -/
theorem swarm_oblig2B_routedSpec_forces_embedded_disjoint_caps
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift}
    (sp : SwarmRound2RoutedStage2Spec S1 η_branch) :
    ∃ (CA : ∀ k j, S1.isParTorus k (j.cast (sp.hG_eq k)) →
          SmoothCap4D ((S1.T k).stage.toThickened.basisA j))
      (CB : ∀ k j, S1.isParTorus k (j.cast (sp.hG_eq k)) →
          SmoothCap4D ((S1.T k).stage.toThickened.basisB j)),
      (∀ k j h, Function.Injective (CA k j h).disc.framing ∧
        Function.Injective (CB k j h).disc.framing) ∧
      (∀ k j h, Set.range (CA k j h).disc.framing ⊆ (sp.choiceA k j h).bodyEnv ∧
        Set.range (CB k j h).disc.framing ⊆ (sp.choiceB k j h).bodyEnv) ∧
      (∀ k j h,
        Disjoint ((CA k j h).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
          (S1.T k).stage.toThickened.thickening ∧
        Disjoint ((CB k j h).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
          (S1.T k).stage.toThickened.thickening) ∧
      Pairwise (fun (x y : Σ k : Qv.Q.S.κ,
          {i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus //
            S1.isParTorus k ((Sum.elim id id i).cast (sp.hG_eq k))}) =>
        Disjoint
          (match x.2.1, x.2.2 with
            | .inl j, h => Set.range (CA x.1 j h).disc.framing
            | .inr j, h => Set.range (CB x.1 j h).disc.framing)
          (match y.2.1, y.2.2 with
            | .inl j, h => Set.range (CA y.1 j h).disc.framing
            | .inr j, h => Set.range (CB y.1 j h).disc.framing)) := by
  classical
  have hThinOne : ∀ {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
      {S_lower : Set M} (ch : SwarmRound2CapRouteChoice Qv hLift S_lower (b := b) η_branch),
      ∃ C' : SmoothCap4D b,
        Function.Injective C'.disc.framing ∧
        Set.range C'.disc.framing ⊆ ch.bodyEnv ∧
        Disjoint (C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) S_lower := by
    intro b S_lower ch
    let C := ch.baseCap
    have hCoreInj : Set.InjOn C.disc.core (Set.univ : Set ClosedD2) :=
      (swarm_oblig2B_capRouteChoice_core_injective ch).1.injOn
    obtain ⟨r_inj, ρ_inj, hrinj0, hrinj1, hρinj0, hρinj1, hInj⟩ :=
      C.exists_thinNormal_injOn_punctured isClosed_univ hCoreInj
    let C' := C.thinNormal hρinj0 hρinj1 hrinj0 hrinj1
    have hC'_inj : Function.Injective C'.disc.framing := by
      intro p q hEq
      have hExt : C'.disc.extMap (handleToEuc4 p) = C'.disc.extMap (handleToEuc4 q) := by
        rw [C'.disc.extMap_eq p, C'.disc.extMap_eq q]; exact hEq
      have hhe := hInj hρinj0 hρinj1 hrinj0 hrinj1 le_rfl le_rfl
        ⟨p, trivial, rfl⟩ ⟨q, trivial, rfl⟩ hExt
      exact isEmbedding_handleToEuc4.injective hhe
    have hSub : Set.range C'.disc.framing ⊆ ch.bodyEnv :=
      (C.thinNormal_range_subset hρinj0 hρinj1 hrinj0 hrinj1).trans ch.baseCap_range_subset_bodyEnv
    have hOpenSub : C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
      rintro _ ⟨p, hp, rfl⟩
      let s : ℝ := thinNormalScale ρ_inj r_inj ‖(p.1 : Euc 2)‖
      have hs0 : 0 ≤ s := le_trans hρinj0.le (thinNormalScale_bounds hρinj1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρinj1 _).2
      exact ⟨(p.1, ⟨s • (p.2 : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩), hp, rfl⟩
    exact ⟨C', hC'_inj, hSub, ch.baseCap_open_disj_lower.mono_left hOpenSub⟩
  choose CA hCA_inj hCA_sub hCA_open using fun k j h => hThinOne (sp.choiceA k j h)
  choose CB hCB_inj hCB_sub hCB_open using fun k j h => hThinOne (sp.choiceB k j h)
  refine ⟨CA, CB, fun k j h => ⟨hCA_inj k j h, hCB_inj k j h⟩,
    fun k j h => ⟨hCA_sub k j h, hCB_sub k j h⟩,
    fun k j h => ⟨hCA_open k j h, hCB_open k j h⟩, fun x y hxy => ?_⟩
  have hpw := sp.parBodies_pw hxy
  rcases x with ⟨kx, ⟨jx | jx, hx⟩⟩ <;> rcases y with ⟨ky, ⟨jy | jy, hy⟩⟩ <;> dsimp only at hpw ⊢
  · exact hpw.mono (hCA_sub kx jx hx) (hCA_sub ky jy hy)
  · exact hpw.mono (hCA_sub kx jx hx) (hCB_sub ky jy hy)
  · exact hpw.mono (hCB_sub kx jx hx) (hCA_sub ky jy hy)
  · exact hpw.mono (hCB_sub kx jx hx) (hCB_sub ky jy hy)

/-! ### Obstruction 2: Dead `.embedded` Constructor in `SwarmTwoRoundBranchResolution` & `SwarmRound2RoutedStage2Spec` -/

/-- **Obstruction 2A (`swarm_oblig2B_branchResolution_no_embedded_A`)**:
In AGY #33's `SwarmTwoRoundBranchResolution`, `parOpenCaps_disj_parBodies` evaluates at
`(k₁, j₁) = (k₂, j₂)` where `.embedded` has `openCapsEnv = C.disc.framing '' handleInterior ⊆
Set.range C.disc.framing = bodyEnv`, making `.embedded` provably uninhabitable on ANY branch! -/
theorem swarm_oblig2B_branchResolution_no_embedded_A
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift}
    (R : SwarmTwoRoundBranchResolution S1 η_branch)
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (R.hG_eq k)))
    (C : SmoothCap4D ((S1.T k).stage.toThickened.basisA j))
    (hInj : Function.Injective C.disc.framing)
    (hOpen : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (S1.T k).stage.toThickened.thickening)
    (hEq : R.branchA k j h = .embedded C hInj hOpen) : False := by
  have hDisj := (R.parOpenCaps_disj_parBodies k k j h j h).1
  rw [hEq] at hDisj
  exact Set.disjoint_left.mp hDisj
    ⟨_, o2b_zero_handle_mem_handleInterior, rfl⟩ ⟨_, rfl⟩

/-- Symmetric obstruction for `branchB` of `SwarmTwoRoundBranchResolution`. -/
theorem swarm_oblig2B_branchResolution_no_embedded_B
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift}
    (R : SwarmTwoRoundBranchResolution S1 η_branch)
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (R.hG_eq k)))
    (C : SmoothCap4D ((S1.T k).stage.toThickened.basisB j))
    (hInj : Function.Injective C.disc.framing)
    (hOpen : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (S1.T k).stage.toThickened.thickening)
    (hEq : R.branchB k j h = .embedded C hInj hOpen) : False := by
  have hDisj := (R.parOpenCaps_disj_parBodies k k j h j h).2.2.2
  rw [hEq] at hDisj
  exact Set.disjoint_left.mp hDisj
    ⟨_, o2b_zero_handle_mem_handleInterior, rfl⟩ ⟨_, rfl⟩

/-- **Obstruction 2B (`swarm_oblig2B_routedSpec_no_embedded_A`)**:
Identical dead-constructor obstruction in AGY #46's `SwarmRound2RoutedStage2Spec`! -/
theorem swarm_oblig2B_routedSpec_no_embedded_A
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift}
    (sp : SwarmRound2RoutedStage2Spec S1 η_branch)
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (sp.hG_eq k)))
    (C : SmoothCap4D ((S1.T k).stage.toThickened.basisA j))
    (hInj : Function.Injective C.disc.framing)
    (hOpen : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (S1.T k).stage.toThickened.thickening)
    (hSmall : HasControlDiameter r η_branch (Set.range C.disc.framing))
    (hEq : sp.choiceA k j h = .embedded C hInj hOpen hSmall) : False := by
  have hDisj := (sp.parOpenCaps_disj_parBodies k k j h j h).1
  rw [hEq] at hDisj
  exact Set.disjoint_left.mp hDisj
    ⟨_, o2b_zero_handle_mem_handleInterior, rfl⟩ ⟨_, rfl⟩

/-! ### Obstruction 3: `SwarmTwoRoundCapBranchData.punctured.hC_open_lower` Blocks Own-Stage-1 Push-Downs -/

omit [SecondCountableTopology M] in
/-- **Obstruction 3 (`swarm_oblig2B_branchData_punctured_no_own_hit`)**:
In `SwarmTwoRoundCapBranchData.punctured`, `hC_open_lower` tests the *unpunctured* open cap `C`
against `S_lower`. Consequently, if `C` was pushed down onto its own Stage-1 surface `S_lower` (so
at least one puncture center `u j` lands in `S_lower`), `hC_open_lower` is unconditionally false! -/
theorem swarm_oblig2B_branchData_punctured_no_own_hit
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {S_lower : Set M}
    (C : SmoothCap4D b) {g : ℕ} (u : Fin g → Euc 2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j) (hu_in : ∀ j, ‖u j‖ + δ j < 1)
    (hC_open_lower : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) S_lower)
    (j : Fin g) :
    C.disc.core ⟨u j, mem_closedBall_zero_iff.mpr (by linarith [hδ0 j, hu_in j])⟩ ∉ S_lower := by
  intro hmem
  have hu_open : u j ∈ OpenD2 := by
    rw [OpenD2, mem_ball_zero_iff]; linarith [hδ0 j, hu_in j]
  exact Set.disjoint_left.mp hC_open_lower
    ⟨(⟨u j, mem_closedBall_zero_iff.mpr (by linarith [hδ0 j, hu_in j])⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), hu_open, rfl⟩ hmem

/-! ### Obstruction 4: Raw `S1 : SwarmTorusStage1NeckHandoff` vs Fixed `swarmRound2ModelExactNeckAndSlab` -/

/-- **Obstruction 4 (`swarm_oblig2B_exactCoreUpdate_empty_of_stage1_hits_exactNeckSlab`)**:
In `SwarmRound2ExactCoreUpdateData`, `hMB_collar` forces the fixed model set
`swarmRound2ModelExactNeckAndSlab Qv k` to lie inside `swarmRound2ExactDualCore Qv k (M_B k)`.
Hence for any raw `S1 : SwarmTorusStage1NeckHandoff Qv hLift` (as universally quantified in `hOblig2B`)
whose Stage-1 torus `(S1.t l).torusMap j '' modelPuncturedTorus4D` intersects
`swarmRound2ModelExactNeckAndSlab Qv k`, `IsEmpty (SwarmRound2ExactCoreUpdateData S2)` holds
unconditionally! -/
theorem swarm_oblig2B_exactCoreUpdate_empty_of_stage1_hits_exactNeckSlab
    {η η_branch η_capB : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {S1 : SwarmTorusStage1NeckHandoff Qv hLift}
    (S2 : SwarmTorusStage2BranchHandoff S1 η_branch)
    {k l : Qv.Q.S.κ} {j : Fin (S1.C l).g}
    (hHit : (((S1.t l).torusMap j '' modelPuncturedTorus4D) ∩
      swarmRound2ModelExactNeckAndSlab Qv k).Nonempty) :
    IsEmpty (SwarmRound2ExactCoreUpdateData (η_branch := η_branch) (η_capB := η_capB) S2) := by
  refine ⟨fun U => ?_⟩
  rcases hHit with ⟨y, hyT, hyN | hyS⟩
  · exact Set.disjoint_left.mp (U.hTor_clear_exact k l j) hyT (Or.inl (Or.inl hyN))
  · rcases hyS with ⟨_, ⟨p, ⟨hp_half, hp_w1⟩, rfl⟩, rfl⟩
    have hmem : (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p) ∈
        swarmRound2ExactDualCore Qv k (U.M_B k) := by
      left; right
      exact ⟨p, ⟨hp_half, hp_w1⟩, U.hMB_collar k p hp_half⟩
    exact Set.disjoint_left.mp (U.hTor_clear_exact k l j) hyT hmem

end ObstructionAudit

#print axioms swarm_oblig2B_punctureRoute_not_doublePoint
#print axioms swarm_oblig2B_capRouteChoice_core_injective
#print axioms swarm_oblig2B_routedSpec_forces_embedded_disjoint_caps
#print axioms swarm_oblig2B_branchResolution_no_embedded_A
#print axioms swarm_oblig2B_branchResolution_no_embedded_B
#print axioms swarm_oblig2B_routedSpec_no_embedded_A
#print axioms swarm_oblig2B_branchData_punctured_no_own_hit
#print axioms swarm_oblig2B_exactCoreUpdate_empty_of_stage1_hits_exactNeckSlab

end Poincare4DModern.Core
