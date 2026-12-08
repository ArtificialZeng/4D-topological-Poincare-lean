import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TaperSpec4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EntryGap4D

/-! A compact source annulus suffices for the remaining R2B entry test. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- A cutoff on the shell widths can be selected before the wide plan. Under
that cutoff the V1 radial gap and the bounded middle clearance leave only
the compact transition annulus to check on the actual straightened map. -/
noncomputable def cdxAstra25_taperSpec_of_transition_band
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {Body : Extra05ESub25BodyData G}
    (X : CdxAstra25TaperInputs Body)
    (hSmall : ∀ x j, let y := (Body.branch x).target j
      X.toV1.ε_s x j + 3 * X.toV1.ε_t0 x j <
        Classical.choose (cdxAstra25_exists_outer_entry_clear_threshold
          (isB := y.2.1.isRight) (X.toV1.tr_opp y)))
    (hBand : ∀ x j (z : Euc4), let y := (Body.branch x).target j
      let Q := r2b_09b_straightEntryMap (X.toV1.tr_opp y)
        (X.toV1.τ_star x j) (X.toV1.φ_star x j) (X.toV1.s_star x j)
        (X.toV1.ε_s x j) (X.toV1.ε_t0 x j) (X.toV1.ε_t1 x j) (X.toV1.sgn x j) (X.entryBundle x j).c_Lam
      59/64 ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 61/64 → ‖euc4SndCLM z‖ ≤ 1 →
        (G.C (s2bOppBranch y)).disc.extMap (Q z) ∉
          ⋃ w : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch w).bodyEnv) :
    CdxAstra25TaperSpec Body where
  toCdxAstra25TaperInputs := X
  hEntry_clear_body := by
    intro x j z
    dsimp only
    intro hlo hhi hw
    let y := (Body.branch x).target j
    let Z : Set M := ⋃ w : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch w).bodyEnv
    by_cases hL : ‖euc4FstCLM z‖ ≤ 59/64
    · exact cdxAstra25_middle_entry_clear (X.entryBundle x j)
        (X.toV1.hp_params x j).hεt1_pos (X.hδτ_gt x j) Z
        (X.hMiddle_clear_body x j) hlo.le hL hw
    by_cases hH : 61/64 ≤ ‖euc4FstCLM z‖
    · exact (Classical.choose_spec (cdxAstra25_exists_outer_entry_clear_threshold
          (isB := y.2.1.isRight) (X.toV1.tr_opp y))).2
        (X.toV1.hp_params x j) (X.toV1.hτ_tight x j) (X.toV1.hφ_tight x j)
        (X.toV1.hs_tight x j) (hSmall x j) (X.entryBundle x j) Z
        (X.toV1.hEntry_and_corridor_clear_body x j).2.1 z hH hhi hw
    exact hBand x j z (le_of_not_ge hL) (le_of_not_ge hH) hw

#print axioms cdxAstra25_taperSpec_of_transition_band
end Poincare4DModern.Core
