import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_29_RawStereoInputs4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00D2B_LocalizedRawSphere4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Connect the now compiled actual localized raw-sphere builder to
the independent relative-frame puncture construction. The adapter
copies every field and retains the actually chosen sheet threshold. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

def cdx25B2_rawSphere_of_s31s
    {η η_cap η_pre2 η_sep η_sixth : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {Z_body : Set M} {k : Qv.Q.S.κ}
    (L : S31SLocRawSphere (η_sixth := η_sixth) Qv hLift S1 sep Z_body k) :
    Cdx25B2RawSphereData (η_sixth := η_sixth) Qv hLift S1 sep Z_body k where
  Th := L.Th
  S_fin := L.S_fin
  hReg := L.hReg
  hFinDP := L.hFinDP
  r₀ := L.r₀
  hr₀_pos := L.hr₀_pos
  hr₀_lt := L.hr₀_lt
  hr₀_le := L.hr₀_le
  o_s := L.o_s
  ho_pos := L.ho_pos
  ho_lt := L.ho_lt
  hDP_in_sheets := L.hDP_in_sheets
  hSheet_core_eq := L.hSheet_core_eq
  hSheet_hits_only := L.hSheet_hits_only
  hFraming_sub := L.hFraming_sub
  hFraming_disj_body := L.hFraming_disj_body
  hFraming_disj_foreignStage1 := L.hFraming_disj_foreignStage1
  hFraming_disj_ownTori := L.hFraming_disj_ownTori
  hFraming_disj_localFill := L.hFraming_disj_localFill
  hFraming_disj_collar := L.hFraming_disj_collar
  hCore_clear_capBdy := L.hCore_clear_capBdy
  hCore_clear_neckSlab := L.hCore_clear_neckSlab
  x_hit := L.x_hit
  hx_inner := L.hx_inner
  hx_ret := L.hx_ret
  Φ_str := L.Φ_str
  hΦ_snd := L.hΦ_snd
  r_str_box := L.r_str_box
  hr_str_pos := L.hr_str_pos
  hΦ_fix_out := L.hΦ_fix_out
  hBox_ret := L.hBox_ret
  ε_punc := L.ε_punc
  hε_pos := L.hε_pos
  hε_lt := L.hε_lt
  U_ret := L.U_ret
  hUret_open := L.hUret_open
  hUret_sub := L.hUret_sub
  hFstr_cd := L.hFstr_cd
  hFstr_bij := L.hFstr_bij
  hFstr_inj := L.hFstr_inj
  hFstr_ret_img := L.hFstr_ret_img
  γ_punc := L.γ_punc
  hγ_cd := L.hγ_cd
  hγ_sphere := L.hγ_sphere
  hγ_0 := L.hγ_0
  hγ_neck := L.hγ_neck
  hγ_inj := L.hγ_inj
  hγ_imm := L.hγ_imm
  hγ_core_eq := L.hγ_core_eq
  hγ_in_imgOpenBall := L.hγ_in_imgOpenBall
  hRet_graph_iff := L.hRet_graph_iff

/-- Actual localized unpunctured sphere exists under the frozen inputs. -/
theorem cdx25B2_rawSphere_exists
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hRetNS : ∀ m l : Qv.Q.S.κ, m ≠ l →
      Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (Z_body : Set M) (hZbody_cl : IsClosed Z_body)
    (hBody_clear_exact : ∀ m : Qv.Q.S.κ, Disjoint Z_body (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    (k : Qv.Q.S.κ) :
    Nonempty (Cdx25B2RawSphereData (η_sixth := s31sSixthCapRadius η_fill) Qv hLift S1 sep Z_body k) := by
  obtain ⟨L⟩ := s31s_build_locRawSphere η_fill Qv hLift hFull outCaps ownProbe S1
    hS1_own hRetNS sep Z_body hZbody_cl hBody_clear_exact k
  exact ⟨cdx25B2_rawSphere_of_s31s L⟩

#print axioms cdx25B2_rawSphere_of_s31s
#print axioms cdx25B2_rawSphere_exists
end Poincare4DModern.Core
