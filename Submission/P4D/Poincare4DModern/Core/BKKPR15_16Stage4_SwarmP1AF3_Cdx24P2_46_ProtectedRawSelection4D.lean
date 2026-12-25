import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_45_ProtectedRawAssembly4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option maxRecDepth 4096

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
namespace SwarmV5
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private S1BuiltNeck s1nParPuncSet s1n_build_single_glued_neck s1n_cast_heq s1n_central_core_disj_own_collar s1n_eq_rec_apply s1n_exists_outer_bands s1n_isClosed_caps_union s1n_isClosed_outerCollars_union s1n_isCompact_parPuncSet s1n_locallyFinite_reindex s1n_parPuncSet_mono s1n_parTorus_mid_sub_parPuncSet s1n_parTorus_punctured_disj_whitney s1n_tgReflY2D_zero s1n_thin_ge_band s1n_thin_lt_band
  from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_02A_Stage1ClosedLocalFillRaw4D

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

set_option maxHeartbeats 2400000 in
/-- Native Stage-1 selection with one additional excluded core point
per label and arbitrary positive local-fill tangential radius caps. -/
theorem cdx24P2_exists_stage1_excluded_hit_local_caps_raw
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (α_cap ρ_cap : Qv.Q.S.κ → ℝ)
    (hα_cap : ∀ l, 0 < α_cap l) (hρ_cap : ∀ l, 0 < ρ_cap l)
    (a_min : Qv.Q.S.κ → ℝ) (ha_min : ∀ k, a_min k < 1 / 2)
    (ρ_min_cap : Qv.Q.S.κ → ℝ) (hρ_min_cap : ∀ k, 0 < ρ_min_cap k)
    (x_excl : Qv.Q.S.κ → ClosedD2)
    (hExcl_rad : ∀ k (j : Fin (swarmS1Choice Qv k).g),
      (swarmS1Choice Qv k).radiusMax j < ‖(x_excl k : Euc 2) - (swarmS1Choice Qv k).u j‖)
    (hExcl_shell : ∀ k, (Qv.Q.S.whitney k).core (x_excl k) ∉ sub24NarrowClosedShellUnion Qv)
    (δ_local_cap : ∀ k, Fin (swarmS1Choice Qv k).g → ℝ)
    (hδ_local : ∀ k j, 0 < δ_local_cap k j)
    {Z_neck : Set M} (hZ_closed : IsClosed Z_neck)
    (hZ_clear : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < 1 / 2 →
      (Qv.Q.S.whitney l).core x ≠ Qv.Q.q l → x ≠ x_excl l →
      (Qv.Q.S.whitney l).core x ∉ Z_neck) :
    ∃ (S1 : SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ k, a_min k ≤ S1.B.a k) ∧
      (∀ k, (S1.ρ k).1 ≤ ρ_min_cap k) ∧
      (∀ k j, match S1.kind k j with
        | .localFill .. =>
            Disjoint
              ((S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
                ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ ≤ (S1.δ k).1 j}))
              (Z_neck ∪ ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
                Set.range (Qv.capSmooth m c).disc.framing)
        | .parallelTorus l sgn α ρ_par hα hρ0 hρ _ _ =>
            0 < α ∧ α ≤ α_cap l ∧ α ≤ 1 / 200 ∧
            ρ_par ≤ ρ_cap l ∧ ρ_par ≤ α / 8 ∧
            (∃ K_n : Set M, IsCompact K_n ∧
              (S1.t k).torusMap j '' modelPuncturedTorus4D ⊆
                K_n ∪ (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D ∧
              Disjoint K_n (Z_neck ∪ ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
                Set.range (Qv.capSmooth m c).disc.framing) ∧
              ∀ z ∈ modelPuncturedTorus4D,
                (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16 →
                  (S1.t k).torusMap j z ∈ K_n) ∧
                (¬ (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16) →
                  (S1.t k).torusMap j z ∈
                    (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D)) ∧
            (∀ z ∈ torusThickOpenDom ∩ (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusOpenDom,
              (7 / 16 : ℝ) ^ 2 < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
                ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 →
              z ∈ (S1.t k).torusOpenDom j ∧
              (S1.t k).torusMap j z = (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap z)) ∧
      (∀ k m c, Disjoint (S1.B.swarmRetainedBase S1.ρ k)
        (Set.range (Qv.capSmooth m c).disc.framing)) ∧
      V0Stage1ClosedLocalFillClear S1 ∧
      (∀ k j, (S1.δ k).1 j ≤ δ_local_cap k j) := by
  cdx24P2_raw_stage_1
  cdx24P2_raw_stage_2
  cdx24P2_raw_stage_3
  cdx24P2_raw_stage_4

#print axioms cdx24P2_exists_stage1_excluded_hit_local_caps_raw
end
end SwarmV5
end Poincare4DModern.Core





