import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_04_EnrichedV3BControlledSupplyToHP1A_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_05_RealChartSignedWallFiberIff4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Convex real-wall footprints to enriched controlled supply

This module removes the separate local exit-path premise in the real-wall
patch adapter by an exact convex-footprint argument. Its input is still
a geometric certificate on the actual Stage-2 surface, not a construction
of that surface. In particular, the root implication below is conditional
on production of the round-one witness and these certificates on the
same Stage-2 handoff.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section RealWallExit

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {K' : Set M} {b : FramedDiskBoundary M K'}

/-- Exact real-chart patch data, with a convex projected bad set in each
support ball instead of an assumed exit path. The exterior and the
torus portions are genuinely required to be full-width clear. -/
structure CdxSolUltraConvexRealPatches
    (Qv : P1APreparedStage3Output_v5 η P) (st : SmoothModelSurfaceStage4D b) where
  n : ℕ
  c : Fin n → Euc 2
  d : Fin n → ℝ
  D : Fin n → ℝ
  hd : ∀ i, 0 ≤ d i
  hD : ∀ i, d i < D i
  hRoom : ∀ i, closedBall (c i) (D i) ⊆ cdxAstraV3BOpenBase st.toThickened.genus
  hSep : ∀ i j, i ≠ j → Disjoint (closedBall (c i) (D i)) (closedBall (c j) (d j))
  hIn34 : ∀ i u, u ∈ closedBall (c i) (d i) → ‖u‖ < (3 / 4 : ℝ)
  hTor_clear : ∀ j : Fin st.toThickened.genus,
    Disjoint (st.torusMap j '' modelPuncturedTorus4D) (v6StepDKbB Qv)
  hOutside_full : ∀ (u : Euc 2), ‖u‖ < 1 →
    (∀ j : Fin st.toThickened.genus,
      punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j‖) →
    (∀ i, u ∉ closedBall (c i) (d i)) →
    ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv
  l_of : Fin n → Qv.Q.S.κ
  θ_of : Fin n → ℝ
  θ₀_of : Fin n → ℝ
  e_of : Fin n → ℝ
  hθ_of : ∀ i, |θ_of i| ≤ 3 / 4
  he_of : ∀ i, |e_of i| ≤ 1 / 4
  ru_of : Fin n → Euc 2 → ℝ
  w_of : Fin n → Euc 2 → ℝ
  hru_pos : ∀ i u, u ∈ closedBall (c i) (d i) → 0 < ru_of i u
  hru_le : ∀ i u, u ∈ closedBall (c i) (d i) → ru_of i u ≤ 3 / 2
  hw_le : ∀ i u, u ∈ closedBall (c i) (d i) → |w_of i u| ≤ 2
  hPatch_realChart : ∀ i u, u ∈ closedBall (c i) (d i) → ∀ v : ClosedD2,
    st.baseMap (euc2ProdToEuc4 (u, v.1)) =
      swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_of i)
        (WithLp.toLp 2 ![ru_of i u, w_of i u, v.1 0, v.1 1])
  hConvex : ∀ i, Convex ℝ
    {u | u ∈ closedBall (c i) (d i) ∧
      ru_of i u = 1 ∧ w_of i u ^ 2 + Real.sin (θ_of i) ^ 2 ≤ 1}

/-- A clear point inside a patch exits through the outer room, avoiding
all wall contacts. This uses the actual signed-wall membership identity
for points inside the patch, and full clearance outside every patch.
No exit-path existence is taken as an input. -/
theorem cdxSolUltra_exit_of_convexRealPatches
    {st : SmoothModelSurfaceStage4D b}
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (J : CdxSolUltraConvexRealPatches Qv st)
    (i : Fin J.n) (u : Euc 2) (hu : u ∈ closedBall (J.c i) (J.d i))
    (hclear : ¬ (J.ru_of i u = 1 ∧ J.w_of i u ^ 2 + Real.sin (J.θ_of i) ^ 2 ≤ 1)) :
    ∃ γ : C(unitInterval, Euc 2), γ 0 = u ∧
      (∀ j, γ 1 ∉ closedBall (J.c j) (J.d j)) ∧
      ∀ s : unitInterval, γ s ∈ cdxAstraV3BOpenBase st.toThickened.genus ∧
        st.baseMap (euc2ProdToEuc4 (γ s, 0)) ∉ v6StepDKbB Qv := by
  let B : Set (Euc 2) := {z | z ∈ closedBall (J.c i) (J.d i) ∧
    J.ru_of i z = 1 ∧ J.w_of i z ^ 2 + Real.sin (J.θ_of i) ^ 2 ≤ 1}
  let a := (J.d i + J.D i) / 2
  have ha0 : 0 < a := by dsimp [a]; linarith [J.hd i, J.hD i]
  have had : J.d i < a := by dsimp [a]; linarith [J.hD i]
  have haD : a < J.D i := by dsimp [a]; linarith [J.hD i]
  have hu_a : u ∈ closedBall (J.c i) a := closedBall_subset_closedBall had.le hu
  have huB : u ∉ B := fun h => hclear h.2
  obtain ⟨y, γ, hγ0, hγ1, hygt, _, hγok⟩ :=
    sub24Seal_convexPatch_rayExit ha0 haD (J.hConvex i) hu_a huB
  have hγroom (s : unitInterval) : γ s ∈ closedBall (J.c i) (J.D i) := by
    rw [mem_closedBall, dist_eq_norm]
    exact (hγok s).1
  have hOther (s : unitInterval) (j : Fin J.n) (hij : i ≠ j) :
      γ s ∉ closedBall (J.c j) (J.d j) :=
    fun hj => (Set.disjoint_left.mp (J.hSep i j hij) (hγroom s) hj)
  refine ⟨γ, hγ0, ?_, ?_⟩
  · intro j
    by_cases hij : i = j
    · subst j
      intro h
      rw [hγ1, mem_closedBall, dist_eq_norm] at h
      linarith
    · exact hOther 1 j hij
  · intro s
    have hroom := J.hRoom i (hγroom s)
    refine ⟨hroom, ?_⟩
    let zero : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
    by_cases hi : γ s ∈ closedBall (J.c i) (J.d i)
    · change st.baseMap (euc2ProdToEuc4 (γ s, zero.1)) ∉ v6StepDKbB Qv
      rw [J.hPatch_realChart i (γ s) hi zero]
      intro hmem
      have hbad := (swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff
        Qv hLift hCorner_pw (J.l_of i) (J.hθ_of i) (J.he_of i)
        (J.hru_pos i _ hi) (J.hru_le i _ hi) (J.hw_le i _ hi) zero).mp hmem
      exact (hγok s).2 ⟨hi, hbad⟩
    · exact J.hOutside_full (γ s) hroom.1 (fun j => (hroom.2 j).le)
        (fun j hj => by
          by_cases hij : i = j
          · subst j; exact hi hj
          · exact hOther s j hij hj) zero

/-- The four StagePaths fields are all obtained from the certificate,
including the local-path requirement proved above. -/
theorem cdxSolUltra_stagePaths_of_convexRealPatches
    {st : SmoothModelSurfaceStage4D b}
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (J : CdxSolUltraConvexRealPatches Qv st) :
    CdxAstraV3BStagePaths st (v6StepDKbB Qv) :=
  swCaseAAlt_realChart_localPatches_to_v3bStagePaths
    Qv hLift hCorner_pw st J.hTor_clear J.c J.d J.D J.hd J.hD
    J.hRoom J.hSep J.hIn34 J.hOutside_full J.l_of J.θ_of J.θ₀_of J.e_of
    J.hθ_of J.he_of J.ru_of J.w_of J.hru_pos J.hru_le J.hw_le J.hPatch_realChart
    (cdxSolUltra_exit_of_convexRealPatches hLift hCorner_pw J)

end RealWallExit

/-- A precise remaining sufficient supply: actual Stage-2 handoffs
carrying both the round-one witness and the real-patch data. This
statement does not assert that such handoffs have been constructed. -/
def CdxSolUltraConvexRealPatchSupply : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
        (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1),
        V0Stage1ClearV3_ClosedLoc ε
          ((outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
            cdxUltra25B_angularReserveUnion Qv) S1 →
        Sub24ProtStage1HalfwayNeck Qv hLift S1 →
        SwM1DonorSepExtra sep →
        ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
          Nonempty (V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1) ∧
          ∀ x : CdxAstraV3B.Label S1,
            Nonempty (CdxSolUltraConvexRealPatches Qv (CdxAstraV3B.grope S2_r1 x).stage)

theorem cdxSolUltra_enriched_v3b_supply_of_convexRealPatchSupply
    (hSupply : CdxSolUltraConvexRealPatchSupply) :
    SwRootWireEnrichedV3BControlledSupply := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 sep hClear hHalf hExtra
  obtain ⟨S2, hW, hPatch⟩ :=
    hSupply η_fill Qv hLift hFull oc probe hε hεA S1 sep hClear hHalf hExtra
  refine ⟨S2, hW, ?_⟩
  intro x
  obtain ⟨J⟩ := hPatch x
  exact cdxSolUltra_stagePaths_of_convexRealPatches hLift
    hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint J

theorem cdxSolUltra_hP1A_v3_of_convexRealPatchSupply
    (hSupply : CdxSolUltraConvexRealPatchSupply) :
    Poincare4DModern.Core.hP1A_v3 :=
  swRootWire_hP1A_v3_of_enriched_v3b_supply
    (cdxSolUltra_enriched_v3b_supply_of_convexRealPatchSupply hSupply)

#print axioms cdxSolUltra_exit_of_convexRealPatches
#print axioms cdxSolUltra_stagePaths_of_convexRealPatches
#print axioms cdxSolUltra_enriched_v3b_supply_of_convexRealPatchSupply
#print axioms cdxSolUltra_hP1A_v3_of_convexRealPatchSupply

end Poincare4DModern.Core
