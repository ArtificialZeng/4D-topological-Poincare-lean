import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_08_EmbeddedFramingFactoryObstruction4D

/-!
# Necessary native-budget localization for the unmodified ChildB factory

The meridian envelope has two short links to the selected Round-1 B-cap.
An arbitrary Body whose B attachment is too remote cannot have this package.
-/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Envelope
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
  (hLift : SwarmCliffordModelLiftEq_v5 Qv)
  (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
  (outCaps : Sub24OutwardCaps Qv hLift)
  (probe : Sub24ForeignBaseProbe Qv hLift)
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
  (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
  (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
  (hClear : P1AStage4Stage1Clear ε
    (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
  (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
  (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
  (Sel : Extra05EPunctureSelection G)
  (Body : Extra05ESub25BodyData G)





/-- The literal B envelope forces every point of the cap framing, including
its entire attaching region, within 41/20 native radii (in control space)
of some point of the chosen Round-1 B-cap framing. -/
theorem cdx25p1_childB_envelope_near_MB1
    (D : Extra05ESub25ChildBData Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    (y : M) (hy : y ∈ Set.range (D.CB x j).disc.framing) :
    ∃ z ∈ Set.range (sep.M_B1 (D.m_dual x j)).disc.framing,
      dist (r y) (r z) < (41 / 20 : ℝ) * stage4TwoRoundEta_v4 η_fill (r y) := by
  let η := stage4TwoRoundEta_v4 η_fill
  have hLip (u v : HalfLine) : |η u - η v| ≤ (1/20 : ℝ) * dist u v := by
    unfold η stage4TwoRoundEta_v4 stage4PieceRadius_A3
    simpa only [stage4PieceRadius_A3, Nat.cast_ofNat, show (4 : ℝ) * 5 = 20 by norm_num] using
      chainControlRadius_lipschitz (stage4LoopFillRadius_A3
        (stage4PieceRadius_A3 (stage4PieceRadius_A3 η_fill))) (show 1 ≤ 5 by omega) u v
  have hS (a : M) (ha : a ∈ D.S_dual x j) :
      ∃ z ∈ Set.range (sep.M_B1 (D.m_dual x j)).disc.framing,
        dist (r a) (r z) < η (r a) := by
    rcases D.hSdual_sub x j ha with ha' | ha'
    · obtain ⟨z, hzC, hzB⟩ := D.hCM x j
      exact ⟨z, hzB, D.hCball_small x j a ha' z hzC⟩
    · exact ⟨a, ha', by rw [dist_self]; exact η.pos _⟩
  rcases D.hSub_merS x j hy with hyT | hyS
  · obtain ⟨a, haT, haS⟩ := D.hMerS x j
    obtain ⟨z, hz, haz⟩ := hS a haS
    have hya := D.hMer_small x j y hyT a haT
    have hηa : η (r a) - η (r y) ≤ (1/20 : ℝ) * dist (r a) (r y) :=
      (le_abs_self _).trans (hLip _ _)
    rw [dist_comm (r a) (r y)] at hηa
    refine ⟨z, hz, ?_⟩
    change dist (r y) (r z) < (41 / 20 : ℝ) * η (r y)
    have htri := dist_triangle (r y) (r a) (r z)
    change dist (r y) (r a) < η (r y) at hya
    linarith
  · obtain ⟨z, hz, hdist⟩ := hS y hyS
    exact ⟨z, hz, hdist.trans (by change η (r y) < _ * η (r y); linarith [η.pos (r y)])⟩

include hFull probe hε hεA hClear Sel

/-- A concrete admissible B-attaching point outside the native-radius
neighbourhood of every Round-1 B framing refutes the exact B factory. -/
theorem cdx25p1_childBFactory_obstruction_of_remote_attachment
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    (p : attachingRegion)
    (hFar : ∀ m (z : M), z ∈ Set.range (sep.M_B1 m).disc.framing →
      (41 / 20 : ℝ) * stage4TwoRoundEta_v4 η_fill (r (((Body.branch x).bB j).map p)) ≤
        dist (r (((Body.branch x).bB j).map p)) (r z)) :
    ¬ Extra05ESub25_ChildBCapFactory := by
  intro hP3
  obtain ⟨D⟩ := hP3 η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel Body
  obtain ⟨z, hz, hNear⟩ := cdx25p1_childB_envelope_near_MB1
    (Qv := Qv) (hLift := hLift) (outCaps := outCaps) (S1 := S1) (sep := sep) (G := G) (Body := Body) D x j (((Body.branch x).bB j).map p) ⟨p.1, (D.CB x j).disc.agrees_boundary p⟩
  exact (not_lt_of_ge (hFar (D.m_dual x j) z hz)) hNear

end Envelope
#print axioms cdx25p1_childB_envelope_near_MB1
#print axioms cdx25p1_childBFactory_obstruction_of_remote_attachment
end Poincare4DModern.Core
