import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_03_ChildAObstructionAndChildBTransfer4D

/-!
# Sub2.5: consequences for the exact frozen ChildA and ChildB hypotheses

The factory input list is literal. The A factory implies opposite-cap containment
for both boundary bases, and supplies the B package whenever the indicated
meridian-envelope budget holds. A violation of the new necessary containment
condition at any actual admissible input disproves the full A factory.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ExactFactoryConsequences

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

include hFull probe hε hεA hClear Sel

/-- The unrestricted quantification in the literal A factory forces BOTH basis
attaching regions of every admissible input body into the SAME opposite cap. -/
theorem cdx25p1_childAFactory_forces_both_bases
    (hP2 : Extra05ESub25_ChildACapFactory)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus) :
    let y := (Body.branch x).target j
    let l := r2bChildATargetLabel sep y
    Set.range ((Body.branch x).bA j).map ∪ Set.range ((Body.branch x).bB j).map ⊆
      (if y.2.1.isRight then Set.range (sep.M_A1 l).disc.framing
       else Set.range (sep.M_B1 l).disc.framing) := by
  obtain ⟨DA⟩ := hP2 η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel Body
  obtain ⟨DB⟩ := hP2 η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel (cdx25p1_swapBody Body)
  refine Set.union_subset ?_ (cdx25p1_swapped_childA_forces_bB_sub_Mcap Body DB x j)
  rintro _ ⟨q, rfl⟩
  exact DA.hSub_Mcap x j ⟨q.1, (DA.CA x j).disc.agrees_boundary q⟩

/-- Any genuine admissible input violating the two-basis containment condition
refutes the original factory, without a change to its quantifiers or radii. -/
theorem cdx25p1_childAFactory_obstruction18AB
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    (hNot :
      let y := (Body.branch x).target j
      let l := r2bChildATargetLabel sep y
      ¬ (Set.range ((Body.branch x).bA j).map ∪ Set.range ((Body.branch x).bB j).map ⊆
        (if y.2.1.isRight then Set.range (sep.M_A1 l).disc.framing
         else Set.range (sep.M_B1 l).disc.framing))) :
    ¬ Extra05ESub25_ChildACapFactory := by
  intro hP2
  exact hNot (cdx25p1_childAFactory_forces_both_bases Qv hLift hFull outCaps probe
    hε hεA S1 hClear sep G Sel Body hP2 x j)

/-- Reduction to the literal ChildA factory plus only the specified A-target
envelope diameter. This is a local implication, not a proof of the A factory. -/
theorem cdx25p1_childB_of_childAFactory_and_MA_budget
    (hP2 : Extra05ESub25_ChildACapFactory)
    (hMA_small : ∀ x (j : Fin (Body.branch x).genus),
      ((Body.branch x).target j).2.1.isRight = true →
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill)
        (Set.range (sep.M_A1 (r2bChildATargetLabel sep ((Body.branch x).target j))).disc.framing)) :
    Nonempty (Extra05ESub25ChildBData Body) := by
  obtain ⟨D⟩ := hP2 η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel
    (cdx25p1_swapBody Body)
  exact cdx25p1_childB_of_swapped_childA Body D
    (fun l => (s31c_sub25_cball_props Qv sep l).1)
    (fun l => (s31c_sub25_cball_props Qv sep l).2)
    hMA_small

/-- For a body all of whose punctures target the opposite B cap, the literal
A factory alone already supplies the entire literal B package. -/
theorem cdx25p1_childB_of_childAFactory_all_B_targets
    (hP2 : Extra05ESub25_ChildACapFactory)
    (hTargets : ∀ x (j : Fin (Body.branch x).genus),
      ((Body.branch x).target j).2.1.isRight = false) :
    Nonempty (Extra05ESub25ChildBData Body) := by
  refine cdx25p1_childB_of_childAFactory_and_MA_budget Qv hLift hFull outCaps probe
    hε hεA S1 hClear sep G Sel Body hP2 ?_
  intro x j h
  rw [hTargets x j] at h
  exact Bool.noConfusion h

end ExactFactoryConsequences

/-- The native meridian-envelope radius is strictly smaller than the given
Round-1 separated-cap radius. The available MA1 bounds cannot be substituted
for the merTube bounds by radius monotonicity. -/
theorem cdx25p1_merTube_radius_lt_sep_radius (η_fill : ControlRadius) (t : HalfLine) :
    stage4TwoRoundEta_v4 η_fill t < extra05_r1WhitRadius η_fill t := by
  have hL : ∀ x y : HalfLine,
      |extra05_r1SlabClearRadius η_fill x - extra05_r1SlabClearRadius η_fill y| ≤ dist x y := by
    unfold extra05_r1SlabClearRadius
    exact chainControlRadius_one_lipschitz _ (by omega)
  have hPre : extra05_r1PreSlabRadius η_fill t < extra05_r1SlabClearRadius η_fill t := by
    unfold extra05_r1PreSlabRadius
    rw [chainControlRadius_eq_div_of_one_lipschitz _ hL]
    norm_num
    linarith [(extra05_r1SlabClearRadius η_fill).pos t]
  exact ((extra05_twoRoundEta_le_r1PreSlab η_fill t).trans_lt hPre).trans_le
    (extra05_r1SlabClear_le_r1Whit η_fill t)

#print axioms cdx25p1_childAFactory_forces_both_bases
#print axioms cdx25p1_childAFactory_obstruction18AB
#print axioms cdx25p1_childB_of_childAFactory_and_MA_budget
#print axioms cdx25p1_childB_of_childAFactory_all_B_targets
#print axioms cdx25p1_merTube_radius_lt_sep_radius

end Poincare4DModern.Core
