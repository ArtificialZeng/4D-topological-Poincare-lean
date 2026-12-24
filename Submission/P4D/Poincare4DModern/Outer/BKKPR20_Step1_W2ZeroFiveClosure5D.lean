import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ZeroElimination5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2FivePairCancellation5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2DistinctInitial5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ObligationV2_5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Elimination of both extremal indices from the actual cap-free initial
Morse source, preserving all radial walls until the final verticalization.
This uses the actual bounded-width compact 0/1 and 4/5 cancellations and
the locally finite sequential limit, not a prescribed global edit plan. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- Perform the countably many extremal cancellations on the genuine
wall-trapped source. All surviving indices are unchanged, and every
trajectory continues to have the uniform wall-trapped spread bound. -/
theorem w2_eliminate_all_zero_five_wallTrapped
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (hd : W2LocalDistinctCriticalHeights5D S)
    (hcap : W2CapFreeSlabs5D S) (hδ : ∀ t : HalfLine, δ t ≤ 1/8) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧
      T.δ_wall = S.δ_wall ∧ T.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D T ∧
      (∀ p : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) p →
        (T.critIdx p).1 ≠ 0 ∧ (T.critIdx p).1 ≠ 5) := by
  let J : Set (Fin 6) := {0,5}
  obtain ⟨T,C',hw,hr,hcut,hwall,hi,hd',hbad⟩ :=
    w2_eliminate_wallTrapped_from_local_moves S C hd hcap J 12 (fun A CA hDA hCA p hp hj => by
      change A.critIdx p ∈ ({0,5}:Set (Fin 6)) at hj
      rw [Set.mem_insert_iff,Set.mem_singleton_iff] at hj
      rcases hj with hh|hh
      · exact w2_cancel_one_zero_wallTrapped A CA hDA hCA hδ p hp (congrArg Fin.val hh)
      · exact w2_eliminate_one_five_wallTrapped A CA hDA hCA.2.2 hδ p hp (congrArg Fin.val hh))
  refine ⟨T,C',hw,hr,hcut,hwall,hi,hd',?_⟩
  intro p hp
  constructor
  · intro h
    have he : T.critIdx p = (0:Fin 6) := Fin.ext (by simpa using h)
    exact hbad p hp (by simp [J,he])
  · intro h
    have he : T.critIdx p = (5:Fin 6) := Fin.ext (by simpa using h)
    exact hbad p hp (by simp [J,he])

/-- Prepared no-extremum source before verticalization: preserve the
actual cap-free wall system and the chosen tracking/end-shell controls.
This is the geometry available to the subsequent handle-trading stage. -/
theorem exists_w2_no05_capFree_wallTrapped_topShellPaths_5d [ContractibleSpace P]
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) (hδ : ∀ t : HalfLine, δ t ≤ 1/8) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T),
      W2No05 T.toBoundedSpread ∧ W2CapFreeSlabs5D T ∧ W2LocalDistinctCriticalHeights5D T ∧
      HasControlledEndPaths5D T.toBoundedSpread 1 ∧
      (∀ (x : P) (t : unitInterval),
        dist (T.Wctrl.r (cappedBottom U (L₀ (t, x)))) (T.Wctrl.r (cappedBottom U x)) <
          δ (T.Wctrl.r (cappedBottom U (L₀ (t, x))))) ∧
      HasControlledPaths (fun u : U => (T.Wctrl.r (cappedTop U u)).1) (1 / 2) := by
  obtain ⟨Wctrl,htrack,htop⟩ :=
    exists_proper_control_map_cappedCylinder_with_L0_and_topPaths hU D eU L₀ hL₀_proper δ hδ
  obtain ⟨T₀,C₀,hW₀,hc₀,hc₁,hc₂,hd⟩ :=
    exists_w2_distinct_capFree_wallTrapped_selfIndexed_with_collar_5d hU D eU Wctrl hδ
  obtain ⟨T,C,hW,hr,hcut,hwall,hi,hd',hNo05⟩ :=
    w2_eliminate_all_zero_five_wallTrapped T₀ C₀ hd ⟨hc₀,hc₁,hc₂⟩ hδ
  have hcap : W2CapFreeSlabs5D T := by
    unfold W2CapFreeSlabs5D
    rw [hr,hcut]
    exact ⟨hc₀,hc₁,hc₂⟩
  have hW' : T.Wctrl = Wctrl := hW.trans hW₀
  have htrack' : ∀ (x : P) (t : unitInterval),
      dist (T.Wctrl.r (cappedBottom U (L₀ (t,x)))) (T.Wctrl.r (cappedBottom U x)) <
        δ (T.Wctrl.r (cappedBottom U (L₀ (t,x)))) := by rw [hW'];exact htrack
  have htop' : ∀ (u₁ u₂ : U) (a b : ℝ),
      a ≤ (T.Wctrl.r (cappedTop U u₁)).1 → (T.Wctrl.r (cappedTop U u₁)).1 ≤ b →
      a ≤ (T.Wctrl.r (cappedTop U u₂)).1 → (T.Wctrl.r (cappedTop U u₂)).1 ≤ b →
      ∃ α : Path u₁ u₂, ∀ s : unitInterval,
        a - 1 / 2 ≤ (T.Wctrl.r (cappedTop U (α s))).1 ∧
        (T.Wctrl.r (cappedTop U (α s))).1 ≤ b + 1 / 2 := by rw [hW'];exact htop
  refine ⟨T,C,hNo05,hcap,hd',hasControlledEndPaths5D_of_L0_and_topPaths hδ L₀ T.toBoundedSpread htrack' htop',htrack',?_⟩
  intro x y
  obtain ⟨α,hα⟩ := htop' x y (min (T.Wctrl.r (cappedTop U x)).1 (T.Wctrl.r (cappedTop U y)).1)
    (max (T.Wctrl.r (cappedTop U x)).1 (T.Wctrl.r (cappedTop U y)).1)
    (min_le_left _ _) (le_max_left _ _) (min_le_right _ _) (le_max_right _ _)
  exact ⟨α,by rintro _ ⟨t,rfl⟩;exact hα t⟩

/-- The actual first stage, from the given capped-cylinder data, now has
no extrema, vertical collars, and the original chosen tracking and
controlled-end-path maps. No universal arbitrary-field cancellation
plan is needed. -/
theorem exists_w2_no05_initial_topShellPaths_5d [ContractibleSpace P]
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) (hδ : ∀ t : HalfLine, δ t ≤ 1/8) :
    ∃ (S : BoundedSpreadMorseStructure5D hU D eU δ) (C : BoundedSpreadBoundaryCollar5D S),
      W2No05 S ∧ W2CollarVertical5D C ∧ HasControlledEndPaths5D S 1 ∧
      (∀ (x : P) (t : unitInterval),
        dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
          δ (S.Wctrl.r (cappedBottom U (L₀ (t, x))))) ∧
      HasControlledPaths (fun u : U => (S.Wctrl.r (cappedTop U u)).1) (1 / 2) := by
  obtain ⟨Wctrl,htrack,htop⟩ :=
    exists_proper_control_map_cappedCylinder_with_L0_and_topPaths hU D eU L₀ hL₀_proper δ hδ
  obtain ⟨T₀,C₀,hW₀,hc₀,hc₁,hc₂,hd⟩ :=
    exists_w2_distinct_capFree_wallTrapped_selfIndexed_with_collar_5d hU D eU Wctrl hδ
  obtain ⟨T₁,C₁,hW₁,hr₁,hcut₁,hwall₁,hi₁,hd₁,hNo05⟩ :=
    w2_eliminate_all_zero_five_wallTrapped T₀ C₀ hd ⟨hc₀,hc₁,hc₂⟩ hδ
  obtain ⟨T,C,φ,R,hW,hr,hcut,_,hF,hi,hsrc,hzero,hφ,hφs,hquad,hR,hcb,_,hmodel⟩ :=
    exists_morseGrad2_adapted_structure_5d T₁ C₁
  obtain ⟨S,C',hSW,hSr,hSF,hSi,_,_,hvert,_,_⟩ :=
    exists_w2_verticalized_boundedSpread_5d T C
  have hW_eq : S.Wctrl = Wctrl := hSW.trans (hW.trans (hW₁.trans hW₀))
  have htrackS : ∀ (x : P) (t : unitInterval),
      dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
        δ (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) := by
    rw [hW_eq]
    exact htrack
  have htopS : ∀ (u₁ u₂ : U) (a b : ℝ),
      a ≤ (S.Wctrl.r (cappedTop U u₁)).1 → (S.Wctrl.r (cappedTop U u₁)).1 ≤ b →
      a ≤ (S.Wctrl.r (cappedTop U u₂)).1 → (S.Wctrl.r (cappedTop U u₂)).1 ≤ b →
      ∃ α : Path u₁ u₂, ∀ s : unitInterval,
        a - 1 / 2 ≤ (S.Wctrl.r (cappedTop U (α s))).1 ∧
        (S.Wctrl.r (cappedTop U (α s))).1 ≤ b + 1 / 2 := by
    rw [hW_eq]
    exact htop
  have hNo : W2No05 S := by
    intro p hp
    rw [hSF,hF] at hp
    rw [hSi,hi]
    exact hNo05 p hp
  refine ⟨S,C',hNo,hvert,hasControlledEndPaths5D_of_L0_and_topPaths hδ L₀ S htrackS htopS,htrackS,?_⟩
  intro x y
  obtain ⟨α,hα⟩ := htopS x y (min (S.Wctrl.r (cappedTop U x)).1 (S.Wctrl.r (cappedTop U y)).1)
    (max (S.Wctrl.r (cappedTop U x)).1 (S.Wctrl.r (cappedTop U y)).1)
    (min_le_left _ _) (le_max_left _ _) (min_le_right _ _) (le_max_right _ _)
  exact ⟨α,by rintro _ ⟨t,rfl⟩;exact hα t⟩

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.w2_eliminate_all_zero_five_wallTrapped
#print axioms Poincare4DModern.Outer.exists_w2_no05_initial_topShellPaths_5d
#print axioms Poincare4DModern.Outer.exists_w2_no05_capFree_wallTrapped_topShellPaths_5d
