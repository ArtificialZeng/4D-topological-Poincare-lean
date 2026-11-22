import R3CAssembly
import R3CGraftInhabit
import R3CCollarPushWitness
import R3CBoundaryDome
import B7BExactGraftBoundary

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Topology
open scoped ContinuousMap Manifold

namespace Poincare4D.Row34R3
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3
open Thm51Rows34
open Thm51Rows34.R2 (OrientedCharts FourSpace ImmersedSurface identityAmbient)

def restrictTower {Q : LevelTree} {m : ℕ} (G : GeometricTower Q (m+1)) : RestrictedTower G where
  tower := {
    nonterminal := fun d v => G.nonterminal ⟨d.val, by omega⟩ v
    calibration := G.calibration
    spines := restrictSpines (Nat.le_succ m) G.spines
    smoothStage := (ParentCollarLead.smoothStageTarget_holds_nov18 Q m).some
  }
  spines_eq := rfl

theorem restrictTowerTarget_holds : restrictTowerTarget := fun _ _ G _ => ⟨restrictTower G⟩

/-- The canonical unary restriction has the actual pinned earlier spine and its own atlas.
The inclusion used downstream is the literal continuous embedding. -/
theorem unary_restriction (m : ℕ) :
    ∃ R : RestrictedTower (pinnedTower SmoothStageLead.unaryTree (m+1) (unary_low (m+1))),
      BlockPin R.tower ∧ IsEmbedding (stageMap SmoothStageLead.unaryTree (Nat.le_succ m)) := by
  let G := pinnedTower SmoothStageLead.unaryTree (m+1) (unary_low (m+1))
  refine ⟨restrictTower G, (restrictTower G).pin (pinnedTower_pin _ _ _), ?_⟩
  exact IsEmbedding.of_comp (stageMap _ _).continuous continuous_subtype_val IsEmbedding.subtypeVal

/-- The first corrected collar is a port-indexed collar on the original ports.
The inherited endpoint equations put its top on the last-block physical face. -/
def PortCollar.ofFirst {Q T : LevelTree} {S : SmoothStage Q 3} {I : InternalTower Q 3 T 3}
    (C : ImmersedCleanCollar S I) : PortCollar S I Q id where
  charts := C.charts
  compatible := C.compatible
  annulus a := (C.annuli a).annulus
  extension a := (C.annuli a).extension
  extension_eq a := (C.annuli a).extension_eq
  immersion a := (C.annuli a).immersion
  regular a := (C.annuli a).regular
  in_collar a := (C.annuli a).in_collar
  top_mem a z := by
    rw [((C.annuli a).boundary_eq z).2, (C.shadows.annuli a).top_eq]
    exact last_generator_physicalBoundary Q 3 a z
  bottom_mem a z := by
    rw [((C.annuli a).boundary_eq z).1]
    exact (C.shadows.annuli a).bottom_mem z
  torus := C.torus
  torus_immersion := C.torus_immersion
  torus_regular := C.torus_regular
  incidence := C.incidence
  other_torus := C.other_torus
  other_inward_torus := C.other_inward_torus
  disjoint := C.disjoint
  sphere := C.sphere
  sphere_collar := C.sphere_collar
  sphere_immersion := C.sphere_immersion
  sphere_regular := C.sphere_regular
  geometric_dual := C.geometric_dual
  other_annulus := C.other_annulus
  negligible_union := C.negligible_union

theorem zero_not_mem_annulusInterior (Q : LevelTree) (a : PortIndex Q 3) (z : AnnulusCircle Q a) :
    (z, (0 : ℝ)) ∉ annulusInterior Q a := by simp [annulusInterior]

theorem one_not_mem_annulusInterior (Q : LevelTree) (a : PortIndex Q 3) (z : AnnulusCircle Q a) :
    (z, (1 : ℝ)) ∉ annulusInterior Q a := by simp [annulusInterior]

private theorem collar_torus_rim_check {Q T : LevelTree} {I : InternalTower Q 3 T 3}
    (a : PortIndex Q 3) (K : CollarTorusPush I (distinguishedTorus Q 3 3 le_rfl a.1 a.2))
    (A : OrientedCharts FourSpace (Handle Q))
    (F : ImmersedSurface (identityAmbient A) ((rootIn Q 3).comp K.inward))
    (hF : F.source.regular = univ) :
    ∃ p : S1 × S1,
      (∀ c : OpenPartialHomeomorph FourSpace (Handle Q),
        (rootIn Q 3 (K.track (0,p))) ∉ c.target) ∧
      (rootIn Q 3 (K.inward p)) ∈ (A.chart (rootIn Q 3 (K.inward p))).source := by
  obtain ⟨p, h⟩ := VAX.torus_has_no_chart_at_rim Q 3 a
  refine ⟨p, ?_, A.mem_source _ (F.image_regular p (hF.symm ▸ mem_univ p))⟩
  intro c
  rw [K.initial]
  exact h c

theorem ImmersedCleanCollar.old_rim_off_regular {Q T : LevelTree}
    {S : SmoothStage Q 3} {I : InternalTower Q 3 T 3} (C : ImmersedCleanCollar S I)
    (a : PortIndex Q 3) :
    ∃ p : S1 × S1, (C.torus a).track (0,p) ≠ (C.torus a).inward p := by
  obtain ⟨p, hold, hnew⟩ :=
    collar_torus_rim_check a (C.torus a) C.charts (C.torus_immersion a) (C.torus_regular a)
  refine ⟨p, fun h => ?_⟩
  exact hold (C.charts.chart (rootIn Q 3 ((C.torus a).inward p))).symm (h ▸ hnew)

theorem PortCollar.old_rim_off_regular {Q Q' T' : LevelTree}
    {S : SmoothStage Q' 3} {I : InternalTower Q' 3 T' 3} {p : PortIndex Q 3 → PortIndex Q' 3}
    (C : PortCollar S I Q p) (a : PortIndex Q 3) :
    ∃ z : S1 × S1, (C.torus a).track (0,z) ≠ (C.torus a).inward z := by
  obtain ⟨z, hold, hnew⟩ :=
    collar_torus_rim_check (p a) (C.torus a) C.charts (C.torus_immersion a) (C.torus_regular a)
  refine ⟨z, fun h => ?_⟩
  exact hold (C.charts.chart (rootIn Q' 3 ((C.torus a).inward z))).symm (h ▸ hnew)

theorem CollarChain.first_old_rim_off_regular {Q : LevelTree} {G : GeometricTower Q 3}
    {w : ℕ} (C : CollarChain G w) (a : PortIndex Q 3) :
    ∃ p : S1 × S1, (C.first_collar.torus a).track (0,p) ≠ (C.first_collar.torus a).inward p :=
  C.first_collar.old_rim_off_regular a

open B7Theorem42Actual

theorem oldGraft_and_repaired_on_unary (h41 : theorem41Strong)
    (hs : actualPlacementSmooth h41 (pinnedTower SmoothStageLead.unaryTree 3 (unary_low 3))
      (pinnedTower_pin _ _ _)) :
    let G := pinnedTower SmoothStageLead.unaryTree 3 (unary_low 3)
    let pin := pinnedTower_pin _ _ _
    (∀ (P : ∀ a : PortIndex SmoothStageLead.unaryTree 0, Row4Design.SubTower (m := 2) G a)
        (J : ∀ a, Reembedding (P a).tower 2), ¬ Nonempty (Row4Design.Graft G P J)) ∧
    Nonempty (Graft G (actualP G pin) (actualJ h41 G pin)) := by
  intro G pin
  exact ⟨fun P J => Row4Design.not_nonempty_graft_of_root_seam P J
    Row4Design.R2.unaryRootCollar rfl,
    ⟨actualGraft h41 G pin hs⟩⟩

/-- The row-4 reduction with the actual topological branch and restriction suppliers installed. -/
theorem row4_of_remaining_leaves
    (hA9 : a9Target) (hB4a : lemma31MovesTarget) (hB4b : geometricDualNegligibleTarget)
    (hB5 : towerNeighbourhoodTarget) (hB7b : graftTarget) (hB7c : graftPi1Target)
    (hB8s : embeddedShadowStrong) (hB8c : collarCorrectionTarget) (hB8 : collarChainStepTarget)
    (hB9 : triangularStageTarget) (hB10 : addendumFiveTarget) (hB10' : addendumSevenTarget) :
    theorem41Target ∧ theorem42Target ∧ theorem43Target ∧ theorem44Target ∧
      embeddedShadowTarget ∧ cleanCollarTarget :=
  row4_of_leaves hA9 hB4a hB4b hB5 subTowerTarget_holds hB7b hB7c
    restrictTowerTarget_holds hB8s hB8c hB8 hB9 hB10 hB10'

end Poincare4D.Row34R3
