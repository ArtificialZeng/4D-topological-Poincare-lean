import TerminalAnnularShadowsTarget
import TerminalAttachingCircles

/-! The actual original terminal circles supply the generic positive-band
construction. No circle or embedding is a remaining input. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTerminalAnnularShadows
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageConnectingSpine
open ActualFiniteStageMappingCylinder ActualFiniteStageRays ActualStageBoundaryLayers
open ActualTerminalAttachingCirclesProof

variable (T : LevelTree) (N : ℕ)

def originalCircle (i : TerminalPort T N) : C(loopCircle,PositiveBoundary T N) :=
  terminalCircle T N i.1 i.2

theorem originalCircles_disjoint :
    Pairwise (fun i j => Disjoint (range (originalCircle T N i))
      (range (originalCircle T N j))) := by
  rintro ⟨v,k⟩ ⟨v',k'⟩ hij
  have hd : Disjoint
      (range fun z => stageBlock T N N le_rfl v (ExplicitFiniteGeneratorTubes.coreCircle (T.sign N v) k z))
      (range fun z => stageBlock T N N le_rfl v' (ExplicitFiniteGeneratorTubes.coreCircle (T.sign N v') k' z)) := by
    by_cases hv : v = v'
    · subst v'
      exact ports_disjoint T N v k k' (fun hk => hij (by cases hk; rfl))
    · exact vertices_disjoint T N v v' k k' hv
  rw [disjoint_left]
  rintro _ ⟨z,rfl⟩ ⟨w,hw⟩
  have he := congrArg Subtype.val hw
  change (terminalCircle T N v' k' w).val = (terminalCircle T N v k z).val at he
  rw [terminalCircle_val,terminalCircle_val] at he
  exact disjoint_left.mp hd ⟨z,rfl⟩ ⟨w,he⟩

/-- All fields refer to the original quotient, original ports, and original rays. -/
def actualTerminalShadowFamily : TerminalShadowFamily T N where
  circle := originalCircle T N
  marked i := terminalCircle_val T N i.1 i.2
  circle_embedded i := isClosedEmbedding_terminalCircle T N i.1 i.2
  circle_avoids_negative i := terminalCircle_not_negative T N i.1 i.2
  circles_disjoint := originalCircles_disjoint T N
  annuli_embedded i r s hr hrs := shadow_closedEmbedding T N _ r s
    (injective_terminalCircle T N i.1 i.2) hr hrs
  top_marked i r z := by
    rw [shadow_one]
    change actualRay T N (originalCircle T N i z,1) = _
    rw [actualRay_one]
    exact terminalCircle_val T N i.1 i.2 z
  endpoints i r s z := ⟨shadow_zero T N _ r s z,shadow_one T N _ r s z⟩
  avoids_spine i r s hr hrs := shadow_away T N _ r s hr hrs.le
  avoids_negative i r s hr hrs p := by
    intro h
    have he := (shadow_negative_iff T N _ r s hr hrs.le p).mp h
    exact terminalCircle_not_negative T N i.1 i.2 p.1 he
  level_slices i r s hr hrs := shadow_slice T N _ r s hr hrs
  annuli_disjoint i j hij r s u v hr hrs hu huv :=
    shadows_disjoint T N _ r s _ (originalCircles_disjoint T N hij) u v hr hrs hu huv

theorem terminalAnnularShadowsTarget_holds : terminalAnnularShadowsTarget :=
  fun T N => ⟨actualTerminalShadowFamily T N⟩

end Poincare4D.ActualTerminalAnnularShadows
#print axioms Poincare4D.ActualTerminalAnnularShadows.terminalAnnularShadowsTarget_holds
