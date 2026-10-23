import TerminalNormalProductsTarget
import TerminalOpenTubesTarget

/-! Assembly conditional only on the exact frozen original open-tube producer.
The final Main must discharge this input from the committed author proof. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTerminalNormalProducts
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageConnectingSpine
open ActualFiniteStageMappingCylinder ActualFiniteStageRays ActualStageBoundaryLayers
open ActualPositiveStageCollar ActualTerminalAnnularShadows

theorem terminalNormalProducts_of_openTubes
    (h : ActualTerminalOpenTubesNext.terminalOpenTubesTarget) : terminalNormalProductsTarget := by
  classical
  intro T N
  choose E hm ho hn hz using (h T N).1
  refine ⟨{
    tube := fun i => E i.1 i.2
    marked := fun i => hm i.1 i.2
    ambient_open := fun i => (positiveRay_openEmbedding T N).comp
      ((ho i.1 i.2).prodMap IsOpenEmbedding.id)
    top_marked := ?_
    normal_zero := ?_
    annulus := ?_
    avoids_negative := ?_
    avoids_spine := ?_
    disjoint := ?_
  }⟩
  · intro i p
    change actualRay T N (E i.1 i.2 p,1) = _
    rw [actualRay_one]
    exact hm i.1 i.2 p
  · intro i z t
    change actualRay T N (E i.1 i.2 (z,normalZero T N i),t.val) = _
    rw [show E i.1 i.2 (z,normalZero T N i) = originalCircle T N i z from hz i.1 i.2 z]
  · intro i r s hr hrs p
    change actualRay T N (E i.1 i.2 (p.1,normalZero T N i),Icc.convexComb r s p.2) = _
    rw [show E i.1 i.2 (p.1,normalZero T N i) = originalCircle T N i p.1 from hz i.1 i.2 p.1]
    rfl
  · intro i p hp
    exact hn i.1 i.2 p.1 ((ray_negative_iff T N _ p.2.val p.2.property).mp hp)
  · intro i p
    exact actualRay_away T N _ p.2.val p.2.property
  · intro i j hij
    rw [disjoint_left]
    rintro _ ⟨p,rfl⟩ ⟨q,hq⟩
    have he := positive_injective T N p.2.property q.2.property hq.symm
    have hc := congrArg Subtype.val (congrArg Prod.fst he)
    change (E i.1 i.2 p.1).val = (E j.1 j.2 q.1).val at hc
    rw [hm,hm] at hc
    exact disjoint_left.mp ((h T N).2 i j hij) ⟨p.1,rfl⟩ ⟨q.1,hc.symm⟩

end Poincare4D.ActualTerminalNormalProducts
#print axioms Poincare4D.ActualTerminalNormalProducts.terminalNormalProducts_of_openTubes
