import OriginalArcInputsLiteral

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualRepairedSphereCleanArcs
open Set Metric Function
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualOriginalC3TransverseAssembly ActualOriginalUnitPlaneNative
open ActualOriginalImmersionCapPair ActualImmersionSelfPairs
open ActualTruncatedThirdCoreIncidence (t₁)

theorem originalUnitFootInteriorTarget_holds : originalUnitFootInteriorTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g hUnit
  obtain ⟨ψ,hSource,hCross,hFormula,_⟩ := hUnit
  have hEq : (originalDiskGluing T w (originalHit T w) : ℂ) =
      originalSourceCollar (T.kinkCount 2 w)
        (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) (1/8,7/36) := by
    rw [← hCross]
    exact (hFormula _ hSource).2.2.2.2
  rw [mem_ball_zero_iff, hEq, originalSourceCollar_norm _ _ _ (by norm_num)]
  exact mul_lt_mul_of_pos_right
    (by simpa only [add_comm] using add_lt_add_left ActualTruncatedThirdCoreIncidence.t₁_gt 1)
    (FiniteKinkPorts.outerRadius_pos _)

theorem diskSelfPairsSubtypeTarget_holds : diskSelfPairsSubtypeTarget := by
  intro X g R hPairs
  let f : closedBall (0 : ℂ) R × closedBall (0 : ℂ) R → ℂ × ℂ :=
    fun p => (p.1.val,p.2.val)
  have hf : Injective f := by
    intro p q hpq
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst hpq)
    · exact Subtype.ext (congrArg Prod.snd hpq)
  apply (hPairs.preimage hf.injOn).subset
  intro p hp
  exact ⟨p.1.property,p.2.property,
    (fun he => hp.1 (Subtype.ext he)),hp.2⟩

end Poincare4D.ActualRepairedSphereCleanArcs
#print axioms Poincare4D.ActualRepairedSphereCleanArcs.originalUnitFootInteriorTarget_holds
#print axioms Poincare4D.ActualRepairedSphereCleanArcs.diskSelfPairsSubtypeTarget_holds
