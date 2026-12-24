import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_12_ExactV3Bridge4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Only modified B-cap core points need full shell clearance to restore the original output.
The rest inherit the all-parameter clearance of the outward B cap. -/
theorem cdx24_restore_sep_of_moved_MB_off_shell
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift oc S1)
    (hMoved : ∀ k (u : ClosedD2),
      (sep.M_B1 k).disc.core u = (oc.toF3S2.clean.capB k).disc.core u ∨
        (sep.M_B1 k).disc.core u ∉ s24cParTorusShellUnion Qv) :
    Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) := by
  refine ⟨sep.toSeparatedCapsV2 ?_⟩
  intro k l sgn α ρ hα0 hα hρ0 hρ
  rw [Set.disjoint_left]
  rintro y ⟨u, rfl⟩ hy
  rcases hMoved k u with heq | hsafe
  · exact Set.disjoint_left.mp (oc.toF3S2.validB.hCoreDisjPar k l sgn hα0 hα hρ0 hρ)
      ⟨u, heq.symm⟩ hy
  · apply hsafe
    rcases hy with ⟨z, hz, hEq⟩
    rw [((SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap_eq z)] at hEq
    exact Set.mem_iUnion.mpr ⟨l, swarmParTorusMap sgn α ρ z,
      s24c_parTorus_subset_modelParTorusShell sgn hα0 hα hρ0 hρ ⟨z, hz, rfl⟩, hEq⟩

/-- An alternative sufficient moved-point guard: clearance of every original body and puncture
carrier suffices without asking for full-shell clearance of the Whitney discs. -/
theorem cdx24_restore_sep_of_moved_MB_off_carrier
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift oc S1)
    (hMoved : ∀ k (u : ClosedD2),
      (sep.M_B1 k).disc.core u = (oc.toF3S2.clean.capB k).disc.core u ∨
        ∀ l, (sep.M_B1 k).disc.core u ∉
          (Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing) :
    Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) := by
  refine ⟨sep.toSeparatedCapsV2 ?_⟩
  intro k l sgn α ρ hα0 hα hρ0 hρ
  rw [Set.disjoint_left]
  rintro y ⟨u, rfl⟩ hy
  rcases hMoved k u with heq | hsafe
  · exact Set.disjoint_left.mp (oc.toF3S2.validB.hCoreDisjPar k l sgn hα0 hα hρ0 hρ)
      ⟨u, heq.symm⟩ hy
  · exact hsafe l ((SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).subset_body_union_puncture hy)

end
#print axioms cdx24_restore_sep_of_moved_MB_off_shell
#print axioms cdx24_restore_sep_of_moved_MB_off_carrier
end Poincare4DModern.Core
