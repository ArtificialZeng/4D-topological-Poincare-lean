import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_62_SelectiveExactStepF4D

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
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {Z_slab : Set M} {C0 : Sub24Stage0CleanFamily η_fill Qv hLift oc S1 Z_slab}
  {B : S24CStepBRawCollars η_fill Qv hLift oc S1 Z_slab C0}
  {K_par : Set M}

/-- All points of the original B framing meeting a permitted full torus
are in the attaching boundary. In particular, a moved core point, which
avoids the Stage-1 obstacle, cannot be such an old framing point. -/
theorem cdx24_oldB_framing_parContact_wall
    (k l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    {y : M} (hOld : y ∈ Set.range (oc.toF3S2.clean.capB k).disc.framing)
    (hTor : y ∈ (SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
      swarmFullThickTorus4D) :
    y ∈ v0Stage4Obs Qv := by
  obtain ⟨p,rfl⟩ := hOld
  have hBody := (SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).subset_body_union_puncture hTor
  have hp : ¬ (p.1 : Euc 2) ∈ OpenD2 := fun hp =>
    Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc oc (k,true) l) ⟨p,hp,rfl⟩ hBody
  have hnorm : ‖(p.1 : Euc 2)‖ = 1 :=
    le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
      (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
  let pb : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hnorm⟩
  refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, Or.inr ⟨pb, ?_⟩⟩))
  exact (oc.toF3S2.clean.capB k).disc.agrees_boundary pb |>.symm

/-- Only tubes belonging to original interior B hits must be protected.
The support information comes from the actual countable Step-E.2
construction and not from a global guard-coverage assumption. -/
theorem cdx24_exact_sep_of_Bhit_tube_clear
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε oc.toF3S2.clean.carrierUnion S1)
    (hZcl : IsClosed Z_slab) (hZdisj : Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv))
    (hKcl : IsClosed K_par)
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift oc S1 Z_slab C0 B K_par)
    (hTube : ∀ h : Sub24E2PHitIdx D, h.1.2.1.2 = true →
      Disjoint ((D.W h.1.1).Ψ_W '' Metric.thickening (D.W h.1.1).r_W parabLens4D)
        (cdx24FullParUnion Qv)) :
    Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) := by
  obtain ⟨E2,hSupport⟩ := cdx24_stepE2_with_hitSupport Qv hLift hFull oc S1 Z_slab hZcl hZdisj C0 B hKcl D
  apply cdx24_stepF_exact_of_MB_clear Qv hLift hFull oc S1 hClear C0 B hKcl D E2
  intro k l sgn a ρ ha0 ha hρ0 hρ
  rw [Set.disjoint_left]
  rintro y ⟨u,rfl⟩ hy
  rcases E2.hM1_mov (k,true) u with hEq | hMoved
  · exact Set.disjoint_left.mp (oc.toF3S2.validB.hCoreDisjPar k l sgn ha0 ha hρ0 hρ)
      ⟨u,hEq.symm⟩ hy
  · have hFr := (E2.M_1 (k,true)).disc.range_core_subset ⟨u,rfl⟩
    rcases hSupport (k,true) hFr with hOld | ⟨h,heq,hW⟩
    · apply hMoved.1
      refine Or.inl (Or.inl (Or.inl (Or.inl ?_)))
      exact cdx24_oldB_framing_parContact_wall k l sgn ha0 ha hρ0 hρ hOld hy
    · have hB : h.1.2.1.2 = true := congrArg Prod.snd heq
      apply Set.disjoint_left.mp (hTube h hB) hW
      obtain ⟨z,hz,hzEq⟩ := hy
      rw [(SwarmV5.swarmLiftParTorus Qv hLift l sgn
        (extra05_abs_le_16_of_le ha0 ha) hρ0 (extra05_rho_le_32_of_le ha hρ)).torusMap_eq z] at hzEq
      exact Set.mem_iUnion.mpr ⟨l,_,⟨sgn,a,ρ,ha0,ha,hρ0,hρ,z,hz,rfl⟩,hzEq⟩

/-- Genuine exact-output branch even with nontrivial A-cap hits and
parallel punctures: no B-interior hit means no protecting tube is needed. -/
theorem cdx24_exact_sep_of_no_Bhit
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε oc.toF3S2.clean.carrierUnion S1)
    (hZcl : IsClosed Z_slab) (hZdisj : Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv))
    (hKcl : IsClosed K_par)
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift oc S1 Z_slab C0 B K_par)
    (hNoB : ∀ i k p v, p ∈ parabLensInt2D →
      (D.W i).wCore p ≠ (oc.toF3S2.clean.capB k).disc.core v) :
    Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) := by
  apply cdx24_exact_sep_of_Bhit_tube_clear hFull hClear hZcl hZdisj hKcl D
  intro h hh
  rcases h with ⟨⟨i,⟨k,b⟩,p,v⟩,hp,heq⟩
  change b = true at hh
  subst b
  exact (hNoB i k p v hp heq).elim

end
#print axioms cdx24_oldB_framing_parContact_wall
#print axioms cdx24_exact_sep_of_Bhit_tube_clear
#print axioms cdx24_exact_sep_of_no_Bhit
end Poincare4DModern.Core
