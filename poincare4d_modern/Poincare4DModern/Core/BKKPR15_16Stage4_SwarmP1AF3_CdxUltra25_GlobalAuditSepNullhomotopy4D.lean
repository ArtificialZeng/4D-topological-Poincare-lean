import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_GlobalShapeFreeProjection4D

/-!
# Initial attaching-core nullhomotopy on the original separated input

No generic-family or puncture-selection certificate is needed for this
explicit contraction. Its open-time image avoids the full initial
obstacle union, including the exact dual core and the full prepared B
attaching region. The contraction may have self-intersections or meet
other contractions. It therefore does not claim an embedded simultaneous
Stage-2 resolution.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

theorem cdxUltra25_originalSep_core_clear
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (u : ClosedD2) (hu : (u : Euc 2) ∈ OpenD2) :
    (extra05E_sub25_initCap sep x).disc.core u ∉
      extra05E_sub25_Zopen Qv S1 ∪ extra05E_sub25_Zcore sep x := by
  rcases x with ⟨k, ⟨j | j, h⟩⟩
  · rintro ((((hT | hObs) | hCresc) | (hExt | hM)))
    · rcases mem_iUnion.mp hT with ⟨l, hl⟩
      by_cases hlk : l = k
      · rw [hlk] at hl
        exact Set.disjoint_left.mp (sep.hCpar_open_disj_ownStage1 k j h).1 ⟨u,hu,rfl⟩ hl
      · exact Set.disjoint_left.mp (sep.hCpar_clear_ext k j h).1 ⟨u,rfl⟩
          (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨l,hlk⟩,hl⟩)))
    · exact Set.disjoint_left.mp (sep.hCpar_open_clear_v0Stage4Obs k j h).1 ⟨u,hu,rfl⟩ hObs
    · rcases mem_iUnion.mp hCresc with ⟨m,hm⟩
      exact Set.disjoint_left.mp (sep.hCpar_open_clear_crescent m k j h).1 ⟨u,hu,rfl⟩ hm
    · exact Set.disjoint_left.mp (sep.hCpar_clear_ext k j h).1 ⟨u,rfl⟩ hExt
    · rcases mem_iUnion.mp hM with ⟨m,hm⟩
      exact Set.disjoint_left.mp (sep.hCpar_disj_M1 m k j h).1 ⟨u,rfl⟩ hm
  · rintro ((((hT | hObs) | hCresc) | (hExt | hM)))
    · rcases mem_iUnion.mp hT with ⟨l, hl⟩
      by_cases hlk : l = k
      · rw [hlk] at hl
        exact Set.disjoint_left.mp (sep.hCpar_open_disj_ownStage1 k j h).2 ⟨u,hu,rfl⟩ hl
      · exact Set.disjoint_left.mp (sep.hCpar_clear_ext k j h).2 ⟨u,rfl⟩
          (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨l,hlk⟩,hl⟩)))
    · exact Set.disjoint_left.mp (sep.hCpar_open_clear_v0Stage4Obs k j h).2 ⟨u,hu,rfl⟩ hObs
    · rcases mem_iUnion.mp hCresc with ⟨m,hm⟩
      exact Set.disjoint_left.mp (sep.hCpar_open_clear_crescent m k j h).2 ⟨u,hu,rfl⟩ hm
    · exact Set.disjoint_left.mp (sep.hCpar_clear_ext k j h).2 ⟨u,rfl⟩ hExt
    · rcases mem_iUnion.mp hM with ⟨m,hm⟩
      exact Set.disjoint_left.mp (sep.hCpar_disj_M1 m k j h).2 ⟨u,rfl⟩ hm

private def cdxUltra25_radialContractionParam (p : unitInterval × BoundaryS1) : ClosedD2 :=
  ⟨p.1.1 • (p.2 : Euc 2), mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_of_nonneg p.1.2.1, mem_sphere_zero_iff_norm.mp p.2.2, mul_one]
    exact p.1.2.2)⟩

private theorem cdxUltra25_radialContractionParam_cont :
    Continuous cdxUltra25_radialContractionParam :=
  ((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

/-- Explicit controlled contraction of every genuine attaching circle on
the original legal separated input, to the center of its original cap.
At all times strictly before the boundary time, the contraction avoids
the full initial open/core obstacle union, not just its B-wall slice. -/
theorem cdxUltra25_originalSep_controlled_nullhomotopy
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    ∃ H : C(unitInterval × BoundaryS1,
      cdxUltra25_relativeCoreComplement (extra05E_sub25_parBdry x)
        (extra05E_sub25_Zopen Qv S1 ∪ extra05E_sub25_Zcore sep x)),
      (∀ w : BoundaryS1, (H (0,w)).1 =
        (extra05E_sub25_initCap sep x).disc.core ⟨0,mem_closedBall_self zero_le_one⟩) ∧
      (∀ w : BoundaryS1, (H (1,w)).1 = cdxUltra25_attachCore (extra05E_sub25_parBdry x) w) ∧
      (∀ p : unitInterval × BoundaryS1, (p.1 : ℝ) < 1 →
        (H p).1 ∉ extra05E_sub25_Zopen Qv S1 ∪ extra05E_sub25_Zcore sep x) ∧
      HasControlDiameter r η_sep (Set.range fun p => (H p).1) := by
  obtain ⟨D,hD,hEq,hBdry⟩ := cdxUltra25_cap_fills_relativeCoreComplement
    (extra05E_sub25_initCap sep x) (cdxUltra25_originalSep_core_clear sep x)
  let H : C(unitInterval × BoundaryS1,
      cdxUltra25_relativeCoreComplement (extra05E_sub25_parBdry x)
        (extra05E_sub25_Zopen Qv S1 ∪ extra05E_sub25_Zcore sep x)) :=
    ⟨D ∘ cdxUltra25_radialContractionParam,hD.comp cdxUltra25_radialContractionParam_cont⟩
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro w
    change (D (cdxUltra25_radialContractionParam (0,w))).1 = _
    rw [hEq]
    congr 1
    apply Subtype.ext
    simp [cdxUltra25_radialContractionParam]
  · intro w
    change (D (cdxUltra25_radialContractionParam (1,w))).1 = _
    have heq : cdxUltra25_radialContractionParam (1,w) = boundaryS1ToD2 w := by
      apply Subtype.ext
      simp [cdxUltra25_radialContractionParam,boundaryS1ToD2]
    rw [heq,hBdry]
  · intro p hp
    change (D (cdxUltra25_radialContractionParam p)).1 ∉ _
    rw [hEq]
    apply cdxUltra25_originalSep_core_clear sep x
    apply mem_ball_zero_iff.mpr
    change ‖p.1.1 • (p.2 : Euc 2)‖ < 1
    rwa [norm_smul,Real.norm_of_nonneg p.1.2.1,mem_sphere_zero_iff_norm.mp p.2.2,mul_one]
  · have hsmall : HasControlDiameter r η_sep (Set.range (extra05E_sub25_initCap sep x).disc.framing) := by
      rcases x with ⟨k, ⟨j | j, h⟩⟩
      · exact (sep.hCpar_small k j h).1
      · exact (sep.hCpar_small k j h).2
    apply hsmall.mono
    rintro _ ⟨p,rfl⟩
    change (D (cdxUltra25_radialContractionParam p)).1 ∈ _
    rw [hEq]
    exact (extra05E_sub25_initCap sep x).disc.range_core_subset ⟨_,rfl⟩

#print axioms cdxUltra25_originalSep_core_clear
#print axioms cdxUltra25_originalSep_controlled_nullhomotopy
end Poincare4DModern.Core
