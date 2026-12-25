import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_01B_Round1Spheres4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06A_NarrowShellAndAudit4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_01A_Stage3ExtraBodyDisc4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Protected Narrow-Shell Track — Module 01B: Pre-Stage-1 Round-1 Contraction Spheres
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_01B_PreStage1Round1Spheres4D`)

Builds the unconditional Round-1 contraction sphere family `sph₀ m : Sub24ProtPreSphereOne`
**BEFORE** Stage-1 handoff `S1` is constructed, fixing a positive radial push-off scale
`δ_hit m > 0` (`< min (cliffR0 / 4) (1 / 256)`) and unique Whitney hit `x_hit m`
(`W_m.core (x_hit m) = C_m.scaledEmbed (v0Scale1 δ_hit (cliffordParam 1 (0, 0)))`, with
`‖fst‖ - ‖snd‖ = -δ_hit m < 0` and `∀ j, radiusMax j < ‖x_hit m - u j‖`) **independently of `S1`**.

This breaks the circularity between `S24C_01B`'s `δ` and `S1.ρ`: internal Stage-1 (`Sub24Prot_02`)
can now avoid the locally-finite closed union `⋃ m, Set.range (sph₀ m).sphere.core` and choose
`S1.ρ m ≪ δ_hit m`, after which `Sub24ProtPreSphereOne.toRound1SphereOne` upgrades `sph₀ m` directly
to `S24CRound1SphereOne Qv hLift S1 m ∅` with the fixed pre-`S1` `x_hit m` and `δ_hit m`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff BigOperators Classical

section PreStage1Spheres

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Helper: `b_A ∪ b_B` lower bound on `‖snd‖` (`> 63/128`). -/
private lemma sub24Prot_modelCapBdy_snd_gt_63_128 {w : Euc4}
    (hw : w ∈ Set.range (swarmModelStage.toThickened.basisA swarmModelIdx0).map ∪
      Set.range (swarmModelStage.toThickened.basisB swarmModelIdx0).map) :
    (63 / 128 : ℝ) < ‖euc4SndCLM w‖ := by
  have hrot1 (t : ℝ) : ‖rotAngle2D t torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
  rcases hw with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [(swarmModelMeridianA.agrees_boundary p).symm]
    change (63 / 128 : ℝ) < ‖euc4SndCLM (swarmMeridianAExt (handleToEuc4 p.1))‖
    have h1 := (abs_le.mp (Real.abs_cos_le_one ((p.1.2 : Euc 2) 1 / 8))).1
    have h2 := (abs_le.mp (Real.abs_sin_le_one ((p.1.2 : Euc 2) 1 / 8))).2
    unfold swarmMeridianAExt
    simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, hrot1, mul_one,
      Real.norm_of_nonneg (by linarith : 0 ≤ 1 + (Real.cos ((p.1.2 : Euc 2) 1 / 8) - Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64)]
    linarith
  · rw [(swarmModelMeridianB.agrees_boundary p).symm]
    change (63 / 128 : ℝ) < ‖euc4SndCLM (swarmMeridianBExt (handleToEuc4 p.1))‖
    have h1 := (abs_le.mp (Real.abs_cos_le_one ((p.1.2 : Euc 2) 1 / 8))).2
    have h2 := (abs_le.mp (Real.abs_sin_le_one ((p.1.2 : Euc 2) 1 / 8))).1
    have hp1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    unfold swarmMeridianBExt
    simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_swarmDiskShift2D, norm_neg, hp1, mul_one,
      Real.norm_of_nonneg (by linarith : 0 ≤ 1 - (Real.cos ((p.1.2 : Euc 2) 1 / 8) - Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64)]
    linarith

/-- Helper: `preparedCapBoundary` of `Qv.Q.transverseSurface k` equals `C_k.scaledEmbed ''` model basisA/B. -/
private lemma sub24Prot_capBdy_eq_scaledEmbed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) :
    (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
     Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map) =
    (Qv.Q.cornerChart k).chart.scaledEmbed ''
      (Set.range (swarmModelStage.toThickened.basisA swarmModelIdx0).map ∪
       Set.range (swarmModelStage.toThickened.basisB swarmModelIdx0).map) := by
  ext x; constructor
  · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · exact ⟨_, Or.inl ⟨p, rfl⟩, (hLift.basisA_map_eq k p).symm⟩
    · exact ⟨_, Or.inr ⟨p, rfl⟩, (hLift.basisB_map_eq k p).symm⟩
  · rintro ⟨_, (⟨p, rfl⟩ | ⟨p, rfl⟩), rfl⟩
    · exact Or.inl ⟨p, hLift.basisA_map_eq k p⟩
    · exact Or.inr ⟨p, hLift.basisB_map_eq k p⟩

/-- **Generic Pre-Stage-1 Round-1 Contraction Sphere (`Sub24ProtPreSphereOneGen`)**:
Constructed solely from `(Qv, hLift, outCaps)` BEFORE Stage-1 handoff `S1`, with fixed
radial push-off scale `δ_hit > 0` and unique Whitney hit `x_hit` strictly inside `ball 0 (bandStart m)`
and strictly outside every `closedBall (u j) (radiusMax j)`. -/
structure Sub24ProtPreSphereOneGen
    {η : ControlRadius} (η_sph : ControlRadius) (starSet : Set M)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (m : Qv.Q.S.κ) : Type where
  sphere : CInfFramedSphere M (stage3WhitneyObstacle P Qv.Q.S.F')
  δ_hit : ℝ
  x_hit : ClosedD2
  hδ_pos : 0 < δ_hit
  hδ_lt_cliff : δ_hit < cliffR0 / 4
  hδ_lt_256 : δ_hit < 1 / 256
  regular : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
    (fderiv ℝ (chartAt Euc4 (sphere.framing (y, v)) ∘ sphereLocalFramedMap4D sphere y)
      (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))
  small : HasControlDiameter r η_sph (Set.range sphere.framing)
  core_sub_star : Set.range sphere.core ⊆ starSet
  clear_stage4Obs : Disjoint (Set.range sphere.core) (v0Stage4Obs Qv)
  clear_outerCollar : ∀ l, Disjoint (Set.range sphere.core) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  clear_crescent : ∀ k, Disjoint (Set.range sphere.core)
    ((Qv.Q.cornerChart k).chart.scaledEmbed '' v0ModelArchedCrescent)
  clear_parTorusShell : ∀ k : Qv.Q.S.κ,
    Disjoint (Set.range sphere.core) ((Qv.Q.cornerChart k).chart.scaledEmbed '' s24cModelParTorusShell)
  clear_parTorus : ∀ (k : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
    Disjoint (Set.range sphere.core)
      ((SwarmV5.swarmLiftParTorus Qv hLift k sgn
        (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
        swarmFullThickTorus4D)
  clear_foreignWhit : ∀ l, m ≠ l → Disjoint (Set.range sphere.core) (Set.range (Qv.Q.S.whitney l).core)
  x_hit_open : (x_hit : Euc 2) ∈ OpenD2
  x_hit_band : ‖(x_hit : Euc 2)‖ < Qv.Q.bandStart m
  x_hit_half : ‖(x_hit : Euc 2)‖ < 1 / 2
  x_hit_radMax : ∀ j : Fin (SwarmV5.swarmS1Choice Qv m).g,
    (SwarmV5.swarmS1Choice Qv m).radiusMax j < ‖(x_hit : Euc 2) - (SwarmV5.swarmS1Choice Qv m).u j‖
  hit_model_eq : (Qv.Q.S.whitney m).core x_hit =
    (Qv.Q.cornerChart m).chart.scaledEmbed (v0Scale1 δ_hit (DiffTop.cliffordParam 1 (0, 0)))
  hit_eq : sphere.core swarmContractionHitPole = (Qv.Q.S.whitney m).core x_hit
  hit_unique : ∀ y : SphereS2, sphere.core y ∈ Set.range (Qv.Q.S.whitney m).core →
    y = swarmContractionHitPole
  hit_transv : manifoldTransverseSign4D P.orient (discCoreMap4D (Qv.Q.S.whitney m))
    (sphereLocalCoreMap4D sphere swarmContractionHitPole)
    x_hit.1 (sphereLocalCoord4D swarmContractionHitPole) ≠ 0

/-- Packaged Pre-Stage-1 Round-1 Contraction Sphere at native `stage4TwoRoundEta_v4` and
tight diameter `chainControlRadius (extra05_r1PreSlabRadius η_fill) 2`. -/
abbrev Sub24ProtPreSphereOne
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (m : Qv.Q.S.κ) : Type :=
  Sub24ProtPreSphereOneGen
    (chainControlRadius (extra05_r1PreSlabRadius η_fill) 2 (by omega))
    ((Qv.Q.cornerChart m).chart.imgBall ∪ Set.range (outCaps.toF3S2.clean.capB m).disc.framing)
    Qv hLift m

/-- Upgrade a pre-Stage-1 contraction sphere `sph₀` directly to `S24CRound1SphereOneGen η_sph Qv hLift S1 m ∅`
once `S1` avoids `Set.range sph₀.sphere.core` on Stage-1 tori, foreign retained bases, and all
closed `.localFill` balls! -/
def Sub24ProtPreSphereOneGen.toRound1SphereOne
    {η : ControlRadius} {η_sph : ControlRadius} {starSet : Set M}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {m : Qv.Q.S.κ}
    (sph₀ : Sub24ProtPreSphereOneGen η_sph starSet Qv hLift m)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hTor : ∀ l j, Disjoint (Set.range sph₀.sphere.core) ((S1.t l).torusMap j '' modelPuncturedTorus4D))
    (hForRet : ∀ l, m ≠ l → Disjoint (Set.range sph₀.sphere.core) (S1.B.swarmRetainedBase S1.ρ l))
    (hLoc : ∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
      Disjoint (Set.range sph₀.sphere.core)
        ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j}))) :
    S24CRound1SphereOneGen η_sph Qv hLift S1 m ∅ where
  sphere := sph₀.sphere
  x_hit := sph₀.x_hit
  regular := sph₀.regular
  small := sph₀.small
  clear_stage4Obs := sph₀.clear_stage4Obs
  clear_outerCollar := sph₀.clear_outerCollar
  clear_crescent := sph₀.clear_crescent
  clear_parTorusShell := sph₀.clear_parTorusShell
  clear_parTorus := sph₀.clear_parTorus
  clear_stage1Tor := hTor
  clear_foreignWhit := sph₀.clear_foreignWhit
  clear_foreignRetBase := hForRet
  clear_allLocalFill := hLoc
  clear_extra := Set.disjoint_empty _
  x_hit_open := sph₀.x_hit_open
  x_hit_half := sph₀.x_hit_half
  x_hit_ret := fun j => lt_of_le_of_lt ((S1.δ m).2 j).2 (sph₀.x_hit_radMax j)
  hit_eq := sph₀.hit_eq
  hit_in_base := by
    rw [sph₀.hit_eq]
    refine ⟨handleToEuc4 (sph₀.x_hit, ⟨0, mem_closedBall_self zero_le_one⟩),
      ⟨(sph₀.x_hit, ⟨0, mem_closedBall_self zero_le_one⟩),
        fun j => (lt_of_le_of_lt ((S1.δ m).2 j).2 (sph₀.x_hit_radMax j)).le, rfl⟩, ?_⟩
    change (Qv.Q.S.whitney m).extMap (preparedThinMap (S1.ρ m).1 (S1.B.a m)
      (euc2ProdToEuc4 (sph₀.x_hit.1, (0 : Euc 2)))) = (Qv.Q.S.whitney m).core sph₀.x_hit
    rw [preparedThinMap_product_eq_v3, smul_zero]
    exact (Qv.Q.S.whitney m).extMap_eq (sph₀.x_hit, ⟨0, mem_closedBall_self zero_le_one⟩)
  hit_unique := sph₀.hit_unique
  hit_transv := sph₀.hit_transv

/-- The fixed pre-Stage-1 hit point `W_m.core sph₀.x_hit` lies strictly outside the entire
parallel-torus shell union `s24cParTorusShellUnion Qv` (and hence outside `sub24NarrowClosedShellUnion Qv`). -/
lemma Sub24ProtPreSphereOneGen.x_hit_not_mem_shellUnion
    {η : ControlRadius} {η_sph : ControlRadius} {starSet : Set M}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {m : Qv.Q.S.κ}
    (sph₀ : Sub24ProtPreSphereOneGen η_sph starSet Qv hLift m) :
    (Qv.Q.S.whitney m).core sph₀.x_hit ∉ s24cParTorusShellUnion Qv := by
  intro hmem
  rcases Set.mem_iUnion.mp hmem with ⟨k, hk⟩
  exact Set.disjoint_left.mp (sph₀.clear_parTorusShell k)
    ⟨swarmContractionHitPole, sph₀.hit_eq⟩ hk

lemma Sub24ProtPreSphereOneGen.x_hit_not_mem_narrowShell
    {η : ControlRadius} {η_sph : ControlRadius} {starSet : Set M}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {m : Qv.Q.S.κ}
    (sph₀ : Sub24ProtPreSphereOneGen η_sph starSet Qv hLift m) :
    (Qv.Q.S.whitney m).core sph₀.x_hit ∉ sub24NarrowClosedShellUnion Qv :=
  fun h => sph₀.x_hit_not_mem_shellUnion (sub24_narrowClosedShellUnion_sub_shell Qv h)

set_option maxHeartbeats 2400000 in
/-- **Unconditional Pre-Stage-1 Contraction Sphere Factory (`sub24Prot_exists_preSphere_one`)**:
Builds `Sub24ProtPreSphereOne Qv hLift outCaps m` before `S1` exists! -/
theorem sub24Prot_exists_preSphere_one
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (m : Qv.Q.S.κ) :
    Nonempty (Sub24ProtPreSphereOne Qv hLift outCaps m) := by
  classical
  let C := (Qv.Q.cornerChart m).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart m).scale_four
  let M_B := outCaps.toF3S2.clean.capB
  have validMB := outCaps.toF3S2.validB
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  have hCorner_pw := hFull.cornerChart_imgBall_pairwise_disjoint
  have hNS_eq_img (k : Qv.Q.S.κ) :
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k =
        (Qv.Q.cornerChart k).chart.scaledEmbed '' v0ModelNeckAndSlab := by
    ext x; constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨z, ⟨p, hp, rfl⟩, rfl⟩)
      · exact ⟨_, Or.inl ⟨u, hu, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨z, (⟨u, hu, rfl⟩ | ⟨p, hp, rfl⟩), rfl⟩
      · exact Or.inl ⟨u, hu, rfl⟩
      · exact Or.inr ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  have hNS_sub_img (k : Qv.Q.S.κ) :
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ⊆ (Qv.Q.cornerChart k).chart.imgBall := by
    rw [hNS_eq_img k]; rintro _ ⟨z, hz, rfl⟩
    exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
      ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (v0ModelNeckAndSlab_subset_ball2 hz)), rfl⟩
  have hCresc_sub_carrier (k : Qv.Q.S.κ) :
      (Qv.Q.cornerChart k).chart.scaledEmbed '' v0ModelArchedCrescent ⊆ Qv.swarmClosedTorusCarrier k := by
    rintro _ ⟨z, hz, rfl⟩
    have hrho : cliffRhoSq z ≤ cliffR0 ^ 2 := by
      have h4 := (v0ModelArchedCrescent_bounds hz).2.2.2.1
      unfold cliffRhoSq cliffR0; rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
    rcases cliffRhoSq_le_mem_stage_union_puncture hrho with hD | ⟨p, hp⟩
    · left; rw [hLift.body_thickening_eq k]; exact ⟨z, hD, rfl⟩
    · right; exact ⟨p, by rw [hLift.puncture_framing_eq k p, hp]⟩
  have hCresc_sub_img (k : Qv.Q.S.κ) :
      (Qv.Q.cornerChart k).chart.scaledEmbed '' v0ModelArchedCrescent ⊆ (Qv.Q.cornerChart k).chart.imgBall := by
    rintro _ ⟨z, hz, rfl⟩
    exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
      ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (v0ModelArchedCrescent_bounds hz).2.2.2.2.2.1), rfl⟩
  have hBdy_sub_carrier (k : Qv.Q.S.κ) :
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map) ⊆
      Qv.swarmClosedTorusCarrier k := by
    rintro x (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · exact Or.inl ((Qv.Q.transverseSurface k).body.basisA_subset _ ⟨p, rfl⟩)
    · exact Or.inl ((Qv.Q.transverseSurface k).body.basisB_subset _ ⟨p, rfl⟩)
  have hBdy_sub_img (k : Qv.Q.S.κ) :
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map) ⊆
      (Qv.Q.cornerChart k).chart.imgBall := by
    rw [sub24Prot_capBdy_eq_scaledEmbed Qv hLift k]
    rintro _ ⟨_, (⟨p, rfl⟩ | ⟨p, rfl⟩), rfl⟩
    · rw [(swarmModelMeridianA.agrees_boundary p).symm]
      exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
        ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianA_framing_subset_ball2 ⟨p.1, rfl⟩)), rfl⟩
    · rw [(swarmModelMeridianB.agrees_boundary p).symm]
      exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
        ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩)), rfl⟩
  -- Purely pre-`S1` closed exterior obstacle `Z_ext`:
  let Z_col : Set M := ⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap
  let Z_w_for : Set M := ⋃ l : {l : Qv.Q.S.κ // l ≠ m}, Set.range (Qv.Q.S.whitney l.1).core
  let Z_ns_for : Set M := ⋃ k : {k : Qv.Q.S.κ // k ≠ m}, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k.1
  let Z_bdy_for : Set M := ⋃ k : {k : Qv.Q.S.κ // k ≠ m},
    (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k.1) (extra05_capAIdx Qv k.1)).map ∪
     Set.range (preparedCapBoundary (Qv.Q.transverseSurface k.1) (extra05_capBIdx Qv k.1)).map)
  let Z_cresc_for : Set M := ⋃ k : {k : Qv.Q.S.κ // k ≠ m},
    (Qv.Q.cornerChart k.1).chart.scaledEmbed '' v0ModelArchedCrescent
  have hZcol_cl : IsClosed Z_col := SwarmV5.swarm_twoRound_isClosed_allOuterCollars Qv
  have hZwfor_cl : IsClosed Z_w_for :=
    ((Qv.Q.S.whitney_lf.subset fun l => (Qv.Q.S.whitney l).range_core_subset).comp_injective
      Subtype.val_injective).isClosed_iUnion fun l =>
        (isCompact_range (Qv.Q.S.whitney l.1).core.continuous).isClosed
  have hNS_cpt (k : Qv.Q.S.κ) : IsCompact (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) := by
    rw [hNS_eq_img k]
    have hModelNS_cpt : IsCompact v0ModelNeckAndSlab := by
      have hne_cl : IsClosed (swarmContractionNeck : Set SphereS2) :=
        isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs continuous_const
      have hNeck_cpt : IsCompact v0ModelExactNeck :=
        hne_cl.isCompact.image ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp
          (continuous_subtype_val.prodMk continuous_const))
      have hsl_cl : IsClosed {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} :=
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
          (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
            (continuous_subtype_val.comp continuous_snd)) continuous_const)
      exact hNeck_cpt.union (hsl_cl.isCompact.image swarmModelMeridianB.framing.continuous)
    exact hModelNS_cpt.image_of_continuousOn
      (((Qv.Q.cornerChart k).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart k).scale_four.le).mono
        fun z hz => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (v0ModelNeckAndSlab_subset_ball2 hz)))
  have hZnsfor_cl : IsClosed Z_ns_for :=
    ((hFull.cornerChart_lf.subset hNS_sub_img).comp_injective Subtype.val_injective).isClosed_iUnion
      fun k => (hNS_cpt k.1).isClosed
  have hAtt_cpt : CompactSpace attachingRegion := by
    have hcl : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
      isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  have hZbdyfor_cl : IsClosed Z_bdy_for :=
    ((hFull.cornerChart_lf.subset hBdy_sub_img).comp_injective Subtype.val_injective).isClosed_iUnion
      fun k => ((isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface k.1)
          (extra05_capAIdx Qv k.1)).isEmbedding.continuous).union
        (isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface k.1)
          (extra05_capBIdx Qv k.1)).isEmbedding.continuous)).isClosed
  have hZcrescfor_cl : IsClosed Z_cresc_for :=
    ((hFull.cornerChart_lf.subset hCresc_sub_img).comp_injective Subtype.val_injective).isClosed_iUnion
      fun k => (isCompact_v0ModelArchedCrescent.image_of_continuousOn
        (((Qv.Q.cornerChart k.1).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart k.1).scale_four.le).mono
          fun z hz => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (v0ModelArchedCrescent_bounds hz).2.2.2.2.2.1))).isClosed
  let Z_ext : Set M := (Z_col ∪ Z_w_for) ∪ Z_ns_for ∪ (Z_bdy_for ∪ Z_cresc_for)
  have hZext_cl : IsClosed Z_ext :=
    ((hZcol_cl.union hZwfor_cl).union hZnsfor_cl).union (hZbdyfor_cl.union hZcrescfor_cl)
  have hHalfSlab_eq : (M_B m).disc.framing ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} =
      C.scaledEmbed '' v0ModelOuterSlab := by
    ext x; constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨_, ⟨p, hp, rfl⟩, (validMB.hCollar m p hp.1).symm⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, validMB.hCollar m p hp.1⟩
  have hNS_disj_Zext : Disjoint (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) Z_ext := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_)
      (Disjoint.union_right ?_ ?_)
    · refine disjoint_iUnion_right.mpr fun l => Set.disjoint_left.mpr fun x hx hCol => ?_
      rcases hx with ⟨u, hu, rfl⟩ | hSlab
      · have hrho : cliffRhoSq (swarmBlendNeckShifted (1 / 16) (u.1, 0)) ≤ cliffR0 ^ 2 := by
          have h1 := v0ModelExactNeck_fst_snd hu; have hr1b := swarmR1_bounds (u.1 2)
          unfold cliffRhoSq cliffR0; rw [h1.2.1, h1.2.2.1, div_pow, Real.sq_sqrt (by norm_num)]
          have hA : (1 - swarmR1 (u.1 2)) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by nlinarith only [hr1b.1, hr1b.2]
          have hB : (1 - (1 - swarmBeta (u.1 2) * (1 - swarmG (u.1 2)))) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
            nlinarith only [h1.2.2.2.1, h1.2.2.2.2.1]
          nlinarith only [hA, hB]
        rcases cliffRhoSq_le_mem_stage_union_puncture hrho with hD | ⟨p, hp⟩
        · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear m l)
            (Or.inl (by rw [hLift.body_thickening_eq m]; exact ⟨_, hD, rfl⟩)) hCol
        · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear m l)
            (Or.inr ⟨p, by rw [hLift.puncture_framing_eq m p, hp]⟩) hCol
      · have hSlab' : x ∈ (M_B m).disc.framing ''
            {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} := by
          rw [hHalfSlab_eq]; exact hSlab
        exact Set.disjoint_left.mp
          (SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv m (M_B m) (validMB.hCollar m))
          (Set.image_mono (s := {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})
            (t := {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) (fun _ hp => hp.1) hSlab') (Or.inl (Set.mem_iUnion.mpr ⟨l, hCol⟩))
    · refine disjoint_iUnion_right.mpr fun ⟨l, hlm⟩ => Set.disjoint_left.mpr fun x hx hW => ?_
      rcases hx with ⟨u, hu, rfl⟩ | hSlab
      · have hrho : cliffRhoSq (swarmBlendNeckShifted (1 / 16) (u.1, 0)) ≤ cliffR0 ^ 2 := by
          have h1 := v0ModelExactNeck_fst_snd hu; have hr1b := swarmR1_bounds (u.1 2)
          unfold cliffRhoSq cliffR0; rw [h1.2.1, h1.2.2.1, div_pow, Real.sq_sqrt (by norm_num)]
          have hA : (1 - swarmR1 (u.1 2)) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by nlinarith only [hr1b.1, hr1b.2]
          have hB : (1 - (1 - swarmBeta (u.1 2) * (1 - swarmG (u.1 2)))) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
            nlinarith only [h1.2.2.2.1, h1.2.2.2.2.1]
          nlinarith only [hA, hB]
        rcases cliffRhoSq_le_mem_stage_union_puncture hrho with hD | ⟨p, hp⟩
        · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear m l hlm.symm)
            (Or.inl (by rw [hLift.body_thickening_eq m]; exact ⟨_, hD, rfl⟩)) hW
        · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear m l hlm.symm)
            (Or.inr ⟨p, by rw [hLift.puncture_framing_eq m p, hp]⟩) hW
      · have hSlab' : x ∈ (M_B m).disc.framing ''
            {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} := by
          rw [hHalfSlab_eq]; exact hSlab
        exact Set.disjoint_left.mp
          (SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv m (M_B m) (validMB.hCollar m))
          (Set.image_mono (s := {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})
            (t := {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) (fun _ hp => hp.1) hSlab') (Or.inr (Set.mem_iUnion.mpr ⟨l, hW⟩))
    · exact disjoint_iUnion_right.mpr fun ⟨k, hkm⟩ =>
        (hCorner_pw hkm.symm).mono (hNS_sub_img m) (hNS_sub_img k)
    · exact disjoint_iUnion_right.mpr fun ⟨k, hkm⟩ =>
        (hCorner_pw hkm.symm).mono (hNS_sub_img m) (hBdy_sub_img k)
    · exact disjoint_iUnion_right.mpr fun ⟨k, hkm⟩ =>
        (hCorner_pw hkm.symm).mono (hNS_sub_img m) (hCresc_sub_img k)
  have hMB_core_disj_Zext : Disjoint (Set.range (M_B m).disc.core) Z_ext := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_)
      (Disjoint.union_right ?_ ?_)
    · exact disjoint_iUnion_right.mpr (validMB.hOuterCollarCore m)
    · exact disjoint_iUnion_right.mpr fun l => validMB.hWhitneyCore m l.1
    · refine disjoint_iUnion_right.mpr fun ⟨k, hkm⟩ => Set.disjoint_left.mpr fun x ⟨u, hu⟩ hk => ?_
      by_cases hu_half : ‖(u : Euc 2)‖ < 1 / 2
      · exact Set.disjoint_left.mp (validMB.hInner_clear_neckSlab m k) ⟨u, hu_half, hu⟩ hk
      · have hslab : x ∈ C.scaledEmbed '' v0ModelOuterSlab := by
          rw [← hHalfSlab_eq]
          exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨not_lt.mp hu_half, rfl⟩, hu⟩
        exact Set.disjoint_left.mp (hCorner_pw hkm.symm)
          (hNS_sub_img m (by rw [hNS_eq_img m]; exact Set.image_mono Set.subset_union_right hslab))
          (hNS_sub_img k hk)
    · exact disjoint_iUnion_right.mpr fun ⟨k, hkm⟩ =>
        (outCaps.toF3S2.clean.capB_disj_foreign_body m k hkm.symm).mono
          (M_B m).disc.range_core_subset
          (fun _ hx => by
            rcases hx with ⟨p, rfl⟩ | ⟨p, rfl⟩
            · exact (Qv.Q.transverseSurface k).body.basisA_subset _ ⟨p, rfl⟩
            · exact (Qv.Q.transverseSurface k).body.basisB_subset _ ⟨p, rfl⟩)
    · exact disjoint_iUnion_right.mpr fun ⟨k, hkm⟩ =>
        (Disjoint.union_right (outCaps.toF3S2.clean.capB_disj_foreign_body m k hkm.symm)
          (outCaps.toF3S2.clean.capB_disj_punc m k)).mono (M_B m).disc.range_core_subset (hCresc_sub_carrier k)
  have hAng_disj_Zext : Disjoint (C.scaledEmbed '' s24cModelAngZone) Z_ext := by
    have hAsub_U : C.scaledEmbed '' s24cModelAngZone ⊆ s24cAngZoneUnion Qv :=
      Set.subset_iUnion (fun k => (Qv.Q.cornerChart k).chart.scaledEmbed '' s24cModelAngZone) m
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_)
      (Disjoint.union_right ?_ ?_)
    · exact disjoint_iUnion_right.mpr fun l => (s24cAngZoneUnion_disj_collar Qv hLift l).symm.mono_left hAsub_U
    · exact disjoint_iUnion_right.mpr fun l => (s24cAngZoneUnion_disj_whitney Qv hLift l.1).symm.mono_left hAsub_U
    · exact disjoint_iUnion_right.mpr fun ⟨k, hkm⟩ =>
        (hCorner_pw hkm.symm).mono (s24cAngZone_sub_imgBall Qv m) (hNS_sub_img k)
    · exact disjoint_iUnion_right.mpr fun ⟨k, hkm⟩ =>
        (hCorner_pw hkm.symm).mono (s24cAngZone_sub_imgBall Qv m) (hBdy_sub_img k)
    · exact disjoint_iUnion_right.mpr fun ⟨k, hkm⟩ =>
        (hCorner_pw hkm.symm).mono (s24cAngZone_sub_imgBall Qv m) (hCresc_sub_img k)
  -- Two-step slab-preserving thinning of `M_B m`:
  let Z_ext_sheets : Set M := Z_ext ∪ Set.range (Qv.Q.S.whitney m).core
  have hZextS_cl : IsClosed Z_ext_sheets :=
    hZext_cl.union (isCompact_range (Qv.Q.S.whitney m).core.continuous).isClosed
  let Z_own_all : Set M := Qv.swarmClosedTorusCarrier m ∪ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m
  have hZown_cl : IsClosed Z_own_all :=
    (((Qv.Q.transverseSurface m).body.isCompact_thickening.union
      (isCompact_range (Qv.Q.torusPuncture m).framing.continuous)).isClosed).union (hNS_cpt m).isClosed
  have hSlab_disj_ZextS : Disjoint ((M_B m).disc.framing ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}) Z_ext_sheets := by
    refine Disjoint.union_right (by
      rw [hHalfSlab_eq]
      exact hNS_disj_Zext.mono_left (by rw [hNS_eq_img m]; exact Set.image_mono Set.subset_union_right)) ?_
    exact ((SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv m (M_B m) (validMB.hCollar m)).mono_left
      (Set.image_mono (by exact fun _ hp => hp.1))).mono_right fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨m, hy⟩)
  have hCore_disj_ZextS : Disjoint (Set.range (M_B m).disc.core) Z_ext_sheets :=
    Disjoint.union_right hMB_core_disj_Zext (validMB.hWhitneyCore m m)
  have hInner_disj_Zown : Disjoint ((M_B m).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2}) Z_own_all := by
    refine Disjoint.union_right (Disjoint.union_right ?_ ?_) (validMB.hInner_clear_neckSlab m m)
    · exact (outCaps.toF3S2.clean.capB_open_disj_own_body m).mono_left (by
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
          mem_ball_zero_iff.mpr (by have hu' : ‖(u : Euc 2)‖ < 1 / 2 := hu; linarith), rfl⟩)
    · exact (outCaps.toF3S2.clean.capB_disj_punc m m).mono_left
        ((Set.image_subset_range _ _).trans (M_B m).disc.range_core_subset)
  obtain ⟨M_B_thin, r₀, hr₀_pos, hr₀_lt, hThin_collar, hThin_sub, hThin_ext, hThin_own_in, hThin_snd_collar⟩ :=
    exists_capB_twoStep_slabThin C hR4 (M_B m) (validMB.hCollar m)
      hZextS_cl hZown_cl hSlab_disj_ZextS hCore_disj_ZextS hInner_disj_Zown
  have hChart_small : ∀ t : HalfLine,
      stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
        chainControlRadius (extra05_r1PreSlabRadius η_fill) 3 (by omega) t := fun t =>
    (sub24_pieceTwoRound_le_chain3_preSlab2 η_fill t).trans (chainControlRadius_le_self _ (by omega) t)
  obtain ⟨D_m, hDm_neck, _, hDm_core_eq⟩ :=
    SwarmV5.exists_swarmRound2_exact_contraction_of_capB Qv hLift m M_B_thin hThin_collar
      (fun s l => (hThin_ext s).mono_right fun _ hy =>
        Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l, hy⟩)))))
      (fun s l => (hThin_ext s).mono_right fun _ hy => by
        by_cases hlm : l = m
        · subst hlm; exact Or.inr hy
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨l, hlm⟩, hy⟩)))))
      ((outCaps.capB_small_preSlab2 m).mono hThin_sub) hChart_small
  have hDm_core_mem : ∀ x ∈ Set.range D_m.sphere.core,
      (∃ u ∈ swarmContractionNeck,
        C.scaledEmbed (swarmBlendNeckShifted (1 / 16) (u.1, 0)) = x) ∨
      (∃ (s : Bool) (u : ClosedD2), M_B_thin.disc.framing (u, swarmContractionOffset s) = x) := by
    intro x hx; rw [hDm_core_eq] at hx
    rcases hx with (⟨u, hu, hEq⟩ | ⟨u, hEq⟩) | ⟨u, hEq⟩
    · exact Or.inl ⟨u, hu, hEq⟩
    · exact Or.inr ⟨true, u, hEq⟩
    · exact Or.inr ⟨false, u, hEq⟩
  have hDm_core_sub_star : Set.range D_m.sphere.core ⊆ C.imgBall ∪ Set.range (M_B m).disc.framing := by
    intro x hx
    rcases hDm_core_mem x hx with ⟨u, hu, rfl⟩ | ⟨s, u, rfl⟩
    · exact Or.inl (hNS_sub_img m (by rw [hNS_eq_img m]; exact ⟨_, Or.inl ⟨u, hu, rfl⟩, rfl⟩))
    · exact Or.inr (hThin_sub ⟨(u, swarmContractionOffset s), rfl⟩)
  have hDm_disj_Zext : Disjoint (Set.range D_m.sphere.core) Z_ext := by
    rw [Set.disjoint_left]; intro x hx hz
    rcases hDm_core_mem x hx with ⟨u, hu, rfl⟩ | ⟨s, u, rfl⟩
    · exact Set.disjoint_left.mp hNS_disj_Zext (by rw [hNS_eq_img m]; exact ⟨_, Or.inl ⟨u, hu, rfl⟩, rfl⟩) hz
    · exact Set.disjoint_left.mp (hThin_ext s) ⟨u, rfl⟩ (Or.inl hz)
  -- Choose angular slide `ε` and fixed radial push-off `δ`:
  obtain ⟨ε_ext, hεext_pos, hεext_le, hεext_disj⟩ :=
    s24c_exists_angZone_eps_avoiding_closed C hR4 hZext_cl hAng_disj_Zext
  have hAng_disj_K : Disjoint (C.scaledEmbed '' s24cModelAngZone) (stage3WhitneyObstacle P Qv.Q.S.F') := by
    have hsub := s24cAngZone_sub_carrier Qv hLift m
    rw [Set.disjoint_left]; intro x hx hK
    rcases hsub hx with hB | ⟨p, hp⟩
    · exact Set.disjoint_left.mp (Qv.Q.transverseSurface m).body.disjoint_K hB hK
    · exact Set.disjoint_left.mp (Qv.Q.torusPuncture m).disjoint_K ⟨p, hp⟩ hK
  obtain ⟨ε_obs, hεobs_pos, hεobs_le, hεobs_disj⟩ :=
    s24c_exists_angZone_eps_avoiding_closed C hR4 Qv.Q.S.isClosed_obstacleW hAng_disj_K
  obtain ⟨ε_wm, hεwm_pos, hεwm_le, hεwm_disj⟩ :=
    s24c_exists_angZone_eps_avoiding_closed C hR4
      (isCompact_range (Qv.Q.S.whitney m).core.continuous).isClosed
      ((s24cAngZoneUnion_disj_whitney Qv hLift m).symm.mono_left
        (Set.subset_iUnion (fun k => (Qv.Q.cornerChart k).chart.scaledEmbed '' s24cModelAngZone) m))
  let A_in : Set M := ⋃ s : Bool, (fun u : ClosedD2 => M_B_thin.disc.framing (u, swarmContractionOffset s)) ''
    {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀}
  have hAin_cpt : IsCompact A_in := by
    refine isCompact_iUnion fun s => ?_
    exact (isClosed_le continuous_subtype_val.norm continuous_const).isCompact.image
      (M_B_thin.disc.framing.continuous.comp (continuous_id.prodMk continuous_const))
  have hAin_disj_own : Disjoint A_in Z_own_all := by
    refine disjoint_iUnion_left.mpr fun s => Set.disjoint_left.mpr fun x ⟨u, hu, hEq⟩ hns => ?_
    dsimp only at hEq; rw [← hEq] at hns; exact hThin_own_in s u hu hns
  have hAng_disj_Ain : Disjoint (C.scaledEmbed '' s24cModelAngZone) A_in :=
    (hAin_disj_own.symm.mono_left ((s24cAngZone_sub_carrier Qv hLift m).trans subset_union_left))
  obtain ⟨ε_in, hεin_pos, hεin_le, hεin_disj⟩ :=
    s24c_exists_angZone_eps_avoiding_closed C hR4 hAin_cpt.isClosed hAng_disj_Ain
  let ε : ℝ := min (min ε_ext ε_obs) (min ε_wm ε_in)
  have hε_pos : 0 < ε := lt_min (lt_min hεext_pos hεobs_pos) (lt_min hεwm_pos hεin_pos)
  have hε_256 : ε ≤ 1 / 256 := ((min_le_left _ _).trans (min_le_left _ _)).trans hεext_le
  obtain ⟨δ_diffeo, hδd_pos, _, hδd_mk⟩ := exists_v0Scale1_diffeo_thresh
  obtain ⟨δ_ext, hδext_pos, _, hδext_clear⟩ := v0ChartPush_compact_avoids_closed C hR4
    (isCompact_range D_m.sphere.core.continuous) hZext_cl hDm_disj_Zext
  obtain ⟨δ_obs, hδobs_pos, _, hδobs_clear⟩ := v0ChartPush_compact_avoids_closed C hR4
    (isCompact_range D_m.sphere.framing.continuous) Qv.Q.S.isClosed_obstacleW D_m.sphere.disjoint_K
  obtain ⟨δ_in, hδin_pos, _, hδin_clear⟩ := v0ChartPush_compact_avoids_closed C hR4 hAin_cpt hZown_cl hAin_disj_own
  let U_pole : Set SphereS2 := {y : SphereS2 | |y.1 2| < 1 / 2 ∧
    cliffRhoSq (swarmBlendNeckShifted (1 / 16) (y.1, 0)) < (cliffR0 / 2) ^ 2}
  have hUpole_open : IsOpen U_pole :=
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs continuous_const).inter
      (isOpen_lt (continuous_cliffRhoSq.comp
        ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp (continuous_subtype_val.prodMk continuous_const)))
        continuous_const)
  have hpole_mem_U : swarmContractionHitPole ∈ U_pole := by
    refine ⟨by simp [swarmContractionHitPole], ?_⟩
    rw [swarmBlendNeckShifted_hitPole (1 / 16)]
    have h0 : cliffRhoSq (DiffTop.cliffordParam 1 (0, 0)) = 0 := by
      have hn1 : ‖euc4FstCLM (DiffTop.cliffordParam 1 (0, 0))‖ = 1 := by
        have hsq : ‖euc4FstCLM (DiffTop.cliffordParam 1 (0, 0))‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4FstCLM, euc4ToEuc2Prod, DiffTop.cliffordParam]
        nlinarith only [hsq, norm_nonneg (euc4FstCLM (DiffTop.cliffordParam 1 (0, 0)))]
      have hn2 : ‖euc4SndCLM (DiffTop.cliffordParam 1 (0, 0))‖ = 1 := by
        have hsq : ‖euc4SndCLM (DiffTop.cliffordParam 1 (0, 0))‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4SndCLM, euc4ToEuc2Prod, DiffTop.cliffordParam]
        nlinarith only [hsq, norm_nonneg (euc4SndCLM (DiffTop.cliffordParam 1 (0, 0)))]
      unfold cliffRhoSq; rw [hn1, hn2]; norm_num
    rw [h0]; nlinarith only [cliffR0_pos]
  have hAout_cpt : IsCompact (D_m.sphere.core '' U_poleᶜ) :=
    hUpole_open.isClosed_compl.isCompact.image D_m.sphere.core.continuous
  have hAout_disj_W : Disjoint (D_m.sphere.core '' U_poleᶜ) (Set.range (Qv.Q.S.whitney m).core) := by
    rw [Set.disjoint_left]; rintro _ ⟨y, hyU, rfl⟩ ⟨x, hx⟩
    exact hyU ((D_m.unique_whitney_hit m x y hx).2.2 ▸ hpole_mem_U)
  obtain ⟨δ_uniq, hδuniq_pos, _, hδuniq_clear⟩ := v0ChartPush_compact_avoids_closed C hR4 hAout_cpt
    (isCompact_range (Qv.Q.S.whitney m).core.continuous).isClosed hAout_disj_W
  -- Pre-`S1` bad set using `bandStart m` and `radiusMax j` (strictly independent of `S1`!):
  let Cm := SwarmV5.swarmS1Choice Qv m
  let B_bad : Set ClosedD2 := {x : ClosedD2 | Qv.Q.bandStart m ≤ ‖(x : Euc 2)‖} ∪
    ⋃ j : Fin Cm.g, {x : ClosedD2 | ‖(x : Euc 2) - Cm.u j‖ ≤ Cm.radiusMax j}
  have hBbad_cpt : IsCompact B_bad :=
    ((isClosed_le continuous_const continuous_subtype_val.norm).isCompact).union
      (isCompact_iUnion fun j => (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).isCompact)
  let Z_ang_eps : Set M :=
    C.scaledEmbed '' {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2 + ε ∧ (1 / 200 : ℝ) ≤ z 1}
  have hZangeps_cl : IsClosed Z_ang_eps := by
    have hsub2 : {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2 + ε ∧ (1 / 200 : ℝ) ≤ z 1} ⊆
        Metric.closedBall (0 : Euc4) 2 := fun z hz =>
      Metric.ball_subset_closedBall
        (cliffRhoSq_lt_bounds (by linarith [cliffR0_pos]) (by linarith [cliffR0_lt_16])
          (show cliffRhoSq z ≤ (cliffR0 + 1 / 16) ^ 2 by nlinarith only [cliffR0_pos, hz.1, hε_256])).2.2.2.2
    have hcl : IsClosed {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2 + ε ∧ (1 / 200 : ℝ) ≤ z 1} :=
      (isClosed_le continuous_cliffRhoSq continuous_const).inter
        (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous)
    have hcpt := (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hcl hsub2
    exact (hcpt.image_of_continuousOn
      ((C.scaledEmbed_continuousOn hR4.le).mono
        (hsub2.trans (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4))))).isClosed
  have hAin_disj_angeps : Disjoint A_in Z_ang_eps :=
    hεin_disj.symm.mono_right (Set.image_mono (show {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2 + ε ∧ (1 / 200 : ℝ) ≤ z 1} ⊆
        {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2 + ε_in ∧ (1 / 200 : ℝ) ≤ z 1} from fun z h => by
      have hle : ε ≤ ε_in := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith only [h.1, hle], h.2⟩))
  obtain ⟨δ_in_ang, hδinang_pos, _, hδinang_clear⟩ :=
    v0ChartPush_compact_avoids_closed C hR4 hAin_cpt hZangeps_cl hAin_disj_angeps
  let Z_bad : Set M := (Qv.Q.S.whitney m).core '' B_bad
  have hZbad_cl : IsClosed Z_bad := (hBbad_cpt.image (Qv.Q.S.whitney m).core.continuous).isClosed
  have hq_not_Zbad : Disjoint ({Qv.Q.q m} : Set M) Z_bad := by
    rw [Set.disjoint_singleton_left]
    rintro ⟨x, hx_bad, hx_eq⟩
    obtain ⟨x₀, hx₀_eq, _, hx₀_band, hx₀_uniq⟩ := Qv.Q.private_hit_room m
    have hxx0 : x = x₀ := congrArg Prod.snd (hx₀_uniq m x hx_eq)
    subst hxx0
    rcases hx_bad with hge | hj_mem
    · change Qv.Q.bandStart m ≤ ‖(x : Euc 2)‖ at hge
      linarith only [hx₀_band, hge]
    · rcases Set.mem_iUnion.mp hj_mem with ⟨j, hj⟩
      change ‖(x : Euc 2) - Cm.u j‖ ≤ Cm.radiusMax j at hj
      have hcl := Cm.private_hit_clear x hx₀_eq j
      linarith only [hcl, hj]
  obtain ⟨δ_bad, hδbad_pos, _, hδbad_clear⟩ :=
    v0ChartPush_compact_avoids_closed C hR4 isCompact_singleton hZbad_cl hq_not_Zbad
  let δ_min : ℝ := min (min (min δ_diffeo (min (cliffR0 / 8) (min (1 / 256) ε))) (min δ_ext δ_obs))
    (min (min δ_in δ_in_ang) (min δ_uniq δ_bad))
  let δ : ℝ := δ_min / 2
  have hδmin_pos : 0 < δ_min :=
    lt_min (lt_min (lt_min hδd_pos (lt_min (by linarith [cliffR0_pos]) (lt_min (by norm_num) hε_pos)))
      (lt_min hδext_pos hδobs_pos)) (lt_min (lt_min hδin_pos hδinang_pos) (lt_min hδuniq_pos hδbad_pos))
  have hδ_pos : 0 < δ := half_pos hδmin_pos
  have hδ_lt_min : δ < δ_min := half_lt_self hδmin_pos
  have hδ_lt_d : δ < δ_diffeo :=
    hδ_lt_min.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hδ_lt_cliff : δ < cliffR0 / 4 := by
    have h1 : δ < cliffR0 / 8 :=
      hδ_lt_min.trans_le ((((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))
    linarith only [h1, cliffR0_pos]
  have hδ_lt_256 : δ < 1 / 256 :=
    hδ_lt_min.trans_le (((((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδ_lt_ε : δ < ε :=
    hδ_lt_min.trans_le (((((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hδ_lt_ext : δ < δ_ext :=
    hδ_lt_min.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδ_lt_obs : δ < δ_obs :=
    hδ_lt_min.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hδ_lt_in : δ < δ_in :=
    hδ_lt_min.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hδ_lt_inang : δ < δ_in_ang :=
    hδ_lt_min.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hδ_lt_uniq : δ < δ_uniq :=
    hδ_lt_min.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδ_lt_bad : δ < δ_bad :=
    hδ_lt_min.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hδ1 : δ < 1 := by linarith only [hδ_lt_256]
  -- Build `ψ_tot := ψ_δ.trans ψ_ang`, lift to `Ψ_tot`, transport & shrink!
  obtain ⟨ψ_δ, hψ_δ⟩ := hδd_mk δ hδ_pos.le hδ_lt_d.le
  obtain ⟨ψ_ang, hang_norms, hang_supp_in, hang_supp_out, hang_ge3, hang_gt,
    hang_disj_ns, hang_disj_cresc, hang_disj_shell, hang_disj_bAB⟩ :=
    s24c_exists_angSlide_diffeo_disj_shell hδ_pos hδ_lt_256 hε_pos hε_256 hδ_lt_ε
  let ψ_tot : SmoothEucDiffeo 4 := ψ_δ.trans ψ_ang
  have hψtot_apply : ∀ z : Euc4, ψ_tot.toEquiv z = ψ_ang.toEquiv (v0Scale1 δ z) := fun z => by
    change ψ_ang.toEquiv (ψ_δ.toEquiv z) = _; rw [hψ_δ]
  have hψtot_norm_le : ∀ z : Euc4, ‖ψ_tot.toEquiv z‖ ≤ ‖z‖ := fun z => by
    rw [hψtot_apply z]
    have hsq : ‖ψ_ang.toEquiv (v0Scale1 δ z)‖ ^ 2 = ‖v0Scale1 δ z‖ ^ 2 := by
      rw [v0_euc4_norm_sq_split, v0_euc4_norm_sq_split, (hang_norms _).1, (hang_norms _).2]
    have heq : ‖ψ_ang.toEquiv (v0Scale1 δ z)‖ = ‖v0Scale1 δ z‖ := by
      nlinarith only [hsq, norm_nonneg (ψ_ang.toEquiv (v0Scale1 δ z)), norm_nonneg (v0Scale1 δ z)]
    rw [heq]; exact v0Scale1_norm_le hδ_pos.le hδ1.le z
  let ch := OpenChart4D_A4.ofSmoothChart4D C hR4
  have hΦ_inj : Set.InjOn C.scaledEmbed (Metric.ball (0 : Euc4) 4) :=
    (C.scaledEmbed_injOn hR4.le).mono Metric.ball_subset_closedBall
  have hψtot_id : ∀ z : Euc4, z ∉ Metric.ball (0 : Euc4) (7 / 2) → ψ_tot.toEquiv z = z := fun z hz => by
    have hge : (7 / 2 : ℝ) ≤ ‖z‖ := le_of_not_gt (by simpa [mem_ball_zero_iff] using hz)
    rw [hψtot_apply z, v0Scale1_eq_self_of_ge3 δ (by linarith), hang_ge3 z (by linarith)]
  obtain ⟨Ψ_tot, hΨtot_K, hΨtot_out, -⟩ :=
    SwarmV5.exists_smoothDiffeo4D_of_compact_supported (Φ := C.scaledEmbed)
      Metric.isOpen_ball Metric.isOpen_ball
      (isCompact_closedBall (0 : Euc4) (7 / 2)) Metric.ball_subset_closedBall
      (Metric.closedBall_subset_ball (by norm_num)) ch.smooth_on ch.regular hΦ_inj ψ_tot hψtot_id
  let angSupp : Set Euc4 := {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2 + ε ∧ (1 / 200 : ℝ) ≤ z 1 ∧
    ‖euc4FstCLM z‖ ≤ 63 / 64 - δ / 4}
  have hΨtot_cases : ∀ x : M, Ψ_tot x = v0ChartPush C δ x ∨ Ψ_tot x ∈ C.scaledEmbed '' angSupp := fun x => by
    by_cases hx : x ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) (7 / 2)
    · rcases hx with ⟨z, hz, rfl⟩
      have hzK : z ∈ Metric.closedBall (0 : Euc4) (7 / 2) := Metric.ball_subset_closedBall hz
      have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 := Metric.closedBall_subset_closedBall (by norm_num) hzK
      rw [hΨtot_K z hzK, hψtot_apply z, v0ChartPush_scaledEmbed C hR4 δ hz4]
      by_cases hfix : ψ_ang.toEquiv (v0Scale1 δ z) = v0Scale1 δ z
      · exact Or.inl (congrArg C.scaledEmbed hfix)
      · exact Or.inr ⟨_, hang_supp_out _ hfix, rfl⟩
    · have hx3 : x ∉ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3 := fun h3 =>
        hx (Set.image_mono (Metric.closedBall_subset_ball (by norm_num : (3 : ℝ) < 7 / 2)) h3)
      rw [hΨtot_out x hx, v0ChartPush_eq_self_outside C hR4 δ hx3]; exact Or.inl rfl
  have hΨtot_scaled : ∀ {z : Euc4}, z ∈ Metric.closedBall (0 : Euc4) (7 / 2) →
      Ψ_tot (C.scaledEmbed z) = C.scaledEmbed (ψ_ang.toEquiv (v0Scale1 δ z)) := fun {z} hz => by
    rw [hΨtot_K z hz, hψtot_apply z]
  have hAngSupp_sub_eps (ε' : ℝ) (hεle : ε ≤ ε') :
      C.scaledEmbed '' angSupp ⊆
        C.scaledEmbed '' {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2 + ε' ∧ (1 / 200 : ℝ) ≤ z 1} :=
    Set.image_mono (by exact fun _ h => ⟨by linarith only [h.1, hεle], h.2.1⟩)
  have hΨ_obs : Disjoint (Ψ_tot '' Set.range D_m.sphere.framing) (stage3WhitneyObstacle P Qv.Q.S.F') := by
    rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hK
    rcases hΨtot_cases x with hEq | hAng
    · rw [hEq] at hK
      exact Set.disjoint_left.mp (hδobs_clear δ hδ_pos.le hδ_lt_obs.le) ⟨x, hx, rfl⟩ hK
    · exact Set.disjoint_left.mp hεobs_disj
        (hAngSupp_sub_eps ε_obs ((min_le_left _ _).trans (min_le_right _ _)) hAng) hK
  obtain ⟨S_raw, hSraw_fr, hSraw_ext, hSraw_reg⟩ :=
    exists_regular_sphere_mapDiffeo_M D_m.sphere Ψ_tot hΨ_obs D_m.regular
  have hSraw_core : ∀ q : SphereS2, S_raw.core q = Ψ_tot (D_m.sphere.core q) := fun q => by
    change S_raw.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [hSraw_fr]; rfl
  have hSraw_core_sub_star : Set.range S_raw.core ⊆ C.imgBall ∪ Set.range (M_B m).disc.framing := by
    rintro _ ⟨q, rfl⟩; rw [hSraw_core q]
    by_cases h7 : D_m.sphere.core q ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) (7 / 2)
    · rcases h7 with ⟨z, hz, hEq⟩
      rw [← hEq, hΨtot_K z (Metric.ball_subset_closedBall hz)]
      have hz4 : ψ_tot.toEquiv z ∈ Metric.closedBall (0 : Euc4) 4 := by
        rw [mem_closedBall_zero_iff]
        exact (hψtot_norm_le z).trans (by linarith [mem_ball_zero_iff.mp hz])
      exact Or.inl (C.scaledEmbed_subset_imgBall hR4.le ⟨_, hz4, rfl⟩)
    · rw [hΨtot_out _ h7]; exact hDm_core_sub_star ⟨q, rfl⟩
  have hRP_1lip : ∀ a b : HalfLine,
      |extra05_r1PreSlabRadius η_fill a - extra05_r1PreSlabRadius η_fill b| ≤ dist a b := by
    unfold extra05_r1PreSlabRadius; exact chainControlRadius_one_lipschitz _ (by omega)
  obtain ⟨S_fin, hSfin_core_eq, hSfin_ext0, hSfin_reg, hSfin_small⟩ :=
    v0_exists_normalShrink_hasControlDiameter P.continuous_r (extra05_r1PreSlabRadius η_fill) hRP_1lip
      S_raw hSraw_reg fun x hx y hy =>
        s24c_star_union_tight_diameter_r1 Qv m (M_B m) (validMB.hCollar m) (outCaps.capB_small_preSlab2 m)
          x (hSraw_core_sub_star hx) y (hSraw_core_sub_star hy)
  have hSfin_core : ∀ q : SphereS2, S_fin.core q = Ψ_tot (D_m.sphere.core q) := fun q =>
    (hSfin_core_eq q).trans (hSraw_core q)
  have hSfin_core_sub_star : Set.range S_fin.core ⊆ C.imgBall ∪ Set.range (M_B m).disc.framing := by
    rintro _ ⟨q, rfl⟩; rw [hSfin_core_eq q]; exact hSraw_core_sub_star ⟨q, rfl⟩
  have hSfin_disj_Zext : Disjoint (Set.range S_fin.core) Z_ext := by
    rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩ hZ
    rw [hSfin_core q] at hZ
    rcases hΨtot_cases (D_m.sphere.core q) with hEq | hAng
    · rw [hEq] at hZ
      exact Set.disjoint_left.mp (hδext_clear δ hδ_pos.le hδ_lt_ext.le) ⟨D_m.sphere.core q, ⟨q, rfl⟩, rfl⟩ hZ
    · exact Set.disjoint_left.mp hεext_disj
        (hAngSupp_sub_eps ε_ext ((min_le_left _ _).trans (min_le_left _ _)) hAng) hZ
  have hSfin_disj_ownModel : ∀ (W_mod : Set Euc4),
      W_mod ⊆ Metric.ball (0 : Euc4) 2 →
      C.scaledEmbed '' W_mod ⊆ Z_own_all →
      (∀ w ∈ W_mod, (63 / 128 : ℝ) ≤ ‖euc4SndCLM w‖) →
      Disjoint ((fun z => ψ_ang.toEquiv (v0Scale1 δ z)) '' v0ModelNeckAndSlab) W_mod →
      Disjoint (Set.range S_fin.core) (C.scaledEmbed '' W_mod) := by
    intro W_mod hW_b2 hW_own hW_snd hW_disj
    rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩ ⟨w, hw, hEq_w⟩
    rw [hSfin_core q] at hEq_w
    have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (hW_b2 hw))
    rcases hDm_core_mem (D_m.sphere.core q) ⟨q, rfl⟩ with ⟨u, hu, huEq⟩ | ⟨s, u, huEq⟩
    · rw [← huEq] at hEq_w
      have hz72 : swarmBlendNeckShifted (1 / 16) (u.1, 0) ∈ Metric.closedBall (0 : Euc4) (7 / 2) :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 7 / 2)
          (v0ModelExactNeck_fst_snd hu).2.2.2.2.2)
      rw [hΨtot_scaled hz72] at hEq_w
      have hv4 : ψ_ang.toEquiv (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (u.1, 0))) ∈ Metric.closedBall (0 : Euc4) 4 := by
        rw [mem_closedBall_zero_iff]
        calc ‖ψ_ang.toEquiv (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (u.1, 0)))‖
            = ‖ψ_tot.toEquiv (swarmBlendNeckShifted (1 / 16) (u.1, 0))‖ := by rw [hψtot_apply]
          _ ≤ ‖swarmBlendNeckShifted (1 / 16) (u.1, 0)‖ := hψtot_norm_le _
          _ ≤ 4 := by linarith [mem_closedBall_zero_iff.mp hz72]
      have hvw : ψ_ang.toEquiv (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (u.1, 0))) = w :=
        C.scaledEmbed_injOn hR4.le hv4 hw4 hEq_w.symm
      exact Set.disjoint_left.mp hW_disj ⟨_, Or.inl ⟨u, hu, rfl⟩, hvw⟩ hw
    · rw [← huEq] at hEq_w
      by_cases hge : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
      · let p_h : StandardHandle := (u, swarmContractionOffset s)
        have hp_w1 : (p_h.2 : Euc 2) 1 = 0 := by cases s <;> simp [p_h, swarmContractionOffset]
        rw [hThin_collar p_h hge] at hEq_w
        have hz72 : swarmModelMeridianB.framing p_h ∈ Metric.closedBall (0 : Euc4) (7 / 2) :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 7 / 2)
            (swarmModelMeridianB_framing_subset_ball2 ⟨p_h, rfl⟩))
        rw [hΨtot_scaled hz72] at hEq_w
        have hv4 : ψ_ang.toEquiv (v0Scale1 δ (swarmModelMeridianB.framing p_h)) ∈ Metric.closedBall (0 : Euc4) 4 := by
          rw [mem_closedBall_zero_iff]
          calc ‖ψ_ang.toEquiv (v0Scale1 δ (swarmModelMeridianB.framing p_h))‖
              = ‖ψ_tot.toEquiv (swarmModelMeridianB.framing p_h)‖ := by rw [hψtot_apply]
            _ ≤ ‖swarmModelMeridianB.framing p_h‖ := hψtot_norm_le _
            _ ≤ 4 := by linarith [mem_closedBall_zero_iff.mp hz72]
        have hvw : ψ_ang.toEquiv (v0Scale1 δ (swarmModelMeridianB.framing p_h)) = w :=
          C.scaledEmbed_injOn hR4.le hv4 hw4 hEq_w.symm
        exact Set.disjoint_left.mp hW_disj ⟨_, Or.inr ⟨p_h, ⟨hge, hp_w1⟩, rfl⟩, hvw⟩ hw
      · push Not at hge
        by_cases hmid : 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖
        · obtain ⟨hz_b2, hz_snd_lt⟩ := hThin_snd_collar s u hmid hge
          rcases hz_b2 with ⟨z0, hz0_b2, hz0_eq⟩
          have hz0_72 : z0 ∈ Metric.closedBall (0 : Euc4) (7 / 2) :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 7 / 2) hz0_b2)
          have hz0_4 : z0 ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.closedBall_subset_closedBall (by norm_num) hz0_72
          rw [← hz0_eq, v0ChartUnscale_scaledEmbed C hR4.le hz0_4] at hz_snd_lt
          rw [← hz0_eq, hΨtot_scaled hz0_72] at hEq_w
          have hv4 : ψ_ang.toEquiv (v0Scale1 δ z0) ∈ Metric.closedBall (0 : Euc4) 4 := by
            rw [mem_closedBall_zero_iff]
            calc ‖ψ_ang.toEquiv (v0Scale1 δ z0)‖ = ‖ψ_tot.toEquiv z0‖ := by rw [hψtot_apply]
              _ ≤ ‖z0‖ := hψtot_norm_le _
              _ ≤ 4 := by linarith [mem_closedBall_zero_iff.mp hz0_72]
          have hvw : ψ_ang.toEquiv (v0Scale1 δ z0) = w := C.scaledEmbed_injOn hR4.le hv4 hw4 hEq_w.symm
          have h63 := hW_snd w hw
          rw [← hvw, (hang_norms _).2, v0Scale1_snd] at h63
          linarith only [h63, hz_snd_lt]
        · push Not at hmid
          have hx_in : M_B_thin.disc.framing (u, swarmContractionOffset s) ∈ A_in :=
            Set.mem_iUnion.mpr ⟨s, u, hmid.le, rfl⟩
          have hnot_moved : Ψ_tot (M_B_thin.disc.framing (u, swarmContractionOffset s)) =
              v0ChartPush C δ (M_B_thin.disc.framing (u, swarmContractionOffset s)) := by
            by_cases h7 : M_B_thin.disc.framing (u, swarmContractionOffset s) ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) (7 / 2)
            · rcases h7 with ⟨z0, hz0, hz0Eq⟩
              have hz0_72 : z0 ∈ Metric.closedBall (0 : Euc4) (7 / 2) := Metric.ball_subset_closedBall hz0
              have hz0_4 : z0 ∈ Metric.closedBall (0 : Euc4) 4 := Metric.closedBall_subset_closedBall (by norm_num) hz0_72
              rw [← hz0Eq, hΨtot_scaled hz0_72, v0ChartPush_scaledEmbed C hR4 δ hz0_4]
              by_contra hne
              have hne' : ψ_ang.toEquiv (v0Scale1 δ z0) ≠ v0Scale1 δ z0 := fun h => hne (congrArg C.scaledEmbed h)
              have h_in_supp := hang_supp_in _ hne'
              have h_in_Z : C.scaledEmbed (v0Scale1 δ z0) ∈ Z_ang_eps := ⟨_, ⟨h_in_supp.1, h_in_supp.2.1⟩, rfl⟩
              exact Set.disjoint_left.mp (hδinang_clear δ hδ_pos.le hδ_lt_inang.le)
                ⟨M_B_thin.disc.framing (u, swarmContractionOffset s), hx_in,
                  by rw [← hz0Eq, v0ChartPush_scaledEmbed C hR4 δ hz0_4]⟩ h_in_Z
            · have hx3 : M_B_thin.disc.framing (u, swarmContractionOffset s) ∉ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3 :=
                fun h3 => h7 (Set.image_mono (Metric.closedBall_subset_ball (by norm_num : (3 : ℝ) < 7 / 2)) h3)
              rw [hΨtot_out _ h7, v0ChartPush_eq_self_outside C hR4 δ hx3]
          rw [hnot_moved] at hEq_w
          exact Set.disjoint_left.mp (hδin_clear δ hδ_pos.le hδ_lt_in.le)
            ⟨M_B_thin.disc.framing (u, swarmContractionOffset s), hx_in, hEq_w.symm⟩ (hW_own ⟨w, hw, rfl⟩)
  have hSfin_disj_NS_m : Disjoint (Set.range S_fin.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
    rw [hNS_eq_img m]
    exact hSfin_disj_ownModel v0ModelNeckAndSlab v0ModelNeckAndSlab_subset_ball2
      (by rw [← hNS_eq_img m]; exact Set.subset_union_right)
      (fun _ hw => (v0ModelNeckAndSlab_norm_bounds hw).2) hang_disj_ns
  have hSfin_disj_cresc_m : Disjoint (Set.range S_fin.core) (C.scaledEmbed '' v0ModelArchedCrescent) :=
    hSfin_disj_ownModel v0ModelArchedCrescent (fun _ hw => (v0ModelArchedCrescent_bounds hw).2.2.2.2.2.1)
      ((hCresc_sub_carrier m).trans Set.subset_union_left)
      (fun _ hw => by linarith [(v0ModelArchedCrescent_bounds hw).1, (v0ModelArchedCrescent_bounds hw).2.1])
      hang_disj_cresc
  have hSfin_disj_bAB_m : Disjoint (Set.range S_fin.core)
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) := by
    rw [sub24Prot_capBdy_eq_scaledEmbed Qv hLift m]
    refine hSfin_disj_ownModel _ ?_ ?_ (fun _ hw => (sub24Prot_modelCapBdy_snd_gt_63_128 hw).le) hang_disj_bAB
    · rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
      · rw [(swarmModelMeridianA.agrees_boundary p).symm]; exact swarmModelMeridianA_framing_subset_ball2 ⟨p.1, rfl⟩
      · rw [(swarmModelMeridianB.agrees_boundary p).symm]; exact swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩
    · rw [← sub24Prot_capBdy_eq_scaledEmbed Qv hLift m]; exact (hBdy_sub_carrier m).trans Set.subset_union_left
  have hSfin_disj_parShell : ∀ k : Qv.Q.S.κ,
      Disjoint (Set.range S_fin.core) ((Qv.Q.cornerChart k).chart.scaledEmbed '' s24cModelParTorusShell) := by
    intro k
    by_cases hkm : k = m
    · subst hkm
      exact hSfin_disj_ownModel s24cModelParTorusShell s24cModelParTorusShell_subset_ball2
        ((s24cParTorusShell_sub_carrier Qv hLift k).trans Set.subset_union_left)
        (fun z hz => (s24cModelParTorusShell_snd_gt_63_128 hz).le) hang_disj_shell
    · rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩ hP
      have hSub_star : S_fin.core q ∈ C.imgBall ∪ Set.range (M_B m).disc.framing :=
        hSfin_core_sub_star ⟨q, rfl⟩
      have hP_car : S_fin.core q ∈ Qv.swarmClosedTorusCarrier k :=
        s24cParTorusShell_sub_carrier Qv hLift k hP
      have hP_img : S_fin.core q ∈ (Qv.Q.cornerChart k).chart.imgBall := by
        rcases hP with ⟨z, hz, hEq⟩
        rw [← hEq]
        exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
          ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (s24cModelParTorusShell_subset_ball2 hz)), rfl⟩
      rcases hSub_star with hInC | hInMB
      · exact Set.disjoint_left.mp (hCorner_pw hkm) hP_img hInC
      · exact Set.disjoint_left.mp
          (Disjoint.union_right (outCaps.toF3S2.clean.capB_disj_foreign_body m k (Ne.symm hkm))
            (outCaps.toF3S2.clean.capB_disj_punc m k)) hInMB hP_car
  have hSfin_disj_par : ∀ (k : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
      (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
      Disjoint (Set.range S_fin.core)
        ((SwarmV5.swarmLiftParTorus Qv hLift k sgn
          (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
          swarmFullThickTorus4D) := fun k sgn α ρ hα0 hα hρ0 hρ =>
    (hSfin_disj_parShell k).mono_right (by
      rintro _ ⟨z, hz, rfl⟩
      rw [(SwarmV5.swarmLiftParTorus Qv hLift k sgn (extra05_abs_le_16_of_le hα0 hα) hρ0
        (extra05_rho_le_32_of_le hα hρ)).torusMap_eq z]
      exact ⟨_, s24c_parTorus_subset_modelParTorusShell sgn hα0 hα hρ0 hρ ⟨z, hz, rfl⟩, rfl⟩)
  have hSfin_disj_stage4Obs : Disjoint (Set.range S_fin.core) (v0Stage4Obs Qv) := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_) ?_
    · exact S_fin.disjoint_K.mono_left S_fin.range_core_subset
    · exact disjoint_iUnion_right.mpr fun l =>
        hSfin_disj_Zext.mono_right fun _ hy =>
          Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l, Set.image_subset_range _ _ hy⟩)))
    · refine disjoint_iUnion_right.mpr fun k => ?_
      by_cases hkm : k = m
      · subst hkm; exact hSfin_disj_bAB_m
      · exact hSfin_disj_Zext.mono_right fun _ hy =>
          Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨⟨k, hkm⟩, hy⟩))
    · refine disjoint_iUnion_right.mpr fun k => ?_
      by_cases hkm : k = m
      · subst hkm; exact hSfin_disj_NS_m
      · exact hSfin_disj_Zext.mono_right fun _ hy =>
          Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, hkm⟩, hy⟩))
  -- Unique transverse hit at `(swarmContractionHitPole, x_hit)`:
  obtain ⟨hz_eq, hz_rho, hz_W, hz_b2⟩ := v0Scale1_cliffordParam_zero hδ_pos hδ1
  have hpole_fst_gt : 63 / 64 - δ / 4 < ‖euc4FstCLM (v0Scale1 δ (DiffTop.cliffordParam 1 (0, 0)))‖ := by
    have hcl2 : ‖DiffTop.cliffordParam 1 (0, 0)‖ ≤ 2 := by
      have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [DiffTop.cliffordParam]; norm_num
      nlinarith only [hsq, norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
    have hn1 : ‖euc4FstCLM (DiffTop.cliffordParam 1 (0, 0))‖ = 1 := by
      have hsq : ‖euc4FstCLM (DiffTop.cliffordParam 1 (0, 0))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4FstCLM, euc4ToEuc2Prod, DiffTop.cliffordParam]
      nlinarith only [hsq, norm_nonneg (euc4FstCLM (DiffTop.cliffordParam 1 (0, 0)))]
    rw [v0Scale1_fst_of_le2 δ hcl2, norm_smul, Real.norm_of_nonneg (by linarith only [hδ1]), hn1, mul_one]
    linarith only [hδ_lt_256]
  have hHit_S : S_fin.core swarmContractionHitPole =
      C.scaledEmbed (v0Scale1 δ (DiffTop.cliffordParam 1 (0, 0))) := by
    have hcl72 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.closedBall (0 : Euc4) (7 / 2) := by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [DiffTop.cliffordParam]; norm_num
      nlinarith only [hsq, norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
    rw [hSfin_core swarmContractionHitPole, hDm_neck swarmContractionHitPole
      (by simp [swarmContractionNeck, swarmContractionHitPole]),
      swarmBlendNeckShifted_hitPole (1 / 16), hΨtot_scaled hcl72, hang_gt _ hpole_fst_gt]
  obtain ⟨x_hit, hx_hit_eq⟩ :=
    SwarmV5Geom.v5geom_whitney_covers_modelQuarter_in_thickening Qv hLift m
      (by rw [hz_rho]; nlinarith only [hδ_pos, hδ_lt_cliff, cliffR0_pos]) hz_W
  have hHit_not_bad : x_hit ∉ B_bad := by
    intro hbad
    obtain ⟨_, _, hq_eq, _⟩ := Qv.Q.body_transverse m
    have hpush_q : v0ChartPush C δ (Qv.Q.q m) = (Qv.Q.S.whitney m).core x_hit := by
      rw [hx_hit_eq, hq_eq]
      have hcl4 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.closedBall (0 : Euc4) 4 := by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [DiffTop.cliffordParam]; norm_num
        nlinarith only [hsq, norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
      exact v0ChartPush_scaledEmbed C hR4 δ hcl4
    exact Set.disjoint_left.mp (hδbad_clear δ hδ_pos.le hδ_lt_bad.le)
      ⟨Qv.Q.q m, rfl, hpush_q⟩ ⟨x_hit, hbad, rfl⟩
  have hx_band : ‖(x_hit : Euc 2)‖ < Qv.Q.bandStart m := by
    by_contra hle; exact hHit_not_bad (Or.inl (not_lt.mp hle))
  have hx_inner : ‖(x_hit : Euc 2)‖ < 1 / 2 := hx_band.trans (Qv.Q.bandStart_lt_half m)
  have hx_open : (x_hit : Euc 2) ∈ OpenD2 := by rw [mem_ball_zero_iff]; linarith only [hx_inner]
  have hx_radMax : ∀ j : Fin Cm.g, Cm.radiusMax j < ‖(x_hit : Euc 2) - Cm.u j‖ := fun j => by
    by_contra hle; exact hHit_not_bad (Or.inr (Set.mem_iUnion.mpr ⟨j, not_lt.mp hle⟩))
  have hHit_uniq : ∀ y : SphereS2, S_fin.core y ∈ Set.range (Qv.Q.S.whitney m).core →
      y = swarmContractionHitPole := by
    intro y hyW
    by_cases hyU : y ∈ U_pole
    · have hy_neck : y ∈ swarmContractionNeck := hyU.1.le
      set w0 : Euc4 := swarmBlendNeckShifted (1 / 16) (y.1, 0)
      have hw0_b2 : w0 ∈ Metric.ball (0 : Euc4) 2 := (v0ModelExactNeck_fst_snd hy_neck).2.2.2.2.2
      have hw0_2 : ‖w0‖ ≤ 2 := (mem_ball_zero_iff.mp hw0_b2).le
      have hw0_72 : w0 ∈ Metric.closedBall (0 : Euc4) (7 / 2) :=
        Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 7 / 2) (mem_closedBall_zero_iff.mpr hw0_2)
      have hSy : S_fin.core y = C.scaledEmbed (ψ_ang.toEquiv (v0Scale1 δ w0)) := by
        rw [hSfin_core y, hDm_neck y hy_neck, hΨtot_scaled hw0_72]
      have hfix_y : ψ_ang.toEquiv (v0Scale1 δ w0) = v0Scale1 δ w0 := by
        by_contra hne
        have hAng : S_fin.core y ∈ C.scaledEmbed '' angSupp := hSy ▸ ⟨_, hang_supp_out _ hne, rfl⟩
        exact Set.disjoint_left.mp hεwm_disj
          (hAngSupp_sub_eps ε_wm ((min_le_right _ _).trans (min_le_left _ _)) hAng) hyW
      rw [hfix_y] at hSy
      have hw0_n1_le : ‖euc4FstCLM w0‖ ≤ 1 := by
        rw [(v0ModelExactNeck_fst_snd hy_neck).2.1]; exact (swarmR1_bounds (y.1 2)).2
      have hrho_sc : cliffRhoSq (v0Scale1 δ w0) ≤ cliffR0 ^ 2 := by
        have h1_diff : |1 - ‖euc4FstCLM w0‖| ≤ cliffR0 / 2 := by
          have hsq : (1 - ‖euc4FstCLM w0‖) ^ 2 ≤ (cliffR0 / 2) ^ 2 := by
            have := hyU.2; unfold cliffRhoSq at this; nlinarith only [this, sq_nonneg (1 - ‖euc4SndCLM w0‖)]
          rw [← sq_abs] at hsq; nlinarith only [hsq, abs_nonneg (1 - ‖euc4FstCLM w0‖), cliffR0_pos]
        have h2_sq : (1 - ‖euc4SndCLM w0‖) ^ 2 ≤ (cliffR0 / 2) ^ 2 := by
          have := hyU.2; unfold cliffRhoSq at this; nlinarith only [this, sq_nonneg (1 - ‖euc4FstCLM w0‖)]
        have h1_sc : |1 - ‖euc4FstCLM (v0Scale1 δ w0)‖| ≤ 3 * cliffR0 / 4 := by
          rw [v0Scale1_fst_of_le2 δ hw0_2, norm_smul, Real.norm_of_nonneg (by linarith only [hδ1])]
          have hle_d : δ * ‖euc4FstCLM w0‖ ≤ cliffR0 / 4 := by
            nlinarith only [hδ_pos, hδ_lt_cliff, hw0_n1_le, norm_nonneg (euc4FstCLM w0)]
          have hda_nn : 0 ≤ δ * ‖euc4FstCLM w0‖ := mul_nonneg hδ_pos.le (norm_nonneg _)
          have h1_eq : 1 - (1 - δ) * ‖euc4FstCLM w0‖ = (1 - ‖euc4FstCLM w0‖) + δ * ‖euc4FstCLM w0‖ := by ring
          rw [h1_eq]; rw [abs_le] at h1_diff ⊢; constructor <;> linarith only [h1_diff.1, h1_diff.2, hle_d, hda_nn]
        have h1sq : (1 - ‖euc4FstCLM (v0Scale1 δ w0)‖) ^ 2 ≤ (3 * cliffR0 / 4) ^ 2 := by
          rw [← sq_abs]; nlinarith only [h1_sc, abs_nonneg (1 - ‖euc4FstCLM (v0Scale1 δ w0)‖), cliffR0_pos]
        unfold cliffRhoSq; rw [v0Scale1_snd]; nlinarith only [h1sq, h2_sq, cliffR0_pos]
      have hmem_car : S_fin.core y ∈ Qv.swarmClosedTorusCarrier m := by
        rw [hSy]
        rcases cliffRhoSq_le_mem_stage_union_puncture hrho_sc with hD | ⟨p, hp⟩
        · left; rw [hLift.body_thickening_eq m]; exact ⟨_, hD, rfl⟩
        · right; exact ⟨p, by rw [hLift.puncture_framing_eq m p, hp]⟩
      obtain ⟨w', ⟨hw'Q, hw'4⟩, hw'Eq⟩ := Qv.body_own_whitney_model m ⟨hyW, hmem_car⟩
      have hsc_w' : v0Scale1 δ w0 = w' := C.scaledEmbed_injOn hR4.le
        (by rw [mem_closedBall_zero_iff]; exact (v0Scale1_norm_le hδ_pos.le hδ1.le _).trans hw0_2 |>.trans (by norm_num))
        hw'4 (hSy.symm.trans hw'Eq.symm)
      have hw0_Q : w0 ∈ DiffTop.ModelWhitneyQuarter :=
        (v0Scale1_mem_modelWhitneyQuarter_iff hδ_pos hδ1 hw0_2).mp (hsc_w'.symm ▸ hw'Q)
      exact (swarmBlendNeckShifted_inter_whitneyQuarter_iff (1 / 16) hy_neck).mp hw0_Q
    · exfalso
      rw [hSfin_core y] at hyW
      rcases hΨtot_cases (D_m.sphere.core y) with hEq | hAng
      · rw [hEq] at hyW
        exact Set.disjoint_left.mp (hδuniq_clear δ hδ_pos.le hδ_lt_uniq.le)
          ⟨D_m.sphere.core y, ⟨y, hyU, rfl⟩, rfl⟩ hyW
      · exact Set.disjoint_left.mp hεwm_disj
          (hAngSupp_sub_eps ε_wm ((min_le_right _ _).trans (min_le_left _ _)) hAng) hyW
  have hExt_near : (fun v : Euc 2 => S_fin.extMap
      (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0)) =ᶠ[𝓝 (0 : Euc 2)]
      fun v : Euc 2 => C.scaledEmbed
        (v0Scale1 δ (swarmBlendNeckShifted (1 / 16)
          (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0))) := by
    have hcont_z2 : Continuous (fun v : Euc 2 =>
        (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v)) 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        ((contDiff_sphereReflectTo _).continuous.comp contDiff_sphereS2HemispherePlus.continuous)
    have h0_eq : sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus 0) = swarmContractionHitPole.1 := by
      rw [sphereReflectTo_hitPole]
      ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, swarmContractionHitPole]
    have h0_lt : |(sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus 0)) 2| < 2 / 5 := by
      rw [h0_eq]; simp [swarmContractionHitPole]
    filter_upwards [(isOpen_lt hcont_z2.abs continuous_const).mem_nhds h0_lt] with v hv
    let q : SphereS2 := ⟨sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v),
      sphereReflectTo_mem_sphere swarmContractionHitPole (sphereS2HemispherePlus_mem_sphere v)⟩
    have hq_neck : q ∈ swarmContractionNeck := by
      change |q.1 2| ≤ 1 / 2; exact le_of_lt (lt_trans hv (by norm_num))
    have hq_abs : |q.1 2| < 2 / 5 := hv
    have hq_sq : (q.1 2) ^ 2 ≤ 16 / 100 := by
      rw [← sq_abs]; nlinarith only [abs_nonneg (q.1 2), hq_abs]
    have hz_b2 : swarmBlendNeckShifted (1 / 16) (q.1, 0) ∈ Metric.ball (0 : Euc4) 2 :=
      (v0ModelExactNeck_fst_snd hq_neck).2.2.2.2.2
    have hz_2 : ‖swarmBlendNeckShifted (1 / 16) (q.1, 0)‖ ≤ 2 := (mem_ball_zero_iff.mp hz_b2).le
    have hz_72 : swarmBlendNeckShifted (1 / 16) (q.1, 0) ∈ Metric.closedBall (0 : Euc4) (7 / 2) :=
      Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 7 / 2) (mem_closedBall_zero_iff.mpr hz_2)
    have hfst_gt : 63 / 64 - δ / 4 < ‖euc4FstCLM (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (q.1, 0)))‖ := by
      rw [v0Scale1_fst_of_le2 δ hz_2, norm_smul, Real.norm_of_nonneg (by linarith only [hδ1]),
        (v0ModelExactNeck_fst_snd hq_neck).2.1, swarmR1_eq_one hq_sq, mul_one]
      linarith only [hδ_lt_256]
    change S_fin.extMap (q.1, 0) = C.scaledEmbed (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (q.1, 0)))
    rw [hSfin_ext0 q, hSraw_ext (q.1, 0),
      D_m.sphere.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩]
    change Ψ_tot (D_m.sphere.core q) = _
    rw [hDm_neck q hq_neck, hΨtot_scaled hz_72, hang_gt _ hfst_gt]
  have hTransv := v0_shifted_hit_transverse Qv hLift m S_fin hδ_pos hδ_lt_cliff
    hx_open hx_hit_eq hHit_S hExt_near
  exact ⟨{
    sphere := S_fin
    δ_hit := δ
    x_hit := x_hit
    hδ_pos := hδ_pos
    hδ_lt_cliff := hδ_lt_cliff
    hδ_lt_256 := hδ_lt_256
    regular := hSfin_reg
    small := hSfin_small
    core_sub_star := hSfin_core_sub_star
    clear_stage4Obs := hSfin_disj_stage4Obs
    clear_outerCollar := fun l => hSfin_disj_Zext.mono_right fun _ hy =>
      Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l, hy⟩)))
    clear_crescent := fun k => by
      by_cases hkm : k = m
      · subst hkm; exact hSfin_disj_cresc_m
      · exact hSfin_disj_Zext.mono_right fun _ hy => Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, hkm⟩, hy⟩))
    clear_parTorusShell := hSfin_disj_parShell
    clear_parTorus := hSfin_disj_par
    clear_foreignWhit := fun l hml => hSfin_disj_Zext.mono_right fun _ hy =>
      Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨l, hml.symm⟩, hy⟩)))
    x_hit_open := hx_open
    x_hit_band := hx_band
    x_hit_half := hx_inner
    x_hit_radMax := hx_radMax
    hit_model_eq := hx_hit_eq
    hit_eq := hHit_S.trans hx_hit_eq.symm
    hit_unique := hHit_uniq
    hit_transv := hTransv
  }⟩

/-- Unconditional global family of pre-Stage-1 contraction spheres. -/
theorem sub24Prot_exists_preSpheres_all
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift) :
    Nonempty (∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift outCaps m) :=
  ⟨fun m => Classical.choice (sub24Prot_exists_preSphere_one Qv hLift hFull outCaps m)⟩

/-- Local finiteness of the pre-Stage-1 contraction sphere cores across all corners `m`. -/
lemma sub24Prot_preSphereCore_lf
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (sph₀ : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift outCaps m) :
    LocallyFinite (fun m : Qv.Q.S.κ => Set.range (sph₀ m).sphere.core) := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r hFull.cornerChart_lf ?_
  intro R
  obtain ⟨C_bd, _, hC_bd⟩ := exists_bound_controlRadius_on_Iic (extra05_r1PreSlabRadius η_fill) R
  refine ⟨R + C_bd, fun m x hx hxr => ?_⟩
  let y₀ : M := (sph₀ m).sphere.core swarmContractionHitPole
  have hy₀_img : y₀ ∈ (Qv.Q.cornerChart m).chart.imgBall := by
    rw [show y₀ = (Qv.Q.S.whitney m).core (sph₀ m).x_hit from (sph₀ m).hit_eq, (sph₀ m).hit_model_eq]
    have hcl4 : v0Scale1 (sph₀ m).δ_hit (DiffTop.cliffordParam 1 (0, 0)) ∈ Metric.closedBall (0 : Euc4) 4 := by
      have hcl2 : ‖DiffTop.cliffordParam 1 (0, 0)‖ ≤ 2 := by
        have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [DiffTop.cliffordParam]; norm_num
        nlinarith only [hsq, norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
      rw [mem_closedBall_zero_iff]
      exact (v0Scale1_norm_le (sph₀ m).hδ_pos.le (by linarith [(sph₀ m).hδ_lt_256]) _).trans
        (hcl2.trans (by norm_num))
    exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨_, hcl4, rfl⟩
  have hdist : dist (r x) (r y₀) < (1 / 10 : ℝ) * extra05_r1PreSlabRadius η_fill (r x) :=
    s24c_star_union_tight_diameter_r1 Qv m (outCaps.toF3S2.clean.capB m)
      (outCaps.toF3S2.validB.hCollar m) (outCaps.capB_small_preSlab2 m)
      x ((sph₀ m).core_sub_star hx) y₀ (Or.inl hy₀_img)
  have hpos := (extra05_r1PreSlabRadius η_fill).pos (r x)
  have hle : dist (r x) (r y₀) ≤ C_bd := (hdist.le.trans (by linarith only [hpos])).trans (hC_bd _ hxr)
  have habs : |(r x).1 - (r y₀).1| ≤ C_bd := by simpa [Subtype.dist_eq, Real.dist_eq] using hle
  exact ⟨y₀, hy₀_img, by linarith only [(abs_le.mp habs).1, hxr]⟩

/-- Closedness of the global union of all pre-Stage-1 contraction sphere cores. -/
lemma sub24Prot_preSphereCoreUnion_isClosed
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (sph₀ : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift outCaps m) :
    IsClosed (⋃ m : Qv.Q.S.κ, Set.range (sph₀ m).sphere.core) :=
  (sub24Prot_preSphereCore_lf Qv hLift hFull outCaps sph₀).isClosed_iUnion fun m =>
    (isCompact_range (sph₀ m).sphere.core.continuous).isClosed

end PreStage1Spheres

#print axioms Sub24ProtPreSphereOneGen.toRound1SphereOne
#print axioms Sub24ProtPreSphereOneGen.x_hit_not_mem_shellUnion
#print axioms Sub24ProtPreSphereOneGen.x_hit_not_mem_narrowShell
#print axioms sub24Prot_exists_preSphere_one
#print axioms sub24Prot_exists_preSpheres_all
#print axioms sub24Prot_preSphereCore_lf
#print axioms sub24Prot_preSphereCoreUnion_isClosed

end Poincare4DModern.Core
