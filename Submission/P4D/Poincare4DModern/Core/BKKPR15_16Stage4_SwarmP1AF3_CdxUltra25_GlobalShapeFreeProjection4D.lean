import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_GlobalInitialBoundaryLinkingAudit4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_03B_SurfaceStageObstruction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Shape-free conditional obstruction for frozen V3

This is a criterion for arbitrary embedded Stage-2 surface stages,
not only a particular pushed-off torus or a normal-coordinate sweep.
The criterion requires an actual continuous linking map with zero locus
in the fixed forbidden obstacle bundle and a winding attaching loop.
It is not a proof of existence of that linking map. The initial-core
relative disk theorem in the preceding module explains why such an
initial-boundary separator alone cannot be obtained from the ordinary
generic-cap hypothesis.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Shape

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M} {b : FramedDiskBoundary M K}

/-- The core of any smooth surface stage meets its own full attaching
solid torus only on the one-dimensional attaching core. This uses the
literal stage model and exact seam gluing, without a condition on the
ambient position of the stage. -/
theorem cdxUltra25_surface_core_inter_attachCore
    (S : SmoothModelSurfaceStage4D b) :
    S.toThickened.coreSurface ∩ Set.range b.map =
      Set.range (cdxUltra25_attachCore b) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨hx, p, rfl⟩
    have hpn : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hp : p.1 ∈ puncturedDiscBase S.toThickened.genus S.genus_pos :=
      outerAnnulus_subset_puncturedDiscBase _ S.genus_pos (by
        change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖
        rw [hpn]; norm_num)
    have hpm : b.map p ∈ S.baseMap '' (handleToEuc4 ''
        puncturedDiscBase S.toThickened.genus S.genus_pos) :=
      ⟨handleToEuc4 p.1, ⟨p.1, hp, rfl⟩, S.agrees_b p⟩
    rw [S.coreSurface_eq] at hx
    rcases hx with hx | hx
    · obtain ⟨_, ⟨q, hq, rfl⟩, heq⟩ := hx
      have hpq : q = p.1 := isEmbedding_handleToEuc4.injective
        (S.injOn_base ⟨q, hq.1, rfl⟩ ⟨p.1, hp, rfl⟩
          (heq.trans (S.agrees_b p).symm))
      have hp0 : (p.1.2 : Euc 2) = 0 := hpq ▸ hq.2
      let u : BoundaryS1 := ⟨p.1.1, p.2⟩
      refine ⟨u, ?_⟩
      unfold cdxUltra25_attachCore
      congr 1
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        exact hp0.symm
    · obtain ⟨j, z, hz, heq⟩ := mem_iUnion.mp hx
      have hz_sub : z ∈ modelPuncturedTorus4D := by
        rcases hz with ⟨q, hq, rfl⟩
        exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩
      have hm : b.map p ∈ (S.baseMap '' (handleToEuc4 ''
          puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
          (S.torusMap j '' modelPuncturedTorus4D) := ⟨hpm, z, hz_sub, heq⟩
      rw [S.base_inter_torus j] at hm
      obtain ⟨_, ⟨q, hq, rfl⟩, hqe⟩ := hm
      have hpq : q = p.1 := isEmbedding_handleToEuc4.injective
        (S.injOn_base ⟨q, punctureSeam_subset_puncturedDiscBase S.genus_pos j hq, rfl⟩
          ⟨p.1, hp, rfl⟩ (hqe.trans (S.agrees_b p).symm))
      have hlt := punctureBall_norm_lt_quarter S.genus_pos j (le_of_eq hq)
      rw [hpq, hpn] at hlt
      norm_num at hlt
  · rintro _ ⟨u, rfl⟩
    exact ⟨S.toThickened.core_bdry_subset ⟨u, mem_univ _, rfl⟩,
      ⟨_, rfl⟩⟩

/-- If a map vanishes only on a forbidden obstacle set and on no point
of the attaching core, any surface stage with two-slit winding on its
attaching core must have a forbidden open-body collision. -/
theorem cdxUltra25_surface_must_hit_openObstacle
    (S : SmoothModelSurfaceStage4D b) {L : M → ℂ} (hL : Continuous L)
    (Z : Set M) (hZ : ∀ z : M, L z = 0 → z ∈ Z)
    (hAtt : ∀ u : BoundaryS1, L (cdxUltra25_attachCore b u) ≠ 0)
    (h : ℝ → BoundaryS1) (hh_cont : ContinuousOn h (Icc 0 1)) (hh_per : h 0 = h 1)
    (hFirst : ∀ t ∈ Icc (0 : ℝ) (1 / 2), 0 < (L (cdxUltra25_attachCore b (h t))).re)
    (hSecond : ∀ t ∈ Icc (1 / 2 : ℝ) 1, ¬
      (0 ≤ (L (cdxUltra25_attachCore b (h t))).re ∧ (L (cdxUltra25_attachCore b (h t))).im = 0))
    (h0_im : (L (cdxUltra25_attachCore b (h 0))).im < 0)
    (hHalf_im : 0 < (L (cdxUltra25_attachCore b (h (1 / 2)))).im) :
    ∃ z ∈ S.toThickened.coreSurface \ Set.range b.map, z ∈ Z := by
  by_contra hn
  have hL_ne : ∀ z ∈ S.toThickened.coreSurface, L z ≠ 0 := by
    intro z hz hzero
    by_cases hb : z ∈ Set.range b.map
    · have hCore : z ∈ Set.range (cdxUltra25_attachCore b) := by
        rw [← cdxUltra25_surface_core_inter_attachCore S]
        exact ⟨hz,hb⟩
      obtain ⟨u, rfl⟩ := hCore
      exact hAtt u hzero
    · exact hn ⟨z, ⟨hz,hb⟩, hZ z hzero⟩
  exact SwarmV5Close.v5c_surfaceStage_not_twoSlit_winding S hL hL_ne h hh_cont hh_per
    hFirst hSecond h0_im hHalf_im

end Shape

section FrozenV3
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_branch η_r1 η_body : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- The fixed part of the literal V3 forbidden open-body carrier. -/
def cdxUltra25_fixedV3BodyObstacle (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Set M :=
  (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
  v6StepDKbB Qv ∪ extra05E_crescentUnion Qv ∪
  (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)

/-- For every literal V3 witness and every A and B branch, the entire
fixed forbidden bundle is avoided off the full necessary attaching
seam. -/
theorem cdxUltra25_v3_openBodies_clear_fixedBundle
    {S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (W : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2)
    (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) :
    Disjoint ((S2.GA l j).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisA j).map)
      (cdxUltra25_fixedV3BodyObstacle S1) ∧
    Disjoint ((S2.GB l j).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisB j).map)
      (cdxUltra25_fixedV3BodyObstacle S1) := by
  have hB := W.openBody_clear_v6KbB l j
  have hAStage : Disjoint ((S2.GA l j).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisA j).map)
      (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) := by
    apply Set.disjoint_iUnion_right.mpr
    intro m
    by_cases h : l = m
    · subst m
      rw [Set.disjoint_left]
      intro p hp hStage
      exact hp.2 (S2.seamA l j ▸ ⟨hp.1,hStage⟩)
    · exact (S2.branchBodyDisjointForeignStage1 l m h (Sum.inl j)).mono_left Set.sdiff_subset
  have hBStage : Disjoint ((S2.GB l j).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisB j).map)
      (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) := by
    apply Set.disjoint_iUnion_right.mpr
    intro m
    by_cases h : l = m
    · subst m
      rw [Set.disjoint_left]
      intro p hp hStage
      exact hp.2 (S2.seamB l j ▸ ⟨hp.1,hStage⟩)
    · exact (S2.branchBodyDisjointForeignStage1 l m h (Sum.inr j)).mono_left Set.sdiff_subset
  have hCrescentA : Disjoint ((S2.GA l j).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisA j).map)
      (extra05E_crescentUnion Qv) := by
    apply Set.disjoint_iUnion_right.mpr
    intro m
    exact (W.toV2.hS2Body_clear_crescent m l j).mono_left
      (Set.sdiff_subset.trans subset_union_left)
  have hCrescentB : Disjoint ((S2.GB l j).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisB j).map)
      (extra05E_crescentUnion Qv) := by
    apply Set.disjoint_iUnion_right.mpr
    intro m
    exact (W.toV2.hS2Body_clear_crescent m l j).mono_left
      (Set.sdiff_subset.trans subset_union_right)
  have hExactA : Disjoint ((S2.GA l j).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisA j).map)
      (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
    apply Set.disjoint_iUnion_right.mpr
    intro m
    exact (W.toV2.hS2Body_clear_exact m l j).1.mono Set.sdiff_subset
      (extra05_neckSlab_sub_exactDualCore Qv m (W.toV2.M_B m) (W.toV2.validMB.hCollar m))
  have hExactB : Disjoint ((S2.GB l j).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisB j).map)
      (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
    apply Set.disjoint_iUnion_right.mpr
    intro m
    exact (W.toV2.hS2Body_clear_exact m l j).2.mono Set.sdiff_subset
      (extra05_neckSlab_sub_exactDualCore Qv m (W.toV2.M_B m) (W.toV2.validMB.hCollar m))
  exact ⟨((hAStage.union_right hB.1).union_right hCrescentA).union_right hExactA,
    ((hBStage.union_right hB.2).union_right hCrescentB).union_right hExactB⟩

/-- Global shape-independent conditional obstruction to a V3 candidate.
Unlike the longitude-sweep theorem this does not assume ANY shell chart
or detour geometry. The explicit additional hypothesis is a global
linking map with zeros in the fixed bundle and nonzero winding on one
specified initial B attaching core. -/
theorem cdxUltra25_no_v3_B_of_global_projection
    (S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus)
    {L : M → ℂ} (hL : Continuous L)
    (hZ : ∀ z : M, L z = 0 → z ∈ cdxUltra25_fixedV3BodyObstacle S1)
    (hAtt : ∀ u : BoundaryS1,
      L (cdxUltra25_attachCore ((S1.T l).stage.toThickened.basisB j) u) ≠ 0)
    (h : ℝ → BoundaryS1) (hh_cont : ContinuousOn h (Icc 0 1)) (hh_per : h 0 = h 1)
    (hFirst : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      0 < (L (cdxUltra25_attachCore ((S1.T l).stage.toThickened.basisB j) (h t))).re)
    (hSecond : ∀ t ∈ Icc (1 / 2 : ℝ) 1, ¬
      (0 ≤ (L (cdxUltra25_attachCore ((S1.T l).stage.toThickened.basisB j) (h t))).re ∧
       (L (cdxUltra25_attachCore ((S1.T l).stage.toThickened.basisB j) (h t))).im = 0))
    (h0_im : (L (cdxUltra25_attachCore ((S1.T l).stage.toThickened.basisB j) (h 0))).im < 0)
    (hHalf_im : 0 < (L (cdxUltra25_attachCore ((S1.T l).stage.toThickened.basisB j) (h (1 / 2)))).im) :
    IsEmpty (V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2) where
  false W := by
    obtain ⟨z, hz, hzZ⟩ := cdxUltra25_surface_must_hit_openObstacle (S2.GB l j).stage
      hL (cdxUltra25_fixedV3BodyObstacle S1) hZ hAtt h hh_cont hh_per hFirst hSecond h0_im hHalf_im
    have hzBody : z ∈ (S2.GB l j).bodyCarrier :=
      ((S2.GB l j).stage.toThickened.coreSurface_subset.trans
        (subset_union_of_subset_left subset_union_left _)) hz.1
    exact Set.disjoint_left.mp (cdxUltra25_v3_openBodies_clear_fixedBundle W l j).2 ⟨hzBody,hz.2⟩ hzZ

/-- Global shape-independent conditional obstruction to a V3 candidate.
Unlike the longitude-sweep theorem this does not assume ANY shell chart
or detour geometry. The explicit additional hypothesis is a global
linking map with zeros in the fixed bundle and nonzero winding on one
specified initial A attaching core. -/
theorem cdxUltra25_no_v3_A_of_global_projection
    (S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus)
    {L : M → ℂ} (hL : Continuous L)
    (hZ : ∀ z : M, L z = 0 → z ∈ cdxUltra25_fixedV3BodyObstacle S1)
    (hAtt : ∀ u : BoundaryS1,
      L (cdxUltra25_attachCore ((S1.T l).stage.toThickened.basisA j) u) ≠ 0)
    (h : ℝ → BoundaryS1) (hh_cont : ContinuousOn h (Icc 0 1)) (hh_per : h 0 = h 1)
    (hFirst : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      0 < (L (cdxUltra25_attachCore ((S1.T l).stage.toThickened.basisA j) (h t))).re)
    (hSecond : ∀ t ∈ Icc (1 / 2 : ℝ) 1, ¬
      (0 ≤ (L (cdxUltra25_attachCore ((S1.T l).stage.toThickened.basisA j) (h t))).re ∧
       (L (cdxUltra25_attachCore ((S1.T l).stage.toThickened.basisA j) (h t))).im = 0))
    (h0_im : (L (cdxUltra25_attachCore ((S1.T l).stage.toThickened.basisA j) (h 0))).im < 0)
    (hHalf_im : 0 < (L (cdxUltra25_attachCore ((S1.T l).stage.toThickened.basisA j) (h (1 / 2)))).im) :
    IsEmpty (V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2) where
  false W := by
    obtain ⟨z, hz, hzZ⟩ := cdxUltra25_surface_must_hit_openObstacle (S2.GA l j).stage
      hL (cdxUltra25_fixedV3BodyObstacle S1) hZ hAtt h hh_cont hh_per hFirst hSecond h0_im hHalf_im
    have hzBody : z ∈ (S2.GA l j).bodyCarrier :=
      ((S2.GA l j).stage.toThickened.coreSurface_subset.trans
        (subset_union_of_subset_left subset_union_left _)) hz.1
    exact Set.disjoint_left.mp (cdxUltra25_v3_openBodies_clear_fixedBundle W l j).1 ⟨hzBody,hz.2⟩ hzZ

end FrozenV3


section InputAudit
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}

/-- The fixed V3 obstacle bundle is already part of the actual
open-core obstacle input to Sub2.5's generic-cap step. -/
theorem cdxUltra25_fixedV3BodyObstacle_subset_Zopen :
    cdxUltra25_fixedV3BodyObstacle S1 ⊆ extra05E_sub25_Zopen Qv S1 := by
  rintro z (((hStage | hB) | hC) | hNS)
  · exact Or.inl (Or.inl hStage)
  · obtain ⟨m, hm⟩ := mem_iUnion.mp hB
    exact Or.inl (Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, Or.inr hm⟩))))
  · exact Or.inr hC
  · exact Or.inl (Or.inr (Or.inr hNS))

/-- The shape-independent winding obstruction's map cannot exist
for an actual Sub2.5 parallel attaching core under the generic-cap
contract. Any genuine global obstruction must use more than this
initial-boundary winding test. -/
theorem cdxUltra25_input_excludes_fixedBundle_winding
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {L : M → ℂ} (hL : Continuous L)
    (hZ : ∀ z : M, L z = 0 → z ∈ cdxUltra25_fixedV3BodyObstacle S1)
    (hAtt : ∀ u : BoundaryS1, L (cdxUltra25_attachCore (extra05E_sub25_parBdry x) u) ≠ 0)
    (h : ℝ → BoundaryS1) (hh_cont : ContinuousOn h (Icc 0 1)) (hh_per : h 0 = h 1)
    (hFirst : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      0 < (L (cdxUltra25_attachCore (extra05E_sub25_parBdry x) (h t))).re)
    (hSecond : ∀ t ∈ Icc (1 / 2 : ℝ) 1, ¬
      (0 ≤ (L (cdxUltra25_attachCore (extra05E_sub25_parBdry x) (h t))).re ∧
       (L (cdxUltra25_attachCore (extra05E_sub25_parBdry x) (h t))).im = 0))
    (h0_im : (L (cdxUltra25_attachCore (extra05E_sub25_parBdry x) (h 0))).im < 0)
    (hHalf_im : 0 < (L (cdxUltra25_attachCore (extra05E_sub25_parBdry x) (h (1 / 2)))).im) :
    False := by
  let A := cdxUltra25_relativeCoreComplement (extra05E_sub25_parBdry x)
    (extra05E_sub25_Zopen Qv S1 ∪ extra05E_sub25_Zcore sep x)
  let R : A → ℂ := fun q => L q.1
  have hR : Continuous R := hL.comp continuous_subtype_val
  have hR_ne (q : A) : R q ≠ 0 := by
    intro h0
    have hz := cdxUltra25_fixedV3BodyObstacle_subset_Zopen (hZ q.1 h0)
    have hmem : q.1 ∈ Set.range (cdxUltra25_attachCore (extra05E_sub25_parBdry x)) := by
      by_contra hnot
      exact q.2 ⟨Or.inl hz, hnot⟩
    obtain ⟨u, hu⟩ := hmem
    exact hAtt u (hu.symm ▸ h0)
  exact cdxUltra25_initialCore_excludes_relative_twoSlit G x R hR hR_ne h hh_cont hh_per
    (fun t => L (cdxUltra25_attachCore (extra05E_sub25_parBdry x) (h t)))
    (fun t q heq => congrArg L heq.symm)
    hFirst hSecond h0_im hHalf_im

end InputAudit

#print axioms cdxUltra25_surface_core_inter_attachCore
#print axioms cdxUltra25_surface_must_hit_openObstacle
#print axioms cdxUltra25_v3_openBodies_clear_fixedBundle
#print axioms cdxUltra25_no_v3_B_of_global_projection
#print axioms cdxUltra25_no_v3_A_of_global_projection
#print axioms cdxUltra25_fixedV3BodyObstacle_subset_Zopen
#print axioms cdxUltra25_input_excludes_fixedBundle_winding

end Poincare4DModern.Core
