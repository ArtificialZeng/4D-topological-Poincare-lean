import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_47A_LowCoreSweepLinking4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_GlobalShapeFreeProjection4D

/-! Every continuous filling of the actual B attaching core intersects
the complete explicit low sweep, even if the filling leaves the chart.
The linking map is defined globally, with its zero locus inside the
sweep. Thus replacing the B core cannot save this specific complete
torus or any larger body retaining it.
No arbitrary surface is asserted to contain this geometric sweep. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private lemma link_center_bounds48 (α : ℝ) (i : Fin 2) :
    (63/64 : ℝ) ≤ outCorT1Center α i ∧ outCorT1Center α i ≤ 65/64 := by
  have hh := abs_le.mp (Real.abs_sin_le_one α)
  fin_cases i <;> simp [outCorT1Center] <;> constructor <;> linarith

private def linkOffset48 (α : ℝ) : ℝ :=
  (63/64 - outCorT1Center α 0)^2 + (outCorT1Center α 1)^2 +
    (63/64 : ℝ)^2 - (3/4 : ℝ)^2
private def linkScale48 (α : ℝ) : ℝ := 2 * outCorT1Center α 1 * (63/64)

private lemma linkOffset_bounds48 (α : ℝ) :
    0 < linkOffset48 α ∧ linkOffset48 α < linkScale48 α := by
  obtain ⟨hl0,hu0⟩ := link_center_bounds48 α 0
  obtain ⟨hl1,hu1⟩ := link_center_bounds48 α 1
  have hm0 := mul_nonneg (show 0 ≤ outCorT1Center α 1-63/64 by linarith)
    (show 0 ≤ outCorT1Center α 1+63/64 by linarith)
  have hm1 := mul_nonneg (show 0 ≤ 65/64-outCorT1Center α 0 by linarith)
    (show 0 ≤ outCorT1Center α 0-61/64 by linarith)
  have hm2 := mul_nonneg (show 0 ≤ 65/64-outCorT1Center α 1 by linarith)
    (show 0 ≤ outCorT1Center α 1-61/64 by linarith)
  unfold linkOffset48 linkScale48
  constructor <;> nlinarith [sq_nonneg ((63/64 : ℝ)-outCorT1Center α 0)]

private def normalizeLink48 (α : ℝ) (v : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![(v 0-linkOffset48 α)/linkScale48 α,v 1/(63/64)]

private lemma normalizeLink_cont48 (α : ℝ) : Continuous (normalizeLink48 α) := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
  apply continuous_pi
  intro i; fin_cases i
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub continuous_const).div_const _
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.div_const _

private lemma normalizeLink_zero_inner48 (α : ℝ) : ‖normalizeLink48 α 0‖ < 1 := by
  obtain ⟨h0,h1⟩ := linkOffset_bounds48 α
  have hsc : 0 < linkScale48 α := h0.trans h1
  have hh : linkOffset48 α / linkScale48 α < 1 := (div_lt_one hsc).mpr h1
  have hnorm : ‖normalizeLink48 α 0‖ = linkOffset48 α / linkScale48 α := by
    have hsq : ‖normalizeLink48 α 0‖^2 = (linkOffset48 α / linkScale48 α)^2 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
      simp [normalizeLink48,Real.norm_eq_abs,abs_of_pos h0,abs_of_pos hsc]
    nlinarith [norm_nonneg (normalizeLink48 α 0),div_nonneg h0.le hsc.le]
  rw [hnorm]; exact hh

private lemma normalizeLink_inj48 (α : ℝ) : Function.Injective (normalizeLink48 α) := by
  have hsc : 0 < linkScale48 α := (linkOffset_bounds48 α).1.trans (linkOffset_bounds48 α).2
  intro u v h
  have hh0 := congrArg (fun w : Euc 2 => w 0) h
  have hh1 := congrArg (fun w : Euc 2 => w 1) h
  change (u 0-linkOffset48 α)/linkScale48 α = (v 0-linkOffset48 α)/linkScale48 α at hh0
  change u 1/(63/64 : ℝ) = v 1/(63/64 : ℝ) at hh1
  rw [div_left_inj' hsc.ne'] at hh0
  ext i; fin_cases i
  · change u 0 = v 0
    linarith only [hh0]
  · change u 1 = v 1
    linarith only [hh1]

private lemma link_normalized_rim48 (α : ℝ) (u : ClosedD2) (hu : ‖(u:Euc 2)‖ = 1) :
    normalizeLink48 α (cdxUltra25_lowLinkFun α (swarmModelMeridianB.core u)) =
      swarmDiskShift2D (-u.1) := by
  let w := swarmDiskShift2D (-u.1)
  have hw : ‖w‖ = 1 := by dsimp [w]; rw [norm_swarmDiskShift2D,norm_neg,hu]
  have hwn := EuclideanSpace.norm_sq_eq w
  rw [hw,Fin.sum_univ_two] at hwn
  simp only [Real.norm_eq_abs,sq_abs,one_pow] at hwn
  have hB : ‖swarmMeridianNormalB‖ = 63/64 := by
    unfold swarmMeridianNormalB
    rw [norm_smul,Real.norm_of_nonneg (by norm_num),norm_rotAngle2D,norm_torusBaseE0,mul_one]
    norm_num
  have hsc : 0 < linkScale48 α := (linkOffset_bounds48 α).1.trans (linkOffset_bounds48 α).2
  have hR : swarmMeridianRadiusB = 63/64 := by norm_num [swarmMeridianRadiusB]
  rw [swarmModelMeridianB_core_apply,hR]
  change normalizeLink48 α (cdxUltra25_lowLinkFun α (euc2ProdToEuc4 (swarmMeridianNormalB,(63/64:ℝ) • w))) = w
  ext i; fin_cases i
  · change ((‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ - outCorT1Center α 0)^2 +
      (((euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) 0 + outCorT1Center α 1)^2 +
      (((euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) 1)^2 - (3/4:ℝ)^2 - linkOffset48 α)/linkScale48 α = w 0
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,hB,div_eq_iff hsc.ne']
    change (((63/64:ℝ)-outCorT1Center α 0)^2 +
      ((63/64:ℝ)*w 0+outCorT1Center α 1)^2 + ((63/64:ℝ)*w 1)^2 -
      (3/4:ℝ)^2 - linkOffset48 α) = (w 0)*linkScale48 α
    unfold linkOffset48 linkScale48
    nlinarith [hwn]
  · change ((euc4ToEuc2Prod (euc2ProdToEuc4 (swarmMeridianNormalB,(63/64:ℝ) • w))).2) 1 / (63/64 : ℝ) = w 1
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    change (63/64 : ℝ)*w 1/(63/64 : ℝ) = w 1
    ring

/-- The norm-preserving disc reparametrization of the raw B rim. -/
private def linkDiscReparam48 : ClosedD2 ≃ₜ ClosedD2 := by
  let f : ClosedD2 → ClosedD2 := fun u =>
    ⟨swarmDiskShift2D (-u.1),mem_closedBall_zero_iff.mpr (by
      rw [norm_swarmDiskShift2D,norm_neg]; exact mem_closedBall_zero_iff.mp u.2)⟩
  have hf : Continuous f := (contDiff_swarmDiskShift2D.continuous.comp continuous_subtype_val.neg).subtype_mk _
  have hi : Injective f := by
    intro u v h
    apply Subtype.ext
    exact neg_inj.mp (swarmDiskShift2D_bijective.1 (congrArg Subtype.val h))
  have hs : Surjective f := by
    intro u
    obtain ⟨v,hv⟩ := swarmDiskShift2D_bijective.2 u.1
    have hn : ‖v‖ ≤ 1 := by
      rw [← norm_swarmDiskShift2D v,hv]; exact mem_closedBall_zero_iff.mp u.2
    refine ⟨⟨-v,mem_closedBall_zero_iff.mpr (by rwa [norm_neg])⟩,?_⟩
    apply Subtype.ext
    change swarmDiskShift2D (-(-v)) = u.1
    rwa [neg_neg]
  exact hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi,hs⟩)

private lemma linkDiscReparam_val48 (u : ClosedD2) :
    (linkDiscReparam48 u).1 = swarmDiskShift2D (-u.1) := rfl

section GeneralChart
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M}

/-- Exact global obstruction to clearing a full large low sweep by
pushing the B disk, with no restrictions on the filling's image. -/
theorem cdxUltra25_lowSweep_hits_every_B_filling
    (C : SmoothChart4D M K) (hC : 4*C.scale ≤ C.radius) (α : ℝ)
    (F : C(ClosedD2,M))
    (hB : ∀ w : BoundaryS1, F (boundaryS1ToD2 w) =
       C.scaledEmbed (swarmModelMeridianB.core (boundaryS1ToD2 w))) :
    (Set.range F ∩ C.scaledEmbed '' (cdxUltra25_lowSweep α ''
      (sphere (0:Euc 2) 1 ×ˢ sphere (0:Euc 2) 1))).Nonempty := by
  let f : ClosedD2 → Euc 2 := fun u =>
    normalizeLink48 α (cdxUltra25_lowGlobalLink C α (F (linkDiscReparam48.symm u)))
  have hf : Continuous f := (normalizeLink_cont48 α).comp ((cdxUltra25_lowGlobalLink_continuous C hC α).comp
    (F.continuous.comp linkDiscReparam48.symm.continuous))
  have hb (w : BoundaryS1) : f (boundaryS1ToD2 w) = w.1 := by
    let u := linkDiscReparam48.symm (boundaryS1ToD2 w)
    have he : linkDiscReparam48 u = boundaryS1ToD2 w := linkDiscReparam48.apply_symm_apply _
    have hnorm : ‖(u:Euc 2)‖ = 1 := by
      have he' := congrArg (fun v : ClosedD2 => ‖v.1‖) he
      rw [linkDiscReparam_val48,norm_swarmDiskShift2D,norm_neg] at he'
      exact he'.trans (mem_sphere_zero_iff_norm.mp w.2)
    let w' : BoundaryS1 := ⟨u.1,mem_sphere_zero_iff_norm.mpr hnorm⟩
    have hw'u : boundaryS1ToD2 w' = u := Subtype.ext rfl
    have hF := hB w'
    rw [hw'u] at hF
    have hnorm3 : ‖swarmModelMeridianB.core u‖ ≤ 3 :=
      (mem_ball_zero_iff.mp (swarmModelMeridianB_framing_subset_ball2
        (swarmModelMeridianB.range_core_subset ⟨u,rfl⟩))).le.trans (by norm_num)
    change normalizeLink48 α (cdxUltra25_lowGlobalLink C α (F u)) = w.1
    rw [hF,cdxUltra25_lowGlobalLink_on_ball3 C hC α hnorm3, link_normalized_rim48 α u hnorm]
    exact (linkDiscReparam_val48 u).symm.trans (congrArg Subtype.val he)
  obtain ⟨u,hu⟩ := cdxUltra25_disk_extension_hits_inner f hf hb
    (normalizeLink48 α 0) (normalizeLink_zero_inner48 α)
  have hz : cdxUltra25_lowGlobalLink C α (F (linkDiscReparam48.symm u)) = 0 :=
    normalizeLink_inj48 α hu
  exact ⟨F (linkDiscReparam48.symm u),⟨_,rfl⟩,
    cdxUltra25_lowGlobalLink_zero_on_sweep C hC α hz⟩
end GeneralChart

section ActualV3
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_branch η_r1 η_body : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

theorem cdxUltra25_lowSweep_hits_validB
    {η_cap : ControlRadius}
    {M_B : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))}
    (h : V0ValidCapBV2 Qv hLift η_cap M_B) (m : Qv.Q.S.κ) (α : ℝ) :
    (Set.range (M_B m).disc.core ∩ (Qv.Q.cornerChart m).chart.scaledEmbed ''
      (cdxUltra25_lowSweep α '' (sphere (0:Euc 2) 1 ×ˢ sphere (0:Euc 2) 1))).Nonempty := by
  apply cdxUltra25_lowSweep_hits_every_B_filling (Qv.Q.cornerChart m).chart
    (Qv.Q.cornerChart m).scale_four.le α (M_B m).disc.core
  intro w
  exact h.hCollar m (boundaryS1ToD2 w,⟨0,mem_closedBall_self zero_le_one⟩)
    (by change (1/2:ℝ) ≤ ‖w.1‖; rw [mem_sphere_zero_iff_norm.mp w.2]; norm_num)

/-- In an actual valid B cap the collision must be on the strict
inner half: the entire fixed outer collar is avoided by the sweep. -/
theorem cdxUltra25_lowSweep_hits_validB_inner
    {η_cap : ControlRadius}
    {M_B : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))}
    (h : V0ValidCapBV2 Qv hLift η_cap M_B) (m : Qv.Q.S.κ) (α : ℝ) :
    ∃ u : ClosedD2, ‖(u:Euc 2)‖ < 1/2 ∧
      (M_B m).disc.core u ∈ (Qv.Q.cornerChart m).chart.scaledEmbed ''
      (cdxUltra25_lowSweep α '' (sphere (0:Euc 2) 1 ×ˢ sphere (0:Euc 2) 1)) := by
  obtain ⟨x,⟨u,hu⟩,⟨z,⟨p,hp,hpz⟩,hz⟩⟩ := cdxUltra25_lowSweep_hits_validB h m α
  have hp1 := mem_sphere_zero_iff_norm.mp hp.1
  have hp2 := mem_sphere_zero_iff_norm.mp hp.2
  refine ⟨u,?_,⟨z,⟨p,hp,hpz⟩,hz.trans hu.symm⟩⟩
  by_contra! houter
  have hcol := h.hCollar m (u,⟨0,mem_closedBall_self zero_le_one⟩) houter
  change (M_B m).disc.core u = (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.core u) at hcol
  have hz4 : z ∈ closedBall (0:Euc4) 4 :=
    ball_subset_closedBall (hpz ▸ cdxUltra25_lowSweep_ball4 α p hp1 hp2)
  have hu4 : swarmModelMeridianB.core u ∈ closedBall (0:Euc4) 4 :=
    ball_subset_closedBall (ball_subset_ball (by norm_num : (2:ℝ) ≤ 4)
      (swarmModelMeridianB_framing_subset_ball2 (swarmModelMeridianB.range_core_subset ⟨u,rfl⟩)))
  have heq : swarmModelMeridianB.core u = z :=
    (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le hu4 hz4
      (hcol.symm.trans (hu.trans hz.symm))
  have hslab : z ∈ v0ModelOuterSlab := by
    exact ⟨(u,⟨0,mem_closedBall_self zero_le_one⟩),⟨houter,rfl⟩,heq⟩
  exact cdxUltra25_lowSweep_clear_slab α p hp1 hp2 (hpz ▸ hslab)

/-- Frozen V3 excludes the explicit complete sweep as a subset of
either branch body, even if the actual B filling is moved out of chart. -/
theorem cdxUltra25_no_v3_of_full_lowSweep
    (S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (l m : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (α : ℝ)
    (hSub : (Qv.Q.cornerChart m).chart.scaledEmbed ''
      (cdxUltra25_lowSweep α '' (sphere (0:Euc 2) 1 ×ˢ sphere (0:Euc 2) 1)) ⊆
        (S2.GA l j).bodyCarrier ∪ (S2.GB l j).bodyCarrier) :
    IsEmpty (V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2) := by
  refine ⟨fun W => ?_⟩
  obtain ⟨p,hp,hps⟩ := cdxUltra25_lowSweep_hits_validB W.toV2.validMB m α
  have hpobs : p ∈ SwarmV5.swarmRound2ExactDualCore Qv m (W.toV2.M_B m) := by
    exact Or.inr hp
  rcases hSub hps with hA|hB
  · exact Set.disjoint_left.mp (W.toV2.hS2Body_clear_exact m l j).1 hA hpobs
  · exact Set.disjoint_left.mp (W.toV2.hS2Body_clear_exact m l j).2 hB hpobs
end ActualV3

#print axioms cdxUltra25_lowSweep_hits_every_B_filling
#print axioms cdxUltra25_lowSweep_hits_validB
#print axioms cdxUltra25_lowSweep_hits_validB_inner
#print axioms cdxUltra25_no_v3_of_full_lowSweep
end Poincare4DModern.Core
