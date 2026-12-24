import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_70_ActualDistinctHitPushDown4D
import Submission.P4D.Poincare4DModern.Core.OAI_A8_SelfPlumbedGlue4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! An actual clean insertion chart in a selected separated Stage-2
generic family. All prescribed open/core obstacles, other generic
cores, and the original outer collar core are avoided. The source
has no coincident self-preimage. This is the room for a subsequent
balanced kink, not itself a puncture production theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
  (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)

include hFull

local notation "I" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
local notation "Gen" => Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)

/-- On each actual parallel branch there is a positive-dimensional regular
insertion neighborhood wholly within its current framing and avoiding every
real core/open obstacle, all other parallel cores, and the old outer collar.
No additional cap-separation or chart hypothesis is required. -/
theorem cdxUltra25_actual_parallel_kink_room (x : I) :
    ∃ (G : Gen) (u : ClosedD2) (U : Set Euc4),
      ‖(u : Euc2)‖ < 1/2 ∧ IsOpen U ∧ euc2ProdToEuc4 (u.1,0) ∈ U ∧
      (∀ v : ClosedD2, v ≠ u → (G.C x).disc.core v ≠ (G.C x).disc.core u) ∧
      InjOn (G.C x).disc.extMap U ∧
      (∀ z ∈ U, Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((G.C x).disc.extMap z) ∘ (G.C x).disc.extMap) z)) ∧
      (G.C x).disc.extMap '' U ⊆ Set.range (G.C x).disc.framing ∧
      Disjoint ((G.C x).disc.extMap '' U)
        (((s2bZopen Qv S1 ∪ s2bZcore sep x) ∪
          (⋃ y : {y : I // y ≠ x}, Set.range (G.C y.1).disc.core)) ∪
          (G.C x).disc.core '' {v : ClosedD2 | G.r_col x ≤ ‖(v : Euc2)‖}) := by
  classical
  obtain ⟨G,⟨Sel₀⟩⟩ := s2b_step1_generic_and_selection Qv hLift hFull outCaps S1 sep
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let D := G.C x
  let SelfBad : Set Euc2 := (fun p : ClosedD2 × ClosedD2 => p.1.1) ''
    {p | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}
  let CrossBad : Set Euc2 := Subtype.val ''
    {u : ClosedD2 | ∃ y : I, y ≠ x ∧ D.disc.core u ∈ Set.range (G.C y).disc.core}
  have hSelfFin : SelfBad.Finite := (G.self_fin x).image _
  have hCrossFin : CrossBad.Finite := (cdxUltra25B_otherCoreParameters_finite (G := G) x).image _
  have hInf : (ball (0 : Euc2) (1/2)).Infinite := by
    apply ((Set.Ioo_infinite (show (0 : ℝ) < 1/2 by norm_num)).image
      (f := fun t : ℝ => WithLp.toLp 2 ![t,0])
      (fun a _ b _ h => by simpa using congrArg (fun z : Euc2 => z 0) h)).mono
    rintro _ ⟨t,ht,rfl⟩
    rw [mem_ball_zero_iff]
    have hsq : ‖WithLp.toLp 2 ![t,(0:ℝ)]‖ ^ 2 = t ^ 2 := by rw [euc2_norm_sq_expand]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![t,(0:ℝ)]),ht.1,ht.2]
  obtain ⟨u₀,huHalf,huBad⟩ := (hInf.sdiff (hSelfFin.union hCrossFin)).nonempty
  have huNorm : ‖u₀‖ < 1/2 := mem_ball_zero_iff.mp huHalf
  have huOpen : u₀ ∈ OpenD2 := mem_ball_zero_iff.mpr (huNorm.trans (by norm_num))
  let u : ClosedD2 := ⟨u₀, ball_subset_closedBall huOpen⟩
  have hNoSelf (v : ClosedD2) (hv : v.1 ≠ u₀) : D.disc.core v ≠ D.disc.core u := by
    intro h
    exact huBad (Or.inl ⟨(u,v),⟨fun hm => hv (congrArg Subtype.val hm.symm),h.symm⟩,rfl⟩)
  let Other := ⋃ y : {y : I // y ≠ x}, Set.range (G.C y.1).disc.core
  let Outer := D.disc.core '' {v : ClosedD2 | G.r_col x ≤ ‖(v : Euc2)‖}
  let Z := ((s2bZopen Qv S1 ∪ s2bZcore sep x) ∪ Other) ∪ Outer
  have hOpenCl : IsClosed (s2bZopen Qv S1) :=
    (((s2b_stage1_thickening_lf S1).isClosed_iUnion fun l =>
      (S1.T l).stage.toThickened.isCompact_thickening.isClosed).union
      (v0Stage4Obs_isClosed Qv hLift)).union (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hCoreCl : IsClosed (s2bZcore sep x) :=
    (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 x.1).union (s2b_isClosed_iUnion_MA1_exactDualCore sep)
  have hOtherCl : IsClosed Other :=
    ((G.lf.subset fun i => (G.C i).disc.range_core_subset).comp_injective Subtype.val_injective).isClosed_iUnion
      fun y => (isCompact_range (G.C y.1).disc.core.continuous).isClosed
  have hOuterCl : IsClosed Outer :=
    ((isClosed_le continuous_const continuous_subtype_val.norm).isCompact.image D.disc.core.continuous).isClosed
  have hZCl : IsClosed Z := ((hOpenCl.union hCoreCl).union hOtherCl).union hOuterCl
  have huAvoid : D.disc.core u ∉ Z := by
    rintro (((ho | hc) | ht) | hb)
    · exact G.open_disj x u huOpen ho
    · exact disjoint_left.mp (G.core_disj x) ⟨u,rfl⟩ hc
    · obtain ⟨y,hy⟩ := mem_iUnion.mp ht
      exact huBad (Or.inr ⟨u,⟨y.1,y.2,hy⟩,rfl⟩)
    · obtain ⟨v,hv,heq⟩ := hb
      by_cases hvu : v.1 = u₀
      · change G.r_col x ≤ ‖v.1‖ at hv
        rw [hvu] at hv
        linarith [(G.hr_col x).1]
      · exact hNoSelf v hvu heq
  let z₀ := euc2ProdToEuc4 (u.1,0)
  let p₀ : StandardHandle := (u,⟨0,mem_closedBall_self zero_le_one⟩)
  have hext : D.disc.extMap z₀ = D.disc.core u := D.disc.extMap_eq p₀
  have hb := D.bij_fderiv p₀
  obtain ⟨t,ht,hInj⟩ := locally_injective_of_bijective_fderiv_4D
    D.disc.contMDiff_extMap.contMDiffAt hb
  obtain ⟨V,hVo,hVsub,hVbij⟩ := D.exists_open_bij_nhds
  let Q : Set Euc4 := {z | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}
  have hQo : IsOpen Q :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hzQ : z₀ ∈ Q := by
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u.1,0))).1‖ < 1 ∧
      ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u.1,0))).2‖ < 1
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ⟨huNorm.trans (by norm_num),by simp⟩
  let U := ((ball z₀ t ∩ V) ∩ Q) ∩ D.disc.extMap ⁻¹' Zᶜ
  have hUo : IsOpen U := ((isOpen_ball.inter hVo).inter hQo).inter
    (hZCl.isOpen_compl.preimage D.disc.contMDiff_extMap.continuous)
  have hzV : z₀ ∈ V := hVsub ⟨p₀, trivial, rfl⟩
  have hzU : z₀ ∈ U := ⟨⟨⟨mem_ball_self ht,hzV⟩,hzQ⟩, by rw [mem_preimage,mem_compl_iff,hext]; exact huAvoid⟩
  refine ⟨G,u,U,huNorm,hUo,hzU,fun v hv => hNoSelf v (fun h => hv (Subtype.ext h)),
    hInj.mono (fun _ hz => hz.1.1.1),fun z hz => hVbij z hz.1.1.2,?_,?_⟩
  · rintro y ⟨z,hz,rfl⟩
    obtain ⟨h₁,h₂⟩ := hz.1.2
    let p : StandardHandle :=
      (⟨(euc4ToEuc2Prod z).1,mem_closedBall_zero_iff.mpr h₁.le⟩,
       ⟨(euc4ToEuc2Prod z).2,mem_closedBall_zero_iff.mpr h₂.le⟩)
    refine ⟨p,?_⟩
    rw [← D.disc.extMap_eq p]
    change D.disc.extMap (euc2ProdToEuc4 (euc4ToEuc2Prod z)) = D.disc.extMap z
    rw [euc2ProdToEuc4_euc4ToEuc2Prod]
  · rw [disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ hb
    exact hz.2 hb

#print axioms cdxUltra25_actual_parallel_kink_room
end Poincare4DModern.Core
