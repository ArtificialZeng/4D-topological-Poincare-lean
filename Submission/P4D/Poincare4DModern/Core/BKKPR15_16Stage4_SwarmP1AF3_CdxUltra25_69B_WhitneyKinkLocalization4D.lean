import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_67B_Stage1CentralKinkRoom4D
import Submission.P4D.Poincare4DModern.Core.OAI_A8_SelfPlumbedGlue4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Protected chart for a localized kink on an actual prepared Whitney core. The
protected set includes the whole original high-band framing, all physical
transverse carriers and puncture frames, all collars, foreign Whitney cores,
and a source-distance guard. The guard bounds the full framing support
strictly between the old band start and the new high-band cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped ContDiff Manifold Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  (Qv : P1APreparedStage3Output_v5 η P)
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

def cdxUltra25_whitneyKinkProtected (k : Qv.Q.S.κ) (b : ℝ) (u₀ : ClosedD2) (d : ℝ) : Set M :=
  (((((⋃ l : {l : Qv.Q.S.κ // l ≠ k}, Set.range (Qv.Q.S.whitney l.1).core) ∪
    (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap)) ∪
    (⋃ l : Qv.Q.S.κ, (Qv.Q.transverseSurface l).carrier)) ∪
    (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.torusPuncture l).framing)) ∪
    (Qv.Q.S.whitney k).framing '' {p : StandardHandle | b ≤ ‖(p.1 : Euc2)‖}) ∪
    (Qv.Q.S.whitney k).core '' {u : ClosedD2 | d ≤ ‖u.1-u₀.1‖}

theorem cdxUltra25_whitneyKinkProtected_closed
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (k : Qv.Q.S.κ) (b : ℝ) (u₀ : ClosedD2) (d : ℝ) :
    IsClosed (cdxUltra25_whitneyKinkProtected Qv k b u₀ d) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp
    (isCompact_closedBall (0 : Euc2) 1)
  let _ : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have hW := (Qv.Q.S.whitney_lf.subset fun l =>
    (Qv.Q.S.whitney l).range_core_subset).comp_injective
      (Subtype.val_injective (p := fun l => l ≠ k))
  have hPunc : LocallyFinite fun l : Qv.Q.S.κ => Set.range (Qv.Q.torusPuncture l).framing :=
    hFull.cornerChart_lf.subset fun l =>
      (Qv.Q.puncture_chart l).trans
        ((Qv.Q.clifford l).tubNhd_subset.trans
          ((Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le))
  unfold cdxUltra25_whitneyKinkProtected
  exact (((((hW.isClosed_iUnion fun l =>
    (isCompact_range (Qv.Q.S.whitney l.1).core.continuous).isClosed).union
    (Qv.Q.S.outerCollar_lf.isClosed_iUnion fun l =>
      (isCompact_range (Qv.Q.S.outerCollar l).isEmbedding.continuous).isClosed)).union
    (Qv.Q.transverse_lf.isClosed_iUnion fun l =>
      (Qv.Q.transverseSurface l).isCompact_carrier.isClosed)).union
    (hPunc.isClosed_iUnion fun l =>
      (isCompact_range (Qv.Q.torusPuncture l).framing.continuous).isClosed)).union
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
      (Qv.Q.S.whitney k).framing.continuous).isClosed).union
    ((isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).isCompact.image
      (Qv.Q.S.whitney k).core.continuous).isClosed

/-- An actual regular open source chart, with a strictly positive closed
4-ball of room, on the original prepared Whitney disc. No new immersed
disc is asserted here. Every point in the room avoids the foreign cores,
collars, carriers, puncture frames, original high-band framing, and the
specified far-core guard, while remaining inside the old framing. -/
theorem cdxUltra25_whitney_kink_protected_room
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (k : Qv.Q.S.κ) {a : ℝ} (ha : Qv.Q.bandStart k < a) (ha' : a < 1/2) :
    ∃ (u₀ : ClosedD2) (ρ b d : ℝ) (U : Set Euc4),
      0 < ρ ∧ a ≤ b ∧ Qv.Q.bandStart k + 2*ρ < ‖u₀.1‖ ∧
      ‖u₀.1‖ + 2*ρ < b ∧ b < 1/2 ∧ 2*ρ < d ∧
      0 < d ∧ d ≤ (‖u₀.1‖-Qv.Q.bandStart k)/4 ∧ d ≤ (b-‖u₀.1‖)/4 ∧
      u₀ ∉ Qv.Q.whitneyBad k ∧
      IsOpen U ∧ closedBall (euc2ProdToEuc4 (u₀.1,0)) (2*ρ) ⊆ U ∧
      InjOn (Qv.Q.S.whitney k).extMap U ∧
      (∀ z ∈ U, Function.Bijective (fderiv ℝ
        (chartAt Euc4 ((Qv.Q.S.whitney k).extMap z) ∘ (Qv.Q.S.whitney k).extMap) z)) ∧
      (Qv.Q.S.whitney k).extMap '' U ⊆ Set.range (Qv.Q.S.whitney k).framing ∧
      Disjoint ((Qv.Q.S.whitney k).extMap '' U)
        (cdxUltra25_whitneyKinkProtected Qv k b u₀ d) := by
  classical
  obtain ⟨u₀,huBand,huHalf,huBad,huC,huCol,huP⟩ := cdxUltra25_exists_central_kink_room Qv k
  let b := (max a ‖u₀.1‖ + 1/2)/2
  have ha_b : a ≤ b := by
    dsimp [b]
    linarith [le_max_left a ‖u₀.1‖,lt_of_le_of_lt (le_max_left a ‖u₀.1‖)
      (max_lt ha' huHalf)]
  have hu_b : ‖u₀.1‖ < b := by
    dsimp [b]
    linarith [le_max_right a ‖u₀.1‖,max_lt ha' huHalf]
  have hb_half : b < 1/2 := by dsimp [b]; linarith [max_lt ha' huHalf]
  let d := min ((‖u₀.1‖-Qv.Q.bandStart k)/4) ((b-‖u₀.1‖)/4)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  have hdL : d ≤ (‖u₀.1‖-Qv.Q.bandStart k)/4 := min_le_left _ _
  have hdR : d ≤ (b-‖u₀.1‖)/4 := min_le_right _ _
  let Z := cdxUltra25_whitneyKinkProtected Qv k b u₀ d
  have hZ : IsClosed Z := cdxUltra25_whitneyKinkProtected_closed Qv hFull k b u₀ d
  have hUavo : (Qv.Q.S.whitney k).core u₀ ∉ Z := by
    unfold Z cdxUltra25_whitneyKinkProtected
    rintro (((((hw|hc)|ht)|hp)|hf)|hg)
    · obtain ⟨l,hl⟩ := mem_iUnion.mp hw
      obtain ⟨v,he⟩ := hl
      exact huBad ⟨l.1,v,fun h => l.2 (congrArg Prod.fst h).symm,he.symm⟩
    · obtain ⟨l,hl⟩ := mem_iUnion.mp hc
      exact huCol l hl
    · obtain ⟨l,hl⟩ := mem_iUnion.mp ht
      exact huC l hl
    · obtain ⟨l,hl⟩ := mem_iUnion.mp hp
      exact huP l hl
    · obtain ⟨p,hp,hEq⟩ := hf
      change b ≤ ‖(p.1 : Euc2)‖ at hp
      by_cases hn : (p.2 : Euc2) = 0
      · have hz : p.2 = ⟨0,mem_closedBall_self zero_le_one⟩ := Subtype.ext hn
        have heq : (Qv.Q.S.whitney k).core p.1 = (Qv.Q.S.whitney k).core u₀ := by
          change (Qv.Q.S.whitney k).framing (p.1,⟨0,mem_closedBall_self zero_le_one⟩) = _
          rw [← hz]
          exact hEq
        exact huBad ⟨k,p.1,fun h => by
          have h1 : u₀ = p.1 := congrArg Prod.snd h
          rw [← h1] at hp
          exact (not_le_of_gt hu_b) hp,heq.symm⟩
      · let q : StandardHandle := (u₀,⟨0,mem_closedBall_self zero_le_one⟩)
        have hpq := Qv.Q.band_regular_injective k p q
          (Or.inr ((ha.le.trans ha_b).trans hp)) (Or.inl rfl) (Or.inl hn) hEq
        exact hn (by rw [hpq])
    · obtain ⟨u,hu,he⟩ := hg
      by_cases hu' : u = u₀
      · subst u
        simp at hu
        linarith
      · exact huBad ⟨k,u,fun h => hu' (congrArg Prod.snd h).symm,he.symm⟩
  let W := Qv.Q.S.whitney k
  let z₀ := euc2ProdToEuc4 (u₀.1,0)
  let p₀ : StandardHandle := (u₀,⟨0,mem_closedBall_self zero_le_one⟩)
  have hext : W.extMap z₀ = W.core u₀ := W.extMap_eq p₀
  have hb := Qv.Q.S.whitney_bij_fderiv k p₀
  obtain ⟨t,ht,hInj⟩ := locally_injective_of_bijective_fderiv_4D
    W.contMDiff_extMap.contMDiffAt hb
  obtain ⟨V,hVo,hzV,_,hVbij⟩ := SwarmV5.exists_open_bij_fderiv_mfld
    (U := Set.univ) isOpen_univ W.contMDiff_extMap.contMDiffOn (mem_univ z₀) hb
  let Q : Set Euc4 := {z | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}
  have hQo : IsOpen Q :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hzQ : z₀ ∈ Q := by
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u₀.1,0))).1‖ < 1 ∧
      ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u₀.1,0))).2‖ < 1
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ⟨huHalf.trans (by norm_num),by simp⟩
  let U := ((ball z₀ t ∩ V) ∩ Q) ∩ W.extMap ⁻¹' Zᶜ
  have hUo : IsOpen U := ((isOpen_ball.inter hVo).inter hQo).inter
    (hZ.isOpen_compl.preimage W.contMDiff_extMap.continuous)
  have hzU : z₀ ∈ U := ⟨⟨⟨mem_ball_self ht,hzV⟩,hzQ⟩,
    by rw [mem_preimage,mem_compl_iff,hext]; exact hUavo⟩
  obtain ⟨s,hs,hball⟩ := Metric.isOpen_iff.mp hUo z₀ hzU
  let ρ := min (s/4) (d/4)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρs : ρ ≤ s/4 := min_le_left _ _
  have hρd : ρ ≤ d/4 := min_le_right _ _
  refine ⟨u₀,ρ,b,d,U,hρ,ha_b,by linarith,by linarith,hb_half,by linarith,
    hd,hdL,hdR,huBad,hUo,?_,hInj.mono (fun _ hz => hz.1.1.1),fun z hz => hVbij z hz.1.1.2,?_,?_⟩
  · intro z hz
    exact hball (mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hz) (by linarith)))
  · rintro y ⟨z,hz,rfl⟩
    obtain ⟨h₁,h₂⟩ := hz.1.2
    let p : StandardHandle :=
      (⟨(euc4ToEuc2Prod z).1,mem_closedBall_zero_iff.mpr h₁.le⟩,
       ⟨(euc4ToEuc2Prod z).2,mem_closedBall_zero_iff.mpr h₂.le⟩)
    refine ⟨p,?_⟩
    rw [← W.extMap_eq p]
    change W.extMap (euc2ProdToEuc4 (euc4ToEuc2Prod z)) = W.extMap z
    rw [euc2ProdToEuc4_euc4ToEuc2Prod]
  · rw [disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ hb'
    exact hz.2 hb'

#print axioms cdxUltra25_whitneyKinkProtected_closed
#print axioms cdxUltra25_whitney_kink_protected_room
end Poincare4DModern.Core
