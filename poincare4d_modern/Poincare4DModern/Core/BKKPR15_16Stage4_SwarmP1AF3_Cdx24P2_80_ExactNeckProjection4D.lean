import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_26_SelectiveBaseThinning4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06B_CliffRadPushAndPass1_4D

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical
section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

lemma cdx24P2_exactNeckAndSlab_disj_collar
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (m k : Qv.Q.S.κ) :
    Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
  rw [Set.disjoint_left]
  rintro y hyCol (hNeck | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
  · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear m k)
      (sub24_exactNeck_subset_carrier Qv hLift m hNeck) hyCol
  · let M_B := Qv.capSmooth m (extra05_capBIdx Qv m)
    have hcol : ∀ q : StandardHandle, (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖ →
        M_B.disc.framing q = (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing q) :=
      fun q hq => by dsimp only [M_B]; rw [Qv.capSmooth_eq]; exact Qv.capB_matches_model_collar m q hq
    have hdisj := SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv m M_B hcol
    exact Set.disjoint_left.mp hdisj ⟨p, hp.1, hcol p hp.1⟩ (Or.inl (Set.mem_iUnion.mpr ⟨k, hyCol⟩))


lemma cdx24P2_q_mem_narrowShell
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ) :
    Qv.Q.q l ∈ sub24NarrowClosedShellUnion Qv := by
  obtain ⟨_,_,hq,_⟩ := Qv.Q.body_transverse l
  rw [hq]
  refine Set.mem_iUnion.mpr ⟨l,DiffTop.cliffordParam 1 (0,0),?_,rfl⟩
  have hF : ‖euc4FstCLM (DiffTop.cliffordParam 1 (0,0))‖ = 1 := by
    have hs : ‖euc4FstCLM (DiffTop.cliffordParam 1 (0,0))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4FstCLM, euc4ToEuc2Prod, DiffTop.cliffordParam]
    nlinarith [norm_nonneg (euc4FstCLM (DiffTop.cliffordParam 1 (0,0)))]
  have hS : ‖euc4SndCLM (DiffTop.cliffordParam 1 (0,0))‖ = 1 := by
    have hs : ‖euc4SndCLM (DiffTop.cliffordParam 1 (0,0))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4SndCLM, euc4ToEuc2Prod, DiffTop.cliffordParam]
    nlinarith [norm_nonneg (euc4SndCLM (DiffTop.cliffordParam 1 (0,0)))]
  exact ⟨⟨by simp [cliffRhoSq,hF,hS,sq_nonneg],by rw [hF,hS],by rw [hF]; norm_num⟩,
    by rw [hF,hS]; norm_num⟩

/-- The full canonical exact-neck/slab union introduces no new core
contact outside the narrow-shell contact: its only possible own-core
contact is q, which is already in the narrow shell. Select thinning
for both closed obstacles simultaneously. -/
theorem cdx24P2_exists_narrow_exact_thinning
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (k : Qv.Q.S.κ) (U : Set (Euc 2)) (hU : IsOpen U)
    (hContact : ∀ x : ClosedD2, (Qv.Q.S.whitney k).core x ∈ sub24NarrowClosedShellUnion Qv → x.1 ∈ U) :
    ∃ (a_min ρ_cap : ℝ), a_min < 1/2 ∧ 0 < ρ_cap ∧
      ∀ (a ρ : ℝ), a_min ≤ a → a < 1/2 → 0 < ρ → ρ ≤ ρ_cap → ρ ≤ 1 →
        Disjoint
          (((Qv.Q.S.whitney k).extMap ∘ preparedThinMap ρ a) ''
            (handleToEuc4 '' {p : StandardHandle | (p.1 : Euc 2) ∉ U}))
          (sub24NarrowClosedShellUnion Qv ∪ ⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
  let G := sub24NarrowClosedShellUnion Qv
  let N := ⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m
  obtain ⟨hN,hCore⟩ := SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift
  have hG := sub24_narrowClosedShellUnion_isClosed Qv hFull.cornerChart_lf
  have hCoreClear : Disjoint ((Qv.Q.S.whitney k).core '' (Subtype.val ⁻¹' Uᶜ)) (G ∪ N) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ (hg|hn)
    · exact hx (hContact x hg)
    · by_cases he : (Qv.Q.S.whitney k).core x = Qv.Q.q k
      · exact hx (hContact x (he.symm ▸ cdx24P2_q_mem_narrowShell Qv k))
      · exact hCore k x he hn
  have hColG : Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) G :=
    ((disjoint_iUnion_right.mpr fun l => (Qv.swarm_closed_torus_carrier_collar_clear l k).symm) :
      Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) (⋃ l, Qv.swarmClosedTorusCarrier l)).mono_right
      (cdx24P2_narrowShell_sub_carrierUnion Qv hLift)
  have hColN : Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) N :=
    disjoint_iUnion_right.mpr fun m => cdx24P2_exactNeckAndSlab_disj_collar Qv hLift m k
  exact cdx24P2_exists_band_and_thin_avoids_on_closed Qv k
    (hU.isClosed_compl.preimage continuous_subtype_val) (hG.union hN) hCoreClear
    (hColG.union_right hColN)

end
#print axioms cdx24P2_exactNeckAndSlab_disj_collar
#print axioms cdx24P2_q_mem_narrowShell
#print axioms cdx24P2_exists_narrow_exact_thinning
end Poincare4DModern.Core
