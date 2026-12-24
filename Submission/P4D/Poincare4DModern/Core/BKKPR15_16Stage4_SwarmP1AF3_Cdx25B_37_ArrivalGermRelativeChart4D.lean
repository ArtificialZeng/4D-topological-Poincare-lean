import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_31_RelativeSphereFiberChart4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Reverse the relative graph transport: move the *old neck graph* in
the sphere's coordinates, not the sphere graph in the old coordinates.
Its compact support avoids an entire open ball about the sphere hit.
Consequently the complete sphere-arrival framing germ stays unchanged. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

set_option maxHeartbeats 1800000 in
theorem cdx25B_relative_arrival_germ_chart
    (own : S2BOwnBaseProbe Qv hLift)
    (hOwn : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) own.Z_own_probe)
    {Z : Set M} (k : Qv.Q.S.κ)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z k) :
    ∃ (H : SmoothEucDiffeo 4) (C : Set (Euc 2)) (x : Euc 2) (ε d : ℝ),
      IsCompact C ∧ C ⊆ cdx25B_strictBase S1 k ∧
      (∀ u v : Euc 2, u ∉ C → H.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v)) ∧
      0 < ε ∧ ε ≤ Sph.ε_punc ∧ 0 < d ∧
      x ∈ cdx25B_strictBase S1 k ∧ x ≠ Sph.x_hit.1 ∧
      (∀ z : Euc4, euc4SndCLM (H.toEquiv z) = euc4SndCLM z) ∧
      (∀ u v : Euc 2, u ∉ cdx25B_strictBase S1 k →
        H.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v)) ∧
      (∀ u v : Euc 2, u ∈ cdx25B_strictBase S1 k → ‖v‖ ≤ 1+ε →
        (((S1.B.base k).F (S1.ρ k) ∘ H.toEquiv) (euc2ProdToEuc4 (u,v)) ∈
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ↔ u = x)) ∧
      (∀ u v : Euc 2, u ∈ Metric.ball Sph.x_hit.1 d →
        H.toEquiv (euc2ProdToEuc4 (u,v)) =
          Sph.Φ_str.toEquiv (euc2ProdToEuc4 (u,v))) := by
  let D := cdx25B_strictBase S1 k
  let x₀ := (own.x₀ k).1
  let b := Sph.x_hit.1
  obtain ⟨Φ,e,he,hemax,hΦsnd,hΦout,hΦneck⟩ := own.exists_straightened_baseChart S1 hOwn k
  have hBox : Metric.closedBall x₀ (3 * own.δ₀ k) ⊆ D := by
    intro u hu
    have hu' : ‖u-x₀‖ ≤ 3*own.δ₀ k := by simpa [Metric.mem_closedBall,dist_eq_norm] using hu
    have hnorm : ‖u‖ ≤ ‖u-x₀‖+‖x₀‖ := by simpa using norm_add_le (u-x₀) x₀
    refine ⟨by linarith [own.hx₀_band k,Qv.Q.bandStart_lt_half k,own.hδ₀_pos k],fun j => ?_⟩
    have htri : ‖x₀-(S1.C k).u j‖ ≤ ‖x₀-u‖+‖u-(S1.C k).u j‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (x₀-u) (u-(S1.C k).u j)
    rw [norm_sub_rev x₀ u] at htri
    linarith [own.hx₀_punc k j,((S1.δ k).2 j).2,own.hδ₀_pos k]
  have hΦfix (u v : Euc 2) (hu : u ∉ D) :
      Φ.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v) :=
    hΦout u v (fun h => hu (hBox (Metric.ball_subset_closedBall h.1)))
  have hSphfix (u v : Euc 2) (hu : u ∉ D) :
      Sph.Φ_str.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v) :=
    Sph.hΦ_fix_out u v (fun h => hu (Sph.hBox_ret u (Metric.ball_subset_closedBall h)))
  let L := Φ.trans Sph.Φ_str.symm
  have hLsnd (z : Euc4) : euc4SndCLM (L.toEquiv z) = euc4SndCLM z := by
    change euc4SndCLM (Sph.Φ_str.toEquiv.symm (Φ.toEquiv z)) = _
    rw [cdx25B_normal_preserving_symm Sph.Φ_str Sph.hΦ_snd,hΦsnd]
  have hLfix (u v : Euc 2) (hu : u ∉ D) :
      L.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v) := by
    change Sph.Φ_str.toEquiv.symm (Φ.toEquiv (euc2ProdToEuc4 (u,v))) = _
    rw [hΦfix u v hu,cdx25B_fixed_compl_symm Sph.Φ_str D hSphfix u v hu]
  have hx₀ : x₀ ∈ D := hBox (mem_closedBall_self (by positivity [own.hδ₀_pos k]))
  let g (v : Euc 2) := euc4FstCLM (L.toEquiv (euc2ProdToEuc4 (x₀,v)))
  have hgcd : ContDiff ℝ ∞ g :=
    euc4FstCLM.contDiff.comp (L.contDiff_toFun.comp
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_const.prodMk contDiff_id)))
  have hgD (v : Euc 2) : g v ∈ D :=
    cdx25B_fixed_compl_preserves L D hLsnd hLfix x₀ v hx₀
  have hgEq (v : Euc 2) : Sph.Φ_str.toEquiv (euc2ProdToEuc4 (g v,v)) =
      Φ.toEquiv (euc2ProdToEuc4 (x₀,v)) := by
    have he := cdx25B_normal_preserving_apply L hLsnd x₀ v
    change Sph.Φ_str.toEquiv.symm (Φ.toEquiv (euc2ProdToEuc4 (x₀,v))) =
      euc2ProdToEuc4 (g v,v) at he
    rw [← he,Equiv.apply_symm_apply]
  let d₀ := min e Sph.ε_punc
  have hd₀ : 0 < d₀ := lt_min he Sph.hε_pos
  let R := 1+d₀/2
  let T := 1+d₀
  have hgneq (v : Euc 2) (hv : ‖v‖ ≤ T) : g v ≠ b := by
    intro h
    have hn := (hΦneck x₀ v hx₀.1.le (by dsimp [T] at hv; linarith [min_le_left e Sph.ε_punc])).2 rfl
    change (S1.B.base k).F (S1.ρ k) (Φ.toEquiv (euc2ProdToEuc4 (x₀,v))) ∈ _ at hn
    rw [← hgEq v,h] at hn
    exact Sph.hNeck_avoid_x_hit v (by dsimp [T] at hv; linarith [min_le_right e Sph.ε_punc]) hn
  let Ω := D \ {b}
  have hΩ : IsOpen Ω := (cdx25B_strictBase_open S1 k).sdiff isClosed_singleton
  obtain ⟨J,C,hC,hCsub,hJsnd,hJfix,hJin⟩ :=
    cdx25B_relative_graph_transport hΩ (show 0 < R by dsimp [R]; linarith)
      (show R < T by dsimp [R,T]; linarith) g hgcd
      (fun v hv => ⟨hgD v,hgneq v hv⟩)
  have hbC : b ∉ C := fun h => (hCsub h).2 rfl
  obtain ⟨d,hd,hdsub⟩ := Metric.isOpen_iff.mp hC.isClosed.isOpen_compl b hbC
  have hJfixD (u v : Euc 2) (hu : u ∉ D) :
      J.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v) :=
    hJfix u v (fun h => hu (hCsub h).1)
  let H := J.trans Sph.Φ_str
  let C' := C ∪ Metric.closedBall b Sph.r_str_box
  have hC' : IsCompact C' := hC.union (isCompact_closedBall _ _)
  have hC'sub : C' ⊆ D := Set.union_subset (hCsub.trans Set.sdiff_subset)
    (fun u hu => Sph.hBox_ret u hu)
  have hHfix (u v : Euc 2) (hu : u ∉ C') :
      H.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v) := by
    change Sph.Φ_str.toEquiv (J.toEquiv (euc2ProdToEuc4 (u,v))) = _
    rw [hJfix u v (fun h => hu (Or.inl h))]
    exact Sph.hΦ_fix_out u v (fun h => hu (Or.inr (Metric.ball_subset_closedBall h)))
  refine ⟨H,C',g 0,d₀/2,d,hC',hC'sub,hHfix,half_pos hd₀,
    by dsimp [d₀]; linarith [min_le_right e Sph.ε_punc,Sph.hε_pos],hd,hgD 0,
    hgneq 0 (by dsimp [T]; simp; linarith),fun z => ?_,
    fun u v hu => hHfix u v (fun h => hu (hC'sub h)),?_,?_⟩
  · change euc4SndCLM (Sph.Φ_str.toEquiv (J.toEquiv z)) = _
    rw [Sph.hΦ_snd,hJsnd]
  · intro u v hu hv
    let L' := Sph.Φ_str.trans Φ.symm
    have hL'snd (z : Euc4) : euc4SndCLM (L'.toEquiv z) = euc4SndCLM z := by
      change euc4SndCLM (Φ.toEquiv.symm (Sph.Φ_str.toEquiv z)) = _
      rw [cdx25B_normal_preserving_symm Φ hΦsnd,Sph.hΦ_snd]
    have hL'fix (u v : Euc 2) (hu : u ∉ D) :
        L'.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v) := by
      change Φ.toEquiv.symm (Sph.Φ_str.toEquiv (euc2ProdToEuc4 (u,v))) = _
      rw [hSphfix u v hu,cdx25B_fixed_compl_symm Φ D hΦfix u v hu]
    let J' := J.trans L'
    have hJ'snd (z : Euc4) : euc4SndCLM (J'.toEquiv z) = euc4SndCLM z := by
      change euc4SndCLM (L'.toEquiv (J.toEquiv z)) = _
      rw [hL'snd,hJsnd]
    have hJ'fix (u v : Euc 2) (hu : u ∉ D) :
        J'.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v) := by
      change L'.toEquiv (J.toEquiv (euc2ProdToEuc4 (u,v))) = _
      rw [hJfixD u v hu,hL'fix u v hu]
    let w := euc4FstCLM (J'.toEquiv (euc2ProdToEuc4 (u,v)))
    have hw := cdx25B_fixed_compl_preserves J' D hJ'snd hJ'fix u v hu
    have hJ' := cdx25B_normal_preserving_apply J' hJ'snd u v
    have hEq : H.toEquiv (euc2ProdToEuc4 (u,v)) =
        Φ.toEquiv (euc2ProdToEuc4 (w,v)) := by
      rw [← hJ']
      change Sph.Φ_str.toEquiv (J.toEquiv _) =
        Φ.toEquiv (Φ.toEquiv.symm (Sph.Φ_str.toEquiv (J.toEquiv _)))
      rw [Equiv.apply_symm_apply]
    have hxEq : H.toEquiv (euc2ProdToEuc4 (g 0,v)) =
        Φ.toEquiv (euc2ProdToEuc4 (x₀,v)) := by
      change Sph.Φ_str.toEquiv (J.toEquiv _) = _
      rw [hJin v hv,hgEq]
    have hsame : w = x₀ ↔ u = g 0 := by
      constructor
      · intro h
        have he : H.toEquiv (euc2ProdToEuc4 (u,v)) = H.toEquiv (euc2ProdToEuc4 (g 0,v)) := by
          rw [hEq,hxEq,h]
        have hh := congrArg euc4FstCLM (H.toEquiv.injective he)
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u,v))).1 =
          (euc4ToEuc2Prod (euc2ProdToEuc4 (g 0,v))).1 at hh
        simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using hh
      · intro h
        have hH : H.toEquiv (euc2ProdToEuc4 (u,v)) = H.toEquiv (euc2ProdToEuc4 (g 0,v)) := by rw [h]
        rw [hEq,hxEq] at hH
        have hh := congrArg euc4FstCLM (Φ.toEquiv.injective hH)
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (w,v))).1 =
          (euc4ToEuc2Prod (euc2ProdToEuc4 (x₀,v))).1 at hh
        simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using hh
    change (S1.B.base k).F (S1.ρ k) (H.toEquiv (euc2ProdToEuc4 (u,v))) ∈ _ ↔ _
    rw [hEq]
    exact (hΦneck w v (show ‖w‖ ≤ 1 from hw.1.le) (by linarith [min_le_left e Sph.ε_punc])).trans hsame
  · intro u v hu
    change Sph.Φ_str.toEquiv (J.toEquiv (euc2ProdToEuc4 (u,v))) = _
    rw [hJfix u v (hdsub hu)]

end
#print axioms cdx25B_relative_arrival_germ_chart
end Poincare4DModern.Core
