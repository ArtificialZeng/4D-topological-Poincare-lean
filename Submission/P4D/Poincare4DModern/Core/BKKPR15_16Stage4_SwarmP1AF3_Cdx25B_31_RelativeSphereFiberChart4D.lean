import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_30_GraphTransportInRoom4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Simultaneous straightening of two disjoint fibers: the old exact
neck/slab and the actual (possibly differently straightened) punctured
sphere arrival fiber. No identification of the two given charts is
assumed. The transition is relative to the boundary of the retained base. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

lemma cdx25B_normal_preserving_symm (H : SmoothEucDiffeo 4)
    (h : ∀ z : Euc4, euc4SndCLM (H.toEquiv z) = euc4SndCLM z) :
    ∀ z : Euc4, euc4SndCLM (H.toEquiv.symm z) = euc4SndCLM z := by
  intro z
  have he := h (H.toEquiv.symm z)
  rw [Equiv.apply_symm_apply] at he
  exact he.symm

lemma cdx25B_normal_preserving_apply (H : SmoothEucDiffeo 4)
    (h : ∀ z : Euc4, euc4SndCLM (H.toEquiv z) = euc4SndCLM z)
    (u v : Euc 2) :
    H.toEquiv (euc2ProdToEuc4 (u,v)) =
      euc2ProdToEuc4 (euc4FstCLM (H.toEquiv (euc2ProdToEuc4 (u,v))),v) := by
  conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod (H.toEquiv _)]
  congr 1
  apply Prod.ext
  · rfl
  · change euc4SndCLM (H.toEquiv (euc2ProdToEuc4 (u,v))) = v
    rw [h]
    exact congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (u,v))

lemma cdx25B_fixed_compl_symm (H : SmoothEucDiffeo 4) (D : Set (Euc 2))
    (h : ∀ u v : Euc 2, u ∉ D →
      H.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v)) :
    ∀ u v : Euc 2, u ∉ D →
      H.toEquiv.symm (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v) := by
  intro u v hu
  apply H.toEquiv.injective
  rw [Equiv.apply_symm_apply,h u v hu]

lemma cdx25B_fixed_compl_preserves (H : SmoothEucDiffeo 4) (D : Set (Euc 2))
    (hs : ∀ z : Euc4, euc4SndCLM (H.toEquiv z) = euc4SndCLM z)
    (h : ∀ u v : Euc 2, u ∉ D →
      H.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v))
    (u v : Euc 2) (hu : u ∈ D) :
    euc4FstCLM (H.toEquiv (euc2ProdToEuc4 (u,v))) ∈ D := by
  let w := euc4FstCLM (H.toEquiv (euc2ProdToEuc4 (u,v)))
  by_contra hn
  have he := H.toEquiv.injective
    ((cdx25B_normal_preserving_apply H hs u v).trans (h w v hn).symm)
  have hw := congrArg euc4FstCLM he
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (u,v))).1 =
    (euc4ToEuc2Prod (euc2ProdToEuc4 (w,v))).1 at hw
  rw [euc4ToEuc2Prod_euc2ProdToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4] at hw
  change u = w at hw
  have hwD : w ∈ D := by rw [← hw]; exact hu
  exact hn hwD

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

def cdx25B_strictBase (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) : Set (Euc 2) :=
  {u | ‖u‖ < 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖u-(S1.C k).u j‖}

lemma cdx25B_strictBase_open (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) : IsOpen (cdx25B_strictBase S1 k) := by
  have he : cdx25B_strictBase S1 k = ({u : Euc 2 | ‖u‖ < 1} ∩ ⋂ j : Fin (S1.C k).g,
    {u : Euc 2 | (S1.δ k).1 j < ‖u-(S1.C k).u j‖}) := by
    ext u; simp [cdx25B_strictBase]
  rw [he]
  exact (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)

set_option maxHeartbeats 1800000 in
/-- The exact old neck/slab becomes a fixed forbidden point, while the
actual sphere fiber matches pointwise on a whole normal disk. This
theorem works with an arbitrary valid V2 sphere and does not require
that its own straightening map equals the probe straightening map. -/
theorem cdx25B_relative_sphere_fiber_chart
    (own : S2BOwnBaseProbe Qv hLift)
    (hOwn : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) own.Z_own_probe)
    {Z : Set M} (k : Qv.Q.S.κ)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z k) :
    ∃ (H : SmoothEucDiffeo 4) (C : Set (Euc 2)) (b : Euc 2) (ε : ℝ),
      IsCompact C ∧ C ⊆ cdx25B_strictBase S1 k ∧
      (∀ u v : Euc 2, u ∉ C → H.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v)) ∧
      0 < ε ∧ ε ≤ Sph.ε_punc ∧ b ∈ cdx25B_strictBase S1 k ∧ b ≠ (own.x₀ k).1 ∧
      (∀ z : Euc4, euc4SndCLM (H.toEquiv z) = euc4SndCLM z) ∧
      (∀ u v : Euc 2, u ∉ cdx25B_strictBase S1 k →
        H.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v)) ∧
      (∀ u v : Euc 2, u ∈ cdx25B_strictBase S1 k → ‖v‖ ≤ 1+ε →
        (((S1.B.base k).F (S1.ρ k) ∘ H.toEquiv) (euc2ProdToEuc4 (u,v)) ∈
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ↔ u = (own.x₀ k).1)) ∧
      (∀ v : Euc 2, ‖v‖ ≤ 1+ε →
        H.toEquiv (euc2ProdToEuc4 (b,v)) =
          Sph.Φ_str.toEquiv (euc2ProdToEuc4 (Sph.x_hit.1,v))) := by
  let D := cdx25B_strictBase S1 k
  let x := (own.x₀ k).1
  obtain ⟨Φ,e,he,hemax,hΦsnd,hΦout,hΦneck⟩ := own.exists_straightened_baseChart S1 hOwn k
  have hBox : Metric.closedBall x (3 * own.δ₀ k) ⊆ D := by
    intro u hu
    have hu' : ‖u-x‖ ≤ 3*own.δ₀ k := by simpa [Metric.mem_closedBall,dist_eq_norm] using hu
    have hnorm : ‖u‖ ≤ ‖u-x‖+‖x‖ := by simpa using norm_add_le (u-x) x
    refine ⟨by linarith [own.hx₀_band k,Qv.Q.bandStart_lt_half k,own.hδ₀_pos k],fun j => ?_⟩
    have htri : ‖x-(S1.C k).u j‖ ≤ ‖x-u‖+‖u-(S1.C k).u j‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (x-u) (u-(S1.C k).u j)
    rw [norm_sub_rev x u] at htri
    linarith [own.hx₀_punc k j,((S1.δ k).2 j).2,own.hδ₀_pos k]
  have hΦfix (u v : Euc 2) (hu : u ∉ D) :
      Φ.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v) :=
    hΦout u v (fun h => hu (hBox (Metric.ball_subset_closedBall h.1)))
  have hSphfix (u v : Euc 2) (hu : u ∉ D) :
      Sph.Φ_str.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v) :=
    Sph.hΦ_fix_out u v (fun h => hu (Sph.hBox_ret u (Metric.ball_subset_closedBall h)))
  let g (v : Euc 2) := euc4FstCLM
    (Φ.toEquiv.symm (Sph.Φ_str.toEquiv (euc2ProdToEuc4 (Sph.x_hit.1,v))))
  have hgcd : ContDiff ℝ ∞ g :=
    euc4FstCLM.contDiff.comp (Φ.contDiff_invFun.comp (Sph.Φ_str.contDiff_toFun.comp
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_const.prodMk contDiff_id))))
  let L := Sph.Φ_str.trans Φ.symm
  have hLsnd (z : Euc4) : euc4SndCLM (L.toEquiv z) = euc4SndCLM z := by
    change euc4SndCLM (Φ.toEquiv.symm (Sph.Φ_str.toEquiv z)) = _
    rw [cdx25B_normal_preserving_symm Φ hΦsnd,Sph.hΦ_snd]
  have hLfix (u v : Euc 2) (hu : u ∉ D) :
      L.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v) := by
    change Φ.toEquiv.symm (Sph.Φ_str.toEquiv (euc2ProdToEuc4 (u,v))) = _
    rw [hSphfix u v hu,cdx25B_fixed_compl_symm Φ D hΦfix u v hu]
  have hxhit : Sph.x_hit.1 ∈ D := ⟨Sph.hx_inner.trans (by norm_num),Sph.hx_ret⟩
  have hgD (v : Euc 2) : g v ∈ D :=
    cdx25B_fixed_compl_preserves L D hLsnd hLfix Sph.x_hit.1 v hxhit
  have hgEq (v : Euc 2) : Φ.toEquiv (euc2ProdToEuc4 (g v,v)) =
      Sph.Φ_str.toEquiv (euc2ProdToEuc4 (Sph.x_hit.1,v)) := by
    have he := cdx25B_normal_preserving_apply L hLsnd Sph.x_hit.1 v
    change Φ.toEquiv.symm (Sph.Φ_str.toEquiv (euc2ProdToEuc4 (Sph.x_hit.1,v))) =
      euc2ProdToEuc4 (g v,v) at he
    rw [← he,Equiv.apply_symm_apply]
  let d := min e Sph.ε_punc
  have hd : 0 < d := lt_min he Sph.hε_pos
  let R := 1+d/2
  let T := 1+d
  have hgneq (v : Euc 2) (hv : ‖v‖ ≤ T) : g v ≠ x := by
    intro h
    have hNorm : ‖g v‖ ≤ 1 := (hgD v).1.le
    have hn := (hΦneck (g v) v hNorm (by dsimp [T] at hv; linarith [min_le_left e Sph.ε_punc])).2 h
    change (S1.B.base k).F (S1.ρ k) (Φ.toEquiv (euc2ProdToEuc4 (g v,v))) ∈ _ at hn
    rw [hgEq v] at hn
    exact Sph.hNeck_avoid_x_hit v (by dsimp [T] at hv; linarith [min_le_right e Sph.ε_punc]) hn
  let Ω := D \ {x}
  have hΩ : IsOpen Ω := (cdx25B_strictBase_open S1 k).sdiff isClosed_singleton
  obtain ⟨J,C,hC,hCsub,hJsnd,hJfixC,hJin⟩ :=
    cdx25B_relative_graph_transport hΩ (show 0 < R by dsimp [R]; linarith)
      (show R < T by dsimp [R,T]; linarith) g hgcd
      (fun v hv => ⟨hgD v,hgneq v hv⟩)
  have hJfix (u v : Euc 2) (hu : u ∉ Ω) :
      J.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v) :=
    hJfixC u v (fun h => hu (hCsub h))
  have hJfixD (u v : Euc 2) (hu : u ∉ D) :
      J.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v) :=
    hJfix u v (fun h => hu h.1)
  let H := J.trans Φ
  let C' := C ∪ Metric.closedBall x (3*own.δ₀ k)
  have hC' : IsCompact C' := hC.union (isCompact_closedBall _ _)
  have hC'sub : C' ⊆ D := Set.union_subset (hCsub.trans Set.sdiff_subset) hBox
  refine ⟨H,C',g 0,d/2,hC',hC'sub,?_,half_pos hd,by dsimp [d]; linarith [min_le_right e Sph.ε_punc,Sph.hε_pos],
    hgD 0,hgneq 0 (by dsimp [T]; simp; linarith),fun z => ?_,fun u v hu => ?_,fun u v hu hv => ?_,fun v hv => ?_⟩
  · intro u v hu
    change Φ.toEquiv (J.toEquiv (euc2ProdToEuc4 (u,v))) = _
    rw [hJfixC u v (fun h => hu (Or.inl h))]
    exact hΦout u v (fun h => hu (Or.inr (Metric.ball_subset_closedBall h.1)))
  · change euc4SndCLM (Φ.toEquiv (J.toEquiv z)) = _
    rw [hΦsnd,hJsnd]
  · change Φ.toEquiv (J.toEquiv (euc2ProdToEuc4 (u,v))) = _
    rw [hJfixD u v hu,hΦfix u v hu]
  · let w := euc4FstCLM (J.toEquiv (euc2ProdToEuc4 (u,v)))
    have hw : w ∈ D := cdx25B_fixed_compl_preserves J D hJsnd hJfixD u v hu
    have hJ := cdx25B_normal_preserving_apply J hJsnd u v
    change (S1.B.base k).F (S1.ρ k) (Φ.toEquiv (J.toEquiv (euc2ProdToEuc4 (u,v)))) ∈ _ ↔ _
    rw [hJ]
    have heq : w = x ↔ u = x := by
      constructor
      · intro heq
        have hxfix := hJfix x v (by simp [Ω])
        have h := J.toEquiv.injective (hJ.trans (by change euc2ProdToEuc4 (w,v) = _; rw [heq,hxfix]))
        have hh := congrArg euc4FstCLM h
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u,v))).1 =
          (euc4ToEuc2Prod (euc2ProdToEuc4 (x,v))).1 at hh
        simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using hh
      · intro heq
        subst u
        dsimp only [w]
        rw [hJfix x v (by simp [Ω])]
        exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (x,v))
    exact (hΦneck w v hw.1.le (by linarith [min_le_left e Sph.ε_punc])).trans heq
  · change Φ.toEquiv (J.toEquiv (euc2ProdToEuc4 (g 0,v))) = _
    rw [hJin v hv,hgEq v]

end

#print axioms cdx25B_relative_sphere_fiber_chart
end Poincare4DModern.Core
