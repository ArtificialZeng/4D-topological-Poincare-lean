import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_62D_LiteralDonorRimCollar4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_52C_LowSweepRimHomotopy4D

/-! The full low sweep also links the actual B-side parallel initial
caps of Stage 1, not just the original round-one B cap. The precise
parallel attaching formula gives a homotopy of the reparametrized rim
within the full prepared B wall. Puncturing the sweep can remove these
collisions, so this is not a no-go for arbitrary punctured bodies. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

def cdxUltra25_offsetBParam (d : ℝ) (hd : |d| ≤ 1) (w : BoundaryS1) : attachingRegion :=
  ⟨(boundaryS1ToD2 w, ⟨d • (WithLp.toLp 2 ![0,1] : Euc2), mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_eq_abs,show ‖(WithLp.toLp 2 ![0,1] : Euc2)‖ = 1 by
        rw [EuclideanSpace.norm_eq]; norm_num [Fin.sum_univ_two],mul_one]
      exact hd)⟩),w.2⟩

private theorem offsetBParam_cont63 (d : ℝ) (hd : |d| ≤ 1) :
    Continuous (fun p : unitInterval × BoundaryS1 => cdxUltra25_offsetBParam (p.1.1*d)
      (by rw [abs_mul,abs_of_nonneg p.1.2.1]; exact (mul_le_of_le_one_left (abs_nonneg d) p.1.2.2).trans hd) p.2) := by
  exact ((continuous_boundaryS1ToD2.comp continuous_snd).prodMk
    (((continuous_subtype_val.comp continuous_fst).mul_const d).smul continuous_const |>.subtype_mk _)).subtype_mk _

def cdxUltra25_parallelBoundaryInv (u : ClosedD2) : ClosedD2 :=
  ⟨swarmPuncDiskDiffeo2D.toEquiv.symm u.1,mem_closedBall_zero_iff.mpr (by
    rw [← norm_swarmPuncDiskDiffeo2D,Equiv.apply_symm_apply]
    exact mem_closedBall_zero_iff.mp u.2)⟩

private theorem parallelBoundaryInv_cont63 :
    Continuous cdxUltra25_parallelBoundaryInv :=
  (swarmPuncDiskDiffeo2D.contDiff_invFun.continuous.comp continuous_subtype_val).subtype_mk _

section Actual
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r
    (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

private theorem lowSweep_clear_fullB63
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (m : Qv.Q.S.κ) (β : ℝ) :
    Disjoint (cdxUltra25_lowSweepLift (Qv.Q.cornerChart m).chart β)
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) := by
  have hAll (n : Qv.Q.S.κ) : Disjoint (cdxUltra25_lowSweepLift (Qv.Q.cornerChart m).chart β)
      ((Qv.Q.cornerChart n).chart.scaledEmbed '' cdxUltra25_lowSweepFixedEnvelope) :=
    cdxUltra25_corner_lift4_disjoint Qv hFull.cornerChart_imgBall_pairwise_disjoint m n
      ((cdxUltra25_lowSweepSet_sub_ball4 β).trans ball_subset_closedBall)
      cdxUltra25_lowSweepFixedEnvelope_sub_ball4 (cdxUltra25_lowSweep_clear_envelope β)
  exact (cdxUltra25_liftedEnvelope_clearances Qv hLift _ hAll).2.2.1 m

/-- Any filling of an actual offset central B rim, with its precise
circle parametrization, hits the full low sweep. The homotopy is
entirely in the frozen full B attaching wall. -/
theorem cdxUltra25_lowSweep_hits_offsetB_filling
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (m : Qv.Q.S.κ) (β d : ℝ) (hd : |d| ≤ 1)
    (D : C(ClosedD2,M))
    (hD : ∀ w : BoundaryS1, D (boundaryS1ToD2 w) =
      (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map
        (cdxUltra25_offsetBParam d hd w)) :
    (Set.range D ∩ cdxUltra25_lowSweepLift (Qv.Q.cornerChart m).chart β).Nonempty := by
  let C := (Qv.Q.cornerChart m).chart
  let b := preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)
  let J (p : unitInterval × BoundaryS1) := cdxUltra25_offsetBParam (p.1.1*d)
    (by rw [abs_mul,abs_of_nonneg p.1.2.1]; exact (mul_le_of_le_one_left (abs_nonneg d) p.1.2.2).trans hd) p.2
  let H : C(unitInterval × BoundaryS1,M) := ⟨b.map ∘ J,b.isEmbedding.continuous.comp (offsetBParam_cont63 d hd)⟩
  have h0 (w : BoundaryS1) : H (0,w) = cdxUltra25_Brim C (Qv.Q.cornerChart m).scale_four.le w := by
    change b.map (J (0,w)) = _
    have hJ : J (0,w) = ⟨(boundaryS1ToD2 w,⟨0,mem_closedBall_self zero_le_one⟩),w.2⟩ := by
      exact Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [J,cdxUltra25_offsetBParam])))
    rw [hJ]
    change (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map _ = _
    rw [hLift.basisB_map_eq m]
    rw [← swarmModelMeridianB.agrees_boundary]
    rfl
  have h1 (w : BoundaryS1) : H (1,w) = D (boundaryS1ToD2 w) := by
    rw [hD]
    change b.map (J (1,w)) = _
    congr 1
    exact Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [J,cdxUltra25_offsetBParam])))
  exact cdxUltra25_lowSweep_hits_B_filling_of_rim_homotopy C (Qv.Q.cornerChart m).scale_four.le β D H h0 h1
    ((lowSweep_clear_fullB63 hFull m β).symm.mono_left (Set.range_comp_subset_range J b.map))

/-- The full low sweep hits every generic parallel B cap attached to
an actual Stage-1 parallel torus at the indicated corner. Its rim is
first reparametrized by the genuine inverse disk diffeomorphism.
The hit lies in the open cap core; its boundary is in the protected
full B wall, which the sweep avoids. -/
theorem cdxUltra25_parallelB_core_hits_fullLowSweep
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (k : Qv.Q.S.κ) (i : Fin (S1.T k).stage.toThickened.genus)
    (m : Qv.Q.S.κ) (sgn : Bool) (α ρ β : ℝ)
    (hα : |α| ≤ 1/16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1/32) (hA hB)
    (hk : S1.kind k (i.cast (sep.hG_eq k)) = .parallelTorus m sgn α ρ hα hρ0 hρ hA hB) :
    let x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq :=
      ⟨k,⟨Sum.inr i,by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hk]⟩⟩
    ∃ u : ClosedD2, (u:Euc2) ∈ OpenD2 ∧
      (G.C x).disc.core u ∈ cdxUltra25_lowSweepLift (Qv.Q.cornerChart m).chart β := by
  intro x
  let d := -(8*α)
  have hd : |d| ≤ 1/2 := by dsimp [d]; rw [abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)]; linarith
  let D : C(ClosedD2,M) := ⟨(G.C x).disc.core ∘ cdxUltra25_parallelBoundaryInv,
    (G.C x).disc.core.continuous.comp parallelBoundaryInv_cont63⟩
  have hD (w : BoundaryS1) : D (boundaryS1ToD2 w) =
      (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map
        (cdxUltra25_offsetBParam d (hd.trans (by norm_num)) w) := by
    let u := cdxUltra25_parallelBoundaryInv (boundaryS1ToD2 w)
    have hu : ‖(u:Euc2)‖ = 1 := by
      change ‖swarmPuncDiskDiffeo2D.toEquiv.symm (w:Euc2)‖ = 1
      rw [← norm_swarmPuncDiskDiffeo2D,Equiv.apply_symm_apply]
      exact mem_sphere_zero_iff_norm.mp w.2
    let q : attachingRegion := ⟨(u,⟨0,mem_closedBall_self zero_le_one⟩),mem_sphere_zero_iff_norm.mpr hu⟩
    change (G.C x).disc.core u = _
    change (G.C x).disc.framing q.1 = _
    rw [(G.C x).disc.agrees_boundary q]
    change (S1.t k).torusMap (i.cast (sep.hG_eq k)) (torusBasisBMap q) = _
    rw [hB q]
    rw [((Qv.capSmooth m (extra05_capBIdx Qv m)).swarmParSubCap sgn hd hρ0 hρ).disc.agrees_boundary q]
    change (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map
      (swarmParAttachingCoord sgn hd hρ0 hρ q) = _
    congr 1
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change swarmPuncDiskDiffeo2D.toEquiv (swarmPuncDiskDiffeo2D.toEquiv.symm (w:Euc2)) = w.1
      exact Equiv.apply_symm_apply _ _
    · apply Subtype.ext
      ext l; fin_cases l <;> simp [swarmParAttachingCoord,q,cdxUltra25_offsetBParam,d]
  obtain ⟨z,⟨v,hv⟩,hz⟩ := cdxUltra25_lowSweep_hits_offsetB_filling hFull m β d (hd.trans (by norm_num)) D hD
  let u := cdxUltra25_parallelBoundaryInv v
  have he : (G.C x).disc.core u = z := hv
  refine ⟨u,?_,he.symm ▸ hz⟩
  by_contra h
  have hn : ‖(u:Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2)
    (le_of_not_gt fun h' => h (mem_ball_zero_iff.mpr h'))
  have hvn : ‖(v:Euc2)‖ = 1 := by
    have hn' := norm_swarmPuncDiskDiffeo2D (swarmPuncDiskDiffeo2D.toEquiv.symm v.1)
    rw [Equiv.apply_symm_apply] at hn'
    exact hn'.trans hn
  let w : BoundaryS1 := ⟨v.1,mem_sphere_zero_iff_norm.mpr hvn⟩
  have hw : boundaryS1ToD2 w = v := Subtype.ext rfl
  have hwall := hD w
  rw [hw,hv] at hwall
  exact Set.disjoint_left.mp (lowSweep_clear_fullB63 hFull m β) hz ⟨_,hwall.symm⟩

end Actual
#print axioms cdxUltra25_lowSweep_hits_offsetB_filling
#print axioms cdxUltra25_parallelB_core_hits_fullLowSweep
end Poincare4DModern.Core
