import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_61A_DescentHighBandReserve4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_61A_DescentFixedAmbientClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The unmoved low-normal part can be reserved too. Its projection
on the Stage-1 torus avoids both central attaching curves by the
strict positive target angle and the opposite angular hemisphere.
The uniform positive radius budget is chosen before the shell
parameters, avoiding a circular choice of the retained base bodies. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Projection of the low-angle radial descent to the unit normal
disk. It excludes the two central attaching core circles. -/
def cdxUltra25_lowDescentFoot (thetaMin : ℝ) : Set Euc4 :=
  modelPuncturedTorus4D ∩
    {z | (torusThickInvTheta z) 1 ≤ -Real.sin thetaMin ∧
      0 ≤ (torusThickInvPhi z) 0}

theorem cdxUltra25_lowDescentFoot_compact (thetaMin : ℝ) :
    IsCompact (cdxUltra25_lowDescentFoot thetaMin) := by
  have hθ : ContinuousOn torusThickInvTheta modelPuncturedTorus4D :=
    (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn.mono modelPuncturedTorus4D_subset_openDom
  have hφ : ContinuousOn torusThickInvPhi modelPuncturedTorus4D :=
    ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn.mono modelPuncturedTorus4D_subset_openDom
  have hθ1 := ((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.comp_continuousOn hθ)
  have hφ0 := ((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).continuous.comp_continuousOn hφ)
  have hcl₁ := hθ1.preimage_isClosed_of_isClosed s2b_isCompact_modelPuncturedTorus4D.isClosed
    (isClosed_Iic (a := -Real.sin thetaMin))
  have hcl₂ := hφ0.preimage_isClosed_of_isClosed s2b_isCompact_modelPuncturedTorus4D.isClosed
    (isClosed_Ici (a := (0:ℝ)))
  refine s2b_isCompact_modelPuncturedTorus4D.of_isClosed_subset ?_ (by exact fun _ h => h.1)
  have heq : cdxUltra25_lowDescentFoot thetaMin =
      (modelPuncturedTorus4D ∩ (fun z => (torusThickInvTheta z) 1) ⁻¹' Iic (-Real.sin thetaMin)) ∩
      (modelPuncturedTorus4D ∩ (fun z => (torusThickInvPhi z) 0) ⁻¹' Ici 0) := by
    ext z
    constructor
    · exact fun h => ⟨⟨h.1,h.2.1⟩,⟨h.1,h.2.2⟩⟩
    · exact fun h => ⟨h.1.1,h.1.2,h.2.2⟩
  change IsClosed (cdxUltra25_lowDescentFoot thetaMin)
  rw [heq]
  exact hcl₁.inter hcl₂

private theorem cdxUltra25_lowDescentFoot_no_coreA
    (thetaMin : ℝ) (u : ClosedD2) (hu : ‖(u : Euc 2)‖ = 1) :
    torusBasisAMap ⟨(u,⟨0,mem_closedBall_self zero_le_one⟩),mem_sphere_zero_iff_norm.mpr hu⟩ ∉
      cdxUltra25_lowDescentFoot thetaMin := by
  intro hz
  let q : attachingRegion := ⟨(u,⟨0,mem_closedBall_self zero_le_one⟩),mem_sphere_zero_iff_norm.mpr hu⟩
  have h := hz.2.2
  change 0 ≤ (torusThickInvPhi (torusBasisAMap q)) 0 at h
  have heq : torusBasisAMap q = torusThickMap u.1 torusAntiE0 torusBaseE0 := by
    simp [torusBasisAMap,q,rotAngle2D_zero]
  rw [heq,(torusThickInv_leftInverse hu norm_torusAntiE0 norm_torusBaseE0.le).2.1] at h
  norm_num [torusAntiE0] at h

private theorem cdxUltra25_lowDescentFoot_no_coreB
    {thetaMin : ℝ} (hthetaMin : 0 < Real.sin thetaMin)
    (u : ClosedD2) (hu : ‖(u : Euc 2)‖ = 1) :
    torusBasisBMap ⟨(u,⟨0,mem_closedBall_self zero_le_one⟩),mem_sphere_zero_iff_norm.mpr hu⟩ ∉
      cdxUltra25_lowDescentFoot thetaMin := by
  intro hz
  let q : attachingRegion := ⟨(u,⟨0,mem_closedBall_self zero_le_one⟩),mem_sphere_zero_iff_norm.mpr hu⟩
  have h := hz.2.1
  change (torusThickInvTheta (torusBasisBMap q)) 1 ≤ -Real.sin thetaMin at h
  have heq : torusBasisBMap q = torusThickMap torusAntiE0 u.1 torusAntiE0 := by
    simp [torusBasisBMap,q,rotAngle2D_zero]
  rw [heq,(torusThickInv_leftInverse norm_torusAntiE0 hu norm_torusAntiE0.le).1] at h
  norm_num [torusAntiE0] at h
  linarith

section Actual
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))

theorem cdxUltra25_lowDescentFoot_clear_generic_cores
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) {thetaMin : ℝ}
    (hthetaMin : 0 < Real.sin thetaMin) :
    Disjoint ((S1.t k).torusMap j '' cdxUltra25_lowDescentFoot thetaMin)
      (⋃ x, Set.range (G.C x).disc.core) := by
  rw [Set.disjoint_left]
  rintro y ⟨z,hz,rfl⟩ hy
  obtain ⟨x,⟨u,hu⟩⟩ := mem_iUnion.mp hy
  have hzM := hz.1
  have ht : (S1.t k).torusMap j z ∈ (S1.T k).stage.toThickened.thickening :=
    S1.stage1_thickening_eq k ▸ Or.inr (mem_iUnion.mpr ⟨j,z,hzM,rfl⟩)
  by_cases huO : (u : Euc 2) ∈ OpenD2
  · exact G.open_disj x u huO (hu ▸ Or.inl (Or.inl (mem_iUnion.mpr ⟨k,ht⟩)))
  have hun : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2)
    (le_of_not_gt fun h => huO (mem_ball_zero_iff.mpr h))
  let q : attachingRegion := ⟨(u,⟨0,mem_closedBall_self zero_le_one⟩),mem_sphere_zero_iff_norm.mpr hun⟩
  have hBdy : (s2bParBdry x).map q = (S1.t k).torusMap j z :=
    ((G.C x).disc.agrees_boundary q).symm.trans hu
  have hpTor := cdxUltra25_parallel_seam_subset_own_torus x ⟨q,hBdy⟩
  by_cases hk : x.1 = k
  · obtain ⟨k',⟨i,hi⟩⟩ := x
    dsimp only at hk
    subst k'
    rcases i with i | i
    · let j' := i.cast (sep.hG_eq k)
      have hMap : (S1.t k).torusMap j' (torusBasisAMap q) = (S1.t k).torusMap j z := hBdy
      have hMem := s2bCollarOutPt_mem_model false q
      by_cases hj : j' = j
      · subst j
        have heq := (S1.t k).htor_inj j' hMem hzM hMap
        change torusBasisAMap q = z at heq
        have hq' : torusBasisAMap q ∈ cdxUltra25_lowDescentFoot thetaMin := by rw [heq]; exact hz
        exact cdxUltra25_lowDescentFoot_no_coreA thetaMin u hun hq'
      · exact Set.disjoint_left.mp ((S1.t k).htor_pw hj) ⟨_,hMem,hMap⟩ ⟨_,hzM,rfl⟩
    · let j' := i.cast (sep.hG_eq k)
      have hMap : (S1.t k).torusMap j' (torusBasisBMap q) = (S1.t k).torusMap j z := hBdy
      have hMem := s2bCollarOutPt_mem_model true q
      by_cases hj : j' = j
      · subst j
        have heq := (S1.t k).htor_inj j' hMem hzM hMap
        change torusBasisBMap q = z at heq
        have hq' : torusBasisBMap q ∈ cdxUltra25_lowDescentFoot thetaMin := by rw [heq]; exact hz
        exact cdxUltra25_lowDescentFoot_no_coreB hthetaMin u hun hq'
      · exact Set.disjoint_left.mp ((S1.t k).htor_pw hj) ⟨_,hMem,hMap⟩ ⟨_,hzM,rfl⟩
  · have htx : (S1.t k).torusMap j z ∈ (S1.T x.1).stage.toThickened.thickening :=
      S1.stage1_thickening_eq x.1 ▸ Or.inr (mem_iUnion.mpr ⟨(s2bParBranchTorusIdx x).2.1,hpTor⟩)
    exact Set.disjoint_left.mp (S1.stage1_pw hk) htx ht

/-- A radius ceiling for the entire low/unchanged radial band is
selected directly from the actual generic cap cores, by compactness.
It depends on the positive angular floor, not the later shell data. -/
theorem cdxUltra25_lowDescent_core_margin
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    {thetaMin : ℝ} (hthetaMin : 0 < thetaMin) (hthetaMinhi : thetaMin ≤ 1/16) :
    ∃ lim : ℝ, 0 < lim ∧
      ∀ {α ψ : ℝ} (v : Euc 2) (e : ℝ),
        thetaMin ≤ α → α ≤ 1/16 → |ψ| ≤ 1/8 →
        0 ≤ e → e < lim → ‖v‖ ≤ 1+2*e →
        (S1.t k).torusMap j
          (torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v)
          ∉ ⋃ x, Set.range (G.C x).disc.core := by
  let Z : Set M := ⋃ x, Set.range (G.C x).disc.core
  have hZ : IsClosed Z := (G.lf.subset fun x => (G.C x).disc.range_core_subset).isClosed_iUnion
    (fun x => (isCompact_range (G.C x).disc.core.continuous).isClosed)
  let U := (S1.t k).torusOpenDom j ∩ (S1.t k).torusMap j ⁻¹' Zᶜ
  have hU : IsOpen U :=
    ((S1.t k).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t k).htor_open j) hZ.isOpen_compl
  have hsin : 0 < Real.sin thetaMin := Real.sin_pos_of_pos_of_lt_pi hthetaMin (by linarith [Real.two_le_pi])
  have hFoot : cdxUltra25_lowDescentFoot thetaMin ⊆ U := fun z hz =>
    ⟨(S1.t k).htor_dom j hz.1,fun h => Set.disjoint_left.mp
      (cdxUltra25_lowDescentFoot_clear_generic_cores G k j hsin) ⟨z,hz,rfl⟩ h⟩
  obtain ⟨lim,hl,hmargin⟩ :=
    (cdxUltra25_lowDescentFoot_compact thetaMin).exists_thickening_subset_open hU hFoot
  refine ⟨lim,hl,?_⟩
  intro α ψ v e hα hαhi hψ he hel hv
  let Θ : BoundaryS1 := ⟨rotAngle2D α torusAntiE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D,norm_torusAntiE0])⟩
  let Φ : BoundaryS1 := ⟨rotAngle2D ψ torusBaseE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D,norm_torusBaseE0])⟩
  obtain ⟨v₀,hv₀,hDist⟩ := r2b_torusThickMap_dist_v_proj (θ:=Θ) (φ:=Φ) he hv
  have hAngle := cdxUltra25_taper_angle_exposed
    (show |α| ≤ 1/8 from abs_le.mpr ⟨by linarith,by linarith⟩)
    (show 0 ≤ (0:ℝ) from le_rfl) (show (0:ℝ) ≤ Real.pi/2+1/8 by linarith [Real.pi_pos])
  have hQ : (7/16 : ℝ)^2 ≤ ‖Θ.1-torusBaseE0‖^2+‖Φ.1-torusBaseE0‖^2 := by
    rw [zero_add] at hAngle
    change _ ≤ ‖rotAngle2D α torusAntiE0-torusBaseE0‖^2 + _
    linarith [sq_nonneg ‖Φ.1-torusBaseE0‖]
  have hSinLe : Real.sin thetaMin ≤ Real.sin α :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.two_le_pi],by linarith [Real.two_le_pi]⟩
      ⟨by linarith [Real.two_le_pi],by linarith [Real.two_le_pi]⟩ hα
  have hCos : 0 ≤ Real.cos ψ := (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_le.mp hψ).1,Real.two_le_pi],
      by linarith [(abs_le.mp hψ).2,Real.two_le_pi]⟩).le
  have hFoot' : torusThickMap Θ.1 Φ.1 v₀ ∈ cdxUltra25_lowDescentFoot thetaMin := by
    refine ⟨(cdxUltra25_thickMap_mem_exposedTorus Θ Φ ⟨v₀,mem_closedBall_zero_iff.mpr hv₀⟩ hQ).1,?_⟩
    have hI := torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 Θ) (norm_eq_one_of_boundaryS1 Φ) hv₀
    change (torusThickInvTheta _ ) 1 ≤ _ ∧ 0 ≤ (torusThickInvPhi _) 0
    rw [hI.1,hI.2.1]
    constructor
    · simpa [Θ,rotAngle2D_torusAntiE0] using (neg_le_neg hSinLe)
    · simpa [Φ,rotAngle2D_torusBaseE0] using hCos
  exact (hmargin (Metric.mem_thickening_iff.mpr ⟨_,hFoot',hDist.trans_lt hel⟩)).2

end Actual
#print axioms cdxUltra25_lowDescentFoot_compact
#print axioms cdxUltra25_lowDescentFoot_clear_generic_cores
#print axioms cdxUltra25_lowDescent_core_margin
end Poincare4DModern.Core
