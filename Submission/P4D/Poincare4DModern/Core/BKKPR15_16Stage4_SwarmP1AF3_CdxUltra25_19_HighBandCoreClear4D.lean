import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_13_ExteriorFixedClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The compact exterior high-normal band avoids all generic cap cores and
their attaching regions. Its sufficiently short normal enlargement remains
clear. This does not construct a glued finger neck or its cap collars. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

def cdxUltra25_highBandTorus : Set Euc4 :=
  cdxUltra25_exposedTorus ∩ {z | (1/4 : ℝ) ≤ |torusThickInvV z 1|}

theorem cdxUltra25_highBandTorus_isCompact : IsCompact cdxUltra25_highBandTorus := by
  have hV : ContinuousOn torusThickInvV cdxUltra25_exposedTorus :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn.mono
      (inter_subset_left.trans modelPuncturedTorus4D_subset_openDom)
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hV).abs
  refine cdxUltra25_exposedTorus_isCompact.of_isClosed_subset ?_ inter_subset_left
  exact h.preimage_isClosed_of_isClosed cdxUltra25_exposedTorus_isCompact.isClosed isClosed_Ici

theorem cdxUltra25_basisA_normal_small (p : attachingRegion) :
    |torusThickInvV (torusBasisAMap p) 1| ≤ 1/8 := by
  have hθ := mem_sphere_zero_iff_norm.mp p.2
  have hφ : ‖rotAngle2D ((1/8 : ℝ)*(p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D,norm_torusAntiE0]
  have hv : ‖rotAngle2D ((1/8 : ℝ)*(p.1.2 : Euc 2) 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D,norm_torusBaseE0]
  unfold torusBasisAMap
  rw [(torusThickInv_leftInverse hθ hφ hv.le).2.2,rotAngle2D_torusBaseE0]
  have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  exact (Real.abs_sin_le_abs).trans (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/8)]; linarith)

theorem cdxUltra25_basisB_normal_small (p : attachingRegion) :
    |torusThickInvV (torusBasisBMap p) 1| ≤ 1/8 := by
  have hφ := mem_sphere_zero_iff_norm.mp p.2
  have hθ : ‖rotAngle2D ((1/8 : ℝ)*(p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D,norm_torusAntiE0]
  have hv : ‖rotAngle2D ((1/8 : ℝ)*(p.1.2 : Euc 2) 1) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D,norm_torusAntiE0]
  unfold torusBasisBMap
  rw [(torusThickInv_leftInverse hθ hφ hv.le).2.2,rotAngle2D_torusAntiE0]
  have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  change |-(Real.sin ((1/8 : ℝ)*(p.1.2 : Euc 2) 1))| ≤ 1/8
  rw [abs_neg]
  exact (Real.abs_sin_le_abs).trans (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/8)]; linarith)

private lemma cdxUltra25_highBand_proj {θ φ : BoundaryS1} {v : Euc 2} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hv : ‖v‖ ≤ 1 + 2 * ε) :
    ∃ v₀ : Euc 2, ‖v₀‖ ≤ 1 ∧ ‖v-v₀‖ ≤ 2*ε ∧
      dist (torusThickMap θ.1 φ.1 v) (torusThickMap θ.1 φ.1 v₀) ≤ ε := by
  let v₀ : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
  have hv₀ : ‖v₀‖ ≤ 1 := by
    dsimp only [v₀]; split_ifs with h1
    · exact h1
    · push Not at h1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
  have hdv : ‖v - v₀‖ ≤ 2 * ε := by
    dsimp only [v₀]; split_ifs with h1
    · rw [sub_self, norm_zero]; linarith
    · push Not at h1
      rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by module, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1.le)),
        sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]; linarith
  refine ⟨v₀, hv₀, hdv, ?_⟩
  have hsub : torusThickMap θ.1 φ.1 v - torusThickMap θ.1 φ.1 v₀ =
      euc2ProdToEuc4 (((1 / 4 : ℝ) * (v - v₀) 0) • θ.1, ((1 / 4 : ℝ) * (v - v₀) 1) • φ.1) := by
    ext i; fin_cases i <;> simp [torusThickMap, euc2ProdToEuc4] <;> ring
  rw [dist_eq_norm, hsub]
  have h0 : ‖((1 / 4 : ℝ) * (v - v₀) 0) • θ.1‖ ≤ (1 / 4 : ℝ) * ‖v - v₀‖ := by
    rw [norm_smul, norm_eq_one_of_boundaryS1 θ, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - v₀) 0) (by norm_num)
  have h1 : ‖((1 / 4 : ℝ) * (v - v₀) 1) • φ.1‖ ≤ (1 / 4 : ℝ) * ‖v - v₀‖ := by
    rw [norm_smul, norm_eq_one_of_boundaryS1 φ, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - v₀) 1) (by norm_num)
  have hsq : ‖euc2ProdToEuc4 (((1 / 4 : ℝ) * (v - v₀) 0) • θ.1, ((1 / 4 : ℝ) * (v - v₀) 1) • φ.1)‖ ^ 2 =
      ‖((1 / 4 : ℝ) * (v - v₀) 0) • θ.1‖ ^ 2 + ‖((1 / 4 : ℝ) * (v - v₀) 1) • φ.1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs]; ring
  nlinarith [norm_nonneg (euc2ProdToEuc4 (((1 / 4 : ℝ) * (v - v₀) 0) • θ.1, ((1 / 4 : ℝ) * (v - v₀) 1) • φ.1)),
    norm_nonneg (((1 / 4 : ℝ) * (v - v₀) 0) • θ.1), norm_nonneg (((1 / 4 : ℝ) * (v - v₀) 1) • φ.1),
    norm_nonneg (v - v₀)]


variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g}

theorem cdxUltra25_highBand_disj_all_seams
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) :
    Disjoint ((S1.t k).torusMap j '' cdxUltra25_highBandTorus)
      (Set.range (extra05E_sub25_parBdry x).map) := by
  rw [Set.disjoint_left]
  rintro y ⟨z,hz,rfl⟩ ⟨p,hp⟩
  have hzM := hz.1.1
  have hzV : (1/4 : ℝ) ≤ |torusThickInvV z 1| := hz.2
  have ht : (S1.t k).torusMap j z ∈ (S1.T k).stage.toThickened.thickening :=
    S1.stage1_thickening_eq k ▸ Or.inr (mem_iUnion.mpr ⟨j,z,hzM,rfl⟩)
  have hpTor := cdxUltra25_parallel_seam_subset_own_torus x ⟨p,hp⟩
  by_cases hk : x.1 = k
  · obtain ⟨k',⟨i,hi⟩⟩ := x
    dsimp only at hk
    subst k'
    rcases i with i | i
    · let j' := i.cast (hG_eq k)
      have hMap : (S1.t k).torusMap j' (torusBasisAMap p) = (S1.t k).torusMap j z := hp
      have hMem : torusBasisAMap p ∈ modelPuncturedTorus4D := s2bCollarOutPt_mem_model false p
      by_cases hj : j' = j
      · subst j
        have heq := (S1.t k).htor_inj j' hMem hzM hMap
        rw [←heq] at hzV
        exact (by norm_num : ¬ (1/4 : ℝ) ≤ 1/8) (hzV.trans (cdxUltra25_basisA_normal_small p))
      · exact Set.disjoint_left.mp ((S1.t k).htor_pw hj) ⟨_,hMem,hMap⟩ ⟨_,hzM,rfl⟩
    · let j' := i.cast (hG_eq k)
      have hMap : (S1.t k).torusMap j' (torusBasisBMap p) = (S1.t k).torusMap j z := hp
      have hMem : torusBasisBMap p ∈ modelPuncturedTorus4D := s2bCollarOutPt_mem_model true p
      by_cases hj : j' = j
      · subst j
        have heq := (S1.t k).htor_inj j' hMem hzM hMap
        rw [←heq] at hzV
        exact (by norm_num : ¬ (1/4 : ℝ) ≤ 1/8) (hzV.trans (cdxUltra25_basisB_normal_small p))
      · exact Set.disjoint_left.mp ((S1.t k).htor_pw hj) ⟨_,hMem,hMap⟩ ⟨_,hzM,rfl⟩
  · have htx : (S1.t k).torusMap j z ∈ (S1.T x.1).stage.toThickened.thickening :=
      S1.stage1_thickening_eq x.1 ▸ Or.inr (mem_iUnion.mpr ⟨(s2bParBranchTorusIdx x).2.1,hpTor⟩)
    exact Set.disjoint_left.mp (S1.stage1_pw hk) htx ht

section Generic

variable {η_cap η_pre2 η_sep : ControlRadius}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  (G : Extra05EGenericCapFamily
    (extra05E_sub25_parBdry (S1:=S1) (hG_eq:=sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))

def cdxUltra25_genericCoreSeamUnion : Set M :=
  ⋃ x, Set.range (G.C x).disc.core ∪ Set.range (extra05E_sub25_parBdry x).map

theorem cdxUltra25_genericCoreSeamUnion_closed : IsClosed (cdxUltra25_genericCoreSeamUnion G) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc 2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  have hlf : LocallyFinite (fun x => Set.range (G.C x).disc.core ∪ Set.range (extra05E_sub25_parBdry x).map) :=
    G.lf.subset fun x => union_subset (G.C x).disc.range_core_subset
      (by rintro _ ⟨q,rfl⟩; exact ⟨q.1,(G.C x).disc.agrees_boundary q⟩)
  exact hlf.isClosed_iUnion (fun x =>
    ((isCompact_range (G.C x).disc.core.continuous).union
      (isCompact_range (extra05E_sub25_parBdry x).isEmbedding.continuous)).isClosed)

theorem cdxUltra25_highBand_disj_genericCoreSeamUnion
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) :
    Disjoint ((S1.t k).torusMap j '' cdxUltra25_highBandTorus)
      (cdxUltra25_genericCoreSeamUnion G) := by
  rw [Set.disjoint_left]
  rintro y hy hU
  obtain ⟨x,hx⟩ := mem_iUnion.mp hU
  rcases hx with ⟨u,hu⟩ | hB
  · by_cases h1 : (u : Euc 2) ∈ OpenD2
    · have hT : y ∈ (S1.T k).stage.toThickened.thickening := by
        obtain ⟨z,hz,rfl⟩ := hy
        exact S1.stage1_thickening_eq k ▸ Or.inr (mem_iUnion.mpr ⟨j,z,hz.1.1,rfl⟩)
      exact G.open_disj x u h1 (hu ▸ Or.inl (Or.inl (mem_iUnion.mpr ⟨k,hT⟩)))
    · have hn : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2)
          (le_of_not_gt fun h => h1 (mem_ball_zero_iff.mpr h))
      let q : attachingRegion := ⟨(u,⟨0,mem_closedBall_self zero_le_one⟩),mem_sphere_zero_iff_norm.mpr hn⟩
      exact Set.disjoint_left.mp (cdxUltra25_highBand_disj_all_seams k j x) hy
        ⟨q,((G.C x).disc.agrees_boundary q).symm.trans hu⟩
  · exact Set.disjoint_left.mp (cdxUltra25_highBand_disj_all_seams k j x) hy hB

/-- Compact high-normal band has a genuine uniform open thickening in the
actual Stage-1 chart disjoint from every generic cap core and seam. -/
theorem cdxUltra25_highBand_uniform_core_margin
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) :
    ∃ a : ℝ, 0 < a ∧
      Metric.thickening a cdxUltra25_highBandTorus ⊆
        (S1.t k).torusOpenDom j ∩
          (S1.t k).torusMap j ⁻¹' (cdxUltra25_genericCoreSeamUnion G)ᶜ := by
  let U := (S1.t k).torusOpenDom j ∩
    (S1.t k).torusMap j ⁻¹' (cdxUltra25_genericCoreSeamUnion G)ᶜ
  have hU : IsOpen U :=
    ((S1.t k).htor_cd j).continuousOn.isOpen_inter_preimage
      ((S1.t k).htor_open j) (cdxUltra25_genericCoreSeamUnion_closed G).isOpen_compl
  have hsub : cdxUltra25_highBandTorus ⊆ U := by
    intro z hz
    exact ⟨(S1.t k).htor_dom j hz.1.1,
      fun hh => Set.disjoint_left.mp (cdxUltra25_highBand_disj_genericCoreSeamUnion G k j) ⟨z,hz,rfl⟩ hh⟩
  exact cdxUltra25_highBandTorus_isCompact.exists_thickening_subset_open hU hsub

/-- The changed region of the widened bump has strictly high normal component.
At every sufficiently small admissible radial enlargement it is uniformly
disjoint from the whole generic core/seam union, even while both torus
angles vary. -/
theorem cdxUltra25_highBand_expansion_clear
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) :
    ∃ a : ℝ, 0 < a ∧
      ∀ (θ φ : BoundaryS1) (v : Euc 2) (e : ℝ),
        0 ≤ e → e ≤ 1/64 → e < a →
        (7/16 : ℝ)^2 ≤ ‖θ.1 - torusBaseE0‖^2 + ‖φ.1 - torusBaseE0‖^2 →
        ‖v‖ ≤ 1 + 2*e → 15/32 < |v 1| →
        torusThickMap θ.1 φ.1 v ∈ (S1.t k).torusOpenDom j ∧
          (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∉ cdxUltra25_genericCoreSeamUnion G := by
  obtain ⟨a,ha,hsub⟩ := cdxUltra25_highBand_uniform_core_margin G k j
  refine ⟨a,ha,fun θ φ v e he he' hea hQ hv hHigh => ?_⟩
  obtain ⟨v₀,hv₀,hdv,hd⟩ := cdxUltra25_highBand_proj (θ:=θ) (φ:=φ) he hv
  have hcomp : |v 1 - v₀ 1| ≤ 2*e := by
    calc
      |v 1 - v₀ 1| = ‖(v-v₀) 1‖ := by rw [PiLp.sub_apply, Real.norm_eq_abs]
      _ ≤ ‖v-v₀‖ := PiLp.norm_apply_le _ _
      _ ≤ 2*e := hdv
  have hHigh' : (1/4 : ℝ) ≤ |v₀ 1| := by
    have htri : |v 1| ≤ |v 1-v₀ 1| + |v₀ 1| := by
      simpa only [sub_add_cancel] using abs_add_le (v 1-v₀ 1) (v₀ 1)
    linarith
  have hmem : torusThickMap θ.1 φ.1 v₀ ∈ cdxUltra25_highBandTorus := by
    refine ⟨cdxUltra25_thickMap_mem_exposedTorus θ φ ⟨v₀,mem_closedBall_zero_iff.mpr hv₀⟩ hQ,?_⟩
    change (1/4 : ℝ) ≤ |torusThickInvV (torusThickMap θ.1 φ.1 v₀) 1|
    rw [(torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 θ) (norm_eq_one_of_boundaryS1 φ) hv₀).2.2]
    exact hHigh'
  exact hsub (Metric.mem_thickening_iff.mpr ⟨_,hmem,hd.trans_lt hea⟩)

end Generic

#print axioms cdxUltra25_highBandTorus_isCompact
#print axioms cdxUltra25_basisA_normal_small
#print axioms cdxUltra25_basisB_normal_small
#print axioms cdxUltra25_highBand_disj_all_seams
#print axioms cdxUltra25_genericCoreSeamUnion_closed
#print axioms cdxUltra25_highBand_disj_genericCoreSeamUnion
#print axioms cdxUltra25_highBand_uniform_core_margin
#print axioms cdxUltra25_highBand_expansion_clear
end Poincare4DModern.Core
