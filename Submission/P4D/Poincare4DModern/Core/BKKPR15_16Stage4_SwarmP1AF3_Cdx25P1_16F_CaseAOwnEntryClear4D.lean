import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16E_CaseAForeignEntryClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Separation of the longitude from the literal puncture seam, other
handles of the same branch, and its glued neck portion. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

def cdx25p1_angularSq (z : Euc4) : ℝ :=
  ‖torusThickInvTheta z - torusBaseE0‖^2 + ‖torusThickInvPhi z - torusBaseE0‖^2

lemma cdx25p1_angularSq_thick (θ φ : BoundaryS1) (v : ClosedD2) :
    cdx25p1_angularSq (torusThickMap θ.1 φ.1 v.1) =
      ‖θ.1-torusBaseE0‖^2 + ‖φ.1-torusBaseE0‖^2 := by
  obtain ⟨hθ,hφ,_⟩ := torusThickInv_leftInverse
    (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
    (mem_closedBall_zero_iff.mp v.2)
  unfold cdx25p1_angularSq
  rw [hθ,hφ]

theorem cdx25p1_basisA_angularSq_gt (q : attachingRegion) :
    (1/4 : ℝ) < cdx25p1_angularSq (torusBasisAMap q) := by
  let a := (1/8 : ℝ)*(q.1.2 : Euc 2) 0
  let θ : BoundaryS1 := ⟨q.1.1.1,q.2⟩
  let φ : BoundaryS1 := ⟨rotAngle2D a torusAntiE0,mem_sphere_zero_iff_norm.mpr
    (by rw [norm_rotAngle2D,norm_torusAntiE0])⟩
  let v : ClosedD2 := ⟨rotAngle2D ((1/8 : ℝ)*(q.1.2 : Euc 2) 1) torusBaseE0,
    mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D,norm_torusBaseE0])⟩
  change (1/4 : ℝ) < cdx25p1_angularSq (torusThickMap θ.1 φ.1 v.1)
  rw [cdx25p1_angularSq_thick]
  have ha : |a| ≤ 1/8 := by
    dsimp only [a]
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/8)]
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (q.1.2 : Euc 2) 0).trans
      (mem_closedBall_zero_iff.mp q.1.2.2)
    linarith
  have hc : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_le.mp ha).1,Real.two_le_pi],by linarith [(abs_le.mp ha).2,Real.two_le_pi]⟩
  have hφ : 1 ≤ ‖φ.1 - torusBaseE0‖^2 := by
    change (1:ℝ) ≤ ‖rotAngle2D a torusAntiE0 - torusBaseE0‖^2
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp only [PiLp.sub_apply,rotAngle2D_torusAntiE0,torusBaseE0,Matrix.cons_val_zero,
      Matrix.cons_val_one,Real.norm_eq_abs,sq_abs]
    nlinarith [Real.cos_sq_add_sin_sq a]
  nlinarith [sq_nonneg ‖θ.1-torusBaseE0‖]

def cdx25p1_nearNeck : Set Euc4 :=
  modelPuncturedTorus4D ∩ {z | cdx25p1_angularSq z ≤ 1/4}

theorem cdx25p1_nearNeck_isCompact : IsCompact cdx25p1_nearNeck := by
  have hθ : ContinuousOn torusThickInvTheta modelPuncturedTorus4D :=
    (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn.mono modelPuncturedTorus4D_subset_openDom
  have hφ : ContinuousOn torusThickInvPhi modelPuncturedTorus4D :=
    ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn.mono
      modelPuncturedTorus4D_subset_openDom
  have hF : ContinuousOn cdx25p1_angularSq modelPuncturedTorus4D :=
    ((hθ.sub continuousOn_const).norm.pow 2).add ((hφ.sub continuousOn_const).norm.pow 2)
  exact s2b_isCompact_modelPuncturedTorus4D.of_isClosed_subset
    (hF.preimage_isClosed_of_isClosed s2b_isCompact_modelPuncturedTorus4D.isClosed isClosed_Iic)
    inter_subset_left

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
  {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}

theorem cdx25p1_bA_clear_punctured_base
    (Q : Extra05ESub25PuncturedBody G x) (j : Fin Q.g) :
    Disjoint (Set.range (Q.bA j).map)
      (Q.C.disc.framing '' {p : StandardHandle | ∀ l, Q.δ l ≤ ‖(p.1 : Euc 2)-Q.u l‖}) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q,rfl⟩ ⟨p,hp,he⟩
  have htor : (Q.bA j).map q ∈ Q.torusMap j '' modelPuncturedTorus4D :=
    ⟨torusBasisAMap q,s2bCollarOutPt_mem_model false q,(Q.hbA_eq j q).symm⟩
  have hInt : (Q.bA j).map q ∈
      (Q.C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l, Q.δ l ≤ ‖(p.1 : Euc 2)-Q.u l‖})) ∩
      (Q.torusMap j '' modelPuncturedTorus4D) :=
    ⟨⟨handleToEuc4 p,⟨p,hp,rfl⟩,(Q.C.disc.extMap_eq p).trans he⟩,htor⟩
  rw [Q.hbase_inter_torus j] at hInt
  obtain ⟨_,⟨w,hw,rfl⟩,hwEq⟩ := hInt
  let z : BoundaryS1 := ⟨(Q.δ j)⁻¹ • ((w.1 : Euc 2)-Q.u j),by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Q.hδ0 j).le),
      hw,inv_mul_cancel₀ (Q.hδ0 j).ne']⟩
  have hw1 : (w.1 : Euc 2) = Q.u j + Q.δ j • z.1 := by
    dsimp only [z]; rw [smul_smul,mul_inv_cancel₀ (Q.hδ0 j).ne',one_smul,add_sub_cancel]
  let a : attachingRegion := ⟨(⟨z.1,Metric.sphere_subset_closedBall z.2⟩,w.2),z.2⟩
  have hg := Q.hseam_glue j a
  have hEq : handleToEuc4 w = euc2ProdToEuc4 (Q.u j + Q.δ j • z.1,w.2.1) := by rw [← hw1]; rfl
  rw [hEq] at hwEq
  have hT : Q.torusMap j (torusThickMap ((Q.seamParam j z).1.1.1) ((Q.seamParam j z).1.2.1) w.2.1) =
      Q.torusMap j (torusBasisAMap q) :=
    hg.symm.trans (hwEq.trans (Q.hbA_eq j q))
  have hS : torusThickMap ((Q.seamParam j z).1.1.1) ((Q.seamParam j z).1.2.1) w.2.1 ∈
      modelPuncturedTorus4D :=
    ⟨(((Q.seamParam j z).1,w.2)),⟨((Q.seamParam j z).2 : _).ge,trivial⟩,rfl⟩
  have heq := Q.htor_inj j hS (s2bCollarOutPt_mem_model false q) hT
  have hbd : cdx25p1_angularSq (torusThickMap ((Q.seamParam j z).1.1.1)
      ((Q.seamParam j z).1.2.1) w.2.1) = 1/16 := by
    rw [cdx25p1_angularSq_thick]
    exact (Q.seamParam j z).2
  rw [heq] at hbd
  exact (not_le_of_gt (cdx25p1_basisA_angularSq_gt q)) (hbd.le.trans (by norm_num))

/-- Every point of a glued torus outside the compact near-neck set lies
on the raw exterior shell, provided the glued-family exterior property
is supplied. No clearance of the raw shell against its own neck is assumed. -/
theorem cdx25p1_caseA_own_remainder
    (Q : Extra05ESub25PuncturedBody G x) (j : Fin Q.g) (Shell : Set M)
    (hOuter : ∀ z ∈ modelPuncturedTorus4D,
      ¬ (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5/16) →
      Q.torusMap j z ∈ Shell) :
    ∃ Z : Set M, IsClosed Z ∧ Disjoint (Set.range (Q.bA j).map) Z ∧
      (Extra05ESub25BodyBranch.punctured Q).bodyEnv ⊆ Shell ∪ Z := by
  let Base := Q.C.disc.framing '' {p : StandardHandle | ∀ l, Q.δ l ≤ ‖(p.1 : Euc 2)-Q.u l‖}
  let Other := ⋃ l : {l : Fin Q.g // l ≠ j}, Q.torusMap l.1 '' modelPuncturedTorus4D
  let Neck := Q.torusMap j '' cdx25p1_nearNeck
  let Z := Base ∪ Other ∪ Neck
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc 2) 1)
  have hBase : IsCompact Base := by
    apply IsCompact.image _ Q.C.disc.framing.continuous
    have hEq : {p : StandardHandle | ∀ l, Q.δ l ≤ ‖(p.1 : Euc 2)-Q.u l‖} =
        ⋂ l : Fin Q.g, {p : StandardHandle | Q.δ l ≤ ‖(p.1 : Euc 2)-Q.u l‖} := by ext p; simp
    rw [hEq]
    exact (isClosed_iInter fun l =>
      isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm).isCompact
  have hOther : IsCompact Other := isCompact_iUnion fun l =>
    s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      ((Q.htor_cd l.1).continuousOn.mono (Q.htor_dom l.1))
  have hNeck : IsCompact Neck := cdx25p1_nearNeck_isCompact.image_of_continuousOn
    ((Q.htor_cd j).continuousOn.mono (inter_subset_left.trans (Q.htor_dom j)))
  have hA : Set.range (Q.bA j).map ⊆ Q.torusMap j '' modelPuncturedTorus4D := by
    rintro _ ⟨q,rfl⟩
    exact ⟨torusBasisAMap q,s2bCollarOutPt_mem_model false q,(Q.hbA_eq j q).symm⟩
  have hN : Disjoint (Set.range (Q.bA j).map) Neck := by
    rw [Set.disjoint_left]
    rintro _ ⟨q,rfl⟩ ⟨z,⟨hz,hzA⟩,he⟩
    have heq := Q.htor_inj j hz (s2bCollarOutPt_mem_model false q) (he.trans (Q.hbA_eq j q))
    rw [heq] at hzA
    exact (not_le_of_gt (cdx25p1_basisA_angularSq_gt q)) hzA
  refine ⟨Z,(hBase.union hOther |>.union hNeck).isClosed,
    Disjoint.union_right (Disjoint.union_right (cdx25p1_bA_clear_punctured_base Q j)
      (disjoint_iUnion_right.mpr fun l => (Q.htor_pw l.2.symm).mono_left hA)) hN,?_⟩
  intro p hp
  change p ∈ Base ∪ ⋃ l, Q.torusMap l '' modelPuncturedTorus4D at hp
  rcases hp with h | h
  · exact Or.inr (Or.inl (Or.inl h))
  · obtain ⟨l,z,hz,rfl⟩ := mem_iUnion.mp h
    by_cases hl : l = j
    · subst l
      by_cases hn : z ∈ cdx25p1_nearNeck
      · exact Or.inr (Or.inr ⟨z,hn,rfl⟩)
      · refine Or.inl (hOuter z hz ?_)
        rintro ⟨hd,hsmall⟩
        apply hn
        refine ⟨hz,?_⟩
        have hs := torusChordInv_fst_norm_sq hd
        change cdx25p1_angularSq z ≤ 1/4
        unfold cdx25p1_angularSq
        rw [← hs]
        nlinarith [norm_nonneg (euc4ToEuc2Prod (torusChordInv z)).1]
    · exact Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l,hl⟩,z,hz,rfl⟩)))

/-- Full open longitude entry clearance from the literal punctured branch,
including its retained base, other handles, and the actual neck. Only
the raw exterior-shell exclusion needs to be proved using shell geometry. -/
theorem cdx25p1_caseA_entry_clear_own_body
    (Q : Extra05ESub25PuncturedBody G x) (j : Fin Q.g) (Shell : Set M)
    (hOuter : ∀ z ∈ modelPuncturedTorus4D,
      ¬ (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5/16) →
      Q.torusMap j z ∈ Shell)
    (F : Euc4 → M) (U : Set Euc4)
    (hU : IsOpen U) (hF : ContinuousOn F U) (hAtt : s2bAttachingCompact ⊆ U)
    (hBdy : ∀ q : attachingRegion, F (handleToEuc4 q.1) = (Q.bA j).map q)
    (hShell : ∀ p : StandardHandle, 29/32 ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
      F (handleToEuc4 p) ∉ Shell) :
    ∃ a : ℝ, 29/32 ≤ a ∧ a < 1 ∧ ∀ p : StandardHandle,
      a ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
      F (handleToEuc4 p) ∉ (Extra05ESub25BodyBranch.punctured Q).bodyEnv := by
  obtain ⟨Z,hZ,hZA,hBody⟩ := cdx25p1_caseA_own_remainder Q j Shell hOuter
  obtain ⟨a,ha,ha1,hA⟩ := cdx25p1_entry_near_boundary_clear_closed F U hU hF hAtt hZ
    (fun q hZ => Set.disjoint_left.mp hZA ⟨q,(hBdy q).symm⟩ hZ)
  refine ⟨a,ha,ha1,fun p hp hp1 hm => ?_⟩
  rcases hBody hm with hm | hm
  · exact hShell p (ha.trans hp) hp1 hm
  · exact hA p hp hm

#print axioms cdx25p1_angularSq_thick
#print axioms cdx25p1_basisA_angularSq_gt
#print axioms cdx25p1_nearNeck_isCompact
#print axioms cdx25p1_bA_clear_punctured_base
#print axioms cdx25p1_caseA_own_remainder
#print axioms cdx25p1_caseA_entry_clear_own_body
end Poincare4DModern.Core
