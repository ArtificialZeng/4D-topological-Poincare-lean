import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_61C_LiteralModelFreeSweep4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_61D_FreePunctureRegularCollar4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! The literal donor can retain a positive inward annular band at its
standard puncture. The whole collar uses the canonical chord coordinates
of the closed model, and it meets the literal body exactly at the
canonical fully framed rim (radius 1/4), not just along a new free rim.
No connection to the prescribed initial cap is asserted. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private rotByUnit_contDiff from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_53A_LowSweepThickPuncture4D

def cdxUltra25_donorScore (w : BoundaryS1 × BoundaryS1) : ℝ :=
  ‖(w.1:Euc2)-torusBaseE0‖^2 + ‖(w.2:Euc2)-torusBaseE0‖^2

def cdxUltra25_donorLevel (d : ℝ) : Set Euc4 :=
  cdxUltra25_freeThickModel {w | d ≤ cdxUltra25_donorScore w}

def cdxUltra25_literalDonorCollarDom (d : ℝ) : Set Euc4 :=
  {z | d ≤ ‖(euc4ToEuc2Prod z).1‖^2 ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1/4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}

def cdxUltra25_literalDonorRimDom : Set Euc4 :=
  {z | ‖(euc4ToEuc2Prod z).1‖ = 1/4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}

private theorem donorScore_cont62 : Continuous cdxUltra25_donorScore := by
  exact (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
    (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)

theorem cdxUltra25_pinchPair_continuous (p q : BoundaryS1) (s : ℝ) (hs : 0 < s) :
    Continuous (cdxUltra25_pinchPair p q s hs) := by
  have h (a : BoundaryS1) : Continuous (fun w : BoundaryS1 => cdxUltra25_pinchTo a s w.1) := by
    apply continuous_iff_continuousAt.mpr
    intro w
    exact ((rotByUnit_contDiff _).contDiffAt.comp _ (cdxUltra25_pinchCircle_smoothAt s hs _
      (norm_eq_one_of_boundaryS1 w))).continuousAt.comp continuous_subtype_val.continuousAt
  exact (((h p).comp continuous_fst).subtype_mk _).prodMk
    (((h q).comp continuous_snd).subtype_mk _)

private theorem donorLevel_open62 (d : ℝ) :
    cdxUltra25_donorLevel d ⊆ torusThickOpenDom := by
  rintro _ ⟨⟨w,n⟩,_,rfl⟩
  exact torusThickMap_mem_openDom (norm_eq_one_of_boundaryS1 w.1)
    (norm_eq_one_of_boundaryS1 w.2) (mem_closedBall_zero_iff.mp n.2)

theorem cdxUltra25_donorLevel_literal :
    cdxUltra25_donorLevel (1/16) = modelPuncturedTorus4D := rfl

/-- The compactness margin around the literal model rim is positive.
This chooses the pinching before the collar and retains the original
full normal disk. -/
theorem cdxUltra25_pinchThick_into_freeModel_with_margin (p q : BoundaryS1) (R : ℝ) :
    ∃ s d : ℝ, 0 < s ∧ 0 < d ∧ d < 1/16 ∧
      cdxUltra25_pinchThickMap p q s '' cdxUltra25_donorLevel d ⊆
        cdxUltra25_freeThickModel (cdxUltra25_freeRetained p q R) := by
  let U := (cdxUltra25_productStereo p q '' closedBall (0:Euc2) R)ᶜ
  have hU : IsOpen U := ((isCompact_closedBall _ _).image
    (cdxUltra25_productStereo_continuous p q)).isClosed.isOpen_compl
  have hCross : (({p} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {q})) ⊆ U := by
    intro w hw hw'
    obtain ⟨x,hx,h⟩ := hw'
    rcases hw with hw | hw
    · exact (cdxUltra25_productStereo_avoids_poles p q x).1
        ((congrArg Prod.fst h).trans hw.1)
    · exact (cdxUltra25_productStereo_avoids_poles p q x).2
        ((congrArg Prod.snd h).trans hw.2)
  obtain ⟨s,hs,hsub⟩ := cdxUltra25_pinchPair_standard_into_open p q hU hCross
  let J := cdxUltra25_pinchPair p q s hs
  let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0:Euc2) 1)
  let Bad := J ⁻¹' Uᶜ
  have hBad : IsCompact Bad :=
    ((hU.isClosed_compl.preimage (cdxUltra25_pinchPair_continuous p q s hs))).isCompact
  obtain ⟨d,hd0,hd1,hKeep⟩ : ∃ d : ℝ, 0 < d ∧ d < 1/16 ∧
      ∀ w : BoundaryS1 × BoundaryS1, d ≤ cdxUltra25_donorScore w → J w ∈ U := by
    by_cases hNon : Bad.Nonempty
    · obtain ⟨w,hw,hmax⟩ := hBad.exists_isMaxOn hNon donorScore_cont62.continuousOn
      have hLt : cdxUltra25_donorScore w < 1/16 := by
        by_contra! h
        exact hw (hsub ⟨w,h,rfl⟩)
      have hw0 : 0 ≤ cdxUltra25_donorScore w := by unfold cdxUltra25_donorScore; positivity
      refine ⟨(cdxUltra25_donorScore w+1/16)/2,by linarith,by linarith,?_⟩
      intro x hx
      by_contra hx'
      have h : cdxUltra25_donorScore x ≤ cdxUltra25_donorScore w := hmax hx'
      linarith
    · refine ⟨1/32,by norm_num,by norm_num,?_⟩
      intro x _
      by_contra hx
      exact hNon ⟨x,hx⟩
  refine ⟨s,d,hs,hd0,hd1,?_⟩
  rintro _ ⟨z,⟨⟨w,n⟩,hw,rfl⟩,rfl⟩
  have hW := hKeep w hw.1
  let w' := J w
  refine ⟨(w',n),⟨⟨mem_univ _,fun h => hW (image_mono ball_subset_closedBall h)⟩,mem_univ _⟩,?_⟩
  obtain ⟨h1,h2,h3⟩ := torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 w.1)
    (norm_eq_one_of_boundaryS1 w.2) (mem_closedBall_zero_iff.mp n.2)
  unfold cdxUltra25_pinchThickMap
  rw [h1,h2,h3]
  rfl

/-- Membership in the generalized donor is exactly a radial condition
through the canonical chord chart, including normal fibres. -/
theorem cdxUltra25_chordMap_mem_donorLevel (d : ℝ) (z : Euc4)
    (hu : ‖(euc4ToEuc2Prod z).1‖ ≤ 1) (hn : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    torusChordMap z ∈ cdxUltra25_donorLevel d ↔ d ≤ ‖(euc4ToEuc2Prod z).1‖^2 := by
  let u := (euc4ToEuc2Prod z).1
  let n := (euc4ToEuc2Prod z).2
  have habs (i : Fin 2) : |u i| ≤ 2 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u i).trans hu).trans (by norm_num)
  let w : BoundaryS1 × BoundaryS1 :=
    (⟨chordS1 (u 0),mem_sphere_zero_iff_norm.mpr (norm_chordS1 (habs 0))⟩,
     ⟨chordS1 (u 1),mem_sphere_zero_iff_norm.mpr (norm_chordS1 (habs 1))⟩)
  have he : cdxUltra25_donorScore w = ‖u‖^2 := by
    unfold cdxUltra25_donorScore
    change ‖chordS1 (u 0)-torusBaseE0‖^2+‖chordS1 (u 1)-torusBaseE0‖^2=‖u‖^2
    rw [norm_sq_chordS1_sub_e0 (habs 0),norm_sq_chordS1_sub_e0 (habs 1),← euc2_norm_sq_expand]
  have hT : torusChordMap z = torusThickMap w.1.1 w.2.1 n := rfl
  constructor
  · rintro ⟨⟨a,b⟩,hab,heq⟩
    obtain ⟨h1,h2,_⟩ := torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 a.1)
      (norm_eq_one_of_boundaryS1 a.2) (mem_closedBall_zero_iff.mp b.2)
    obtain ⟨k1,k2,_⟩ := torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 w.1)
      (norm_eq_one_of_boundaryS1 w.2) hn
    change torusThickMap a.1.1 a.2.1 b.1 = torusChordMap z at heq
    rw [heq,hT,k1] at h1
    rw [heq,hT,k2] at h2
    have hwa : a = w := Prod.ext (Subtype.ext h1.symm) (Subtype.ext h2.symm)
    have : d ≤ cdxUltra25_donorScore w := hwa ▸ hab.1
    rwa [he] at this
  · intro h
    exact ⟨(w,⟨n,mem_closedBall_zero_iff.mpr hn⟩),⟨by change d ≤ cdxUltra25_donorScore w; rwa [he],mem_univ _⟩,hT.symm⟩

section Exact
variable {M : Type}

/-- Exact gluing locus on the canonical punctured torus, not a
stereographic puncture with unspecified relation to the model. -/
theorem cdxUltra25_literalDonor_exactRim {d : ℝ} (hd : d ≤ 1/16) (F : Euc4 → M)
    (hF : InjOn F (cdxUltra25_donorLevel d)) :
    let H := F ∘ torusChordMap
    let B := F '' modelPuncturedTorus4D
    InjOn H (cdxUltra25_literalDonorCollarDom d) ∧
    H '' cdxUltra25_literalDonorCollarDom d ∩ B =
      H '' cdxUltra25_literalDonorRimDom ∧
    B ∪ H '' cdxUltra25_literalDonorCollarDom d ⊆ F '' cdxUltra25_donorLevel d := by
  intro H B
  have hB : modelPuncturedTorus4D ⊆ cdxUltra25_donorLevel d :=
    image_mono (Set.prod_mono (fun a ha => hd.trans ha) subset_rfl)
  have hD (z : Euc4) (hz : z ∈ cdxUltra25_literalDonorCollarDom d) :
      torusChordMap z ∈ cdxUltra25_donorLevel d :=
    (cdxUltra25_chordMap_mem_donorLevel d z (hz.2.1.trans (by norm_num)) hz.2.2).2 hz.1
  have hDom (z : Euc4) (hz : z ∈ cdxUltra25_literalDonorCollarDom d) :
      z ∈ chordDomA3 := ⟨hz.2.1.trans_lt (by norm_num),hz.2.2.trans_lt (by norm_num)⟩
  refine ⟨?_,?_,union_subset (image_mono hB) ?_⟩
  · intro z hz w hw h
    have he := hF (hD z hz) (hD w hw) h
    rw [← chordMap_leftInverse_A3 z (hDom z hz),← chordMap_leftInverse_A3 w (hDom w hw),he]
  · ext y
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,w,hw,he⟩
      have hEq : w = torusChordMap z := hF (hB hw) (hD z hz) he
      have hm : torusChordMap z ∈ cdxUltra25_donorLevel (1/16) := hEq ▸ hw
      have h1 := (cdxUltra25_chordMap_mem_donorLevel (1/16) z
        (hz.2.1.trans (by norm_num)) hz.2.2).1 hm
      have hn : ‖(euc4ToEuc2Prod z).1‖ = 1/4 := by
        nlinarith [hz.2.1,norm_nonneg (euc4ToEuc2Prod z).1,
          mul_nonneg (sub_nonneg.mpr hz.2.1) (show 0 ≤ 1/4+‖(euc4ToEuc2Prod z).1‖ by positivity)]
      exact ⟨z,⟨hn,hz.2.2⟩,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      have hD' : z ∈ cdxUltra25_literalDonorCollarDom d := by
        refine ⟨?_,hz.1.le,hz.2⟩
        rw [hz.1]; linarith
      have hM : torusChordMap z ∈ cdxUltra25_donorLevel (1/16) :=
        (cdxUltra25_chordMap_mem_donorLevel (1/16) z
          (hz.1.le.trans (by norm_num)) hz.2).2 (by rw [hz.1]; norm_num)
      exact ⟨⟨z,hD',rfl⟩,_,hM,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,hD z hz,rfl⟩

end Exact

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

/-- One literal all-core-clear donor includes the full positive collar
of its canonical puncture. All regularity and clearance are on the
same chosen map and the three native budgets hold for the entire
extended donor, not merely its original punctured subbody. -/
theorem cdxUltra25_exists_literalDonorWithRimCollar
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (m : Qv.Q.S.κ) (α : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ v : Euc4, ‖v‖ < ε ∧ ∃ p q : BoundaryS1, ∃ s t d : ℝ,
      0 < s ∧ 0 < t ∧ t < 1/8 ∧ 0 < d ∧ d < 1/16 ∧
      let C := (Qv.Q.cornerChart m).chart
      let F := cdxUltra25_freeSweepBody C α v t ∘ cdxUltra25_pinchThickMap p q s
      let FC := cdxUltra25_freeSweepCoord C α v t ∘ cdxUltra25_pinchThickMap p q s
      let T := cdxUltra25_donorLevel d
      let E := F '' T
      let B := F '' modelPuncturedTorus4D
      let H := F ∘ torusChordMap
      InjOn F T ∧
      (∀ z ∈ T, ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F z ∧
        Bijective (fderiv ℝ FC z)) ∧
      InjOn H (cdxUltra25_literalDonorCollarDom d) ∧
      (∀ z ∈ cdxUltra25_literalDonorCollarDom d,
        ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ H z ∧
        Bijective (fderiv ℝ (FC ∘ torusChordMap) z)) ∧
      H '' cdxUltra25_literalDonorCollarDom d ∩ B = H '' cdxUltra25_literalDonorRimDom ∧
      B ∪ H '' cdxUltra25_literalDonorCollarDom d ⊆ E ∧
      E ⊆ C.imgOpenBall ∧ Disjoint E (cdxUltra25_round1OuterFrameObs sep) ∧
      (∀ n, Disjoint E (Set.range (sep.M_A1 n).disc.core)) ∧
      (∀ n, Disjoint E (Set.range (sep.M_B1 n).disc.core)) ∧
      (∀ x, Disjoint E (Set.range (G.C x).disc.core)) ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) E ∧
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) E ∧
      HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) E ∧
      (∀ n, Disjoint E ((Qv.Q.cornerChart n).chart.scaledEmbed '' cdxUltra25_lowSweepFixedEnvelope)) := by
  obtain ⟨v,hv,p,q,R,t,hR,ht,ht8,_,hI,hReg,hIn,hDisj,hA,hB,hPar,hSmall,hTight,hGuide,hFixed⟩ :=
    cdxUltra25_exists_regular_freeSweep_clear_parallelAndRound1Cores sep hFull G m α ε hε
  obtain ⟨s,d,hs,hd0,hd1,hsub⟩ := cdxUltra25_pinchThick_into_freeModel_with_margin p q R
  let C := (Qv.Q.cornerChart m).chart
  let J := cdxUltra25_pinchThickMap p q s
  let F := cdxUltra25_freeSweepBody C α v t
  let FC := cdxUltra25_freeSweepCoord C α v t
  let T := cdxUltra25_donorLevel d
  let T' := cdxUltra25_freeThickModel (cdxUltra25_freeRetained p q R)
  have hMaps : MapsTo J T T' := fun z hz => hsub ⟨z,hz,rfl⟩
  have hRegJ := cdxUltra25_pinchThick_regular p q s hs
  have hSub : (F ∘ J) '' T ⊆ F '' T' := by rw [image_comp]; exact image_mono hsub
  have hIJ : InjOn (F ∘ J) T := hI.comp (hRegJ.1.mono (donorLevel_open62 d)) hMaps
  have hFC (w : Euc4) (hw : w ∈ T') : ContDiffAt ℝ ∞ FC w := by
    have hPt : w ∈ torusThickOpenDom := by
      obtain ⟨⟨u,n⟩,_,h⟩ := hw
      rw [← h]
      exact torusThickMap_mem_openDom (norm_eq_one_of_boundaryS1 u.1)
        (norm_eq_one_of_boundaryS1 u.2) (mem_closedBall_zero_iff.mp n.2)
    unfold FC cdxUltra25_freeSweepCoord SmoothChart4D.scaledAffine
    exact (contDiffAt_const.add
      (((cdxUltra25_lowSweepBodyMap_smooth α torusBaseE0 torusBaseE0 t).contDiffAt
        (isOpen_torusThickOpenDom.mem_nhds hPt)).const_smul C.scale)).add contDiffAt_const
  have hJReg (z : Euc4) (hz : z ∈ T) :
      ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (F ∘ J) z ∧
      ContDiffAt ℝ ∞ (FC ∘ J) z ∧ Bijective (fderiv ℝ (FC ∘ J) z) := by
    obtain ⟨hJ,hJb⟩ := hRegJ.2 z (donorLevel_open62 d hz)
    obtain ⟨hF,hFb⟩ := hReg (J z) (hMaps hz)
    refine ⟨hF.comp z hJ.contMDiffAt,(hFC (J z) (hMaps hz)).comp z hJ,?_⟩
    rw [fderiv_comp z ((hFC (J z) (hMaps hz)).differentiableAt (by simp)) (hJ.differentiableAt (by simp))]
    exact hFb.comp hJb
  obtain ⟨hHI,hRim,hUnion⟩ := cdxUltra25_literalDonor_exactRim hd1.le (F ∘ J) hIJ
  refine ⟨v,hv,p,q,s,t,d,hs,ht,ht8,hd0,hd1,hIJ,
    (fun z hz => ⟨(hJReg z hz).1,(hJReg z hz).2.2⟩),hHI,?_,hRim,hUnion,
    hSub.trans hIn,hDisj.mono_left hSub,fun n => (hA n).mono_left hSub,
    fun n => (hB n).mono_left hSub,fun x => (hPar x).mono_left hSub,
    hSmall.mono hSub,hTight.mono hSub,hGuide.mono hSub,fun n => (hFixed n).mono_left hSub⟩
  intro z hz
  have hPt := (cdxUltra25_chordMap_mem_donorLevel d z
    (hz.2.1.trans (by norm_num)) hz.2.2).2 hz.1
  have hDom : z ∈ chordDomA3 := ⟨hz.2.1.trans_lt (by norm_num),hz.2.2.trans_lt (by norm_num)⟩
  have hC := chordMap_smooth_A3.contDiffAt (isOpen_chordDomA3.mem_nhds hDom)
  have hReg' := hJReg (torusChordMap z) hPt
  refine ⟨hReg'.1.comp z hC.contMDiffAt,?_⟩
  rw [fderiv_comp z (hReg'.2.1.differentiableAt (by simp)) (hC.differentiableAt (by simp))]
  exact hReg'.2.2.comp (chordMap_bijective_fderiv_A3 z hDom)

end Actual
#print axioms cdxUltra25_pinchPair_continuous
#print axioms cdxUltra25_donorLevel_literal
#print axioms cdxUltra25_pinchThick_into_freeModel_with_margin
#print axioms cdxUltra25_chordMap_mem_donorLevel
#print axioms cdxUltra25_literalDonor_exactRim
#print axioms cdxUltra25_exists_literalDonorWithRimCollar
end Poincare4DModern.Core
