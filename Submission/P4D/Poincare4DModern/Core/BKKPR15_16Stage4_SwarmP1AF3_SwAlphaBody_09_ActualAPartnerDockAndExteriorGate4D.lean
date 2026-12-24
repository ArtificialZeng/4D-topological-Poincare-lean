/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_08_CombinedABBranchBaseCap4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwV3BGlue_05_BPartnerTwoPatchPushAndFlanks4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFPatch_01A1_LocalCapReplace4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Path Alpha `V3B` Native Exterior Gate & End-to-End A-Partner (`isB = false`) Dock Closure (`SwAlphaBody_09`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_09_ActualAPartnerDockAndExteriorGate4D`)

Compact (`≤ 26 KB`), zero-overlap completion of `#414` on compiled `.olean`s:

1. **Formalized Native Exterior Gate (`swAlphaBody09_exteriorGate_v6StepDKbB_clear`)**:
   Cleanly formalizes the `GPT-V3B-42` (`NativeExteriorGate.lean:261`) exterior normal-thinning
   gate directly in `Core`: for ANY cap `C : SmoothCap4D (s2bParBdry y)` whose 2D core agrees with
   `(G.C y).disc.core` on a closed exterior `E ∩ closedBall 0 (G.r_col y)` and whose outer collar
   `G.r_col y ≤ ‖p.1.1‖` agrees pointwise with `(G.C y).disc.framing`, produces `(C', σ)` preserving
   `C'.disc.core = C.disc.core`, `Set.range C'.disc.framing ⊆ Set.range C.disc.framing` (hence ALL
   closed obstacle clearances & open room containments automatically!), exact outer collar, AND full
   normal-fiber avoidance `∀ u ∈ E, ‖u‖ < 1 → ∀ v : ClosedD2, C'.disc.extMap (u, v) ∉ v6StepDKbB Qv`!
2. **End-to-End A-Partner (`isB = false`) Simultaneous Guided-Tube + Angular-Separated 2-Hit Finger
   + `#235` Exit Rims (`swAlphaBody09_isFinite_parA_perTorus`,
   `swAlphaBody09_actual_allAPartners_tubes_and_twoHitFingers`)**:
   Proves per-torus finiteness of ALL A-partner crossings `swAlphaBody09ParAIdx Sel`, pairs
   `SwV3BGlue_05.swV3BGlue05_simultaneous_guidedTube_dockSlides` (`SwAlphaBody_06` + `SwV3BGlue_04A`)
   with `SwAlphaBody_08.swAlphaBody08_simultaneous_parA_angularSeparated_twoHitFinger_and_exitRims`
   and automatic obstacle-free open neighborhoods `W_A p` clearing `stage3WhitneyObstacle`,
   `outerCollar`, and foreign `S1.T` thickenings!
3. **Exterior-Gate-Upgraded Mixed A+B All-Positive-Branch `P₁` Base Closure
   (`swAlphaBody09_allPosBranches_exteriorGate_into_mixedAB_P1Bases`)**:
   Eliminates `hOutside_C` completely from `SwAlphaBody_08.swAlphaBody08_allPosBranches_simultaneous_mixedAB_P1Bases`
   by discharging full-fiber exterior `v6StepDKbB Qv` clearance automatically via
   `swAlphaBody09_exteriorGate_v6StepDKbB_clear` (requiring ONLY 2D-core agreement on the closed
   exterior outside the A- and B-partner patch balls + pointwise outer collar preservation)!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Formalized Native Exterior Gate (`swAlphaBody09_exteriorGate_v6StepDKbB_clear`) -/

section NativeExteriorGate

/-- Fiberwise normal rescaling `z = (u, v) ↦ (u, ρ u • v)` on `Euc4`. -/
def swAlphaBody09Scale4 (ρ : Euc 2 → ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (euc4FstCLM z, ρ (euc4FstCLM z) • euc4SndCLM z)

private lemma swAlphaBody09_relative_thickness {Y : Type} [TopologicalSpace Y]
    (F : Euc 2 × Euc 2 → Y) (hF : Continuous F)
    {Z : Set Y} (hZ : IsClosed Z)
    {A P : Set (Euc 2)} (hA : IsCompact A) (hP : IsClosed P)
    (hcore : ∀ u ∈ A, F (u, 0) ∉ Z)
    (hkeep : ∀ u ∈ A, u ∈ P → ∀ w ∈ closedBall (0 : Euc 2) 1, F (u, w) ∉ Z) :
    ∃ σ : Euc 2 → ℝ, ContDiff ℝ ∞ σ ∧
      (∀ u, 0 < σ u ∧ σ u ≤ 1) ∧ (∀ u ∈ P, σ u = 1) ∧
      (∀ u ∈ A, ∀ w ∈ closedBall (0 : Euc 2) 1, F (u, σ u • w) ∉ Z) := by
  let B := Prod.fst '' ((A ×ˢ closedBall (0 : Euc 2) 1) ∩ F ⁻¹' Z)
  have hB : IsCompact B := ((hA.prod (isCompact_closedBall _ _)).inter_right
    (hZ.preimage hF)).image continuous_fst
  have hdisj : Disjoint P B := by
    rw [Set.disjoint_left]
    rintro u hu ⟨⟨x, w⟩, hx, rfl⟩
    exact hkeep x hx.1.1 hu w hx.1.2 hx.2
  have hinside : A ×ˢ ({0} : Set (Euc 2)) ⊆ F ⁻¹' Zᶜ := by
    rintro ⟨u, w⟩ ⟨hu, hw⟩
    obtain rfl : w = 0 := hw
    exact hcore _ hu
  obtain ⟨V, W, _, hW, hAV, hzero, hVW⟩ := generalized_tube_lemma hA isCompact_singleton
    (hZ.isOpen_compl.preimage hF) hinside
  obtain ⟨r, hr, hsmall⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds (hzero (Set.mem_singleton 0)))
  let ε := min 1 (r / 2)
  have he : 0 < ε := lt_min zero_lt_one (half_pos hr)
  have he1 : ε ≤ 1 := min_le_left _ _
  have her : ε < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  obtain ⟨t, ht, htr, htP, htB⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞))
    hP hB.isClosed hdisj
  let σ := fun u => 1 - (1 - ε) * t u
  have hσ (u : Euc 2) : 0 < σ u ∧ σ u ≤ 1 := by
    have hb := htr (Set.mem_range_self u)
    have hlo := mul_le_of_le_one_right (sub_nonneg.mpr he1) hb.2
    have hhi := mul_nonneg (sub_nonneg.mpr he1) hb.1
    dsimp [σ]; constructor <;> linarith
  refine ⟨σ, contDiff_const.sub (contDiff_const.mul ht), hσ, fun u hu => ?_, fun u hu w hw => ?_⟩
  · simp [σ, (htP u).mp hu]
  · by_cases hb : u ∈ B
    · have hεu : σ u = ε := by simp [σ, (htB u).mp hb]
      rw [hεu]
      apply hVW
      refine ⟨hAV hu, hsmall ?_⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg he.le]
      exact (mul_le_of_le_one_right he.le (mem_closedBall_zero_iff.mp hw)).trans_lt her
    · intro hhit
      apply hb
      refine ⟨(u, σ u • w), ⟨⟨hu, ?_⟩, hhit⟩, rfl⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hσ u).1.le]
      exact (mul_le_of_le_one_right (hσ u).1.le (mem_closedBall_zero_iff.mp hw)).trans (hσ u).2

private lemma swAlphaBody09_scale4_cd {ρ : Euc 2 → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (swAlphaBody09Scale4 ρ) :=
  euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
    ((hρ_cd.comp euc4FstCLM.contDiff).smul euc4SndCLM.contDiff))

private lemma swAlphaBody09_scale4_bij {ρ : Euc 2 → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ u, 0 < ρ u) (z : Euc4) :
    Function.Bijective (fderiv ℝ (swAlphaBody09Scale4 ρ) z) := by
  let invF : Euc4 → Euc4 := fun w =>
    euc2ProdToEuc4 (euc4FstCLM w, (ρ (euc4FstCLM w))⁻¹ • euc4SndCLM w)
  have hinv_cd : ContDiff ℝ ∞ invF :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
      (((hρ_cd.comp euc4FstCLM.contDiff).inv fun w => (hρ_pos _).ne').smul euc4SndCLM.contDiff))
  have hleft : ∀ x : Euc4, invF (swAlphaBody09Scale4 ρ x) = x := fun x => by
    have hfst : euc4FstCLM (swAlphaBody09Scale4 ρ x) = euc4FstCLM x := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : euc4SndCLM (swAlphaBody09Scale4 ρ x) = ρ (euc4FstCLM x) • euc4SndCLM x := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    dsimp only [invF]
    rw [hfst, hsnd, smul_smul, inv_mul_cancel₀ (hρ_pos _).ne', one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod x
  have hcomp : (fderiv ℝ invF (swAlphaBody09Scale4 ρ z)).comp
      (fderiv ℝ (swAlphaBody09Scale4 ρ) z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z (hinv_cd.differentiable (by simp) _)
      ((swAlphaBody09_scale4_cd hρ_cd).differentiable (by simp) z),
      show invF ∘ swAlphaBody09Scale4 ρ = id from funext hleft, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (swAlphaBody09Scale4 ρ) z) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [hab] at ha; exact ha.symm.trans hb
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Smooth positive fiberwise radial rescaling of a `SmoothCap4D b`, preserving core, range inclusion
`Set.range C'.disc.framing ⊆ Set.range C.disc.framing`, and pointwise framing where `ρ u = 1`. -/
theorem swAlphaBody09_rescale_marked_cap {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {ρ : Euc 2 → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_bd : ∀ u, 0 < ρ u ∧ ρ u ≤ 1)
    (hfix : ∀ u : Euc 2, ‖u‖ = 1 → ρ u = 1) :
    ∃ C' : SmoothCap4D b,
      (∀ z, C'.disc.extMap z = C.disc.extMap (swAlphaBody09Scale4 ρ z)) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      Set.range C'.disc.framing ⊆ Set.range C.disc.framing ∧
      (∀ p : StandardHandle, ρ p.1.1 = 1 → C'.disc.framing p = C.disc.framing p) := by
  let S := swAlphaBody09Scale4 ρ
  let fExt : Euc4 → M := C.disc.extMap ∘ S
  have hfExt_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ fExt :=
    C.disc.contMDiff_extMap.comp (swAlphaBody09_scale4_cd hρ_cd).contMDiff
  have hSp_handle (p : StandardHandle) :
      ∃ q : StandardHandle, q.1 = p.1 ∧ S (handleToEuc4 p) = handleToEuc4 q := by
    let q : StandardHandle :=
      (p.1, ⟨ρ p.1.1 • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ_bd p.1.1).1.le]
        nlinarith [(hρ_bd p.1.1).2, mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]⟩)
    refine ⟨q, rfl, ?_⟩
    simp [S, swAlphaBody09Scale4, handleToEuc4, q, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hbij : ∀ p : StandardHandle,
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (fExt (handleToEuc4 p)) ∘ fExt) (handleToEuc4 p)) := fun p => by
    obtain ⟨q, _, hSq⟩ := hSp_handle p
    have hD1 : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (S (handleToEuc4 p))) ∘ C.disc.extMap)
        (S (handleToEuc4 p)) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hD2 : DifferentiableAt ℝ S (handleToEuc4 p) :=
      (swAlphaBody09_scale4_cd hρ_cd).differentiable (by simp) _
    change Function.Bijective
      (fderiv ℝ ((chartAt Euc4 (C.disc.extMap (S (handleToEuc4 p))) ∘ C.disc.extMap) ∘ S) (handleToEuc4 p))
    rw [fderiv_comp (handleToEuc4 p) hD1 hD2]
    exact (hSq ▸ C.bij_fderiv q).comp (swAlphaBody09_scale4_bij hρ_cd (fun u => (hρ_bd u).1) (handleToEuc4 p))
  let C' : SmoothCap4D b :=
    { disc :=
        { framing := ⟨fun p => fExt (handleToEuc4 p),
            hfExt_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
          agrees_boundary := fun p => by
            change C.disc.extMap (S (handleToEuc4 p.1)) = b.map p
            have hS1 : S (handleToEuc4 p.1) = handleToEuc4 p.1 := by
              simp [S, swAlphaBody09Scale4, handleToEuc4, euc4FstCLM, euc4SndCLM,
                euc4ToEuc2Prod_euc2ProdToEuc4, hfix _ (mem_sphere_zero_iff_norm.mp p.2)]
            rw [hS1, C.disc.extMap_eq, C.disc.agrees_boundary]
          disjoint_K := by
            rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
            obtain ⟨q, _, hSq⟩ := hSp_handle p
            change C.disc.extMap (S (handleToEuc4 p)) ∈ K at hK
            rw [hSq, C.disc.extMap_eq] at hK
            exact Set.disjoint_left.mp C.disc.disjoint_K ⟨q, rfl⟩ hK
          locally_injective := fun p => by
            obtain ⟨V, hVp, hVinj⟩ := swFPatch_locally_inj_of_bijective_fderiv isOpen_univ
              (Set.mem_univ (handleToEuc4 p)) hfExt_cd.contMDiffOn (hbij p)
            refine ⟨handleToEuc4 ⁻¹' V, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds hVp,
              fun x hx y hy hEq => isEmbedding_handleToEuc4.injective (hVinj hx hy hEq)⟩
          extMap := fExt
          contMDiff_extMap := hfExt_cd
          extMap_eq := fun _ => rfl }
      bij_fderiv := hbij
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hb
        obtain ⟨q, hq1, hSq⟩ := hSp_handle p
        change C.disc.extMap (S (handleToEuc4 p)) ∈ Set.range b.map at hb
        rw [hSq, C.disc.extMap_eq] at hb
        exact Set.disjoint_left.mp C.open_disj_bdy
          ⟨q, by change (q.1 : Euc 2) ∈ OpenD2; rw [hq1]; exact hp, rfl⟩ hb }
  refine ⟨C', fun _ => rfl, ?_, ?_, ?_⟩
  · intro u
    change C.disc.extMap (S (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩))) = _
    have h0 : S (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      simp [S, swAlphaBody09Scale4, handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h0, C.disc.extMap_eq]; rfl
  · rintro _ ⟨p, rfl⟩
    obtain ⟨q, _, hSq⟩ := hSp_handle p
    exact ⟨q, by change C.disc.framing q = C.disc.extMap (S (handleToEuc4 p)); rw [hSq, C.disc.extMap_eq]⟩
  · intro p hp
    change C.disc.extMap (S (handleToEuc4 p)) = _
    have hp' : S (handleToEuc4 p) = handleToEuc4 p := by
      simp [S, swAlphaBody09Scale4, handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, hp]
    rw [hp', C.disc.extMap_eq]

variable [SecondCountableTopology M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

private lemma swAlphaBody09_native_outer_collar_bB
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (p : StandardHandle) (hlo : G.r_col y ≤ ‖p.1.1‖) (hlt : ‖p.1.1‖ < 1) :
    (G.C y).disc.framing p ∉ v6StepDKbB Qv := by
  have hhalf := (G.hr_col y).1.trans hlo
  rw [G.collar y p hlo]
  obtain ⟨k, ⟨j, hp⟩⟩ := y
  cases j with
  | inl j =>
    let l := S1.parTorusLabel k (j.cast (sep.hG_eq k)) hp
    let s := S1.parTorusSgn k (j.cast (sep.hG_eq k)) hp
    have hb := S1.parTorus_bounds k (j.cast (sep.hG_eq k)) hp
    obtain ⟨u, w, _, _, hu, _, he⟩ := sub25BInj_parSubCap_framing_mem (oc.toF3S2.clean.capA l) s
      (extra05E_abs_eight_le_half hb.1) hb.2.1 hb.2.2 p
    change (sep.C_parA k j hp).disc.framing p ∉ _
    rw [(sep.hCpar_collar k j hp p hhalf).1, he]
    intro hm
    obtain ⟨m, q, hq⟩ := Set.mem_iUnion.mp hm
    have hbody : (oc.toF3S2.clean.capA l).disc.framing (u, w) ∈
        (Qv.Q.transverseSurface m).body.thickening :=
      hq ▸ (Qv.Q.transverseSurface m).body.basisB_subset _ ⟨q, rfl⟩
    by_cases hl : l = m
    · subst m; exact Set.disjoint_left.mp (oc.toF3S2.clean.capA_open_disj_own_body l)
        ⟨(u, w), mem_ball_zero_iff.mpr (hu.trans_lt hlt), rfl⟩ hbody
    · exact Set.disjoint_left.mp (oc.toF3S2.clean.capA_disj_foreign_body l m hl) ⟨(u, w), rfl⟩ hbody
  | inr j =>
    let l := S1.parTorusLabel k (j.cast (sep.hG_eq k)) hp
    let s := S1.parTorusSgn k (j.cast (sep.hG_eq k)) hp
    have hb := S1.parTorus_bounds k (j.cast (sep.hG_eq k)) hp
    obtain ⟨u, w, _, _, hu, _, he⟩ := sub25BInj_parSubCap_framing_mem (oc.toF3S2.clean.capB l) s
      (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2 p
    change (sep.C_parB k j hp).disc.framing p ∉ _
    rw [(sep.hCpar_collar k j hp p hhalf).2, he]
    intro hm
    obtain ⟨m, q, hq⟩ := Set.mem_iUnion.mp hm
    have hbody : (oc.toF3S2.clean.capB l).disc.framing (u, w) ∈
        (Qv.Q.transverseSurface m).body.thickening :=
      hq ▸ (Qv.Q.transverseSurface m).body.basisB_subset _ ⟨q, rfl⟩
    by_cases hl : l = m
    · subst m; exact Set.disjoint_left.mp (oc.toF3S2.clean.capB_open_disj_own_body l)
        ⟨(u, w), mem_ball_zero_iff.mpr (hu.trans_lt hlt), rfl⟩ hbody
    · exact Set.disjoint_left.mp (oc.toF3S2.clean.capB_disj_foreign_body l m hl) ⟨(u, w), rfl⟩ hbody

private lemma swAlphaBody09_native_core_bB
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (u : ClosedD2) (hu : ‖u.1‖ < 1) : (G.C y).disc.core u ∉ v6StepDKbB Qv := by
  intro hm
  rcases Set.mem_iUnion.mp hm with ⟨l, h⟩
  exact G.open_disj y u (mem_ball_zero_iff.mpr hu)
    (Or.inl (Or.inr (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, Or.inr h⟩)))))

/-- **Native Exterior Gate with Prescribed Puncture-Rim Keep Set (`swAlphaBody09_exteriorGate_with_keep_v6StepDKbB_clear`)**:
Upgrades `NativeExteriorGate.lean:261` with an arbitrary closed keep set `K_keep : Set (Euc 2)`
(e.g. puncture-rim collars `⋃ j, closedBall (u_p j) ((1 + ε j) * δ j)` per `#416` #2 for
`Sub24_08D.hRim_in`!) where `C` already avoids `v6StepDKbB Qv` on full `ClosedD2`, guaranteeing
`σ u = 1` AND `C'.disc.framing p = C.disc.framing p` verbatim on BOTH `{‖u‖ ≥ G.r_col y}` AND
`K_keep`, while preserving `C'.disc.core = C.disc.core`, `Set.range C'.disc.framing ⊆ Set.range C.disc.framing`,
and full normal-fiber `v6StepDKbB Qv` avoidance across ALL `u ∈ E` (`‖u‖ < 1`) and `v : ClosedD2`! -/
theorem swAlphaBody09_exteriorGate_with_keep_v6StepDKbB_clear
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {B : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (C : SmoothCap4D B)
    {E K_keep : Set (Euc 2)} (hE : IsClosed E) (hKeep_cl : IsClosed K_keep)
    (hcore : ∀ u : ClosedD2, u.1 ∈ E → ‖u.1‖ ≤ G.r_col y → C.disc.core u = (G.C y).disc.core u)
    (hKeep_clear : ∀ u ∈ E, u ∈ K_keep → ‖u‖ ≤ G.r_col y →
      ∀ v : ClosedD2, C.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv)
    (hcoll : ∀ p : StandardHandle, G.r_col y ≤ ‖p.1.1‖ →
      C.disc.framing p = (G.C y).disc.framing p) :
    ∃ (C' : SmoothCap4D B) (σ : Euc 2 → ℝ),
      ContDiff ℝ ∞ σ ∧ (∀ u, 0 < σ u ∧ σ u ≤ 1) ∧
      (∀ u, G.r_col y ≤ ‖u‖ → σ u = 1) ∧
      (∀ u ∈ K_keep, σ u = 1) ∧
      (∀ z, C'.disc.extMap z = C.disc.extMap (swAlphaBody09Scale4 σ z)) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      Set.range C'.disc.framing ⊆ Set.range C.disc.framing ∧
      (∀ p : StandardHandle, p.1.1 ∈ K_keep → C'.disc.framing p = C.disc.framing p) ∧
      (∀ p : StandardHandle, G.r_col y ≤ ‖p.1.1‖ → C'.disc.framing p = (G.C y).disc.framing p) ∧
      (∀ u ∈ E, ‖u‖ < 1 → ∀ v : ClosedD2,
        C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv) := by
  let A := closedBall (0 : Euc 2) (G.r_col y) ∩ E
  let Keep := {u : Euc 2 | G.r_col y ≤ ‖u‖} ∪ K_keep
  let F : Euc 2 × Euc 2 → M := fun p => C.disc.extMap (euc2ProdToEuc4 p)
  have hA : IsCompact A := (isCompact_closedBall _ _).inter_right hE
  have hKeep : IsClosed Keep := (isClosed_le continuous_const continuous_norm).union hKeep_cl
  have hF : Continuous F := C.disc.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous
  have hnative (u : Euc 2) (hlo : G.r_col y ≤ ‖u‖) (hlt : ‖u‖ < 1) (v : ClosedD2) :
      F (u, v.1) ∉ v6StepDKbB Qv := by
    let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hlt.le⟩
    change C.disc.extMap (handleToEuc4 (uD, v)) ∉ _
    rw [C.disc.extMap_eq, hcoll (uD, v) hlo]
    exact swAlphaBody09_native_outer_collar_bB sep G y (uD, v) hlo hlt
  have hcoreA (u : Euc 2) (hu : u ∈ A) : F (u, 0) ∉ v6StepDKbB Qv := by
    have hur := mem_closedBall_zero_iff.mp hu.1
    have hu1 := hur.trans_lt (G.hr_col y).2
    let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩
    change C.disc.extMap (handleToEuc4 (uD, ⟨0, mem_closedBall_self zero_le_one⟩)) ∉ _
    rw [C.disc.extMap_eq]
    change C.disc.core uD ∉ _
    rw [hcore uD hu.2 hur]
    exact swAlphaBody09_native_core_bB sep G y uD hu1
  have hkeepA (u : Euc 2) (hu : u ∈ A) (hku : u ∈ Keep) (w : Euc 2)
      (hw : w ∈ closedBall (0 : Euc 2) 1) : F (u, w) ∉ v6StepDKbB Qv := by
    rcases hku with hge | hkk
    · exact hnative u hge ((mem_closedBall_zero_iff.mp hu.1).trans_lt (G.hr_col y).2) ⟨w, hw⟩
    · exact hKeep_clear u hu.2 hkk (mem_closedBall_zero_iff.mp hu.1) ⟨w, hw⟩
  obtain ⟨σ, hσ, hsb, hfix, hclear⟩ := swAlphaBody09_relative_thickness F hF
    (bdyV2_v6StepDKbB_isClosed Qv) hA hKeep hcoreA hkeepA
  obtain ⟨C', hext, hcore', hsub, hframe⟩ := swAlphaBody09_rescale_marked_cap C hσ hsb
    (fun u hu => hfix u (Or.inl (show G.r_col y ≤ ‖u‖ by rw [hu]; exact (G.hr_col y).2.le)))
  refine ⟨C', σ, hσ, hsb, fun u hu => hfix u (Or.inl hu), fun u hu => hfix u (Or.inr hu),
    hext, hcore', hsub, fun p hp => hframe p (hfix _ (Or.inr hp)),
    fun p hp => (hframe p (hfix _ (Or.inl hp))).trans (hcoll p hp), ?_⟩
  intro u hE_u hu1 v
  rw [hext]
  change C.disc.extMap (euc2ProdToEuc4 (euc4FstCLM (euc2ProdToEuc4 (u, v.1)),
    σ (euc4FstCLM (euc2ProdToEuc4 (u, v.1))) • euc4SndCLM (euc2ProdToEuc4 (u, v.1)))) ∉ _
  simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod_euc2ProdToEuc4]
  by_cases hr : ‖u‖ ≤ G.r_col y
  · exact hclear u ⟨mem_closedBall_zero_iff.mpr hr, hE_u⟩ v.1 v.2
  · have hk : G.r_col y ≤ ‖u‖ := le_of_not_ge hr
    rw [hfix _ (Or.inl hk), one_smul]
    exact hnative u hk hu1 v

/-- **Native Exterior Gate (`swAlphaBody09_exteriorGate_v6StepDKbB_clear`)**:
For ANY `C : SmoothCap4D (s2bParBdry y)` whose 2D core agrees with `(G.C y).disc.core` on a closed
source exterior `E ∩ closedBall 0 (G.r_col y)` and whose outer collar `G.r_col y ≤ ‖p.1.1‖` agrees
pointwise with `(G.C y).disc.framing`, produces `(C', σ)` preserving `C'.disc.core = C.disc.core`,
`Set.range C'.disc.framing ⊆ Set.range C.disc.framing` (automatically preserving ALL closed obstacle
clearances and open room containments!), exact outer collar, AND full normal-fiber `v6StepDKbB Qv`
avoidance across ALL `u ∈ E` (`‖u‖ < 1`) and ALL `v : ClosedD2`! -/
theorem swAlphaBody09_exteriorGate_v6StepDKbB_clear
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {B : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (C : SmoothCap4D B) {E : Set (Euc 2)} (hE : IsClosed E)
    (hcore : ∀ u : ClosedD2, u.1 ∈ E → ‖u.1‖ ≤ G.r_col y → C.disc.core u = (G.C y).disc.core u)
    (hcoll : ∀ p : StandardHandle, G.r_col y ≤ ‖p.1.1‖ →
      C.disc.framing p = (G.C y).disc.framing p) :
    ∃ (C' : SmoothCap4D B) (σ : Euc 2 → ℝ),
      ContDiff ℝ ∞ σ ∧ (∀ u, 0 < σ u ∧ σ u ≤ 1) ∧
      (∀ u, G.r_col y ≤ ‖u‖ → σ u = 1) ∧
      (∀ z, C'.disc.extMap z = C.disc.extMap (swAlphaBody09Scale4 σ z)) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      Set.range C'.disc.framing ⊆ Set.range C.disc.framing ∧
      (∀ p : StandardHandle, G.r_col y ≤ ‖p.1.1‖ → C'.disc.framing p = (G.C y).disc.framing p) ∧
      (∀ u ∈ E, ‖u‖ < 1 → ∀ v : ClosedD2,
        C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv) := by
  obtain ⟨C', σ, h1, h2, h3, _, h4, h5, h6, _, h7, h8⟩ :=
    swAlphaBody09_exteriorGate_with_keep_v6StepDKbB_clear sep G y C hE isClosed_empty hcore
      (fun _ _ h => h.elim) hcoll
  exact ⟨C', σ, h1, h2, h3, h4, h5, h6, h7, h8⟩

end NativeExteriorGate

/-! ## Section 2: End-to-End A-Partner (`isB = false`) Guided-Tube + Angular-Separated 2-Hit Finger Closure -/

section EndToEndAPartnerAndExteriorGateP1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}

/-- Index type of ALL actual A-partner crossings (`isB = false`, distinct & self-hit). -/
abbrev swAlphaBody09ParAIdx
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G) : Type :=
  {p : S2BPuncIdx Sel // ((Sel.partner p.1 p.2).1.2.1).isLeft}

/-- Stage-1 parallel torus handle `(k, j)` associated to an A-partner crossing `p`. -/
def swAlphaBody09ParATorus
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G) (p : swAlphaBody09ParAIdx Sel) :
    Σ k : Qv.Q.S.κ, Fin (S1.C k).g :=
  let y := (Sel.partner p.1.1 p.1.2).1
  ⟨y.1, (Sum.elim id id y.2.1).cast (sep.hG_eq y.1)⟩

/-- Every Stage-1 torus `(k, j)` receives ONLY FINITELY MANY A-partner crossings `p : swAlphaBody09ParAIdx Sel`! -/
theorem swAlphaBody09_isFinite_parA_perTorus
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G) (t : Σ k : Qv.Q.S.κ, Fin (S1.C k).g) :
    {p : swAlphaBody09ParAIdx Sel | swAlphaBody09ParATorus Sel p = t}.Finite := by
  classical
  let _ : CompactSpace ClosedD2 :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  by_cases hpar : S1.isParTorus t.1 t.2
  · let j_t : Fin (S1.T t.1).stage.toThickened.genus := t.2.cast (sep.hG_eq t.1).symm
    let hp_t : S1.isParTorus t.1 (j_t.cast (sep.hG_eq t.1)) := by
      simpa [j_t] using hpar
    let y₀ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨t.1, ⟨Sum.inl j_t, hp_t⟩⟩
    have hMeet_fin :
        {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq |
          (Set.range (G.C x).disc.framing ∩ Set.range (G.C y₀).disc.framing).Nonempty}.Finite := by
      have hK_cpt : IsCompact (Set.range (G.C y₀).disc.framing) :=
        isCompact_range (G.C y₀).disc.framing.continuous
      choose U hUx hUfin using G.lf
      obtain ⟨s_cov, _, hs_sub⟩ := hK_cpt.elim_nhds_subcover U (fun m _ => hUx m)
      have hSub : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq |
          (Set.range (G.C x).disc.framing ∩ Set.range (G.C y₀).disc.framing).Nonempty} ⊆
          ⋃ m ∈ s_cov, {x | (Set.range (G.C x).disc.framing ∩ U m).Nonempty} := by
        rintro x ⟨z, hzx, hzy⟩
        rcases Set.mem_iUnion₂.mp (hs_sub hzy) with ⟨m, hm, hzm⟩
        exact Set.mem_iUnion₂.mpr ⟨m, hm, z, hzx, hzm⟩
      exact (s_cov.finite_toSet.biUnion fun m _ => hUfin m).subset hSub
    let S_all : Set (S2BPuncIdx Sel) :=
      ⋃ x ∈ {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq |
          (Set.range (G.C x).disc.framing ∩ Set.range (G.C y₀).disc.framing).Nonempty},
        (fun u : Sel.P x => (⟨x, u⟩ : S2BPuncIdx Sel)) '' Set.univ
    have hSall_fin : S_all.Finite :=
      hMeet_fin.biUnion fun x _ => Set.finite_univ.image _
    refine (hSall_fin.preimage (Subtype.val_injective.injOn)).subset fun p hp => ?_
    have hy_eq : (Sel.partner p.1.1 p.1.2).1 = y₀ := by
      have hgen : ∀ (y_p : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
          (⟨y_p.1, (Sum.elim id id y_p.2.1).cast (sep.hG_eq y_p.1)⟩ : Σ k, Fin (S1.C k).g) = t →
          y_p.2.1.isLeft = true → y_p = y₀ := by
        rintro ⟨k_p, ⟨s_p, hp_p⟩⟩ ht_eq hL
        cases s_p with
        | inl j_p =>
          rcases t with ⟨k_t, j_t'⟩
          dsimp only [Sum.elim_inl, id_eq] at ht_eq
          cases ht_eq
          exact Sigma.ext rfl (heq_of_eq (Subtype.ext (by simp [y₀, j_t])))
        | inr j_p => cases hL
      exact hgen (Sel.partner p.1.1 p.1.2).1 hp p.2
    refine Set.mem_biUnion ?_ ⟨p.1.2, Set.mem_univ _, rfl⟩
    refine ⟨(G.C p.1.1).disc.core p.1.2.1,
      (G.C p.1.1).disc.range_core_subset ⟨p.1.2, rfl⟩, ?_⟩
    rw [Sel.partner_hit p.1.1 p.1.2, hy_eq]
    exact (G.C y₀).disc.range_core_subset ⟨(Sel.partner p.1.1 p.1.2).2, rfl⟩
  · have hEmp : {p : swAlphaBody09ParAIdx Sel | swAlphaBody09ParATorus Sel p = t} = ∅ := by
      ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hp
      have hgen : ∀ (y_p : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
          (⟨y_p.1, (Sum.elim id id y_p.2.1).cast (sep.hG_eq y_p.1)⟩ : Σ k, Fin (S1.C k).g) = t →
          y_p.2.1.isLeft = true → False := by
        rintro ⟨k_p, ⟨s_p, hp_p⟩⟩ ht_eq hL
        cases s_p with
        | inl j_p =>
          dsimp only [Sum.elim_inl, id_eq] at ht_eq
          rw [← ht_eq] at hpar; exact hpar hp_p
        | inr j_p => cases hL
      exact hgen (Sel.partner p.1.1 p.1.2).1 hp p.2
    rw [hEmp]; exact Set.finite_empty

/-- **End-to-End Simultaneous A-Partner (`isB = false`) Guided Tubes + Angular-Separated 2-Hit Fingers + `#235` Exit Rims**:
Combines `SwV3BGlue_05.swV3BGlue05_simultaneous_guidedTube_dockSlides` (`SwAlphaBody_06` + `SwV3BGlue_04A`)
with `SwAlphaBody_08.swAlphaBody08_simultaneous_parA_angularSeparated_twoHitFinger_and_exitRims`
across ALL actual A-partner crossings `p : swAlphaBody09ParAIdx Sel`, certifying:
- Globally pairwise-disjoint, locally finite, `s2bZopen`- & `s2bZcore`-free guided-tube slides `Φ_tubeSlide p`
  stopping at `s_dock = 1 - δ_tip < 1` with `extra05_r1WhitRadius η_fill` control diameter,
- Globally pairwise-disjoint, locally finite, `v6StepDKbB Qv`-clear A-partner 4D docking boxes
  `Φ_sub p '' U_sub` avoiding `stage3WhitneyObstacle`, ALL foreign `S1.T`, own closed & all foreign
  `outerCollar`, and ANY extra closed obstacle `Z_A p` disjoint from `K_w p`,
- Globally pairwise-disjoint lifted 2-hit finger pushes `Φ_pushA p` AND `2n` mutually-disjoint
  full-framed `#235` exit rims `(A_plus p, A_minus p)`! -/
theorem swAlphaBody09_actual_allAPartners_tubes_and_twoHitFingers
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : P1AStage4Stage1Clear ε Z S1)
    (hExt : V0Stage1ExtClear S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (r_src r_ch : S2BPuncIdx Sel → ℝ) (hr_src : ∀ p, 0 < r_src p) (hr_ch : ∀ p, 0 < r_ch p)
    {δ_tip : ℝ} (hδ0 : 0 < δ_tip) (hδ1 : δ_tip < 1)
    (Z_A : swAlphaBody09ParAIdx Sel → Set M) (hZA_cl : ∀ p, IsClosed (Z_A p))
    (hZA_disj : ∀ p, Disjoint
      ((S1.t (swAlphaBody09ParATorus Sel p).1).torusMap (swAlphaBody09ParATorus Sel p).2 ''
        modelPuncturedTorus4D) (Z_A p)) :
    let U_sub : Set Euc4 := {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2}
    let B_supp : Set Euc4 := {z : Euc4 | |z 0| < 1 / 8 ∧ |z 1| < 5 / 8 ∧ |z 2| < 73 / 64 ∧ |z 3| < 9 / 8}
    let K_int : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) (1 - δ_tip) ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
    ∃ (t_p lam c_tot R_v'' δ_r'' : swAlphaBody09ParAIdx Sel → ℝ)
      (Φ_sub : swAlphaBody09ParAIdx Sel → Euc4 → M)
      (Φ_pushA : swAlphaBody09ParAIdx Sel → SmoothDiffeo4D M)
      (A_plus A_minus : swAlphaBody09ParAIdx Sel → Cdx25B2RegularAnnulus M)
      (ε_int δ_sl : S2BPuncIdx Sel → ℝ) (Φ_tube : S2BPuncIdx Sel → Euc4 → M)
      (Φ_slide : S2BPuncIdx Sel → SmoothDiffeo4D M),
      (∀ p, 0 < ε_int p ∧ 0 < δ_sl p) ∧
      Pairwise (Disjoint on fun p : S2BPuncIdx Sel => Φ_tube p '' Metric.thickening (ε_int p) K_int) ∧
      LocallyFinite (fun p : S2BPuncIdx Sel => Φ_tube p '' Metric.thickening (ε_int p) K_int) ∧
      (∀ p, Disjoint (Φ_tube p '' Metric.thickening (ε_int p) K_int) (s2bZopen Qv S1)) ∧
      (∀ p, Disjoint (Φ_tube p '' Metric.thickening (ε_int p) K_int) (s2bZcore sep (Sel.partner p.1 p.2).1)) ∧
      (∀ p (x : M), x ∉ Φ_tube p '' Metric.thickening (ε_int p) K_int → Φ_slide p x = x) ∧
      (∀ p, Φ_tube p (WithLp.toLp 2 ![0, 0, 0, 0]) = (G.C p.1).disc.core p.2.1) ∧
      (∀ p (t y₁ : ℝ) (w : Euc 2), |t| ≤ δ_sl p → |y₁| ≤ δ_sl p → ‖w‖ ≤ δ_sl p →
        Φ_slide p (Φ_tube p (WithLp.toLp 2 ![t, y₁, w 0, w 1])) =
          Φ_tube p (WithLp.toLp 2 ![(1 - δ_tip) + t, y₁, w 0, w 1])) ∧
      (∀ p, -(Real.pi / 2) + 1 / 4 ≤ t_p p ∧ t_p p ≤ -(1 / 4) ∧ 0 < lam p ∧ lam p ≤ 1 / 4) ∧
      (∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16 ∧ 1 < R_v'' p ∧ R_v'' p < 9 / 8 ∧
        0 < δ_r'' p ∧ δ_r'' p ≤ (R_v'' p - 1) / 4) ∧
      Pairwise (Disjoint on fun p : swAlphaBody09ParAIdx Sel => Φ_sub p '' U_sub) ∧
      LocallyFinite (fun p : swAlphaBody09ParAIdx Sel => Φ_sub p '' U_sub) ∧
      (∀ p, Disjoint (Φ_sub p '' U_sub) (v6StepDKbB Qv)) ∧
      (∀ p, Disjoint (Φ_sub p '' U_sub) (stage3WhitneyObstacle P Qv.Q.S.F')) ∧
      (∀ p, Disjoint (Φ_sub p '' U_sub) (Z_A p)) ∧
      (∀ p (m : Qv.Q.S.κ), (swAlphaBody09ParATorus Sel p).1 ≠ m →
        Disjoint (Φ_sub p '' U_sub) (S1.T m).stage.toThickened.thickening) ∧
      (∀ p, Disjoint (Φ_sub p '' U_sub)
        ((Qv.Q.S.outerCollar (swAlphaBody09ParATorus Sel p).1).collarMap '' outerCollarClosedHalf)) ∧
      (∀ p (m : Qv.Q.S.κ), (swAlphaBody09ParATorus Sel p).1 ≠ m →
        Disjoint (Φ_sub p '' U_sub) (Set.range (Qv.Q.S.outerCollar m).collarMap)) ∧
      (∀ p (x : M), x ∉ Φ_sub p '' B_supp → Φ_pushA p x = x) ∧
      (∀ p, MapsTo (Φ_pushA p) (Φ_sub p '' B_supp) (Φ_sub p '' B_supp)) ∧
      (∀ p, Disjoint ((A_plus p).F '' cdx25B_annulus) ((A_minus p).F '' cdx25B_annulus)) ∧
      (∀ p, (A_plus p).F '' cdx25B_annulus ∪ (A_minus p).F '' cdx25B_annulus ⊆ Φ_sub p '' U_sub) ∧
      (∀ p, Disjoint ((A_plus p).F '' cdx25B_annulus ∪ (A_minus p).F '' cdx25B_annulus)
        ((S1.t (swAlphaBody09ParATorus Sel p).1).torusMap (swAlphaBody09ParATorus Sel p).2 ''
          modelPuncturedTorus4D)) ∧
      (∀ p, Disjoint ((A_plus p).F '' cdx25B_annulus ∪ (A_minus p).F '' cdx25B_annulus) (v6StepDKbB Qv)) ∧
      (∀ p (q : attachingRegion),
        (A_plus p).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          (S1.t (swAlphaBody09ParATorus Sel p).1).torusMap (swAlphaBody09ParATorus Sel p).2 (torusThickMap
            (rotAngle2D ((lam p / 32) * (q.1.2 : Euc 2) 0) (rotAngle2D (t_p p) torusBaseE0))
            (rotAngle2D (1 / 2 + 1 / 64) torusAntiE0)
            ((R_v'' p + δ_r'' p * (q.1.2 : Euc 2) 1) • q.1.1.1))) ∧
      (∀ p (q : attachingRegion),
        (A_minus p).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          (S1.t (swAlphaBody09ParATorus Sel p).1).torusMap (swAlphaBody09ParATorus Sel p).2 (torusThickMap
            (rotAngle2D ((lam p / 32) * (q.1.2 : Euc 2) 0) (rotAngle2D (t_p p) torusBaseE0))
            (rotAngle2D (-(1 / 2) - 1 / 64) torusAntiE0)
            ((R_v'' p + δ_r'' p * (q.1.2 : Euc 2) 1) • q.1.1.1))) := by
  classical
  intro U_sub B_supp K_int
  let _ : CompactSpace ClosedD2 :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hAnn_cpt : IsCompact outerCollarAnnulus :=
    (isClosed_le continuous_const
      (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))).isCompact
  let _ : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hAnn_cpt
  -- Step 1: Simultaneous guided-tube slides via compiled `SwV3BGlue_05`.
  obtain ⟨_, _, ε_int, δ_sl, Ψ_aff, Φ_slide, _, _, hε_int, hδ_sl,
      hTube_pw, hTube_lf, _, hTube_Zcore, hTube_Zopen, hSlide_fix, hTube_0, hSlide_act⟩ :=
    swV3BGlue05_simultaneous_guidedTube_dockSlides hFull G Sel r_src r_ch hr_src hr_ch hδ0 hδ1
  let Φ_tube : S2BPuncIdx Sel → Euc4 → M := fun p => (G.C (Sel.partner p.1 p.2).1).disc.extMap ∘ (Ψ_aff p).toEquiv
  -- Step 2: Closed static obstacle per A-partner torus `(k, j)`.
  let Z_stat (p : swAlphaBody09ParAIdx Sel) : Set M :=
    stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_A p ∪
      (⋃ m : {m : Qv.Q.S.κ // m ≠ (swAlphaBody09ParATorus Sel p).1}, (S1.T m.1).stage.toThickened.thickening) ∪
      ((Qv.Q.S.outerCollar (swAlphaBody09ParATorus Sel p).1).collarMap '' outerCollarClosedHalf) ∪
      (⋃ m : {m : Qv.Q.S.κ // m ≠ (swAlphaBody09ParATorus Sel p).1}, Set.range (Qv.Q.S.outerCollar m.1).collarMap)
  have hZstat_cl (p : swAlphaBody09ParAIdx Sel) : IsClosed (Z_stat p) :=
    (((Qv.Q.S.isClosed_obstacleW.union (hZA_cl p)).union
      (((s2b_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion
        fun m => (S1.T m.1).stage.toThickened.isCompact_thickening.isClosed)).union
      (isCompact_outerCollarClosedHalf.image
        (Qv.Q.S.outerCollar (swAlphaBody09ParATorus Sel p).1).isEmbedding.continuous).isClosed).union
      ((Qv.Q.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion
        fun m => (isCompact_range (Qv.Q.S.outerCollar m.1).isEmbedding.continuous).isClosed)
  have hpar_of (p : swAlphaBody09ParAIdx Sel) :
      S1.isParTorus (swAlphaBody09ParATorus Sel p).1 (swAlphaBody09ParATorus Sel p).2 := by
    have hgen : ∀ (y_p : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
        y_p.2.1.isLeft = true →
        S1.isParTorus y_p.1 ((Sum.elim id id y_p.2.1).cast (sep.hG_eq y_p.1)) := by
      rintro ⟨k_p, ⟨s_p, hp_p⟩⟩ hL
      cases s_p with
      | inl j_p => exact hp_p
      | inr j_p => cases hL
    exact hgen (Sel.partner p.1.1 p.1.2).1 p.2
  have hTor_disj_stat (p : swAlphaBody09ParAIdx Sel) :
      Disjoint ((S1.t (swAlphaBody09ParATorus Sel p).1).torusMap (swAlphaBody09ParATorus Sel p).2 ''
        modelPuncturedTorus4D) (Z_stat p) := by
    let k := (swAlphaBody09ParATorus Sel p).1
    let j := (swAlphaBody09ParATorus Sel p).2
    have hsubT : (S1.t k).torusMap j '' modelPuncturedTorus4D ⊆ (S1.T k).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq k]
      exact (Set.subset_iUnion (fun i => (S1.t k).torusMap i '' modelPuncturedTorus4D) j).trans subset_union_right
    refine (((((S1.t k).htor_K j).union_right (hZA_disj p)).union_right
      (Set.disjoint_iUnion_right.mpr fun m => (S1.stage1_pw m.2.symm).mono_left hsubT)).union_right
      (S1.torus_own_collar k j)).union_right
      (Set.disjoint_iUnion_right.mpr fun m => S1.torus_foreign_collar k m.1 m.2.symm j)
  -- Step 3: Call `SwAlphaBody_08.swAlphaBody08_simultaneous_parA_angularSeparated_twoHitFinger_and_exitRims`!
  obtain ⟨t_p, lam, c_tot, R_v'', δ_r'', Φ_sub, Φ_pushA, A_plus, A_minus,
      htlam, hctot, hSub_W, hSub_pw, hSub_lf, hSub_v6, hPush_fix, hPush_maps,
      hAp_Am, hAp_sub, hAp_tor, hAp_v6, hAp_out, hAm_out⟩ :=
    swAlphaBody08_simultaneous_parA_angularSeparated_twoHitFinger_and_exitRims Qv hLift
      hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint S1 hClear hExt
      (swAlphaBody09ParATorus Sel) hpar_of (swAlphaBody09_isFinite_parA_perTorus G Sel)
      (fun p => (Z_stat p)ᶜ) (fun p => (hZstat_cl p).isOpen_compl)
      (fun p t₀ l₀ _ _ _ _ => by
        intro x hx
        refine Set.disjoint_left.mp (hTor_disj_stat p) ?_
        rcases hx with ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        refine ⟨swAlphaBody07TorusDockAModel t₀ z, ?_, rfl⟩
        let θ : BoundaryS1 := ⟨rotAngle2D (t₀ + z 0) torusBaseE0, by
          rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
        let φ : BoundaryS1 := ⟨rotAngle2D (z 1) torusAntiE0, by
          rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
        let v : ClosedD2 := ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hz.2.2⟩
        refine ⟨((θ, φ), v), ⟨?_, Set.mem_univ _⟩, rfl⟩
        have hcos : (1 / 2 : ℝ) < Real.cos (z 1) := by
          have h1 := Real.one_sub_sq_div_two_le_cos (x := z 1)
          have h2 : (z 1) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz.2.1]
          linarith
        have hphi_sq : ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 ≥ (3 / 2 : ℝ) ^ 2 := by
          have h0 : ((φ : Euc 2) - torusBaseE0) 0 = -Real.cos (z 1) - 1 := by
            simp [φ, rotAngle2D, torusAntiE0, torusBaseE0]
          have hsq := EuclideanSpace.norm_sq_eq ((φ : Euc 2) - torusBaseE0)
          rw [Fin.sum_univ_two, h0] at hsq
          simp only [Real.norm_eq_abs, sq_abs] at hsq
          nlinarith [sq_nonneg (((φ : Euc 2) - torusBaseE0) 1)]
        change (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2
        nlinarith [sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖])
  have hSub_disj (p : swAlphaBody09ParAIdx Sel) : Disjoint (Φ_sub p '' U_sub) (Z_stat p) :=
    Set.disjoint_left.mpr fun _ hx => hSub_W p hx
  refine ⟨t_p, lam, c_tot, R_v'', δ_r'', Φ_sub, Φ_pushA, A_plus, A_minus,
    ε_int, δ_sl, Φ_tube, Φ_slide,
    fun p => ⟨hε_int p, hδ_sl p⟩, hTube_pw, hTube_lf, hTube_Zopen, hTube_Zcore,
    hSlide_fix, hTube_0, hSlide_act, htlam, hctot, hSub_pw, hSub_lf, hSub_v6,
    fun p => (hSub_disj p).mono_right (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))),
    fun p => (hSub_disj p).mono_right (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))),
    fun p m hne => (hSub_disj p).mono_right
      ((Set.subset_iUnion (fun q : {q : Qv.Q.S.κ // q ≠ (swAlphaBody09ParATorus Sel p).1} =>
          (S1.T q.1).stage.toThickened.thickening) ⟨m, hne.symm⟩).trans
        (subset_union_right.trans (subset_union_left.trans subset_union_left))),
    fun p => (hSub_disj p).mono_right (subset_union_right.trans subset_union_left),
    fun p m hne => (hSub_disj p).mono_right
      ((Set.subset_iUnion (fun q : {q : Qv.Q.S.κ // q ≠ (swAlphaBody09ParATorus Sel p).1} =>
          Set.range (Qv.Q.S.outerCollar q.1).collarMap) ⟨m, hne.symm⟩).trans subset_union_right),
    hPush_fix, hPush_maps, hAp_Am, hAp_sub, hAp_tor, hAp_v6, hAp_out, hAm_out⟩

/-- **Exterior-Gate-Upgraded Simultaneous All-Positive-Branch Mixed A+B `P₁` Base Closure**:
Eliminates `hOutside_C` completely from `SwAlphaBody_08.swAlphaBody08_allPosBranches_simultaneous_mixedAB_P1Bases`
using `swAlphaBody09_exteriorGate_v6StepDKbB_clear`: callers supply ONLY 2D-core agreement with
`(G.C x).disc.core` on the closed exterior outside the A- and B-partner patch balls (plus `v6StepDKbB`-clear
A-partner patch balls and pointwise outer collar preservation `G.r_col x ≤ ‖p.1.1‖`)! -/
theorem swAlphaBody09_allPosBranches_exteriorGate_into_mixedAB_P1Bases
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (U_env : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → Set M)
    (hU_open : ∀ x, IsOpen (U_env x))
    (hU_pw : Pairwise (Disjoint on U_env))
    (hU_diam : ∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (U_env x))
    (Z_extra : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → Set M)
    (hZ_cl : ∀ x, IsClosed (Z_extra x))
    (C : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      SmoothCap4D (extra05E_sub25_parBdry x.1))
    (hC_P1 : ∀ x, Disjoint (Set.range (C x).disc.framing) (swBBPush06ParBranchP1Obs sep x.1 ∪ Z_extra x))
    (hC_emp : ∀ x (z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅}),
      Disjoint (Set.range (G.C z.1).disc.core) (Set.range (C x).disc.framing))
    (hC_U : ∀ x, Set.range (C x).disc.framing ⊆ U_env x)
    (g m : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℕ)
    (isB : ∀ x, Fin (m x) → Bool)
    (R_src R_bdy : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℝ)
    (hRsrc_lt : ∀ x, R_src x < R_bdy x) (hRb1 : ∀ x, R_bdy x < 1)
    (u_p : ∀ x, Fin (g x) → Euc 2) (δ : ∀ x, Fin (g x) → ℝ)
    (hδ0 : ∀ x j, 0 < δ x j)
    (hu_in : ∀ x j, ‖u_p x j‖ + δ x j < R_src x)
    (hu_disj : ∀ x, Pairwise fun j₁ j₂ : Fin (g x) => δ x j₁ + δ x j₂ < ‖u_p x j₁ - u_p x j₂‖)
    (c : ∀ x, Fin (m x) → Euc 2) (r_wall R_mid R_out R_wall : ∀ x, Fin (m x) → ℝ)
    (hr0 : ∀ x i, isB x i = true → 0 < r_wall x i)
    (hrM : ∀ x i, isB x i = true → r_wall x i < R_mid x i)
    (hMo : ∀ x i, isB x i = true → R_mid x i < R_out x i)
    (hoW : ∀ x i, isB x i = true → R_out x i ≤ R_wall x i)
    (hc_in : ∀ x i, isB x i = true → ‖c x i‖ + R_wall x i < R_src x)
    (hc_disj : ∀ x, Pairwise fun i₁ i₂ : Fin (m x) =>
      isB x i₁ = true → isB x i₂ = true → R_wall x i₁ + R_wall x i₂ < ‖c x i₁ - c x i₂‖)
    (hc_avoid_u : ∀ x (i : Fin (m x)) (j : Fin (g x)), isB x i = true → R_wall x i + δ x j < ‖c x i - u_p x j‖)
    (l_of : ∀ x, Fin (m x) → Qv.Q.S.κ) (θ_of θ₀_of e_of : ∀ x, Fin (m x) → ℝ)
    (A_of : ∀ x, Fin (m x) → Fin 2 → Fin 2 → ℝ)
    (hθ_of : ∀ x i, isB x i = true → |θ_of x i| ≤ 3 / 4)
    (he0_of : ∀ x i, isB x i = true → e_of x i ≠ 0)
    (he_of : ∀ x i, isB x i = true → |e_of x i| ≤ 1 / 4)
    (hdet_of : ∀ x i, isB x i = true → swBBPush03Det2 (A_of x i) ≠ 0)
    (hbox_in : ∀ x i, isB x i = true → ∀ u' : Euc 2, ‖u' - c x i‖ < R_out x i →
      euc2ProdToEuc4 (u', 0) ∈ swBBPush06GenAffineBox (A_of x i) (c x i))
    (hseg_strict : ∀ x i, isB x i = true →
      Real.sqrt ((1 - Real.sin (θ_of x i) ^ 2) * (A_of x i 0 0 ^ 2 + A_of x i 0 1 ^ 2)) /
        |swBBPush03Det2 (A_of x i)| < r_wall x i)
    (hcore_eq : ∀ x i, isB x i = true → ∀ u' : Euc 2, ‖u' - c x i‖ < R_out x i →
      swBBPush06GenAffineWall Qv (l_of x i) (θ_of x i) (θ₀_of x i) (e_of x i) (A_of x i) (c x i)
        (euc2ProdToEuc4 (u', 0)) = (C x).disc.extMap (euc2ProdToEuc4 (u', 0)))
    (hDock_clear : ∀ x i, isB x i = true → ∀ u' : Euc 2, u' ∈ closedBall (c x i) (r_wall x i) →
      ∀ n : ClosedD2,
        let pt := swBBPush06GenAffineWall Qv (l_of x i) (θ_of x i) (θ₀_of x i) (e_of x i)
          (A_of x i) (c x i) (euc2ProdToEuc4 (u', n.1))
        pt ∉ (swBBPush06ParBranchP1Obs sep x.1 ∪ Z_extra x) ∧
        (∀ z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅},
          pt ∉ Set.range (G.C z.1).disc.core) ∧
        pt ∈ U_env x)
    -- Pure 2D-core exterior agreement + A-partner full-fiber clearance + outer collar preservation (NO `hOutside_C`!):
    (hCore_ext : ∀ x (u : ClosedD2),
      (∀ j : Fin (g x), δ x j ≤ ‖u.1 - u_p x j‖) →
      (∀ i : Fin (m x), isB x i = true → R_mid x i ≤ ‖u.1 - c x i‖) →
      (∀ i : Fin (m x), isB x i = false → R_out x i ≤ ‖u.1 - c x i‖) →
      ‖u.1‖ ≤ G.r_col x.1 → (C x).disc.core u = (G.C x.1).disc.core u)
    (hA_clear : ∀ x i, isB x i = false → ∀ u' : Euc 2, ‖u' - c x i‖ < R_out x i →
      ‖u'‖ < 1 → (∀ j : Fin (g x), δ x j ≤ ‖u' - u_p x j‖) →
      ∀ v : ClosedD2, (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv)
    (hColl_eq : ∀ x (p : StandardHandle), G.r_col x.1 ≤ ‖p.1.1‖ →
      (C x).disc.framing p = (G.C x.1).disc.framing p) :
    ∃ (C' : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
        SmoothCap4D (extra05E_sub25_parBdry x.1))
      (ρ_tot : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → Euc 2 → ℝ),
      Pairwise (Disjoint on fun x => Set.range (C' x).disc.framing) ∧
      (∀ (z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅})
        (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}),
        Disjoint (Set.range (G.C z.1).disc.core) (Set.range (C' x).disc.framing)) ∧
      (∀ x, ContDiff ℝ ∞ (ρ_tot x) ∧
        (∀ u, 0 < ρ_tot x u ∧ ρ_tot x u ≤ 1) ∧
        (∀ u : ClosedD2, (C' x).disc.core u = (C x).disc.core u) ∧
        Set.range (C' x).disc.framing ⊆ U_env x ∧
        HasControlDiameter r (extra05E_r1BodyRadius η_fill) (Set.range (C' x).disc.framing) ∧
        Disjoint (Set.range (C' x).disc.framing) (Z_extra x) ∧
        (∀ l : Qv.Q.S.κ, x.1.1 ≠ l →
          Disjoint (Set.range (C' x).disc.framing) (S1.T l).stage.toThickened.thickening) ∧
        Disjoint (Set.range (C' x).disc.framing) (s2bLocalFillGropeUnion S1) ∧
        Disjoint (Set.range (C' x).disc.framing) ((Qv.Q.S.outerCollar x.1.1).collarMap '' outerCollarClosedHalf) ∧
        (∀ l : Qv.Q.S.κ, x.1.1 ≠ l →
          Disjoint (Set.range (C' x).disc.framing) (Set.range (Qv.Q.S.outerCollar l).collarMap)) ∧
        (∀ m' : Qv.Q.S.κ,
          Disjoint (Set.range (C' x).disc.framing) (SwarmV5.swarmRound2ExactDualCore Qv m' (sep.M_B1 m'))) ∧
        (∀ m' : Qv.Q.S.κ,
          Disjoint (Set.range (C' x).disc.framing) ((Qv.Q.cornerChart m').chart.scaledEmbed '' v0ModelArchedCrescent)) ∧
        (∀ (u' : Euc 2) (v : ClosedD2), R_src x ≤ ‖u'‖ → ‖u'‖ < 1 →
          (C' x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) ∧
        (∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin (g x), δ x j ≤ ‖u' - u_p x j‖) →
          ∀ v : ClosedD2,
            (C' x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∈ v6StepDKbB Qv ↔
              (C' x).disc.extMap (euc2ProdToEuc4 (u', 0)) ∈ v6StepDKbB Qv) ∧
        (∀ (u₀' u₁' : Euc 2), ‖u₀'‖ < 1 → ‖u₁'‖ < 1 →
          (∀ j : Fin (g x), δ x j < ‖u₀' - u_p x j‖) → (∀ j : Fin (g x), δ x j < ‖u₁' - u_p x j‖) →
          (C' x).disc.extMap (euc2ProdToEuc4 (u₀', 0)) ∉ v6StepDKbB Qv →
          (C' x).disc.extMap (euc2ProdToEuc4 (u₁', 0)) ∉ v6StepDKbB Qv →
          ∃ β : C(unitInterval, Euc 2), β 0 = u₀' ∧ β 1 = u₁' ∧
            ∀ s : unitInterval, ‖β s‖ < 1 ∧ (∀ j : Fin (g x), δ x j < ‖β s - u_p x j‖) ∧
              (C' x).disc.extMap (euc2ProdToEuc4 (β s, 0)) ∉ v6StepDKbB Qv)) := by
  classical
  -- Step 1: Apply `swAlphaBody09_exteriorGate_v6StepDKbB_clear` per positive branch `x`.
  let E_ext (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}) : Set (Euc 2) :=
    (⋂ j : Fin (g x), {u : Euc 2 | δ x j ≤ ‖u - u_p x j‖}) ∩
    (⋂ i : Fin (m x), if isB x i = true then {u : Euc 2 | R_mid x i ≤ ‖u - c x i‖}
      else {u : Euc 2 | R_out x i ≤ ‖u - c x i‖})
  have hE_cl (x) : IsClosed (E_ext x) :=
    (isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_iInter fun i => by
        split_ifs
        · exact isClosed_le continuous_const (continuous_id.sub continuous_const).norm
        · exact isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hGate (x) :=
    swAlphaBody09_exteriorGate_v6StepDKbB_clear sep G x.1 (C x) (hE_cl x)
      (fun u hu hr => hCore_ext x u
        (fun j => Set.mem_iInter.mp hu.1 j)
        (fun i hi => by have := Set.mem_iInter.mp hu.2 i; simpa [hi] using this)
        (fun i hi => by have := Set.mem_iInter.mp hu.2 i; simpa [hi] using this) hr)
      (hColl_eq x)
  choose C_g σ hσ_cd hσ_bd _ hCg_ext hCg_core hCg_sub _ hCg_out using hGate
  have hCg_outside (x) : ∀ u' : Euc 2, ‖u'‖ < 1 →
      (∀ j : Fin (g x), δ x j ≤ ‖u' - u_p x j‖) →
      (∀ i : Fin (m x), isB x i = true → R_mid x i ≤ ‖u' - c x i‖) →
      ∀ v : ClosedD2, (C_g x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv := by
    intro u' hu1 hup hB v
    by_cases hA : ∃ i : Fin (m x), isB x i = false ∧ ‖u' - c x i‖ < R_out x i
    · rcases hA with ⟨i, hiA, hlt⟩
      rw [hCg_ext x]
      let v' : ClosedD2 := ⟨σ x u' • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hσ_bd x u').1.le]
        nlinarith [(hσ_bd x u').2, mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1]⟩
      have hEq : swAlphaBody09Scale4 (σ x) (euc2ProdToEuc4 (u', v.1)) = euc2ProdToEuc4 (u', v'.1) := by
        simp [swAlphaBody09Scale4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, v']
      rw [hEq]; exact hA_clear x i hiA u' hlt hu1 hup v'
    · push Not at hA
      have huE : u' ∈ E_ext x :=
        ⟨Set.mem_iInter.mpr hup, Set.mem_iInter.mpr fun i => by
          cases hi : isB x i
          · simp; exact hA i hi
          · simp; exact hB i hi⟩
      exact hCg_out x u' huE hu1 v
  -- Step 2: Feed `C_g` directly into `SwAlphaBody_08.swAlphaBody08_allPosBranches_simultaneous_mixedAB_P1Bases`!
  obtain ⟨C', ρ_ext, hPW, hEmp, hAll⟩ :=
    swAlphaBody08_allPosBranches_simultaneous_mixedAB_P1Bases hFull sep G Sel
      U_env hU_open hU_pw hU_diam Z_extra hZ_cl C_g
      (fun x => (hC_P1 x).mono_left (hCg_sub x))
      (fun x z => (hC_emp x z).mono_right (hCg_sub x))
      (fun x => (hCg_sub x).trans (hC_U x))
      g m isB R_src R_bdy hRsrc_lt hRb1 u_p δ hδ0 hu_in hu_disj
      c r_wall R_mid R_out R_wall hr0 hrM hMo hoW hc_in hc_disj hc_avoid_u
      l_of θ_of θ₀_of e_of A_of hθ_of he0_of he_of hdet_of hbox_in hseg_strict
      (fun x i hiB u' hu' => by
        rw [hcore_eq x i hiB u' hu', hCg_ext x]
        have h0 : swAlphaBody09Scale4 (σ x) (euc2ProdToEuc4 (u', 0)) = euc2ProdToEuc4 (u', 0) := by
          simp [swAlphaBody09Scale4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [h0])
      hDock_clear hCg_outside
  refine ⟨C', fun x u => σ x u * ρ_ext x u, hPW, hEmp, fun x => ?_⟩
  rcases hAll x with ⟨hρ_cd, hρ_bd, _, hcore', _, hSubU, hDiam, hZ, hS1, hLF, hOCo, hOCf, hMB, hCr, hOut, hFib, hPath⟩
  exact ⟨(hσ_cd x).mul hρ_cd,
    fun u => ⟨mul_pos (hσ_bd x u).1 (hρ_bd u).1, by nlinarith [(hσ_bd x u).1, (hσ_bd x u).2, (hρ_bd u).1, (hρ_bd u).2]⟩,
    fun u => (hcore' u).trans (hCg_core x u),
    hSubU, hDiam, hZ, hS1, hLF, hOCo, hOCf, hMB, hCr, hOut, hFib, hPath⟩

end EndToEndAPartnerAndExteriorGateP1

#print axioms swAlphaBody09_rescale_marked_cap
#print axioms swAlphaBody09_exteriorGate_with_keep_v6StepDKbB_clear
#print axioms swAlphaBody09_exteriorGate_v6StepDKbB_clear
#print axioms swAlphaBody09_isFinite_parA_perTorus
#print axioms swAlphaBody09_actual_allAPartners_tubes_and_twoHitFingers
#print axioms swAlphaBody09_allPosBranches_exteriorGate_into_mixedAB_P1Bases

end Poincare4DModern.Core
