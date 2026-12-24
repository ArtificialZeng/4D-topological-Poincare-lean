/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C_BPartnerRealWallFiberAlign4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA5_ZeroWallAndPuncLowerLocal4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA6_SimultaneousABBaseRooms4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Group A0B5A: Open-Image, Wall-Exterior Fiber Shrink & Strip-Preserving Real-Wall Align -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section OpenImageHelper

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Regular `C^∞` map `F : Euc4 → M` on open `U` maps every open `O ⊆ U` to an open subset of `M`. -/
lemma swFinalGroupA0B5_isOpen_image_of_contMDiffOn_bij
    {U O : Set Euc4} {F : Euc4 → M} (_hU_open : IsOpen U) (hO_open : IsOpen O) (hOU : O ⊆ U)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U)
    (hF_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) :
    IsOpen (F '' O) := by
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨z, hzO, rfl⟩
  let ch := chartAt Euc4 (F z)
  let W : Set Euc4 := O ∩ F ⁻¹' ch.source
  have hW_open : IsOpen W := (hF_cd.continuousOn.mono hOU).isOpen_inter_preimage hO_open ch.open_source
  have hzW : z ∈ W := ⟨hzO, mem_chart_source Euc4 _⟩
  have hchF_on : ContDiffOn ℝ ∞ (ch ∘ F) W :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).comp
        (hF_cd.mono (Set.inter_subset_left.trans hOU)) fun _ hx => hx.2)
  have hchF_at : ContDiffAt ℝ ∞ (ch ∘ F) z := hchF_on.contDiffAt (hW_open.mem_nhds hzW)
  let L : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (ch ∘ F) z).toLinearMap (hF_bij z (hOU hzO))).toContinuousLinearEquiv
  have hfd : HasFDerivAt (ch ∘ F) (L : Euc4 →L[ℝ] Euc4) z := by
    have hL : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (ch ∘ F) z := ContinuousLinearMap.ext fun _ => rfl
    rw [hL]; exact (hchF_at.differentiableAt (by simp)).hasFDerivAt
  let ph := hchF_at.toOpenPartialHomeomorph (ch ∘ F) hfd (by simp)
  have hz_ph : z ∈ ph.source := hchF_at.mem_toOpenPartialHomeomorph_source hfd (by simp)
  let T : Set Euc4 := ph.target ∩ ph.symm ⁻¹' W
  have hT_open : IsOpen T := ph.continuousOn_invFun.isOpen_inter_preimage ph.open_target hW_open
  let V : Set M := ch.source ∩ ch ⁻¹' T
  have hV_open : IsOpen V := ch.continuousOn.isOpen_inter_preimage ch.open_source hT_open
  refine ⟨V, ?_, hV_open, ⟨mem_chart_source Euc4 _, ph.map_source hz_ph, by
    change ph.symm (ph z) ∈ W; rw [ph.left_inv hz_ph]; exact hzW⟩⟩
  rintro m ⟨hm_src, hm_tgt, hm_W⟩
  let x : Euc4 := ph.symm (ch m)
  have hch_eq : ch (F x) = ch m := by
    change ph (ph.symm (ch m)) = ch m; exact ph.right_inv hm_tgt
  have hFx_eq : F x = m := ch.injOn hm_W.2 hm_src hch_eq
  exact ⟨x, hm_W.1, hFx_eq⟩

end OpenImageHelper

section WallShrinkAndAlign

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
  {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

private lemma a0b5a_fst (a b : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (a, b)) = a := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).1 = a
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma a0b5a_snd (a b : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).2 = b
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

/-- **1-Call Wall-Exterior Fiber Shrink (`swFinalGroupA0B5_shrink_outside_wallPatches`)**:
Delivers `SwFinalA0CWallPatchSpec.hOutside_C` on every positive branch while preserving `core`,
`P_keep` collars (exact `#235` rims), native outer collar, `hC_inj`, `hC_punc_lower`, and
`swFinalBasePunc` inclusion! -/
theorem swFinalGroupA0B5_shrink_outside_wallPatches
    {Sel : Extra05EPunctureSelection G}
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2} {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hCollar : SwFinalGroupA3CollarFields Sel R_src u δ ε_p)
    (hC_inj : ∀ x, Set.InjOn (C x).disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (hC_punc_lower : ∀ x, Disjoint
      ((C x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
        ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
      (S1.T x.1.1).stage.toThickened.thickening)
    (hC_col_fib : ∀ x (p : StandardHandle), G.r_col x.1 ≤ ‖p.1.1‖ →
      ∃ v' : ClosedD2, (C x).disc.framing p = (G.C x.1).disc.framing (p.1, v'))
    (D : SwFinalGroupFPosIdx Sel → SwFinalA0CWallPatchData Qv.Q.S.κ)
    (hCore_out : ∀ x (u' : ClosedD2), (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u'.1 - u x j‖) →
      (∀ i : Fin (D x).m, (D x).R_mid i ≤ ‖u'.1 - (D x).w i‖) → ‖u'.1‖ ≤ G.r_col x.1 →
      (C x).disc.core u' ∉ v6StepDKbB Qv)
    (hKeep_v6 : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (p_h : StandardHandle),
      p_h.1.1 ∈ Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j) →
      (∀ l : Fin (swFinalGroupF_g Sel x), δ x l ≤ ‖p_h.1.1 - u x l‖) →
      (C x).disc.framing p_h ∉ v6StepDKbB Qv) :
    ∃ C' : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1),
      (∀ x (u' : ClosedD2), (C' x).disc.core u' = (C x).disc.core u') ∧
      (∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
        (C' x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) =
          (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))) ∧
      (∀ x, Set.InjOn (C' x).disc.extMap
        (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})) ∧
      (∀ x, Disjoint
        ((C' x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
          ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
        (S1.T x.1.1).stage.toThickened.thickening) ∧
      (∀ x, swFinalBasePunc C' u δ x ⊆ swFinalBasePunc C u δ x) ∧
      (∀ x (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u' - u x j‖) →
        (∀ i : Fin (D x).m, (D x).R_mid i ≤ ‖u' - (D x).w i‖) →
        ∀ v : ClosedD2, (C' x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) := by
  classical
  have hOne (x : SwFinalGroupFPosIdx Sel) :
      ∃ C' : SmoothCap4D (extra05E_sub25_parBdry x.1),
        (∀ u' : ClosedD2, C'.disc.core u' = (C x).disc.core u') ∧
        (∀ (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
          C'.disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) =
            (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))) ∧
        Set.InjOn C'.disc.extMap
          (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}) ∧
        Disjoint (C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
            ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
          (S1.T x.1.1).stage.toThickened.thickening ∧
        (C'.disc.framing '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} ⊆
          (C x).disc.framing '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}) ∧
        (∀ u' : Euc 2, ‖u'‖ < 1 → (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u' - u x j‖) →
          (∀ i : Fin (D x).m, (D x).R_mid i ≤ ‖u' - (D x).w i‖) →
          ∀ v : ClosedD2, C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) := by
    let E_out : Set (Euc 2) := {u' : Euc 2 |
      (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u' - u x j‖) ∧
      (∀ i : Fin (D x).m, (D x).R_mid i ≤ ‖u' - (D x).w i‖)}
    let P_keep : Set (Euc 2) := ⋃ j : Fin (swFinalGroupF_g Sel x),
      Metric.closedBall (u x j) ((1 + ε_p x j) * δ x j)
    have hE_cl : IsClosed E_out := by
      have h1 : IsClosed {u' : Euc 2 | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u' - u x j‖} := by
        rw [show {u' : Euc 2 | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u' - u x j‖} =
            ⋂ j, {u' : Euc 2 | δ x j ≤ ‖u' - u x j‖} by ext; simp]
        exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
      have h2 : IsClosed {u' : Euc 2 | ∀ i : Fin (D x).m, (D x).R_mid i ≤ ‖u' - (D x).w i‖} := by
        rw [show {u' : Euc 2 | ∀ i : Fin (D x).m, (D x).R_mid i ≤ ‖u' - (D x).w i‖} =
            ⋂ i, {u' : Euc 2 | (D x).R_mid i ≤ ‖u' - (D x).w i‖} by ext; simp]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
      exact h1.inter h2
    have hP_cl : IsClosed P_keep := isClosed_iUnion_of_finite fun _ => Metric.isClosed_closedBall
    obtain ⟨C', σ, _, hσ_bd, _, hC'_ext, hC'_core, hC'_fr, _, hC'_clear⟩ :=
      swP1LinkB02_selective_exterior_same_native_collar_gen (C x) (bdyV2_v6StepDKbB_isClosed Qv) hE_cl hP_cl
        (G.hr_col x.1).2
        (fun u' huE hrc => hCore_out x u' huE.1 huE.2 hrc)
        (fun p_h hpP hpE _ => by
          rcases Set.mem_iUnion.mp hpP with ⟨j, hj⟩; exact hKeep_v6 x j p_h hj hpE.1)
        (fun p_h hlo hlt => by
          obtain ⟨v', hv'⟩ := hC_col_fib x p_h hlo; rw [hv']
          exact swFinalGroupA5_nativeCollar_clear_v6StepDKbB sep G x.1 (p_h.1, v') hlo hlt)
    have hScale_pt (p_h : StandardHandle) :
        ∃ v' : ClosedD2, v'.1 = σ p_h.1.1 • p_h.2.1 ∧ C'.disc.framing p_h = (C x).disc.framing (p_h.1, v') := by
      have hv : ‖σ p_h.1.1 • p_h.2.1‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (hσ_bd p_h.1.1).1.le]
        exact (mul_le_of_le_one_right (hσ_bd p_h.1.1).1.le (mem_closedBall_zero_iff.mp p_h.2.2)).trans (hσ_bd p_h.1.1).2
      refine ⟨⟨σ p_h.1.1 • p_h.2.1, mem_closedBall_zero_iff.mpr hv⟩, rfl, ?_⟩
      rw [← C'.disc.extMap_eq, hC'_ext, ← (C x).disc.extMap_eq]
      congr 1; unfold swP1LinkB02Scale4 handleToEuc4
      rw [a0b5a_fst, a0b5a_snd]
    refine ⟨C', hC'_core, fun j q => ?_, ?_, ?_, ?_, fun u' hu1 hup huR v => hC'_clear u' ⟨hup, huR⟩ hu1 v⟩
    · have hu_in : u x j + δ x j • q.1.1.1 ∈ ClosedD2 := by
        rw [mem_closedBall_zero_iff]
        have htri := norm_add_le (u x j) (δ x j • q.1.1.1)
        rw [norm_smul, Real.norm_of_nonneg (hCollar.hδ0 x j).le, mem_sphere_zero_iff_norm.mp q.2, mul_one] at htri
        nlinarith [hCollar.hu_col_in x j, hCollar.hRsrc1 x, hCollar.hδ0 x j, hCollar.hε0 x j]
      let pH : StandardHandle := (⟨u x j + δ x j • q.1.1.1, hu_in⟩, q.1.2)
      change C'.disc.extMap (handleToEuc4 pH) = (C x).disc.extMap (handleToEuc4 pH)
      rw [C'.disc.extMap_eq, (C x).disc.extMap_eq]
      refine hC'_fr pH (Or.inl (Set.mem_iUnion.mpr ⟨j, Metric.mem_closedBall.mpr ?_⟩))
      rw [dist_eq_norm]; change ‖u x j + δ x j • q.1.1.1 - u x j‖ ≤ _
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hCollar.hδ0 x j).le,
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
      nlinarith [hCollar.hδ0 x j, hCollar.hε0 x j]
    · rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
      obtain ⟨v₁, hv₁, hF₁⟩ := hScale_pt p₁; obtain ⟨v₂, hv₂, hF₂⟩ := hScale_pt p₂
      rw [C'.disc.extMap_eq, C'.disc.extMap_eq, hF₁, hF₂, ← (C x).disc.extMap_eq, ← (C x).disc.extMap_eq] at hEq
      have hH := hC_inj x ⟨(p₁.1, v₁), hp₁, rfl⟩ ⟨(p₂.1, v₂), hp₂, rfl⟩ hEq
      have hp1_eq : p₁.1 = p₂.1 := Subtype.ext (by
        have := congrArg euc4FstCLM hH; simpa [handleToEuc4, a0b5a_fst] using this)
      have hv_eq : σ p₁.1.1 • p₁.2.1 = σ p₂.1.1 • p₂.2.1 := by
        have := congrArg euc4SndCLM hH; simpa [handleToEuc4, a0b5a_snd, hv₁, hv₂] using this
      rw [hp1_eq] at hv_eq
      have hp2_eq : p₁.2 = p₂.2 := Subtype.ext (smul_right_injective (Euc 2) (hσ_bd p₂.1.1).1.ne' hv_eq)
      simp [handleToEuc4, hp1_eq, hp2_eq]
    · rw [Set.disjoint_left]; rintro _ ⟨p_h, hp, rfl⟩ hT
      obtain ⟨v', _, hF⟩ := hScale_pt p_h
      exact Set.disjoint_left.mp (hC_punc_lower x) ⟨(p_h.1, v'), hp, hF.symm⟩ hT
    · rintro _ ⟨p_h, hp, rfl⟩; obtain ⟨v', _, hF⟩ := hScale_pt p_h; exact ⟨(p_h.1, v'), hp, hF.symm⟩
  choose C' hSpec using hOne
  exact ⟨C', fun x => (hSpec x).1, fun x => (hSpec x).2.1, fun x => (hSpec x).2.2.1,
    fun x => (hSpec x).2.2.2.1, fun x => (hSpec x).2.2.2.2.1, fun x => (hSpec x).2.2.2.2.2⟩

/-- **Strip- and Room-Preserving Real-Wall Alignment (`swFinalGroupA0B5_realWallAlign_preserving_stripAndRooms`)**:
Upgrades `SwFinal_GroupA0C.swFinalA0C_allPosBranches_realWallAlign_to_98B_instAPack` so the reframed
cap family `C'` simultaneously closes `SwFinal98BV3BBaseWall`, `SwFinal98BInstAPack`, exact `#235`
rims, open-room containment `swFinalBasePunc C' u δ x ⊆ W_base x`, AND `Disjoint (swFinalBasePunc C' u δ x) S_strip`
for ANY set `S_strip ⊆ Z_strip_cl` (closed `Z_strip_cl` avoided on the patch cores)! -/
theorem swFinalGroupA0B5_realWallAlign_preserving_stripAndRooms
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2} {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hCollar : SwFinalGroupA3CollarFields Sel R_src u δ ε_p)
    (hC_inj : ∀ x, Set.InjOn (C x).disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (hC_punc_lower : ∀ x, Disjoint
      ((C x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
        ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
      (S1.T x.1.1).stage.toThickened.thickening)
    (W_base : SwFinalGroupFPosIdx Sel → Set M) {Z_out_env : Set M} (hZout_cl : IsClosed Z_out_env)
    (hW_open : ∀ x, IsOpen (W_base x)) (hW_pw : Pairwise (Disjoint on W_base))
    (hW_sub : ∀ x, W_base x ⊆ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_out_env x)
    (hC_W : ∀ x, swFinalBasePunc C u δ x ⊆ W_base x)
    {S_strip Z_strip_cl : Set M} (hZstrip_cl : IsClosed Z_strip_cl) (hS_sub : S_strip ⊆ Z_strip_cl)
    (hC_strip : ∀ x, Disjoint (swFinalBasePunc C u δ x) S_strip)
    (D : SwFinalGroupFPosIdx Sel → SwFinalA0CWallPatchData Qv.Q.S.κ)
    (hD : ∀ x : SwFinalGroupFPosIdx Sel,
      SwFinalA0CWallPatchSpec (Qv := Qv) (C x) (R_src x) (u x) (δ x) (ε_p x) (D x))
    (hPatch_not_Zstrip : ∀ x (i : Fin (D x).m) (u' : ClosedD2),
      u'.1 ∈ Metric.closedBall ((D x).w i) ((D x).R_out i) → (C x).disc.core u' ∉ Z_strip_cl) :
    ∃ C' : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1),
      SwFinal98BV3BBaseWall sep Sel C' R_src u δ ε_p ∧
      SwFinal98BInstAPack sep Sel R CA_ext CB_ext C' R_src u δ ε_p ∧
      (∀ x (u' : ClosedD2), (C' x).disc.core u' = (C x).disc.core u') ∧
      (∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
        (C' x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) =
          (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))) ∧
      (∀ x, swFinalBasePunc C' u δ x ⊆ W_base x) ∧
      (∀ x, Disjoint (swFinalBasePunc C' u δ x) S_strip) := by
  classical
  have hOne (x : SwFinalGroupFPosIdx Sel) :
      ∃ C' : SmoothCap4D (extra05E_sub25_parBdry x.1),
        (∀ u' : ClosedD2, C'.disc.core u' = (C x).disc.core u') ∧
        (∀ (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
          C'.disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) =
            (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))) ∧
        Set.InjOn C'.disc.extMap
          (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}) ∧
        Disjoint (C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
            ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
          (S1.T x.1.1).stage.toThickened.thickening ∧
        (C'.disc.framing '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} ⊆ W_base x) ∧
        Disjoint (C'.disc.framing '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}) S_strip ∧
        (∀ i u', u' ∈ closedBall ((D x).w i) ((D x).r_bad i) → ∀ v : ClosedD2,
          ∃ n : ClosedD2, C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) =
            swCaseAAltRealWallChart Qv ((D x).l_of i) ((D x).θ_of i) ((D x).θ₀_of i) ((D x).e_of i)
              (WithLp.toLp 2 ![(D x).ru_of i u', (D x).ww_of i u', n.1 0, n.1 1])) ∧
        (∀ u' : Euc 2, ‖u'‖ < 1 → (∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u' - u x j‖) →
          (∀ i : Fin (D x).m, u' ∉ closedBall ((D x).w i) ((D x).r_bad i)) →
          ∀ v : ClosedD2, C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) := by
    let Dx := D x; let hDx := hD x
    let E_punc : Set (Euc 2) := {u' : Euc 2 | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖u' - u x j‖}
    have hEpunc_cl : IsClosed E_punc := by
      rw [show E_punc = ⋂ j, {u' : Euc 2 | δ x j ≤ ‖u' - u x j‖} by ext; simp [E_punc]]
      exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    have hSub_punc (i : Fin Dx.m) : Metric.closedBall (Dx.w i) (Dx.R_bad i) ⊆ E_punc := fun u' hu' j => by
      have hle : ‖u' - Dx.w i‖ ≤ Dx.R_bad i := by simpa [mem_closedBall, dist_eq_norm] using hu'
      have htri := norm_sub_le_norm_sub_add_norm_sub (Dx.w i) u' (u x j); rw [norm_sub_rev (Dx.w i) u'] at htri
      nlinarith [hDx.hw_avoid_col i j, hCollar.hδ0 x j, hCollar.hε0 x j]
    let Z_avoid : Set M := ((S1.T x.1.1).stage.toThickened.thickening ∪ (W_base x)ᶜ) ∪ Z_strip_cl
    have hZ_core (i : Fin Dx.m) (u' : ClosedD2) (hu' : u'.1 ∈ closedBall (Dx.w i) (Dx.R_out i)) :
        (C x).disc.core u' ∉ Z_avoid := by
      have hu'_le : ‖u'.1 - Dx.w i‖ ≤ Dx.R_out i := by simpa [mem_closedBall, dist_eq_norm] using hu'
      have hu'_lt1 : ‖u'.1‖ < 1 := by
        have htri := norm_add_le (u'.1 - Dx.w i) (Dx.w i); rw [sub_add_cancel] at htri
        linarith [hDx.hoB i, hDx.hw_in i, hCollar.hRsrc1 x]
      have hu'_E := hSub_punc i (Metric.closedBall_subset_closedBall (hDx.hoB i).le hu')
      rintro ((hT | hW) | hZ)
      · exact Set.disjoint_left.mp (hC_punc_lower x)
          ⟨(u', ⟨0, mem_closedBall_self zero_le_one⟩), ⟨mem_ball_zero_iff.mpr hu'_lt1, hu'_E⟩, rfl⟩ hT
      · exact hW (hC_W x ⟨(u', ⟨0, mem_closedBall_self zero_le_one⟩), hu'_E, rfl⟩)
      · exact hPatch_not_Zstrip x i u' hu' hZ
    have hReg (i : Fin Dx.m) := swFinalA0C_shiftedRealWallChart_regular_embedding Qv hLift
      hFull.cornerChart_imgBall_pairwise_disjoint (Dx.l_of i) (θ₀ := Dx.θ₀_of i)
      (hDx.hθ_of i) (hDx.he0_of i) (hDx.he_of i) (hDx.hεn0 i) (hDx.hrn0 i)
      Metric.isOpen_ball (Dx.ru_of i) (Dx.ww_of i) (Dx.g₀_of i) (Dx.g₁_of i)
      (hDx.hΦ2_cd i) (hDx.hΦ2_bij i) (hDx.hΦ2_inj i) (hDx.hg₀_cd i) (hDx.hg₁_cd i) (hDx.hbox i)
    obtain ⟨C', sgn_n, ε', hsgn, hε', hcore', halign', hcol', hZ', hout', hexact', hinj'⟩ :=
      swFinalA0C_multiPatch_localReframe_exactOutside Qv.Q.S.isClosed_obstacleW (C x) hEpunc_cl (hC_inj x)
        (hCollar.hRsrc1 x) (bdyV2_v6StepDKbB_isClosed Qv)
        (((S1.T x.1.1).stage.toThickened.isCompact_thickening.isClosed.union (hW_open x).isClosed_compl).union hZstrip_cl)
        Dx.m Dx.w Dx.r_bad Dx.R_mid Dx.R_out Dx.R_bad hDx.hr0 hDx.hrM hDx.hMo hDx.hoB hDx.hw_in hSub_punc hDx.hw_disj
        (fun i => {z : Euc4 | euc4FstCLM z ∈ Metric.ball (Dx.w i) (Dx.R_out i) ∧ ‖euc4SndCLM z‖ < Dx.r_n i})
        (fun i => swFinalA0CShiftedRealWallChart Qv (Dx.l_of i) (Dx.θ_of i) (Dx.θ₀_of i) (Dx.e_of i) (Dx.ε_n i)
          (Dx.ru_of i) (Dx.ww_of i) (Dx.g₀_of i) (Dx.g₁_of i))
        (fun i => (hReg i).1) (fun i => (hReg i).2.1) (fun i => (hReg i).2.2.1) (fun i => (hReg i).2.2.2.1)
        (fun i u' hu' => (hReg i).2.2.2.2 u' (by simpa [Metric.mem_ball, dist_eq_norm] using hu'))
        hDx.hcore_eq hDx.hwall_collar hZ_core
    refine ⟨C', hcore', ?_, hinj', ?_, ?_, ?_, ?_, ?_⟩
    · intro j q; refine hexact' _ fun i => ?_; rw [a0b5a_fst]
      have hq1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
      have htri := norm_sub_le_norm_sub_add_norm_sub (Dx.w i) (u x j + δ x j • q.1.1.1) (u x j)
      rw [norm_sub_rev (Dx.w i) (u x j + δ x j • q.1.1.1), add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (hCollar.hδ0 x j).le, hq1, mul_one] at htri
      nlinarith [hDx.hw_avoid_col i j, hCollar.hδ0 x j, hCollar.hε0 x j]
    · rw [Set.disjoint_left]; rintro _ ⟨p, ⟨hpO, hpE⟩, rfl⟩ hT
      by_cases hex : ∃ i : Fin Dx.m, ‖p.1.1 - Dx.w i‖ < Dx.R_mid i
      · rcases hex with ⟨i, hi⟩
        exact hZ' i p.1 (by rw [mem_closedBall, dist_eq_norm]; exact (hi.trans (hDx.hMo i)).le) p.2 (Or.inl (Or.inl hT))
      · push Not at hex; obtain ⟨v', hv'⟩ := hout' p.1 hex p.2; rw [hv'] at hT
        exact Set.disjoint_left.mp (hC_punc_lower x) ⟨(p.1, v'), ⟨hpO, hpE⟩, rfl⟩ hT
    · rintro _ ⟨p, hpE, rfl⟩
      by_cases hex : ∃ i : Fin Dx.m, ‖p.1.1 - Dx.w i‖ < Dx.R_mid i
      · rcases hex with ⟨i, hi⟩
        by_contra hW; exact hZ' i p.1 (by rw [mem_closedBall, dist_eq_norm]; exact (hi.trans (hDx.hMo i)).le) p.2 (Or.inl (Or.inr hW))
      · push Not at hex; obtain ⟨v', hv'⟩ := hout' p.1 hex p.2; rw [hv']
        exact hC_W x ⟨(p.1, v'), hpE, rfl⟩
    · rw [Set.disjoint_left]; rintro _ ⟨p, hpE, rfl⟩ hS
      by_cases hex : ∃ i : Fin Dx.m, ‖p.1.1 - Dx.w i‖ < Dx.R_mid i
      · rcases hex with ⟨i, hi⟩
        exact hZ' i p.1 (by rw [mem_closedBall, dist_eq_norm]; exact (hi.trans (hDx.hMo i)).le) p.2 (Or.inr (hS_sub hS))
      · push Not at hex; obtain ⟨v', hv'⟩ := hout' p.1 hex p.2; rw [hv'] at hS
        exact Set.disjoint_left.mp (hC_strip x) ⟨(p.1, v'), hpE, rfl⟩ hS
    · intro i u' hu' v
      have hu'_lt1 : ‖u'‖ < 1 := by
        have htri := norm_add_le (u' - Dx.w i) (Dx.w i); rw [sub_add_cancel] at htri
        linarith [show ‖u' - Dx.w i‖ ≤ Dx.r_bad i by simpa [mem_closedBall, dist_eq_norm] using hu',
          hDx.hrM i, hDx.hMo i, hDx.hoB i, hDx.hw_in i, hCollar.hRsrc1 x]
      let uD : ClosedD2 := ⟨u', mem_closedBall_zero_iff.mpr hu'_lt1.le⟩
      let n_vec : Euc 2 := WithLp.toLp 2 ![Dx.g₀_of i u' + Dx.ε_n i * (sgn_n i * (ε' i * v.1 0)),
        Dx.g₁_of i u' + Dx.ε_n i * (ε' i * v.1 1)]
      have hn_mem : n_vec ∈ ClosedD2 := by
        rw [mem_closedBall_zero_iff]
        let g_vec : Euc 2 := WithLp.toLp 2 ![Dx.g₀_of i u', Dx.g₁_of i u']
        let d_vec : Euc 2 := WithLp.toLp 2 ![sgn_n i * (ε' i * v.1 0), ε' i * v.1 1]
        have hsplit : n_vec = g_vec + Dx.ε_n i • d_vec := by ext k; fin_cases k <;> simp [n_vec, g_vec, d_vec]
        have hd_le1 : ‖d_vec‖ ≤ 1 := by
          have hsq : ‖d_vec‖ ^ 2 = (ε' i) ^ 2 * ‖v.1‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
            simp only [d_vec, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
            have hs : (sgn_n i) ^ 2 = 1 := by rcases hsgn i with h | h <;> rw [h] <;> norm_num
            nlinarith [sq_nonneg (ε' i * v.1 0)]
          have hε2 : (ε' i) ^ 2 ≤ 1 := by nlinarith [(hε' i).1, (hε' i).2]
          have hv2 : ‖v.1‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1]
          nlinarith [norm_nonneg d_vec, sq_nonneg (ε' i), sq_nonneg ‖v.1‖]
        rw [hsplit]
        calc ‖g_vec + Dx.ε_n i • d_vec‖ ≤ ‖g_vec‖ + ‖Dx.ε_n i • d_vec‖ := norm_add_le _ _
          _ = ‖g_vec‖ + Dx.ε_n i * ‖d_vec‖ := by rw [norm_smul, Real.norm_of_nonneg (hDx.hεn0 i).le]
          _ ≤ ‖g_vec‖ + Dx.ε_n i := by nlinarith [hDx.hεn0 i]
          _ ≤ 1 := hDx.hg_norm i u' hu'
      refine ⟨⟨n_vec, hn_mem⟩, ?_⟩
      have hfr := halign' i uD hu' v; rw [← C'.disc.extMap_eq (uD, v)] at hfr
      change C'.disc.extMap (handleToEuc4 (uD, v)) = _; rw [hfr]; unfold swFinalA0CShiftedRealWallChart
      apply congrArg (swCaseAAltRealWallChart Qv (Dx.l_of i) (Dx.θ_of i) (Dx.θ₀_of i) (Dx.e_of i))
      ext k; fin_cases k <;> simp [a0b5a_fst, a0b5a_snd, uD, n_vec, Dx]
    · intro u' hu'1 hu'p hu'out v
      let uD : ClosedD2 := ⟨u', mem_closedBall_zero_iff.mpr hu'1.le⟩
      by_cases hmid : ∃ i : Fin Dx.m, ‖u' - Dx.w i‖ ≤ Dx.R_mid i
      · rcases hmid with ⟨i, hi⟩
        have h1 := hcol' i uD ⟨by simpa [mem_closedBall, dist_eq_norm] using hi,
          fun hb => hu'out i (Metric.ball_subset_closedBall hb)⟩ v
        rwa [← C'.disc.extMap_eq (uD, v)] at h1
      · push Not at hmid
        obtain ⟨v', hv'⟩ := hout' uD (fun i => (hmid i).le) v
        rw [← C'.disc.extMap_eq (uD, v), ← (C x).disc.extMap_eq (uD, v')] at hv'
        change C'.disc.extMap (handleToEuc4 (uD, v)) ∉ v6StepDKbB Qv
        rw [hv']; exact hDx.hOutside_C u' hu'1 hu'p (fun i => (hmid i).le) v'
  choose C' hSpec using hOne
  have hSub (x : SwFinalGroupFPosIdx Sel) (i : Fin (D x).m) {u' : Euc 2}
      (hu' : u' ∈ Metric.closedBall ((D x).w i) ((D x).r_bad i)) : u' ∈ Metric.ball ((D x).w i) ((D x).R_out i) :=
    Metric.closedBall_subset_ball (((hD x).hrM i).trans ((hD x).hMo i)) hu'
  have hWall : SwFinal98BV3BBaseWall sep Sel C' R_src u δ ε_p :=
    swFinal98B_v3bBaseWall_of_realWallChartPatches hFull.cornerChart_imgBall_pairwise_disjoint hCollar
      (fun x => (D x).m) (fun x => (D x).w) (fun x => (D x).r_bad) (fun x => (D x).R_bad)
      (fun x => (hD x).hr0) (fun x i => ((hD x).hrM i).trans (((hD x).hMo i).trans ((hD x).hoB i)))
      (fun x => (hD x).hw_in) (fun x => (hD x).hw_disj) (fun x => (hD x).hw_avoid_col)
      (fun x => (D x).l_of) (fun x => (D x).θ_of) (fun x => (D x).θ₀_of) (fun x => (D x).e_of)
      (fun x => (hD x).hθ_of) (fun x => (hD x).he_of) (fun x => (D x).ru_of) (fun x => (D x).ww_of)
      (fun x i u' hu' => ((hD x).hbox i u' (hSub x i hu')).1)
      (fun x i u' hu' => ((hD x).hbox i u' (hSub x i hu')).2.1.le)
      (fun x i u' hu' => ((hD x).hbox i u' (hSub x i hu')).2.2.1.le)
      (fun x => (hSpec x).2.2.2.2.2.2.1) (fun x => (hD x).hBad_conv) (fun x => (hSpec x).2.2.2.2.2.2.2)
  have hInstA : SwFinal98BInstAPack sep Sel R CA_ext CB_ext C' R_src u δ ε_p :=
    (swFinalGroupA6_instAPack_of_baseRoom_decomp hFull h04A hZout_cl hCollar
      (fun x => (hSpec x).2.2.1) (fun x => (hSpec x).2.2.2.1) hWall
      (fun x y hxy => (hW_pw hxy).mono (hSpec x).2.2.2.2.1 (hSpec y).2.2.2.2.1)
      (fun x m hm => Or.inl (hW_sub x ((hSpec x).2.2.2.2.1 hm)))).2.2
  exact ⟨C', hWall, hInstA, fun x => (hSpec x).1, fun x => (hSpec x).2.1,
    fun x => (hSpec x).2.2.2.2.1, fun x => (hSpec x).2.2.2.2.2.1⟩

end WallShrinkAndAlign

#print axioms Poincare4DModern.Core.swFinalGroupA0B5_isOpen_image_of_contMDiffOn_bij
#print axioms Poincare4DModern.Core.swFinalGroupA0B5_shrink_outside_wallPatches
#print axioms Poincare4DModern.Core.swFinalGroupA0B5_realWallAlign_preserving_stripAndRooms

end Poincare4DModern.Core
