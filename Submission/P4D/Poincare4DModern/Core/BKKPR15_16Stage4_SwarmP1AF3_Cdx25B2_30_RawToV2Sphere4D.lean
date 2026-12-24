import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_29_RawStereoInputs4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Pointwise V2 construction from a localized unpunctured sphere and
its two-dimensional stereographic charts. All ambient cap existence,
full frame matching, shell clearance, signed pairings and V2 arrival
fields are outputs, rather than assumptions. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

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
  {Z_body : Set M} {k : Qv.Q.S.κ}

theorem cdx25B2_v2_from_raw_and_stereo
    (hZ : IsClosed Z_body)
    (L : Cdx25B2RawSphereData (η_sixth := s31sSixthCapRadius η_fill) Qv hLift S1 sep Z_body k)
    (T : Cdx25B2StereoChartData L.ε_punc L.r₀ L.γ_punc) :
    Nonempty (S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k) := by
  let Fstr := (S1.B.base k).F (S1.ρ k) ∘ L.Φ_str.toEquiv
  let A : Set (Euc 2) := {u | ‖u‖ ≤ 1 ∧
    ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u-(S1.C k).u j‖}
  let R := 1+L.ε_punc
  have hR : 1 < R := by dsimp [R]; linarith [L.hε_pos]
  have hA : IsCompact A := (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
    ((isClosed_le continuous_norm continuous_const).inter
      (by
        have hEach (j : Fin (S1.C k).g) : IsClosed
            {u : Euc 2 | (S1.δ k).1 j ≤ ‖u-(S1.C k).u j‖} :=
          isClosed_le continuous_const (continuous_id.sub continuous_const).norm
        have he : {u : Euc 2 | ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u-(S1.C k).u j‖} =
            ⋂ j : Fin (S1.C k).g, {u : Euc 2 | (S1.δ k).1 j ≤ ‖u-(S1.C k).u j‖} := by
          ext u; simp
        change IsClosed {u : Euc 2 | ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u-(S1.C k).u j‖}
        rw [he]
        exact isClosed_iInter hEach))
    (fun _ hu => mem_closedBall_zero_iff.mpr hu.1)
  have hAx : L.x_hit.1 ∈ A := ⟨by linarith [L.hx_inner],fun j => (L.hx_ret j).le⟩
  have hSub (u v : Euc 2) (hu : u ∈ A) (hv : ‖v‖ ≤ 1+2*L.ε_punc) :
      euc2ProdToEuc4 (u,v) ∈ L.U_ret := L.hUret_sub ⟨(u,v),⟨hu,mem_closedBall_zero_iff.mpr hv⟩,rfl⟩
  have hCore (v : Euc 2) (hv : ‖v‖ ≤ 1+2*L.ε_punc) :
      euc2ProdToEuc4 (L.x_hit.1,v) ∈ L.U_ret ∧
      L.S_fin.extMap (L.γ_punc v,0) = Fstr (euc2ProdToEuc4 (L.x_hit.1,v)) := by
    refine ⟨hSub _ _ hAx hv,?_⟩
    let q : SphereS2 := ⟨L.γ_punc v,mem_sphere_zero_iff_norm.mpr
      (L.hγ_sphere v (by linarith [L.hε_pos]))⟩
    change L.S_fin.extMap (q.1,0) = _
    rw [L.S_fin.extMap_eq q ⟨0,mem_closedBall_self zero_le_one⟩]
    exact L.hγ_core_eq v hv
  obtain ⟨d,J,H,n,hd,hJ,hJsub,hHcd,hHbij,hHcore,hHinner,hHouter,hHrange,hn0,hncd,hnb,
      ⟨Vn,hVn,hVn0,hVncd⟩⟩ :=
    cdx25B2_neck_exact_frame_patch L.S_fin L.hReg
      (by linarith [T.ha,L.hε_pos] : 0 < T.a) T.hab T.hb
      (by linarith [L.hε_pos] : 1+2*L.ε_punc < 1+(5/2)*L.ε_punc)
      L.hγ_cd L.hγ_sphere L.hγ_imm Fstr L.x_hit.1 L.hUret_open L.hFstr_cd
      L.hFstr_bij L.hFstr_inj hCore
  obtain ⟨d₀,W,F,hd₀,hW,hWsub,hFcd,hFbij,hFRange,hFcore,hFinner,hFBdy⟩ :=
    cdx25B2_glue_puncture_frame L.S_fin L.hReg T.σ L.γ_punc T.hI T.hO T.hIO
      T.hσ_cd T.hσ_sphere T.hσ_imm T.v T.hv_cd T.hv_bij hd T.hV T.hOverlap T.hBdy
      H n hJ hJsub hHcd hHbij hHrange hHcore Fstr L.x_hit.1 hHinner hHouter hn0 hnb
      hVn hVn0 hVncd
  let σ : ClosedD2 → SphereS2 := fun u =>
    ⟨T.σ u.1,mem_sphere_zero_iff_norm.mpr (T.hσ_sphere u.1 (T.hIO u.2))⟩
  have hσinj : Injective σ := fun u v he => Subtype.ext
    (T.hσ_inj u.2 v.2 (congrArg Subtype.val he))
  have hσrange (u : ClosedD2) : (σ u).1 ∉ L.γ_punc '' Metric.ball (0 : Euc 2) R :=
    T.hσ_range u.1 u.2
  have hσbdy (u : ClosedD2) (hu : ‖(u : Euc 2)‖ = 1) :
      (σ u).1 = L.γ_punc (R • u.1) := by
    have hB := T.hBdy u.1 hu
    change T.σ u.1 = L.γ_punc (R • u.1)
    rw [(T.hV u.1 hB.1).2,hB.2.1]
  have hFcore' (u : ClosedD2) : F (euc2ProdToEuc4 (u.1,0)) = L.S_fin.core (σ u) := by
    rw [hFcore u.1 (mem_closedBall_zero_iff.mp u.2)]
    exact L.S_fin.extMap_eq (σ u) ⟨0,mem_closedBall_self zero_le_one⟩
  have hClear (u : Euc 2) (hu : ‖u‖ < 1) :
      F (euc2ProdToEuc4 (u,0)) ∉ Fstr '' (euc2ProdToEuc4 '' (A ×ˢ Metric.closedBall (0 : Euc 2) R)) := by
    let q : ClosedD2 := ⟨u,mem_closedBall_zero_iff.mpr hu.le⟩
    rintro ⟨_,⟨⟨p,v⟩,⟨hp,hv⟩,rfl⟩,he⟩
    have hvR := mem_closedBall_zero_iff.mp hv
    have hg := L.hRet_graph_iff (σ q) p v hp.1 hp.2 (by dsimp [R] at hvR; linarith [L.hε_pos])
      ((hFcore' q).symm.trans he.symm)
    exact cdx25B2_puncture_interior_avoids_closed_patch σ hσinj L.γ_punc
      (zero_lt_one.trans hR) hσrange hσbdy q hu v hvR hg.2
  let d₁ := min d₀ (L.r_str_box/4)
  have hd₁ : 0 < d₁ := lt_min hd₀ (div_pos L.hr_str_pos (by norm_num))
  have hWsub' : euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc 2) 1 ×ˢ
      Metric.closedBall (0 : Euc 2) d₁) ⊆ W :=
    (Set.image_mono (Set.prod_mono Subset.rfl (Metric.closedBall_subset_closedBall (min_le_left _ _)))).trans hWsub
  have hBox (u : Euc 2) (hu : u ∈ Metric.closedBall L.x_hit.1 (L.r_str_box/4)) : u ∈ A := by
    have h := L.hBox_ret u (Metric.closedBall_subset_closedBall (by linarith [L.hr_str_pos]) hu)
    exact ⟨h.1.le,fun j => (h.2 j).le⟩
  have hTail (u w : Euc 2) (hu : T.a_tail ≤ ‖u‖) (hu' : ‖u‖ < 1) (hw : ‖w‖ ≤ d₁) :
      ∃ z : Euc4, z ∈ L.U_ret ∧ R < ‖(euc4ToEuc2Prod z).2‖ ∧
        F (euc2ProdToEuc4 (u,w)) = Fstr z := by
    have h := T.hTail u hu hu'
    have hwA : L.x_hit.1+w ∈ A := hBox _ (by
      rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left]
      exact hw.trans (min_le_right _ _))
    refine ⟨euc2ProdToEuc4 (L.x_hit.1+w,T.v u),hSub _ _ hwA
      (by linarith [h.2.2,T.hab,T.hb]),?_,?_⟩
    · rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact h.2.1
    · exact hFinner u w hu'.le h.1 h.2.2 (hw.trans (min_le_left _ _))
  obtain ⟨ρ,b,D,hρ,hρbox,hb,hFr,hDc,hRange,hOpen,hRet⟩ :=
    cdx25B2_exact_puncture_cap L.S_fin F hW hd₁ hWsub' hFcd hFbij hFRange Fstr
      L.hFstr_cd.continuousOn L.hFstr_inj A hA L.x_hit.1 hR
      (div_pos L.hr_str_pos (by norm_num)) hBox
      ((Set.image_mono (Set.prod_mono Subset.rfl
        (Metric.closedBall_subset_closedBall (by dsimp [R]; linarith [L.hε_pos])))).trans L.hUret_sub)
      (fun u w hu hw => hFBdy u w hu (hw.trans (min_le_left _ _))) hClear T.ha_tail_pos T.ha_tail_lt hTail
  have hDcore (u : ClosedD2) : D.disc.core u = L.S_fin.core (σ u) := (hDc u).trans (hFcore' u)
  have hDcoreRange : Set.range D.disc.core ⊆ Set.range L.S_fin.core := by
    rintro _ ⟨u,rfl⟩
    exact ⟨σ u,(hDcore u).symm⟩
  have hDP := cdx25B2_puncture_dp_in_balls L.S_fin D σ hσinj hDcore L.hDP_in_sheets
    (fun s u v he hv => T.hMem s u v (congrArg Subtype.val he) hv)
    (fun s => Metric.ball_subset_closedBall.trans (T.hHalf s))
  obtain ⟨TB⟩ := cdx25B2_puncture_twoBall (Th := cdx25B2_threshold_to_s32 L.Th)
    L.S_fin D σ hDcore L.r₀ L.hr₀_pos L.hr₀_le L.o_s L.ho_pos L.ho_lt
    L.hSheet_core_eq L.hSheet_hits_only T.c_s T.R_s T.δ_s T.φ_s T.hR T.hδ T.hHalf
    T.hDisj T.hφ_cd T.hφ_bij T.hφ_inj T.hφ_image T.hφ_image_open
    (fun s u v hu hv => Subtype.ext (T.hParam s u v hu hv))
    (fun s u v he hv => T.hMem s u v (congrArg Subtype.val he) hv)
  have hStage (l : Qv.Q.S.κ) :
      Disjoint (Set.range D.disc.framing) (S1.T l).stage.toThickened.thickening := by
    by_cases hl : l = k
    · subst l
      rw [S1.stage1_thickening_eq]
      refine Disjoint.union_right ?_ (disjoint_iUnion_right.mpr fun j => (L.hFraming_disj_ownTori j).mono_left hRange)
      rw [← L.hFstr_ret_img]
      exact hRet
    · exact (L.hFraming_disj_foreignStage1 l hl).mono_left hRange
  let Gm : S32CSub25PuncturedDualSphereGeom Qv hLift S1 sep Z_body k
      (cdx25B2_threshold_to_s32 L.Th) := {
    x_hit := L.x_hit, hx_inner := L.hx_inner, hx_ret := L.hx_ret
    Φ_str := L.Φ_str, hΦ_snd := L.hΦ_snd
    r_str_box := L.r_str_box, hr_str_pos := L.hr_str_pos
    hΦ_fix_out := L.hΦ_fix_out, hBox_ret := L.hBox_ret
    ρ_punc := ρ, ε_punc := L.ε_punc, hρ_pos := hρ, hρ_lt_box := by linarith [L.hr_str_pos]
    hε_pos := L.hε_pos, hε_lt := L.hε_lt
    hFstr_open_dom := ⟨L.U_ret,L.hUret_open,L.hUret_sub,L.hFstr_cd,L.hFstr_bij,L.hFstr_inj⟩
    b_punc := b, hb_punc_eq := hb, D_sph := D
    hOpen_disj_innerShell := hOpen.mono_right (Set.image_mono (Set.image_mono
      (Set.prod_mono Subset.rfl (fun _ hv => mem_closedBall_zero_iff.mpr hv.2))))
    hFin := cdx25B2_puncture_finDP L.S_fin D σ hσinj hDcore L.hFinDP
    hFraming_sub := hRange.trans L.hFraming_sub
    hFraming_disj_stage1 := hStage
    hFraming_disj_body := L.hFraming_disj_body.mono_left hRange
    hFraming_disj_localFill := fun l j h => (L.hFraming_disj_localFill l j h).mono_left hRange
    hFraming_disj_collar := fun l => (L.hFraming_disj_collar l).mono_left hRange
    hCore_clear_capBdy := fun m => (L.hCore_clear_capBdy m).mono_left hDcoreRange
    hCore_clear_neckSlab := fun m => (L.hCore_clear_neckSlab m).mono_left hDcoreRange
    twoBall := TB }
  have hLocal : Disjoint (Set.range L.S_fin.framing) (s2bLocalFillGropeUnion S1) := by
    refine Disjoint.mono_right (s31s_localFillGropeUnion_subset_closedBalls S1) ?_
    unfold s31sLocalFillClosedBalls
    exact disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun j =>
      disjoint_iUnion_right.mpr fun h => L.hFraming_disj_localFill l j h
  apply cdx25B2_sphereV2_of_geometry hZ Gm hDP
  intro v hv
  have hv' : ‖v‖ ≤ 1+2*L.ε_punc := by change ‖v‖ ≤ 1+L.ε_punc at hv; linarith [L.hε_pos]
  refine ⟨L.hγ_in_imgOpenBall v hv',?_⟩
  let q : SphereS2 := ⟨L.γ_punc v,mem_sphere_zero_iff_norm.mpr
    (L.hγ_sphere v (by linarith [L.hε_pos]))⟩
  change Fstr (euc2ProdToEuc4 (L.x_hit.1,v)) ∉ _
  have he : L.S_fin.core q = Fstr (euc2ProdToEuc4 (L.x_hit.1,v)) := L.hγ_core_eq v hv'
  rw [← he]
  exact cdx25B2_neck_centerline_clear (sep := sep) (k := k) L.S_fin L.hFraming_disj_body
    L.hFraming_disj_foreignStage1 L.hFraming_disj_ownTori L.hFraming_disj_collar hLocal
    L.hCore_clear_neckSlab (fun m q v he => by obtain ⟨s,u,_,hq⟩ := L.hSheet_hits_only m q v he; exact ⟨s,u,hq⟩)
    q (L.hγ_neck v (by linarith [L.hε_pos]))

/-- The remaining provider is now only a localized unpunctured sphere
and its two-dimensional spherical charts; the ambient framed cap
itself is constructed by the pointwise theorem above. -/
def Cdx25B2RawStereoPiece : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (ownProbe : S2BOwnBaseProbe Qv hLift)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe) →
      (∀ m l : Qv.Q.S.κ, m ≠ l →
        Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) →
      ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
        (Z_body : Set M),
        IsClosed Z_body →
        (∀ m : Qv.Q.S.κ, Disjoint Z_body (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) →
        (∀ k : Qv.Q.S.κ, Disjoint Z_body (S1.B.swarmRetainedBase S1.ρ k)) →
        ∀ k : Qv.Q.S.κ,
          ∃ L : Cdx25B2RawSphereData (η_sixth := s31sSixthCapRadius η_fill) Qv hLift S1 sep Z_body k,
            Nonempty (Cdx25B2StereoChartData L.ε_punc L.r₀ L.γ_punc)

theorem cdx25B2_dualSpherePieceV2_of_raw_stereo
    (h : Cdx25B2RawStereoPiece) : S31CSub25DualSpherePieceV2 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps own S1 hOwn hRet sep Z hZ hExact hRetZ k
  obtain ⟨L,⟨T⟩⟩ := h η_fill Qv hLift hFull outCaps own S1 hOwn hRet sep Z hZ hExact hRetZ k
  exact cdx25B2_v2_from_raw_and_stereo hZ L T

#print axioms cdx25B2_v2_from_raw_and_stereo
#print axioms cdx25B2_dualSpherePieceV2_of_raw_stereo
end Poincare4DModern.Core
