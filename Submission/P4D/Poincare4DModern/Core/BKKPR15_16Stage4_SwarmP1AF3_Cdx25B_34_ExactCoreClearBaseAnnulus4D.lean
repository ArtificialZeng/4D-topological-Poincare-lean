import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_33_RelativeBaseAnnulus4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_26_SeamToSphereBaseAnnulus4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_37_ArrivalGermRelativeChart4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Instantiate the relative annulus at an actual Stage-1 seam and actual
V2 sphere. All Round-1 exact dual cores, including the own neck/slab,
are removed simultaneously. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private r2b_seam_radial_room from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B3A_Stage1SeamAndPathCaps4D
open private r2b_exactNeckAndSlab_subset_imgBall r2b_exactNeckAndSlab_isCompact from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_08B_ChildATubeClearAndEnv4D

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
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

def cdx25B_baseAnnulusFixedObs
    (Body : Extra05ESub25BodyData G) (k : Qv.Q.S.κ) : Set M :=
  (((stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ y, (Body.branch y).bodyEnv) ∪
      ⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core) ∪
      ⋃ m : {m : Qv.Q.S.κ // m ≠ k}, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m.1)

lemma cdx25B_baseAnnulusFixedObs_closed
    (Body : Extra05ESub25BodyData G) (k : Qv.Q.S.κ)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift) :
    IsClosed (cdx25B_baseAnnulusFixedObs Body k) := by
  have hA : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core) :=
    ((extra05E_sep_MA1_lf sep).subset fun m => (sep.M_A1 m).disc.range_core_subset).isClosed_iUnion
      (fun m => (isCompact_range (sep.M_A1 m).disc.core.continuous).isClosed)
  have hB : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (sep.M_B1 m).disc.core) :=
    ((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
      (fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)
  have hNS : IsClosed (⋃ m : {m : Qv.Q.S.κ // m ≠ k}, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m.1) :=
    ((hFull.cornerChart_lf.subset (r2b_exactNeckAndSlab_subset_imgBall Qv)).comp_injective Subtype.val_injective).isClosed_iUnion
      (fun m => (r2b_exactNeckAndSlab_isCompact Qv m.1).isClosed)
  unfold cdx25B_baseAnnulusFixedObs
  rw [Set.iUnion_union_distrib]
  exact ((Qv.Q.S.isClosed_obstacleW.union (r2b_bodyEnv_union_isClosed Body)).union (hA.union hB)).union hNS

lemma cdx25B_baseAnnulusFixedObs_clear
    (Body : Extra05ESub25BodyData G) (k : Qv.Q.S.κ)
    (hRetNS : ∀ m : Qv.Q.S.κ, m ≠ k →
      Disjoint (S1.B.swarmRetainedBase S1.ρ k) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) :
    Disjoint (S1.B.swarmRetainedBase S1.ρ k) (cdx25B_baseAnnulusFixedObs Body k) := by
  unfold cdx25B_baseAnnulusFixedObs
  refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_) ?_
  · exact ((S1.B.base k).chartOK (S1.ρ k)).2.2.2.2.2.1
  · exact (cdx25B_body_union_clear_retBase Body k).symm
  · exact disjoint_iUnion_right.mpr (fun m => sep.hM1_clear_retBase m k)
  · exact disjoint_iUnion_right.mpr (fun m => hRetNS m.1 m.2)

set_option maxHeartbeats 1200000 in
theorem cdx25B_exactCore_clear_base_annulus_of_strict_patch
    (Body : Extra05ESub25BodyData G) (k : Qv.Q.S.κ)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
      (⋃ y, (Body.branch y).bodyEnv) k)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (own : S2BOwnBaseProbe Qv hLift)
    (hOwn : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) own.Z_own_probe)
    (hRetNS : ∀ m : Qv.Q.S.κ, m ≠ k →
      Disjoint (S1.B.swarmRetainedBase S1.ρ k) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (j : Fin (S1.C k).g) (z : BoundaryS1) {T : ℝ} (hT : 0 < T)
    {Zextra : Set M} (hExtra : IsClosed Zextra)
    (hExtra_clear : ∀ u v : Euc 2, u ∈ cdx25B_strictBase S1 k → ‖v‖ ≤ 1 →
      ((S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv) (euc2ProdToEuc4 (u,v)) ∉ Zextra)
    {W : Set M} (hW : IsOpen W) (hRoom : S1.B.swarmRetainedBase S1.ρ k ⊆ W)
    (hSmall : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) W) :
    ∃ (H : SmoothEucDiffeo 4) (t R : ℝ) (U : Set Euc4) (F : Euc4 → M),
      0 < t ∧ t < T ∧ 1 < R ∧ R < 1+Sph.ε_punc ∧
      IsOpen U ∧ cdx25B_annulus ⊆ U ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F U ∧
      (∀ p ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F p) ∘ F) p)) ∧
      Set.InjOn F cdx25B_annulus ∧
      (∀ q : Euc4, euc4SndCLM (H.toEquiv q) = euc4SndCLM q) ∧
      (∀ u v : Euc 2, u ∉ cdx25B_strictBase S1 k →
        H.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v)) ∧
      (∃ d : ℝ, 0 < d ∧ ∀ u v : Euc 2, u ∈ Metric.ball Sph.x_hit.1 d →
        H.toEquiv (euc2ProdToEuc4 (u,v)) = Sph.Φ_str.toEquiv (euc2ProdToEuc4 (u,v))) ∧
      (∃ d : ℝ, 0 < d ∧ ∀ u v : Euc 2,
        u ∈ Metric.ball ((S1.C k).u j+((S1.δ k).1 j+t) • z.1) d →
        H.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v)) ∧
      (∀ u : BoundaryS1, F (euc2ProdToEuc4 (u.1,0)) =
        (S1.B.base k).F (S1.ρ k)
          (euc2ProdToEuc4 ((S1.C k).u j+((S1.δ k).1 j+t) • z.1,R • u.1))) ∧
      (∀ u : BoundaryS1, F (euc2ProdToEuc4 ((3/2 : ℝ) • u.1,0)) =
        ((S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv)
          (euc2ProdToEuc4 (Sph.x_hit.1,R • u.1))) ∧
      F '' cdx25B_annulus ⊆ W ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (F '' cdx25B_annulus) ∧
      Disjoint (F '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪
          (⋃ y, (Body.branch y).bodyEnv) ∪
          (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
          (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪
            SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
      Disjoint (F '' cdx25B_annulus) Zextra ∧
      Disjoint (F '' cdx25B_annulus)
        (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
      ∃ (Ψ : SmoothEucDiffeo 2) (y d w : ℝ),
        0 < d ∧ 0 < w ∧
        Ψ.toEquiv (WithLp.toLp 2 ![-(1/4 : ℝ),y]) =
          (S1.C k).u j+((S1.δ k).1 j+t) • z.1 ∧
        Ψ.toEquiv (WithLp.toLp 2 ![(1/4 : ℝ),y]) = Sph.x_hit.1 ∧
        (∀ v : Euc4, F v =
          ((S1.B.base k).F (S1.ρ k) ∘ H.toEquiv) (cdx25B_baseAnnulusCoord Ψ y d R w v)) ∧
        ∃ e_band : ℝ, 0 < e_band ∧ 1 < R-e_band ∧ R+2*e_band < 1+Sph.ε_punc ∧
          ∀ p : Euc 2, |p 0| ≤ 1/4+d → |p 1-y| ≤ d →
            ∀ v : Euc 2, R-e_band ≤ ‖v‖ → ‖v‖ ≤ R+e_band →
              let q := ((S1.B.base k).F (S1.ρ k) ∘ H.toEquiv) (euc2ProdToEuc4 (Ψ.toEquiv p,v))
              Ψ.toEquiv p ∈ cdx25B_strictBase S1 k ∧
              q ∉ (((cdx25B_baseAnnulusFixedObs Body k ∪ Wᶜ) ∪ Zextra) ∪
                ⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
                  SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ∧
              q ∉ Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
  obtain ⟨H,C,x,e,d₁,hC,hCsub,hHfixC,he,hele,hd₁,hxs,hxb,hHsnd,hHfix,hneck,hArrival⟩ :=
    cdx25B_relative_arrival_germ_chart own hOwn k Sph
  let b := Sph.x_hit.1
  have hb : b ∈ cdx25B_strictBase S1 k := ⟨Sph.hx_inner.trans (by norm_num),Sph.hx_ret⟩
  have hbx : b ≠ x := Ne.symm hxb
  obtain ⟨t₀raw,ht₀raw,hroom⟩ := r2b_seam_radial_room Qv hLift S1 k j z
  let seam := (S1.C k).u j+(S1.δ k).1 j • z.1
  have hseam : seam ∉ cdx25B_strictBase S1 k := by
    intro h
    have hn : ‖seam-(S1.C k).u j‖ = (S1.δ k).1 j := by
      dsimp only [seam]
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ((S1.δ k).2 j).1.le,
        norm_eq_one_of_boundaryS1 z,mul_one]
    exact (lt_irrefl _) (hn ▸ h.2 j)
  obtain ⟨q,hq,hqsub⟩ := Metric.isOpen_iff.mp hC.isClosed.isOpen_compl seam
    (show seam ∉ C from fun h => hseam (hCsub h))
  let t₀ := min t₀raw q
  have ht₀ : 0 < t₀ := lt_min ht₀raw hq
  let m := (1/2 : ℝ)-‖(S1.C k).u j‖-(S1.δ k).1 j
  let n := ‖b-(S1.C k).u j‖-(S1.δ k).1 j
  let p := ‖x-(S1.C k).u j‖-(S1.δ k).1 j
  have hm : 0 < m := by dsimp [m]; linarith [(S1.C k).size_half (S1.δ k) j]
  have hn : 0 < n := sub_pos.mpr (hb.2 j)
  have hp : 0 < p := sub_pos.mpr (hxs.2 j)
  let t := min (t₀/2) (min (T/2) (min (m/2) (min (n/2) (p/2))))
  have ht : 0 < t := lt_min (half_pos ht₀) (lt_min (half_pos hT)
    (lt_min (half_pos hm) (lt_min (half_pos hn) (half_pos hp))))
  have htm : t ≤ m/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have htn : t ≤ n/2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have htp : t ≤ p/2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have htt : t < T := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have ht₀' : t ≤ t₀ := (min_le_left _ _).trans (by linarith)
  let a := (S1.C k).u j+((S1.δ k).1 j+t) • z.1
  have hac := (hroom t ht (ht₀'.trans (min_le_left _ _))).2
  have hδ := (S1.C k).size_pos (S1.δ k) j
  have hnorm : ‖((S1.δ k).1 j+t) • z.1‖ = (S1.δ k).1 j+t := by
    rw [norm_smul,Real.norm_of_nonneg (add_nonneg hδ.le ht.le),norm_eq_one_of_boundaryS1 z,mul_one]
  have ha : a ∈ cdx25B_strictBase S1 k := by
    refine ⟨?_,hac⟩
    calc ‖a‖ ≤ ‖(S1.C k).u j‖+‖((S1.δ k).1 j+t) • z.1‖ := norm_add_le _ _
      _ < 1 := by rw [hnorm]; dsimp [m] at htm hm; linarith
  have haC : a ∉ C := by
    apply hqsub
    rw [Metric.mem_ball,dist_eq_norm]
    have heq : a-seam = t • z.1 := by dsimp [a,seam]; rw [add_smul]; abel_nf
    rw [heq,norm_smul,Real.norm_of_nonneg ht.le,norm_eq_one_of_boundaryS1 z,mul_one]
    have h := (min_le_left (t₀/2) (min (T/2) (min (m/2) (min (n/2) (p/2)))))
    have htq : t₀ ≤ q := min_le_right _ _
    linarith
  obtain ⟨d₂,hd₂,hd₂sub⟩ := Metric.isOpen_iff.mp hC.isClosed.isOpen_compl a haC
  have hd : ‖a-(S1.C k).u j‖ = (S1.δ k).1 j+t := by
    dsimp only [a]; rw [add_sub_cancel_left,hnorm]
  have hab : a ≠ b := by intro heq; rw [heq] at hd; dsimp [n] at htn hn; linarith
  have hax : a ≠ x := by intro heq; rw [heq] at hd; dsimp [p] at htp hp; linarith
  let Z := (cdx25B_baseAnnulusFixedObs Body k ∪ Wᶜ) ∪ Zextra
  have hZ : IsClosed Z := ((cdx25B_baseAnnulusFixedObs_closed Body k hFull).union hW.isClosed_compl).union hExtra
  have hClear : Disjoint (S1.B.swarmRetainedBase S1.ρ k) (cdx25B_baseAnnulusFixedObs Body k ∪ Wᶜ) :=
    (cdx25B_baseAnnulusFixedObs_clear Body k hRetNS).union_right
      (Set.disjoint_left.mpr fun _ hx hy => hy (hRoom hx))
  have hClear' (u v : Euc 2) (hu : u ∈ cdx25B_strictBase S1 k) (hv : ‖v‖ ≤ 1) :
      ((S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv) (euc2ProdToEuc4 (u,v)) ∉ Z := by
    intro h
    rcases h with h | h
    · have he := cdx25B_straightening_image_retained Sph.toS31CSub25PuncturedDualSphere
      let E := {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u-(S1.C k).u j‖}
      have hm : Sph.Φ_str.toEquiv (euc2ProdToEuc4 (u,v)) ∈ euc2ProdToEuc4 '' (E ×ˢ ClosedD2) := by
        rw [← he]
        exact ⟨_,⟨(u,v),⟨⟨hu.1.le,fun j => (hu.2 j).le⟩,mem_closedBall_zero_iff.mpr hv⟩,rfl⟩,rfl⟩
      rcases hm with ⟨⟨u',v'⟩,⟨hu',hv'⟩,heq⟩
      let p : StandardHandle := (⟨u',mem_closedBall_zero_iff.mpr hu'.1⟩,⟨v',hv'⟩)
      exact Set.disjoint_left.mp hClear ⟨handleToEuc4 p,⟨p,hu'.2,rfl⟩,
        congrArg ((S1.B.base k).F (S1.ρ k)) heq⟩ h
    · exact hExtra_clear u v hu hv h
  obtain ⟨R,U,F,hR,hR',hU,hAnn,hcd,hbij,hinj,hIn,hOut,hDisjExtra,hSph,⟨Ψ,y,d,w,hd,hw,hΨA,hΨB,hFmodel,⟨e_band,he_band,hRlo,hRhi,hBand⟩⟩⟩ :=
    cdx25B_relative_lifted_base_annulus_of_strict_patch Sph.toS31CSub25PuncturedDualSphere H hHsnd hHfix he hele
      hneck hxs hab ha hb hax hbx hZ hClear'
  have hDisj := hDisjExtra.mono_right (show ((cdx25B_baseAnnulusFixedObs Body k ∪ Wᶜ) ∪
      ⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ⊆ _ from by
        rintro v ((hv|hv)|hv)
        · exact Or.inl (Or.inl (Or.inl hv))
        · exact Or.inl (Or.inr hv)
        · exact Or.inr hv)
  have hFW : F '' cdx25B_annulus ⊆ W := by
    intro v hv
    by_contra hn
    exact Set.disjoint_left.mp hDisj hv (Or.inl (Or.inl (Or.inr hn)))
  refine ⟨H,t,R,U,F,ht,htt,hR,hR'.trans_le (by linarith),hU,hAnn,hcd,hbij,hinj,hHsnd,hHfix,⟨d₁,hd₁,hArrival⟩,⟨d₂,hd₂,fun u v hu => hHfixC u v (hd₂sub hu)⟩,?_,
    fun u => ?_,hFW,hSmall.mono hFW,hDisj.mono_right ?_,
    hDisjExtra.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left)),hSph,⟨Ψ,y,d,w,hd,hw,hΨA,hΨB,hFmodel,⟨e_band,he_band,hRlo,hRhi.trans_le (by linarith),hBand⟩⟩⟩
  · intro u
    rw [hIn]
    change (S1.B.base k).F (S1.ρ k) (H.toEquiv (euc2ProdToEuc4 (a,R • u.1))) = _
    rw [hHfixC a _ haC]
  · rw [hOut]
    change (S1.B.base k).F (S1.ρ k) (H.toEquiv (euc2ProdToEuc4 (b,R • u.1))) = _
    exact congrArg ((S1.B.base k).F (S1.ρ k))
      (hArrival b _ (Metric.mem_ball_self hd₁))
  · intro v hv
    rcases hv with ((hK | hB) | hS) | hE
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hK)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hB)))))
    · exact Or.inl (Or.inr hS)
    · obtain ⟨m,hm⟩ := mem_iUnion.mp hE
      rcases hm with hA | hDual
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m,Or.inl hA⟩)))))
      · rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m)
          (sep.validMB1.hCollar m)] at hDual
        rcases hDual with hNS | ⟨w,_,hw⟩
        · by_cases hmk : m = k
          · exact Or.inr (hmk ▸ hNS)
          · left; left; left; right
            exact mem_iUnion.mpr ⟨⟨m,hmk⟩,hNS⟩
        · left; left; left; left; right
          exact mem_iUnion.mpr ⟨m,Or.inr ⟨w,hw⟩⟩
theorem cdx25B_exactCore_clear_base_annulus
    (Body : Extra05ESub25BodyData G) (k : Qv.Q.S.κ)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
      (⋃ y, (Body.branch y).bodyEnv) k)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (own : S2BOwnBaseProbe Qv hLift)
    (hOwn : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) own.Z_own_probe)
    (hRetNS : ∀ m : Qv.Q.S.κ, m ≠ k →
      Disjoint (S1.B.swarmRetainedBase S1.ρ k) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (j : Fin (S1.C k).g) (z : BoundaryS1) {T : ℝ} (hT : 0 < T)
    {W : Set M} (hW : IsOpen W) (hRoom : S1.B.swarmRetainedBase S1.ρ k ⊆ W)
    (hSmall : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) W) :
    ∃ (H : SmoothEucDiffeo 4) (t R : ℝ) (U : Set Euc4) (F : Euc4 → M),
      0 < t ∧ t < T ∧ 1 < R ∧ R < 1+Sph.ε_punc ∧
      IsOpen U ∧ cdx25B_annulus ⊆ U ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F U ∧
      (∀ p ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F p) ∘ F) p)) ∧
      Set.InjOn F cdx25B_annulus ∧
      (∀ u v : Euc 2, u ∉ cdx25B_strictBase S1 k →
        H.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v)) ∧
      (∀ u : BoundaryS1, F (euc2ProdToEuc4 (u.1,0)) =
        (S1.B.base k).F (S1.ρ k)
          (euc2ProdToEuc4 ((S1.C k).u j+((S1.δ k).1 j+t) • z.1,R • u.1))) ∧
      (∀ u : BoundaryS1, F (euc2ProdToEuc4 ((3/2 : ℝ) • u.1,0)) =
        ((S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv)
          (euc2ProdToEuc4 (Sph.x_hit.1,R • u.1))) ∧
      F '' cdx25B_annulus ⊆ W ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (F '' cdx25B_annulus) ∧
      Disjoint (F '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪
          (⋃ y, (Body.branch y).bodyEnv) ∪
          (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
          (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪
            SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
      Disjoint (F '' cdx25B_annulus)
        (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) := by
  obtain ⟨H,t,R,U,F,ht,htt,hR,hR',hU,hAnn,hcd,hbij,hinj,_,hHfix,_,_,hIn,hOut,hFW,hFs,hDisj,_,hSph,_⟩ :=
    cdx25B_exactCore_clear_base_annulus_of_strict_patch Body k Sph hFull own hOwn hRetNS j z hT
      (Zextra := ∅) isClosed_empty (by simp) hW hRoom hSmall
  exact ⟨H,t,R,U,F,ht,htt,hR,hR',hU,hAnn,hcd,hbij,hinj,hHfix,hIn,hOut,hFW,hFs,hDisj,hSph⟩

end

#print axioms cdx25B_exactCore_clear_base_annulus_of_strict_patch
#print axioms cdx25B_baseAnnulusFixedObs_closed
#print axioms cdx25B_baseAnnulusFixedObs_clear
#print axioms cdx25B_exactCore_clear_base_annulus
end Poincare4DModern.Core
