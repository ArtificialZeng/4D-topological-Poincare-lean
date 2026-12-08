import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMidJ2_02_WideTorusConnector4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_53_KeepProtectedDepartureIntoDescent4D

/-! A low torus seam and the actual meridian exit with the same normal coordinates. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private theorem astraTorusRadius (α φ : ℝ) {v : Euc 2} {a : ℝ} (hv : ‖v‖ ≤ a) (ha : a < 2) :
    let z := torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D φ torusBaseE0) v
    z ∈ torusThickOpenDom ∧ ‖torusThickInvV z‖ ≤ a := by
  have h (i : Fin 2) : |v i| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt (hv.trans_lt ha)
  have hz := torusThickInv_leftInverse_open (by rw [norm_rotAngle2D,norm_torusAntiE0])
    (by rw [norm_rotAngle2D,norm_torusBaseE0]) (h 0) (h 1)
  exact ⟨hz.2.2.2,hz.2.2.1.symm ▸ hv⟩

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv} {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}

/-- Fix the body and the native exit width first. One narrowed physical exit works
for every sufficiently narrow choice of framed low-angle seam. The model segment
fits inside the indicated closed radial bound, including its angular detour. -/
theorem cdxAstra25_same_body_exit_torus_segment
    (D : CdxUltra25SelectedWideBodyData Sel) (i : Cdx25p1SelectedBodyPuncIdx D)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/16) :
    let p := cdx25p1_selectedPunc D i.1 i.2
    let t := cdx25p1_selectedPartnerTorus D i
    let μ := D.W.old.ε_min_tor t
    let sgn := (D.GN.glued p).sgnV1
    ∃ E : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, E.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        ((D.Body.branch i.1).bB i.2).map q) ∧
      E.F '' cdx25B_annulus ⊆ cdx25p1_nativeExit D i d '' cdx25B_annulus ∧
      E.F '' cdx25B_openAnnulus ⊆ cdx25p1_nativeExit D i d '' cdx25B_openAnnulus ∧
      ∀ {e α a δmax : ℝ}, 0 < e → 4*e < μ/8 → 5/2 ≤ α → α < Real.pi-1/16 →
        1+(3/2:ℝ)*e ≤ a → a ≤ 1+2*e → 0 < δmax →
        ∃ lim : ℝ, 0 < lim ∧ lim ≤ δmax ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ lim →
          ∃ T : Cdx25B2RegularAnnulus Euc4,
            (∀ q : attachingRegion, T.F (handleToEuc4 q.1) = s31cMerTubeChart4D false
              (euc2ProdToEuc4 (WithLp.toLp 2 ![α,0]+δ • swMidJ2_seamFrameCLM sgn q.1.2.1,
                a • q.1.1.1))) ∧
            (∀ q : attachingRegion, (S1.t t.1).torusMap t.2.1
              (T.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1))) = E.F (handleToEuc4 q.1)) ∧
            T.F '' cdx25B_annulus ⊆ torusThickOpenDom ∩
              {z | ‖torusThickInvV z‖ ≤ 1+D.W.old.ε_s p} := by
  intro p t μ sgn
  let τm := min (D.W.old.τ_star p) (1/64)
  let w := τm/64
  have hτm : 0 < τm := lt_min (D.hTight p).1 (by norm_num)
  have hw : 0 < w := by dsimp only [w]; positivity
  let σ := min w d
  have hσ : 0 < σ := lt_min hw hd
  have hσw : σ ≤ w := min_le_left _ _
  have hσd : σ ≤ d := min_le_right _ _
  have hσ1 : σ ≤ 1 := by linarith
  have hp := D.W.old.hp_params p
  let F := cdxUltra25_widePlanTEnd D.W.old p sgn
  obtain ⟨hU,hSub,hcd,hbij,hinj,hOut,_,_,_,_,_⟩ :=
    cdxUltra25_actual_wide_meridianExitAnnulus D.GN D.B i.1 (D.f i.1 i.2) hd hd'
  let E0 : Cdx25B2RegularAnnulus M :=
    ⟨_,F ∘ cdxUltra25_meridianExitAnnulusModel d,hU,hSub,hcd,hbij,hinj.mono hSub⟩
  obtain ⟨E,hFull,hOpen,hOuter,hInner⟩ := cdxUltra25_relative_regularMeridianThin E0 hσ hσ1
  refine ⟨E,?_,hFull,hOpen,?_⟩
  · intro q
    rw [(D.hSelected i.1 i.2).2.1]
    exact (hOuter q).trans (hOut q)
  intro e α a δmax he heμ hα hα' ha ha' hmax
  have hμpos : 0 < μ := D.W.old.hεmin_pos t
  have hμle : μ ≤ D.W.old.ε_s p := (D.W.old.hεmin_le p).trans (by linarith [hp.hεt0_pos])
  have ht : (3/4:ℝ)*τm ≤ D.W.old.τ_star p := by linarith [min_le_left (D.W.old.τ_star p) (1/64:ℝ)]
  have hε : D.W.old.ε_t1 p ≤ 1/4 := by linarith [hp.hεt1_le,hp.hεs_le]
  have hs : D.W.old.ε_t1 p * (1+(5/4:ℝ)*d) ≤ 1 := by
    have hh := mul_le_mul hε (show 1+(5/4:ℝ)*d ≤ 2 by linarith) (by positivity) (by norm_num)
    linarith
  have hang : D.W.old.ε_t1 p * (1+(5/4:ℝ)*d)*(σ/8) < w := by
    linarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ σ/8 by positivity)]
  have hcos : (σ/8)^2/2 < d/16 := by nlinarith only [mul_le_of_le_one_right hσ.le hσ1,hσd,hd]
  obtain ⟨lim,hl,hl',_,_,build⟩ := swMidJ2_wide_torus_connector4D hp sgn hμpos hμle
    hτm (min_le_right _ _) ht (D.hTight p).2.1 (D.hTight p).2.2.1 hd hd' hσ hσ1
    hw le_rfl hang (by linarith) hcos he heμ hα hα' ha ha' hmax
  refine ⟨lim,hl,hl',?_⟩
  intro δ hδ hδlim
  obtain ⟨T,hBot,hTop,hImage,_⟩ := build hδ hδlim
  refine ⟨T,hBot,?_,?_⟩
  · intro q
    let q' : attachingRegion := ⟨(q.1.1, ⟨σ • q.1.2.1,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg hσ.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hσ1).trans (mem_closedBall_zero_iff.mp q.1.2.2))⟩),q.2⟩
    rw [hTop,hInner]
    change _ = F (cdxUltra25_meridianExitAnnulusModel d (handleToEuc4 q'.1))
    rw [cdxUltra25_meridianExitAnnulus_inner hd.le hd' q']
    rfl
  · intro z hz
    have hr : 1+D.W.old.ε_s p < 2 := by linarith [hp.hεs_le]
    have box {lo hi ψ b c : ℝ} (hc : c ≤ 1+D.W.old.ε_s p)
        (hb : z ∈ cdx25B2_torusBox4D lo hi ψ b c) :
        z ∈ torusThickOpenDom ∩ {v | ‖torusThickInvV v‖ ≤ 1+D.W.old.ε_s p} := by
      obtain ⟨β,θ,v,_,_,_,_,hv,rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hb
      exact astraTorusRadius β θ (hv.trans hc) hr
    rcases hImage z hz with ⟨y,⟨β,θ,v,_,_,_,hv,rfl⟩,rfl⟩ | hb | hb | hb
    · obtain ⟨hm,hn⟩ := astraTorusRadius β θ (hv.trans (by linarith [hp.hεt0_pos])) hr
      exact ⟨cdxUltra25_radialTaperTwist_mapsTo _ _ _ hm,by
        change ‖torusThickInvV (cdxUltra25_radialTaperTwist _ _ _ _)‖ ≤ _
        rwa [cdxUltra25_radialTaperTwist_radial]⟩
    · exact box (by linarith) hb
    · exact box (by linarith) hb
    · exact box (by linarith) hb

#print axioms cdxAstra25_same_body_exit_torus_segment
end Poincare4DModern.Core
