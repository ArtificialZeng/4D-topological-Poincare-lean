import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_28_ExactPunctureCap4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_23_ThresholdHandoff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00D1_ObstaclePack4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Pointwise raw sphere and two-dimensional puncture parameter inputs.
The raw record mirrors the S31S localized-sphere bundle, so the
downstream construction has no hypothesis asserting an existing cap.
The second record describes only smooth charts on the unit sphere. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

structure Cdx25B2RawSphereData
    {η η_cap η_pre2 η_sep η_sixth : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (Z_body : Set M)
    (k : Qv.Q.S.κ) where
  Th : S31SSheetPairingThresh η_sixth Qv hLift S1 sep k
  S_fin : CInfFramedSphere M (stage3WhitneyObstacle P Qv.Q.S.F')
  hReg : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
    (fderiv ℝ (chartAt Euc4 (S_fin.framing (y, v)) ∘ sphereLocalFramedMap4D S_fin y)
      (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))
  hFinDP : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ S_fin.core p.1 = S_fin.core p.2}.Finite
  r₀ : ℝ
  hr₀_pos : 0 < r₀
  hr₀_lt : r₀ < 1 / 4
  hr₀_le : r₀ ≤ Th.r_hit
  o_s : Bool → ClosedD2
  ho_pos : ∀ s, 0 < ‖(o_s s : Euc 2)‖
  ho_lt : ∀ s, ‖(o_s s : Euc 2)‖ < Th.ε_sheet
  hDP_in_sheets : ∀ p₁ p₂ : SphereS2, p₁ ≠ p₂ → S_fin.core p₁ = S_fin.core p₂ →
    (∃ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 - r₀ ∧ p₁ = swarmContractionCapParam s u) ∧
    (∃ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 - r₀ ∧ p₂ = swarmContractionCapParam s u)
  hSheet_core_eq : ∀ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀ →
    S_fin.core (swarmContractionCapParam s u) =
      (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (u.1, (o_s s).1))
  hSheet_hits_only : ∀ (m : Qv.Q.S.κ) (q : SphereS2) (v : ClosedD2),
    S_fin.core q = (sep.M_B1 m).disc.core v →
      ∃ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 - r₀ ∧ q = swarmContractionCapParam s u
  hFraming_sub : Set.range S_fin.framing ⊆
    (Qv.Q.cornerChart k).chart.imgBall ∪ Set.range (sep.M_B1 k).disc.framing
  hFraming_disj_body : Disjoint (Set.range S_fin.framing) Z_body
  hFraming_disj_foreignStage1 : ∀ l : Qv.Q.S.κ, l ≠ k →
    Disjoint (Set.range S_fin.framing) (S1.T l).stage.toThickened.thickening
  hFraming_disj_ownTori : ∀ j : Fin (S1.C k).g,
    Disjoint (Set.range S_fin.framing) ((S1.t k).torusMap j '' modelPuncturedTorus4D)
  hFraming_disj_localFill : ∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
    Disjoint (Set.range S_fin.framing)
      ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j}))
  hFraming_disj_collar : ∀ l : Qv.Q.S.κ,
    Disjoint (Set.range S_fin.framing) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hCore_clear_capBdy : ∀ m : Qv.Q.S.κ,
    Disjoint (Set.range S_fin.core)
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
  hCore_clear_neckSlab : ∀ m : Qv.Q.S.κ,
    Disjoint (Set.range S_fin.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)
  x_hit : ClosedD2
  hx_inner : ‖(x_hit : Euc 2)‖ < 1 / 2
  hx_ret : ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖(x_hit : Euc 2) - (S1.C k).u j‖
  Φ_str : SmoothEucDiffeo 4
  hΦ_snd : ∀ z : Euc4, euc4SndCLM (Φ_str.toEquiv z) = euc4SndCLM z
  r_str_box : ℝ
  hr_str_pos : 0 < r_str_box
  hΦ_fix_out : ∀ u v : Euc 2, u ∉ Metric.ball x_hit.1 r_str_box →
    Φ_str.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)
  hBox_ret : ∀ u : Euc 2, u ∈ Metric.closedBall x_hit.1 r_str_box →
    ‖u‖ < 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖u - (S1.C k).u j‖
  ε_punc : ℝ
  hε_pos : 0 < ε_punc
  hε_lt : ε_punc < 1 / 4
  U_ret : Set Euc4
  hUret_open : IsOpen U_ret
  hUret_sub : euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖} ×ˢ
    Metric.closedBall (0 : Euc 2) (1 + 2 * ε_punc)) ⊆ U_ret
  hFstr_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) U_ret
  hFstr_bij : ∀ z ∈ U_ret, Function.Bijective (fderiv ℝ (chartAt Euc4 (((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) z) ∘
    ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv)) z)
  hFstr_inj : Set.InjOn ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) U_ret
  hFstr_ret_img : ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) ''
    (euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖} ×ˢ
      Metric.closedBall (0 : Euc 2) 1)) = S1.B.swarmRetainedBase S1.ρ k
  γ_punc : Euc 2 → Euc 3
  hγ_cd : ContDiffOn ℝ ∞ γ_punc (Metric.ball (0 : Euc 2) (1 + (5 / 2) * ε_punc))
  hγ_sphere : ∀ v : Euc 2, ‖v‖ < 1 + (5 / 2) * ε_punc → ‖γ_punc v‖ = 1
  hγ_0 : γ_punc 0 = swarmContractionHitPole.1
  hγ_neck : ∀ v : Euc 2, ‖v‖ < 1 + (5 / 2) * ε_punc → |(γ_punc v) 2| < 1 / 2
  hγ_inj : Set.InjOn γ_punc (Metric.closedBall (0 : Euc 2) (1 + 2 * ε_punc))
  hγ_imm : ∀ v : Euc 2, ‖v‖ < 1 + (5 / 2) * ε_punc → Function.Injective (fderiv ℝ γ_punc v)
  hγ_core_eq : ∀ (v : Euc 2) (hv : ‖v‖ ≤ 1 + 2 * ε_punc),
    S_fin.core ⟨γ_punc v, mem_sphere_zero_iff_norm.mpr (hγ_sphere v (by linarith [hε_pos]))⟩ =
      ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) (euc2ProdToEuc4 (x_hit.1, v))
  hγ_in_imgOpenBall : ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε_punc →
    ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) (euc2ProdToEuc4 (x_hit.1, v)) ∈
      (Qv.Q.cornerChart k).chart.imgOpenBall
  hRet_graph_iff : ∀ (q : SphereS2) (u v : Euc 2),
    ‖u‖ ≤ 1 → (∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖) →
    ‖v‖ ≤ 1 + 2 * ε_punc →
    S_fin.core q = ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) (euc2ProdToEuc4 (u, v)) →
      u = x_hit.1 ∧ q.1 = γ_punc v

/-- Purely two-dimensional complement and sheet coordinates. In
particular no immersed cap, full-frame matching, or clearance
against an ambient obstacle is included in this record. -/
structure Cdx25B2StereoChartData (ε r₀ : ℝ) (γ : Euc 2 → Euc 3) where
  σ : Euc 2 → Euc 3
  I : Set (Euc 2)
  O : Set (Euc 2)
  hI : IsOpen I
  hO : IsOpen O
  hIO : Metric.closedBall (0 : Euc 2) 1 ⊆ I ∪ O
  hσ_cd : ContDiffOn ℝ ∞ σ (I ∪ O)
  hσ_sphere : ∀ u ∈ I ∪ O, ‖σ u‖ = 1
  hσ_imm : ∀ u ∈ I ∪ O, Injective (fderiv ℝ σ u)
  hσ_inj : InjOn σ (Metric.closedBall (0 : Euc 2) 1)
  hσ_range : ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
    σ u ∉ γ '' Metric.ball (0 : Euc 2) (1+ε)
  a : ℝ
  b : ℝ
  ha : 1+ε < a
  hab : a < b
  hb : b < 1+2*ε
  v : Euc 2 → Euc 2
  hv_cd : ContDiffOn ℝ ∞ v O
  hv_bij : ∀ u ∈ O, Bijective (fderiv ℝ v u)
  hV : ∀ u ∈ O, ‖v u‖ ≤ b ∧ σ u = γ (v u)
  hOverlap : ∀ u ∈ I ∩ O, (a+b)/2 ≤ ‖v u‖
  hBdy : ∀ u : Euc 2, ‖u‖ = 1 → u ∈ O ∧ v u = (1+ε) • u ∧ ‖v u‖ ≤ a
  a_tail : ℝ
  ha_tail_pos : 0 < a_tail
  ha_tail_lt : a_tail < 1
  hTail : ∀ u : Euc 2, a_tail ≤ ‖u‖ → ‖u‖ < 1 →
    u ∈ O ∧ 1+ε < ‖v u‖ ∧ ‖v u‖ ≤ a
  c_s : Bool → Euc 2
  R_s : Bool → ℝ
  δ_s : Bool → ℝ
  φ_s : Bool → Euc 2 → Euc 2
  hR : ∀ s, 0 < R_s s
  hδ : ∀ s, 0 < δ_s s
  hHalf : ∀ s, Metric.closedBall (c_s s) (R_s s) ⊆ Metric.ball (0 : Euc 2) (1/2)
  hDisj : Disjoint (Metric.closedBall (c_s true) (R_s true)) (Metric.closedBall (c_s false) (R_s false))
  hφ_cd : ∀ s, ContDiffOn ℝ ∞ (φ_s s) (Metric.ball (c_s s) (R_s s+δ_s s))
  hφ_bij : ∀ s z, z ∈ Metric.closedBall (c_s s) (R_s s) → Bijective (fderiv ℝ (φ_s s) z)
  hφ_inj : ∀ s, InjOn (φ_s s) (Metric.closedBall (c_s s) (R_s s))
  hφ_image : ∀ s, φ_s s '' Metric.closedBall (c_s s) (R_s s) = Metric.closedBall (0 : Euc 2) (1/2-r₀)
  hφ_image_open : ∀ s, φ_s s '' Metric.ball (c_s s) (R_s s) = Metric.ball (0 : Euc 2) (1/2-r₀)
  hParam : ∀ (s : Bool) (u v' : ClosedD2), u.1 ∈ Metric.closedBall (c_s s) (R_s s) →
    v'.1 = φ_s s u.1 → σ u.1 = (swarmContractionCapParam s v').1
  hMem : ∀ (s : Bool) (u v' : ClosedD2), σ u.1 = (swarmContractionCapParam s v').1 →
    ‖(v' : Euc 2)‖ < 1/2-r₀ → u.1 ∈ Metric.ball (c_s s) (R_s s)

end Poincare4DModern.Core
