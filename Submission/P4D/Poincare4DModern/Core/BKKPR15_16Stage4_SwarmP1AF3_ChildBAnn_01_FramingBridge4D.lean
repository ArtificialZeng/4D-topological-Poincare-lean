import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01A_BaseTurnModel4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01B_ExitTurnModel4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_42_TurnReadyBaseChart4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` Exterior Annulus — Module 01: Lifted 4D Framing Bridge
(`BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01_FramingBridge4D`)

Resolves the endpoint framing gap (`Cdx25B_27_EndpointFramingGap4D`) directly on the 4-manifold `M`
over any `Cdx25BTurnReadyChart` (`Cdx25B_42_TurnReadyBaseChart4D`):

1. `childBAnn_lifted_turnReady_bridge`: lifts `childBAnn_model_framingBridge4D` (`01A`) via `A.Frel`,
   connecting `s31cFramedDiskBoundaryFlip Sph'.b_punc flipW` to the horizontal base strip at `a_seam`.
2. `childBAnn_lifted_vertical_baseBridge4D`: joins `01A` and `01B` via `cdx25B2_join_annuli`
   (`Cdx25B2_02`) into a single smooth embedded 4D annulus from `Sph'.b_punc` (with arbitrary normal
   orientation `flipW : Bool`) to an exact flat vertical downward collar
   `(S1.B.base k).F (S1.ρ k) (a_exit + δ_out • tgReflY2D flipW w, R_out • u)` in raw base
   coordinates near `a_seam`, strictly inside `A.Frel '' (cdx25B_turnArrival Sph' ∪ cdx25B_turnBand)`.
3. `childBAnn_turned_sphereCap_at_baseSeam`: glues this annulus onto `s31c_smoothCap_flipNormal
   Sph'.D_sph flipW` via `s31c_attachSmoothAnnulus4D_finDP` + `s31c_transport_filledPairing_scale32`,
   yielding a genuine `SmoothCap4D` at the Stage-1 seam neighborhood with finite double points and
   preserved transverse signs / `SwarmFilledPairing`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section LiftedFramingBridge

/-- **4D Lifted Exit-Turn & Straightening Model (`childBAnn_model_exitTurn4D`)**:
Lifts `childBAnn_model_exitTurn3D` via `childBAnn_baseLift4D_regular` onto `cdx25B_annulus`. -/
theorem childBAnn_model_exitTurn4D
    (Ψ_adj : SmoothEucDiffeo 2) (y : ℝ) {d_exit R_base R_out δ_w ρ_max : ℝ}
    (hd : 0 < d_exit) (hδw0 : 0 < δ_w)
    (hRout1 : 1 < R_out) (hRgap : R_out + 2 * δ_w < R_base) (hρmax : 0 < ρ_max)
    (flipW : Bool)
    (hdet_pos : 0 < LinearMap.det ((fderiv ℝ Ψ_adj.toEquiv (WithLp.toLp 2 ![(1 / 4 : ℝ), y])).comp
      (tgReflY2D flipW)).toLinearMap) :
    ∃ (p_turn : Euc 2) (δ_out : ℝ) (U_4 : Set Euc4) (Φ : Euc4 → Euc4),
      |p_turn 0 + 1 / 4| ≤ d_exit / 2 ∧ p_turn 1 = y ∧
      0 < δ_out ∧ δ_out ≤ min δ_w ρ_max ∧
      IsOpen U_4 ∧ cdx25B_annulus ⊆ U_4 ∧
      ContDiffOn ℝ ∞ Φ U_4 ∧
      (∀ z ∈ U_4, Function.Bijective (fderiv ℝ Φ z)) ∧
      Set.InjOn Φ cdx25B_annulus ∧
      (∀ q : attachingRegion,
        Φ (handleToEuc4 q.1) =
          euc2ProdToEuc4 (Ψ_adj.toEquiv (WithLp.toLp 2 ![-(1 / 4 : ℝ), y + δ_w * q.1.2.1 1]),
            (R_base - δ_w * q.1.2.1 0) • q.1.1.1)) ∧
      (∀ q : attachingRegion,
        Φ (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          euc2ProdToEuc4 (Ψ_adj.toEquiv p_turn + δ_out • tgReflY2D flipW q.1.2.1,
            R_out • q.1.1.1)) ∧
      (∀ z ∈ cdx25B_annulus,
        -(1 / 4 : ℝ) - d_exit ≤ (Ψ_adj.toEquiv.symm (euc4ToEuc2Prod (Φ z)).1) 0 ∧
        (Ψ_adj.toEquiv.symm (euc4ToEuc2Prod (Φ z)).1) 0 ≤ -(1 / 4 : ℝ) ∧
        |(Ψ_adj.toEquiv.symm (euc4ToEuc2Prod (Φ z)).1) 1 - y| ≤ δ_w ∧
        R_out ≤ ‖(euc4ToEuc2Prod (Φ z)).2‖ ∧ ‖(euc4ToEuc2Prod (Φ z)).2‖ ≤ R_base + δ_w ∧
        (‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → R_out < ‖(euc4ToEuc2Prod (Φ z)).2‖)) := by
  obtain ⟨p_turn, δ_out, _, U_3, G, hpt0, hpt1, hδout0, hδout_le, _, hU3_open, hU3_sub,
    hG_cd, hG_bij, hG_inj, hG_pos, hBdy1, hBdy32, hRange⟩ :=
    childBAnn_model_exitTurn3D Ψ_adj y hd hδw0 hRout1 hRgap hρmax flipW hdet_pos
  obtain ⟨hU4_open, hU4_sub, hΦ_cd, hΦ_bij, hΦ_inj⟩ :=
    childBAnn_baseLift4D_regular (a := 1) (b := 3 / 2) zero_lt_one (by norm_num)
      hU3_open hU3_sub hG_cd hG_bij hG_inj hG_pos
  let toP3 : Euc4 → Euc 3 := fun z =>
    WithLp.toLp 2 ![‖(euc4ToEuc2Prod z).1‖, (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1]
  let Φ : Euc4 → Euc4 := fun z =>
    let u := (euc4ToEuc2Prod z).1
    let g := G (toP3 z)
    euc2ProdToEuc4 (WithLp.toLp 2 ![g 0, g 1], ((g 2) / ‖u‖) • u)
  let U_4 : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩ toP3 ⁻¹' U_3
  have hP3_mem : ∀ z ∈ cdx25B_annulus, 1 ≤ (toP3 z) 0 ∧ (toP3 z) 0 ≤ 3 / 2 ∧
      ((toP3 z) 1) ^ 2 + ((toP3 z) 2) ^ 2 ≤ 1 := fun z hz => by
    refine ⟨hz.1, hz.2.1, ?_⟩
    have hsq := EuclideanSpace.norm_sq_eq (euc4ToEuc2Prod z).2
    rw [Fin.sum_univ_two] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
    change ((euc4ToEuc2Prod z).2 0) ^ 2 + ((euc4ToEuc2Prod z).2 1) ^ 2 ≤ 1
    nlinarith only [hsq, hz.2.2, norm_nonneg (euc4ToEuc2Prod z).2]
  have hΦ_norm : ∀ z ∈ cdx25B_annulus, ‖(euc4ToEuc2Prod (Φ z)).2‖ = (G (toP3 z)) 2 := fun z hz => by
    have hgpos := hG_pos (toP3 z) (hU4_sub hz).2
    have hupos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    dsimp only [Φ]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (div_nonneg hgpos.le hupos.le),
      div_mul_cancel₀ _ hupos.ne']
  have hEval : ∀ s : ℝ, 0 < s → ∀ q : attachingRegion,
      Φ (euc2ProdToEuc4 (s • q.1.1.1, q.1.2.1)) =
        euc2ProdToEuc4 (WithLp.toLp 2 ![(G (WithLp.toLp 2 ![s, q.1.2.1 0, q.1.2.1 1])) 0,
            (G (WithLp.toLp 2 ![s, q.1.2.1 0, q.1.2.1 1])) 1],
          (G (WithLp.toLp 2 ![s, q.1.2.1 0, q.1.2.1 1])) 2 • q.1.1.1) := fun s hs q => by
    have hus : ‖s • q.1.1.1‖ = s := by
      rw [norm_smul, Real.norm_of_nonneg hs.le, mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hP : toP3 (euc2ProdToEuc4 (s • q.1.1.1, q.1.2.1)) =
        WithLp.toLp 2 ![s, q.1.2.1 0, q.1.2.1 1] := by
      ext i; fin_cases i <;> simp [toP3, euc4ToEuc2Prod_euc2ProdToEuc4, hus]
    dsimp only [Φ]; rw [hP]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hus, smul_smul, div_mul_cancel₀ _ hs.ne']
  refine ⟨p_turn, δ_out, U_4, Φ, hpt0, hpt1, hδout0, hδout_le, hU4_open, hU4_sub,
    hΦ_cd, hΦ_bij, hΦ_inj, ?_, ?_, ?_⟩
  · intro q
    have h1 := hEval 1 zero_lt_one q
    simp only [one_smul] at h1
    change Φ (euc2ProdToEuc4 (q.1.1.1, q.1.2.1)) = _
    rw [h1, hBdy1 q.1.2]; congr 1; apply Prod.ext; · ext i; fin_cases i <;> rfl
    · rfl
  · intro q
    rw [hEval (3 / 2) (by norm_num) q, hBdy32 q.1.2]; congr 1; apply Prod.ext
    · ext i; fin_cases i <;> rfl
    · rfl
  · intro z hz
    have hmem := hP3_mem z hz
    have hr := hRange (toP3 z) hmem.1 hmem.2.1 hmem.2.2
    rw [hΦ_norm z hz]
    simpa [Φ, toP3, euc4ToEuc2Prod_euc2ProdToEuc4] using hr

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
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

set_option maxHeartbeats 1200000 in
/-- **Lifted Framing-Turn + Base-Strip Bridge (`childBAnn_lifted_turnReady_bridge`)**:
Lifts `childBAnn_model_framingBridge4D` through a `Cdx25BTurnReadyChart`, connecting the
normal-flipped punctured dual sphere boundary `s31cFramedDiskBoundaryFlip Sph'.b_punc flipW`
at `‖u‖ = 1` smoothly, regularly, and injectively to the horizontal base strip at `‖u‖ = 3/2`. -/
theorem childBAnn_lifted_turnReady_bridge
    (Body : Extra05ESub25BodyData G) (k : Qv.Q.S.κ)
    (Sph' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (Body.branch y).bodyEnv) k)
    (j : Fin (S1.C k).g) (z : BoundaryS1) (T : ℝ) (W : Set M)
    (A : Cdx25BTurnReadyChart M) (hA : A.Valid Body k Sph' j z T W)
    {d' e' : ℝ} (hd'0 : 0 < d') (hd'le : d' ≤ A.d) (he'0 : 0 < e') (he'le : e' ≤ A.e_band)
    (flipW : Bool) :
    ∃ (Ψ_adj : SmoothEucDiffeo 2) (δ_w : ℝ) (Ann : Cdx25B2RegularAnnulus M) (Φ : Euc4 → Euc4),
      0 < δ_w ∧ δ_w ≤ min (d' / 4) (e' / 4) ∧
      Ψ_adj.toEquiv (WithLp.toLp 2 ![-(1 / 4 : ℝ), A.y]) =
        (S1.C k).u j + ((S1.δ k).1 j + A.t) • z.1 ∧
      0 < LinearMap.det ((fderiv ℝ Ψ_adj.toEquiv (WithLp.toLp 2 ![(1 / 4 : ℝ), A.y])).comp
        (tgReflY2D flipW)).toLinearMap ∧
      Ann.F = A.Frel ∘ Φ ∧
      (∀ q : attachingRegion,
        Ann.F (handleToEuc4 q.1) = (s31cFramedDiskBoundaryFlip Sph'.b_punc flipW).map q) ∧
      (∀ q : attachingRegion,
        Φ (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          euc2ProdToEuc4 (Ψ_adj.toEquiv (WithLp.toLp 2 ![-(1 / 4 : ℝ), A.y + δ_w * q.1.2.1 1]),
            (A.R - δ_w * q.1.2.1 0) • q.1.1.1)) ∧
      (∀ z ∈ cdx25B_annulus, Φ z ∈ cdx25B_turnArrival Sph' ∪ cdx25B_turnBand A.Ψ A.y d' A.R e') ∧
      (∀ z ∈ cdx25B_annulus, ‖(euc4ToEuc2Prod z).1‖ ≤ 9 / 8 →
        A.R + 2 * δ_w < ‖(euc4ToEuc2Prod (Φ z)).2‖) ∧
      (∀ z ∈ cdx25B_annulus, 9 / 8 ≤ ‖(euc4ToEuc2Prod z).1‖ →
        (euc4ToEuc2Prod (Φ z)).1 ∈ A.Ψ.toEquiv '' {v : Euc 2 | |v 0| ≤ 1 / 4 + d' ∧ |v 1 - A.y| ≤ d'} ∧
        A.R - e' ≤ ‖(euc4ToEuc2Prod (Φ z)).2‖ ∧
        (‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → -(1 / 4 : ℝ) < (Ψ_adj.toEquiv.symm (euc4ToEuc2Prod (Φ z)).1) 0)) := by
  obtain ⟨hFrel, _, _, _, he, hRlo, hRhi, hΨa, hΨb, _, hArrEq, hUopen, hUdom, hUcd, hUbij, hUinj,
    _, _, _, _⟩ := hA
  obtain ⟨Ψ_adj, δ_w, _, _, _, U_4, Φ, hδw0, hδw_le, _, _, _, _, hΨa', _, hdet,
    hU4_open, hU4_sub, hΦ_cd, hΦ_bij, hΦ_inj, hCol1, hCol32, hC1, hC2⟩ :=
    childBAnn_model_framingBridge4D A.Ψ A.y (R_base := A.R) (R_top := 1 + Sph'.ε_punc)
      hd'0 Sph'.hρ_pos he'0 (by linarith) (by linarith) flipW
  have hBand_mono : cdx25B_turnBand A.Ψ A.y d' A.R e' ⊆ cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band := by
    rintro _ ⟨⟨u, v⟩, ⟨⟨p, ⟨hp0, hp1⟩, rfl⟩, hv⟩, rfl⟩
    exact ⟨(A.Ψ.toEquiv p, v), ⟨⟨p, ⟨hp0.trans (by linarith), hp1.trans hd'le⟩, rfl⟩,
      by linarith [hv.1], by linarith [hv.2]⟩, rfl⟩
  have hΦ_mem : ∀ z ∈ cdx25B_annulus, Φ z ∈ cdx25B_turnArrival Sph' ∪ cdx25B_turnBand A.Ψ A.y d' A.R e' :=
    fun z hz => by
      by_cases hle : ‖(euc4ToEuc2Prod z).1‖ ≤ 9 / 8
      · left
        obtain ⟨hx, hrlo, hrhi⟩ := hC1 z hz hle
        rw [hΨb] at hx
        refine ⟨euc4ToEuc2Prod (Φ z), ⟨hx, ?_, hrhi⟩, euc2ProdToEuc4_euc4ToEuc2Prod _⟩
        have h1 : A.R - A.e_band < A.R + 2 * δ_w := by linarith [he, hδw0]
        linarith [hRlo]
      · right
        obtain ⟨hx, hrlo, hrhi, _⟩ := hC2 z hz (le_of_not_ge hle)
        exact ⟨euc4ToEuc2Prod (Φ z), ⟨hx, hrlo, hrhi⟩, euc2ProdToEuc4_euc4ToEuc2Prod _⟩
  have hΦ_U : ∀ z ∈ cdx25B_annulus, Φ z ∈ A.U := fun z hz => by
    rcases hΦ_mem z hz with hArr | hBand
    · exact hUdom (Or.inr hArr)
    · exact hUdom (Or.inl (hBand_mono hBand))
  obtain ⟨hW_open, hW_cd, hW_bij⟩ := cdx25B2_precomp_regular hU4_open hUopen hUcd hUbij hΦ_cd hΦ_bij
  let Ann : Cdx25B2RegularAnnulus M :=
    { U := U_4 ∩ Φ ⁻¹' A.U
      F := A.Frel ∘ Φ
      hU := hW_open
      hSub := fun z hz => ⟨hU4_sub hz, hΦ_U z hz⟩
      hcd := hW_cd
      hbij := hW_bij
      hinj := fun z₁ hz₁ z₂ hz₂ hEq => hΦ_inj hz₁ hz₂ (hUinj (hΦ_U z₁ hz₁) (hΦ_U z₂ hz₂) hEq) }
  refine ⟨Ψ_adj, δ_w, Ann, Φ, hδw0, hδw_le, hΨa'.trans hΨa, hdet, rfl, ?_, ?_, hΦ_mem,
    fun z hz hle => (hC1 z hz hle).2.1, fun z hz hge => ⟨(hC2 z hz hge).1, (hC2 z hz hge).2.1, (hC2 z hz hge).2.2.2⟩⟩
  · intro q
    have h1 := hCol1 1 le_rfl (by norm_num) q
    simp only [one_smul, sub_self, mul_zero, sub_zero] at h1
    change A.Frel (Φ (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))) = Sph'.b_punc.map (s31cFlipAtt flipW q)
    rw [h1, hΨb, hFrel, Function.comp_apply, hArrEq, Sph'.hb_punc_eq]
    · rfl
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg Sph'.hρ_pos.le, tgReflY2D_norm]
      exact mul_le_of_le_one_right Sph'.hρ_pos.le (mem_closedBall_zero_iff.mp q.1.2.2)
  · intro q
    have h32 := hCol32 (3 / 2) (by linarith) le_rfl q
    simp only [sub_self, mul_zero, sub_zero] at h32
    exact h32

set_option maxHeartbeats 1800000 in
/-- **Full Lifted Vertical-Exit Base Bridge (`childBAnn_lifted_vertical_baseBridge4D`)**:
Joins `childBAnn_lifted_turnReady_bridge` (`01A`) with `childBAnn_model_exitTurn4D` (`01B`) via
`cdx25B2_join_annuli` (`Cdx25B2_02`), yielding a single smooth embedded 4D annulus from
`s31cFramedDiskBoundaryFlip Sph'.b_punc flipW` (`‖u‖ = 1`) to the exact flat vertical downward collar
`(S1.B.base k).F (S1.ρ k) (a_exit + δ_out • tgReflY2D flipW w, R_out • u)` (`‖u‖ = 3/2`) in raw
base coordinates near `a_seam`, completely contained in `A.Frel '' (turnArrival ∪ turnBand)`. -/
theorem childBAnn_lifted_vertical_baseBridge4D
    (Body : Extra05ESub25BodyData G) (k : Qv.Q.S.κ)
    (Sph' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (Body.branch y).bodyEnv) k)
    (j : Fin (S1.C k).g) (z : BoundaryS1) (T : ℝ) (W : Set M)
    (A : Cdx25BTurnReadyChart M) (hA : A.Valid Body k Sph' j z T W)
    {δ_loc : ℝ} (hδloc : 0 < δ_loc) (flipW : Bool) :
    let a_seam : Euc 2 := (S1.C k).u j + ((S1.δ k).1 j + A.t) • z.1
    ∃ (Ψ_adj : SmoothEucDiffeo 2) (a_exit : Euc 2) (δ_out R_out : ℝ)
      (C : Cdx25B2RegularAnnulus M),
      0 < δ_out ∧ 1 < R_out ∧ R_out = A.R - A.e_band ∧
      a_exit ∈ Metric.ball a_seam δ_loc ∧
      Metric.closedBall a_exit δ_out ⊆ Metric.ball a_seam δ_loc ∧
      (∀ u ∈ Metric.closedBall a_exit δ_out, (Ψ_adj.toEquiv.symm u) 0 ≤ -(1 / 4 : ℝ)) ∧
      (∀ q : attachingRegion,
        C.F (handleToEuc4 q.1) = (s31cFramedDiskBoundaryFlip Sph'.b_punc flipW).map q) ∧
      (∀ q : attachingRegion,
        C.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          (S1.B.base k).F (S1.ρ k)
            (euc2ProdToEuc4 (a_exit + δ_out • tgReflY2D flipW q.1.2.1, R_out • q.1.1.1))) ∧
      C.F '' cdx25B_annulus ⊆
        A.Frel '' (cdx25B_turnArrival Sph' ∪ cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band) ∧
      C.F '' cdx25B_openAnnulus ⊆
        A.Frel '' ((cdx25B_turnArrival Sph' ∪ cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band) ∩
          {q : Euc4 | R_out < ‖(euc4ToEuc2Prod q).2‖}) := by
  intro a_seam
  have hA' := hA
  obtain ⟨hFrel, _, _, hd, he, hRlo, _, _, _, ⟨δ_A, hδA0, hGermA⟩, _, hUopen, hUdom, hUcd, hUbij,
    hUinj, _, _, _, _⟩ := hA'
  obtain ⟨Ψ_adj, δ_w, Ann1, Φ₁, hδw0, hδw_le, hΨa_adj, hdet, hAnn1F, hIn1, hOut1, hMem1, hC1hi, hC2lo⟩ :=
    childBAnn_lifted_turnReady_bridge Body k Sph' j z T W A hA (half_pos hd) (by linarith)
      (half_pos he) (by linarith) flipW
  have hδw_e : δ_w ≤ A.e_band / 4 := (hδw_le.trans (min_le_right _ _)).trans (by linarith)
  let r_loc : ℝ := min δ_A δ_loc
  have hrloc0 : 0 < r_loc := lt_min hδA0 hδloc
  -- Compact vertical segment `K₁` at `u₀ = -1/4`, `|u₁ - A.y| ≤ δ_w` lies in open preimage of `A.Ψ`-band:
  let K₁ : Set (Euc 2) := {v : Euc 2 | v 0 = -(1 / 4 : ℝ) ∧ |v 1 - A.y| ≤ δ_w}
  let O_band : Set (Euc 2) := (A.Ψ.toEquiv.symm ∘ Ψ_adj.toEquiv) ⁻¹'
    {p : Euc 2 | |p 0| < 1 / 4 + A.d ∧ |p 1 - A.y| < A.d}
  have hO_open : IsOpen O_band :=
    ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs)
        continuous_const)).preimage (A.Ψ.contDiff_invFun.continuous.comp Ψ_adj.contDiff_toFun.continuous)
  have hK1_comp : IsCompact K₁ := by
    have hcl : IsClosed K₁ :=
      (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).inter
        (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs)
          continuous_const)
    refine (isCompact_closedBall (0 : Euc 2) (1 + |A.y| + δ_w)).of_isClosed_subset hcl fun v hv => ?_
    rw [mem_closedBall_zero_iff]
    have hv0 : |v 0| = 1 / 4 := by rw [hv.1]; norm_num
    have hv1 : |v 1| ≤ |A.y| + δ_w := by
      have h := abs_add_le (v 1 - A.y) A.y; rw [sub_add_cancel] at h; linarith [hv.2]
    have hsq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    nlinarith only [hsq, hv0, hv1, sq_abs (v 0), sq_abs (v 1), abs_nonneg (v 0), abs_nonneg (v 1),
      norm_nonneg v, abs_nonneg A.y, hδw0]
  have hK1_sub : K₁ ⊆ O_band := fun v hv => by
    let t : ℝ := (v 1 - A.y) / δ_w
    have ht1 : |t| ≤ 1 := by
      dsimp only [t]; rw [abs_div, abs_of_pos hδw0, div_le_one hδw0]; exact hv.2
    let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
    have he0 : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e0]
      nlinarith only [hsq, norm_nonneg e0]
    let wv : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), t]
    have hwv : ‖wv‖ ≤ 1 := by
      have hsq : ‖wv‖ ^ 2 = t ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [wv]
      nlinarith only [hsq, ht1, sq_abs t, abs_nonneg t, norm_nonneg wv]
    let q : attachingRegion := ⟨(⟨e0, mem_closedBall_zero_iff.mpr he0.le⟩,
      ⟨wv, mem_closedBall_zero_iff.mpr hwv⟩), mem_sphere_zero_iff_norm.mpr he0⟩
    let zq : Euc4 := euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)
    have hzq : zq ∈ cdx25B_annulus := cdx25B2_param_mem (by norm_num) le_rfl q
    have hzq_ge : 9 / 8 ≤ ‖(euc4ToEuc2Prod zq).1‖ := by
      rw [show (euc4ToEuc2Prod zq).1 = (3 / 2 : ℝ) • e0 by simp [zq, q, euc4ToEuc2Prod_euc2ProdToEuc4],
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), he0]; norm_num
    have hΦ1_eq : Φ₁ zq = euc2ProdToEuc4 (Ψ_adj.toEquiv v, A.R • e0) := by
      have hv_eq : WithLp.toLp 2 ![-(1 / 4 : ℝ), A.y + δ_w * q.1.2.1 1] = v := by
        ext i; fin_cases i
        · exact hv.1.symm
        · change A.y + δ_w * ((v 1 - A.y) / δ_w) = v 1; field_simp [hδw0.ne']; ring
      have h1 := hOut1 q
      rw [hv_eq] at h1
      simpa [zq, q, wv] using h1
    obtain ⟨p, ⟨hp0, hp1⟩, hp_eq⟩ := (hC2lo zq hzq hzq_ge).1
    simp only [hΦ1_eq, euc4ToEuc2Prod_euc2ProdToEuc4] at hp_eq
    change |(A.Ψ.toEquiv.symm (Ψ_adj.toEquiv v)) 0| < 1 / 4 + A.d ∧
      |(A.Ψ.toEquiv.symm (Ψ_adj.toEquiv v)) 1 - A.y| < A.d
    rw [← hp_eq, A.Ψ.toEquiv.symm_apply_apply]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨ρ_band, hρband0, hρband⟩ := hK1_comp.exists_thickening_subset_open hO_open hK1_sub
  obtain ⟨ρ_loc, hρloc0, hρloc⟩ := Metric.continuousAt_iff.mp
    Ψ_adj.contDiff_toFun.continuous.continuousAt (r_loc / 2) (half_pos hrloc0)
  let d_exit : ℝ := min (ρ_band / 2) (ρ_loc / 2)
  have hdexit0 : 0 < d_exit := lt_min (half_pos hρband0) (half_pos hρloc0)
  let R_out : ℝ := A.R - A.e_band
  have hRout1 : 1 < R_out := hRlo
  have hRgap : R_out + 2 * δ_w < A.R := by dsimp only [R_out]; linarith [he, hδw_e]
  obtain ⟨p_turn, δ_out, U₂, Φ₂, hpt0, hpt1, hδout0, hδout_le, hU2_open, hU2_sub, hΦ2_cd,
    hΦ2_bij, hΦ2_inj, hBdy1_2, hBdy32_2, hRange2⟩ :=
    childBAnn_model_exitTurn4D Ψ_adj A.y hdexit0 hδw0 hRout1 hRgap (by positivity : (0 : ℝ) < r_loc / 4) flipW hdet
  let a_exit : Euc 2 := Ψ_adj.toEquiv p_turn
  have ha_exit_ball : a_exit ∈ Metric.ball a_seam (r_loc / 2) := by
    dsimp only [a_exit, a_seam]
    rw [Metric.mem_ball, ← hΨa_adj]
    refine hρloc ?_
    rw [dist_eq_norm]
    have hsq : ‖p_turn - WithLp.toLp 2 ![-(1 / 4 : ℝ), A.y]‖ ^ 2 = (p_turn 0 + 1 / 4) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [hpt1, sub_neg_eq_add]
    have hle : d_exit ≤ ρ_loc / 2 := min_le_right _ _
    nlinarith only [hsq, hpt0, hle, hdexit0, hρloc0, sq_abs (p_turn 0 + 1 / 4),
      abs_nonneg (p_turn 0 + 1 / 4), norm_nonneg (p_turn - WithLp.toLp 2 ![-(1 / 4 : ℝ), A.y])]
  have hδout_rloc : δ_out ≤ r_loc / 4 := hδout_le.trans (min_le_right _ _)
  have hExitBall_sub : Metric.closedBall a_exit δ_out ⊆ Metric.ball a_seam r_loc := fun u hu => by
    rw [Metric.mem_ball]
    calc dist u a_seam ≤ dist u a_exit + dist a_exit a_seam := dist_triangle _ _ _
      _ < δ_out + r_loc / 2 := add_lt_add_of_le_of_lt (Metric.mem_closedBall.mp hu) (Metric.mem_ball.mp ha_exit_ball)
      _ < r_loc := by linarith
  have hΦ2_band : ∀ z ∈ cdx25B_annulus, Φ₂ z ∈ cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band := fun z hz => by
    obtain ⟨hu0lo, hu0hi, hu1, hrlo, hrhi, _⟩ := hRange2 z hz
    set uv := Ψ_adj.toEquiv.symm (euc4ToEuc2Prod (Φ₂ z)).1
    let v0 : Euc 2 := WithLp.toLp 2 ![-(1 / 4 : ℝ), uv 1]
    have hv0K : v0 ∈ K₁ := ⟨rfl, hu1⟩
    have hdist : dist uv v0 < ρ_band := by
      rw [dist_eq_norm]
      have hsq : ‖uv - v0‖ ^ 2 = (uv 0 + 1 / 4) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v0, sub_neg_eq_add]
      have hle : d_exit ≤ ρ_band / 2 := min_le_left _ _
      nlinarith only [hsq, hu0lo, hu0hi, hle, hdexit0, hρband0, norm_nonneg (uv - v0)]
    have huvO : uv ∈ O_band := hρband (Metric.mem_thickening_iff.mpr ⟨v0, hv0K, hdist⟩)
    have huvO' : |(A.Ψ.toEquiv.symm (euc4ToEuc2Prod (Φ₂ z)).1) 0| < 1 / 4 + A.d ∧
        |(A.Ψ.toEquiv.symm (euc4ToEuc2Prod (Φ₂ z)).1) 1 - A.y| < A.d := by
      have h : |(A.Ψ.toEquiv.symm (Ψ_adj.toEquiv uv)) 0| < 1 / 4 + A.d ∧
          |(A.Ψ.toEquiv.symm (Ψ_adj.toEquiv uv)) 1 - A.y| < A.d := huvO
      dsimp only [uv] at h
      rwa [Ψ_adj.toEquiv.apply_symm_apply] at h
    have hx_mem : (euc4ToEuc2Prod (Φ₂ z)).1 ∈ A.Ψ.toEquiv '' {p : Euc 2 | |p 0| ≤ 1 / 4 + A.d ∧ |p 1 - A.y| ≤ A.d} :=
      ⟨A.Ψ.toEquiv.symm (euc4ToEuc2Prod (Φ₂ z)).1, ⟨huvO'.1.le, huvO'.2.le⟩, A.Ψ.toEquiv.apply_symm_apply _⟩
    exact ⟨euc4ToEuc2Prod (Φ₂ z), ⟨hx_mem, hrlo, hrhi.trans (by linarith [hδw_e, he])⟩,
      euc2ProdToEuc4_euc4ToEuc2Prod _⟩
  obtain ⟨hW2_open, hW2_cd, hW2_bij⟩ := cdx25B2_precomp_regular hU2_open hUopen hUcd hUbij hΦ2_cd hΦ2_bij
  let Ann2 : Cdx25B2RegularAnnulus M :=
    { U := U₂ ∩ Φ₂ ⁻¹' A.U
      F := A.Frel ∘ Φ₂
      hU := hW2_open
      hSub := fun z hz => ⟨hU2_sub hz, hUdom (Or.inl (hΦ2_band z hz))⟩
      hcd := hW2_cd
      hbij := hW2_bij
      hinj := fun z₁ hz₁ z₂ hz₂ hEq =>
        hΦ2_inj hz₁ hz₂ (hUinj (hUdom (Or.inl (hΦ2_band z₁ hz₁))) (hUdom (Or.inl (hΦ2_band z₂ hz₂))) hEq) }
  -- Open seam room `V_seam` strictly inside `A.Frel '' cdx25B_turnBand` with `R_out < ‖v‖`:
  let U_seam_4 : Set Euc4 :=
    euc2ProdToEuc4 '' ((A.Ψ.toEquiv '' {p : Euc 2 | |p 0| < 1 / 4 + A.d ∧ |p 1 - A.y| < A.d}) ×ˢ
      {v : Euc 2 | A.R - A.e_band < ‖v‖ ∧ ‖v‖ < A.R + A.e_band})
  have hUseam_open : IsOpen U_seam_4 := by
    have hEq : U_seam_4 = {q : Euc4 |
        |(A.Ψ.toEquiv.symm (euc4FstCLM q)) 0| < 1 / 4 + A.d ∧
        |(A.Ψ.toEquiv.symm (euc4FstCLM q)) 1 - A.y| < A.d ∧
        A.R - A.e_band < ‖euc4SndCLM q‖ ∧ ‖euc4SndCLM q‖ < A.R + A.e_band} := by
      ext q; constructor
      · rintro ⟨⟨u, v⟩, ⟨⟨p, hp, rfl⟩, hv⟩, rfl⟩
        show |(A.Ψ.toEquiv.symm (euc4FstCLM (euc2ProdToEuc4 (A.Ψ.toEquiv p, v)))) 0| < 1 / 4 + A.d ∧
          |(A.Ψ.toEquiv.symm (euc4FstCLM (euc2ProdToEuc4 (A.Ψ.toEquiv p, v)))) 1 - A.y| < A.d ∧
          A.R - A.e_band < ‖euc4SndCLM (euc2ProdToEuc4 (A.Ψ.toEquiv p, v))‖ ∧
          ‖euc4SndCLM (euc2ProdToEuc4 (A.Ψ.toEquiv p, v))‖ < A.R + A.e_band
        have h1 : euc4FstCLM (euc2ProdToEuc4 (A.Ψ.toEquiv p, v)) = A.Ψ.toEquiv p := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (A.Ψ.toEquiv p, v))).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have h2 : euc4SndCLM (euc2ProdToEuc4 (A.Ψ.toEquiv p, v)) = v := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (A.Ψ.toEquiv p, v))).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [h1, h2, A.Ψ.toEquiv.symm_apply_apply]
        exact ⟨hp.1, hp.2, hv.1, hv.2⟩
      · rintro ⟨h0, h1, hr1, hr2⟩
        refine ⟨euc4ToEuc2Prod q, ⟨⟨A.Ψ.toEquiv.symm (euc4FstCLM q), ⟨h0, h1⟩,
          A.Ψ.toEquiv.apply_symm_apply _⟩, hr1, hr2⟩, euc2ProdToEuc4_euc4ToEuc2Prod q⟩
    rw [hEq]
    have hψ : Continuous (fun q : Euc4 => A.Ψ.toEquiv.symm (euc4FstCLM q)) :=
      A.Ψ.contDiff_invFun.continuous.comp euc4FstCLM.continuous
    exact (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hψ).abs continuous_const).inter
      ((isOpen_lt ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hψ).sub continuous_const).abs)
        continuous_const).inter
        ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
          (isOpen_lt euc4SndCLM.continuous.norm continuous_const)))
  have hUseam_band : U_seam_4 ⊆ cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band := by
    rintro _ ⟨⟨u, v⟩, ⟨⟨p, hp, rfl⟩, hv⟩, rfl⟩
    exact ⟨(A.Ψ.toEquiv p, v), ⟨⟨p, ⟨hp.1.le, hp.2.le⟩, rfl⟩, hv.1.le, hv.2.le⟩, rfl⟩
  let V_seam : Set M := A.Frel '' U_seam_4
  have hVseam_open : IsOpen V_seam :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hUopen hUcd hUbij hUseam_open
      (hUseam_band.trans (subset_union_left.trans hUdom))
  have hBand_mono : cdx25B_turnBand A.Ψ A.y (A.d / 2) A.R (A.e_band / 2) ⊆ cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band := by
    rintro _ ⟨⟨u, v⟩, ⟨⟨p, ⟨hp0, hp1⟩, rfl⟩, hv⟩, rfl⟩
    exact ⟨(A.Ψ.toEquiv p, v), ⟨⟨p, ⟨hp0.trans (by linarith), hp1.trans (by linarith)⟩, rfl⟩,
      by linarith [hv.1], by linarith [hv.2]⟩, rfl⟩
  have hDisj12 : Disjoint (Ann1.F '' cdx25B_openAnnulus) (Ann2.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have hz₁A : z₁ ∈ cdx25B_annulus := ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩
    have hΦ1_U : Φ₁ z₁ ∈ A.U := by
      rcases hMem1 z₁ hz₁A with h | h
      · exact hUdom (Or.inr h)
      · exact hUdom (Or.inl (hBand_mono h))
    have hΦ_eq : Φ₁ z₁ = Φ₂ z₂ :=
      hUinj hΦ1_U (hUdom (Or.inl (hΦ2_band z₂ hz₂))) (by rw [hAnn1F] at hEq; exact hEq.symm)
    obtain ⟨_, hu0hi, _, _, hrhi, _⟩ := hRange2 z₂ hz₂
    by_cases hle : ‖(euc4ToEuc2Prod z₁).1‖ ≤ 9 / 8
    · have hgt := hC1hi z₁ hz₁A hle
      rw [hΦ_eq] at hgt; linarith [hδw0]
    · have hgt := (hC2lo z₁ hz₁A (le_of_not_ge hle)).2.2 hz₁.2.1
      rw [hΦ_eq] at hgt; linarith
  have hRoom : ∀ q : attachingRegion, Ann2.F (handleToEuc4 q.1) ∈ V_seam := fun q => by
    change A.Frel (Φ₂ (handleToEuc4 q.1)) ∈ A.Frel '' U_seam_4
    refine ⟨Φ₂ (handleToEuc4 q.1), ?_, rfl⟩
    rw [hBdy1_2 q]
    let v : Euc 2 := WithLp.toLp 2 ![-(1 / 4 : ℝ), A.y + δ_w * q.1.2.1 1]
    have hvK : v ∈ K₁ := ⟨rfl, by
      change |A.y + δ_w * q.1.2.1 1 - A.y| ≤ δ_w
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hδw0]
      have hq1 : |q.1.2.1 1| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
      exact mul_le_of_le_one_right hδw0.le hq1⟩
    have hvO : v ∈ O_band := hK1_sub hvK
    have hq0 : |q.1.2.1 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hrpos : 0 < A.R - δ_w * q.1.2.1 0 := by
      have := (abs_le.mp hq0).2; nlinarith only [hRlo, he, hδw0, hδw_e, this]
    have hnorm : ‖(A.R - δ_w * q.1.2.1 0) • q.1.1.1‖ = A.R - δ_w * q.1.2.1 0 := by
      rw [norm_smul, Real.norm_of_nonneg hrpos.le, mem_sphere_zero_iff_norm.mp q.2, mul_one]
    refine ⟨(Ψ_adj.toEquiv v, (A.R - δ_w * q.1.2.1 0) • q.1.1.1),
      ⟨⟨A.Ψ.toEquiv.symm (Ψ_adj.toEquiv v), hvO, A.Ψ.toEquiv.apply_symm_apply _⟩, ?_, ?_⟩, rfl⟩
    · rw [hnorm]; nlinarith only [he, hδw0, hδw_e, (abs_le.mp hq0).2]
    · rw [hnorm]; nlinarith only [he, hδw0, hδw_e, (abs_le.mp hq0).1]
  have hSeam12 : ∀ q : attachingRegion,
      Ann1.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = Ann2.F (handleToEuc4 q.1) := fun q => by
    rw [hAnn1F, Function.comp_apply, hOut1 q]; change _ = A.Frel (Φ₂ (handleToEuc4 q.1)); rw [hBdy1_2 q]
  obtain ⟨C, hCin, hCout, hCsub, hCopen⟩ := cdx25B2_join_annuli Ann1 Ann2 hVseam_open hSeam12 hDisj12 hRoom
  refine ⟨Ψ_adj, a_exit, δ_out, R_out, C, hδout0, hRout1, rfl,
    Metric.ball_subset_ball (by linarith [min_le_right δ_A δ_loc]) ha_exit_ball,
    hExitBall_sub.trans (Metric.ball_subset_ball (min_le_right δ_A δ_loc)), ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    let wv : Euc 2 := tgReflY2D flipW (δ_out⁻¹ • (u - a_exit))
    have hwv : ‖wv‖ ≤ 1 := by
      rw [tgReflY2D_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδout0.le)]
      have hd' : ‖u - a_exit‖ ≤ δ_out := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
      calc δ_out⁻¹ * ‖u - a_exit‖ ≤ δ_out⁻¹ * δ_out := mul_le_mul_of_nonneg_left hd' (inv_nonneg.mpr hδout0.le)
        _ = 1 := inv_mul_cancel₀ hδout0.ne'
    let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
    have he0 : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e0]
      nlinarith only [hsq, norm_nonneg e0]
    let q : attachingRegion := ⟨(⟨e0, mem_closedBall_zero_iff.mpr he0.le⟩,
      ⟨wv, mem_closedBall_zero_iff.mpr hwv⟩), mem_sphere_zero_iff_norm.mpr he0⟩
    have h32 := hBdy32_2 q
    have hu_eq : (euc4ToEuc2Prod (Φ₂ (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)))).1 = u := by
      rw [h32, euc4ToEuc2Prod_euc2ProdToEuc4]
      change a_exit + δ_out • tgReflY2D flipW (tgReflY2D flipW (δ_out⁻¹ • (u - a_exit))) = u
      rw [tgReflY2D_invol, smul_smul, mul_inv_cancel₀ hδout0.ne', one_smul, add_sub_cancel]
    have hr := (hRange2 _ (cdx25B2_param_mem (by norm_num) le_rfl q)).2.1
    rwa [hu_eq] at hr
  · intro q; exact (hCin q).trans (hIn1 q)
  · intro q
    rw [hCout q]; change A.Frel (Φ₂ (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) = _
    rw [hBdy32_2 q, hFrel, Function.comp_apply, hGermA]
    refine (hExitBall_sub.trans (Metric.ball_subset_ball (min_le_left δ_A δ_loc))) ?_
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hδout0.le, tgReflY2D_norm]
    exact mul_le_of_le_one_right hδout0.le (mem_closedBall_zero_iff.mp q.1.2.2)
  · refine hCsub.trans (union_subset (union_subset ?_ (Set.image_mono (hUseam_band.trans subset_union_right))) ?_)
    · rintro _ ⟨z, hz, rfl⟩
      rw [hAnn1F, Function.comp_apply]
      refine ⟨Φ₁ z, ?_, rfl⟩
      rcases hMem1 z hz with h | h; exact Or.inl h; exact Or.inr (hBand_mono h)
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨Φ₂ z, Or.inr (hΦ2_band z hz), rfl⟩
  · refine hCopen.trans (union_subset (union_subset ?_ ?_) ?_)
    · rintro _ ⟨z, hz, rfl⟩
      rw [hAnn1F, Function.comp_apply]
      refine ⟨Φ₁ z, ⟨?_, ?_⟩, rfl⟩
      · rcases hMem1 z hz with h | h; exact Or.inl h; exact Or.inr (hBand_mono h)
      · show R_out < ‖(euc4ToEuc2Prod (Φ₁ z)).2‖
        by_cases hle : ‖(euc4ToEuc2Prod z).1‖ ≤ 9 / 8
        · have hgt := hC1hi z hz hle; dsimp only [R_out]; linarith [hgt, hδw0, he]
        · have hge := (hC2lo z hz (le_of_not_ge hle)).2.1; dsimp only [R_out]; linarith [hge, he]
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨q, ⟨Or.inr (hUseam_band hq), ?_⟩, rfl⟩
      rcases hq with ⟨⟨u, v⟩, ⟨_, hv⟩, rfl⟩
      simpa [R_out, euc4ToEuc2Prod_euc2ProdToEuc4] using hv.1
    · rintro _ ⟨z, hz, rfl⟩
      have hzA : z ∈ cdx25B_annulus := ⟨hz.1, hz.2.1.le, hz.2.2⟩
      exact ⟨Φ₂ z, ⟨Or.inr (hΦ2_band z hzA), (hRange2 z hzA).2.2.2.2.2 hz.2.1⟩, rfl⟩

end LiftedFramingBridge

#print axioms childBAnn_model_exitTurn4D
#print axioms childBAnn_lifted_turnReady_bridge
#print axioms childBAnn_lifted_vertical_baseBridge4D

end Poincare4DModern.Core
