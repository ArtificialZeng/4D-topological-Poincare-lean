import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_22_RichTubePrepared4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_23_PatchDualRoom4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_25_RichMiddleReduction4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_13_CloseRichP3_4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real

/-- Remaining geometric pass: after protected unembedding, push down and
slide the interior caps, glue back the exact annulus, and thin the
normal frame so every open-frame base hit is inside a strict inner patch.
The subsequent dual preparation and tubing are proved separately. -/
def P1BStep3CdxS2P2_RichPushSlide : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (_hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0)
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁),
    (∀ k i₁ l, k ≠ l → Disjoint (S_clean k i₁).closedCarrier (P1.T6₁ l).baseCarrier) →
    (∀ k i₁ l t, Disjoint (S_clean k i₁).closedCarrier (range (P1.cap7_pos l t).disc.disc.core)) →
    (∀ k i₁ h, Disjoint (S_clean k i₁).closedCarrier (closure (P1.U_A1 h))) →
    (∀ k i₁ h, Disjoint (S_clean k i₁).closedCarrier (range (P1.D_pos3 h).disc.core)) →
    (∀ k i₁, ∀ x ∈ (S_clean k i₁).closedCarrier,
      P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) →
    let A := Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
    ∀ (scale rs : A → ℝ) (hs0 : ∀ a, 0 < scale a) (hs32 : ∀ a, scale a ≤ 1 / 32)
      (C_pre : ∀ a, SmoothCap4D ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) (hs0 a) (hs32 a))),
      (∀ a, 1 / 2 ≤ rs a ∧ rs a < 1) →
      (∀ a, Injective (C_pre a).disc.framing) →
      Pairwise (fun a c => Disjoint (range (C_pre a).disc.framing) (range (C_pre c).disc.framing)) →
      LocallyFinite (fun a => range (C_pre a).disc.framing) →
      (∀ a l i₁, Disjoint (range (C_pre a).disc.framing) (S_clean l i₁).closedCarrier) →
      (∀ a h, Disjoint (range (C_pre a).disc.framing) (closure (P1.U_A1 h))) →
      (∀ a h, Disjoint (range (C_pre a).disc.framing) (range (P1.D_pos3 h).disc.core)) →
      (∀ a l, a.1 ≠ l → Disjoint
        (range ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) (hs0 a) (hs32 a)).map)
        (P1.T6₁ l).baseCarrier) →
      (∀ a x, x ∈ range (C_pre a).disc.framing →
        P1BStep3MixedChain r ε 3 3 x ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)) →
      (∀ a (p : StandardHandle), rs a ≤ ‖(p.1 : Euc2)‖ →
        (C_pre a).disc.framing p = (P1.cap7_pos a.1 a.2).disc.disc.extMap
          (euc2ProdToEuc4 (p.1.1, scale a • p.2.1))) →
      let H := P181S3PlusHdl P1.T6₁ P1.dec₁
      ∃ (a : H → ℝ) (η rs' : A → ℝ)
        (hη0 : ∀ b, 0 < η b) (hη32 : ∀ b, η b ≤ 1 / 32)
        (C_post : ∀ b, SmoothCap4D ((P1.cap7_pos b.1 b.2).b.subDisc (α := 0) (by norm_num) (hη0 b) (hη32 b))),
        (∀ h, 0 < a h ∧ a h < 1 ∧ ‖P1.u₀ h‖ < a h) ∧
        (∀ b, 1 / 2 ≤ rs' b ∧ rs' b < 1) ∧
        (∀ b p, rs' b ≤ ‖(p.1 : Euc2)‖ → (C_post b).disc.framing p =
          (P1.cap7_pos b.1 b.2).disc.disc.extMap (euc2ProdToEuc4 (p.1.1,η b • p.2.1))) ∧
        (∀ b, Injective (C_post b).disc.framing) ∧
        Pairwise (fun b c => Disjoint (range (C_post b).disc.framing) (range (C_post c).disc.framing)) ∧
        (∀ b, range ((P1.cap7_pos b.1 b.2).b.subDisc (α := 0) (by norm_num) (hη0 b) (hη32 b)).map ⊆
          range ((P1.cap7_pos b.1 b.2).b.subDisc (α := 0) (by norm_num) (hs0 b) (hs32 b)).map) ∧
        (∀ b l i, Disjoint (range (C_post b).disc.framing) (S_clean l i).closedCarrier) ∧
        (∀ b h, Disjoint (range (C_post b).disc.framing) (P1.U_A1 h)) ∧
        (∀ b h, Disjoint (range (C_post b).disc.framing) (range (P1.D_pos3 h).disc.core)) ∧
        (∀ b h, Disjoint ((C_post b).disc.framing '' {p : StandardHandle | rs' b ≤ ‖(p.1 : Euc2)‖})
          (range (P1.F_patch h).core)) ∧
        (∀ b, ((C_post b).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∩
          (⋃ k, (P1.T6₁ k).baseCarrier) ⊆ ⋃ h : H, (P1.F_patch h).core '' {u : ClosedD2 | ‖u.1‖ < a h}) ∧
        (∀ b h (x : ClosedD2) (u : Euc2), u ∈ OpenD2 →
          IsManifoldTransverseAt 4 (discCoreMap4D (C_post b).disc)
            (fun w => (P1.F_patch h).extMap (euc2ProdToEuc4 (w,0))) x.1 u) ∧
        (∀ h, {p : A × ClosedD2 | (C_post p.1).disc.core p.2 ∈ range (P1.F_patch h).core}.Finite) ∧
        (∀ b x, x ∈ range (C_post b).disc.framing →
          P1BStep3MixedChain r ε 3 8 x ((P1.T6₁ b.1).collar.collarMap p1bStep3_t6_anchorCollarPt))

set_option maxHeartbeats 1800000 in
/-- Discharges the entire multi-patch tubing middle from the controlled
push-down/slide pass. The prepared patches, duals, finite incidence
bookkeeping and exact collar are not further hypotheses. -/
theorem cdxS2P2_richTube_of_pushSlide
    (hPush : P1BStep3CdxS2P2_RichPushSlide) :
    P1BStep3CdxUltra3A_RichTubeEmbeddedCaps := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0 P0 P1 S_clean hSfor hScap hSA1 hSD hSmix
    A scale rs hs0 hs32 C_pre hRs hInj hPw hLf hS hA1 hD3 hBdyfor hMix hAnn
  let H := P181S3PlusHdl P1.T6₁ P1.dec₁
  obtain ⟨a,η,rs',hη0,hη32,C,hRad,hRs',hAnn',hCinj,hCpw,hBdy,hCS,hCA1,hCD,hColF,hCB,hCT,hFin,hMix'⟩ :=
    hPush ε P OG D H5 C1 hCol S0 P0 P1 S_clean hSfor hScap hSA1 hSD hSmix
      scale rs hs0 hs32 C_pre hRs hInj hPw hLf hS hA1 hD3 hBdyfor hMix hAnn
  have hPatch (h : H) := cdxS2P2_rich_inner_patch_with_dual_room P1 hCol h (hRad h).1 (hRad h).2.1 (hRad h).2.2
  choose bF F U hF_inj hF_bij hFsub hFC hFm hFclear hUo hUB hUD hU₀ hHit hTr using hPatch
  have hFcore_sub (h : H) : range (F h).core ⊆ range (P1.F_patch h).core := by
    rw [hFC]; exact image_subset_range _ _
  have hCB' (b : A) : ((C b).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∩
      (⋃ k, (P1.T6₁ k).baseCarrier) ⊆ ⋃ h : H, range (F h).core := by
    intro x hx
    obtain ⟨h,hh⟩ := mem_iUnion.mp (hCB b hx)
    exact mem_iUnion.mpr ⟨h,by
      rw [hFC]
      obtain ⟨u,hu,he⟩ := hh
      exact ⟨u,show ‖u.1‖ ≤ a h from le_of_lt hu,he⟩⟩
  have hBaseOld (h : H) : range (P1.F_patch h).core ⊆ (P1.T6₁ h.1).baseCarrier := by
    refine (cdxS2P2_rich_patch_core_interior P1 h).trans ?_
    let d := P1.dec₁ h.1
    have h2 : (d.h₂ h.2.1 h.2.2.1).support ⊆ (d.h₁ h.2.1).support :=
      congrArg Tower.support (d.eq₂ _) ▸ Tower.child_subset _ _
    have h1 : (d.h₁ h.2.1).support ⊆ (P1.T6₁ h.1).tower.support :=
      congrArg Tower.support d.eq₁ ▸ Tower.child_subset _ _
    exact (image_mono (((d.h₂ h.2.1 h.2.2.1).nostrict.trans (h2.trans h1)).trans subset_union_left)).trans subset_union_left
  have hHits (b : A) (h : H) (x : ClosedD2) (hx : (C b).disc.core x ∈ range (F h).core) :
      ∃ u ∈ OpenD2, (F h).extMap (euc2ProdToEuc4 (u,0)) = (C b).disc.core x := by
    have hxold := hFcore_sub h hx
    have hxopen : (x : Euc2) ∈ OpenD2 := by
      rw [mem_ball_zero_iff]
      by_contra hn
      push Not at hn
      exact disjoint_left.mp (hColF b h) ⟨(x,⟨0,mem_closedBall_self zero_le_one⟩),
        (hRs' b).2.le.trans hn,rfl⟩ hxold
    have hxB : (C b).disc.core x ∈ ⋃ k, (P1.T6₁ k).baseCarrier :=
      mem_iUnion.mpr ⟨h.1,hBaseOld h hxold⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hCB b ⟨⟨(x,⟨0,mem_closedBall_self zero_le_one⟩),hxopen,rfl⟩,hxB⟩)
    obtain ⟨u,hu,he⟩ := hj
    have hjh : j = h := by
      by_contra hn
      exact disjoint_left.mp (P1.hWh_pw hn)
        (P1.hOF_sub_W j (P1.hF_sub_OF j ((P1.F_patch j).range_core_subset ⟨u,he⟩)))
        (P1.hOF_sub_W h (P1.hF_sub_OF h ((P1.F_patch h).range_core_subset hxold)))
    subst j
    let w : Euc2 := (a h)⁻¹ • u.1
    have hw : w ∈ OpenD2 := by
      rw [mem_ball_zero_iff]
      change ‖(a h)⁻¹ • u.1‖ < 1
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hRad h).1.le),inv_mul_lt_iff₀ (hRad h).1,mul_one]
      exact hu
    refine ⟨w,hw,?_⟩
    change discCoreMap4D (F h) w = _
    rw [hFm]
    have hwu : a h • w = u.1 := by dsimp [w]; rw [smul_smul,mul_inv_cancel₀ (hRad h).1.ne',one_smul]
    rw [hwu,discCoreMap4D_eq_core]
    exact he
  have hCT' (b : A) (h : H) (x : ClosedD2) (u : Euc2) (hu : u ∈ OpenD2) :
      IsManifoldTransverseAt 4 (discCoreMap4D (C b).disc)
        (fun w => (F h).extMap (euc2ProdToEuc4 (w,0))) x.1 u := by
    have hmap : (fun w => (F h).extMap (euc2ProdToEuc4 (w,0))) =
        fun w => discCoreMap4D (P1.F_patch h) (a h • w) := funext (hFm h)
    rw [hmap]
    refine cdxS2P2_transverse_second_scale (hRad h).1.ne'
      ((P1.F_patch h).contMDiff_extMap.comp
        (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff) ?_
    apply hCT b h x
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (hRad h).1.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hu) (hRad h).1).trans_le (by simpa using (hRad h).2.1.le)
  obtain ⟨b_ex,G,hGerm,hGbdy,hGpw,hGmix,hGbase,hGS⟩ :=
    cdxS2P2_rich_tube_prepared P1 hCol S_clean hSfor hSA1 hSD hSmix bF F
      (fun h => (a h)⁻¹ • P1.u₀ h) U hF_inj hF_bij hFsub hFcore_sub hFclear hUo hUB hUD hU₀ hHit hTr
      η rs' hη0 hη32 C (fun b => (hRs' b).1) (fun b => (hRs' b).2) hAnn' hCinj hCpw
      (fun b l hne => (hBdyfor b l hne).mono_left (hBdy b))
      hCS hCA1 hCD (fun b h => (hColF b h).mono_right (hFcore_sub h)) hCB' hHits hCT'
      (fun h => (hFin h).subset fun p hp => hFcore_sub h hp) hMix'
  exact ⟨b_ex,G,hGerm,fun b => (hGbdy b).trans (hBdy b),hGpw,hGmix,hGbase,hGS⟩

/-- Exact rich Piece 2 from the single geometric push-down/slide pass. -/
theorem cdxS2P2_step1_piece2Rich_of_pushSlide
    (hPush : P1BStep3CdxS2P2_RichPushSlide) :
    P1BStep3P181S3_S1_Piece2Rich :=
  cdxUltra3A_rich_piece2_of_tubeEmbeddedCaps (cdxS2P2_richTube_of_pushSlide hPush)

/-- Full frozen endpoint with the genuinely remaining geometric pieces
explicitly named. -/
theorem cdxS2P2_hP1B_v3_of_rich_pushSlide
    (hP1 : P1BStep3P181S3_S1_Piece1Rich)
    (hP3 : P1BStep3P181S3_S1_ClearSrawRich)
    (hPush : P1BStep3CdxS2P2_RichPushSlide) : hP1B_v3 :=
  p1bStep3_p181s3_hP1B_v3_of_rich_pieces hP1 hP3 (cdxS2P2_step1_piece2Rich_of_pushSlide hPush)

/-- Piece 3 is independently compiled; only rich Piece 1 and the specific
push-down/slide kernel are needed at the Pillar B endpoint. -/
theorem cdxS2P2_hP1B_v3_of_piece1_pushSlide
    (hP1 : P1BStep3P181S3_S1_Piece1Rich)
    (hPush : P1BStep3CdxS2P2_RichPushSlide) : hP1B_v3 :=
  cdxS2P2_hP1B_v3_of_rich_pushSlide hP1 cdxS1_clearSrawRich_uncond hPush

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS2P2_richTube_of_pushSlide
#print axioms Poincare4DModern.Core.cdxS2P2_step1_piece2Rich_of_pushSlide
#print axioms Poincare4DModern.Core.cdxS2P2_hP1B_v3_of_rich_pushSlide
#print axioms Poincare4DModern.Core.cdxS2P2_hP1B_v3_of_piece1_pushSlide
