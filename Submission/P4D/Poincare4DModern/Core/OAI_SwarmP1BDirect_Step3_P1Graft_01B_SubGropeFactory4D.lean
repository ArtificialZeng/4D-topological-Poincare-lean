import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P1Graft_01A_Body5AndProjClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — `P1Graft` 01B:
# Rotated Shifted Sub-Grope Factory for Exterior Dual Construction
(`OAI_SwarmP1BDirect_Step3_P1Graft_01B_SubGropeFactory4D`)

Builds the caller-supplied shifted/contracted height-2 sub-grope pair `(G_subNeg, G_subPos)`
feeding `p1bStep3_uniEng_exterior_TMinus_with_subGropeFactory`.

Standard Lean dependencies only.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section P1GraftSubGropeFactory

attribute [local irreducible] SmoothModelGrope4D.subGrope SmoothModelGrope4D.subGropeRot
  SmoothModelGrope4D.shrinkOuterCollar

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

set_option maxHeartbeats 1800000 in
/-- Caller-supplied sub-grope factory `hSubClean` feeding
`p1bStep3_uniEng_exterior_TMinus_with_subGropeFactory`. -/
lemma p1Graft_subGropeFactory
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U_room U_minus K_avoid_tor Z_Sraw_core : Set M}
    {K_priv : Set complexTwoSpace}
    (B : UniEngStage2BaseLiftPkg T6 dec i₁ i₂ U_room U_minus K_avoid_tor Z_Sraw_core K_priv)
    (hZSraw_disj_Uminus : Disjoint Z_Sraw_core U_minus)
    {U_priv : ∀ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
      (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet),
      (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet → Set complexTwoSpace}
    (O : RouteB07C1OutletsPkg B U_priv)
    {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32) :
    let i₂d := p1bStep3_dualStage2Outlet dec i₂
    let Z_core := Z_Sraw_core ∪ T6.Φ '' routeB07C1_h2Body5 dec i₁ i₂d ∪
      T6.Φ '' (dec.r₂ i₁).surface.image ∪
      ⋃ q : RouteB07C1MinusIdx dec i₁ i₂, O.Φ_new q '' (O.stage_new q).support
    let E_caps_sh := ⋃ x, (O.out x).chNeg_h1.capsCarrier ∪ (O.out x).chPos_h1.capsCarrier
    let E_open_sh := ⋃ x, (O.out x).chNeg_h1.openCapsCarrier ∪ (O.out x).chPos_h1.openCapsCarrier
    let G_A_cut := (B.G_A.shrinkOuterCollar hc0 hc).1
    let b_cut := u04A2A_gropeBdry G_A_cut
    have hnegα : |-routeB07C1_αExt| ≤ gropeShiftBound 3 := routeB07C1_negαExt_gb
    have hαabs : |routeB07C1_αExt| ≤ gropeShiftBound 3 := routeB07C1_αExt_gb
    have hnegα16 : |-routeB07C1_αExt| ≤ 1 / 16 := (hnegα.trans (gropeShiftBound_le_200 3)).trans (by norm_num)
    have hαabs16 : |routeB07C1_αExt| ≤ 1 / 16 := (hαabs.trans (gropeShiftBound_le_200 3)).trans (by norm_num)
    have hρ32 : routeB07C1_ρExt ≤ 1 / 32 := routeB07C1_ρExt_le32
    ∃ (G_subNeg : SmoothModelGrope4D (b_cut.subDiscRot hnegα16 routeB07C1_ρExt_pos hρ32) 2)
      (G_subPos : SmoothModelGrope4D (b_cut.subDiscRot hαabs16 routeB07C1_ρExt_pos hρ32) 2),
      SmoothModelGrope4D.bodyCarrier G_subNeg ⊆
        SmoothModelGrope4D.bodyCarrier (G_A_cut.subGropeRot hnegα routeB07C1_ρExt_pos hρ32).1 ∧
      SmoothModelGrope4D.bodyCarrier G_subPos ⊆
        SmoothModelGrope4D.bodyCarrier (G_A_cut.subGropeRot hαabs routeB07C1_ρExt_pos hρ32).1 ∧
      SmoothModelGrope4D.capsCarrier G_subNeg ⊆ E_caps_sh ∧
      SmoothModelGrope4D.capsCarrier G_subPos ⊆ E_caps_sh ∧
      SmoothModelGrope4D.openCapsCarrier G_subNeg ⊆ E_open_sh ∧
      SmoothModelGrope4D.openCapsCarrier G_subPos ⊆ E_open_sh ∧
      Disjoint (SmoothModelGrope4D.openCapsCarrier G_subNeg) (SmoothModelGrope4D.bodyCarrier G_subPos) ∧
      Disjoint (SmoothModelGrope4D.openCapsCarrier G_subPos) (SmoothModelGrope4D.bodyCarrier G_subNeg) ∧
      Disjoint G_subNeg.carrier Z_core ∧
      Disjoint G_subPos.carrier Z_core := by
  classical
  intro i₂d Z_core E_caps_sh E_open_sh G_A_cut b_cut hnegα hαabs hnegα16 hαabs16 hρ32
  let r₃d := dec.r₃ i₁ i₂d
  let α_ext := routeB07C1_αExt
  let ρ_ext := routeB07C1_ρExt
  let Idx3 := Fin B.G_A.stage.toThickened.genus ⊕ Fin B.G_A.stage.toThickened.genus
  let CovNeg := uniEngShiftedStageCover B.G_A routeB07C1_negαExt_gb routeB07C1_ρExt_pos routeB07C1_ρExt_le32
  let CovPos := uniEngShiftedStageCover B.G_A routeB07C1_αExt_gb routeB07C1_ρExt_pos routeB07C1_ρExt_le32
  obtain ⟨hbody5_sub, _, hZnew_split, hBody5_split⟩ := p1Graft_body5_props B O
  have hCh_in_Vroom (x : Idx3) :
      (O.out x).chNeg_h1.carrier ⊆ B.V_room x ∧ (O.out x).chPos_h1.carrier ⊆ B.V_room x := by
    let b_c := Sum.elim B.G_A.stage.toThickened.basisA B.G_A.stage.toThickened.basisB x
    let bN := b_c.subDisc (routeB07C1_αNeg_16 x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32
    let bP := b_c.subDisc (routeB07C1_αPos_16 x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32
    let chN := ((uniEngStageChild B.G_A x).subGrope (routeB07C1_αNeg_gb x)
      routeB07C1_ρExt_pos routeB07C1_ρExt_le32).1
    let chP := ((uniEngStageChild B.G_A x).subGrope (routeB07C1_αPos_gb x)
      routeB07C1_ρExt_pos routeB07C1_ρExt_le32).1
    constructor
    · intro y hy
      by_cases hyb : y ∈ Set.range bN.map
      · exact B.hVroom_child x (Or.inl (((uniEngStageChild B.G_A x).subGrope (routeB07C1_αNeg_gb x)
          routeB07C1_ρExt_pos routeB07C1_ρExt_le32).2.1 (SmoothModelGrope4D.bdry_subset_bodyCarrier chN hyb)))
      · exact ((O.out x).hNeg_car ⟨hy, hyb⟩).1.1
    · intro y hy
      by_cases hyb : y ∈ Set.range bP.map
      · exact B.hVroom_child x (Or.inl (((uniEngStageChild B.G_A x).subGrope (routeB07C1_αPos_gb x)
          routeB07C1_ρExt_pos routeB07C1_ρExt_le32).2.1 (SmoothModelGrope4D.bdry_subset_bodyCarrier chP hyb)))
      · exact ((O.out x).hPos_car ⟨hy, hyb⟩).1.1
  have hCh_disj_Vraw (x : Idx3) (q : RouteB07C1MinusIdx dec i₁ i₂) :
      Disjoint (O.out x).chNeg_h1.carrier (O.V_priv_raw q) ∧
      Disjoint (O.out x).chPos_h1.carrier (O.V_priv_raw q) := by
    by_cases hq : B.e_out.symm q.1 = x
    · constructor
      · rw [Set.disjoint_left]; intro y hyN hyV
        have hsub := ((O.hRaw_props q).2.1 hyV).2; rw [hq] at hsub; exact hsub (Or.inl (Or.inl (Or.inr hyN)))
      · rw [Set.disjoint_left]; intro y hyP hyV
        have hsub := ((O.hRaw_props q).2.1 hyV).2; rw [hq] at hsub; exact hsub (Or.inl (Or.inr hyP))
    · constructor
      · exact (B.hVroom_pw (Ne.symm hq)).mono (hCh_in_Vroom x).1 ((O.hRaw_props q).2.1.trans sdiff_subset)
      · exact (B.hVroom_pw (Ne.symm hq)).mono (hCh_in_Vroom x).2 ((O.hRaw_props q).2.1.trans sdiff_subset)
  let θ₀ : ℝ := Real.arcsin (8 * α_ext)
  have h8α_pos : 0 < 8 * α_ext := by have := routeB07C1_αExt_pos; positivity
  have h8α_le1 : 8 * α_ext ≤ 1 := by linarith only [routeB07C1_αExt_le16]
  have hθ₀_pos : 0 < θ₀ := Real.arcsin_pos.mpr h8α_pos
  have hsin_θ₀ : Real.sin θ₀ = 8 * α_ext := Real.sin_arcsin (by linarith only [h8α_pos]) h8α_le1
  have hρext_sinθ : ρ_ext ≤ |Real.sin θ₀| / 4 := by
    rw [hsin_θ₀, abs_of_pos h8α_pos]
    have h1 : ρ_ext ≤ Real.sin α_ext / 16 := min_le_left _ _
    have h2 : Real.sin α_ext ≤ α_ext := Real.sin_le routeB07C1_αExt_pos.le
    linarith only [h1, h2, routeB07C1_αExt_pos]
  have hCh_h1_disj_Zcore (x : Idx3) :
      Disjoint (O.out x).chNeg_h1.carrier Z_core ∧ Disjoint (O.out x).chPos_h1.carrier Z_core := by
    have hαneg_eq_θ : |routeB07C1_αNeg x| = θ₀ := by
      cases x with
      | inl _ => dsimp [routeB07C1_αNeg, θ₀, α_ext]; rw [mul_neg, Real.arcsin_neg, abs_neg, abs_of_pos hθ₀_pos]
      | inr _ => dsimp [routeB07C1_αNeg, θ₀, α_ext]; rw [mul_neg, Real.arcsin_neg, neg_neg, abs_of_pos hθ₀_pos]
    have hαpos_eq_θ : |routeB07C1_αPos x| = θ₀ := by
      cases x with
      | inl _ => dsimp [routeB07C1_αPos, θ₀, α_ext]; rw [abs_of_pos hθ₀_pos]
      | inr _ => dsimp [routeB07C1_αPos, θ₀, α_ext]; rw [abs_neg, abs_of_pos hθ₀_pos]
    have hchN_avoid := B.hGA_child_subGrope_avoid x (by rw [hαneg_eq_θ]; exact hθ₀_pos)
      (routeB07C1_αNeg_gb x) routeB07C1_ρExt_pos (by
        cases x with
        | inl _ =>
          dsimp [routeB07C1_αNeg]
          rw [mul_neg, Real.arcsin_neg, Real.sin_neg, abs_neg, hsin_θ₀, abs_of_pos h8α_pos]
          exact hρext_sinθ.trans (by rw [hsin_θ₀, abs_of_pos h8α_pos])
        | inr _ =>
          dsimp [routeB07C1_αNeg]
          rw [mul_neg, Real.arcsin_neg, neg_neg, hsin_θ₀, abs_of_pos h8α_pos]
          exact hρext_sinθ.trans (by rw [hsin_θ₀, abs_of_pos h8α_pos]))
    have hchP_avoid := B.hGA_child_subGrope_avoid x (by rw [hαpos_eq_θ]; exact hθ₀_pos)
      (routeB07C1_αPos_gb x) routeB07C1_ρExt_pos (by
        cases x with
        | inl _ =>
          dsimp [routeB07C1_αPos]; rw [hsin_θ₀, abs_of_pos h8α_pos]
          exact hρext_sinθ.trans (by rw [hsin_θ₀, abs_of_pos h8α_pos])
        | inr _ =>
          dsimp [routeB07C1_αPos]; rw [Real.sin_neg, abs_neg, hsin_θ₀, abs_of_pos h8α_pos]
          exact hρext_sinθ.trans (by rw [hsin_θ₀, abs_of_pos h8α_pos]))
    have hGen : ∀ {b' : FramedDiskBoundary M OG.obstacleWExt} {Z_av : Set M} (H : SmoothModelGrope4D b' 1),
        H.carrier ⊆ B.V_room x →
        H.carrier \ Set.range b'.map ⊆ B.V_room x \
          (Z_av ∪ T6.Φ '' ((dec.r₄ i₁ i₂d (B.e_out x)).support ∪
            ⋃ i₄, (dec.r₅ i₁ i₂d (B.e_out x) i₄).support)) →
        Disjoint (Set.range b'.map) (T6.Φ '' (r₃d.support ∪ (dec.h₃ i₁ i₂d (B.e_out x)).support)) →
        (∀ q : RouteB07C1MinusIdx dec i₁ i₂, Disjoint H.carrier (O.V_priv_raw q)) →
        Disjoint H.carrier Z_core := by
      intro b' Z_av H hH_V hH_car hb_disj hH_Vraw
      have hH_body5 : Disjoint H.carrier (T6.Φ '' routeB07C1_h2Body5 dec i₁ i₂d) := by
        rw [Set.disjoint_left]; rintro y hyH ⟨z, hz, rfl⟩
        rcases hBody5_split x hz with hr3d | h45 | ⟨x', hne', hx'⟩
        · exact (B.hVroom_sub x (hH_V hyH)).2 (Or.inl (Or.inl (Or.inl (Or.inl hr3d))))
        · by_cases hyb : T6.Φ z ∈ Set.range b'.map
          · refine Set.disjoint_left.mp hb_disj hyb ?_
            rcases h45 with ⟨z', hz', hEq'⟩
            have hz'_h3 : z' ∈ (dec.h₃ i₁ i₂d (B.e_out x)).support := by
              rcases hz' with h4 | h5
              · exact (dec.eq₄ i₁ i₂d (B.e_out x) ▸ Tower.stage _) h4
              · rcases mem_iUnion.mp h5 with ⟨i₄, hi₄⟩
                exact (dec.eq₄ i₁ i₂d (B.e_out x) ▸ Tower.child_subset _ i₄)
                  ((dec.eq₅ i₁ i₂d (B.e_out x) i₄ ▸ Tower.stage _) hi₄)
            exact ⟨z', Or.inr hz'_h3, hEq'⟩
          · exact (hH_car ⟨hyH, hyb⟩).2 (Or.inr h45)
        · exact Set.disjoint_left.mp (B.hVroom_pw hne') hx' (hH_V hyH)
      rw [Set.disjoint_left]; intro y hyH hyZ
      rcases hyZ with ((hSraw | hb5) | hr2) | hNew
      · exact Set.disjoint_left.mp hZSraw_disj_Uminus hSraw (B.hVroom_sub x (hH_V hyH)).1
      · exact Set.disjoint_left.mp hH_body5 hyH hb5
      · exact (B.hVroom_sub x (hH_V hyH)).2 (Or.inl (Or.inr hr2))
      · rcases mem_iUnion.mp hNew with ⟨q, hq⟩
        rcases hZnew_split q hq with hV | hb5
        · exact Set.disjoint_left.mp (hH_Vraw q) hyH hV
        · exact Set.disjoint_left.mp hH_body5 hyH hb5
    exact ⟨hGen (O.out x).chNeg_h1 (hCh_in_Vroom x).1 ((O.out x).hNeg_car.trans sdiff_subset)
        (hchN_avoid.2.mono_left (SmoothModelGrope4D.bdry_subset_bodyCarrier _))
        (fun q => (hCh_disj_Vraw x q).1),
      hGen (O.out x).chPos_h1 (hCh_in_Vroom x).2 ((O.out x).hPos_car.trans sdiff_subset)
        (hchP_avoid.2.mono_left (SmoothModelGrope4D.bdry_subset_bodyCarrier _))
        (fun q => (hCh_disj_Vraw x q).2)⟩
  have hBodySub_A (j : Fin B.G_A.stage.toThickened.genus) :
      SmoothModelGrope4D.bodyCarrier (O.out (Sum.inl j)).chNeg_h1 ⊆
        SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (B.G_A.childA j)
          (abs_arcsin_eight_le_gropeShiftBound hnegα) routeB07C1_ρExt_pos hρ32).1 := fun y hy => by
    rw [(O.out (Sum.inl j)).hNeg_body] at hy
    change y ∈ (SmoothModelGrope4D.subGrope (B.G_A.childA j)
      (abs_arcsin_eight_le_gropeShiftBound hnegα) routeB07C1_ρExt_pos hρ32).1.stage.toThickened.thickening at hy
    exact Or.inl (Or.inl hy)
  have hBodySub_B (j : Fin B.G_A.stage.toThickened.genus) :
      SmoothModelGrope4D.bodyCarrier (O.out (Sum.inr j)).chNeg_h1 ⊆
        SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (B.G_A.childB j)
          (show |-Real.arcsin (8 * (-routeB07C1_αExt))| ≤ gropeShiftBound 2 by
            rw [abs_neg]; exact abs_arcsin_eight_le_gropeShiftBound hnegα)
          routeB07C1_ρExt_pos hρ32).1 := fun y hy => by
    rw [(O.out (Sum.inr j)).hNeg_body] at hy
    change y ∈ (SmoothModelGrope4D.subGrope (B.G_A.childB j)
      (show |-Real.arcsin (8 * (-routeB07C1_αExt))| ≤ gropeShiftBound 2 by
        rw [abs_neg]; exact abs_arcsin_eight_le_gropeShiftBound hnegα)
      routeB07C1_ρExt_pos hρ32).1.stage.toThickened.thickening at hy
    exact Or.inl (Or.inl hy)
  have hOpenN_disj (x : Idx3) : Disjoint (O.out x).chNeg_h1.openCapsCarrier
      (uniEngShiftedStageCover B.G_A hnegα routeB07C1_ρExt_pos hρ32 ∪
        (⋃ l, (O.out (Sum.inl l)).chNeg_h1.bodyCarrier) ∪
        (⋃ l, (O.out (Sum.inr l)).chNeg_h1.bodyCarrier)) := by
    rw [Set.disjoint_left]; intro y hyO hBad
    have hO := (O.out x).hNeg_open hyO
    rcases hBad with (hCov | hLA) | hLB
    · exact hO.1.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hCov)))))
    · rcases mem_iUnion.mp hLA with ⟨l, hl⟩
      by_cases hxl : x = Sum.inl l
      · subst hxl; exact Set.disjoint_left.mp (step1_grope_openCaps_disj_body (O.out (Sum.inl l)).chNeg_h1) hyO hl
      · exact Set.disjoint_left.mp (B.hVroom_pw hxl) hO.1.1 ((hCh_in_Vroom (Sum.inl l)).1 (Or.inl hl))
    · rcases mem_iUnion.mp hLB with ⟨l, hl⟩
      by_cases hxl : x = Sum.inr l
      · subst hxl; exact Set.disjoint_left.mp (step1_grope_openCaps_disj_body (O.out (Sum.inr l)).chNeg_h1) hyO hl
      · exact Set.disjoint_left.mp (B.hVroom_pw hxl) hO.1.1 ((hCh_in_Vroom (Sum.inr l)).1 (Or.inl hl))
  obtain ⟨G_subNeg, hSN_body, hSN_caps, hSN_open, hSN_car⟩ :=
    p1bStep3_uniEng_subGropeRot_replace_children_h3_to_h2 B.G_A hnegα routeB07C1_ρExt_pos hρ32
      (fun j => (O.out (Sum.inl j)).chNeg_h1) (fun j => (O.out (Sum.inr j)).chNeg_h1)
      hBodySub_A hBodySub_B (fun j => hOpenN_disj (Sum.inl j)) (fun j => hOpenN_disj (Sum.inr j)) hc0 hc
  have hBodySub_AP (j : Fin B.G_A.stage.toThickened.genus) :
      SmoothModelGrope4D.bodyCarrier (O.out (Sum.inl j)).chPos_h1 ⊆
        SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (B.G_A.childA j)
          (abs_arcsin_eight_le_gropeShiftBound hαabs) routeB07C1_ρExt_pos hρ32).1 := fun y hy => by
    rw [(O.out (Sum.inl j)).hPos_body] at hy
    change y ∈ (SmoothModelGrope4D.subGrope (B.G_A.childA j)
      (abs_arcsin_eight_le_gropeShiftBound hαabs) routeB07C1_ρExt_pos hρ32).1.stage.toThickened.thickening at hy
    exact Or.inl (Or.inl hy)
  have hBodySub_BP (j : Fin B.G_A.stage.toThickened.genus) :
      SmoothModelGrope4D.bodyCarrier (O.out (Sum.inr j)).chPos_h1 ⊆
        SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (B.G_A.childB j)
          (show |-Real.arcsin (8 * routeB07C1_αExt)| ≤ gropeShiftBound 2 by
            rw [abs_neg]; exact abs_arcsin_eight_le_gropeShiftBound hαabs)
          routeB07C1_ρExt_pos hρ32).1 := fun y hy => by
    rw [(O.out (Sum.inr j)).hPos_body] at hy
    change y ∈ (SmoothModelGrope4D.subGrope (B.G_A.childB j)
      (show |-Real.arcsin (8 * routeB07C1_αExt)| ≤ gropeShiftBound 2 by
        rw [abs_neg]; exact abs_arcsin_eight_le_gropeShiftBound hαabs)
      routeB07C1_ρExt_pos hρ32).1.stage.toThickened.thickening at hy
    exact Or.inl (Or.inl hy)
  have hOpenP_disj (x : Idx3) : Disjoint (O.out x).chPos_h1.openCapsCarrier
      (uniEngShiftedStageCover B.G_A hαabs routeB07C1_ρExt_pos hρ32 ∪
        (⋃ l, (O.out (Sum.inl l)).chPos_h1.bodyCarrier) ∪
        (⋃ l, (O.out (Sum.inr l)).chPos_h1.bodyCarrier)) := by
    rw [Set.disjoint_left]; intro y hyO hBad
    have hO := (O.out x).hPos_open hyO
    rcases hBad with (hCov | hLA) | hLB
    · exact hO.1.2 (Or.inl (Or.inl (Or.inl (Or.inr hCov))))
    · rcases mem_iUnion.mp hLA with ⟨l, hl⟩
      by_cases hxl : x = Sum.inl l
      · subst hxl; exact Set.disjoint_left.mp (step1_grope_openCaps_disj_body (O.out (Sum.inl l)).chPos_h1) hyO hl
      · exact Set.disjoint_left.mp (B.hVroom_pw hxl) hO.1.1 ((hCh_in_Vroom (Sum.inl l)).2 (Or.inl hl))
    · rcases mem_iUnion.mp hLB with ⟨l, hl⟩
      by_cases hxl : x = Sum.inr l
      · subst hxl; exact Set.disjoint_left.mp (step1_grope_openCaps_disj_body (O.out (Sum.inr l)).chPos_h1) hyO hl
      · exact Set.disjoint_left.mp (B.hVroom_pw hxl) hO.1.1 ((hCh_in_Vroom (Sum.inr l)).2 (Or.inl hl))
  obtain ⟨G_subPos, hSP_body, hSP_caps, hSP_open, hSP_car⟩ :=
    p1bStep3_uniEng_subGropeRot_replace_children_h3_to_h2 B.G_A hαabs routeB07C1_ρExt_pos hρ32
      (fun j => (O.out (Sum.inl j)).chPos_h1) (fun j => (O.out (Sum.inr j)).chPos_h1)
      hBodySub_AP hBodySub_BP (fun j => hOpenP_disj (Sum.inl j)) (fun j => hOpenP_disj (Sum.inr j)) hc0 hc
  have hStage_disj_Zcore : ∀ {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound 3)
      (hρs : ρ_ext ≤ |Real.sin β| / 8)
      (hCov_sub : uniEngShiftedStageCover B.G_A hβ routeB07C1_ρExt_pos hρ32 ⊆ CovNeg ∪ CovPos),
      Disjoint ((G_A_cut.rotNegPiDivTwo.stage.subStage (hβ.trans (gropeShiftBound_le_200 3))
        routeB07C1_ρExt_pos hρ32).toThickened.thickening) Z_core := by
    intro β hβ0 hβ hρs hCov_sub
    have hSub_cov :=
      shrinkOuterCollar_rotSubStage_subset_uniEngShiftedStageCover B.G_A hβ routeB07C1_ρExt_pos hρ32 hc0 hc
    have hSub_GA : ((G_A_cut.rotNegPiDivTwo.stage.subStage (hβ.trans (gropeShiftBound_le_200 3))
        routeB07C1_ρExt_pos hρ32).toThickened.thickening) ⊆ B.G_A.carrier :=
      hSub_cov.trans ((uniEngShiftedStageCover_subset_thickening B.G_A hβ routeB07C1_ρExt_pos hρ32).trans
        (fun _ hy => Or.inl (Or.inl (Or.inl hy))))
    have hDisj_h2d := (B.hGA_shiftedCover_avoid hβ0 hβ routeB07C1_ρExt_pos hρs).2 hc0 hc
    rw [Set.disjoint_left]; intro y hyS hyZ
    rcases hyZ with ((hSraw | hb5) | hr2) | hNew
    · exact Set.disjoint_left.mp B.hGA_car_disj_ZSraw (hSub_GA hyS) hSraw
    · exact Set.disjoint_left.mp hDisj_h2d hyS (image_mono hbody5_sub hb5)
    · exact Set.disjoint_left.mp B.hGA_car_disj_r2 (hSub_GA hyS) hr2
    · rcases mem_iUnion.mp hNew with ⟨q, hq⟩
      rcases hZnew_split q hq with hV | hb5
      · rcases hCov_sub (hSub_cov hyS) with hCN | hCP
        · exact ((O.hRaw_props q).2.1 hV).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hCN)))))))
        · exact ((O.hRaw_props q).2.1 hV).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hCP))))))
      · exact Set.disjoint_left.mp hDisj_h2d hyS (image_mono hbody5_sub hb5)
  refine ⟨G_subNeg, G_subPos, hSN_body, hSP_body, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hSN_caps]; refine union_subset (iUnion_subset fun j => ?_) (iUnion_subset fun j => ?_)
    · exact subset_union_left.trans (subset_iUnion (fun x =>
        (O.out x).chNeg_h1.capsCarrier ∪ (O.out x).chPos_h1.capsCarrier) (Sum.inl j))
    · exact subset_union_left.trans (subset_iUnion (fun x =>
        (O.out x).chNeg_h1.capsCarrier ∪ (O.out x).chPos_h1.capsCarrier) (Sum.inr j))
  · rw [hSP_caps]; refine union_subset (iUnion_subset fun j => ?_) (iUnion_subset fun j => ?_)
    · exact subset_union_right.trans (subset_iUnion (fun x =>
        (O.out x).chNeg_h1.capsCarrier ∪ (O.out x).chPos_h1.capsCarrier) (Sum.inl j))
    · exact subset_union_right.trans (subset_iUnion (fun x =>
        (O.out x).chNeg_h1.capsCarrier ∪ (O.out x).chPos_h1.capsCarrier) (Sum.inr j))
  · rw [hSN_open]; refine union_subset (iUnion_subset fun j => ?_) (iUnion_subset fun j => ?_)
    · exact subset_union_left.trans (subset_iUnion (fun x =>
        (O.out x).chNeg_h1.openCapsCarrier ∪ (O.out x).chPos_h1.openCapsCarrier) (Sum.inl j))
    · exact subset_union_left.trans (subset_iUnion (fun x =>
        (O.out x).chNeg_h1.openCapsCarrier ∪ (O.out x).chPos_h1.openCapsCarrier) (Sum.inr j))
  · rw [hSP_open]; refine union_subset (iUnion_subset fun j => ?_) (iUnion_subset fun j => ?_)
    · exact subset_union_right.trans (subset_iUnion (fun x =>
        (O.out x).chNeg_h1.openCapsCarrier ∪ (O.out x).chPos_h1.openCapsCarrier) (Sum.inl j))
    · exact subset_union_right.trans (subset_iUnion (fun x =>
        (O.out x).chNeg_h1.openCapsCarrier ∪ (O.out x).chPos_h1.openCapsCarrier) (Sum.inr j))
  · rw [hSN_open, Set.disjoint_left]; intro y hyO hyPB
    have hyx : ∃ x : Idx3, y ∈ (O.out x).chNeg_h1.openCapsCarrier := by
      rcases hyO with hA | hB
      · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact ⟨Sum.inl j, hj⟩
      · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact ⟨Sum.inr j, hj⟩
    rcases hyx with ⟨x, hx⟩
    have hO := (O.out x).hNeg_open hx
    rcases hSP_car (Or.inl hyPB) with (hSt | hPA) | hPB
    · exact hO.1.2 (Or.inl (Or.inl (Or.inl (Or.inr
        (shrinkOuterCollar_rotSubStage_subset_uniEngShiftedStageCover B.G_A hαabs routeB07C1_ρExt_pos hρ32 hc0 hc hSt)))))
    · rcases mem_iUnion.mp hPA with ⟨l, hl⟩
      by_cases hxl : x = Sum.inl l
      · subst hxl; exact Set.disjoint_left.mp (O.out (Sum.inl l)).hPair_disj (Or.inr (step1_grope_openCaps_sub_caps _ hx)) hl
      · exact Set.disjoint_left.mp (B.hVroom_pw hxl) hO.1.1 ((hCh_in_Vroom (Sum.inl l)).2 hl)
    · rcases mem_iUnion.mp hPB with ⟨l, hl⟩
      by_cases hxl : x = Sum.inr l
      · subst hxl; exact Set.disjoint_left.mp (O.out (Sum.inr l)).hPair_disj (Or.inr (step1_grope_openCaps_sub_caps _ hx)) hl
      · exact Set.disjoint_left.mp (B.hVroom_pw hxl) hO.1.1 ((hCh_in_Vroom (Sum.inr l)).2 hl)
  · rw [hSP_open, Set.disjoint_left]; intro y hyO hyNB
    have hyx : ∃ x : Idx3, y ∈ (O.out x).chPos_h1.openCapsCarrier := by
      rcases hyO with hA | hB
      · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact ⟨Sum.inl j, hj⟩
      · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact ⟨Sum.inr j, hj⟩
    rcases hyx with ⟨x, hx⟩
    have hO := (O.out x).hPos_open hx
    rcases hSN_car (Or.inl hyNB) with (hSt | hNA) | hNB
    · exact hO.1.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (shrinkOuterCollar_rotSubStage_subset_uniEngShiftedStageCover B.G_A hnegα routeB07C1_ρExt_pos hρ32 hc0 hc hSt))))))
    · rcases mem_iUnion.mp hNA with ⟨l, hl⟩
      by_cases hxl : x = Sum.inl l
      · subst hxl; exact Set.disjoint_left.mp (O.out (Sum.inl l)).hPair_disj hl (Or.inr (step1_grope_openCaps_sub_caps _ hx))
      · exact Set.disjoint_left.mp (B.hVroom_pw hxl) hO.1.1 ((hCh_in_Vroom (Sum.inl l)).1 hl)
    · rcases mem_iUnion.mp hNB with ⟨l, hl⟩
      by_cases hxl : x = Sum.inr l
      · subst hxl; exact Set.disjoint_left.mp (O.out (Sum.inr l)).hPair_disj hl (Or.inr (step1_grope_openCaps_sub_caps _ hx))
      · exact Set.disjoint_left.mp (B.hVroom_pw hxl) hO.1.1 ((hCh_in_Vroom (Sum.inr l)).1 hl)
  · refine Disjoint.mono_left hSN_car (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_)
    · exact hStage_disj_Zcore (neg_ne_zero.mpr routeB07C1_αExt_pos.ne') hnegα
        (by rw [Real.sin_neg, abs_neg, abs_of_pos routeB07C1_sin_αExt_pos]; exact routeB07C1_ρExt_le_sin8)
        subset_union_left
    · exact disjoint_iUnion_left.mpr fun j => (hCh_h1_disj_Zcore (Sum.inl j)).1
    · exact disjoint_iUnion_left.mpr fun j => (hCh_h1_disj_Zcore (Sum.inr j)).1
  · refine Disjoint.mono_left hSP_car (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_)
    · exact hStage_disj_Zcore routeB07C1_αExt_pos.ne' hαabs
        (by rw [abs_of_pos routeB07C1_sin_αExt_pos]; exact routeB07C1_ρExt_le_sin8)
        subset_union_right
    · exact disjoint_iUnion_left.mpr fun j => (hCh_h1_disj_Zcore (Sum.inl j)).2
    · exact disjoint_iUnion_left.mpr fun j => (hCh_h1_disj_Zcore (Sum.inr j)).2

end P1GraftSubGropeFactory

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1Graft_subGropeFactory
