import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_Sub2Reduction4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4BodyPush_Assemble4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ProperThin4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2B — Sublemmas 2B.2 & 2B.4 (`OAI_SwarmP1BDirect_Step2_Stage6Gauge4D`)

Proves:
1. `p1bStep2_sub2_stage6GaugeTwist_uncond : P1BDirectV2Step2B_Sub2_Stage6GaugeTwist` Localized Stage-6 `swarmNormalGauge` twisting across all `ER.extra.B_tower.Terminal` stages via
   `l4BodyPush_stage3_handleGauge` + `l4BodyPush_surfaceGauge_openDiffeo`, preserving `tower`, `L`,
   `collar`, `baseCarrier`, all `D.Q.dual` clearances (including `dual_L_clear` via
   `audit_p1bStep2_extra_dual_L_clear`), and `stage1_patch_core_iff`.
2. `p1bStep2_sub4_outletDiskAndProperThin_uncond : P1BDirectV2Step2B_Sub4_OutletDiskAndProperThin` Applies `l4Disk_outletDisk_of_balanced_angleLift` inside `NWC.Ω_star`, proves an open-base
   twisted Stage-6 outer collar avoids `(R6 k).extra.T6.baseCarrier` using `TW.outlet_germ`,
   `p1bStep2_terminalBoundary_eq_stage6_outgoing`, and `l4BodyPush_swarmNormalGauge_rotates_collarRadial`,
   precomposes the normal fiber with a smooth global diffeomorphism `φ_δ : Euc2 → Euc2` equal to `id`
   near `0` (preserving `F.collar`) mapping `ClosedD2` into `closedBall 0 δ`, and properly thins via
   `SmoothCap4D.thinNormal`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

open private cinfFramedDisc_of_global_smooth_l4 from Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D

/-! ## Section 1 — `Tower.extend` Support & Admissibility Disjointness Helpers -/

section TowerExtendHelpers
private lemma p1bStep2_oneStage_support_eq (st : TowerStage .partiallyCapped) : (Tower.attach st (fun o => Tower.terminal (st.outletCircle o))).support = st.support :=
  union_eq_left.mpr (iUnion_subset fun o => (st.tips o).trans st.nostrict)
private lemma p1bStep2_oneStage_interior_eq (st : TowerStage .partiallyCapped) : (Tower.attach st (fun o => Tower.terminal (st.outletCircle o))).interiorSupport = st.interiorSupport := by
  rw [Tower.interiorSupport, p1bStep2_oneStage_support_eq, st.interiorSupport_eq]; rfl
private lemma p1bStep2_extend_child_sub (B : Tower) (ch : B.Terminal → Tower) (s : B.Terminal) : (ch s).support ⊆ (B.extend ch).support := by
  induction B with
  | terminal _ => exact Subset.rfl
  | attach r kid ih =>
    exact (ih s.1 (fun t => ch ⟨s.1, t⟩) s.2).trans (Tower.child_subset (fun i => (kid i).extend fun t => ch ⟨i, t⟩) s.1)
private lemma p1bStep2_extend_support_sub (B : Tower) (ch : B.Terminal → Tower) : (B.extend ch).support ⊆ B.support ∪ ⋃ s : B.Terminal, (ch s).support := by
  induction B with
  | terminal _ => intro x hx; exact Or.inr (mem_iUnion.mpr ⟨(), hx⟩)
  | attach r kid ih =>
    intro x hx; rcases hx with hr | hk
    · exact Or.inl (Tower.stage kid hr)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hk
      rcases ih i (fun t => ch ⟨i, t⟩) hi with hb | hc
      · exact Or.inl (Tower.child_subset kid i hb)
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hc; exact Or.inr (mem_iUnion.mpr ⟨⟨i, j⟩, hj⟩)
private lemma p1bStep2_extend_base_sub (B : Tower) (ch : B.Terminal → Tower) (hB : B.Admissible) (hExt : (B.extend ch).Admissible)
    (hTop : SameBoundaryGerm (B.extend ch).attachingBoundary.chart B.attachingBoundary.chart) :
    B.support ⊆ (B.extend ch).support := by
  induction B with
  | terminal g =>
    intro x hx; exact (ch ()).inlet_subset (hTop.framedCircle_image_eq.symm ▸ hx)
  | attach r kid ih =>
    intro x hx; rcases hx with hr | hk
    · exact Tower.stage (fun i => (kid i).extend fun t => ch ⟨i, t⟩) hr
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hk
      exact Tower.child_subset (fun j => (kid j).extend fun t => ch ⟨j, t⟩) i (ih i (fun t => ch ⟨i, t⟩) (hB.sub i) (hExt.sub i) ((hExt.entry i).trans (hB.entry i).symm) hi)
private lemma p1bStep2_extend_child_int_sub (B : Tower) (ch : B.Terminal → Tower) (hExt : (B.extend ch).Admissible) (s : B.Terminal) : (ch s).interiorSupport ⊆ (B.extend ch).interiorSupport := by
  induction B with
  | terminal _ => exact Subset.rfl
  | attach r kid ih =>
    intro x hx
    have hxi := ih s.1 (fun t => ch ⟨s.1, t⟩) (hExt.sub s.1) s.2 hx
    exact ⟨Tower.child_subset (fun i => (kid i).extend fun t => ch ⟨i, t⟩) s.1 hxi.1, fun hb => disjoint_left.mp (hExt.interior_disjoint s.1) hxi (r.inlet_subset hb)⟩
private lemma p1bStep2_extend_base_disj_child_int (B : Tower) (ch : B.Terminal → Tower) (hB : B.Admissible) (hExt : (B.extend ch).Admissible)
    (hTop : SameBoundaryGerm (B.extend ch).attachingBoundary.chart B.attachingBoundary.chart)
    (s : B.Terminal) : Disjoint B.support (ch s).interiorSupport := by
  induction B with
  | terminal g =>
    rw [disjoint_left]; intro x hx hxi; exact hxi.2 (hTop.framedCircle_image_eq.symm ▸ hx)
  | attach r kid ih =>
    rcases s with ⟨i, j⟩
    have hxi_sub := p1bStep2_extend_child_int_sub (kid i) (fun t => ch ⟨i, t⟩) (hExt.sub i) j
    refine Disjoint.union_left ((hExt.interior_disjoint i).symm.mono_right hxi_sub) (disjoint_iUnion_left.mpr fun i' => ?_)
    by_cases he : i' = i
    · subst he; exact ih i' (fun t => ch ⟨i', t⟩) (hB.sub i') (hExt.sub i') ((hExt.entry i').trans (hB.entry i').symm) j
    · rw [disjoint_left]; intro x hx' hx
      by_cases hxb : x ∈ (kid i').attachingBoundary.support
      · rw [(hB.entry i').framedCircle_image_eq] at hxb
        exact disjoint_left.mp (hExt.interior_disjoint i) (hxi_sub hx) ((r.tips i').trans r.nostrict hxb)
      · have htop' : SameBoundaryGerm ((kid i').extend fun t => ch ⟨i', t⟩).attachingBoundary.chart (kid i').attachingBoundary.chart := (hExt.entry i').trans (hB.entry i').symm
        exact disjoint_left.mp (hExt.apart he) ⟨p1bStep2_extend_base_sub (kid i') _ (hB.sub i') (hExt.sub i') htop' hx', fun h => hxb (htop'.framedCircle_image_eq ▸ h)⟩ (hxi_sub hx)
private lemma p1bStep2_extend_pairwise_child_disj (B : Tower) (ch : B.Terminal → Tower) (hExt : (B.extend ch).Admissible) {s s' : B.Terminal} (hne : s' ≠ s) :
    Disjoint (ch s').support (ch s).interiorSupport := by
  induction B with
  | terminal _ => rcases s with ⟨⟩; rcases s' with ⟨⟩; exact (hne rfl).elim
  | attach r kid ih =>
    rcases s with ⟨i, j⟩; rcases s' with ⟨i', j'⟩
    by_cases he : i' = i
    · subst he; exact ih i' (fun t => ch ⟨i', t⟩) (hExt.sub i') (fun h => hne (by rw [h]))
    · exact (hExt.sibling_interior_disjoint (Ne.symm he)).symm.mono (p1bStep2_extend_child_sub (kid i') (fun t => ch ⟨i', t⟩) j')
        (p1bStep2_extend_child_int_sub (kid i) (fun t => ch ⟨i, t⟩) (hExt.sub i) j)
private lemma p1bStep2_extend_top_germ (B : Tower) (ch : B.Terminal → Tower) (hLev : B.HasLevels (List.replicate 5 .uncapped)) :
    SameBoundaryGerm (B.extend ch).attachingBoundary.chart B.attachingBoundary.chart := by
  cases B with
  | terminal _ => simp [Tower.HasLevels] at hLev
  | attach _ _ => exact SameBoundaryGerm.refl
private lemma p1bStep2_tower_terminal_finite : ∀ B : Tower, Finite B.Terminal
  | .terminal _ => inferInstanceAs (Finite Unit)
  | .attach r kid =>
    have : Finite r.Outlet := inferInstance
    have : ∀ i, Finite (kid i).Terminal := fun i => p1bStep2_tower_terminal_finite (kid i)
    inferInstanceAs (Finite (Σ i, (kid i).Terminal))
end TowerExtendHelpers

/-! ## Section 2 — Sublemma 2B.2 (`p1bStep2_sub2_stage6GaugeTwist_uncond`) -/

section Sub2Stage6Gauge

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

/-- Precompose `P1BDirectRerootedSixLevel` by an open diffeomorphism `Ψ : W_tw ≃ W_tw` fixing `tower.support ∪ L`. -/
private lemma p1bStep2_precomp_sixLevel {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D} {k : OG.κ} (T : P1BDirectRerootedSixLevel D H5.U k)
    (hInv : ∃ Ξ : M → complexTwoSpace, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Ξ (T.Φ '' T.W) ∧ ∀ y : T.Φ '' T.W, Ξ y.1 = (T.chart y).1)
    {W_tw : Set complexTwoSpace} {Ψ Ψ_inv : complexTwoSpace → complexTwoSpace}
    (hWtw_o : IsOpen W_tw) (hWtw_sub : W_tw ⊆ T.W) (hBase_sub : T.tower.support ∪ T.L ⊆ W_tw)
    (hΨ_maps : MapsTo Ψ W_tw W_tw) (hΨinv_maps : MapsTo Ψ_inv W_tw W_tw)
    (hLeft : LeftInvOn Ψ_inv Ψ W_tw) (hRight : RightInvOn Ψ_inv Ψ W_tw)
    (hΨ_cd : ContDiffOn ℝ ∞ Ψ W_tw) (hΨinv_cd : ContDiffOn ℝ ∞ Ψ_inv W_tw)
    (hΨ_bij : ∀ z ∈ W_tw, Function.Bijective (fderiv ℝ Ψ z))
    (hΨ_fix : ∀ z ∈ T.tower.support ∪ T.L, Ψ z = z) :
    ∃ T' : P1BDirectRerootedSixLevel D H5.U k, T'.tower = T.tower ∧ T'.L = T.L ∧ T'.collar.collarMap = T.collar.collarMap ∧ T'.W = W_tw ∧ T'.Φ = T.Φ ∘ Ψ ∧ T'.Φ '' T'.W = T.Φ '' W_tw ∧
      ∃ Ξ : M → complexTwoSpace, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Ξ (T'.Φ '' T'.W) ∧ ∀ y : T'.Φ '' T'.W, Ξ y.1 = (T'.chart y).1 := by classical
  have hΨ_img : Ψ '' W_tw = W_tw := subset_antisymm (image_subset_iff.mpr hΨ_maps) (fun y hy => ⟨Ψ_inv y, hΨinv_maps hy, hRight hy⟩)
  have hV_eq : (T.Φ ∘ Ψ) '' W_tw = T.Φ '' W_tw := by rw [image_comp, hΨ_img]
  have hV_open : IsOpen ((T.Φ ∘ Ψ) '' W_tw) := by
    rw [hV_eq]
    let V_sub : Set (T.Φ '' T.W) := T.chart ⁻¹' ((Subtype.val : T.W → complexTwoSpace) ⁻¹' W_tw)
    have hEq_sub : Subtype.val '' V_sub = T.Φ '' W_tw := by
      ext y; constructor
      · rintro ⟨⟨y, hyV⟩, hyS, rfl⟩
        exact ⟨(T.chart ⟨y, hyV⟩).1, hyS, by rw [T.chart_eq (T.chart ⟨y, hyV⟩), Homeomorph.symm_apply_apply]⟩
      · rintro ⟨z, hzW, rfl⟩
        refine ⟨⟨T.Φ z, ⟨z, hWtw_sub hzW, rfl⟩⟩, ?_, rfl⟩
        have heq : (⟨T.Φ z, ⟨z, hWtw_sub hzW, rfl⟩⟩ : T.Φ '' T.W) = T.chart.symm ⟨z, hWtw_sub hzW⟩ := Subtype.ext (T.chart_eq ⟨z, hWtw_sub hzW⟩)
        change (T.chart ⟨T.Φ z, ⟨z, hWtw_sub hzW, rfl⟩⟩).1 ∈ W_tw; rw [heq, Homeomorph.apply_symm_apply]; exact hzW
    rw [← hEq_sub]; exact T.openV.isOpenMap_subtype_val V_sub ((hWtw_o.preimage continuous_subtype_val).preimage T.chart.continuous)
  have hInj : InjOn (T.Φ ∘ Ψ) W_tw := fun x hx y hy hxy => by
    have h := congrArg Ψ_inv (T.injective (hWtw_sub (hΨ_maps hx)) (hWtw_sub (hΨ_maps hy)) hxy)
    rwa [hLeft hx, hLeft hy] at h
  have hSmooth : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ (T.Φ ∘ Ψ) W_tw := (T.smooth.mono hWtw_sub).comp (contMDiffOn_iff_contDiffOn.mpr hΨ_cd) hΨ_maps
  have hReg : ∀ z ∈ W_tw, Function.Bijective (fderiv ℝ (chartAt Euc4 ((T.Φ ∘ Ψ) z) ∘ (T.Φ ∘ Ψ)) z) := fun z hz => by
    have hΨz : Ψ z ∈ T.W := hWtw_sub (hΨ_maps hz)
    have h1 : ContDiffAt ℝ ∞ (chartAt Euc4 (T.Φ (Ψ z)) ∘ T.Φ) (Ψ z) := contMDiffAt_iff_contDiffAt.mp
      ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (Ψ z) (T.smooth.contMDiffAt (T.openW.mem_nhds hΨz)))
    have hch := (h1.differentiableAt (by simp)).hasFDerivAt.comp z ((hΨ_cd.contDiffAt (hWtw_o.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (T.Φ (Ψ z)) ∘ T.Φ) ∘ Ψ) z); rw [hch.fderiv]; exact (T.regular (Ψ z) hΨz).comp (hΨ_bij z hz)
  obtain ⟨Ξ₀, hΞ₀_cd, hΞ₀_eq⟩ := hInv
  have hΞ₀_apply (z : complexTwoSpace) (hzTW : z ∈ T.W) : Ξ₀ (T.Φ z) = z := by
    have h1 := hΞ₀_eq ⟨T.Φ z, ⟨z, hzTW, rfl⟩⟩
    have h2 : (⟨T.Φ z, ⟨z, hzTW, rfl⟩⟩ : T.Φ '' T.W) = T.chart.symm ⟨z, hzTW⟩ := Subtype.ext (T.chart_eq ⟨z, hzTW⟩)
    rw [h2, Homeomorph.apply_symm_apply] at h1; rwa [← T.chart_eq ⟨z, hzTW⟩] at h1
  have hΞ₀_maps : MapsTo Ξ₀ ((T.Φ ∘ Ψ) '' W_tw) W_tw := by rw [hV_eq]; rintro _ ⟨z, hzW, rfl⟩; rw [hΞ₀_apply z (hWtw_sub hzW)]; exact hzW
  have hVsub : (T.Φ ∘ Ψ) '' W_tw ⊆ T.Φ '' T.W := by rw [hV_eq]; exact image_mono hWtw_sub
  let φ_tw : ((T.Φ ∘ Ψ) '' W_tw) ≃ₜ W_tw :=
    { toFun := fun y => ⟨Ψ_inv (Ξ₀ y.1), hΨinv_maps (hΞ₀_maps y.2)⟩, invFun := fun z => ⟨(T.Φ ∘ Ψ) z.1, ⟨z.1, z.2, rfl⟩⟩,
      left_inv := fun ⟨_, z, hzW, rfl⟩ => Subtype.ext <| by
        change T.Φ (Ψ (Ψ_inv (Ξ₀ (T.Φ (Ψ z))))) = T.Φ (Ψ z); rw [hΞ₀_apply (Ψ z) (hWtw_sub (hΨ_maps hzW)), hRight (hΨ_maps hzW)]
      right_inv := fun ⟨z, hzW⟩ => Subtype.ext <| by
        change Ψ_inv (Ξ₀ (T.Φ (Ψ z))) = z; rw [hΞ₀_apply (Ψ z) (hWtw_sub (hΨ_maps hzW)), hLeft hzW]
      continuous_toFun := Continuous.subtype_mk ((hΨinv_cd.continuousOn.comp (hΞ₀_cd.continuousOn.mono hVsub) hΞ₀_maps).comp_continuous continuous_subtype_val (fun y => y.2)) _
      continuous_invFun := Continuous.subtype_mk (hSmooth.continuousOn.comp_continuous continuous_subtype_val (fun z => z.2)) _ }
  exact ⟨{
    tower := T.tower, admissible := T.admissible, levels := T.levels, uncapped_nonempty := T.uncapped_nonempty
    W := W_tw, Φ := T.Φ ∘ Ψ, chart := φ_tw, openW := hWtw_o, openV := hV_open, chart_eq := fun _ => rfl
    smooth := hSmooth, regular := hReg, injective := hInj, L := T.L, compactL := T.compactL, base_sub := hBase_sub
    image_sub := by rw [hV_eq]; exact (image_mono hWtw_sub).trans T.image_sub
    innerBoundary := T.innerBoundary, collar := T.collar, collar_sub_stage1 := T.collar_sub_stage1
    R := T.R, R_pos := T.R_pos, t₀ := T.t₀, t₀_lt := T.t₀_lt
    product_eq := fun p hlo hhi => let ⟨hzL, hEq⟩ := T.product_eq p hlo hhi; ⟨hzL, by change T.Φ (Ψ _) = _; rw [hΨ_fix _ (Or.inr hzL), hEq]⟩
    old_inner_far := T.old_inner_far
    base_clear := by
      rw [show (T.Φ ∘ Ψ) '' T.tower.interiorSupport = T.Φ '' T.tower.interiorSupport from image_congr fun z hz => by change T.Φ (Ψ z) = T.Φ z; rw [hΨ_fix z (Or.inl (T.tower.nostrict hz))]]
      exact T.base_clear
    D_o := T.D_o, U_mod := T.U_mod, D_diffeo := T.D_diffeo, D_germ := T.D_germ
    model_open := T.model_open, model_disk := T.model_disk, model_avoid := T.model_avoid, model_pair := T.model_pair },
    rfl, rfl, rfl, rfl, rfl, hV_eq, Ψ_inv ∘ Ξ₀,
    (contMDiffOn_iff_contDiffOn.mpr hΨinv_cd).comp (hΞ₀_cd.mono hVsub) hΞ₀_maps, fun _ => rfl⟩

set_option maxHeartbeats 3200000 in
/-- **Unconditional Proof of Step 2B Sublemma 2B.2 (`P1BDirectV2Step2B_Sub2_Stage6GaugeTwist`)**:
Folds `l4BodyPush_stage3_handleGauge` + `l4BodyPush_surfaceGauge_openDiffeo` over all Stage-6
surfaces `ER.extra.stage6 s`, preserving `tower`, `L`, `collar`, `baseCarrier`, all `D.Q.dual`
clearances (including `dual_L_clear`), and `stage1_patch_core_iff`. -/
theorem p1bStep2_sub2_stage6GaugeTwist_uncond : P1BDirectV2Step2B_Sub2_Stage6GaugeTwist := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 k ER m
  let E := ER.extra; let T := E.T6
  let ch (s : E.B_tower.Terminal) : Tower := Tower.attach (E.stage6 s) (fun o => Tower.terminal ((E.stage6 s).outletCircle o))
  have hExt_adm : (E.B_tower.extend ch).Admissible := E.tower_eq ▸ T.admissible
  have hTop : SameBoundaryGerm (E.B_tower.extend ch).attachingBoundary.chart E.B_tower.attachingBoundary.chart := p1bStep2_extend_top_germ E.B_tower ch E.B_levels
  have : Finite E.B_tower.Terminal := p1bStep2_tower_terminal_finite E.B_tower
  let _ : Fintype E.B_tower.Terminal := Fintype.ofFinite E.B_tower.Terminal
  choose h hsm hgen hbase hfirst using fun s : E.B_tower.Terminal => l4BodyPush_stage3_handleGauge (E.stage6 s).surface.sites (m s)
  have hh (s : E.B_tower.Terminal) : Continuous (h s) := continuous_iff_continuousAt.mpr fun v => (hsm s v).continuousAt
  let K_rest (s : E.B_tower.Terminal) : Set complexTwoSpace := T.L ∪ E.B_tower.support ∪ ⋃ s' : {j : E.B_tower.Terminal // j ≠ s}, (E.stage6 s'.1).support
  have hKrest_cpt (s : E.B_tower.Terminal) : IsCompact (K_rest s) := (T.compactL.union E.B_tower.compact_support).union (isCompact_iUnion fun s' => (E.stage6 s'.1).compact_support)
  have hSt_sub_T (s : E.B_tower.Terminal) : (E.stage6 s).support ⊆ T.tower.support := by
    rw [E.tower_eq, ← p1bStep2_oneStage_support_eq (E.stage6 s)]; exact p1bStep2_extend_child_sub E.B_tower ch s
  have hKrest_sub_T (s : E.B_tower.Terminal) : K_rest s ⊆ T.tower.support ∪ T.L := union_subset (union_subset subset_union_right
      ((E.tower_eq.symm ▸ p1bStep2_extend_base_sub E.B_tower ch E.B_adm hExt_adm hTop).trans subset_union_left))
      (iUnion_subset fun s' => (hSt_sub_T s'.1).trans subset_union_left)
  have hAll_sub (s : E.B_tower.Terminal) : T.tower.support ∪ T.L ⊆ (E.stage6 s).support ∪ K_rest s := by
    intro z hz; rcases hz with hT' | hL
    · rw [E.tower_eq] at hT'
      rcases p1bStep2_extend_support_sub E.B_tower ch hT' with hB | hC
      · exact Or.inr (Or.inl (Or.inr hB))
      · obtain ⟨s', hs'⟩ := mem_iUnion.mp hC; rw [p1bStep2_oneStage_support_eq] at hs'
        by_cases he : s' = s
        · exact Or.inl (he ▸ hs')
        · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨s', he⟩, hs'⟩))
    · exact Or.inr (Or.inl (Or.inl hL))
  have hKrest_disj_int (s : E.B_tower.Terminal) : Disjoint (K_rest s) (E.stage6 s).interiorSupport := Disjoint.union_left (Disjoint.union_left (E.hL_disj_stage6 s)
        (p1bStep2_oneStage_interior_eq (E.stage6 s) ▸ p1bStep2_extend_base_disj_child_int E.B_tower ch E.B_adm hExt_adm hTop s))
      (disjoint_iUnion_left.mpr fun ⟨s', hne⟩ => by
        rw [← p1bStep2_oneStage_support_eq (E.stage6 s'), ← p1bStep2_oneStage_interior_eq (E.stage6 s)]; exact p1bStep2_extend_pairwise_child_disj E.B_tower ch hExt_adm hne)
  have hind (S : Finset E.B_tower.Terminal) : ∃ T_s : P1BDirectRerootedSixLevel D H5.U k,
        (∃ Ξ : M → complexTwoSpace, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Ξ (T_s.Φ '' T_s.W) ∧ ∀ y : T_s.Φ '' T_s.W, Ξ y.1 = (T_s.chart y).1) ∧
        T_s.tower = T.tower ∧ T_s.L = T.L ∧ T_s.collar.collarMap = T.collar.collarMap ∧
        T_s.W ⊆ T.W ∧ T_s.Φ '' T_s.W ⊆ T.Φ '' T.W ∧ EqOn T_s.Φ T.Φ (T.tower.support ∪ T.L) ∧
        (∀ s ∈ S, ∀ p : (E.stage6 s).surface.sites.sites, (T_s.Φ ∘ ((E.stage6 s).surface.outgoingBoundary (p, .second)).chart) =ᶠ[𝓝ˢ attachingCircle]
            (T.Φ ∘ (E.stage6 s).surface.chart ∘ swarmNormalGauge (h s) (hh s) ∘ (E.stage6 s).surface.sites.outletChart p.1 .second 1)) ∧
        (∀ s ∉ S, T_s.Φ =ᶠ[𝓝ˢ (E.stage6 s).support] T.Φ) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨T, E.invSmooth, rfl, rfl, rfl, Subset.rfl, Subset.rfl, eqOn_refl _ _, by simp, fun _ _ => .rfl⟩
    | @insert s S hs ih =>
      obtain ⟨T_s, hInv_s, hTw_s, hL_s, hCol_s, hW_s, hImg_s, hEq_s, hDone_s, hRem_s⟩ := ih
      obtain ⟨W_tw, Ψ, Ψ_inv, hWtw_o, hWtw_sub, hSK_sub, hΨ_m, hΨi_m, hL, hR, hΨ_cd, hΨi_cd, hΨ_bij, hΨ_fix, hΨ_id_rest, _, _, hΨ_sec⟩ :=
        l4BodyPush_surfaceGauge_openDiffeo (E.stage6 s) (h s) (hsm s) (hbase s) (hfirst s) T_s.openW (hKrest_cpt s) ((hSt_sub_T s).trans (subset_union_left.trans (hTw_s ▸ hL_s ▸ T_s.base_sub)))
          ((hKrest_sub_T s).trans (hTw_s ▸ hL_s ▸ T_s.base_sub))
          ((hKrest_disj_int s).mono_right (sdiff_subset.trans subset_union_left))
      obtain ⟨T_n, hTw_n, hL_n, hCol_n, hW_n, hΦ_n, hV_n, hInv_n⟩ := p1bStep2_precomp_sixLevel T_s hInv_s hWtw_o hWtw_sub (by rw [hTw_s, hL_s]; exact (hAll_sub s).trans hSK_sub)
          hΨ_m hΨi_m hL hR hΨ_cd hΨi_cd hΨ_bij (fun z hz => hΨ_fix z (hAll_sub s (hTw_s ▸ hL_s ▸ hz)))
      have hOther_sub (j : E.B_tower.Terminal) (hne : j ≠ s) : (E.stage6 j).support ⊆ K_rest s :=
        (subset_iUnion (fun i : {i : E.B_tower.Terminal // i ≠ s} => (E.stage6 i.1).support) ⟨j, hne⟩).trans subset_union_right
      have hTn_rest : T_n.Φ =ᶠ[𝓝ˢ (K_rest s)] T_s.Φ := by rw [hΦ_n]; exact hΨ_id_rest.fun_comp T_s.Φ
      refine ⟨T_n, hInv_n, hTw_n.trans hTw_s, hL_n.trans hL_s, hCol_n.trans hCol_s, hW_n ▸ hWtw_sub.trans hW_s, hV_n ▸ (image_mono hWtw_sub).trans hImg_s,
        fun z hz => by rw [hΦ_n, comp_apply, hΨ_fix z (hAll_sub s hz)]; exact hEq_s hz, ?_, ?_⟩
      · intro j hj p
        rcases Finset.mem_insert.mp hj with rfl | hjS
        · have hT_comp : (T_s.Φ ∘ ((E.stage6 j).surface.chart ∘ swarmNormalGauge (h j) (hh j) ∘ (E.stage6 j).surface.sites.outletChart p.1 .second 1)) =ᶠ[𝓝ˢ attachingCircle]
              (T.Φ ∘ ((E.stage6 j).surface.chart ∘ swarmNormalGauge (h j) (hh j) ∘ (E.stage6 j).surface.sites.outletChart p.1 .second 1)) := by
            rw [Filter.EventuallyEq, eventually_nhdsSet_iff_forall]; rintro _ ⟨u, rfl⟩
            have hmem0 : swarmNormalGauge (h j) (hh j) ((E.stage6 j).surface.sites.outletChart p.1 .second 1 (circleInPlane u)) ∈ (E.stage6 j).surface.sites.zeroSection := by
              rw [HandleSites.outletChart_on_circle, swarmNormalGauge_zero]
              exact ⟨((E.stage6 j).surface.sites.axisCircles_subset_interior ((E.stage6 j).surface.sites.generatingCircle_axisCircles p.2 .second u)).1, rfl⟩
            have hpt : ((E.stage6 j).surface.chart ∘ swarmNormalGauge (h j) (hh j) ∘ (E.stage6 j).surface.sites.outletChart p.1 .second 1) (circleInPlane u) ∈ (E.stage6 j).support :=
              (E.stage6 j).body ((E.stage6 j).surface.image_eq ▸ mem_image_of_mem _ hmem0)
            have h1 := (((E.stage6 j).surface.sites.outletChart_diffeoOn .second p.2
              (fun x => SmoothAt.const x (1 : unitCircle))).localDiffeoAt _ (circleInPlane_attachingCircle u)).smoothAt.continuousAt
            have h2 := (swarmNormalGauge (h j) (hh j)).continuous.continuousAt (x := (E.stage6 j).surface.sites.outletChart p.1 .second 1 (circleInPlane u))
            have h3 := ((E.stage6 j).surface.diffeoOn.localDiffeoAt _ hmem0).smoothAt.continuousAt
            exact ((hRem_s j hs).filter_mono (nhds_le_nhdsSet hpt)).comp_tendsto ((h3.comp h2).comp h1)
          rw [hΦ_n]; exact ((hΨ_sec (hh j) p).fun_comp T_s.Φ).trans hT_comp
        · have hjne : j ≠ s := fun he => hs (he ▸ hjS)
          have hcomp_j : (T_n.Φ ∘ ((E.stage6 j).surface.outgoingBoundary (p, .second)).chart) =ᶠ[𝓝ˢ attachingCircle]
              (T_s.Φ ∘ ((E.stage6 j).surface.outgoingBoundary (p, .second)).chart) := by
            rw [Filter.EventuallyEq, eventually_nhdsSet_iff_forall]; rintro _ ⟨u, rfl⟩
            have hpt : ((E.stage6 j).surface.outgoingBoundary (p, .second)).chart (circleInPlane u) ∈ (E.stage6 j).support :=
              (E.stage6 j).body (((E.stage6 j).surface.outgoingBoundary_subset_interior (p, .second) (mem_image_of_mem _ (circleInPlane_attachingCircle u))).1)
            have hca := (((E.stage6 j).surface.outgoingBoundary (p, .second)).diffeoOn.localDiffeoAt _ (circleInPlane_attachingCircle u)).smoothAt.continuousAt
            exact ((hTn_rest.filter_mono (nhdsSet_mono (hOther_sub j hjne))).filter_mono (nhds_le_nhdsSet hpt)).comp_tendsto hca
          exact hcomp_j.trans (hDone_s j hjS p)
      · intro j hj
        exact (hTn_rest.filter_mono (nhdsSet_mono (hOther_sub j fun he => hj (Finset.mem_insert.mpr (Or.inl he))))).trans (hRem_s j fun hS => hj (Finset.mem_insert.mpr (Or.inr hS)))
  obtain ⟨T_tw, _, hTw, hL, hCol, hW, hImg, hEq, hGerm, _⟩ := hind Finset.univ
  have hImg_base : T_tw.Φ '' (T_tw.tower.support ∪ T_tw.L) = T.Φ '' (T.tower.support ∪ T.L) := by rw [hTw, hL]; exact hEq.image_eq
  have hBase_eq : T_tw.baseCarrier = T.baseCarrier := by simp only [P1BDirectRerootedSixLevel.baseCarrier, hImg_base, hCol]
  exact ⟨{
    T6_tw := T_tw, h := h, h_smooth := hsm, hh := hh, tower_eq := hTw, L_eq := hL, collar_eq := hCol
    baseCarrier_eq := hBase_eq, W_sub := hW, image_sub_old := hImg, phi_eq_on_base := hEq
    dual_foreign_clear := fun l hne => hBase_eq ▸ E.dual_foreign_clear l hne
    dual_collar_clear := hCol ▸ E.dual_collar_clear
    dual_outside_patch_clear := hImg_base ▸ E.dual_outside_patch_clear
    dual_higher_clear := fun r₁ h₁ hEq' i => by
      rw [(hEq.mono (((Tower.child_subset h₁ i).trans ((hTw.symm.trans hEq') ▸ Subset.rfl)).trans subset_union_left)).image_eq]
      exact E.dual_higher_clear r₁ h₁ (hTw.symm.trans hEq') i
    dual_L_clear := by rw [hL, (hEq.mono subset_union_right).image_eq]; exact audit_p1bStep2_extra_dual_L_clear E
    stage1_patch_core_iff := fun r₁ h₁ hEq' w v hw hv => by
      rw [(hEq.mono (((r₁.body.trans (Tower.stage h₁)).trans ((hTw.symm.trans hEq') ▸ Subset.rfl)).trans subset_union_left)).image_eq]
      exact E.stage1_patch_core_iff r₁ h₁ (hTw.symm.trans hEq') w v hw hv
    h_gen := hgen, outlet_germ := fun s p => hGerm s (Finset.mem_univ s) p }⟩

end Sub2Stage6Gauge

/-! ## Section 3 — Sublemma 2B.4 (`p1bStep2_sub4_outletDiskAndProperThin_uncond`) -/

section Sub4OutletDiskProperThin

/-- Smooth global coordinatewise contraction `φ_δ : Euc2 → Euc2` (`0 < δ ≤ 1`) fixing a ball
around `0`, never increasing norm, mapping `ClosedD2` into `closedBall 0 δ`, globally injective,
with everywhere-bijective derivative. -/
private lemma p1bStep2_exists_normalContraction {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : ∃ (φ : Euc2 → Euc2) (a : ℝ),
      0 < a ∧ ContDiff ℝ ∞ φ ∧ Injective φ ∧ (∀ v : Euc2, Function.Bijective (fderiv ℝ φ v)) ∧
      (∀ v : Euc2, ‖v‖ < a → φ v = v) ∧ (∀ v : Euc2, ‖φ v‖ ≤ ‖v‖) ∧ (∀ v : Euc2, ‖v‖ ≤ 1 → ‖φ v‖ ≤ δ) := by
  let a : ℝ := δ / 8; let b : ℝ := δ / 4; let lam : ℝ := δ / 4
  have ha0 : 0 < a := by positivity
  have hab : a < b := by dsimp [a, b]; linarith
  have hb2_sub : 0 < b ^ 2 - a ^ 2 := by nlinarith
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := by dsimp [lam]; linarith
  let η : ℝ → ℝ := fun t => 1 - (1 - lam) * Real.smoothTransition ((t ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))
  have hη_cd : ContDiff ℝ ∞ η := contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)))
  have hη_cont : Continuous η := hη_cd.continuous
  have hη_bnd (t : ℝ) : lam ≤ η t ∧ η t ≤ 1 := by
    have h0 := Real.smoothTransition.nonneg ((t ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))
    have h1 := Real.smoothTransition.le_one ((t ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))
    dsimp only [η]; constructor <;> nlinarith
  have hη_one {t : ℝ} (ht : |t| ≤ a) : η t = 1 := by
    simp [η, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by nlinarith [sq_abs t, abs_nonneg t] : t ^ 2 ≤ a ^ 2)) hb2_sub.le)]
  have hη_lam {t : ℝ} (ht : b ≤ |t|) : η t = lam := by simp [η, Real.smoothTransition.one_of_one_le ((one_le_div hb2_sub).mpr (by nlinarith [sq_abs t] : b ^ 2 - a ^ 2 ≤ t ^ 2 - a ^ 2))]
  have hη_even (t : ℝ) : η (-t) = η t := by simp [η]
  let ψ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, η t
  have hψ_deriv (x : ℝ) : HasDerivAt ψ (η x) x := intervalIntegral.integral_hasDerivAt_right (hη_cont.intervalIntegrable 0 x) (hη_cont.stronglyMeasurableAtFilter _ _) hη_cont.continuousAt
  have hψ_cd : ContDiff ℝ ∞ ψ := contDiff_infty_iff_deriv.mpr ⟨fun x => (hψ_deriv x).differentiableAt, by rw [show deriv ψ = η from funext fun x => (hψ_deriv x).deriv]; exact hη_cd⟩
  have hψ_odd (x : ℝ) : ψ (-x) = -ψ x := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x) η
    simp only [neg_zero, hη_even] at h; change ∫ t in (0 : ℝ)..(-x), η t = -(∫ t in (0 : ℝ)..x, η t); rw [intervalIntegral.integral_symm, h]
  have hψ_id {x : ℝ} (hx : |x| ≤ a) : ψ x = x := by
    have hcon : EqOn η (fun _ => (1 : ℝ)) (uIcc 0 x) := fun t ht => hη_one <| by
      rcases le_total 0 x with h0 | h0
      · rw [uIcc_of_le h0] at ht; rw [abs_of_nonneg ht.1]; exact ht.2.trans ((le_abs_self x).trans hx)
      · rw [uIcc_of_ge h0] at ht; rw [abs_of_nonpos ht.2]; linarith [neg_le_abs x, ht.1]
    rw [show ψ x = ∫ t in (0 : ℝ)..x, (1 : ℝ) from intervalIntegral.integral_congr hcon]; simp
  have hψ_nn {y : ℝ} (hy : 0 ≤ y) : 0 ≤ ψ y ∧ ψ y ≤ y :=
    ⟨by simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hy intervalIntegrable_const (hη_cont.intervalIntegrable 0 y) fun t _ => hlam0.le.trans (hη_bnd t).1,
     by simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hy (hη_cont.intervalIntegrable 0 y) intervalIntegrable_const fun t _ => (hη_bnd t).2⟩
  have hψ_le_abs (x : ℝ) : |ψ x| ≤ |x| := by
    rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg (hψ_nn h0).1, abs_of_nonneg h0]; exact (hψ_nn h0).2
    · rw [show x = -(-x) by ring, hψ_odd, abs_neg, abs_neg]
      have h := hψ_nn (by linarith : 0 ≤ -x); rw [abs_of_nonneg h.1, abs_of_nonneg (by linarith)]; exact h.2
  have hψ_le_half {x : ℝ} (hx : |x| ≤ 1) : |ψ x| ≤ δ / 2 := by
    suffices hpos : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → ψ y ≤ δ / 2 by
      rcases le_total 0 x with h0 | h0
      · rw [abs_of_nonneg (hψ_nn h0).1]; exact hpos x h0 (abs_of_nonneg h0 ▸ hx)
      · rw [show x = -(-x) by ring, hψ_odd, abs_neg, abs_of_nonneg (hψ_nn (by linarith : 0 ≤ -x)).1]
        exact hpos (-x) (by linarith) (by linarith [neg_le_abs x])
    intro y hy0 hy1
    by_cases hyb : y ≤ b
    · linarith [(hψ_nn hy0).2, show b = δ / 4 from rfl]
    · push Not at hyb
      have hsp := (intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume) (hη_cont.intervalIntegrable 0 b) (hη_cont.intervalIntegrable b y)).symm
      have h1 : ∫ t in (0 : ℝ)..b, η t ≤ b := (hψ_nn (ha0.trans hab).le).2
      have h2 : ∫ t in b..y, η t ≤ lam * (y - b) := by
        have hcon : EqOn η (fun _ => lam) (uIcc b y) := fun t ht => by
          rw [uIcc_of_le hyb.le] at ht; exact hη_lam (by rw [abs_of_nonneg ((ha0.trans hab).le.trans ht.1)]; exact ht.1)
        rw [intervalIntegral.integral_congr hcon]; simp [mul_comm]
      change ∫ t in (0 : ℝ)..y, η t ≤ δ / 2; rw [hsp]; dsimp [b, lam] at h1 h2 ⊢; nlinarith
  have hψ_inj : Injective ψ := (strictMono_of_deriv_pos fun x => by rw [(hψ_deriv x).deriv]; exact hlam0.trans_le (hη_bnd x).1).injective
  let p0 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let mkL : ℝ × ℝ →L[ℝ] Euc2 := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (euc2BasisFun 0) + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (euc2BasisFun 1)
  have hmkL (x y : ℝ) : mkL (x, y) = mkEuc2 x y := by apply PiLp.ext; intro i; fin_cases i <;> simp [mkL, mkEuc2, euc2BasisFun, EuclideanSpace.basisFun_apply]
  let φ : Euc2 → Euc2 := fun v => mkEuc2 (ψ (v 0)) (ψ (v 1))
  have hφ_eq : φ = fun v => mkL (ψ (p0 v), ψ (p1 v)) := funext fun v => (hmkL _ _).symm
  have hφ_cd : ContDiff ℝ ∞ φ := by rw [hφ_eq]; exact mkL.contDiff.comp ((hψ_cd.comp p0.contDiff).prodMk (hψ_cd.comp p1.contDiff))
  have hφ_inj : Injective φ := fun u v huv => by
    apply PiLp.ext; intro i; fin_cases i
    · exact hψ_inj (by simpa [φ, mkEuc2] using congrArg (fun z : Euc2 => z 0) huv)
    · exact hψ_inj (by simpa [φ, mkEuc2] using congrArg (fun z : Euc2 => z 1) huv)
  have hφ_bij (v : Euc2) : Function.Bijective (fderiv ℝ φ v) := by
    let dL : Euc2 →L[ℝ] Euc2 := mkL.comp (((η (v 0)) • p0).prod ((η (v 1)) • p1))
    have hd0 : HasFDerivAt (ψ ∘ p0) ((η (v 0)) • p0) v := by
      have he : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (η (p0 v))).comp p0 = (η (v 0)) • p0 := by ext w; simp [p0, mul_comm]
      exact he ▸ (hψ_deriv (p0 v)).hasFDerivAt.comp v p0.hasFDerivAt
    have hd1 : HasFDerivAt (ψ ∘ p1) ((η (v 1)) • p1) v := by
      have he : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (η (p1 v))).comp p1 = (η (v 1)) • p1 := by ext w; simp [p1, mul_comm]
      exact he ▸ (hψ_deriv (p1 v)).hasFDerivAt.comp v p1.hasFDerivAt
    rw [(show HasFDerivAt φ dL v by rw [hφ_eq]; exact mkL.hasFDerivAt.comp v (hd0.prodMk hd1)).fderiv]
    have hinj : Injective dL := fun x y hxy => by
      have h0 := congrArg (fun z : Euc2 => z 0) hxy; have h1 := congrArg (fun z : Euc2 => z 1) hxy
      simp only [dL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply, smul_eq_mul, hmkL, mkEuc2, PiLp.toLp_apply] at h0 h1
      apply PiLp.ext; intro i; fin_cases i
      · exact mul_left_cancel₀ (hlam0.trans_le (hη_bnd (v 0)).1).ne' h0
      · exact mul_left_cancel₀ (hlam0.trans_le (hη_bnd (v 1)).1).ne' h1
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hnorm_sq (v : Euc2) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hcoord_le (v : Euc2) (i : Fin 2) : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  refine ⟨φ, a, ha0, hφ_cd, hφ_inj, hφ_bij, ?_, ?_, ?_⟩
  · intro v hv; apply PiLp.ext; intro i; fin_cases i
    · simp [φ, mkEuc2, hψ_id ((hcoord_le v 0).trans hv.le)]
    · simp [φ, mkEuc2, hψ_id ((hcoord_le v 1).trans hv.le)]
  · intro v
    have hsq : ‖φ v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [hnorm_sq (φ v), hnorm_sq v]; simp only [φ, mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [hψ_le_abs (v 0), hψ_le_abs (v 1), sq_abs (ψ (v 0)), sq_abs (v 0), abs_nonneg (ψ (v 0)), sq_abs (ψ (v 1)), sq_abs (v 1), abs_nonneg (ψ (v 1))]
    nlinarith [norm_nonneg (φ v), norm_nonneg v]
  · intro v hv
    have hsq : ‖φ v‖ ^ 2 ≤ δ ^ 2 := by
      rw [hnorm_sq (φ v)]; simp only [φ, mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 := hψ_le_half ((hcoord_le v 0).trans hv); have h1 := hψ_le_half ((hcoord_le v 1).trans hv)
      nlinarith [sq_abs (ψ (v 0)), abs_nonneg (ψ (v 0)), sq_abs (ψ (v 1)), abs_nonneg (ψ (v 1)), hδ0]
    nlinarith [norm_nonneg (φ v), hδ0]

private lemma p1bStep2_unitMul_leftHalf_ne_nonnegReal {u : unitCircle} (hre : 0 < u.val.re) {a b r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) : u.val * toComplex (-a) b ≠ (r : ℂ) := by
  intro hEq
  have hmul := congrArg (fun z : ℂ => starRingEnd ℂ u.val * z) hEq
  have hu : starRingEnd ℂ u.val * u.val = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, unitSphere.unit]; norm_num
  rw [← mul_assoc, hu, one_mul] at hmul
  have hre_eq := congrArg Complex.re hmul; simp [toComplex_re] at hre_eq; nlinarith

set_option maxHeartbeats 1600000 in
/-- Near `attachingCircle`, the open-base twisted `.second` outlet collar of a Stage-6 surface misses `E.T6.baseCarrier`. -/
private lemma p1bStep2_twisted_stage6_collar_disj_base {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {k : OG.κ} (ER : P1BDirectRerootedSixLevelRim D H5 k)
    {m : ER.extra.B_tower.Terminal → ScaledDisk → ℤ}
    (TW : P1BStep2TwistedSixLevel D H5 ER m) (t : TW.T6_tw.tower.Terminal)
    {E_map : Euc4 → M}
    (hCollar : TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary t).chart =ᶠ[𝓝ˢ attachingCircle] E_map ∘ complexTwoToEuc4CLE_A8) :
    ∃ (r_col δ : ℝ), 0 < r_col ∧ r_col < 1 ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ u v : Euc2, r_col ≤ ‖u‖ → ‖u‖ < 1 → ‖v‖ ≤ δ → E_map (euc2ProdToEuc4 (u, v)) ∉ ER.extra.T6.baseCarrier := by classical
  let E := ER.extra
  let t₀ : E.T6.tower.Terminal := p1bStep2_castTerminal TW.tower_eq t
  let s : E.B_tower.Terminal := (p1bStep2_terminalStage6Site E t₀).1
  let p : (E.stage6 s).surface.sites.sites := (p1bStep2_terminalStage6Site E t₀).2
  let st : TowerStage .partiallyCapped := E.stage6 s
  let C : HandleSites := st.surface.sites
  let h : C.ambientSurface → unitCircle := TW.h s
  have hh : Continuous h := TW.hh s
  have hbc_eq : TW.T6_tw.tower.terminalBoundary t = st.surface.outgoingBoundary (p, .second) := by
    rw [← p1bStep2_castTerminal_boundary TW.tower_eq t, p1bStep2_terminalBoundary_eq_stage6_outgoing]
  let g_tw : complexTwoSpace → C.ambientSurface × ℂ := swarmNormalGauge h hh ∘ C.outletChart p.1 .second 1
  have hGerm_M : E_map ∘ complexTwoToEuc4CLE_A8 =ᶠ[𝓝ˢ attachingCircle] E.T6.Φ ∘ st.surface.chart ∘ g_tw := hCollar.symm.trans (hbc_eq ▸ TW.outlet_germ s p)
  have hSatt_in_zero : MapsTo g_tw attachingCircle C.zeroSection := by
    rintro _ ⟨u, rfl⟩; simp only [g_tw, comp_apply, HandleSites.outletChart_on_circle, swarmNormalGauge_zero]
    exact ⟨(C.axisCircles_subset_interior (C.generatingCircle_axisCircles p.2 .second u)).1, rfl⟩
  have hSatt_img : (st.surface.chart ∘ g_tw) '' attachingCircle = (st.surface.outgoingBoundary (p, .second)).support := by
    have hpt_eq (u : unitCircle) : st.surface.chart (g_tw (circleInPlane u)) = st.surface.parametrization (C.generatingCircle p.1 .second u) := by
      simp only [g_tw, comp_apply, HandleSites.outletChart_on_circle, swarmNormalGauge_zero, FramedSurface.parametrization]
    ext y; rw [(st.surface.outgoingBoundary (p, .second)).image_eq_range_circle, st.surface.circle_outgoingBoundary]
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, (hpt_eq u).symm⟩
    · rintro ⟨u, rfl⟩; exact ⟨circleInPlane u, circleInPlane_attachingCircle u, hpt_eq u⟩
  obtain ⟨O_ch0, hOch0_o, hZero_O0, hOch0_dif⟩ := st.surface.diffeoOn.extends_to_open C.isCompact_zeroSection
  let ch (s' : E.B_tower.Terminal) : Tower := Tower.attach (E.stage6 s') (fun o => Tower.terminal ((E.stage6 s').outletCircle o))
  have hExt_adm : (E.B_tower.extend ch).Admissible := E.tower_eq ▸ E.T6.admissible
  have hTop := p1bStep2_extend_top_germ E.B_tower ch E.B_levels
  have hSt_sub_W : st.support ⊆ E.T6.W := by
    refine Subset.trans ?_ (subset_union_left.trans E.T6.base_sub)
    rw [E.tower_eq, ← p1bStep2_oneStage_support_eq st]; exact p1bStep2_extend_child_sub E.B_tower ch s
  let O_ch : Set (C.ambientSurface × ℂ) := O_ch0 ∩ st.surface.chart ⁻¹' E.T6.W
  have hOch_o : IsOpen O_ch := hOch0_dif.cont.isOpen_inter_preimage hOch0_o E.T6.openW
  have hZero_Och : C.zeroSection ⊆ O_ch := fun z hz => ⟨hZero_O0 hz, hSt_sub_W (st.body (st.surface.image_eq ▸ mem_image_of_mem _ hz))⟩
  have : Finite E.B_tower.Terminal := p1bStep2_tower_terminal_finite E.B_tower
  let K_rest : Set complexTwoSpace := E.T6.L ∪ E.B_tower.support ∪ ⋃ s' : {j : E.B_tower.Terminal // j ≠ s}, (E.stage6 s'.1).support
  have hKrest_cpt : IsCompact K_rest := (E.T6.compactL.union E.B_tower.compact_support).union (isCompact_iUnion fun s' => (E.stage6 s'.1).compact_support)
  have hKrest_disj : Disjoint K_rest (st.surface.outgoingBoundary (p, .second)).support := (Disjoint.union_left (Disjoint.union_left (E.hL_disj_stage6 s)
        (p1bStep2_oneStage_interior_eq st ▸ p1bStep2_extend_base_disj_child_int E.B_tower ch E.B_adm hExt_adm hTop s))
      (disjoint_iUnion_left.mpr fun ⟨s', hne⟩ => by
        rw [← p1bStep2_oneStage_support_eq (E.stage6 s'), ← p1bStep2_oneStage_interior_eq st]
        exact p1bStep2_extend_pairwise_child_disj E.B_tower ch hExt_adm hne)).mono_right (st.direct (p, .second))
  let K_fcaps : Set complexTwoSpace := ⋃ q ∈ (C.sites \ {p.1}), (st.cap q).image
  have hKfcaps_cpt : IsCompact K_fcaps := (C.finite.subset sdiff_subset).isCompact_biUnion fun q _ => (st.cap q).isCompact_image
  have hKfcaps_disj : Disjoint K_fcaps (st.surface.outgoingBoundary (p, .second)).support := by
    refine disjoint_iUnion₂_left.mpr fun q ⟨hq, hqp⟩ => disjoint_left.mpr fun x hxq hxp => ?_
    have hxb : x ∈ (st.cap q).attachingBoundary.support := st.contact rfl hq ▸ ⟨(st.surface.outgoingBoundary_subset_interior (p, .second) hxp).1, hxq⟩
    rw [(st.boundaryMatches rfl ⟨q, hq⟩).framedCircle_image_eq, FramedCircle.image_eq_range_circle, st.surface.circle_outgoingBoundary] at hxb
    rw [FramedCircle.image_eq_range_circle, st.surface.circle_outgoingBoundary] at hxp
    obtain ⟨u₁, hu₁⟩ := hxb; obtain ⟨u₂, hu₂⟩ := hxp
    have hxeq := st.surface.embeddingOn_parametrization.injOn (C.axisCircles_subset_interior (C.generatingCircle_axisCircles hq .first u₁)).1
      (C.axisCircles_subset_interior (C.generatingCircle_axisCircles p.2 .second u₂)).1 (hu₁.trans hu₂.symm)
    exact hqp (C.torusInclusion_eq hq p.2 (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .first u₁)))
      (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .second u₂))) hxeq).1
  -- Split `cap_p := st.cap p.1` into inner compact `K_cap_in` + outer collar matching `.first`:
  let cap_p : FramedSurface := st.cap p.1
  obtain ⟨U_cap, hUcap_o, hAtt_Ucap, hCap_eq⟩ := mem_nhdsSet_iff_exists.mp (st.boundaryMatches rfl p)
  let f_cap1 : ℂ → C.ambientSurface × ℂ := fun z' => C.outletChart p.1 .first (st.surface.outletRotation (p, .first)) (z', 0)
  have hfcap1_eq (w : ℂ) : f_cap1 w = (C.generatingCircle p.1 .first (radialDirection w), ((1 - ‖w‖ : ℝ) : ℂ)) := C.outletChart_base .first p.1 _ w
  have hfcap1_cont : ContinuousOn f_cap1 ({(0 : ℂ)}ᶜ) := continuousOn_of_forall_continuousAt fun z' hz' => by
    rw [show f_cap1 = fun w => (C.generatingCircle p.1 .first (radialDirection w), ((1 - ‖w‖ : ℝ) : ℂ)) from funext hfcap1_eq]
    exact (ContinuousAt.comp ((C.generatingCircle_embeddingOn p.2 .first).cont.continuousAt univ_mem) (SmoothAt.radialDirection_smoothAt hz').continuousAt).prodMk
      (Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.sub continuous_norm.continuousAt))
  let U_cap_z : Set ℂ := ({(0 : ℂ)}ᶜ ∩ f_cap1 ⁻¹' O_ch) ∩ {z' : ℂ | (z', (0 : ℂ)) ∈ U_cap}
  have hS1_Ucapz : Metric.sphere (0 : ℂ) 1 ⊆ U_cap_z := fun z' hz' => by
    have hzn : ‖z'‖ = 1 := mem_sphere_zero_iff_norm.mp hz'
    have hatt : (z', (0 : ℂ)) ∈ attachingCircle := attachingCircle_iff.mpr ⟨hzn, rfl⟩
    exact ⟨⟨fun h0 => by rw [h0, norm_zero] at hzn; norm_num at hzn, hZero_Och (C.outletChart_maps .first p.2 hatt)⟩, hAtt_Ucap hatt⟩
  obtain ⟨η_cap, hηc_pos, hηc_sub⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open
    ((hfcap1_cont.isOpen_inter_preimage isClosed_singleton.isOpen_compl hOch_o).inter (hUcap_o.preimage (continuous_id.prodMk continuous_const))) hS1_Ucapz
  let ρ_cap : ℝ := max (1 / 2) (1 - η_cap / 2)
  have hρc_pos : 0 < ρ_cap := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hρc_lt1 : ρ_cap < 1 := max_lt (by norm_num) (by linarith)
  have hcap_outer {z' : ℂ} (hz1 : ‖z'‖ ≤ 1) (hzr : ρ_cap ≤ ‖z'‖) : z' ∈ U_cap_z := by
    have hzp : 0 < ‖z'‖ := hρc_pos.trans_le hzr
    let u₁ : ℂ := ((‖z'‖)⁻¹ : ℝ) • z'
    apply hηc_sub; refine Metric.mem_thickening_iff.mpr ⟨u₁, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzp.le), inv_mul_cancel₀ hzp.ne']), ?_⟩
    rw [dist_eq_norm, show z' - u₁ = ((1 - (‖z'‖)⁻¹ : ℝ)) • z' by simp [u₁, sub_smul], norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ((one_le_inv₀ hzp).mpr hz1))]
    have hnd : -(1 - (‖z'‖)⁻¹) * ‖z'‖ = 1 - ‖z'‖ := by field_simp [hzp.ne']; ring
    rw [hnd]; linarith [(le_max_right (1 / 2 : ℝ) (1 - η_cap / 2)).trans hzr]
  let K_cap_in : Set complexTwoSpace := cap_p.parametrization '' (cap_p.sites.planeInclusion '' (cap_p.sites.puncturedDisk ∩ Metric.closedBall (0 : ℂ) ρ_cap))
  have hKcapin_cpt : IsCompact K_cap_in := ((cap_p.sites.isCompact_puncturedDisk.inter_right (isCompact_closedBall (0 : ℂ) ρ_cap).isClosed).image_of_continuousOn
      (cap_p.sites.diffeoOn_planeInclusion.cont.mono (inter_subset_left.trans cap_p.sites.puncturedDisk_subset_chart))).image_of_continuousOn
      (cap_p.continuousOn_parametrization.mono (by rintro _ ⟨z', hz', rfl⟩; exact cap_p.sites.plane_mem_surface hz'.1))
  have hKcapin_disj : Disjoint K_cap_in (st.surface.outgoingBoundary (p, .second)).support := by
    rw [disjoint_left]; rintro _ ⟨_, ⟨z', ⟨hzp, hzr⟩, rfl⟩, rfl⟩ hxp
    have hnotb : cap_p.parametrization (cap_p.sites.planeInclusion z') ∉ cap_p.attachingBoundary.support := by
      rw [← cap_p.image_boundary_eq_support]; rintro ⟨xb, hxb, heq⟩
      have hx_int : cap_p.sites.planeInclusion z' ∈ cap_p.sites.interior := (cap_p.sites.planeInclusion_mem_interior_iff (cap_p.sites.puncturedDisk_subset_chart hzp)).mpr
          ((mem_closedBall_zero_iff.mp hzr).trans_lt hρc_lt1)
      exact hx_int.2 ((cap_p.embeddingOn_parametrization.injOn (cap_p.sites.boundary_subset_surface hxb) hx_int.1 heq) ▸ hxb)
    exact disjoint_left.mp (st.disjointFromSurface rfl p.1 p.2) (st.surface.outgoingBoundary_subset_interior (p, .second) hxp).1 ⟨mem_image_of_mem _ (cap_p.sites.plane_mem_surface hzp), hnotb⟩
  have hCol_disj : Disjoint (range E.T6.collar.collarMap) (E.T6.Φ '' (st.surface.outgoingBoundary (p, .second)).support) := by
    have hBlev := E.B_levels
    cases hB : E.B_tower with
    | terminal _ => rw [hB] at hBlev; simp [Tower.HasLevels] at hBlev
    | @attach m₀ r₁ kid₁ =>
      rw [hB] at hBlev; rcases hBlev with ⟨_, hhead, _⟩
      have hm₀ : m₀ = .uncapped := (by simpa using congrArg List.head? hhead : StageType.uncapped = m₀).symm
      subst hm₀
      let h₁ : r₁.Outlet → Tower := fun i => (kid₁ i).extend fun j => ch (hB.symm ▸ ⟨i, j⟩)
      have hT_att : E.T6.tower = Tower.attach r₁ h₁ := by
        rw [E.tower_eq]
        exact (show ∀ (B' : Tower) (he : B' = Tower.attach r₁ kid₁) (f : B'.Terminal → Tower), B'.extend f = Tower.attach r₁ (fun i => (kid₁ i).extend fun j => f (he.symm ▸ ⟨i, j⟩))
          from by rintro _ rfl _; rfl) E.B_tower hB ch
      let s_att : (Tower.attach r₁ kid₁).Terminal := hB ▸ s
      have hs_back : hB.symm ▸ s_att = s := (show ∀ (B' : Tower) (he : B' = Tower.attach r₁ kid₁) (x : B'.Terminal), he.symm ▸ (he ▸ x) = x from by rintro _ rfl _; rfl) E.B_tower hB s
      have hst_sub_h1 : st.support ⊆ (h₁ s_att.1).support := by
        rw [← p1bStep2_oneStage_support_eq st]; change (ch s).support ⊆ _; rw [← hs_back]
        exact p1bStep2_extend_child_sub (kid₁ s_att.1) (fun j => ch (hB.symm ▸ ⟨s_att.1, j⟩)) s_att.2
      exact (ER.collar_L_disj_higher r₁ h₁ hT_att s_att.1).mono subset_union_left (image_mono ((st.direct (p, .second)).trans (st.nostrict.trans hst_sub_h1)))
  have hh_at1 : h (C.torusInclusion p.1 (1, 1)) = 1 := by
    change (h ∘ C.generatingCircle p.1 .second) 1 = 1; rw [TW.h_gen s p.1 p.2]; conv_lhs => rw [← circleParam_zero]
    exact l4BodyPush_localizedCirclePow_eq_one_of_le (m := m s p.1) (s := 0) (le_refl 0) (by norm_num)
  have hh_cont_re : ContinuousAt (fun t : ℝ => (h (C.torusInclusion p.1 (circleParam t, (1 : unitCircle)))).val.re) 0 := by
    have hc1 : ContinuousAt (fun t : ℝ => (circleParam t, (1 : unitCircle))) 0 := (smoothAt_circleParam 0).continuousAt.prodMk continuousAt_const
    have hm1 : (circleParam (0 : ℝ), (1 : unitCircle)) ∈ torusChartSource := by
      rw [circleParam_zero]; exact puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .second 1))
    have hc2 : ContinuousAt (C.torusInclusion p.1) (circleParam 0, (1 : unitCircle)) := (C.diffeoOn_torusInclusion p.2).cont.continuousAt (open_torusChartSource.mem_nhds hm1)
    exact ContinuousAt.comp (g := fun z : C.ambientSurface => (h z).val.re) (Complex.continuous_re.continuousAt.comp (continuous_subtype_val.continuousAt.comp hh.continuousAt))
      (ContinuousAt.comp (g := C.torusInclusion p.1) hc2 hc1)
  have hh_pos0 : (0 : ℝ) < (h (C.torusInclusion p.1 (circleParam (0 : ℝ), (1 : unitCircle)))).val.re := by rw [circleParam_zero, hh_at1]; norm_num
  obtain ⟨δ_h, hδh_pos, hδh_re⟩ := Metric.eventually_nhds_iff.mp (hh_cont_re.eventually ((isOpen_lt continuous_const continuous_id).mem_nhds hh_pos0))
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  have hCol_cl : IsClosed (range E.T6.collar.collarMap) := (isCompact_range E.T6.collar.isEmbedding.continuous).isClosed
  let K_bad : Set complexTwoSpace := K_rest ∪ K_fcaps ∪ K_cap_in
  have hKbad_cl : IsClosed K_bad := ((hKrest_cpt.union hKfcaps_cpt).union hKcapin_cpt).isClosed
  have hKbad_disj : Disjoint K_bad (st.surface.outgoingBoundary (p, .second)).support := (hKrest_disj.union_left hKfcaps_disj).union_left hKcapin_disj
  have hev_all : ∀ q ∈ attachingCircle, ∀ᶠ x in 𝓝 q, E_map (complexTwoToEuc4CLE_A8 x) = E.T6.Φ (st.surface.chart (g_tw x)) ∧ g_tw x ∈ O_ch ∧ st.surface.chart (g_tw x) ∉ K_bad ∧
      E.T6.Φ (st.surface.chart (g_tw x)) ∉ range E.T6.collar.collarMap ∧
      (circleParam x.2.re, radialDirection x.1) ∈ torusChartSource := by
    rintro _ ⟨u, rfl⟩
    have hq_att := circleInPlane_attachingCircle u
    have hgtw_ca : ContinuousAt g_tw (circleInPlane u) := (swarmNormalGauge h hh).continuous.continuousAt.comp
        (((C.outletChart_diffeoOn .second p.2 fun x => SmoothAt.const x (1 : unitCircle)).localDiffeoAt _ hq_att).smoothAt.continuousAt)
    have hch_ca : ContinuousAt (st.surface.chart ∘ g_tw) (circleInPlane u) :=
      ContinuousAt.comp (g := st.surface.chart) (hOch0_dif.cont.continuousAt (hOch0_o.mem_nhds (hZero_O0 (hSatt_in_zero hq_att)))) hgtw_ca
    have hΦ_ca : ContinuousAt (E.T6.Φ ∘ st.surface.chart ∘ g_tw) (circleInPlane u) :=
      ContinuousAt.comp (g := E.T6.Φ) (E.T6.smooth.continuousOn.continuousAt (E.T6.openW.mem_nhds (hZero_Och (hSatt_in_zero hq_att)).2)) hch_ca
    have hpt_out : st.surface.chart (g_tw (circleInPlane u)) ∈ (st.surface.outgoingBoundary (p, .second)).support := hSatt_img ▸ mem_image_of_mem _ hq_att
    have htor_ca : ContinuousAt (fun x : complexTwoSpace => (circleParam x.2.re, radialDirection x.1)) (circleInPlane u) :=
      ((smoothAt_circleParam _).continuousAt.comp (Complex.continuous_re.continuousAt.comp continuous_snd.continuousAt)).prodMk
        (ContinuousAt.comp (g := radialDirection) (SmoothAt.radialDirection_smoothAt (unitSphere.ne u)).continuousAt continuous_fst.continuousAt)
    have htor_in : (circleParam (circleInPlane u).2.re, radialDirection (circleInPlane u).1) ∈ torusChartSource := by
      simp only [circleInPlane, Complex.zero_re, circleParam_zero, radialDirection_at]
      exact puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .second u))
    filter_upwards [hGerm_M.filter_mono (nhds_le_nhdsSet hq_att), hgtw_ca.eventually (hOch_o.mem_nhds (hZero_Och (hSatt_in_zero hq_att))),
      hch_ca.eventually (hKbad_cl.isOpen_compl.mem_nhds (disjoint_right.mp hKbad_disj hpt_out)),
      hΦ_ca.eventually (hCol_cl.isOpen_compl.mem_nhds (disjoint_right.mp hCol_disj (mem_image_of_mem _ hpt_out))),
      htor_ca.eventually (open_torusChartSource.mem_nhds htor_in)] with x h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨U_all, hUall_o, hAtt_Uall, hUall_prop⟩ := mem_nhdsSet_iff_exists.mp (eventually_nhdsSet_iff_forall.mpr hev_all)
  have hAtt_cpt : IsCompact attachingCircle := by
    rw [show attachingCircle = Metric.sphere (0 : ℂ) 1 ×ˢ {(0 : ℂ)} from by ext ⟨a, b⟩; simp [attachingCircle_iff]]
    exact (isCompact_sphere (0 : ℂ) 1).prod isCompact_singleton
  obtain ⟨η, hη_pos, hη_sub⟩ := hAtt_cpt.exists_thickening_subset_open hUall_o hAtt_Uall
  let r_col : ℝ := max (1 / 2) (1 - η / 2)
  let δ : ℝ := min 1 (min (η / 2) (δ_h / 2))
  refine ⟨r_col, δ, lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith), lt_min zero_lt_one (lt_min (half_pos hη_pos) (half_pos hδh_pos)), min_le_left _ _, ?_⟩
  intro u v hu_ge hu_lt hv_le
  let q : complexTwoSpace := (complexToEuc2CLE_A8.symm u, complexToEuc2CLE_A8.symm v)
  have hq_euc : complexTwoToEuc4CLE_A8 q = euc2ProdToEuc4 (u, v) := by simp [q, complexTwoToEuc4CLE_A8_apply]
  have hq1_norm : ‖q.1‖ = ‖u‖ := complexToEuc2CLE_A8_symm_norm u
  have hq2_norm : ‖q.2‖ = ‖v‖ := complexToEuc2CLE_A8_symm_norm v
  have hq1_pos : 0 < ‖q.1‖ := by rw [hq1_norm]; linarith [le_max_left (1 / 2 : ℝ) (1 - η / 2)]
  have hq_in : q ∈ U_all := by
    let u₁ : ℂ := ((‖q.1‖)⁻¹ : ℝ) • q.1
    apply hη_sub; refine Metric.mem_thickening_iff.mpr ⟨(u₁, 0), attachingCircle_iff.mpr
      ⟨by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq1_pos.le), inv_mul_cancel₀ hq1_pos.ne'], rfl⟩, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]; refine ⟨?_, ?_⟩
    · rw [dist_eq_norm, show q.1 - u₁ = (1 - (‖q.1‖)⁻¹ : ℝ) • q.1 by simp [u₁, sub_smul], norm_smul, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr ((one_le_inv₀ hq1_pos).mpr (hq1_norm ▸ hu_lt.le)))]
      have hnd : -(1 - (‖q.1‖)⁻¹) * ‖q.1‖ = 1 - ‖q.1‖ := by field_simp [hq1_pos.ne']; ring
      rw [hnd, hq1_norm]; linarith [(le_max_right (1 / 2 : ℝ) (1 - η / 2)).trans hu_ge]
    · rw [dist_zero_right, hq2_norm]
      exact hv_le.trans_lt (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hη_pos))
  obtain ⟨hEqM, hg_O, hg_notBad, hg_notCol, htor_mem⟩ := hUall_prop hq_in
  rw [← hq_euc, hEqM]; rintro (⟨y, hy_base, hy_eq⟩ | hy_col)
  · have hy_ch : y = st.surface.chart (g_tw q) := E.T6.injective (E.T6.base_sub hy_base) hg_O.2 hy_eq
    have hy_st : st.surface.chart (g_tw q) ∈ st.support := by
      have hsub : E.T6.tower.support ∪ E.T6.L ⊆ st.support ∪ K_rest := by
        intro z hz; rcases hz with hT' | hL
        · rw [E.tower_eq] at hT'
          rcases p1bStep2_extend_support_sub E.B_tower ch hT' with hB | hC
          · exact Or.inr (Or.inl (Or.inr hB))
          · obtain ⟨s', hs'⟩ := mem_iUnion.mp hC; rw [p1bStep2_oneStage_support_eq] at hs'
            by_cases he : s' = s
            · exact Or.inl (by subst he; exact hs')
            · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨s', he⟩, hs'⟩))
        · exact Or.inr (Or.inl (Or.inl hL))
      exact (hsub (hy_ch ▸ hy_base)).resolve_right fun hkr => hg_notBad (Or.inl (Or.inl hkr))
    rw [st.support_eq_caps_union rfl] at hy_st
    have hgtw_val := l4BodyPush_swarmNormalGauge_rotates_collarRadial C p.1 h hh q.1 q.2
    rcases hy_st with hsurf | hcaps
    · rw [st.surface.image_eq] at hsurf; obtain ⟨z₀, hz₀, hz₀_eq⟩ := hsurf
      have hsnd := congrArg Prod.snd (hOch0_dif.injOn (hZero_O0 hz₀) hg_O.1 hz₀_eq)
      rw [hz₀.2] at hsnd; change 0 = (g_tw q).2 at hsnd; rw [show g_tw q = _ from hgtw_val] at hsnd
      exact mul_ne_zero (unitSphere.ne _) (fun h0 => by have := congrArg Complex.re h0; simp [toComplex_re, hq1_norm] at this; linarith) hsnd.symm
    · obtain ⟨q', hq', hq'_mem⟩ := mem_iUnion₂.mp hcaps
      by_cases hqp : q' = p.1
      · subst hqp; obtain ⟨xc, hxc_s, hxc_eq⟩ := hq'_mem
        have hxc_pl : xc ∈ cap_p.sites.planeInclusion '' cap_p.sites.puncturedDisk := hxc_s.resolve_right (by simp [HandleSites.handles, st.capsHaveNoSites rfl p.1 p.2])
        obtain ⟨z', hz'_pd, rfl⟩ := hxc_pl
        by_cases hzr : ‖z'‖ ≤ ρ_cap
        · exact hg_notBad (Or.inr ⟨_, ⟨z', ⟨hz'_pd, mem_closedBall_zero_iff.mpr hzr⟩, rfl⟩, hxc_eq⟩)
        · have hz'_u := hcap_outer (mem_closedBall_zero_iff.mp hz'_pd.1) (le_of_not_ge hzr)
          have hyeq : cap_p.chart (cap_p.sites.thickenedBase (z', 0)) = st.surface.chart (f_cap1 z') := hCap_eq hz'_u.2
          change cap_p.chart (cap_p.sites.thickenedBase (z', 0)) = _ at hxc_eq; rw [hyeq] at hxc_eq
          have hpeq := hOch0_dif.injOn hz'_u.1.2.1 hg_O.1 hxc_eq
          rw [hfcap1_eq z', show g_tw q = _ from hgtw_val] at hpeq
          have hfst := (C.torusInclusion_eq p.2 p.2 (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .first (radialDirection z')))) htor_mem (Prod.mk.inj hpeq).1).2
          have hsnd := (Prod.mk.inj hpeq).2.symm; rw [(Prod.mk.inj hfst).2.symm] at hsnd
          have hq2_lt : ‖q.2‖ < δ_h := by rw [hq2_norm]; exact hv_le.trans_lt (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδh_pos))
          have hre_pos : 0 < (h (C.torusInclusion p.1 (circleParam q.2.re, 1))).val.re := hδh_re (by rw [Real.dist_eq, sub_zero]; exact (Complex.abs_re_le_norm q.2).trans_lt hq2_lt)
          exact p1bStep2_unitMul_leftHalf_ne_nonnegReal hre_pos (by rw [hq1_norm]; linarith) (sub_nonneg.mpr (mem_closedBall_zero_iff.mp hz'_pd.1)) hsnd
      · exact hg_notBad (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨q', ⟨hq', hqp⟩, hq'_mem⟩)))
  · exact hg_notCol hy_col

set_option maxHeartbeats 3200000 in
/-- **Unconditional Proof of Step 2B Sublemma 2B.4 (`P1BDirectV2Step2B_Sub4_OutletDiskAndProperThin`)**:
Blends `NWC.C` via `l4Disk_outletDisk_of_balanced_angleLift`, contracts the normal fiber onto a
body-clear twisted outer collar via `φ_δ` fixing a neighborhood of `0` (preserving `F.collar`),
and properly thins the interior framing via `SmoothCap4D.thinNormal`. -/
theorem p1bStep2_sub4_outletDiskAndProperThin_uncond : P1BDirectV2Step2B_Sub4_OutletDiskAndProperThin := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 R6 k m TW t NWC
  let E := (R6 k).extra
  obtain ⟨F₀, hCore0, hFr0⟩ := l4Disk_outletDisk_of_balanced_angleLift P.orient NWC.C (TW.T6_tw.tower.terminalBoundary t) TW.T6_tw.Φ (TW.T6_tw.D_o t) (TW.T6_tw.U_mod t)
      (TW.T6_tw.D_diffeo t) (TW.T6_tw.D_germ t) (TW.T6_tw.model_open t) (TW.T6_tw.model_disk t)
      NWC.generic.dp_open NWC.generic.transverse NWC.generic.no_triple NWC.balanced
      NWC.hUcol_o NWC.hVcol_o NWC.hd_pos NWC.hd_lt1 NWC.hR_gt1 NWC.hεcol
      NWC.hAnn_sub_U NWC.hΦcol_cd NWC.hΦcol_bij NWC.hΦcol_maps NWC.hΦinv_cd NWC.hΦ_left NWC.hΦ_right
      NWC.collar_match NWC.θ NWC.A_det_pos NWC.θ_cd NWC.θ_cos NWC.θ_sin
      NWC.Ω_open NWC.Ω_disj_obs NWC.core_sub_Ω
  obtain ⟨r_col, δ, _, hrcol_lt1, hδ0, hδ1, hCol_clear⟩ := p1bStep2_twisted_stage6_collar_disj_base (R6 k) TW t F₀.collar
  obtain ⟨φ, a, ha0, hφ_cd, hφ_inj, hφ_bij, hφ_id, hφ_le_norm, hφ_le_δ⟩ := p1bStep2_exists_normalContraction hδ0 hδ1
  let G : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, φ (euc4ToEuc2Prod z).2)
  have hG_cd : ContDiff ℝ ∞ G := euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (hφ_cd.comp euc4SndCLM.contDiff))
  have hG_inj : Injective G := fun x y hxy => by
    have hp := congrArg euc4ToEuc2Prod hxy; simp only [G, euc4ToEuc2Prod_euc2ProdToEuc4] at hp
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, ← euc2ProdToEuc4_euc4ToEuc2Prod y, Prod.ext (Prod.mk.inj hp).1 (hφ_inj (Prod.mk.inj hp).2)]
  have hG_bij (z : Euc4) : Function.Bijective (fderiv ℝ G z) := by
    let dG : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod ((fderiv ℝ φ (euc4SndCLM z)).comp euc4SndCLM))
    have hdG_ev (w : Euc4) : dG w = euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, fderiv ℝ φ (euc4SndCLM z) (euc4ToEuc2Prod w).2) := rfl
    have hG_has : HasFDerivAt G dG z := euc2ProdToEuc4CLM.hasFDerivAt.comp z (euc4FstCLM.hasFDerivAt.prodMk ((hφ_cd.differentiable (by simp) _).hasFDerivAt.comp z euc4SndCLM.hasFDerivAt))
    rw [hG_has.fderiv]
    have hinj : Injective dG := fun x y hxy => by
      have hp := congrArg euc4ToEuc2Prod hxy
      rw [hdG_ev x, hdG_ev y, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hp
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, ← euc2ProdToEuc4_euc4ToEuc2Prod y, Prod.ext (Prod.mk.inj hp).1 ((hφ_bij _).1 (Prod.mk.inj hp).2)]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let mapH (p : StandardHandle) : StandardHandle := (p.1, ⟨φ p.2.1, mem_closedBall_zero_iff.mpr ((hφ_le_norm p.2.1).trans (mem_closedBall_zero_iff.mp p.2.2))⟩)
  have hG_H (p : StandardHandle) : G (handleToEuc4 p) = handleToEuc4 (mapH p) := by simp [G, handleToEuc4, mapH, euc4ToEuc2Prod_euc2ProdToEuc4]
  let E₁ : Euc4 → M := F₀.disc.disc.extMap ∘ G
  have hE1_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E₁ := F₀.disc.disc.contMDiff_extMap.comp hG_cd.contMDiff
  have hE1_sub : E₁ '' (handleToEuc4 '' (Set.univ : Set StandardHandle)) ⊆ range F₀.disc.disc.framing := by
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; exact ⟨mapH p, by change F₀.disc.disc.framing (mapH p) = F₀.disc.disc.extMap (G (handleToEuc4 p)); rw [hG_H, F₀.disc.disc.extMap_eq]⟩
  have hE1_bij (p : StandardHandle) : Function.Bijective (fderiv ℝ (chartAt Euc4 (E₁ (handleToEuc4 p)) ∘ E₁) (handleToEuc4 p)) := by
    have hAt : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F₀.disc.disc.extMap (G (handleToEuc4 p))) ∘ F₀.disc.disc.extMap) (G (handleToEuc4 p)) :=
      (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ F₀.disc.disc.contMDiff_extMap.contMDiffAt
    have hch := ((contMDiffAt_iff_contDiffAt.mp hAt).differentiableAt (by simp)).hasFDerivAt.comp (handleToEuc4 p) (hG_cd.differentiable (by simp) _).hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F₀.disc.disc.extMap (G (handleToEuc4 p))) ∘ F₀.disc.disc.extMap) ∘ G) (handleToEuc4 p))
    rw [hch.fderiv, hG_H]; exact (F₀.disc.bij_fderiv (mapH p)).comp (hG_bij _)
  have hBdy_eq (p : attachingRegion) : E₁ (handleToEuc4 p.1) = F₀.b.map ⟨mapH p.1, p.2⟩ := by
    change F₀.disc.disc.extMap (G (handleToEuc4 p.1)) = _; rw [hG_H, F₀.disc.disc.extMap_eq, F₀.disc.disc.agrees_boundary ⟨mapH p.1, p.2⟩]
  have hBdy_inj : Injective (fun p : attachingRegion => E₁ (handleToEuc4 p.1)) := fun p q hEq => by
    dsimp only at hEq; rw [hBdy_eq p, hBdy_eq q] at hEq
    have h1 := congrArg handleToEuc4 (congrArg Subtype.val (F₀.b.isEmbedding.injective hEq))
    rw [← hG_H, ← hG_H] at h1; exact Subtype.ext (isEmbedding_handleToEuc4.injective (hG_inj h1))
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
  let b₁ : FramedDiskBoundary M OG.obstacleWExt :=
    { map := fun p => E₁ (handleToEuc4 p.1)
      isEmbedding := ((hE1_cd.continuous.comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding hBdy_inj).isEmbedding
      disjoint_obstacle := (F₀.disc.disc.disjoint_K.mono_left hE1_sub).mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨handleToEuc4 p.1, ⟨p.1, mem_univ _, rfl⟩, rfl⟩) }
  let disc₁ : CInfFramedDisc b₁ := cinfFramedDisc_of_global_smooth_l4 b₁ E₁ hE1_cd (fun _ => rfl) (F₀.disc.disc.disjoint_K.mono_left hE1_sub) hE1_bij
  let C₁ : SmoothCap4D b₁ :=
    { disc := disc₁, bij_fderiv := hE1_bij
      open_disj_bdy := by
        rw [disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
        have hp' : disc₁.framing p = F₀.disc.disc.framing (mapH p) := by rw [← disc₁.extMap_eq]; change F₀.disc.disc.extMap (G (handleToEuc4 p)) = _; rw [hG_H, F₀.disc.disc.extMap_eq]
        exact disjoint_left.mp F₀.disc.open_disj_bdy ⟨mapH p, hp, rfl⟩ ⟨⟨mapH q.1, q.2⟩, (by rw [← hp', ← hq]; exact hBdy_eq q : F₀.disc.disc.framing (mapH p) = _).symm⟩ }
  have hC1_core (u : Euc2) : discCoreMap4D C₁.disc u = discCoreMap4D F₀.disc.disc u := by
    change F₀.disc.disc.extMap (G (euc2ProdToEuc4 (u, 0))) = _; simp [G, euc4ToEuc2Prod_euc2ProdToEuc4, hφ_id 0 (by simpa using ha0)]; rfl
  have hC1_germ : F₀.disc.disc.extMap ∘ complexTwoToEuc4CLE_A8 =ᶠ[𝓝ˢ attachingCircle] C₁.disc.extMap ∘ complexTwoToEuc4CLE_A8 := by
    let U_v : Set complexTwoSpace := {z | ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 z)).2‖ < a}
    have hAtt_v : attachingCircle ⊆ U_v := by
      rintro ⟨z1, z2⟩ hz; rw [attachingCircle_iff] at hz; have hz2 : z2 = 0 := hz.2; subst hz2; change ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 (z1, 0))).2‖ < a
      rw [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4, map_zero, norm_zero]; exact ha0
    exact Filter.eventuallyEq_of_mem ((isOpen_lt (continuous_norm.comp (euc4SndCLM.continuous.comp complexTwoToEuc4CLE_A8.continuous)) continuous_const).mem_nhdsSet.mpr hAtt_v) fun z hz => by
        change F₀.disc.disc.extMap (complexTwoToEuc4CLE_A8 z) = F₀.disc.disc.extMap (G (complexTwoToEuc4CLE_A8 z))
        have hz' : ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 z)).2‖ < a := hz
        congr 1; dsimp only [G]; rw [hφ_id _ hz', euc2ProdToEuc4_euc4ToEuc2Prod]
  -- Proper normal thinning via `SmoothCap4D.thinNormal`:
  let V : Set M := E.T6.baseCarrierᶜ
  let R_th : ℝ := max (1 / 2) r_col
  have hR0 : 0 < R_th := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hR1 : R_th < 1 := max_lt (by norm_num) hrcol_lt1
  have hL_sub : euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc2) R_th ×ˢ {(0 : Euc2)}) ⊆ C₁.disc.extMap ⁻¹' V := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; have hv0 : v = 0 := hv; subst hv0
    have hlt1 : ‖u‖ < 1 := (mem_closedBall_zero_iff.mp hu).trans_lt hR1
    change discCoreMap4D C₁.disc u ∉ E.T6.baseCarrier; rw [hC1_core u, hCore0 u (mem_closedBall_zero_iff.mpr hlt1.le), ← TW.baseCarrier_eq]
    exact NWC.open_core_disj_own u hlt1
  obtain ⟨η_th, hηt_pos, hηt_sub⟩ := (((isCompact_closedBall (0 : Euc2) R_th).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open
      (E.T6.isCompact_baseCarrier.isClosed.isOpen_compl.preimage C₁.disc.contMDiff_extMap.continuous) hL_sub
  let ρ_th : ℝ := min 1 (η_th / 2)
  have hρ0 : 0 < ρ_th := lt_min zero_lt_one (half_pos hηt_pos)
  have hρ1 : ρ_th ≤ 1 := min_le_left _ _
  let C₂ : SmoothCap4D b₁ := C₁.thinNormal hρ0 hρ1 hR0 hR1
  have hC2_open_V : C₂.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases hpr : ‖(p.1 : Euc2)‖ ≤ R_th
    · change (C₁.thinNormal hρ0 hρ1 hR0 hR1).disc.framing p ∈ V
      rw [C₁.thinNormal_framing_of_le hρ0 hρ1 hR0 hR1 p hpr]; apply hηt_sub
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0), ⟨(p.1.1, 0), ⟨mem_closedBall_zero_iff.mpr hpr, rfl⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]; unfold scaleV4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ_th • p.2.1) p.1.1 0
      rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρ0.le] at h
      nlinarith [h, min_le_right (1 : ℝ) (η_th / 2), mem_closedBall_zero_iff.mp p.2.2, hηt_pos]
    · let sv : ℝ := thinNormalScale ρ_th R_th ‖(p.1 : Euc2)‖
      have hs0 : 0 ≤ sv := hρ0.le.trans (thinNormalScale_bounds hρ1 _).1
      have hs1 : sv ≤ 1 := (thinNormalScale_bounds hρ1 _).2
      have hsv_le : ‖sv • p.2.1‖ ≤ 1 := by rw [norm_smul, Real.norm_of_nonneg hs0]; nlinarith [mem_closedBall_zero_iff.mp p.2.2]
      let q : StandardHandle := (p.1, ⟨sv • p.2.1, mem_closedBall_zero_iff.mpr hsv_le⟩)
      change C₁.disc.framing q ∈ V; rw [← C₁.disc.extMap_eq q]; change F₀.disc.disc.extMap (G (handleToEuc4 q)) ∉ E.T6.baseCarrier
      rw [show G (handleToEuc4 q) = euc2ProdToEuc4 (p.1.1, φ (sv • p.2.1)) by simp [G, handleToEuc4, q, euc4ToEuc2Prod_euc2ProdToEuc4]]
      exact hCol_clear p.1.1 (φ (sv • p.2.1)) ((le_max_right _ _).trans (le_of_not_ge hpr)) (mem_ball_zero_iff.mp hp) (hφ_le_δ _ hsv_le)
  have hC2_core (u : Euc2) (_ : u ∈ ClosedD2) : discCoreMap4D C₂.disc u = discCoreMap4D F₀.disc.disc u := by
    change C₁.disc.extMap (thinNormalMap4D ρ_th R_th (euc2ProdToEuc4 (u, 0))) = _; rw [thinNormalMap4D_core]; exact hC1_core u
  obtain ⟨hdp2, htr2, hnt2, hsi2⟩ := l4Disk_preserve_dp_invariants_of_eqCore P.orient F₀.disc C₂ hC2_core F₀.dp_open F₀.transverse F₀.no_triple
  have hC2_germ : C₁.disc.extMap ∘ complexTwoToEuc4CLE_A8 =ᶠ[𝓝ˢ attachingCircle] C₂.disc.extMap ∘ complexTwoToEuc4CLE_A8 := by
    let U_r : Set complexTwoSpace := {z | (1 + R_th) / 2 < ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 z)).1‖}
    have hAtt_r : attachingCircle ⊆ U_r := by
      rintro ⟨z1, z2⟩ hz; rw [attachingCircle_iff] at hz; change (1 + R_th) / 2 < ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 (z1, z2))).1‖
      rw [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8_norm, hz.1]; linarith
    exact Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const (continuous_norm.comp (euc4FstCLM.continuous.comp complexTwoToEuc4CLE_A8.continuous))).mem_nhdsSet.mpr hAtt_r) fun z hz => by
        change C₁.disc.extMap (complexTwoToEuc4CLE_A8 z) = C₁.disc.extMap (thinNormalMap4D ρ_th R_th (complexTwoToEuc4CLE_A8 z))
        rw [thinNormalMap4D_eq_id_of_ge hR1 (le_of_lt hz)]
  have hC2_sub_Ω : range C₂.disc.framing ⊆ NWC.Ω_star := (C₁.thinNormal_range_subset hρ0 hρ1 hR0 hR1).trans
      ((by rintro _ ⟨p, rfl⟩; exact hE1_sub ⟨handleToEuc4 p, ⟨p, mem_univ _, rfl⟩, rfl⟩ : range C₁.disc.framing ⊆ _).trans hFr0)
  exact ⟨{
    b := b₁, disc := C₂, dp_open := hdp2, transverse := htr2, no_triple := hnt2
    balanced := hsi2.trans F₀.balanced, collar := (F₀.collar.trans hC1_germ).trans hC2_germ
    D_diffeo := F₀.D_diffeo, D_germ := F₀.D_germ, model_open := F₀.model_open, model_disk := F₀.model_disk },
    fun l => by
      by_cases hl : l = k
      · subst hl; exact disjoint_left.mpr fun _ hx => hC2_open_V hx
      · exact (NWC.Ω_disj_foreign l hl).mono_left ((image_subset_range _ _).trans hC2_sub_Ω),
    fun l hne => (NWC.Ω_disj_foreign l hne.symm).mono_left hC2_sub_Ω,
    NWC.Ω_disj_obs.mono_left hC2_sub_Ω, NWC.Ω_ctrl.mono hC2_sub_Ω⟩

end Sub4OutletDiskProperThin

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_sub2_stage6GaugeTwist_uncond
#print axioms Poincare4DModern.Core.p1bStep2_sub4_outletDiskAndProperThin_uncond
