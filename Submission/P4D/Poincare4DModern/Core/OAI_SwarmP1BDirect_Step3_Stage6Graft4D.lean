import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Stage6ModelDisk4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Module 6A-2c: Chart-Glued `(-)`-Side Stage-6 Grafting

Exports **`p1bStep3_replace_minus_stage6_with_charts`**: replaces all `(-)`-side Stage-6
`.partiallyCapped` stages of `T6 : P1BDirectRerootedSixLevel D H5.U k` using externally constructed
local charts `(stage_new j, W_new j, Φ_new j, D_st j)` (e.g. from
`l4BodyPush_kinkyDisc_stage_in_outletDisk_with_outlets` inside `D_parent j` / `U_priv j` / `V_priv j`),
gluing `T6.Φ` on `K_keep` with `Φ_new j` on `(stage_new j).support` via `exists_open_diffeo_of_compact_injOn`
to produce an updated `T6' : P1BDirectRerootedSixLevel D H5.U k` that:
- preserves Stages `1..5`, `(+)`-side Stage `6`, `collar`, `L_min`, `R`, `t₀'`, `image_sub : Φ' '' W' ⊆ H5.U k`,
- agrees with `T6.Φ` on a neighborhood of `K_keep` (so all `(+)`-side caps keep exact collar germs!),
- places every new `(-)`-side Stage-6 interior and terminal boundary circle strictly inside `V_priv j`!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section Stage6ChartGraft

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

private def outletCastEquiv' {s₁ s₂ : TowerStage .partiallyCapped} (e : s₁ = s₂) :
    s₁.Outlet ≃ s₂.Outlet :=
  Equiv.cast (congrArg TowerStage.Outlet e)

private lemma outletCircle_outletCastEquiv' {s₁ s₂ : TowerStage .partiallyCapped}
    (e : s₁ = s₂) (o : s₁.Outlet) :
    s₂.outletCircle (outletCastEquiv' e o) = s₁.outletCircle o := by
  cases e; rfl

/-- Private helper 1: shrink an open local diffeo `Φ_glued` injective on compact `K_tot`
to an embedded open chart `(W', chart')` via `exists_open_diffeo_of_compact_injOn`. -/
private lemma p1bStep3_graft_shrink_homeo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {W_glued K_tot : Set complexTwoSpace} {Φ_glued : complexTwoSpace → M}
    (hW_glued_open : IsOpen W_glued) (hKtot_cpt : IsCompact K_tot)
    (hKtot_sub : K_tot ⊆ W_glued)
    (hΦ_glued_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_glued W_glued)
    (hΦ_glued_bij : ∀ z ∈ W_glued,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_glued z) ∘ Φ_glued) z))
    (hKtot_inj : InjOn Φ_glued K_tot) :
    ∃ (W' : Set complexTwoSpace) (chart' : (Φ_glued '' W') ≃ₜ W'),
      IsOpen W' ∧ IsOpen (Φ_glued '' W') ∧ W' ⊆ W_glued ∧ K_tot ⊆ W' ∧
      (∀ z : W', chart'.symm z = ⟨Φ_glued z.1, mem_image_of_mem Φ_glued z.2⟩) ∧
      InjOn Φ_glued W' := by
  let U_euc : Set Euc4 := complexTwoToEuc4CLE_A8.symm ⁻¹' W_glued
  let K_euc : Set Euc4 := complexTwoToEuc4CLE_A8.symm ⁻¹' K_tot
  let F_euc : Euc4 → M := Φ_glued ∘ complexTwoToEuc4CLE_A8.symm
  have hK_euc_cpt : IsCompact K_euc := by
    have heq : K_euc = complexTwoToEuc4CLE_A8 '' K_tot := by
      ext z; constructor
      · intro hz; exact ⟨complexTwoToEuc4CLE_A8.symm z, hz, ContinuousLinearEquiv.apply_symm_apply _ _⟩
      · rintro ⟨x, hx, rfl⟩; change complexTwoToEuc4CLE_A8.symm (complexTwoToEuc4CLE_A8 x) ∈ K_tot
        rwa [ContinuousLinearEquiv.symm_apply_apply]
    rw [heq]; exact hKtot_cpt.image complexTwoToEuc4CLE_A8.continuous
  have hF_euc_bij : ∀ z ∈ U_euc, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_euc z) ∘ F_euc) z) := by
    intro z hz
    have hdiff := (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ_glued (complexTwoToEuc4CLE_A8.symm z))).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        (hΦ_glued_cd.contMDiffAt (hW_glued_open.mem_nhds hz)))).differentiableAt (by simp)
    have hfn : chartAt Euc4 (F_euc z) ∘ F_euc =
        (chartAt Euc4 (Φ_glued (complexTwoToEuc4CLE_A8.symm z)) ∘ Φ_glued) ∘ ⇑complexTwoToEuc4CLE_A8.symm := rfl
    rw [hfn, (hdiff.hasFDerivAt.comp z complexTwoToEuc4CLE_A8.symm.hasFDerivAt).fderiv]
    exact (hΦ_glued_bij _ hz).comp complexTwoToEuc4CLE_A8.symm.bijective
  obtain ⟨W_euc, inv_euc, hW_euc_open, hK_sub_Weuc, hWeuc_sub_U, _, hFW_open, hinv_cd, hinv_left, _⟩ :=
    exists_open_diffeo_of_compact_injOn
      (hW_glued_open.preimage complexTwoToEuc4CLE_A8.symm.continuous) hK_euc_cpt
      (preimage_mono hKtot_sub)
      (hΦ_glued_cd.comp complexTwoToEuc4CLE_A8.symm.contDiff.contMDiff.contMDiffOn fun _ h => h)
      hF_euc_bij (fun _ hx _ hy hEq => complexTwoToEuc4CLE_A8.symm.injective (hKtot_inj hx hy hEq))
  let W' : Set complexTwoSpace := complexTwoToEuc4CLE_A8 ⁻¹' W_euc
  have hW'_open : IsOpen W' := hW_euc_open.preimage complexTwoToEuc4CLE_A8.continuous
  have hW'_sub_glued : W' ⊆ W_glued := fun _ hx => by simpa [U_euc] using hWeuc_sub_U hx
  have hKtot_sub_W' : K_tot ⊆ W' := fun _ hx => hK_sub_Weuc (by simpa [K_euc] using hx)
  let Φ_inv' : M → complexTwoSpace := complexTwoToEuc4CLE_A8.symm ∘ inv_euc
  have hΦ_inv_left : ∀ z ∈ W', Φ_inv' (Φ_glued z) = z := fun z hz => by
    dsimp only [Φ_inv', Function.comp_apply]
    have h1 : inv_euc (F_euc (complexTwoToEuc4CLE_A8 z)) = complexTwoToEuc4CLE_A8 z := hinv_left _ hz
    simp only [F_euc, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] at h1
    rw [h1, ContinuousLinearEquiv.symm_apply_apply]
  have hΦ_inv_right : ∀ y ∈ Φ_glued '' W', Φ_glued (Φ_inv' y) = y := by
    rintro _ ⟨z, hz, rfl⟩; rw [hΦ_inv_left z hz]
  have hV'_eq : Φ_glued '' W' = F_euc '' W_euc := by
    ext m; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨complexTwoToEuc4CLE_A8 x, hx, by simp [F_euc]⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨complexTwoToEuc4CLE_A8.symm z, by simpa [W'] using hz, rfl⟩
  have hinv_cd' : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Φ_inv' (Φ_glued '' W') := by
    rw [hV'_eq]; exact complexTwoToEuc4CLE_A8.symm.contDiff.contMDiff.comp_contMDiffOn hinv_cd
  let chart' : (Φ_glued '' W') ≃ₜ W' :=
    { toFun := fun y => ⟨Φ_inv' y.1, by rcases y.2 with ⟨x, hx, hEq⟩; rwa [← hEq, hΦ_inv_left x hx]⟩
      invFun := fun z => ⟨Φ_glued z.1, mem_image_of_mem _ z.2⟩
      left_inv := fun y => Subtype.ext (hΦ_inv_right y.1 y.2)
      right_inv := fun z => Subtype.ext (hΦ_inv_left z.1 z.2)
      continuous_toFun := (hinv_cd'.continuousOn.comp_continuous continuous_subtype_val fun y => y.2).subtype_mk
        (fun y => by rcases y.2 with ⟨x, hx, hEq⟩; change Φ_inv' y.1 ∈ W'; rwa [← hEq, hΦ_inv_left x hx])
      continuous_invFun := ((hΦ_glued_cd.mono hW'_sub_glued).continuousOn.comp_continuous
        continuous_subtype_val fun z => z.2).subtype_mk (fun z => mem_image_of_mem Φ_glued z.2) }
  exact ⟨W', chart', hW'_open, hV'_eq ▸ hFW_open, hW'_sub_glued, hKtot_sub_W', fun _ => rfl,
    fun z₁ hz₁ z₂ hz₂ hEq => by rw [← hΦ_inv_left z₁ hz₁, ← hΦ_inv_left z₂ hz₂, hEq]⟩

set_option maxHeartbeats 800000 in
/-- Private helper 2: patch-glue `T6.Φ` on `K_keep` with `Φ_new j` on `(stage_new j).support`,
shrinking to an embedded open chart `(W', Φ', chart')` via `p1bStep3_graft_shrink_homeo`. -/
private lemma p1bStep3_graft_glue_chart
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    {K_keep K_tot : Set complexTwoSpace}
    (hKkeep_sub_W : K_keep ⊆ T6.W)
    (hbody5_sub_keep : dec.body5Support ⊆ K_keep)
    (hKtot_cpt : IsCompact K_tot)
    (U_priv : {j : dec.Stage5Idx // dec.isPlus5 j = false} → Set complexTwoSpace)
    (hUpriv_open : ∀ j, IsOpen (U_priv j))
    (hUpriv_disj_keep : ∀ j, Disjoint (U_priv j) K_keep)
    (hUpriv_pw : Pairwise fun j₁ j₂ => Disjoint (U_priv j₁) (U_priv j₂))
    (V_priv : {j : dec.Stage5Idx // dec.isPlus5 j = false} → Set M)
    (hVpriv_open : ∀ j, IsOpen (V_priv j))
    (hVpriv_disj_keep : ∀ j, Disjoint (V_priv j) (T6.Φ '' K_keep ∪ range T6.collar.collarMap))
    (hVpriv_pw : Pairwise fun j₁ j₂ => Disjoint (V_priv j₁) (V_priv j₂))
    (stage_new : {j : dec.Stage5Idx // dec.isPlus5 j = false} → TowerStage .partiallyCapped)
    (W_new : {j : dec.Stage5Idx // dec.isPlus5 j = false} → Set complexTwoSpace)
    (Φ_new : {j : dec.Stage5Idx // dec.isPlus5 j = false} → complexTwoSpace → M)
    (hWn_open : ∀ j, IsOpen (W_new j))
    (hSn_sub_W : ∀ j, (stage_new j).support ⊆ W_new j)
    (hSn_int_U : ∀ j, (stage_new j).interiorSupport ⊆ U_priv j)
    (hΦn_cd : ∀ j, ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ (Φ_new j) (W_new j))
    (hΦn_inj : ∀ j, InjOn (Φ_new j) (W_new j))
    (hΦn_bij : ∀ j, ∀ y ∈ W_new j, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_new j y) ∘ Φ_new j) y))
    (hΦn_H5 : ∀ j, Φ_new j '' W_new j ⊆ H5.U k)
    (hΦn_int_V : ∀ j, Φ_new j '' (stage_new j).interiorSupport ⊆ V_priv j)
    (hΦn_germ : ∀ j, Φ_new j =ᶠ[𝓝ˢ (dec.stage5OutletCircle j.1).support] T6.Φ)
    (hSn_germ : ∀ j, SameBoundaryGerm (stage_new j).surface.attachingBoundary.chart (dec.stage5OutletCircle j.1).chart)
    (hKtot_eq : K_tot = K_keep ∪ ⋃ j : {j : dec.Stage5Idx // dec.isPlus5 j = false}, (stage_new j).interiorSupport) :
    ∃ (W' : Set complexTwoSpace) (Φ' : complexTwoSpace → M) (chart' : (Φ' '' W') ≃ₜ W'),
      IsOpen W' ∧ IsOpen (Φ' '' W') ∧
      (∀ z : W', chart'.symm z = ⟨Φ' z.1, mem_image_of_mem Φ' z.2⟩) ∧
      ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ' W' ∧
      (∀ z ∈ W', Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ' z) ∘ Φ') z)) ∧
      InjOn Φ' W' ∧
      K_tot ⊆ W' ∧
      Φ' '' W' ⊆ H5.U k ∧
      (∃ W_body_s : Set complexTwoSpace, IsOpen W_body_s ∧ K_keep ⊆ W_body_s ∧ EqOn Φ' T6.Φ W_body_s) ∧
      (∀ j : {j : dec.Stage5Idx // dec.isPlus5 j = false}, EqOn Φ' (Φ_new j) (stage_new j).support) := by
  classical
  let NegIdx := {j : dec.Stage5Idx // dec.isPlus5 j = false}
  have : Finite dec.Stage5Idx := dec.finite_stage5Idx
  have : Finite NegIdx := inferInstance
  have htip5 (j : dec.Stage5Idx) : (dec.stage5OutletCircle j).support ⊆ dec.body5Support :=
    ((dec.r₅ j.1 j.2.1 j.2.2.1 j.2.2.2.1).tips j.2.2.2.2).trans
      ((dec.r₅ j.1 j.2.1 j.2.2.1 j.2.2.2.1).nostrict.trans
        (fun _ hx => Or.inr (mem_iUnion.mpr ⟨j.1, mem_iUnion.mpr ⟨j.2.1,
          mem_iUnion.mpr ⟨j.2.2.1, mem_iUnion.mpr ⟨j.2.2.2.1, hx⟩⟩⟩⟩)))
  have hex_patch (j : NegIdx) :
      ∃ (O_j W_ji : Set complexTwoSpace),
        IsOpen O_j ∧ IsOpen W_ji ∧
        (dec.stage5OutletCircle j.1).support ⊆ O_j ∧
        O_j ⊆ T6.W ∩ W_new j ∧
        EqOn (Φ_new j) T6.Φ O_j ∧
        (stage_new j).support \ O_j ⊆ W_ji ∧
        W_ji ⊆ W_new j ∧
        closure W_ji ⊆ U_priv j ∧
        Φ_new j '' W_ji ⊆ V_priv j := by
    have hEq_nhd : {x | x ∈ T6.W ∧ x ∈ W_new j ∧ Φ_new j x = T6.Φ x} ∈
        𝓝ˢ (dec.stage5OutletCircle j.1).support :=
      Filter.inter_mem
        (T6.openW.mem_nhdsSet.mpr ((htip5 j.1).trans (hbody5_sub_keep.trans hKkeep_sub_W)))
        (Filter.inter_mem
          ((hWn_open j).mem_nhdsSet.mpr
            (((hSn_germ j).framedCircle_image_eq.symm ▸ (stage_new j).inlet_subset).trans (hSn_sub_W j)))
          (hΦn_germ j))
    obtain ⟨O_j, hOj_open, hg_Oj, hOj_prop⟩ := _root_.mem_nhdsSet_iff_exists.mp hEq_nhd
    have hKint_cpt : IsCompact ((stage_new j).support \ O_j) := (stage_new j).compact_support.diff hOj_open
    have hKint_sub_int : (stage_new j).support \ O_j ⊆ (stage_new j).interiorSupport := by
      rintro x ⟨hxs, hxnO⟩
      rw [(stage_new j).interiorSupport_eq]
      exact ⟨hxs, fun hxb => hxnO (hg_Oj ((hSn_germ j).framedCircle_image_eq ▸ hxb))⟩
    let U_ji : Set complexTwoSpace := (W_new j ∩ U_priv j) ∩ (W_new j ∩ (Φ_new j ⁻¹' V_priv j))
    have hUji_open : IsOpen U_ji :=
      ((hWn_open j).inter (hUpriv_open j)).inter
        ((hΦn_cd j).continuousOn.isOpen_inter_preimage (hWn_open j) (hVpriv_open j))
    have hKint_sub_Uji : (stage_new j).support \ O_j ⊆ U_ji := fun x hx =>
      let hxi := hKint_sub_int hx
      ⟨⟨hSn_sub_W j hx.1, hSn_int_U j hxi⟩, ⟨hSn_sub_W j hx.1, hΦn_int_V j (mem_image_of_mem _ hxi)⟩⟩
    obtain ⟨W_ji, hWji_open, hK_sub_Wji, _, hcl_Wji⟩ :=
      p1bStep3_compact_sub_open_closure hKint_cpt hUji_open hKint_sub_Uji
    refine ⟨O_j, W_ji, hOj_open, hWji_open, hg_Oj,
      fun _ hx => ⟨(hOj_prop hx).1, (hOj_prop hx).2.1⟩, fun _ hx => (hOj_prop hx).2.2,
      hK_sub_Wji, fun _ hx => (hcl_Wji (subset_closure hx)).1.1,
      hcl_Wji.trans (fun _ h => h.1.2),
      image_subset_iff.mpr fun _ hx => (hcl_Wji (subset_closure hx)).2.2⟩
  choose O_j W_ji hOj_open hWji_open _ hOj_sub hOj_eq hKint_sub hWji_sub_Wn hcl_Wji _ using hex_patch
  let W_body_s : Set complexTwoSpace := T6.W \ ⋃ j : NegIdx, closure (W_ji j)
  have hW_body_s_open : IsOpen W_body_s := T6.openW.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  have hKkeep_sub_Wbs : K_keep ⊆ W_body_s := fun x hx =>
    ⟨hKkeep_sub_W hx, fun hmem => by
      obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
      exact Set.disjoint_left.mp (hUpriv_disj_keep j) (hcl_Wji j hj) hx⟩
  let O_j' (j : NegIdx) : Set complexTwoSpace := O_j j \ ⋃ j' : {j' : NegIdx // j' ≠ j}, closure (W_ji j'.1)
  have hOj'_open (j : NegIdx) : IsOpen (O_j' j) :=
    (hOj_open j).sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  let W_j_s (j : NegIdx) : Set complexTwoSpace := O_j' j ∪ W_ji j
  have hWjs_open (j : NegIdx) : IsOpen (W_j_s j) := (hOj'_open j).union (hWji_open j)
  have hWjs_sub_Wn (j : NegIdx) : W_j_s j ⊆ W_new j :=
    union_subset (sdiff_subset.trans ((hOj_sub j).trans inter_subset_right)) (hWji_sub_Wn j)
  have hSn_sub_Wjs (j : NegIdx) : (stage_new j).support ⊆ W_j_s j := fun x hx => by
    by_cases hxO : x ∈ O_j j
    · refine Or.inl ⟨hxO, fun hmem => ?_⟩
      obtain ⟨⟨j', hne⟩, hj'⟩ := mem_iUnion.mp hmem
      have hxU' : x ∈ U_priv j' := hcl_Wji j' hj'
      by_cases hxb : x ∈ (stage_new j).surface.attachingBoundary.support
      · rw [(hSn_germ j).framedCircle_image_eq] at hxb
        exact Set.disjoint_left.mp (hUpriv_disj_keep j') hxU' (hbody5_sub_keep (htip5 j.1 hxb))
      · exact Set.disjoint_left.mp (hUpriv_pw hne) hxU'
          (hSn_int_U j ((stage_new j).interiorSupport_eq.symm ▸ ⟨hx, hxb⟩))
    · exact Or.inr (hKint_sub j ⟨hx, hxO⟩)
  have h_agree_body (j : NegIdx) {x : complexTwoSpace} (hxj : x ∈ W_j_s j) (hxb : x ∈ W_body_s) :
      Φ_new j x = T6.Φ x := by
    rcases hxj with hxO | hxji
    · exact hOj_eq j hxO.1
    · exact (hxb.2 (mem_iUnion.mpr ⟨j, subset_closure hxji⟩)).elim
  have h_agree_pair (j₁ j₂ : NegIdx) {x : complexTwoSpace} (hx₁ : x ∈ W_j_s j₁) (hx₂ : x ∈ W_j_s j₂) :
      Φ_new j₁ x = Φ_new j₂ x := by
    by_cases heq : j₁ = j₂
    · subst heq; rfl
    · have hn₁ : x ∉ W_ji j₁ := fun h1 => by
        rcases hx₂ with hxO₂ | hxji₂
        · exact hxO₂.2 (mem_iUnion.mpr ⟨⟨j₁, heq⟩, subset_closure h1⟩)
        · exact Set.disjoint_left.mp (hUpriv_pw heq) (hcl_Wji j₁ (subset_closure h1))
            (hcl_Wji j₂ (subset_closure hxji₂))
      have hn₂ : x ∉ W_ji j₂ := fun h2 => by
        rcases hx₁ with hxO₁ | hxji₁
        · exact hxO₁.2 (mem_iUnion.mpr ⟨⟨j₂, Ne.symm heq⟩, subset_closure h2⟩)
        · exact Set.disjoint_left.mp (hUpriv_pw heq) (hcl_Wji j₁ (subset_closure hxji₁))
            (hcl_Wji j₂ (subset_closure h2))
      rw [hOj_eq j₁ (hx₁.resolve_right hn₁).1, hOj_eq j₂ (hx₂.resolve_right hn₂).1]
  let W_glued : Set complexTwoSpace := W_body_s ∪ ⋃ j : NegIdx, W_j_s j
  have hW_glued_open : IsOpen W_glued := hW_body_s_open.union (isOpen_iUnion hWjs_open)
  let Φ_glued : complexTwoSpace → M := fun x =>
    if h : ∃ j : NegIdx, x ∈ W_j_s j then Φ_new (Classical.choose h) x else T6.Φ x
  have hΦ_glued_eq_j (j : NegIdx) : EqOn Φ_glued (Φ_new j) (W_j_s j) := fun x hx => by
    have hex : ∃ j' : NegIdx, x ∈ W_j_s j' := ⟨j, hx⟩
    dsimp only [Φ_glued]; rw [dite_eq_left hex]
    exact h_agree_pair (Classical.choose hex) j (Classical.choose_spec hex) hx
  have hΦ_glued_eq_body : EqOn Φ_glued T6.Φ W_body_s := fun x hx => by
    dsimp only [Φ_glued]; split_ifs with hex
    · exact h_agree_body (Classical.choose hex) (Classical.choose_spec hex) hx
    · rfl
  have hΦ_glued_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_glued W_glued := by
    intro x hx
    rcases hx with hxb | hxj
    · exact ((T6.smooth.contMDiffAt (T6.openW.mem_nhds hxb.1)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hW_body_s_open.mem_nhds hxb) fun _ hy => hΦ_glued_eq_body hy)).contMDiffWithinAt
    · obtain ⟨j, hxj⟩ := mem_iUnion.mp hxj
      exact (((hΦn_cd j).contMDiffAt ((hWn_open j).mem_nhds (hWjs_sub_Wn j hxj))).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((hWjs_open j).mem_nhds hxj) fun _ hy => hΦ_glued_eq_j j hy)).contMDiffWithinAt
  have hΦ_glued_bij : ∀ z ∈ W_glued, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_glued z) ∘ Φ_glued) z) := by
    intro z hz
    rcases hz with hzb | hzj
    · have hev : Φ_glued =ᶠ[𝓝 z] T6.Φ :=
        Filter.eventually_of_mem (hW_body_s_open.mem_nhds hzb) fun _ hy => hΦ_glued_eq_body hy
      rw [hev.eq_of_nhds, (hev.fun_comp (chartAt Euc4 (T6.Φ z))).fderiv_eq]; exact T6.regular z hzb.1
    · obtain ⟨j, hzj⟩ := mem_iUnion.mp hzj
      have hev : Φ_glued =ᶠ[𝓝 z] Φ_new j :=
        Filter.eventually_of_mem ((hWjs_open j).mem_nhds hzj) fun _ hy => hΦ_glued_eq_j j hy
      rw [hev.eq_of_nhds, (hev.fun_comp (chartAt Euc4 (Φ_new j z))).fderiv_eq]
      exact hΦn_bij j z (hWjs_sub_Wn j hzj)
  have hΦ_glued_H5 : Φ_glued '' W_glued ⊆ H5.U k := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with hxb | hxj
    · rw [hΦ_glued_eq_body hxb]; exact T6.image_sub (mem_image_of_mem _ hxb.1)
    · obtain ⟨j, hxj⟩ := mem_iUnion.mp hxj
      rw [hΦ_glued_eq_j j hxj]; exact hΦn_H5 j (mem_image_of_mem _ (hWjs_sub_Wn j hxj))
  have hKtot_sub : K_tot ⊆ W_glued := by
    rw [hKtot_eq]
    exact union_subset (hKkeep_sub_Wbs.trans subset_union_left)
      (iUnion_subset fun j => (((stage_new j).nostrict).trans (hSn_sub_Wjs j)).trans
        ((subset_iUnion W_j_s j).trans subset_union_right))
  have hKtot_inj : InjOn Φ_glued K_tot := by
    intro x hx y hy hEq
    rw [hKtot_eq] at hx hy
    have hbase_mem (z : complexTwoSpace) (hz : z ∈ K_keep) : Φ_glued z ∈ T6.Φ '' K_keep := by
      rw [hΦ_glued_eq_body (hKkeep_sub_Wbs hz)]; exact mem_image_of_mem _ hz
    have hcap_mem (j : NegIdx) (z : complexTwoSpace) (hz : z ∈ (stage_new j).interiorSupport) :
        Φ_glued z ∈ V_priv j := by
      rw [hΦ_glued_eq_j j (hSn_sub_Wjs j ((stage_new j).nostrict hz))]
      exact hΦn_int_V j (mem_image_of_mem _ hz)
    rcases hx with hxb | hxc <;> rcases hy with hyb | hyc
    · rw [hΦ_glued_eq_body (hKkeep_sub_Wbs hxb), hΦ_glued_eq_body (hKkeep_sub_Wbs hyb)] at hEq
      exact T6.injective (hKkeep_sub_W hxb) (hKkeep_sub_W hyb) hEq
    · obtain ⟨j, hyj⟩ := mem_iUnion.mp hyc
      exact (Set.disjoint_left.mp (hVpriv_disj_keep j) (hcap_mem j y hyj) (hEq ▸ Or.inl (hbase_mem x hxb))).elim
    · obtain ⟨j, hxj⟩ := mem_iUnion.mp hxc
      exact (Set.disjoint_left.mp (hVpriv_disj_keep j) (hcap_mem j x hxj) (hEq.symm ▸ Or.inl (hbase_mem y hyb))).elim
    · obtain ⟨j₁, hxj₁⟩ := mem_iUnion.mp hxc; obtain ⟨j₂, hyj₂⟩ := mem_iUnion.mp hyc
      by_cases hjeq : j₁ = j₂
      · subst hjeq
        rw [hΦ_glued_eq_j j₁ (hSn_sub_Wjs j₁ ((stage_new j₁).nostrict hxj₁)),
            hΦ_glued_eq_j j₁ (hSn_sub_Wjs j₁ ((stage_new j₁).nostrict hyj₂))] at hEq
        exact hΦn_inj j₁ (hSn_sub_W j₁ ((stage_new j₁).nostrict hxj₁))
          (hSn_sub_W j₁ ((stage_new j₁).nostrict hyj₂)) hEq
      · exact (Set.disjoint_left.mp (hVpriv_pw hjeq) (hcap_mem j₁ x hxj₁) (hEq ▸ hcap_mem j₂ y hyj₂)).elim
  obtain ⟨W', chart', hW'_open, hV'_open, hW'_sub_glued, hKtot_sub_W', hchart'_eq, hΦ_glued_inj⟩ :=
    p1bStep3_graft_shrink_homeo hW_glued_open hKtot_cpt hKtot_sub hΦ_glued_cd hΦ_glued_bij hKtot_inj
  exact ⟨W', Φ_glued, chart', hW'_open, hV'_open, hchart'_eq,
    hΦ_glued_cd.mono hW'_sub_glued, fun z hz => hΦ_glued_bij z (hW'_sub_glued hz), hΦ_glued_inj,
    hKtot_sub_W', (image_mono hW'_sub_glued).trans hΦ_glued_H5,
    ⟨W_body_s, hW_body_s_open, hKkeep_sub_Wbs, hΦ_glued_eq_body⟩,
    fun j _ hx => hΦ_glued_eq_j j (hSn_sub_Wjs j hx)⟩

/-- Private helper: separate open model rooms `U_new o ⊆ U_priv` for each new `(-)`-side Stage-6 stage. -/
private lemma p1bStep3_graft_neg_models
    (stage : TowerStage .partiallyCapped) (U_priv : Set complexTwoSpace)
    (D_st : stage.Outlet → ambientSelfMap)
    (hUpriv_open : IsOpen U_priv)
    (hDst_dif : ∀ o, DiffeoOn (D_st o) (zeroSlice closedUnitDisk))
    (hDst_germ : ∀ o, SameBoundaryGerm (D_st o) (stage.outletCircle o).chart)
    (hDst_in_U : ∀ o, D_st o '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_priv)
    (hDst_avoid : ∀ o, Disjoint (D_st o '' zeroSlice (ball (0 : ℂ) 1)) stage.support)
    (hDst_pw : Pairwise fun o₁ o₂ =>
      Disjoint (D_st o₁ '' zeroSlice (ball (0 : ℂ) 1)) (D_st o₂ '' zeroSlice (ball (0 : ℂ) 1))) :
    ∃ U_new : stage.Outlet → Set complexTwoSpace,
      (∀ o, IsOpen (U_new o)) ∧
      (∀ o, D_st o '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_new o) ∧
      (∀ o, U_new o ⊆ U_priv) ∧
      (∀ o, Disjoint (U_new o) stage.support) ∧
      Pairwise (fun o₁ o₂ => Disjoint (U_new o₁) (U_new o₂)) := by
  classical
  have hB_cl : IsClosed (stage.support ∪ U_privᶜ) :=
    stage.compact_support.isClosed.union hUpriv_open.isClosed_compl
  have hAB_j : ∀ o : stage.Outlet,
      Disjoint (D_st o '' zeroSlice (ball (0 : ℂ) 1)) (stage.support ∪ U_privᶜ) := fun o =>
    Disjoint.union_right (hDst_avoid o) (disjoint_compl_right_iff_subset.mpr (hDst_in_U o))
  have hAA_j : ∀ o₁ o₂ : stage.Outlet, o₁ ≠ o₂ →
      Disjoint (closure (D_st o₁ '' zeroSlice (ball (0 : ℂ) 1))) (D_st o₂ '' zeroSlice (ball (0 : ℂ) 1)) := by
    intro o₁ o₂ hne
    have hcl : closure (D_st o₁ '' zeroSlice (ball (0 : ℂ) 1)) ⊆ D_st o₁ '' zeroSlice closedUnitDisk :=
      closure_minimal (image_mono (Set.prod_mono ball_subset_closedBall Subset.rfl))
        ((isCompact_closedUnitDisk.prod isCompact_singleton).image_of_continuousOn (hDst_dif o₁).cont).isClosed
    have hsplit : D_st o₁ '' zeroSlice closedUnitDisk ⊆
        (D_st o₁ '' zeroSlice (ball (0 : ℂ) 1)) ∪ stage.support := by
      rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      rcases lt_or_eq_of_le (mem_closedUnitDisk_iff.mp hz) with hlt | heq
      · exact Or.inl ⟨(z, 0), ⟨mem_ball_zero_iff.mpr hlt, rfl⟩, rfl⟩
      · refine Or.inr (stage.nostrict (stage.tips o₁ ⟨(z, 0), attachingCircle_iff.mpr ⟨heq, rfl⟩,
          (mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp (hDst_germ o₁) (z, 0) (attachingCircle_iff.mpr ⟨heq, rfl⟩))).symm⟩))
    exact (Disjoint.union_left (hDst_pw hne) (hDst_avoid o₂).symm).mono_left (hcl.trans hsplit)
  obtain ⟨U_new, hUn_o, hUn_d, hUn_B, hUn_pw⟩ :=
    exists_separated_open_nbhds_of_closure_disjoint_A8 hB_cl
      (fun o => D_st o '' zeroSlice (ball (0 : ℂ) 1)) hAB_j hAA_j
  exact ⟨U_new, hUn_o, hUn_d, fun o => disjoint_compl_right_iff_subset.mp ((hUn_B o).mono_right subset_union_right),
    fun o => (hUn_B o).mono_right subset_union_left, hUn_pw⟩

set_option maxHeartbeats 1600000 in
/-- **Chart-Glued `(-)`-Side Stage-6 Grafting (`p1bStep3_replace_minus_stage6_with_charts`)**:
Glues `T6.Φ` (on `K_keep`) with replacement charts `(stage_new j, W_new j, Φ_new j, D_st j)` (mapping
`U_priv j` into `V_priv j ⊆ H5.U k`) into an updated `T6' : P1BDirectRerootedSixLevel D H5.U k`! -/
theorem p1bStep3_replace_minus_stage6_with_charts
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    {t₀' : ℝ} {L_min : Set complexTwoSpace}
    (_ht₀_le : T6.t₀ ≤ t₀') (ht₀'_lt : t₀' < 1 / 2)
    (hLmin_cpt : IsCompact L_min) (hLmin_sub : L_min ⊆ T6.L)
    (hprod_min : ∀ p : outerCollarAnnulus, t₀' ≤ ‖(p.1.1 : Euc2)‖ → ‖(p.1.1 : Euc2)‖ ≤ 1 / 2 →
      let z := T6.tower.attachingBoundary.chart ((2 : ℝ) • oaiEuc2Iso p.1.1.1, T6.R • oaiEuc2Iso p.1.2.1)
      z ∈ L_min ∧ T6.Φ z = T6.collar.collarMap p)
    (U_priv : {j : dec.Stage5Idx // dec.isPlus5 j = false} → Set complexTwoSpace)
    (U_mod' : {t : T6.tower.Terminal // dec.isPlusTerminal t = true} → Set complexTwoSpace)
    (hUpriv_open : ∀ j, IsOpen (U_priv j))
    (hUpriv_disj_keep : ∀ j, Disjoint (U_priv j)
      (dec.body5Support ∪ L_min ∪ ⋃ jP : {j : dec.Stage5Idx // dec.isPlus5 j = true}, (dec.stage6 jP.1).support))
    (hUpriv_pw : Pairwise fun j₁ j₂ => Disjoint (U_priv j₁) (U_priv j₂))
    (hUmod'_open : ∀ t, IsOpen (U_mod' t))
    (hUmod'_sub : ∀ t, U_mod' t ⊆ T6.U_mod t.1)
    (hUmod'_disk : ∀ t, T6.D_o t.1 '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_mod' t)
    (hUpriv_disj_Umod' : ∀ j t, Disjoint (U_priv j) (U_mod' t))
    (V_priv : {j : dec.Stage5Idx // dec.isPlus5 j = false} → Set M)
    (hVpriv_open : ∀ j, IsOpen (V_priv j))
    (hVpriv_disj_keep : ∀ j, Disjoint (V_priv j)
      (T6.Φ '' (dec.body5Support ∪ L_min ∪
        ⋃ jP : {j : dec.Stage5Idx // dec.isPlus5 j = true}, (dec.stage6 jP.1).support) ∪
        range T6.collar.collarMap))
    (hVpriv_pw : Pairwise fun j₁ j₂ => Disjoint (V_priv j₁) (V_priv j₂))
    (stage_new : {j : dec.Stage5Idx // dec.isPlus5 j = false} → TowerStage .partiallyCapped)
    (W_new : {j : dec.Stage5Idx // dec.isPlus5 j = false} → Set complexTwoSpace)
    (Φ_new : {j : dec.Stage5Idx // dec.isPlus5 j = false} → complexTwoSpace → M)
    (D_st : ∀ j : {j : dec.Stage5Idx // dec.isPlus5 j = false}, (stage_new j).Outlet → ambientSelfMap)
    (hWn_open : ∀ j, IsOpen (W_new j))
    (hSn_sub_W : ∀ j, (stage_new j).support ⊆ W_new j)
    (hSn_int_U : ∀ j, (stage_new j).interiorSupport ⊆ U_priv j)
    (hΦn_cd : ∀ j, ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ (Φ_new j) (W_new j))
    (hΦn_inj : ∀ j, InjOn (Φ_new j) (W_new j))
    (hΦn_bij : ∀ j, ∀ y ∈ W_new j, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_new j y) ∘ Φ_new j) y))
    (hΦn_H5 : ∀ j, Φ_new j '' W_new j ⊆ H5.U k)
    (hΦn_int_V : ∀ j, Φ_new j '' (stage_new j).interiorSupport ⊆ V_priv j)
    (hΦn_germ : ∀ j, Φ_new j =ᶠ[𝓝ˢ (dec.stage5OutletCircle j.1).support] T6.Φ)
    (hSn_germ : ∀ j, SameBoundaryGerm (stage_new j).surface.attachingBoundary.chart (dec.stage5OutletCircle j.1).chart)
    (hDst_dif : ∀ j o, DiffeoOn (D_st j o) (zeroSlice closedUnitDisk))
    (hDst_germ : ∀ j o, SameBoundaryGerm (D_st j o) ((stage_new j).outletCircle o).chart)
    (hDst_in_U : ∀ j o, D_st j o '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_priv j)
    (hDst_avoid : ∀ j o, Disjoint (D_st j o '' zeroSlice (ball (0 : ℂ) 1)) (stage_new j).support)
    (hDst_pw : ∀ j, Pairwise fun o₁ o₂ =>
      Disjoint (D_st j o₁ '' zeroSlice (ball (0 : ℂ) 1)) (D_st j o₂ '' zeroSlice (ball (0 : ℂ) 1))) :
    ∃ (T6' : P1BDirectRerootedSixLevel D H5.U k)
      (htow : T6'.tower = dec.rebuildTower (dec.replaceMinusStage6 stage_new)),
      T6'.L = L_min ∧ T6'.t₀ = t₀' ∧ T6'.R = T6.R ∧
      range T6'.collar.collarMap = range T6.collar.collarMap ∧
      EqOn T6'.Φ T6.Φ
        (dec.body5Support ∪ L_min ∪ ⋃ jP : {j : dec.Stage5Idx // dec.isPlus5 j = true}, (dec.stage6 jP.1).support) ∧
      (∀ x ∈ (dec.body5Support ∪ L_min ∪ ⋃ jP : {j : dec.Stage5Idx // dec.isPlus5 j = true}, (dec.stage6 jP.1).support),
        T6'.Φ =ᶠ[𝓝 x] T6.Φ) ∧
      (∀ j : {j : dec.Stage5Idx // dec.isPlus5 j = false}, EqOn T6'.Φ (Φ_new j) (stage_new j).support) ∧
      T6'.baseCarrier ⊆
        T6.Φ '' (dec.body5Support ∪ L_min ∪ ⋃ jP : {j : dec.Stage5Idx // dec.isPlus5 j = true}, (dec.stage6 jP.1).support) ∪
          (⋃ j : {j : dec.Stage5Idx // dec.isPlus5 j = false}, V_priv j) ∪ range T6.collar.collarMap ∧
      (∀ (t' : T6'.tower.Terminal),
        (∀ hpos : dec.isPlus5 (dec.rebuildTermEquiv (dec.replaceMinusStage6 stage_new)
            (Equiv.cast (congrArg Tower.Terminal htow) t')).1 = true,
          ∃ t : {t : T6.tower.Terminal // dec.isPlusTerminal t = true},
            SameBoundaryGerm (T6'.tower.terminalBoundary t').chart (T6.tower.terminalBoundary t.1).chart ∧
            (T6'.tower.terminalBoundary t').support = (T6.tower.terminalBoundary t.1).support ∧
            T6'.Φ =ᶠ[𝓝ˢ (T6.tower.terminalBoundary t.1).support] T6.Φ) ∧
        (∀ hneg : dec.isPlus5 (dec.rebuildTermEquiv (dec.replaceMinusStage6 stage_new)
            (Equiv.cast (congrArg Tower.Terminal htow) t')).1 = false,
          T6'.Φ '' (T6'.tower.terminalBoundary t').support ⊆
            V_priv ⟨(dec.rebuildTermEquiv (dec.replaceMinusStage6 stage_new)
              (Equiv.cast (congrArg Tower.Terminal htow) t')).1, hneg⟩)) := by
  classical
  let NegIdx := {j : dec.Stage5Idx // dec.isPlus5 j = false}
  let PosTerm := {t : T6.tower.Terminal // dec.isPlusTerminal t = true}
  let K_keep : Set complexTwoSpace :=
    dec.body5Support ∪ L_min ∪ ⋃ jP : {j : dec.Stage5Idx // dec.isPlus5 j = true}, (dec.stage6 jP.1).support
  let r₆' := dec.replaceMinusStage6 stage_new
  have : Finite dec.Stage5Idx := dec.finite_stage5Idx
  have : Finite NegIdx := inferInstance
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ (i₁) : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ (i₁ i₂) : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ (ha₂ i₁).sub i₂
  have ha₄ (i₁ i₂ i₃) : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible := dec.eq₄ i₁ i₂ i₃ ▸ (ha₃ i₁ i₂).sub i₃
  have ha₅ (i₁ i₂ i₃ i₄) : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible :=
    dec.eq₅ i₁ i₂ i₃ i₄ ▸ (ha₄ i₁ i₂ i₃).sub i₄
  have ha₆ (j : dec.Stage5Idx) : (Tower.attach (dec.stage6 j) (dec.h₆ j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2)).Admissible :=
    dec.eq₆ j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2 ▸ (ha₅ j.1 j.2.1 j.2.2.1 j.2.2.2.1).sub j.2.2.2.2
  have hr₆'_neg {j : dec.Stage5Idx} (h : dec.isPlus5 j = false) : r₆' j = stage_new ⟨j, h⟩ := dite_eq_left h
  have hr₆'_pos {j : dec.Stage5Idx} (h : ¬ dec.isPlus5 j = false) : r₆' j = dec.stage6 j := dite_eq_right h
  have hplus_germ (j : dec.Stage5Idx) :
      SameBoundaryGerm (dec.stage6 j).surface.attachingBoundary.chart (dec.stage5OutletCircle j).chart := by
    have h := (ha₅ j.1 j.2.1 j.2.2.1 j.2.2.2.1).entry j.2.2.2.2
    rw [dec.eq₆ j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2] at h; exact h
  have htip5 (j : dec.Stage5Idx) : (dec.stage5OutletCircle j).support ⊆ dec.body5Support :=
    ((dec.r₅ j.1 j.2.1 j.2.2.1 j.2.2.2.1).tips j.2.2.2.2).trans
      ((dec.r₅ j.1 j.2.1 j.2.2.1 j.2.2.2.1).nostrict.trans
        (fun _ hx => Or.inr (mem_iUnion.mpr ⟨j.1, mem_iUnion.mpr ⟨j.2.1,
          mem_iUnion.mpr ⟨j.2.2.1, mem_iUnion.mpr ⟨j.2.2.2.1, hx⟩⟩⟩⟩)))
  have hKkeep_sub_W : K_keep ⊆ T6.W := by
    rintro x ((hb | hL) | hpos)
    · exact T6.base_sub (Or.inl (dec.body5Support_subset hb))
    · exact T6.base_sub (Or.inr (hLmin_sub hL))
    · rcases mem_iUnion.mp hpos with ⟨jP, hjP⟩
      exact T6.base_sub (Or.inl (dec.stage6_subset jP.1 hjP))
  have hst6_disj_body5 : ∀ j : dec.Stage5Idx, Disjoint (dec.stage6 j).interiorSupport dec.body5Support :=
    p1bStep3_stage6_disj_body5 dec T6.admissible
  have hst6_pw : Pairwise fun j₁ j₂ : dec.Stage5Idx =>
      Disjoint (dec.stage6 j₁).interiorSupport (dec.stage6 j₂).interiorSupport :=
    p1bStep3_stage6_pw dec T6.admissible
  let T' := dec.rebuildTower r₆'
  have hT'_adm : T'.Admissible := by
    refine dec.rebuildTower_admissible T6.admissible r₆' (fun j => ?_) (fun j => ?_) (fun j₁ j₂ hne => ?_)
    · by_cases h : dec.isPlus5 j = false
      · rw [hr₆'_neg h]; exact hSn_germ ⟨j, h⟩
      · rw [hr₆'_pos h]; exact hplus_germ j
    · by_cases h : dec.isPlus5 j = false
      · rw [hr₆'_neg h]; exact (hUpriv_disj_keep ⟨j, h⟩).mono (hSn_int_U ⟨j, h⟩) (subset_union_left.trans subset_union_left)
      · rw [hr₆'_pos h]; exact hst6_disj_body5 j
    · dsimp only
      by_cases h1 : dec.isPlus5 j₁ = false <;> by_cases h2 : dec.isPlus5 j₂ = false
      · rw [hr₆'_neg h1, hr₆'_neg h2]
        exact (hUpriv_pw (fun heq => hne (congrArg Subtype.val heq))).mono (hSn_int_U _) (hSn_int_U _)
      · rw [hr₆'_neg h1, hr₆'_pos h2]
        exact (hUpriv_disj_keep ⟨j₁, h1⟩).mono (hSn_int_U _)
          (((dec.stage6 j₂).nostrict.trans (subset_iUnion (fun jP : {j : dec.Stage5Idx // dec.isPlus5 j = true} =>
            (dec.stage6 jP.1).support) ⟨j₂, Bool.eq_true_of_not_eq_false h2⟩)).trans subset_union_right)
      · rw [hr₆'_pos h1, hr₆'_neg h2]
        exact ((hUpriv_disj_keep ⟨j₂, h2⟩).mono (hSn_int_U _)
          (((dec.stage6 j₁).nostrict.trans (subset_iUnion (fun jP : {j : dec.Stage5Idx // dec.isPlus5 j = true} =>
            (dec.stage6 jP.1).support) ⟨j₁, Bool.eq_true_of_not_eq_false h1⟩)).trans subset_union_right)).symm
      · rw [hr₆'_pos h1, hr₆'_pos h2]; exact hst6_pw hne
  -- Support identity: `T'.support ∪ L_min = K_keep ∪ ⋃ j : NegIdx, (stage_new j).interiorSupport`!
  have hKtot_eq : T'.support ∪ L_min = K_keep ∪ ⋃ j : NegIdx, (stage_new j).interiorSupport := by
    rw [dec.rebuildTower_support]
    ext x; constructor
    · rintro ((hb | hst) | hL)
      · exact Or.inl (Or.inl (Or.inl hb))
      · rcases mem_iUnion.mp hst with ⟨j, hj⟩
        by_cases h : dec.isPlus5 j = false
        · rw [hr₆'_neg h, (stage_new ⟨j, h⟩).support_eq_union, (hSn_germ ⟨j, h⟩).framedCircle_image_eq] at hj
          rcases hj with hint | hbdy
          · exact Or.inr (mem_iUnion.mpr ⟨⟨j, h⟩, hint⟩)
          · exact Or.inl (Or.inl (Or.inl (htip5 j hbdy)))
        · rw [hr₆'_pos h] at hj
          exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j, Bool.eq_true_of_not_eq_false h⟩, hj⟩))
      · exact Or.inl (Or.inl (Or.inr hL))
    · rintro (((hb | hL) | hpos) | hneg)
      · exact Or.inl (Or.inl hb)
      · exact Or.inr hL
      · rcases mem_iUnion.mp hpos with ⟨jP, hjP⟩
        refine Or.inl (Or.inr (mem_iUnion.mpr ⟨jP.1, ?_⟩))
        rw [hr₆'_pos (by rw [jP.2]; decide)]; exact hjP
      · rcases mem_iUnion.mp hneg with ⟨j, hj⟩
        refine Or.inl (Or.inr (mem_iUnion.mpr ⟨j.1, ?_⟩))
        rw [hr₆'_neg j.2]; exact (stage_new j).nostrict hj
  -- Steps 1 & 2: Patch-glue `T6.Φ` and `Φ_new j` into an opaque embedded chart `(W', Φ', chart')`!
  obtain ⟨W', Φ_glued, chart', hW'_open, hV'_open, hchart'_eq, hΦ_glued_cd, hΦ_glued_bij, hΦ_glued_inj,
      hKtot_sub_W', hΦ_glued_H5, ⟨W_body_s, hW_body_s_open, hKkeep_sub_Wbs, hΦ_glued_eq_body⟩, hΦ_glued_eq_j⟩ :=
    p1bStep3_graft_glue_chart T6 dec hKkeep_sub_W (subset_union_left.trans subset_union_left)
      (T'.compact_support.union hLmin_cpt)
      U_priv hUpriv_open hUpriv_disj_keep hUpriv_pw
      V_priv hVpriv_open hVpriv_disj_keep hVpriv_pw
      stage_new W_new Φ_new hWn_open hSn_sub_W hSn_int_U
      hΦn_cd hΦn_inj hΦn_bij hΦn_H5 hΦn_int_V hΦn_germ hSn_germ hKtot_eq
  -- Step 3: Separate `U_new j o ⊆ U_priv j` for `(-)`-side terminals!
  have hUnew_ex : ∀ j : NegIdx, ∃ U_new : (stage_new j).Outlet → Set complexTwoSpace,
      (∀ o, IsOpen (U_new o)) ∧
      (∀ o, D_st j o '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_new o) ∧
      (∀ o, U_new o ⊆ U_priv j) ∧
      (∀ o, Disjoint (U_new o) (stage_new j).support) ∧
      Pairwise (fun o₁ o₂ => Disjoint (U_new o₁) (U_new o₂)) := fun j =>
    p1bStep3_graft_neg_models (stage_new j) (U_priv j) (D_st j) (hUpriv_open j)
      (hDst_dif j) (hDst_germ j) (hDst_in_U j) (hDst_avoid j) (hDst_pw j)
  choose U_new hUnew_open hUnew_disk hUnew_sub_priv hUnew_avoid hUnew_pair using hUnew_ex
  -- Step 4: Assemble `D_o'`, `U_mod_all'`, and all fields of `T6' : P1BDirectRerootedSixLevel D H5.U k`!
  let oldTermOf {j : dec.Stage5Idx} (h : ¬ dec.isPlus5 j = false) (o : (r₆' j).Outlet) : PosTerm :=
    ⟨dec.terminalToSigma.symm ⟨j, outletCastEquiv' (hr₆'_pos h) o⟩, by
      dsimp only [SixLevelTowerDecomp.isPlusTerminal]; rw [Equiv.apply_symm_apply]
      exact Bool.eq_true_of_not_eq_false h⟩
  have holdTerm_germ {j : dec.Stage5Idx} (h : ¬ dec.isPlus5 j = false) (o : (r₆' j).Outlet) :
      SameBoundaryGerm (T6.tower.terminalBoundary (oldTermOf h o).1).chart ((r₆' j).outletCircle o).chart := by
    set o' := outletCastEquiv' (hr₆'_pos h) o
    rw [← outletCircle_outletCastEquiv' (hr₆'_pos h) o,
      show T6.tower.terminalBoundary (oldTermOf h o).1 =
        (dec.h₆ j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2 o').attachingBoundary from
        dec.terminalBoundary_symm j o']
    exact (ha₆ j).entry o'
  let sigOf := dec.rebuildTermEquiv r₆'
  let D_o' : T'.Terminal → ambientSelfMap := fun t' =>
    let s := sigOf t'
    if h : dec.isPlus5 s.1 = false then D_st ⟨s.1, h⟩ (outletCastEquiv' (hr₆'_neg h) s.2)
    else T6.D_o (oldTermOf h s.2).1
  let U_mod_all' : T'.Terminal → Set complexTwoSpace := fun t' =>
    let s := sigOf t'
    if h : dec.isPlus5 s.1 = false then U_new ⟨s.1, h⟩ (outletCastEquiv' (hr₆'_neg h) s.2)
    else U_mod' (oldTermOf h s.2)
  have hBase'_clear : Disjoint (Φ_glued '' T'.interiorSupport) (T6.collar.collarMap '' outerCollarClosedHalf) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hcol
    have hxtot : x ∈ T'.support ∪ L_min := Or.inl hx.1
    rw [hKtot_eq] at hxtot
    rcases hxtot with hxkeep | hxneg
    · rw [hΦ_glued_eq_body (hKkeep_sub_Wbs hxkeep)] at hcol
      have hx_in_T6int : x ∈ T6.tower.interiorSupport := by
        refine ⟨?_, by rw [← dec.rebuildTower_attachingBoundary r₆']; exact hx.2⟩
        rcases hxkeep with (hb | hL) | hpos
        · exact dec.body5Support_subset hb
        · -- `x ∈ L_min` cannot be in `T'.support` unless it is in `dec.body5Support` or `stage6`!
          -- Wait: `hx.1 : x ∈ T'.support`! Use `dec.rebuildTower_support` directly!
          have hx1 : x ∈ T'.support := hx.1
          rw [dec.rebuildTower_support] at hx1
          rcases hx1 with hb5 | hst
          · exact dec.body5Support_subset hb5
          · rcases mem_iUnion.mp hst with ⟨j, hj⟩
            by_cases h : dec.isPlus5 j = false
            · rw [hr₆'_neg h, (stage_new ⟨j, h⟩).support_eq_union, (hSn_germ ⟨j, h⟩).framedCircle_image_eq] at hj
              rcases hj with hint | hbdy
              · exact (Set.disjoint_left.mp (hUpriv_disj_keep ⟨j, h⟩) (hSn_int_U _ hint) (Or.inl (Or.inr hL))).elim
              · exact dec.body5Support_subset (htip5 j hbdy)
            · rw [hr₆'_pos h] at hj; exact dec.stage6_subset j hj
        · rcases mem_iUnion.mp hpos with ⟨jP, hjP⟩; exact dec.stage6_subset jP.1 hjP
      exact Set.disjoint_left.mp T6.base_clear ⟨x, hx_in_T6int, rfl⟩ hcol
    · rcases mem_iUnion.mp hxneg with ⟨j, hxj⟩
      rw [hΦ_glued_eq_j j ((stage_new j).nostrict hxj)] at hcol
      have hcol_rng : Φ_new j x ∈ range T6.collar.collarMap := by
        rcases hcol with ⟨p, -, hp⟩; exact ⟨p, hp⟩
      exact Set.disjoint_left.mp (hVpriv_disj_keep j) (hΦn_int_V j ⟨x, hxj, rfl⟩) (Or.inr hcol_rng)
  have hU'_avoid (t' : T'.Terminal) : Disjoint (U_mod_all' t') (T'.support ∪ L_min) := by
    rw [hKtot_eq]
    dsimp only [U_mod_all']; split_ifs with h
    · set j₀ : NegIdx := ⟨(sigOf t').1, h⟩
      set o₀ := outletCastEquiv' (hr₆'_neg h) (sigOf t').2
      refine Disjoint.union_right ((hUpriv_disj_keep j₀).mono_left (hUnew_sub_priv j₀ o₀))
        (disjoint_iUnion_right.mpr fun j => ?_)
      by_cases hj : j = j₀
      · subst hj; exact (hUnew_avoid j₀ o₀).mono_right (stage_new j₀).nostrict
      · exact (hUpriv_pw (Ne.symm hj)).mono (hUnew_sub_priv j₀ o₀) (hSn_int_U j)
    · refine Disjoint.union_right ?_ (disjoint_iUnion_right.mpr fun j =>
        (hUpriv_disj_Umod' j (oldTermOf h _)).symm.mono_right (hSn_int_U j))
      refine (T6.model_avoid _).mono (hUmod'_sub _) ?_
      rintro x ((hb | hL) | hpos)
      · exact Or.inl (dec.body5Support_subset hb)
      · exact Or.inr (hLmin_sub hL)
      · rcases mem_iUnion.mp hpos with ⟨jP, hjP⟩
        exact Or.inl (dec.stage6_subset jP.1 hjP)
  have hU'_pair : Pairwise fun t₁ t₂ : T'.Terminal => Disjoint (U_mod_all' t₁) (U_mod_all' t₂) := by
    intro t₁ t₂ hne
    have hsig_ne : sigOf t₁ ≠ sigOf t₂ := sigOf.injective.ne hne
    dsimp only [U_mod_all']
    generalize sigOf t₁ = s₁ at hsig_ne ⊢
    generalize sigOf t₂ = s₂ at hsig_ne ⊢
    rcases s₁ with ⟨j₁, o₁⟩; rcases s₂ with ⟨j₂, o₂⟩
    by_cases h1 : dec.isPlus5 j₁ = false <;> by_cases h2 : dec.isPlus5 j₂ = false
    · simp only [dite_eq_left h1, dite_eq_left h2]
      by_cases hj : j₁ = j₂
      · subst hj
        exact hUnew_pair ⟨j₁, h1⟩ (fun heq => hsig_ne (Sigma.ext rfl
          (heq_of_eq ((outletCastEquiv' (hr₆'_neg h1)).injective heq))))
      · exact (hUpriv_pw (fun heq => hj (congrArg Subtype.val heq))).mono (hUnew_sub_priv _ _) (hUnew_sub_priv _ _)
    · simp only [dite_eq_left h1, dite_eq_right h2]
      exact (hUpriv_disj_Umod' ⟨j₁, h1⟩ (oldTermOf h2 o₂)).mono_left (hUnew_sub_priv _ _)
    · simp only [dite_eq_right h1, dite_eq_left h2]
      exact ((hUpriv_disj_Umod' ⟨j₂, h2⟩ (oldTermOf h1 o₁)).mono_left (hUnew_sub_priv _ _)).symm
    · simp only [dite_eq_right h1, dite_eq_right h2]
      refine (T6.model_pair ?_).mono (hUmod'_sub _) (hUmod'_sub _)
      intro heq
      have hinv := dec.terminalToSigma.symm.injective heq
      have hj : j₁ = j₂ := congrArg Sigma.fst hinv; subst hj
      have ho := eq_of_heq (Sigma.mk.inj hinv).2
      exact hsig_ne (Sigma.ext rfl (heq_of_eq ((outletCastEquiv' (hr₆'_pos h1)).injective ho)))
  let T6' : P1BDirectRerootedSixLevel D H5.U k :=
    { tower := T', admissible := hT'_adm,
      levels := dec.rebuildTower_hasLevels r₆',
      uncapped_nonempty := dec.rebuildTower_uncappedNonempty r₆',
      W := W', Φ := Φ_glued, chart := chart', openW := hW'_open, openV := hV'_open,
      chart_eq := fun z => (congrArg Subtype.val (hchart'_eq z)).symm,
      smooth := hΦ_glued_cd,
      regular := hΦ_glued_bij,
      injective := hΦ_glued_inj,
      L := L_min, compactL := hLmin_cpt, base_sub := hKtot_sub_W',
      image_sub := hΦ_glued_H5,
      innerBoundary := T6.innerBoundary, collar := T6.collar, collar_sub_stage1 := T6.collar_sub_stage1,
      R := T6.R, R_pos := T6.R_pos, t₀ := t₀', t₀_lt := ht₀'_lt,
      product_eq := fun p hlo hhi => by
        rw [dec.rebuildTower_attachingBoundary r₆']
        have hp := hprod_min p hlo hhi
        exact ⟨hp.1, (hΦ_glued_eq_body (hKkeep_sub_Wbs (Or.inl (Or.inr hp.1)))).trans hp.2⟩,
      old_inner_far := T6.old_inner_far, base_clear := hBase'_clear,
      D_o := D_o', U_mod := U_mod_all',
      D_diffeo := fun t' => by
        dsimp only [D_o']
        by_cases h : dec.isPlus5 (sigOf t').1 = false
        · rw [dite_eq_left h]; exact hDst_dif _ _
        · rw [dite_eq_right h]; exact T6.D_diffeo _,
      D_germ := fun t' => by
        rw [dec.rebuildTerm_boundary r₆' t']; dsimp only [D_o', sigOf]
        by_cases h : dec.isPlus5 (dec.rebuildTermEquiv r₆' t').1 = false
        · rw [dite_eq_left h, ← outletCircle_outletCastEquiv' (hr₆'_neg h)]; exact hDst_germ _ _
        · rw [dite_eq_right h]; exact (T6.D_germ _).trans (holdTerm_germ h _),
      model_open := fun t' => by
        dsimp only [U_mod_all']
        by_cases h : dec.isPlus5 (sigOf t').1 = false
        · rw [dite_eq_left h]; exact hUnew_open _ _
        · rw [dite_eq_right h]; exact hUmod'_open _,
      model_disk := fun t' => by
        dsimp only [D_o', U_mod_all']
        by_cases h : dec.isPlus5 (sigOf t').1 = false
        · rw [dite_eq_left h, dite_eq_left h]; exact hUnew_disk _ _
        · rw [dite_eq_right h, dite_eq_right h]; exact hUmod'_disk _,
      model_avoid := hU'_avoid, model_pair := hU'_pair }
  have hT6'_base : T6'.baseCarrier ⊆
      T6.Φ '' K_keep ∪ (⋃ j : NegIdx, V_priv j) ∪ range T6.collar.collarMap := by
    rintro m (⟨x, hx, rfl⟩ | hcol)
    · rw [hKtot_eq] at hx
      rcases hx with hxkeep | hxneg
      · exact Or.inl (Or.inl ⟨x, hxkeep, (hΦ_glued_eq_body (hKkeep_sub_Wbs hxkeep)).symm⟩)
      · rcases mem_iUnion.mp hxneg with ⟨j, hxj⟩
        refine Or.inl (Or.inr (mem_iUnion.mpr ⟨j, ?_⟩))
        change Φ_glued x ∈ V_priv j
        rw [hΦ_glued_eq_j j ((stage_new j).nostrict hxj)]
        exact hΦn_int_V j ⟨x, hxj, rfl⟩
    · exact Or.inr hcol
  have hT6'_term : ∀ (t' : T'.Terminal),
      (∀ hpos : dec.isPlus5 (dec.rebuildTermEquiv r₆' t').1 = true,
        ∃ t : PosTerm,
          SameBoundaryGerm (T'.terminalBoundary t').chart (T6.tower.terminalBoundary t.1).chart ∧
          (T'.terminalBoundary t').support = (T6.tower.terminalBoundary t.1).support ∧
          Φ_glued =ᶠ[𝓝ˢ (T6.tower.terminalBoundary t.1).support] T6.Φ) ∧
      (∀ hneg : dec.isPlus5 (dec.rebuildTermEquiv r₆' t').1 = false,
        Φ_glued '' (T'.terminalBoundary t').support ⊆
          V_priv ⟨(dec.rebuildTermEquiv r₆' t').1, hneg⟩) := by
    intro t'
    let s := dec.rebuildTermEquiv r₆' t'
    constructor
    · intro hpos
      have hnot_f : ¬ dec.isPlus5 s.1 = false := by rw [hpos]; decide
      refine ⟨oldTermOf hnot_f s.2, ?_, ?_, ?_⟩
      · rw [dec.rebuildTerm_boundary r₆' t']; exact (holdTerm_germ hnot_f s.2).symm
      · rw [dec.rebuildTerm_boundary r₆' t']; exact (holdTerm_germ hnot_f s.2).framedCircle_image_eq.symm
      · refine Filter.eventually_of_mem (hW_body_s_open.mem_nhdsSet.mpr ?_) fun _ hy => hΦ_glued_eq_body hy
        have hsub_st : (T6.tower.terminalBoundary (oldTermOf hnot_f s.2).1).support ⊆ (dec.stage6 s.1).support := by
          rw [(holdTerm_germ hnot_f s.2).framedCircle_image_eq]
          have h1 : (r₆' s.1).outletCircle s.2 = (dec.stage6 s.1).outletCircle (outletCastEquiv' (hr₆'_pos hnot_f) s.2) :=
            (outletCircle_outletCastEquiv' (hr₆'_pos hnot_f) s.2).symm
          rw [h1]; exact ((dec.stage6 s.1).tips _).trans (dec.stage6 s.1).nostrict
        exact (hsub_st.trans ((subset_iUnion (fun jP : {j : dec.Stage5Idx // dec.isPlus5 j = true} =>
          (dec.stage6 jP.1).support) ⟨s.1, hpos⟩).trans subset_union_right)).trans hKkeep_sub_Wbs
    · intro hneg
      rintro _ ⟨x, hx, rfl⟩
      rw [dec.rebuildTerm_boundary r₆' t'] at hx
      have h1 : (r₆' s.1).outletCircle s.2 = (stage_new ⟨s.1, hneg⟩).outletCircle (outletCastEquiv' (hr₆'_neg hneg) s.2) :=
        (outletCircle_outletCastEquiv' (hr₆'_neg hneg) s.2).symm
      rw [h1] at hx
      have hxint : x ∈ (stage_new ⟨s.1, hneg⟩).interiorSupport := (stage_new ⟨s.1, hneg⟩).tips _ hx
      rw [hΦ_glued_eq_j ⟨s.1, hneg⟩ ((stage_new _).nostrict hxint)]
      exact hΦn_int_V _ ⟨x, hxint, rfl⟩
  refine ⟨T6', rfl, rfl, rfl, rfl, rfl,
    fun _ hx => hΦ_glued_eq_body (hKkeep_sub_Wbs hx),
    fun x hx => Filter.eventually_of_mem (hW_body_s_open.mem_nhds (hKkeep_sub_Wbs hx))
      fun _ hy => hΦ_glued_eq_body hy,
    fun j _ hx => hΦ_glued_eq_j j hx, hT6'_base, hT6'_term⟩

end Stage6ChartGraft

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_replace_minus_stage6_with_charts
