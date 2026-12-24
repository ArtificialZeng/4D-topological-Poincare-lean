import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_Sub2Reduction4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2A_SixBody_01_Close4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2B Helper — Module 1: Stage-6 `swarmNormalGauge` Update
(`OAI_SwarmP1BDirect_Step2B_BdyTwist_01_GaugeAndTwist4D`)

Standalone, zero-warning `.direct` helper module (< 850 lines) for Pillar B Step 2B:
1. **`p1bStep2B_surfaceGauge_update_rerootedSixLevelRim`** (Target Theorem 1):
   Given `R : P1BDirectRerootedSixLevelRim D H5 k` and an arbitrary integer twist vector
   `m : R.extra.T6.tower.Terminal → ℤ`, constructs a localized Stage-6 `swarmNormalGauge`
   re-charting `R_tw : P1BDirectRerootedSixLevelRim D H5 k` (with `T6_tw := R_tw.extra.T6`) and
   `TW : P1BStep2TwistedSixLevel D H5 R m6` preserving `tower`, `baseCarrier`, `L`, `collar`,
   `D_o`, `U_mod`, `AllUncappedNonempty`, all 4 `D.Q.dual` clearances, `T6_dual_L_clear`,
   `T6_dual_stage1_slice`, and all `Rim` fields.
2. **`p1bStep2B_sub2_stage6GaugeTwist`**: directly discharges `P1BDirectV2Step2B_Sub2_Stage6GaugeTwist`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

/-! ## Section 1 — Generic Tower-Extension Support & Disjointness Lemmas -/

section TowerExtendSupport

/-- Union of all non-terminal stage supports inside a tower `B`. -/
def p1bStep2B_nonTermSupport : Tower → Set complexTwoSpace
  | .terminal _ => ∅
  | .attach r h => r.support ∪ ⋃ o : r.Outlet, p1bStep2B_nonTermSupport (h o)

lemma p1bStep2B_nonTermSupport_isCompact : ∀ B : Tower, IsCompact (p1bStep2B_nonTermSupport B)
  | .terminal _ => isCompact_empty
  | .attach r h => r.compact_support.union (isCompact_iUnion fun o => p1bStep2B_nonTermSupport_isCompact (h o))

lemma p1bStep2B_extend_support_eq (B : Tower) (ch : B.Terminal → Tower) :
    (B.extend ch).support = p1bStep2B_nonTermSupport B ∪ ⋃ s : B.Terminal, (ch s).support := by
  induction B with
  | terminal g =>
    change (ch ()).support = ∅ ∪ ⋃ s : Unit, (ch s).support
    ext x
    simp only [mem_union, mem_empty_iff_false, false_or, mem_iUnion]
    exact ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩
  | attach r h ih =>
    change r.support ∪ (⋃ o : r.Outlet, ((h o).extend (fun t => ch ⟨o, t⟩)).support) =
      (r.support ∪ ⋃ o : r.Outlet, p1bStep2B_nonTermSupport (h o)) ∪
        ⋃ s : Σ o : r.Outlet, (h o).Terminal, (ch s).support
    ext x
    simp only [mem_union, mem_iUnion, ih, Sigma.exists, exists_or]
    tauto

lemma p1bStep2B_extend_child_int_sub (B : Tower) (ch : B.Terminal → Tower)
    (hAdm : (B.extend ch).Admissible) (s : B.Terminal) :
    (ch s).interiorSupport ⊆ (B.extend ch).interiorSupport := by
  induction B with
  | terminal g => exact Subset.rfl
  | attach r h ih =>
    rcases s with ⟨o, t⟩
    rcases hAdm with ⟨hAdm_c, _, hDisj_c, _⟩
    have hsub : (ch ⟨o, t⟩).interiorSupport ⊆ ((h o).extend (fun u => ch ⟨o, u⟩)).interiorSupport :=
      ih o (fun u => ch ⟨o, u⟩) (hAdm_c o) t
    intro x hx
    have hx_o := hsub hx
    refine ⟨Tower.child_subset (fun o' => (h o').extend (fun u => ch ⟨o', u⟩)) o
        (((h o).extend (fun u => ch ⟨o, u⟩)).nostrict hx_o), fun hxb => ?_⟩
    exact disjoint_left.mp (hDisj_c o) hx_o (r.inlet_subset hxb)

lemma p1bStep2B_extend_disj_nonTerm (B : Tower) (ch : B.Terminal → Tower)
    (hAdm : (B.extend ch).Admissible) (s : B.Terminal) :
    Disjoint (p1bStep2B_nonTermSupport B) (ch s).interiorSupport := by
  induction B with
  | terminal g => exact disjoint_bot_left
  | attach r h ih =>
    rcases s with ⟨o, t⟩
    rcases hAdm with ⟨hAdm_c, hBdy_c, hDisj_c, hPw_c⟩
    have hsub_o : (ch ⟨o, t⟩).interiorSupport ⊆ ((h o).extend (fun u => ch ⟨o, u⟩)).interiorSupport :=
      p1bStep2B_extend_child_int_sub (h o) (fun u => ch ⟨o, u⟩) (hAdm_c o) t
    refine Disjoint.union_left ((hDisj_c o).symm.mono_right hsub_o) ?_
    refine disjoint_iUnion_left.mpr fun o' => ?_
    by_cases he : o' = o
    · subst he; exact ih o' (fun u => ch ⟨o', u⟩) (hAdm_c o') t
    · rw [Set.disjoint_left]
      intro x hx' hx_int
      have hx_supp : x ∈ ((h o').extend (fun u => ch ⟨o', u⟩)).support := by
        rw [p1bStep2B_extend_support_eq]; exact Or.inl hx'
      by_cases hxb : x ∈ ((h o').extend (fun u => ch ⟨o', u⟩)).attachingBoundary.support
      · have hr : x ∈ r.support := by
          rw [(hBdy_c o').framedCircle_image_eq] at hxb
          exact ((r.tips o').trans r.nostrict) hxb
        exact disjoint_left.mp (hDisj_c o) (hsub_o hx_int) hr
      · exact disjoint_left.mp (hPw_c he) ⟨hx_supp, hxb⟩ (hsub_o hx_int)

lemma p1bStep2B_extend_disj_other (B : Tower) (ch : B.Terminal → Tower)
    (hAdm : (B.extend ch).Admissible) {s' s : B.Terminal} (hne : s' ≠ s) :
    Disjoint (ch s').support (ch s).interiorSupport := by
  induction B with
  | terminal g => cases s'; cases s; exact (hne rfl).elim
  | attach r h ih =>
    rcases s' with ⟨o', t'⟩; rcases s with ⟨o, t⟩
    rcases hAdm with ⟨hAdm_c, hBdy_c, hDisj_c, hPw_c⟩
    by_cases he : o' = o
    · subst he
      exact ih o' (fun u => ch ⟨o', u⟩) (hAdm_c o') (fun ht => hne (by rw [ht]))
    · have hsub_o : (ch ⟨o, t⟩).interiorSupport ⊆ ((h o).extend (fun u => ch ⟨o, u⟩)).interiorSupport :=
        p1bStep2B_extend_child_int_sub (h o) (fun u => ch ⟨o, u⟩) (hAdm_c o) t
      rw [Set.disjoint_left]
      intro x hx' hx_int
      have hx_supp : x ∈ ((h o').extend (fun u => ch ⟨o', u⟩)).support := by
        rw [p1bStep2B_extend_support_eq]; exact Or.inr (mem_iUnion.mpr ⟨t', hx'⟩)
      by_cases hxb : x ∈ ((h o').extend (fun u => ch ⟨o', u⟩)).attachingBoundary.support
      · have hr : x ∈ r.support := by
          rw [(hBdy_c o').framedCircle_image_eq] at hxb
          exact ((r.tips o').trans r.nostrict) hxb
        exact disjoint_left.mp (hDisj_c o) (hsub_o hx_int) hr
      · exact disjoint_left.mp (hPw_c he) ⟨hx_supp, hxb⟩ (hsub_o hx_int)

lemma p1bStep2B_stage6_leaf_support_eq (st : TowerStage .partiallyCapped) :
    (Tower.attach st (fun o => Tower.terminal (st.outletCircle o))).support = st.support := by
  change st.support ∪ ⋃ o : st.Outlet, (st.outletCircle o).support = st.support
  rw [union_eq_left]
  exact iUnion_subset fun o => (st.tips o).trans st.nostrict

lemma p1bStep2B_stage6_leaf_interiorSupport_eq (st : TowerStage .partiallyCapped) :
    (Tower.attach st (fun o => Tower.terminal (st.outletCircle o))).interiorSupport = st.interiorSupport := by
  rw [Tower.interiorSupport, p1bStep2B_stage6_leaf_support_eq, st.interiorSupport_eq]; rfl

lemma p1bStep2B_stage6_sub_child_of_attach {B : Tower}
    (hB_lv : B.HasLevels (List.replicate 5 .uncapped))
    (S : B.Terminal → TowerStage .partiallyCapped)
    {r₁ : TowerStage .uncapped} {h₁ : r₁.Outlet → Tower}
    (hEq : B.extend (fun s => Tower.attach (S s) (fun o => Tower.terminal ((S s).outletCircle o))) =
      Tower.attach r₁ h₁)
    (s : B.Terminal) :
    ∃ i : r₁.Outlet, (S s).support ⊆ (h₁ i).support := by
  cases B with
  | terminal g => simp [Tower.HasLevels] at hB_lv
  | attach rB hB =>
    rcases s with ⟨o, t⟩
    change Tower.attach rB (fun o' => (hB o').extend (fun u =>
      Tower.attach (S ⟨o', u⟩) (fun o'' => Tower.terminal ((S ⟨o', u⟩).outletCircle o'')))) =
      Tower.attach r₁ h₁ at hEq
    cases hEq
    refine ⟨o, ?_⟩
    rw [p1bStep2B_extend_support_eq]
    refine (subset_iUnion (fun u => (Tower.attach (S ⟨o, u⟩)
      (fun o'' => Tower.terminal ((S ⟨o, u⟩).outletCircle o''))).support) t).trans subset_union_right |>
      fun h => by rwa [p1bStep2B_stage6_leaf_support_eq] at h

end TowerExtendSupport

/-! ## Section 2 — Precomposing `P1BDirectRerootedSixLevelRim` by Open Diffeomorphisms -/

section PrecompSixLevel

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

/-- Transport `P1BDirectRerootedSixLevel` by an open diffeomorphism `Ψ : W_tw ≃ V_tw` (`V_tw ⊆ T.W`)
fixing `T.tower.support ∪ T.L` pointwise. All structural fields (`tower`, `L`, `collar`, `D_o`,
`U_mod`, `AllUncappedNonempty`) are definitionally preserved! -/
def p1bStep2B_precomp_rerootedSixLevel
    {D : P1BDirectPreparedData ε P OG} {U : OG.κ → Set M} {k : OG.κ}
    (T : P1BDirectRerootedSixLevel D U k)
    (hInv : ∃ Ξ : M → complexTwoSpace,
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Ξ (T.Φ '' T.W) ∧
      ∀ y : T.Φ '' T.W, Ξ y.1 = (T.chart y).1)
    {W_tw V_tw : Set complexTwoSpace} {Ψ Ψ_inv : complexTwoSpace → complexTwoSpace}
    (hWtw_o : IsOpen W_tw) (hVtw_o : IsOpen V_tw) (hVtw_sub : V_tw ⊆ T.W)
    (hBase_sub : T.tower.support ∪ T.L ⊆ W_tw)
    (hΨ_maps : MapsTo Ψ W_tw V_tw) (hΨinv_maps : MapsTo Ψ_inv V_tw W_tw)
    (hLeft : LeftInvOn Ψ_inv Ψ W_tw) (hRight : RightInvOn Ψ_inv Ψ V_tw)
    (hΨ_cd : ContDiffOn ℝ ∞ Ψ W_tw) (hΨinv_cd : ContDiffOn ℝ ∞ Ψ_inv V_tw)
    (hΨ_bij : ∀ z ∈ W_tw, Function.Bijective (fderiv ℝ Ψ z))
    (hΨ_fix : ∀ z ∈ T.tower.support ∪ T.L, Ψ z = z) :
    P1BDirectRerootedSixLevel D U k := by
  classical
  have hΨ_img : Ψ '' W_tw = V_tw := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact hΨ_maps hx
    · intro hy; exact ⟨Ψ_inv y, hΨinv_maps hy, hRight hy⟩
  have hV_eq : (T.Φ ∘ Ψ) '' W_tw = T.Φ '' V_tw := by rw [image_comp, hΨ_img]
  have hV_open : IsOpen ((T.Φ ∘ Ψ) '' W_tw) := by
    rw [hV_eq]
    let V_sub : Set (T.Φ '' T.W) := T.chart ⁻¹' ((Subtype.val : T.W → complexTwoSpace) ⁻¹' V_tw)
    have hVsub_open : IsOpen V_sub :=
      (hVtw_o.preimage continuous_subtype_val).preimage T.chart.continuous
    have hEq_sub : Subtype.val '' V_sub = T.Φ '' V_tw := by
      ext y; constructor
      · rintro ⟨⟨y, hyV⟩, hyS, rfl⟩
        refine ⟨(T.chart ⟨y, hyV⟩).1, hyS, ?_⟩
        rw [T.chart_eq (T.chart ⟨y, hyV⟩), Homeomorph.symm_apply_apply]
      · rintro ⟨z, hzV, rfl⟩
        have hzTW : z ∈ T.W := hVtw_sub hzV
        refine ⟨⟨T.Φ z, ⟨z, hzTW, rfl⟩⟩, ?_, rfl⟩
        change (T.chart ⟨T.Φ z, ⟨z, hzTW, rfl⟩⟩).1 ∈ V_tw
        have heq : (⟨T.Φ z, ⟨z, hzTW, rfl⟩⟩ : T.Φ '' T.W) = T.chart.symm ⟨z, hzTW⟩ :=
          Subtype.ext (T.chart_eq ⟨z, hzTW⟩)
        rw [heq, Homeomorph.apply_symm_apply]
        exact hzV
    rw [← hEq_sub]
    exact T.openV.isOpenMap_subtype_val V_sub hVsub_open
  have hInj : InjOn (T.Φ ∘ Ψ) W_tw := by
    intro x hx y hy hxy
    have hΨxy : Ψ x = Ψ y := T.injective (hVtw_sub (hΨ_maps hx)) (hVtw_sub (hΨ_maps hy)) hxy
    have := congrArg Ψ_inv hΨxy
    rwa [hLeft hx, hLeft hy] at this
  have hSmooth : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ (T.Φ ∘ Ψ) W_tw :=
    (T.smooth.mono hVtw_sub).comp (contMDiffOn_iff_contDiffOn.mpr hΨ_cd) hΨ_maps
  have hReg : ∀ z ∈ W_tw, Function.Bijective (fderiv ℝ (chartAt Euc4 ((T.Φ ∘ Ψ) z) ∘ (T.Φ ∘ Ψ)) z) := by
    intro z hz
    have hΨz : Ψ z ∈ T.W := hVtw_sub (hΨ_maps hz)
    have h1 : ContDiffAt ℝ ∞ (chartAt Euc4 (T.Φ (Ψ z)) ∘ T.Φ) (Ψ z) :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_chart.contMDiffAt
          ((chartAt Euc4 (T.Φ (Ψ z))).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (Ψ z)
          (T.smooth.contMDiffAt (T.openW.mem_nhds hΨz)))
    have h2 : ContDiffAt ℝ ∞ Ψ z := hΨ_cd.contDiffAt (hWtw_o.mem_nhds hz)
    have hchain := (h1.differentiableAt (by simp)).hasFDerivAt.comp z (h2.differentiableAt (by simp)).hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (T.Φ (Ψ z)) ∘ T.Φ) ∘ Ψ) z)
    rw [hchain.fderiv]
    exact (T.regular (Ψ z) hΨz).comp (hΨ_bij z hz)
  let Ξ₀ := hInv.choose
  have hΞ₀_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Ξ₀ (T.Φ '' T.W) := hInv.choose_spec.1
  have hΞ₀_eq : ∀ y : T.Φ '' T.W, Ξ₀ y.1 = (T.chart y).1 := hInv.choose_spec.2
  have hΞ₀_apply (z : complexTwoSpace) (hzTW : z ∈ T.W) : Ξ₀ (T.Φ z) = z := by
    have h1 := hΞ₀_eq ⟨T.Φ z, ⟨z, hzTW, rfl⟩⟩
    have h2 : (⟨T.Φ z, ⟨z, hzTW, rfl⟩⟩ : T.Φ '' T.W) = T.chart.symm ⟨z, hzTW⟩ :=
      Subtype.ext (T.chart_eq ⟨z, hzTW⟩)
    rw [h2, Homeomorph.apply_symm_apply] at h1
    rw [← T.chart_eq ⟨z, hzTW⟩] at h1
    exact h1
  have hΞ₀_maps : MapsTo Ξ₀ ((T.Φ ∘ Ψ) '' W_tw) V_tw := by
    rw [hV_eq]; rintro _ ⟨z, hzV, rfl⟩; rw [hΞ₀_apply z (hVtw_sub hzV)]; exact hzV
  let φ_tw : ((T.Φ ∘ Ψ) '' W_tw) ≃ₜ W_tw :=
    { toFun := fun y => ⟨Ψ_inv (Ξ₀ y.1), hΨinv_maps (hΞ₀_maps y.2)⟩
      invFun := fun z => ⟨(T.Φ ∘ Ψ) z.1, ⟨z.1, z.2, rfl⟩⟩
      left_inv := fun ⟨y, hy⟩ => by
        rcases hy with ⟨z, hzW, rfl⟩
        apply Subtype.ext
        have hΨz : Ψ z ∈ V_tw := hΨ_maps hzW
        change T.Φ (Ψ (Ψ_inv (Ξ₀ (T.Φ (Ψ z))))) = T.Φ (Ψ z)
        rw [hΞ₀_apply (Ψ z) (hVtw_sub hΨz), hRight hΨz]
      right_inv := fun ⟨z, hzW⟩ => by
        apply Subtype.ext
        have hΨz : Ψ z ∈ V_tw := hΨ_maps hzW
        change Ψ_inv (Ξ₀ (T.Φ (Ψ z))) = z
        rw [hΞ₀_apply (Ψ z) (hVtw_sub hΨz), hLeft hzW]
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hsub : (T.Φ ∘ Ψ) '' W_tw ⊆ T.Φ '' T.W := by rw [hV_eq]; exact image_mono hVtw_sub
        exact (hΨinv_cd.continuousOn.comp (hΞ₀_cd.continuousOn.mono hsub) hΞ₀_maps).comp_continuous
          continuous_subtype_val (fun y => y.2)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact hSmooth.continuousOn.comp_continuous continuous_subtype_val (fun z => z.2) }
  exact {
    tower := T.tower
    admissible := T.admissible
    levels := T.levels
    uncapped_nonempty := T.uncapped_nonempty
    W := W_tw
    Φ := T.Φ ∘ Ψ
    chart := φ_tw
    openW := hWtw_o
    openV := hV_open
    chart_eq := fun _ => rfl
    smooth := hSmooth
    regular := hReg
    injective := hInj
    L := T.L
    compactL := T.compactL
    base_sub := hBase_sub
    image_sub := by rw [hV_eq]; exact (image_mono hVtw_sub).trans T.image_sub
    innerBoundary := T.innerBoundary
    collar := T.collar
    collar_sub_stage1 := T.collar_sub_stage1
    R := T.R
    R_pos := T.R_pos
    t₀ := T.t₀
    t₀_lt := T.t₀_lt
    product_eq := fun p hlo hhi => by
      obtain ⟨hzL, hEq⟩ := T.product_eq p hlo hhi
      exact ⟨hzL, by change T.Φ (Ψ _) = _; rw [hΨ_fix _ (Or.inr hzL), hEq]⟩
    old_inner_far := T.old_inner_far
    base_clear := by
      have hEq : (T.Φ ∘ Ψ) '' T.tower.interiorSupport = T.Φ '' T.tower.interiorSupport :=
        image_congr fun z hz => by change T.Φ (Ψ z) = T.Φ z; rw [hΨ_fix z (Or.inl (T.tower.nostrict hz))]
      rw [hEq]; exact T.base_clear
    D_o := T.D_o
    U_mod := T.U_mod
    D_diffeo := T.D_diffeo
    D_germ := T.D_germ
    model_open := T.model_open
    model_disk := T.model_disk
    model_avoid := T.model_avoid
    model_pair := T.model_pair
  }

/-- Transport a full `P1BDirectRerootedSixLevelRim D H5 k` by an open diffeomorphism `Ψ : W_tw ≃ V_tw`
(`V_tw ⊆ T6.W`) fixing `T6.tower.support ∪ T6.L` pointwise. Preserves `tower`, `baseCarrier`, `L`,
`collar`, `D_o`, `U_mod`, `AllUncappedNonempty`, `invSmooth`, all 4 `D.Q.dual` clearances,
`stage1_patch_core_iff`, and all `Rim` fields! -/
def p1bStep2B_precomp_rerootedSixLevelRim
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D} {k : OG.κ}
    (R : P1BDirectRerootedSixLevelRim D H5 k)
    {W_tw V_tw : Set complexTwoSpace} {Ψ Ψ_inv : complexTwoSpace → complexTwoSpace}
    (hWtw_o : IsOpen W_tw) (hVtw_o : IsOpen V_tw) (hVtw_sub : V_tw ⊆ R.extra.T6.W)
    (hBase_sub : R.extra.T6.tower.support ∪ R.extra.T6.L ⊆ W_tw)
    (hΨ_maps : MapsTo Ψ W_tw V_tw) (hΨinv_maps : MapsTo Ψ_inv V_tw W_tw)
    (hLeft : LeftInvOn Ψ_inv Ψ W_tw) (hRight : RightInvOn Ψ_inv Ψ V_tw)
    (hΨ_cd : ContDiffOn ℝ ∞ Ψ W_tw) (hΨinv_cd : ContDiffOn ℝ ∞ Ψ_inv V_tw)
    (hΨ_bij : ∀ z ∈ W_tw, Function.Bijective (fderiv ℝ Ψ z))
    (hΨ_fix : ∀ z ∈ R.extra.T6.tower.support ∪ R.extra.T6.L, Ψ z = z) :
    P1BDirectRerootedSixLevelRim D H5 k := by
  classical
  let E := R.extra
  let T := E.T6
  let T_tw := p1bStep2B_precomp_rerootedSixLevel T E.invSmooth hWtw_o hVtw_o hVtw_sub hBase_sub
    hΨ_maps hΨinv_maps hLeft hRight hΨ_cd hΨinv_cd hΨ_bij hΨ_fix
  have hΨ_img : Ψ '' W_tw = V_tw := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact hΨ_maps hx
    · intro hy; exact ⟨Ψ_inv y, hΨinv_maps hy, hRight hy⟩
  have hV_eq : T_tw.Φ '' T_tw.W = T.Φ '' V_tw := by
    change (T.Φ ∘ Ψ) '' W_tw = T.Φ '' V_tw; rw [image_comp, hΨ_img]
  have hImg_eq (S : Set complexTwoSpace) (hS : S ⊆ T.tower.support ∪ T.L) : T_tw.Φ '' S = T.Φ '' S :=
    image_congr fun z hz => by change T.Φ (Ψ z) = T.Φ z; rw [hΨ_fix z (hS hz)]
  have hBaseCarrier_eq : T_tw.baseCarrier = T.baseCarrier := by
    unfold P1BDirectRerootedSixLevel.baseCarrier
    change T_tw.Φ '' (T.tower.support ∪ T.L) ∪ range T.collar.collarMap =
      T.Φ '' (T.tower.support ∪ T.L) ∪ range T.collar.collarMap
    rw [hImg_eq _ Subset.rfl]
  have hInvSmooth : ∃ Ξ : M → complexTwoSpace,
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Ξ (T_tw.Φ '' T_tw.W) ∧
      ∀ y : T_tw.Φ '' T_tw.W, Ξ y.1 = (T_tw.chart y).1 := by
    let Ξ₀ := E.invSmooth.choose
    have hΞ₀_cd := E.invSmooth.choose_spec.1
    have hΞ₀_eq := E.invSmooth.choose_spec.2
    have hΞ₀_apply (z : complexTwoSpace) (hzTW : z ∈ T.W) : Ξ₀ (T.Φ z) = z := by
      have h1 := hΞ₀_eq ⟨T.Φ z, ⟨z, hzTW, rfl⟩⟩
      have h2 : (⟨T.Φ z, ⟨z, hzTW, rfl⟩⟩ : T.Φ '' T.W) = T.chart.symm ⟨z, hzTW⟩ :=
        Subtype.ext (T.chart_eq ⟨z, hzTW⟩)
      rw [h2, Homeomorph.apply_symm_apply] at h1
      rw [← T.chart_eq ⟨z, hzTW⟩] at h1
      exact h1
    have hsub : T_tw.Φ '' T_tw.W ⊆ T.Φ '' T.W := by rw [hV_eq]; exact image_mono hVtw_sub
    have hΞ₀_maps : MapsTo Ξ₀ (T_tw.Φ '' T_tw.W) V_tw := by
      rw [hV_eq]; rintro _ ⟨z, hzV, rfl⟩; rw [hΞ₀_apply z (hVtw_sub hzV)]; exact hzV
    exact ⟨Ψ_inv ∘ Ξ₀, (contMDiffOn_iff_contDiffOn.mpr hΨinv_cd).comp (hΞ₀_cd.mono hsub) hΞ₀_maps,
      fun _ => rfl⟩
  let E_tw : P1BDirectRerootedSixLevelExtra D H5 k :=
    { T6 := T_tw
      invSmooth := hInvSmooth
      B_tower := E.B_tower
      B_adm := E.B_adm
      B_levels := E.B_levels
      B_nonempty := E.B_nonempty
      stage6 := E.stage6
      tower_eq := E.tower_eq
      hL_disj_stage6 := E.hL_disj_stage6
      dual_foreign_clear := fun l hne => by rw [hBaseCarrier_eq]; exact E.dual_foreign_clear l hne
      dual_collar_clear := E.dual_collar_clear
      dual_outside_patch_clear := by
        change Disjoint _ (T_tw.Φ '' (T.tower.support ∪ T.L))
        rw [hImg_eq _ Subset.rfl]; exact E.dual_outside_patch_clear
      dual_higher_clear := fun r₁ h₁ hEq i => by
        have hsub : (h₁ i).support ⊆ T.tower.support ∪ T.L :=
          ((Tower.child_subset h₁ i).trans (hEq ▸ Subset.rfl)).trans subset_union_left
        rw [hImg_eq _ hsub]; exact E.dual_higher_clear r₁ h₁ hEq i
      δ_push := E.δ_push
      hδ_push_pos := E.hδ_push_pos
      hδ_push_lt := E.hδ_push_lt
      hδ_push_punc := E.hδ_push_punc
      hδ_push_patch := E.hδ_push_patch
      collar_L_sub_pushBox := by
        change range T.collar.collarMap ∪ T_tw.Φ '' T.L ⊆ _
        rw [hImg_eq _ subset_union_right]; exact E.collar_L_sub_pushBox
      stage6_int_disj_annulus := fun s => by
        have hsub : (E.stage6 s).interiorSupport ⊆ T.tower.support ∪ T.L := by
          refine (E.stage6 s).nostrict.trans (Subset.trans ?_ subset_union_left)
          rw [E.tower_eq, p1bStep2B_extend_support_eq]
          refine (subset_iUnion (fun s' => (Tower.attach (E.stage6 s')
            (fun o => Tower.terminal ((E.stage6 s').outletCircle o))).support) s).trans subset_union_right |>
            fun h => by rwa [p1bStep2B_stage6_leaf_support_eq] at h
        rw [hImg_eq _ hsub]; exact E.stage6_int_disj_annulus s
      stage1_patch_core_iff := fun r₁ h₁ hEq w v hw hv => by
        have hsub : r₁.surface.image ⊆ T.tower.support ∪ T.L := by
          refine (r₁.body.trans ((Tower.stage h₁).trans (hEq ▸ Subset.rfl))).trans subset_union_left
        rw [hImg_eq _ hsub]; exact E.stage1_patch_core_iff r₁ h₁ hEq w v hw hv }
  exact {
    extra := E_tw
    t_rim := R.t_rim
    ht_rim_pos := R.ht_rim_pos
    ht_rim_lt := R.ht_rim_lt
    collar_L_disj_higher := fun r₁ h₁ hEq i => by
      have hsub : (h₁ i).support ⊆ T.tower.support ∪ T.L :=
        ((Tower.child_subset h₁ i).trans (hEq ▸ Subset.rfl)).trans subset_union_left
      change Disjoint (range T.collar.collarMap ∪ T_tw.Φ '' T.L) (T_tw.Φ '' (h₁ i).support)
      rw [hImg_eq _ subset_union_right, hImg_eq _ hsub]
      exact R.collar_L_disj_higher r₁ h₁ hEq i
    stage1_sites_in_rim := R.stage1_sites_in_rim
    stage1_collar_L_iff := fun r₁ h₁ hEq x hx => by
      have hx_supp : r₁.surface.parametrization x ∈ T.tower.support ∪ T.L :=
        Or.inl (hEq ▸ Or.inl (r₁.body ⟨x, hx, rfl⟩))
      change T.Φ (Ψ (r₁.surface.parametrization x)) ∈ range T.collar.collarMap ∪ T_tw.Φ '' T.L ↔ _
      rw [hΨ_fix _ hx_supp, hImg_eq _ subset_union_right]
      exact R.stage1_collar_L_iff r₁ h₁ hEq x hx
  }

end PrecompSixLevel

/-! ## Section 3 — Target Theorem 1: Stage-6 `swarmNormalGauge` Update on `P1BDirectRerootedSixLevelRim` -/

section SurfaceGaugeUpdate

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

set_option maxHeartbeats 1600000 in
/-- **Stage-6 `swarmNormalGauge` Update (Site-Indexed Form)**:
Given `R : P1BDirectRerootedSixLevelRim D H5 k` and any Stage-6 integer twist vector
`m : R.extra.B_tower.Terminal → ScaledDisk → ℤ`, constructs a full twisted
`R_tw : P1BDirectRerootedSixLevelRim D H5 k` together with `TW : P1BStep2TwistedSixLevel D H5 R m`
such that `TW.T6_tw = R_tw.extra.T6`, preserving `tower`, `baseCarrier`, `L`, `collar`, `D_o`,
`U_mod`, `AllUncappedNonempty`, all 4 `D.Q.dual` clearances, `T6_dual_L_clear`, and
`T6_dual_stage1_slice`! -/
theorem p1bStep2B_surfaceGauge_update_rerootedSixLevelRim_bySite
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {k : OG.κ} (R : P1BDirectRerootedSixLevelRim D H5 k)
    (m : R.extra.B_tower.Terminal → ScaledDisk → ℤ) :
    ∃ (R_tw : P1BDirectRerootedSixLevelRim D H5 k)
      (TW : P1BStep2TwistedSixLevel D H5 R m),
      TW.T6_tw = R_tw.extra.T6 ∧
      R_tw.extra.T6.tower = R.extra.T6.tower ∧
      R_tw.extra.T6.baseCarrier = R.extra.T6.baseCarrier ∧
      R_tw.extra.T6.L = R.extra.T6.L ∧
      R_tw.extra.T6.collar.collarMap = R.extra.T6.collar.collarMap ∧
      AllUncappedNonempty R_tw.extra.T6.tower ∧
      Disjoint (range (D.Q.dual k).framing) (R_tw.extra.T6.Φ '' R_tw.extra.T6.L) ∧
      (∀ (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower),
        R_tw.extra.T6.tower = Tower.attach r₁ h₁ →
        range (D.Q.dual k).framing ∩ (R_tw.extra.T6.Φ '' r₁.surface.image) =
          (fun v : ClosedD2 => (D.Q.dual k).framing (D.Q.hitSphere k, v)) '' univ) := by
  classical
  let E := R.extra
  let T := E.T6
  let ch : E.B_tower.Terminal → Tower := fun s =>
    Tower.attach (E.stage6 s) (fun o => Tower.terminal ((E.stage6 s).outletCircle o))
  have hAdm_ext : (E.B_tower.extend ch).Admissible := by rw [← E.tower_eq]; exact T.admissible
  have hSupp_eq : T.tower.support =
      p1bStep2B_nonTermSupport E.B_tower ∪ ⋃ s : E.B_tower.Terminal, (E.stage6 s).support := by
    rw [E.tower_eq, p1bStep2B_extend_support_eq]
    congr 1; ext x; simp [p1bStep2B_stage6_leaf_support_eq]
  have hSt_sub (s : E.B_tower.Terminal) : (E.stage6 s).support ⊆ T.tower.support := by
    rw [hSupp_eq]; exact (subset_iUnion (fun s' => (E.stage6 s').support) s).trans subset_union_right
  -- Build smooth handle gauges `h s` on every Stage-6 surface simultaneously via `l4BodyPush_stage3_handleGauge`:
  have hGaugeEx (s : E.B_tower.Terminal) :=
    l4BodyPush_stage3_handleGauge (E.stage6 s).surface.sites (m s)
  let h : ∀ s : E.B_tower.Terminal, (E.stage6 s).surface.sites.ambientSurface → unitCircle :=
    fun s => (hGaugeEx s).choose
  have h_sm : ∀ s v, SmoothAt (h s) v := fun s => (hGaugeEx s).choose_spec.1
  have hh : ∀ s, Continuous (h s) := fun s => continuous_iff_continuousAt.mpr fun v => (h_sm s v).continuousAt
  have h_gen : ∀ s, ∀ p ∈ (E.stage6 s).surface.sites.sites,
      h s ∘ (E.stage6 s).surface.sites.generatingCircle p .second = l4BodyPush_localizedCirclePow (m s p) :=
    fun s => (hGaugeEx s).choose_spec.2.1
  have h_base : ∀ s, ∀ v ∈ (E.stage6 s).surface.sites.sphereChartSource,
      h s =ᶠ[𝓝 ((E.stage6 s).surface.sites.sphereInclusion v)] (fun _ => 1) :=
    fun s => (hGaugeEx s).choose_spec.2.2.1
  have h_first : ∀ s, ∀ p ∈ (E.stage6 s).surface.sites.sites, ∀ x,
      h s =ᶠ[𝓝 ((E.stage6 s).surface.sites.generatingCircle p .first x)] (fun _ => 1) :=
    fun s => (hGaugeEx s).choose_spec.2.2.2
  -- Compact rest `K_rest s` complementary to `(E.stage6 s).interiorSupport`:
  let _ : Fintype E.B_tower.Terminal := Fintype.ofFinite E.B_tower.Terminal
  let K_rest (s : E.B_tower.Terminal) : Set complexTwoSpace :=
    T.L ∪ p1bStep2B_nonTermSupport E.B_tower ∪ ⋃ s' : {j : E.B_tower.Terminal // j ≠ s}, (E.stage6 s'.1).support
  have hKrest_cpt (s : E.B_tower.Terminal) : IsCompact (K_rest s) :=
    (T.compactL.union (p1bStep2B_nonTermSupport_isCompact E.B_tower)).union
      (isCompact_iUnion fun s' => (E.stage6 s'.1).compact_support)
  have hKrest_sub (s : E.B_tower.Terminal) : K_rest s ⊆ T.tower.support ∪ T.L := by
    refine union_subset (union_subset subset_union_right ?_) ?_
    · rw [hSupp_eq]; exact subset_union_left.trans subset_union_left
    · exact iUnion_subset fun s' => (hSt_sub s'.1).trans subset_union_left
  have hAll_sub (s : E.B_tower.Terminal) : T.tower.support ∪ T.L ⊆ (E.stage6 s).support ∪ K_rest s := by
    intro z hz
    rcases hz with hT | hL
    · rw [hSupp_eq] at hT
      rcases hT with hNT | hU
      · exact Or.inr (Or.inl (Or.inr hNT))
      · obtain ⟨s', hs'⟩ := mem_iUnion.mp hU
        by_cases he : s' = s
        · subst he; exact Or.inl hs'
        · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨s', he⟩, hs'⟩))
    · exact Or.inr (Or.inl (Or.inl hL))
  have hKrest_disj (s : E.B_tower.Terminal) :
      Disjoint (K_rest s) ((E.stage6 s).surface.interiorImage \
        ⋃ p ∈ (E.stage6 s).surface.sites.sites, ((E.stage6 s).cap p).image) := by
    have h1 : Disjoint (K_rest s) (E.stage6 s).interiorSupport := by
      refine Disjoint.union_left (Disjoint.union_left (E.hL_disj_stage6 s) ?_) ?_
      · have hd := p1bStep2B_extend_disj_nonTerm E.B_tower ch hAdm_ext s
        rwa [p1bStep2B_stage6_leaf_interiorSupport_eq] at hd
      · refine disjoint_iUnion_left.mpr fun ⟨s', hne⟩ => ?_
        have hd := p1bStep2B_extend_disj_other E.B_tower ch hAdm_ext hne
        rwa [p1bStep2B_stage6_leaf_support_eq, p1bStep2B_stage6_leaf_interiorSupport_eq] at hd
    exact h1.mono_right (sdiff_subset.trans subset_union_left)
  -- Induct over `S : Finset E.B_tower.Terminal` building a single open diffeomorphism `Ψ_S : W_S ≃ V_S` (`V_S ⊆ T.W`):
  have hind (S : Finset E.B_tower.Terminal) :
      ∃ (W_S V_S : Set complexTwoSpace) (Ψ_S Ψ_S_inv : complexTwoSpace → complexTwoSpace),
        IsOpen W_S ∧ IsOpen V_S ∧ V_S ⊆ T.W ∧ W_S ⊆ T.W ∧
        T.tower.support ∪ T.L ⊆ W_S ∧
        MapsTo Ψ_S W_S V_S ∧ MapsTo Ψ_S_inv V_S W_S ∧
        LeftInvOn Ψ_S_inv Ψ_S W_S ∧ RightInvOn Ψ_S_inv Ψ_S V_S ∧
        ContDiffOn ℝ ∞ Ψ_S W_S ∧ ContDiffOn ℝ ∞ Ψ_S_inv V_S ∧
        (∀ z ∈ W_S, Function.Bijective (fderiv ℝ Ψ_S z)) ∧
        (∀ z ∈ T.tower.support ∪ T.L, Ψ_S z = z) ∧
        (∀ s ∈ S, ∀ p : (E.stage6 s).surface.sites.sites,
          (Ψ_S ∘ ((E.stage6 s).surface.outgoingBoundary (p, .second)).chart) =ᶠ[𝓝ˢ attachingCircle]
            ((E.stage6 s).surface.chart ∘ swarmNormalGauge (h s) (hh s) ∘
              (E.stage6 s).surface.sites.outletChart p.1 .second 1)) ∧
        (∀ s ∉ S, Ψ_S =ᶠ[𝓝ˢ (E.stage6 s).support] id) := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨T.W, T.W, id, id, T.openW, T.openW, Subset.rfl, Subset.rfl, T.base_sub,
        mapsTo_id _, mapsTo_id _, fun _ _ => rfl, fun _ _ => rfl, contDiffOn_id, contDiffOn_id,
        fun _ _ => by rw [fderiv_id]; exact Function.bijective_id, fun _ _ => rfl,
        by simp, fun _ _ => Filter.EventuallyEq.rfl⟩
    | @insert s₀ S hs₀ ih =>
      obtain ⟨W_S, V_S, Ψ_S, Ψ_S_inv, hWS_o, hVS_o, hVS_W, hWS_W, hBase_WS, hΨS_m, hΨSi_m,
        hLS, hRS, hΨS_cd, hΨSi_cd, hΨS_bij, hΨS_fix, hDone, hRem⟩ := ih
      obtain ⟨W_1, Ψ_1, Ψ_1_inv, hW1_o, hW1_WS, hSK_W1, hΨ1_m, hΨ1i_m, hL1, hR1, hΨ1_cd, hΨ1i_cd,
          hΨ1_bij, hΨ1_fix, hΨ1_id_rest, _, _, hΨ1_sec⟩ :=
        l4BodyPush_surfaceGauge_openDiffeo (E.stage6 s₀) (h s₀) (h_sm s₀) (h_base s₀) (h_first s₀)
          hWS_o (hKrest_cpt s₀) ((hSt_sub s₀).trans (subset_union_left.trans hBase_WS))
          ((hKrest_sub s₀).trans hBase_WS) (hKrest_disj s₀)
      let V_next : Set complexTwoSpace := V_S ∩ Ψ_S_inv ⁻¹' W_1
      have hVnext_o : IsOpen V_next := hΨSi_cd.continuousOn.isOpen_inter_preimage hVS_o hW1_o
      have hΨ_m : MapsTo (Ψ_S ∘ Ψ_1) W_1 V_next := fun z hz =>
        ⟨hΨS_m (hW1_WS (hΨ1_m hz)), by
          change Ψ_S_inv (Ψ_S (Ψ_1 z)) ∈ W_1
          rw [hLS (hW1_WS (hΨ1_m hz))]; exact hΨ1_m hz⟩
      have hΨi_m : MapsTo (Ψ_1_inv ∘ Ψ_S_inv) V_next W_1 := fun y hy => hΨ1i_m hy.2
      have hL_next : LeftInvOn (Ψ_1_inv ∘ Ψ_S_inv) (Ψ_S ∘ Ψ_1) W_1 := fun z hz => by
        change Ψ_1_inv (Ψ_S_inv (Ψ_S (Ψ_1 z))) = z
        rw [hLS (hW1_WS (hΨ1_m hz)), hL1 hz]
      have hR_next : RightInvOn (Ψ_1_inv ∘ Ψ_S_inv) (Ψ_S ∘ Ψ_1) V_next := fun y hy => by
        change Ψ_S (Ψ_1 (Ψ_1_inv (Ψ_S_inv y))) = y
        rw [hR1 hy.2, hRS hy.1]
      have hΨ_cd : ContDiffOn ℝ ∞ (Ψ_S ∘ Ψ_1) W_1 := hΨS_cd.comp hΨ1_cd (hΨ1_m.mono_right hW1_WS)
      have hΨi_cd : ContDiffOn ℝ ∞ (Ψ_1_inv ∘ Ψ_S_inv) V_next :=
        hΨ1i_cd.comp (hΨSi_cd.mono inter_subset_left) (fun _ hy => hy.2)
      have hΨ_bij : ∀ z ∈ W_1, Function.Bijective (fderiv ℝ (Ψ_S ∘ Ψ_1) z) := fun z hz => by
        have hd1 := (hΨ1_cd.contDiffAt (hW1_o.mem_nhds hz)).differentiableAt (by simp)
        have hdS := (hΨS_cd.contDiffAt (hWS_o.mem_nhds (hW1_WS (hΨ1_m hz)))).differentiableAt (by simp)
        rw [(hdS.hasFDerivAt.comp z hd1.hasFDerivAt).fderiv]
        exact (hΨS_bij _ (hW1_WS (hΨ1_m hz))).comp (hΨ1_bij z hz)
      have hBase_W1 : T.tower.support ∪ T.L ⊆ W_1 := (hAll_sub s₀).trans hSK_W1
      have hFix_next : ∀ z ∈ T.tower.support ∪ T.L, (Ψ_S ∘ Ψ_1) z = z := fun z hz => by
        change Ψ_S (Ψ_1 z) = z
        rw [hΨ1_fix z (hAll_sub s₀ hz), hΨS_fix z hz]
      refine ⟨W_1, V_next, Ψ_S ∘ Ψ_1, Ψ_1_inv ∘ Ψ_S_inv, hW1_o, hVnext_o,
        inter_subset_left.trans hVS_W, hW1_WS.trans hWS_W, hBase_W1,
        hΨ_m, hΨi_m, hL_next, hR_next, hΨ_cd, hΨi_cd, hΨ_bij, hFix_next, ?_, ?_⟩
      · intro s hs p
        rcases Finset.mem_insert.mp hs with rfl | hsS
        · -- `s = s₀`: `Ψ_S =ᶠ[𝓝ˢ (stage6 s).support] id`, and `Ψ_1 ∘ bc.chart` maps `attachingCircle` into `(stage6 s).support`!
          have hbc_germ := hΨ1_sec (hh s) p
          have hS_id : Ψ_S =ᶠ[𝓝ˢ (E.stage6 s).support] id := hRem s hs₀
          have hbc_maps : MapsTo ((E.stage6 s).surface.outgoingBoundary (p, .second)).chart attachingCircle
              (E.stage6 s).support := fun z hz =>
            (E.stage6 s).nostrict ((E.stage6 s).direct (p, .second) (mem_image_of_mem _ hz))
          obtain ⟨U_S, hUS_o, hSt_US, hUS_eq⟩ := mem_nhdsSet_iff_exists.mp hS_id
          have hOpen_pre : IsOpen (W_1 ∩ Ψ_1 ⁻¹' U_S) :=
            hΨ1_cd.continuousOn.isOpen_inter_preimage hW1_o hUS_o
          have hSt_pre : (E.stage6 s).support ⊆ W_1 ∩ Ψ_1 ⁻¹' U_S := fun z hz =>
            ⟨hSK_W1 (Or.inl hz), by change Ψ_1 z ∈ U_S; rw [hΨ1_fix z (Or.inl hz)]; exact hSt_US hz⟩
          obtain ⟨H_bc, hHbc_o, hAtt_Hbc, hHbc_d⟩ :=
            ((E.stage6 s).surface.outgoingBoundary (p, .second)).diffeoOn.extends_to_open isCompact_attachingCircle
          let U_att := H_bc ∩ ((E.stage6 s).surface.outgoingBoundary (p, .second)).chart ⁻¹' (W_1 ∩ Ψ_1 ⁻¹' U_S)
          have hUatt_o : IsOpen U_att := hHbc_d.cont.isOpen_inter_preimage hHbc_o hOpen_pre
          have hAtt_Uatt : attachingCircle ⊆ U_att := fun z hz => ⟨hAtt_Hbc hz, hSt_pre (hbc_maps hz)⟩
          have hΨS_drop : ((Ψ_S ∘ Ψ_1) ∘ ((E.stage6 s).surface.outgoingBoundary (p, .second)).chart) =ᶠ[𝓝ˢ attachingCircle]
              (Ψ_1 ∘ ((E.stage6 s).surface.outgoingBoundary (p, .second)).chart) :=
            Filter.eventually_of_mem (hUatt_o.mem_nhdsSet.mpr hAtt_Uatt) fun z hz =>
              hUS_eq hz.2.2
          exact hΨS_drop.trans hbc_germ
        · -- `s ∈ S` (`s ≠ s₀`): `Ψ_1 =ᶠ[𝓝ˢ (stage6 s).support] id`!
          have hne : s ≠ s₀ := fun he => hs₀ (he ▸ hsS)
          have hsub_rest : (E.stage6 s).support ⊆ K_rest s₀ :=
            (subset_iUnion (fun j : {j : E.B_tower.Terminal // j ≠ s₀} => (E.stage6 j.1).support) ⟨s, hne⟩).trans
              subset_union_right
          have hΨ1_id_s : Ψ_1 =ᶠ[𝓝ˢ (E.stage6 s).support] id :=
            hΨ1_id_rest.filter_mono (nhdsSet_mono hsub_rest)
          obtain ⟨U_1, hU1_o, hSt_U1, hU1_eq⟩ := mem_nhdsSet_iff_exists.mp hΨ1_id_s
          obtain ⟨H_bc, hHbc_o, hAtt_Hbc, hHbc_d⟩ :=
            ((E.stage6 s).surface.outgoingBoundary (p, .second)).diffeoOn.extends_to_open isCompact_attachingCircle
          let U_att := H_bc ∩ ((E.stage6 s).surface.outgoingBoundary (p, .second)).chart ⁻¹' U_1
          have hUatt_o : IsOpen U_att := hHbc_d.cont.isOpen_inter_preimage hHbc_o hU1_o
          have hAtt_Uatt : attachingCircle ⊆ U_att := fun z hz =>
            ⟨hAtt_Hbc hz, hSt_U1 ((E.stage6 s).nostrict ((E.stage6 s).direct (p, .second) (mem_image_of_mem _ hz)))⟩
          have hDrop : ((Ψ_S ∘ Ψ_1) ∘ ((E.stage6 s).surface.outgoingBoundary (p, .second)).chart) =ᶠ[𝓝ˢ attachingCircle]
              (Ψ_S ∘ ((E.stage6 s).surface.outgoingBoundary (p, .second)).chart) :=
            Filter.eventually_of_mem (hUatt_o.mem_nhdsSet.mpr hAtt_Uatt) fun z hz =>
              congrArg Ψ_S (hU1_eq hz.2)
          exact hDrop.trans (hDone s hsS p)
      · intro s hs
        have hne : s ≠ s₀ := fun he => hs (he ▸ Finset.mem_insert_self _ _)
        have hnotS : s ∉ S := fun hmem => hs (Finset.mem_insert_of_mem hmem)
        have hsub_rest : (E.stage6 s).support ⊆ K_rest s₀ :=
          (subset_iUnion (fun j : {j : E.B_tower.Terminal // j ≠ s₀} => (E.stage6 j.1).support) ⟨s, hne⟩).trans
            subset_union_right
        have h1 : Ψ_1 =ᶠ[𝓝ˢ (E.stage6 s).support] id := hΨ1_id_rest.filter_mono (nhdsSet_mono hsub_rest)
        have h2 : Ψ_S =ᶠ[𝓝ˢ (E.stage6 s).support] id := hRem s hnotS
        filter_upwards [h1, h2] with z hz1 hz2
        change Ψ_S (Ψ_1 z) = z
        rw [show Ψ_1 z = z from hz1]; exact hz2
  obtain ⟨W_tw, V_tw, Ψ, Ψ_inv, hWtw_o, hVtw_o, hVtw_W, hWtw_W, hBase_Wtw,
      hΨ_m, hΨi_m, hL, hR, hΨ_cd, hΨi_cd, hΨ_bij, hΨ_fix, hDone_all, _⟩ := hind Finset.univ
  let R_tw := p1bStep2B_precomp_rerootedSixLevelRim R hWtw_o hVtw_o hVtw_W hBase_Wtw
    hΨ_m hΨi_m hL hR hΨ_cd hΨi_cd hΨ_bij hΨ_fix
  have hΨ_img : Ψ '' W_tw = V_tw := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact hΨ_m hx
    · intro hy; exact ⟨Ψ_inv y, hΨi_m hy, hR hy⟩
  have hBaseCarrier_eq : R_tw.extra.T6.baseCarrier = T.baseCarrier := by
    unfold P1BDirectRerootedSixLevel.baseCarrier
    change (T.Φ ∘ Ψ) '' (T.tower.support ∪ T.L) ∪ range T.collar.collarMap =
      T.Φ '' (T.tower.support ∪ T.L) ∪ range T.collar.collarMap
    rw [image_congr fun z hz => by change T.Φ (Ψ z) = T.Φ z; rw [hΨ_fix z hz]]
  let TW : P1BStep2TwistedSixLevel D H5 R m :=
    { T6_tw := R_tw.extra.T6
      h := h
      h_smooth := h_sm
      hh := hh
      tower_eq := rfl
      L_eq := rfl
      collar_eq := rfl
      baseCarrier_eq := hBaseCarrier_eq
      W_sub := hWtw_W
      image_sub_old := by
        change (T.Φ ∘ Ψ) '' W_tw ⊆ T.Φ '' T.W
        rw [image_comp, hΨ_img]; exact image_mono hVtw_W
      phi_eq_on_base := fun z hz => by change T.Φ (Ψ z) = T.Φ z; rw [hΨ_fix z hz]
      dual_foreign_clear := R_tw.extra.dual_foreign_clear
      dual_collar_clear := R_tw.extra.dual_collar_clear
      dual_outside_patch_clear := R_tw.extra.dual_outside_patch_clear
      dual_higher_clear := R_tw.extra.dual_higher_clear
      dual_L_clear := swarm_p1b_2A_extra_dual_L_clear R_tw.extra
      stage1_patch_core_iff := R_tw.extra.stage1_patch_core_iff
      h_gen := h_gen
      outlet_germ := fun s p => (hDone_all s (Finset.mem_univ s) p).fun_comp T.Φ }
  exact ⟨R_tw, TW, rfl, rfl, hBaseCarrier_eq, rfl, rfl, R_tw.extra.T6.uncapped_nonempty,
    swarm_p1b_2A_extra_dual_L_clear R_tw.extra,
    fun r₁ h₁ hEq => swarm_p1b_2A_extra_dual_stage1_slice R_tw.extra r₁ h₁ hEq⟩

/-- **Target Theorem 1 (`p1bStep2B_surfaceGauge_update_rerootedSixLevelRim`)**:
Given `R : P1BDirectRerootedSixLevelRim D H5 k` and ANY integer twist vector
`m : R.extra.T6.tower.Terminal → ℤ`, shifts each terminal outlet circle's relative normal framing
winding by `m t` via localized Stage-6 `swarmNormalGauge` (`l4BodyPush_surfaceGauge_openDiffeo`),
producing `T6_tw : P1BDirectRerootedSixLevel D H5.U k` (packaged inside full
`R_tw : P1BDirectRerootedSixLevelRim D H5 k`) preserving `tower`, `baseCarrier`, `L`, `collar`,
`D_o`, `U_mod`, `AllUncappedNonempty`, all 4 `D.Q.dual` clearances, `T6_dual_L_clear`, and
`T6_dual_stage1_slice`! -/
theorem p1bStep2B_surfaceGauge_update_rerootedSixLevelRim
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {k : OG.κ} (R : P1BDirectRerootedSixLevelRim D H5 k)
    (m : R.extra.T6.tower.Terminal → ℤ) :
    ∃ (m6 : R.extra.B_tower.Terminal → ScaledDisk → ℤ)
      (R_tw : P1BDirectRerootedSixLevelRim D H5 k)
      (TW : P1BStep2TwistedSixLevel D H5 R m6),
      (∀ s (p : (R.extra.stage6 s).surface.sites.sites),
        m6 s p.1 = m (p1bStep2_stage6SiteTerminal R.extra s p)) ∧
      TW.T6_tw = R_tw.extra.T6 ∧
      R_tw.extra.T6.tower = R.extra.T6.tower ∧
      R_tw.extra.T6.baseCarrier = R.extra.T6.baseCarrier ∧
      R_tw.extra.T6.L = R.extra.T6.L ∧
      R_tw.extra.T6.collar.collarMap = R.extra.T6.collar.collarMap ∧
      AllUncappedNonempty R_tw.extra.T6.tower ∧
      Disjoint (range (D.Q.dual k).framing) (R_tw.extra.T6.Φ '' R_tw.extra.T6.L) ∧
      (∀ (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower),
        R_tw.extra.T6.tower = Tower.attach r₁ h₁ →
        range (D.Q.dual k).framing ∩ (R_tw.extra.T6.Φ '' r₁.surface.image) =
          (fun v : ClosedD2 => (D.Q.dual k).framing (D.Q.hitSphere k, v)) '' univ) ∧
      (∀ t : R.extra.T6.tower.Terminal,
        let sp := p1bStep2_terminalStage6Site R.extra t
        TW.h sp.1 ∘ (R.extra.stage6 sp.1).surface.sites.generatingCircle sp.2.1 .second =
          l4BodyPush_localizedCirclePow (m t) ∧
        (R_tw.extra.T6.Φ ∘ (R.extra.T6.tower.terminalBoundary t).chart) =ᶠ[𝓝ˢ attachingCircle]
          (R.extra.T6.Φ ∘ (R.extra.stage6 sp.1).surface.chart ∘
            swarmNormalGauge (TW.h sp.1) (TW.hh sp.1) ∘
            (R.extra.stage6 sp.1).surface.sites.outletChart sp.2.1 .second 1)) := by
  classical
  let m6 : R.extra.B_tower.Terminal → ScaledDisk → ℤ := fun s p =>
    if hp : p ∈ (R.extra.stage6 s).surface.sites.sites then
      m (p1bStep2_stage6SiteTerminal R.extra s ⟨p, hp⟩)
    else 0
  obtain ⟨R_tw, TW, hT6, htw, hbc, hL, hcol, hne, hdualL, hslice⟩ :=
    p1bStep2B_surfaceGauge_update_rerootedSixLevelRim_bySite R m6
  refine ⟨m6, R_tw, TW, fun s p => ?_, hT6, htw, hbc, hL, hcol, hne, hdualL, hslice, fun t => ?_⟩
  · dsimp only [m6]; simp only [p.2, ↓reduceDIte]
  · let sp := p1bStep2_terminalStage6Site R.extra t
    have hm_eq : m6 sp.1 sp.2.1 = m t := by
      dsimp only [m6, sp]
      simp only [(p1bStep2_terminalStage6Site R.extra t).2.2, ↓reduceDIte]
      congr 1; exact p1bStep2_stage6SiteTerminal_left R.extra t
    refine ⟨hm_eq ▸ TW.h_gen sp.1 sp.2.1 sp.2.2, ?_⟩
    rw [p1bStep2_terminalBoundary_eq_stage6_outgoing R.extra t, ← hT6]
    exact TW.outlet_germ sp.1 sp.2

/-- **Directly closes `P1BDirectV2Step2B_Sub2_Stage6GaugeTwist`** (`Sub2Reduction4D`). -/
theorem p1bStep2B_sub2_stage6GaugeTwist : P1BDirectV2Step2B_Sub2_Stage6GaugeTwist := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 k ER m
  obtain ⟨_, TW, -⟩ := p1bStep2B_surfaceGauge_update_rerootedSixLevelRim_bySite ER m
  exact ⟨TW⟩

end SurfaceGaugeUpdate


end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2B_surfaceGauge_update_rerootedSixLevelRim_bySite
#print axioms Poincare4DModern.Core.p1bStep2B_surfaceGauge_update_rerootedSixLevelRim
#print axioms Poincare4DModern.Core.p1bStep2B_sub2_stage6GaugeTwist
