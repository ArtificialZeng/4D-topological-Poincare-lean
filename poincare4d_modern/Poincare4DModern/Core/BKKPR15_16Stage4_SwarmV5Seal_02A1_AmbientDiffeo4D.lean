import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5Seal_01B_SlipMeridians4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part1C_RibbonPushoffAndFill4D

/-!
# Swarm V5 Seal (Part 2A1) — Ambient Diffeomorphism Gluing, Point-Slide, & Sym-Body Shield

Provides three reusable foundational engines:
1. **`swarmV5_glue_disjoint_diffeos`**: glues any locally finite, pairwise-disjoint family of
   compactly-supported `C^∞` diffeomorphisms `φ : α → M ≃ₜ M` into ONE global `C^∞` diffeomorphism.
2. **`swarmV5PushDiscDiffeo` / `swarmV5PushDiscDiffeo_bij`**: transports a regular `CInfFramedDisc`
   through a global `C^∞` diffeomorphism preserving `SwarmW04EDiscBij`.
3. **`swarmV5_exists_point_slide_diffeo`**: 4-axis `exists_euc4_boxSlide` moving a non-hit point
   `q ↦ p` inside any open `U ∋ p` so `p ∉ φ '' (⋃ l, Set.range (W l).core)`.
4. **`swarmV5SymBodySet`**: compact model-body shield disjoint from `PlaneA ∪ PlaneB` that covers
   `symModel ε η (q, w)` outside the two caps `{symRadSq{A,B} ≤ 1/128}` uniformly over `0 < ε ≤ 1/128`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

section AmbientDiffeoTools

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- **Locally Finite Disjoint Diffeomorphism Gluing**: glues a locally finite, pairwise-disjoint
family of `C^∞` diffeomorphisms `φ a : M ≃ₜ M` supported inside closed sets `K a` into ONE global
`C^∞` diffeomorphism `Φ : M ≃ₜ M`. -/
theorem swarmV5_glue_disjoint_diffeos
    {α : Type*} (K : α → Set M)
    (hK_cl : ∀ a, IsClosed (K a))
    (hK_pw : Pairwise (Disjoint on K))
    (hK_lf : LocallyFinite K)
    (φ : α → M ≃ₜ M)
    (hφ_sm : ∀ a, ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (φ a))
    (hφs_sm : ∀ a, ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (φ a).symm)
    (hφ_out : ∀ a m, m ∉ K a → φ a m = m ∧ (φ a).symm m = m) :
    ∃ Φ : M ≃ₜ M,
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ.symm ∧
      (∀ a m, m ∈ K a → Φ m = φ a m ∧ Φ.symm m = (φ a).symm m) ∧
      (∀ m, (∀ a, m ∉ K a) → Φ m = m ∧ Φ.symm m = m) := by
  classical
  have hmem_iff : ∀ a m, φ a m ∈ K a ↔ m ∈ K a := fun a m => by
    constructor
    · intro h; by_contra hm; rw [(hφ_out a m hm).1] at h; exact hm h
    · intro hm; by_contra h; have h1 := (hφ_out a (φ a m) h).2
      rw [(φ a).symm_apply_apply] at h1; exact h (h1 ▸ hm)
  have hsymm_iff : ∀ a m, (φ a).symm m ∈ K a ↔ m ∈ K a := fun a m => by
    have := hmem_iff a ((φ a).symm m); rw [(φ a).apply_symm_apply] at this; exact this.symm
  let fwd : M → M := fun m => if h : ∃ a, m ∈ K a then φ (Classical.choose h) m else m
  let bwd : M → M := fun m => if h : ∃ a, m ∈ K a then (φ (Classical.choose h)).symm m else m
  have hfwd_in : ∀ a m, m ∈ K a → fwd m = φ a m := fun a m hm => by
    have hex : ∃ b, m ∈ K b := ⟨a, hm⟩
    simp only [fwd, hex, ↓reduceDIte]
    have heq : Classical.choose hex = a := by
      by_contra hne; exact Set.disjoint_left.mp (hK_pw hne) (Classical.choose_spec hex) hm
    rw [heq]
  have hbwd_in : ∀ a m, m ∈ K a → bwd m = (φ a).symm m := fun a m hm => by
    have hex : ∃ b, m ∈ K b := ⟨a, hm⟩
    simp only [bwd, hex, ↓reduceDIte]
    have heq : Classical.choose hex = a := by
      by_contra hne; exact Set.disjoint_left.mp (hK_pw hne) (Classical.choose_spec hex) hm
    rw [heq]
  have hfwd_out : ∀ m, (∀ a, m ∉ K a) → fwd m = m := fun m hm => by
    have hnex : ¬ ∃ a, m ∈ K a := by rintro ⟨a, ha⟩; exact hm a ha
    simp only [fwd, hnex, ↓reduceDIte]
  have hbwd_out : ∀ m, (∀ a, m ∉ K a) → bwd m = m := fun m hm => by
    have hnex : ¬ ∃ a, m ∈ K a := by rintro ⟨a, ha⟩; exact hm a ha
    simp only [bwd, hnex, ↓reduceDIte]
  have hleft : Function.LeftInverse bwd fwd := fun m => by
    by_cases hex : ∃ a, m ∈ K a
    · obtain ⟨a, ha⟩ := hex
      rw [hfwd_in a m ha, hbwd_in a (φ a m) ((hmem_iff a m).mpr ha), (φ a).symm_apply_apply]
    · push Not at hex; rw [hfwd_out m hex, hbwd_out m hex]
  have hright : Function.RightInverse bwd fwd := fun m => by
    by_cases hex : ∃ a, m ∈ K a
    · obtain ⟨a, ha⟩ := hex
      rw [hbwd_in a m ha, hfwd_in a ((φ a).symm m) ((hsymm_iff a m).mpr ha), (φ a).apply_symm_apply]
    · push Not at hex; rw [hbwd_out m hex, hfwd_out m hex]
  have hloc : ∀ m₀ : M, ∃ (W : Set M), W ∈ 𝓝 m₀ ∧
      ((∀ m ∈ W, fwd m = m ∧ bwd m = m) ∨ ∃ a, ∀ m ∈ W, fwd m = φ a m ∧ bwd m = (φ a).symm m) := by
    intro m₀
    obtain ⟨U, hU_nhds, hU_fin⟩ := hK_lf m₀
    let F : Set α := {a | (K a ∩ U).Nonempty}
    by_cases hex : ∃ a₀, m₀ ∈ K a₀
    · obtain ⟨a₀, ha₀⟩ := hex
      let W : Set M := U \ ⋃ a ∈ F \ {a₀}, K a
      have hcl : IsClosed (⋃ a ∈ F \ {a₀}, K a) :=
        hU_fin.sdiff.isClosed_biUnion fun a _ => hK_cl a
      have hm₀W : m₀ ∈ (⋃ a ∈ F \ {a₀}, K a)ᶜ := fun hm => by
        obtain ⟨a, ⟨_, hne⟩, ha⟩ := Set.mem_iUnion₂.mp hm
        exact Set.disjoint_left.mp (hK_pw hne) ha ha₀
      refine ⟨W, Filter.inter_mem hU_nhds (hcl.isOpen_compl.mem_nhds hm₀W), Or.inr ⟨a₀, fun m hm => ?_⟩⟩
      by_cases hma₀ : m ∈ K a₀
      · exact ⟨hfwd_in a₀ m hma₀, hbwd_in a₀ m hma₀⟩
      · have hno : ∀ a, m ∉ K a := fun a hma => by
          by_cases hEq : a = a₀
          · exact hma₀ (hEq ▸ hma)
          · exact hm.2 (Set.mem_iUnion₂.mpr ⟨a, ⟨⟨m, hma, hm.1⟩, hEq⟩, hma⟩)
        exact ⟨by rw [hfwd_out m hno, (hφ_out a₀ m hma₀).1],
          by rw [hbwd_out m hno, (hφ_out a₀ m hma₀).2]⟩
    · push Not at hex
      let W : Set M := U \ ⋃ a ∈ F, K a
      have hcl : IsClosed (⋃ a ∈ F, K a) := hU_fin.isClosed_biUnion fun a _ => hK_cl a
      have hm₀W : m₀ ∈ (⋃ a ∈ F, K a)ᶜ := fun hm => by
        obtain ⟨a, _, ha⟩ := Set.mem_iUnion₂.mp hm; exact hex a ha
      refine ⟨W, Filter.inter_mem hU_nhds (hcl.isOpen_compl.mem_nhds hm₀W), Or.inl fun m hm => ?_⟩
      have hno : ∀ a, m ∉ K a := fun a hma => hm.2 (Set.mem_iUnion₂.mpr ⟨a, ⟨m, hma, hm.1⟩, hma⟩)
      exact ⟨hfwd_out m hno, hbwd_out m hno⟩
  have hfwd_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ fwd := fun m₀ => by
    obtain ⟨W, hW, hcase⟩ := hloc m₀
    rcases hcase with hid | ⟨a, ha⟩
    · exact contMDiffAt_id.congr_of_eventuallyEq (Filter.mem_of_superset hW fun m hm => (hid m hm).1)
    · exact (hφ_sm a m₀).congr_of_eventuallyEq (Filter.mem_of_superset hW fun m hm => (ha m hm).1)
  have hbwd_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ bwd := fun m₀ => by
    obtain ⟨W, hW, hcase⟩ := hloc m₀
    rcases hcase with hid | ⟨a, ha⟩
    · exact contMDiffAt_id.congr_of_eventuallyEq (Filter.mem_of_superset hW fun m hm => (hid m hm).2)
    · exact (hφs_sm a m₀).congr_of_eventuallyEq (Filter.mem_of_superset hW fun m hm => (ha m hm).2)
  let Φ : M ≃ₜ M :=
    { toFun := fwd, invFun := bwd, left_inv := hleft, right_inv := hright,
      continuous_toFun := hfwd_sm.continuous, continuous_invFun := hbwd_sm.continuous }
  exact ⟨Φ, hfwd_sm, hbwd_sm, fun a m hm => ⟨hfwd_in a m hm, hbwd_in a m hm⟩,
    fun m hm => ⟨hfwd_out m hm, hbwd_out m hm⟩⟩

omit [SecondCountableTopology M] in
/-- Push a regular `CInfFramedDisc` through a global `C^∞` diffeomorphism `Φ` fixing `Obs` and `b`. -/
def swarmV5PushDiscDiffeo {Obs : Set M} {b : FramedDiskBoundary M Obs}
    (D : CInfFramedDisc b) (Φ : M ≃ₜ M)
    (hΦ_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ)
    (hΦ_bdy : ∀ p : attachingRegion, Φ (b.map p) = b.map p)
    (hΦ_obs : ∀ m ∈ Obs, Φ m = m) :
    CInfFramedDisc b where
  framing := ContinuousMap.comp ⟨Φ, Φ.continuous⟩ D.framing
  agrees_boundary := fun p => by
    change Φ (D.framing p.1) = b.map p
    rw [D.agrees_boundary p, hΦ_bdy p]
  disjoint_K := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hobs
    have h2 : D.framing p = Φ (D.framing p) := by
      apply Φ.injective; rw [hΦ_obs (Φ (D.framing p)) hobs]
    exact Set.disjoint_left.mp D.disjoint_K ⟨p, rfl⟩ (h2.symm ▸ hobs)
  locally_injective := fun p => by
    obtain ⟨U, hU, hinj⟩ := D.locally_injective p
    exact ⟨U, hU, fun _ ha _ hb' hEq => hinj ha hb' (Φ.injective hEq)⟩
  extMap := Φ ∘ D.extMap
  contMDiff_extMap := hΦ_sm.comp D.contMDiff_extMap
  extMap_eq := fun p => congrArg Φ (D.extMap_eq p)

omit [SecondCountableTopology M] in
lemma swarmV5PushDiscDiffeo_bij {Obs : Set M} {b : FramedDiskBoundary M Obs}
    (D : CInfFramedDisc b) (hD_bij : SwarmW04EDiscBij D)
    (Φ : M ≃ₜ M)
    (hΦ_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ)
    (hΦs_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ.symm)
    (hΦ_bdy : ∀ p : attachingRegion, Φ (b.map p) = b.map p)
    (hΦ_obs : ∀ m ∈ Obs, Φ m = m) :
    SwarmW04EDiscBij (swarmV5PushDiscDiffeo D Φ hΦ_sm hΦ_bdy hΦ_obs) := by
  intro p
  let z := handleToEuc4 p
  let q := D.extMap z
  let e₁ := chartAt Euc4 q
  let e₂ := chartAt Euc4 (Φ q)
  have hq₁ : q ∈ e₁.source := mem_chart_source Euc4 q
  have hq₂ : Φ q ∈ e₂.source := mem_chart_source Euc4 (Φ q)
  have he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas q
  have he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas (Φ q)
  have hfwd_cd : ContDiffAt ℝ ∞ (e₂ ∘ Φ ∘ e₁.symm) (e₁ q) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁.symm (e₁ q) :=
      (contMDiffOn_symm_of_mem_maximalAtlas he₁).contMDiffAt (e₁.open_target.mem_nhds (e₁.map_source hq₁))
    have h1' : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ (e₁.symm (e₁ q)) := hΦ_sm.contMDiffAt
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂ (Φ (e₁.symm (e₁ q))) :=
      contMDiffAt_of_mem_maximalAtlas he₂ (by rw [e₁.left_inv hq₁]; exact hq₂)
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp (e₁ q) (h1'.comp (e₁ q) h1))
  have hbwd_cd : ContDiffAt ℝ ∞ (e₁ ∘ Φ.symm ∘ e₂.symm) (e₂ (Φ q)) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂.symm (e₂ (Φ q)) :=
      (contMDiffOn_symm_of_mem_maximalAtlas he₂).contMDiffAt (e₂.open_target.mem_nhds (e₂.map_source hq₂))
    have h1' : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ.symm (e₂.symm (e₂ (Φ q))) := hΦs_sm.contMDiffAt
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁ (Φ.symm (e₂.symm (e₂ (Φ q)))) :=
      contMDiffAt_of_mem_maximalAtlas he₁ (by rw [e₂.left_inv hq₂, Φ.symm_apply_apply]; exact hq₁)
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp (e₂ (Φ q)) (h1'.comp (e₂ (Φ q)) h1))
  have hD_cd : ContDiffAt ℝ ∞ (e₁ ∘ D.extMap) z :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas he₁ hq₁).comp z D.contMDiff_extMap.contMDiffAt)
  have hev_comp : (e₂ ∘ Φ ∘ D.extMap) =ᶠ[𝓝 z] (e₂ ∘ Φ ∘ e₁.symm) ∘ (e₁ ∘ D.extMap) := by
    filter_upwards [D.contMDiff_extMap.continuous.continuousAt.preimage_mem_nhds (e₁.open_source.mem_nhds hq₁)] with w hw
    simp only [Function.comp_apply, e₁.left_inv hw]
  have hev_id : ((e₁ ∘ Φ.symm ∘ e₂.symm) ∘ (e₂ ∘ Φ ∘ e₁.symm)) =ᶠ[𝓝 (e₁ q)] id := by
    filter_upwards [Filter.inter_mem (e₁.open_target.mem_nhds (e₁.map_source hq₁))
      ((Φ.continuous.continuousAt.comp (e₁.continuousOn_symm.continuousAt
        (e₁.open_target.mem_nhds (e₁.map_source hq₁)))).preimage_mem_nhds (by
          simpa [Function.comp_apply, e₁.left_inv hq₁] using e₂.open_source.mem_nhds hq₂))] with u ⟨hu1, hu2⟩
    have hu2' : Φ (e₁.symm u) ∈ e₂.source := hu2
    simp only [Function.comp_apply, id_eq]
    rw [e₂.left_inv hu2', Φ.symm_apply_apply, e₁.right_inv hu1]
  have hΦ_inj : Function.Injective (fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ q)) := by
    have hbase : (e₂ ∘ Φ ∘ e₁.symm) (e₁ q) = e₂ (Φ q) := by simp [Function.comp_apply, e₁.left_inv hq₁]
    have hbwd_fd : HasFDerivAt (e₁ ∘ Φ.symm ∘ e₂.symm)
        (fderiv ℝ (e₁ ∘ Φ.symm ∘ e₂.symm) (e₂ (Φ q))) ((e₂ ∘ Φ ∘ e₁.symm) (e₁ q)) := by
      rw [hbase]; exact (hbwd_cd.differentiableAt (by simp)).hasFDerivAt
    have hcomp := (hbwd_fd.comp (e₁ q) (hfwd_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
    have hid : fderiv ℝ ((e₁ ∘ Φ.symm ∘ e₂.symm) ∘ (e₂ ∘ Φ ∘ e₁.symm)) (e₁ q) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [hev_id.fderiv_eq]; exact fderiv_id
    intro v₁ v₂ hEq
    have hL : (fderiv ℝ (e₁ ∘ Φ.symm ∘ e₂.symm) (e₂ (Φ q))) ((fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ q)) v₁) = v₁ := by
      simpa using congrArg (fun T : Euc4 →L[ℝ] Euc4 => T v₁) (hcomp.symm.trans hid)
    have hR : (fderiv ℝ (e₁ ∘ Φ.symm ∘ e₂.symm) (e₂ (Φ q))) ((fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ q)) v₂) = v₂ := by
      simpa using congrArg (fun T : Euc4 →L[ℝ] Euc4 => T v₂) (hcomp.symm.trans hid)
    rw [← hL, ← hR, hEq]
  have hΦ_bij : Function.Bijective (fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ q)) :=
    ⟨hΦ_inj, LinearMap.injective_iff_surjective.mp hΦ_inj⟩
  change Function.Bijective (fderiv ℝ (e₂ ∘ Φ ∘ D.extMap) z)
  rw [hev_comp.fderiv_eq,
    fderiv_comp z (hfwd_cd.differentiableAt (by simp)) (hD_cd.differentiableAt (by simp))]
  exact hΦ_bij.comp (hD_bij p)

set_option maxHeartbeats 600000 in
/-- **Point-Slide Diffeomorphism**: given `p : M`, open `U ∋ p`, and a countable family of smooth
framed 2-discs `W`, produces compact `K_p ⊆ U` and a global `C^∞` diffeomorphism `φ : M ≃ₜ M`
fixing `K_pᶜ` pointwise such that `p ∉ φ '' (⋃ l, Set.range (W l).core)`! -/
theorem swarmV5_exists_point_slide_diffeo
    {κ : Type*} [Countable κ] {Obs : κ → Set M} {b : ∀ l, FramedDiskBoundary M (Obs l)}
    (W : ∀ l : κ, CInfFramedDisc (b l))
    {p : M} {U : Set M} (hU_open : IsOpen U) (hpU : p ∈ U) :
    ∃ (K_p : Set M) (φ : M ≃ₜ M),
      IsCompact K_p ∧ K_p ⊆ U ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ.symm ∧
      (∀ m, m ∉ K_p → φ m = m ∧ φ.symm m = m) ∧
      (∀ (l : κ) (x : ClosedD2), φ ((W l).core x) ≠ p) := by
  classical
  let e := chartAt Euc4 p
  have hp_src : p ∈ e.source := mem_chart_source Euc4 p
  have he_atlas : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas p
  let x₀ : Euc4 := e p
  have hopen_tgt : IsOpen (e.target ∩ e.symm ⁻¹' U) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hU_open
  have hx₀_mem : x₀ ∈ e.target ∩ e.symm ⁻¹' U := ⟨e.map_source hp_src, by simpa [x₀, e.left_inv hp_src] using hpU⟩
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hopen_tgt x₀ hx₀_mem
  let sc : ℝ := r₀ / 4
  have hsc_pos : 0 < sc := by positivity
  let emb : Euc4 → M := fun z => e.symm (x₀ + sc • z)
  have hemb_tgt : ∀ z ∈ Metric.ball (0 : Euc4) 4, x₀ + sc • z ∈ e.target ∩ e.symm ⁻¹' U := fun z hz =>
    hr₀_sub (Metric.mem_ball.mpr <| by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hsc_pos.le]
      have hzn : ‖z‖ < 4 := mem_ball_zero_iff.mp hz
      have hsc_eq : sc = r₀ / 4 := rfl
      rw [hsc_eq]; nlinarith)
  let P2 : Set Euc4 := {z : Euc4 | z 2 = 0 ∧ z 3 = 0}
  have hP2_vol : MeasureTheory.volume P2 = 0 := by
    let S_ker : Submodule ℝ Euc4 := LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).toLinearMap
    have hne_top : S_ker ≠ ⊤ := fun htop => by
      have hmem : (WithLp.toLp 2 ![0, 0, (1 : ℝ), 0] : Euc4) ∈ S_ker := htop ▸ Submodule.mem_top
      change (1 : ℝ) = 0 at hmem; norm_num at hmem
    exact MeasureTheory.measure_mono_null (fun z hz => hz.1)
      (MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume S_ker hne_top)
  have hvol_l : ∀ l : κ, MeasureTheory.volume
      {z : Euc4 | z ∈ Metric.ball (0 : Euc4) (1 / 4) ∧ emb z ∈ Set.range (W l).core} = 0 := by
    intro l
    let V : Set Euc4 := (fun z => discCoreMap4D (W l) (euc4FstCLM z)) ⁻¹' e.source
    let G : Euc4 → Euc4 := fun z => sc⁻¹ • (e (discCoreMap4D (W l) (euc4FstCLM z)) - x₀)
    have hG_diff : DifferentiableOn ℝ G (V ∩ P2) := fun z hz => by
      have hcd : ContDiffAt ℝ ∞ G z := by
        have hmd1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun w => discCoreMap4D (W l) (euc4FstCLM w)) z :=
          ((W l).contMDiff_extMap.comp
            (euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk contDiff_const)).contMDiff).contMDiffAt
        have hmd2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (discCoreMap4D (W l) (euc4FstCLM z)) :=
          contMDiffAt_of_mem_maximalAtlas he_atlas hz.1
        exact ((contMDiffAt_iff_contDiffAt.mp (hmd2.comp z hmd1)).sub contDiffAt_const).const_smul sc⁻¹
      exact (hcd.differentiableAt (by simp)).differentiableWithinAt
    have himg_zero : MeasureTheory.volume (G '' (V ∩ P2)) = 0 :=
      MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero MeasureTheory.volume
        hG_diff (MeasureTheory.measure_mono_null Set.inter_subset_right hP2_vol)
    refine MeasureTheory.measure_mono_null ?_ himg_zero
    rintro z ⟨hzb, x, hx⟩
    have hz4 : z ∈ Metric.ball (0 : Euc4) 4 := Metric.ball_subset_ball (by norm_num) hzb
    have hx_src : (W l).core x ∈ e.source := hx ▸ e.map_target (hemb_tgt z hz4).1
    have hfst : euc4FstCLM (euc2ProdToEuc4 (x.1, (0 : Euc 2))) = x.1 := by
      change (euc4ToEuc2Prod _).1 = x.1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨euc2ProdToEuc4 (x.1, 0), ⟨?_, rfl, rfl⟩, ?_⟩
    · change discCoreMap4D (W l) (euc4FstCLM (euc2ProdToEuc4 (x.1, 0))) ∈ e.source
      rw [hfst, discCoreMap4D_eq_core (W l) x]; exact hx_src
    · dsimp only [G]
      rw [hfst, discCoreMap4D_eq_core (W l) x, hx]
      dsimp only [emb]; rw [e.right_inv (hemb_tgt z hz4).1, add_sub_cancel_left,
        smul_smul, inv_mul_cancel₀ hsc_pos.ne', one_smul]
  have hbad_zero : MeasureTheory.volume
      (⋃ l : κ, {z : Euc4 | z ∈ Metric.ball (0 : Euc4) (1 / 4) ∧ emb z ∈ Set.range (W l).core}) = 0 :=
    MeasureTheory.measure_iUnion_null hvol_l
  have hball_pos : 0 < MeasureTheory.volume (Metric.ball (0 : Euc4) (1 / 4)) :=
    Metric.measure_ball_pos MeasureTheory.volume 0 (by norm_num)
  have hne : (Metric.ball (0 : Euc4) (1 / 4) \
      ⋃ l : κ, {z : Euc4 | z ∈ Metric.ball (0 : Euc4) (1 / 4) ∧ emb z ∈ Set.range (W l).core}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hball_pos.ne' (MeasureTheory.measure_mono_null hemp hbad_zero)
  obtain ⟨q, hq_ball, hq_clean⟩ := hne
  have hq_coord : ∀ j : Fin 4, -(1 / 4 : ℝ) ≤ q j ∧ q j ≤ 1 / 4 := fun j =>
    abs_le.mp (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q j).trans (mem_ball_zero_iff.mp hq_ball).le))
  let lo : Fin 4 → ℝ := fun _ => -(1 / 2)
  let ilo : Fin 4 → ℝ := fun _ => -(1 / 4)
  let ihi : Fin 4 → ℝ := fun _ => 1 / 4
  let hi : Fin 4 → ℝ := fun _ => 1 / 2
  have hbox_step : ∀ i : Fin 4, ∃ ψ : Euc4 ≃ₜ Euc4,
      ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ ψ.symm ∧
      (∀ z j, j ≠ i → ψ z j = z j ∧ ψ.symm z j = z j) ∧
      (∀ z : Euc4, (∀ j ≠ i, ilo j ≤ z j ∧ z j ≤ ihi j) → z i = q i → ψ z i = 0) ∧
      (∀ z : Euc4, (∃ j, z j ≤ lo j ∨ hi j ≤ z j) → ψ z = z ∧ ψ.symm z = z) := fun i =>
    let ⟨ψ, h1, h2, h3, h4, _, h6⟩ :=
      exists_euc4_boxSlide i lo ilo ihi hi (fun _ => by norm_num) (fun _ => by norm_num)
        (fun _ => by norm_num) (hq_coord i) ⟨by norm_num, by norm_num⟩
    ⟨ψ, h1, h2, h3, h4, h6⟩
  choose ψs hψs_cd hψs_scd hψs_oth hψs_mv hψs_out using hbox_step
  let ψ : Euc4 ≃ₜ Euc4 := ((ψs 0).trans (ψs 1)).trans ((ψs 2).trans (ψs 3))
  have hψ_cd : ContDiff ℝ ∞ ψ := ((hψs_cd 3).comp (hψs_cd 2)).comp ((hψs_cd 1).comp (hψs_cd 0))
  have hψ_scd : ContDiff ℝ ∞ ψ.symm := ((hψs_scd 0).comp (hψs_scd 1)).comp ((hψs_scd 2).comp (hψs_scd 3))
  have hψ_q0 : ψ q = 0 := by
    let q1 := ψs 0 q; let q2 := ψs 1 q1; let q3 := ψs 2 q2
    have hq1_0 : q1 0 = 0 := hψs_mv 0 q (fun j _ => hq_coord j) rfl
    have hq1_r : ∀ j ≠ (0 : Fin 4), q1 j = q j := fun j hj => (hψs_oth 0 q j hj).1
    have hq1_b : ∀ j : Fin 4, ilo j ≤ q1 j ∧ q1 j ≤ ihi j := fun j => by
      by_cases h0 : j = 0; · subst h0; rw [hq1_0]; exact ⟨by norm_num, by norm_num⟩
      · rw [hq1_r j h0]; exact hq_coord j
    have hq2_1 : q2 1 = 0 := hψs_mv 1 q1 (fun j _ => hq1_b j) (hq1_r 1 (by decide))
    have hq2_r : ∀ j ≠ (1 : Fin 4), q2 j = q1 j := fun j hj => (hψs_oth 1 q1 j hj).1
    have hq2_b : ∀ j : Fin 4, ilo j ≤ q2 j ∧ q2 j ≤ ihi j := fun j => by
      by_cases h1 : j = 1; · subst h1; rw [hq2_1]; exact ⟨by norm_num, by norm_num⟩
      · rw [hq2_r j h1]; exact hq1_b j
    have hq3_2 : q3 2 = 0 := hψs_mv 2 q2 (fun j _ => hq2_b j) (by rw [hq2_r 2 (by decide), hq1_r 2 (by decide)])
    have hq3_r : ∀ j ≠ (2 : Fin 4), q3 j = q2 j := fun j hj => (hψs_oth 2 q2 j hj).1
    have hq3_b : ∀ j : Fin 4, ilo j ≤ q3 j ∧ q3 j ≤ ihi j := fun j => by
      by_cases h2 : j = 2; · subst h2; rw [hq3_2]; exact ⟨by norm_num, by norm_num⟩
      · rw [hq3_r j h2]; exact hq2_b j
    have hq4_3 : ψ q 3 = 0 :=
      hψs_mv 3 q3 (fun j _ => hq3_b j) (by rw [hq3_r 3 (by decide), hq2_r 3 (by decide), hq1_r 3 (by decide)])
    have hq4_r : ∀ j ≠ (3 : Fin 4), ψ q j = q3 j := fun j hj => (hψs_oth 3 q3 j hj).1
    ext j; fin_cases j
    · change ψ q 0 = 0; rw [hq4_r 0 (by decide), hq3_r 0 (by decide), hq2_r 0 (by decide), hq1_0]
    · change ψ q 1 = 0; rw [hq4_r 1 (by decide), hq3_r 1 (by decide), hq2_1]
    · change ψ q 2 = 0; rw [hq4_r 2 (by decide), hq3_2]
    · exact hq4_3
  let box : Set Euc4 := {z : Euc4 | ∀ j : Fin 4, -(1 / 2 : ℝ) ≤ z j ∧ z j ≤ 1 / 2}
  have hbox_cpt : IsCompact box := by
    have hsub : box ⊆ Metric.closedBall (0 : Euc4) 1 := fun z hz => by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖z‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        have hc : ∀ j : Fin 4, ‖z j‖ ^ 2 ≤ 1 / 4 := fun j => by
          rw [Real.norm_eq_abs, sq_abs]; nlinarith [(hz j).1, (hz j).2]
        linarith [hc 0, hc 1, hc 2, hc 3]
      nlinarith [norm_nonneg z]
    have hbox_eq : box = ⋂ j : Fin 4, {z : Euc4 | -(1 / 2 : ℝ) ≤ z j ∧ z j ≤ 1 / 2} := by
      ext z; simp [box]
    have hcl : IsClosed box := by
      rw [hbox_eq]
      exact isClosed_iInter fun j =>
        (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).inter
          (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) j).continuous continuous_const)
    exact (isCompact_closedBall (0 : Euc4) 1).of_isClosed_subset hcl hsub
  have hbox_b4 : box ⊆ Metric.ball (0 : Euc4) 4 := fun z hz => by
    rw [mem_ball_zero_iff]
    have hsq : ‖z‖ ^ 2 < 16 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      have hc : ∀ j : Fin 4, ‖z j‖ ^ 2 ≤ 1 / 4 := fun j => by
        rw [Real.norm_eq_abs, sq_abs]; nlinarith [(hz j).1, (hz j).2]
      linarith [hc 0, hc 1, hc 2, hc 3]
    nlinarith [norm_nonneg z]
  have hψ_out : ∀ z, z ∉ box → ψ z = z ∧ ψ.symm z = z := fun z hz => by
    have hex : ∃ j : Fin 4, z j ≤ lo j ∨ hi j ≤ z j := by
      simp only [box, Set.mem_ofPred_eq, not_forall] at hz
      obtain ⟨j, hj⟩ := hz; rw [not_and_or, not_le, not_le] at hj
      exact ⟨j, hj.imp le_of_lt le_of_lt⟩
    constructor
    · change ψs 3 (ψs 2 (ψs 1 (ψs 0 z))) = z
      rw [(hψs_out 0 z hex).1, (hψs_out 1 z hex).1, (hψs_out 2 z hex).1, (hψs_out 3 z hex).1]
    · change (ψs 0).symm ((ψs 1).symm ((ψs 2).symm ((ψs 3).symm z))) = z
      rw [(hψs_out 3 z hex).2, (hψs_out 2 z hex).2, (hψs_out 1 z hex).2, (hψs_out 0 z hex).2]
  have hψ_box : ∀ z, ψ z ∈ box ↔ z ∈ box := fun z => by
    constructor
    · intro h; by_contra hz; rw [(hψ_out z hz).1] at h; exact hz h
    · intro hz; by_contra h; have := (hψ_out (ψ z) h).2; rw [ψ.symm_apply_apply] at this; exact h (this ▸ hz)
  have hψs_box : ∀ z, ψ.symm z ∈ box ↔ z ∈ box := fun z => by
    have h := hψ_box (ψ.symm z); rw [ψ.apply_symm_apply] at h; exact h.symm
  let K_p : Set M := emb '' box
  have hemb_cont : ContinuousOn emb (Metric.ball (0 : Euc4) 4) :=
    e.continuousOn_symm.comp (by fun_prop : Continuous (fun z : Euc4 => x₀ + sc • z)).continuousOn
      fun z hz => (hemb_tgt z hz).1
  have hKp_cpt : IsCompact K_p := hbox_cpt.image_of_continuousOn (hemb_cont.mono hbox_b4)
  have hKp_sub : K_p ⊆ U := by rintro _ ⟨z, hz, rfl⟩; exact (hemb_tgt z (hbox_b4 hz)).2
  let pull : M → Euc4 := fun m => sc⁻¹ • (e m - x₀)
  have hpull_emb : ∀ z ∈ Metric.ball (0 : Euc4) 4, pull (emb z) = z := fun z hz => by
    dsimp only [pull, emb]; rw [e.right_inv (hemb_tgt z hz).1, add_sub_cancel_left,
      smul_smul, inv_mul_cancel₀ hsc_pos.ne', one_smul]
  let fwdM : M → M := fun m => if m ∈ K_p then emb (ψ (pull m)) else m
  let bwdM : M → M := fun m => if m ∈ K_p then emb (ψ.symm (pull m)) else m
  have hfwd_K : ∀ z ∈ box, fwdM (emb z) = emb (ψ z) := fun z hz => by
    simp only [fwdM, show emb z ∈ K_p from ⟨z, hz, rfl⟩, ↓reduceIte, hpull_emb z (hbox_b4 hz)]
  have hbwd_K : ∀ z ∈ box, bwdM (emb z) = emb (ψ.symm z) := fun z hz => by
    simp only [bwdM, show emb z ∈ K_p from ⟨z, hz, rfl⟩, ↓reduceIte, hpull_emb z (hbox_b4 hz)]
  have hleftM : Function.LeftInverse bwdM fwdM := fun m => by
    by_cases hm : m ∈ K_p
    · obtain ⟨z, hz, rfl⟩ := hm
      rw [hfwd_K z hz, hbwd_K (ψ z) ((hψ_box z).mpr hz), ψ.symm_apply_apply]
    · simp only [fwdM, bwdM, hm, ↓reduceIte]
  have hrightM : Function.RightInverse bwdM fwdM := fun m => by
    by_cases hm : m ∈ K_p
    · obtain ⟨z, hz, rfl⟩ := hm
      rw [hbwd_K z hz, hfwd_K (ψ.symm z) ((hψs_box z).mpr hz), ψ.apply_symm_apply]
    · simp only [fwdM, bwdM, hm, ↓reduceIte]
  let V_open : Set M := emb '' Metric.ball (0 : Euc4) 4
  have hV_open : IsOpen V_open := by
    have heq : V_open = e.symm '' Metric.ball x₀ (4 * sc) := by
      ext m; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨x₀ + sc • z, Metric.mem_ball.mpr (by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hsc_pos.le]
          have := mem_ball_zero_iff.mp hz; nlinarith), rfl⟩
      · rintro ⟨y, hy, rfl⟩
        refine ⟨sc⁻¹ • (y - x₀), mem_ball_zero_iff.mpr ?_, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsc_pos.le), inv_mul_lt_iff₀ hsc_pos]
          have : ‖y - x₀‖ < 4 * sc := by simpa [Metric.mem_ball, dist_eq_norm] using hy
          linarith
        · dsimp only [emb]; rw [smul_smul, mul_inv_cancel₀ hsc_pos.ne', one_smul, add_sub_cancel]
    rw [heq]
    have hsub : Metric.ball x₀ (4 * sc) ⊆ e.target := fun y hy =>
      (hr₀_sub (Metric.mem_ball.mpr (by
        have h1 : dist y x₀ < 4 * sc := Metric.mem_ball.mp hy
        have h2 : sc = r₀ / 4 := rfl; rw [h2] at h1; linarith))).1
    exact (e.symm.isOpen_image_iff_of_subset_source (by simpa using hsub)).mpr Metric.isOpen_ball
  have hfwd_on_V : ∀ m ∈ V_open, fwdM m = emb (ψ (pull m)) := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzb : z ∈ box
    · rw [hfwd_K z hzb, hpull_emb z hz]
    · have hnotK : emb z ∉ K_p := fun ⟨w, hw, hEq⟩ => by
        have : w = z := by have := congrArg pull hEq; rwa [hpull_emb w (hbox_b4 hw), hpull_emb z hz] at this
        exact hzb (this ▸ hw)
      simp only [fwdM, hnotK, ↓reduceIte, hpull_emb z hz, (hψ_out z hzb).1]
  have hbwd_on_V : ∀ m ∈ V_open, bwdM m = emb (ψ.symm (pull m)) := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzb : z ∈ box
    · rw [hbwd_K z hzb, hpull_emb z hz]
    · have hnotK : emb z ∉ K_p := fun ⟨w, hw, hEq⟩ => by
        have : w = z := by have := congrArg pull hEq; rwa [hpull_emb w (hbox_b4 hw), hpull_emb z hz] at this
        exact hzb (this ▸ hw)
      simp only [bwdM, hnotK, ↓reduceIte, hpull_emb z hz, (hψ_out z hzb).2]
  have hsm_conj : ∀ (g : Euc4 → Euc4), ContDiff ℝ ∞ g →
      (∀ z ∈ Metric.ball (0 : Euc4) 4, g z ∈ Metric.ball (0 : Euc4) 4) →
      ∀ m ∈ V_open, ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun w => emb (g (pull w))) m := by
    rintro g hg_cd hg_b4 _ ⟨z, hz, rfl⟩
    have hm_src : emb z ∈ e.source := e.map_target (hemb_tgt z hz).1
    have hpull_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ pull (emb z) :=
      (((contDiff_id.sub contDiff_const).const_smul sc⁻¹ :
        ContDiff ℝ ∞ fun u : Euc4 => sc⁻¹ • (u - x₀)).contMDiff.contMDiffAt.comp
        (emb z) (contMDiffAt_of_mem_maximalAtlas he_atlas hm_src))
    have hg_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ g (pull (emb z)) := hg_cd.contMDiff.contMDiffAt
    have haff_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun u : Euc4 => x₀ + sc • u) (g (pull (emb z))) :=
      (contDiff_const.add (contDiff_id.const_smul sc) :
        ContDiff ℝ ∞ fun u : Euc4 => x₀ + sc • u).contMDiff.contMDiffAt
    have hes_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm (x₀ + sc • g (pull (emb z))) :=
      (contMDiffOn_symm_of_mem_maximalAtlas he_atlas).contMDiffAt
        (e.open_target.mem_nhds (hemb_tgt _ (by rw [hpull_emb z hz]; exact hg_b4 z hz)).1)
    have h1 := haff_md.comp (emb z) (hg_md.comp (emb z) hpull_md)
    exact hes_md.comp (emb z) h1
  have hfwd_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ fwdM := fun m => by
    by_cases hm : m ∈ V_open
    · exact (hsm_conj ψ hψ_cd (fun z hz => by
        by_cases hzb : z ∈ box
        · exact hbox_b4 ((hψ_box z).mpr hzb)
        · rw [(hψ_out z hzb).1]; exact hz) m hm).congr_of_eventuallyEq
        (Filter.mem_of_superset (hV_open.mem_nhds hm) hfwd_on_V)
    · have hmK : m ∉ K_p := fun h => hm (Set.image_mono hbox_b4 h)
      exact contMDiffAt_id.congr_of_eventuallyEq
        (Filter.mem_of_superset (hKp_cpt.isClosed.isOpen_compl.mem_nhds hmK) fun w hw => by
          change (if w ∈ K_p then emb (ψ (pull w)) else w) = w
          split_ifs with h; exact absurd h hw; rfl)
  have hbwd_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ bwdM := fun m => by
    by_cases hm : m ∈ V_open
    · exact (hsm_conj ψ.symm hψ_scd (fun z hz => by
        by_cases hzb : z ∈ box
        · exact hbox_b4 ((hψs_box z).mpr hzb)
        · rw [(hψ_out z hzb).2]; exact hz) m hm).congr_of_eventuallyEq
        (Filter.mem_of_superset (hV_open.mem_nhds hm) hbwd_on_V)
    · have hmK : m ∉ K_p := fun h => hm (Set.image_mono hbox_b4 h)
      exact contMDiffAt_id.congr_of_eventuallyEq
        (Filter.mem_of_superset (hKp_cpt.isClosed.isOpen_compl.mem_nhds hmK) fun w hw => by
          change (if w ∈ K_p then emb (ψ.symm (pull w)) else w) = w
          split_ifs with h; exact absurd h hw; rfl)
  let φ : M ≃ₜ M :=
    { toFun := fwdM, invFun := bwdM, left_inv := hleftM, right_inv := hrightM,
      continuous_toFun := hfwd_sm.continuous, continuous_invFun := hbwd_sm.continuous }
  refine ⟨K_p, φ, hKp_cpt, hKp_sub, hfwd_sm, hbwd_sm,
    fun m hm => ⟨by simp [φ, fwdM, hm], by simp [φ, bwdM, hm]⟩, fun l x hEq => ?_⟩
  have hq_box : q ∈ box := fun j => ⟨by linarith [(hq_coord j).1], by linarith [(hq_coord j).2]⟩
  have hφ_q : φ (emb q) = p := by
    change fwdM (emb q) = p
    rw [hfwd_K q hq_box, hψ_q0]; dsimp only [emb]; rw [smul_zero, add_zero]; exact e.left_inv hp_src
  have hW_eq : (W l).core x = emb q := φ.injective (hEq.trans hφ_q.symm)
  exact hq_clean (Set.mem_iUnion.mpr ⟨l, hq_ball, x, hW_eq⟩)

end AmbientDiffeoTools

/-! ## Section 2: Compact Symmetric-Model Body Shield (`swarmV5SymBodySet`) -/

section SymBodyShield

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Compact body shield in `Euc4` strictly disjoint from `PlaneA ∪ PlaneB`, containing
`symModel ε η (q, w)` outside the two meridian caps `{symRadSq{A,B} ≤ 1/128}` uniformly over
all `0 < ε ≤ 1/128`, `0 ≤ η ≤ 1/256`, `‖w‖ ≤ 1`. -/
def swarmV5SymBodySet : Set Euc4 :=
  {z ∈ Metric.closedBall (0 : Euc4) 2 | 1 / 512 ≤ z 0 ^ 2 + z 1 ^ 2 ∧ 1 / 512 ≤ z 2 ^ 2 + z 3 ^ 2}

lemma isCompact_swarmV5SymBodySet : IsCompact swarmV5SymBodySet := by
  have hcl : IsClosed {z : Euc4 | 1 / 512 ≤ z 0 ^ 2 + z 1 ^ 2 ∧ 1 / 512 ≤ z 2 ^ 2 + z 3 ^ 2} :=
    (isClosed_le continuous_const
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.pow 2).add
       ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.pow 2))).inter
    (isClosed_le continuous_const
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.pow 2).add
       ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.pow 2)))
  exact (isCompact_closedBall (0 : Euc4) 2).inter_right hcl

lemma swarmV5_symBodySet_disj_planes :
    Disjoint swarmV5SymBodySet (DiffTop.PlaneA ∪ DiffTop.PlaneB) := by
  rw [Set.disjoint_left]
  rintro z ⟨_, h01, h23⟩ (⟨h2, h3⟩ | ⟨h0, h1⟩)
  · rw [h2, h3] at h23; norm_num at h23
  · rw [h0, h1] at h01; norm_num at h01

lemma swarmV5_symModel_mem_bodySet {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 128)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 256) (q : SphereS2) {w : Euc 2} (hw : ‖w‖ ≤ 1)
    (hB : 1 / 128 < symRadSqB q.1) (hA : 1 / 128 < symRadSqA q.1) :
    symModel ε η (q.1, w) ∈ swarmV5SymBodySet := by
  have hsq := sphereS2_coord_sq_sum q
  have hcl2 : symModel ε η (q.1, w) ∈ Metric.closedBall (0 : Euc4) 2 :=
    Metric.ball_subset_closedBall (symModel_norm_lt_two_of_le hε0 (by linarith) hη0 (by linarith) q (by linarith))
  have hdiff : ∀ i : Fin 4, |symModel ε η (q.1, w) i - symCore ε q.1 i| ≤ 3 / 256 := fun i => by
    have h0 := swarmV5_symModel_coord_diff (ε := ε) (η := 4 * η) (by linarith) (by linarith) q hw i
    have heq : symModel ε η (q.1, w) i - symCore ε q.1 i =
        (1 / 4 : ℝ) * (symModel ε (4 * η) (q.1, w) i - symCore ε q.1 i) := by
      simp [symModel]; ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]; linarith
  have hpert : ∀ a b a' b' : ℝ, (1 / 128 : ℝ) ≤ a ^ 2 + b ^ 2 →
      |a' - a| ≤ 3 / 256 → |b' - b| ≤ 3 / 256 → (1 / 512 : ℝ) ≤ a' ^ 2 + b' ^ 2 := by
    intro a b a' b' hge hda hdb
    have hd1 := abs_le.mp hda; have hd2 := abs_le.mp hdb
    have hs1 : (a' - a) ^ 2 ≤ (3 / 256 : ℝ) ^ 2 := by nlinarith only [hd1.1, hd1.2]
    have hs2 : (b' - b) ^ 2 ≤ (3 / 256 : ℝ) ^ 2 := by nlinarith only [hd2.1, hd2.2]
    nlinarith only [hge, hs1, hs2, sq_nonneg (a - 2 * a'), sq_nonneg (b - 2 * b'),
      sq_nonneg (a' + (a' - a)), sq_nonneg (b' + (b' - b))]
  have hcore_ge : (1 / 128 : ℝ) ≤ symCore ε q.1 0 ^ 2 + symCore ε q.1 1 ^ 2 ∧
      (1 / 128 : ℝ) ≤ symCore ε q.1 2 ^ 2 + symCore ε q.1 3 ^ 2 := by
    by_cases hz78 : 7 / 8 ≤ |q.1 2|
    · have hB1z : symB1 (q.1 2) = 1 := symB1_eq_one (by linarith : 13 / 16 ≤ |q.1 2|)
      have hB2z : symB2 (q.1 2) = 1 := symB2_eq_one hz78
      have hy_sm : |q.1 1| < 23 / 32 := sphereS2_y_small_of_z_ge (by linarith)
      have hB1y : symB1 (q.1 1) = 0 := symB1_eq_zero (by linarith : |q.1 1| ≤ 3 / 4)
      have hB2y : symB2 (q.1 1) = 0 := symB2_eq_zero (by linarith : |q.1 1| ≤ 13 / 16)
      have hax : symAxisB (q.1 2) = 0 := by simp [symAxisB, hB2z]
      have hrad : q.1 0 ^ 2 + q.1 1 ^ 2 = symRadSqB q.1 := by simp [symRadSqB, hax]
      constructor
      · have hc0 : symCore ε q.1 0 = -1 := by simp [symCore, hB1z]
        rw [hc0]; nlinarith [sq_nonneg (symCore ε q.1 1)]
      · have hc2 : symCore ε q.1 2 = q.1 0 := by simp [symCore, hB1y]
        have hc3 : symCore ε q.1 3 = q.1 1 := by simp [symCore, hB2y]
        rw [hc2, hc3, hrad]; linarith
    · push Not at hz78
      by_cases hy78 : 7 / 8 ≤ |q.1 1|
      · have hB1y : symB1 (q.1 1) = 1 := symB1_eq_one (by linarith : 13 / 16 ≤ |q.1 1|)
        have hB2y : symB2 (q.1 1) = 1 := symB2_eq_one hy78
        have hz_sm : |q.1 2| < 23 / 32 := sphereS2_z_small_of_y_ge (by linarith)
        have hB1z : symB1 (q.1 2) = 0 := symB1_eq_zero (by linarith : |q.1 2| ≤ 3 / 4)
        have hB2z : symB2 (q.1 2) = 0 := symB2_eq_zero (by linarith : |q.1 2| ≤ 13 / 16)
        have hax : symAxisA (q.1 1) = 0 := by simp [symAxisA, hB2y]
        have hrad : q.1 0 ^ 2 + q.1 2 ^ 2 = symRadSqA q.1 := by simp [symRadSqA, hax]
        constructor
        · have hc0 : symCore ε q.1 0 = q.1 0 := by simp [symCore, hB1z]
          have hc1 : symCore ε q.1 1 = q.1 2 := by simp [symCore, hB2z]
          rw [hc0, hc1, hrad]; linarith
        · have hc2 : symCore ε q.1 2 = -1 := by simp [symCore, hB1y]
          rw [hc2]; nlinarith [sq_nonneg (symCore ε q.1 3)]
      · push Not at hy78
        by_cases hz13 : 13 / 16 < |q.1 2|
        · have hc0 : symCore ε q.1 0 = -1 := by simp [symCore, symB1_eq_one hz13.le]
          have hy_sm : |q.1 1| < 23 / 32 := sphereS2_y_small_of_z_ge (by linarith)
          have hc2 : symCore ε q.1 2 = q.1 0 := by simp [symCore, symB1_eq_zero (by linarith : |q.1 1| ≤ 3 / 4)]
          have hc3 : symCore ε q.1 3 = q.1 1 := by simp [symCore, symB2_eq_zero (by linarith : |q.1 1| ≤ 13 / 16)]
          have hz_sq : q.1 2 ^ 2 < (7 / 8 : ℝ) ^ 2 := by rw [← sq_abs (q.1 2)]; nlinarith only [hz78, abs_nonneg (q.1 2)]
          rw [hc0, hc2, hc3]; exact ⟨by nlinarith [sq_nonneg (symCore ε q.1 1)], by linarith only [hsq, hz_sq]⟩
        · push Not at hz13
          by_cases hy13 : 13 / 16 < |q.1 1|
          · have hc2 : symCore ε q.1 2 = -1 := by simp [symCore, symB1_eq_one hy13.le]
            have hz_sm : |q.1 2| < 23 / 32 := sphereS2_z_small_of_y_ge (by linarith)
            have hc0 : symCore ε q.1 0 = q.1 0 := by simp [symCore, symB1_eq_zero (by linarith : |q.1 2| ≤ 3 / 4)]
            have hc1 : symCore ε q.1 1 = q.1 2 := by simp [symCore, symB2_eq_zero (by linarith : |q.1 2| ≤ 13 / 16)]
            have hy_sq : q.1 1 ^ 2 < (7 / 8 : ℝ) ^ 2 := by rw [← sq_abs (q.1 1)]; nlinarith only [hy78, abs_nonneg (q.1 1)]
            rw [hc0, hc1, hc2]; exact ⟨by linarith only [hsq, hy_sq], by nlinarith [sq_nonneg (symCore ε q.1 3)]⟩
          · push Not at hy13
            have hc1 : symCore ε q.1 1 = q.1 2 := by simp [symCore, symB2_eq_zero hz13]
            have hc3 : symCore ε q.1 3 = q.1 1 := by simp [symCore, symB2_eq_zero hy13]
            by_cases hz34 : 3 / 4 ≤ |q.1 2|
            · have hy_sm : |q.1 1| < 23 / 32 := sphereS2_y_small_of_z_ge (by linarith)
              have hc2 : symCore ε q.1 2 = q.1 0 := by simp [symCore, symB1_eq_zero (by linarith : |q.1 1| ≤ 3 / 4)]
              have hz_sq_lo : (3 / 4 : ℝ) ^ 2 ≤ q.1 2 ^ 2 := by rw [← sq_abs (q.1 2)]; nlinarith only [hz34, abs_nonneg (q.1 2)]
              have hz_sq_hi : q.1 2 ^ 2 ≤ (13 / 16 : ℝ) ^ 2 := by rw [← sq_abs (q.1 2)]; nlinarith only [hz13, abs_nonneg (q.1 2)]
              rw [hc1, hc2, hc3]; exact ⟨by nlinarith [sq_nonneg (symCore ε q.1 0)], by linarith only [hsq, hz_sq_hi]⟩
            · push Not at hz34
              by_cases hy34 : 3 / 4 ≤ |q.1 1|
              · have hz_sm : |q.1 2| < 23 / 32 := sphereS2_z_small_of_y_ge (by linarith)
                have hc0 : symCore ε q.1 0 = q.1 0 := by simp [symCore, symB1_eq_zero (by linarith : |q.1 2| ≤ 3 / 4)]
                have hy_sq_lo : (3 / 4 : ℝ) ^ 2 ≤ q.1 1 ^ 2 := by rw [← sq_abs (q.1 1)]; nlinarith only [hy34, abs_nonneg (q.1 1)]
                have hy_sq_hi : q.1 1 ^ 2 ≤ (13 / 16 : ℝ) ^ 2 := by rw [← sq_abs (q.1 1)]; nlinarith only [hy13, abs_nonneg (q.1 1)]
                rw [hc0, hc1, hc3]; exact ⟨by linarith only [hsq, hy_sq_hi], by nlinarith [sq_nonneg (symCore ε q.1 2)]⟩
              · push Not at hy34
                have hc0 : symCore ε q.1 0 = q.1 0 := by simp [symCore, symB1_eq_zero hz34.le]
                have hc2 : symCore ε q.1 2 = q.1 0 := by simp [symCore, symB1_eq_zero hy34.le]
                have hy_sq : q.1 1 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs (q.1 1)]; nlinarith only [hy34, abs_nonneg (q.1 1)]
                have hz_sq : q.1 2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs (q.1 2)]; nlinarith only [hz34, abs_nonneg (q.1 2)]
                rw [hc0, hc1, hc2, hc3]; exact ⟨by linarith only [hsq, hy_sq], by linarith only [hsq, hz_sq]⟩
  exact ⟨hcl2, hpert _ _ _ _ hcore_ge.1 (hdiff 0) (hdiff 1), hpert _ _ _ _ hcore_ge.2 (hdiff 2) (hdiff 3)⟩

lemma swarmV5_slipSymBody_disj_obs
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (m : B.S3.S.κ) :
    Disjoint ((B.slipChart m).chart.scaledEmbed '' swarmV5SymBodySet)
      (stage3WhitneyObstacle P B.S3.S.F') := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hobs
  exact Set.disjoint_left.mp swarmV5_symBodySet_disj_planes hz
    (B.hslip_clean m z (Metric.closedBall_subset_closedBall (by norm_num) hz.1) hobs)

end SymBodyShield

end Poincare4DModern.Core
