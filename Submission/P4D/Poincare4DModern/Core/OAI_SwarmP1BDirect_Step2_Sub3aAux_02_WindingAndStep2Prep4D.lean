import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_Sub3aAux_01_TowerAndBlend4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Seam_BalancedDual4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_BodyClear4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_Stage6Gauge4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_PushDownGlue4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2B — Sublemma 3a Aux 02: Outlet Local Diffeos, `flipV` + Winding Extraction, and Pre-Wired Step 2 Closure
(`OAI_SwarmP1BDirect_Step2_Sub3aAux_02_WindingAndStep2Prep4D`)

Zero-overlap helper & pre-wiring module completing all non-Rodrigues plumbing for
`P1BDirectV2Step2B_Sub3a_RodriguesBoundaryTwist` and `P1BDirectV2Step2`:
1. **Local open diffeomorphisms around `attachingCircle`**:
   - `p1bStep2_diffeoOn_attachingCircle_localDiffeo` (generic `DiffeoOn f attachingCircle` composed
     with a smooth open embedding `Φ : W ⊆ complexTwoSpace → M`),
   - `p1bStep2_untwisted_outlet_localDiffeo` (for untwisted Stage-6 `.second` outlet `twist = 1`),
   - `p1bStep2_twisted_outlet_localDiffeo` (for `TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary t').chart`).
2. **`flipV` positive-det alignment + integer winding `m_t : ℤ` + smooth angle lift `θ₀` + blend**:
   - `p1bStep2_orient_and_extract_winding` (wires `l4Seam_flipV_positive_det` +
     `l4Seam_annulus_angleLift_with_winding` on any collar-regular `SmoothCap4D`),
   - `p1bStep2_bc_orient_and_blend_to_rotW` (one-stop preparation of `BC : P1BStep2BalancedBodyClearCap`
     into `(w, a₁, a₄, R₃, ε_bl, G_bl, b', D')` ready for direct Rodrigues splicing!).
3. **Pre-wired Step 2B / Step 2 closure theorems** (combining ALREADY-CLOSED `Sub1`, `Sub2`, `Sub3b`,
   `Sub4` so `P1BDirectV2Step2` closes in 1 line the instant `Sub3a` compiles!):
   - `swarm_p1b_2B_sublemmas_of_sub3a`
   - `swarm_p1b_2B_of_sub3a`
   - `swarm_p1b_step2Extra_of_sub3a`
   - `swarm_p1b_step2_of_sub3a`

Zero `sorry`, zero `admit`, zero custom axioms, zero unsafe/partial, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

/-! ## Section 1 — Local Open Diffeomorphisms Around `attachingCircle` -/

section OutletLocalDiffeo

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma p1bStep2_localDiffeoAt_bij_fderiv {f : complexTwoSpace → complexTwoSpace}
    {x : complexTwoSpace} (hf : LocalDiffeoAt f x) :
    Function.Bijective (fderiv ℝ f x) := by
  obtain ⟨g, hg⟩ := hf.inverseGerms
  have hdf : DifferentiableAt ℝ f x := hf.smoothAt.contDiffAt.differentiableAt (by simp)
  have hdg : DifferentiableAt ℝ g (f x) := hg.inverseSmoothAt.contDiffAt.differentiableAt (by simp)
  have hcomp := (hdg.hasFDerivAt.comp x hdf.hasFDerivAt).congr_of_eventuallyEq hg.leftInverseNear.symm
  have hfd : (fderiv ℝ g (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ complexTwoSpace :=
    hcomp.fderiv.symm.trans fderiv_id
  have hinj : Injective (fderiv ℝ f x) := fun a b hab => by
    have ha := congrArg (fun L : complexTwoSpace →L[ℝ] complexTwoSpace => L a) hfd
    have hb := congrArg (fun L : complexTwoSpace →L[ℝ] complexTwoSpace => L b) hfd
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    exact ha.symm.trans ((congrArg _ hab).trans hb)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Given any `DiffeoOn f attachingCircle` mapping `attachingCircle` into an open domain `W`
of a smooth regular injective map `Φ : complexTwoSpace → M`, produces a two-sided smooth open
diffeomorphism `(U_col, V_col, Φ_inv)` of `Φ ∘ f ∘ complexTwoToEuc4CLE_A8.symm` containing an
explicit product annulus `{d_c < ‖u‖ < R_c ∧ ‖v‖ < ε_c}` (`0 < d_c < 1 < R_c`, `0 < ε_c`). -/
theorem p1bStep2_diffeoOn_attachingCircle_localDiffeo
    {f : complexTwoSpace → complexTwoSpace} {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hf : DiffeoOn f attachingCircle) (hW_o : IsOpen W) (hf_sub : f '' attachingCircle ⊆ W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z))
    (hΦ_inj : InjOn Φ W) :
    let Ψ : Euc4 → M := Φ ∘ f ∘ complexTwoToEuc4CLE_A8.symm
    ∃ (U_col : Set Euc4) (V_col : Set M) (Φ_inv : M → Euc4) (d_c R_c ε_c : ℝ),
      IsOpen U_col ∧ IsOpen V_col ∧
      0 < d_c ∧ d_c < 1 ∧ 1 < R_c ∧ 0 < ε_c ∧
      {q : Euc4 | d_c < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R_c ∧
        ‖(euc4ToEuc2Prod q).2‖ < ε_c} ⊆ U_col ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_col ∧
      (∀ q ∈ U_col, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ q) ∘ Ψ) q)) ∧
      MapsTo Ψ U_col V_col ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col ∧
      (∀ q ∈ U_col, Φ_inv (Ψ q) = q) ∧
      (∀ y ∈ V_col, Ψ (Φ_inv y) = y) := by
  intro Ψ
  obtain ⟨O_f, hOf_o, hatt_Of, hOf_dif⟩ := hf.extends_to_open isCompact_attachingCircle
  have hf_cd_Of : ContDiffOn ℝ ∞ f O_f := fun x hx =>
    (hOf_dif.localDiffeoAt x hx).smoothAt.contDiffAt.contDiffWithinAt
  let O_c : Set complexTwoSpace := O_f ∩ f ⁻¹' W
  have hOc_o : IsOpen O_c := hf_cd_Of.continuousOn.isOpen_inter_preimage hOf_o hW_o
  have hatt_Oc : attachingCircle ⊆ O_c := fun x hx => ⟨hatt_Of hx, hf_sub ⟨x, hx, rfl⟩⟩
  let U₀ : Set Euc4 := complexTwoToEuc4CLE_A8.symm ⁻¹' O_c
  have hU₀_o : IsOpen U₀ := hOc_o.preimage complexTwoToEuc4CLE_A8.symm.continuous
  let K_s : Set Euc4 := euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)})
  have hKs_cpt : IsCompact K_s :=
    ((isCompact_sphere (0 : Euc2) 1).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hKs_att : ∀ q ∈ K_s, complexTwoToEuc4CLE_A8.symm q ∈ attachingCircle := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hv0 : v = 0 := hv; subst hv0
    refine ⟨⟨complexToEuc2CLE_A8.symm u, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, complexToEuc2CLE_A8_symm_norm]
      exact mem_sphere_zero_iff_norm.mp hu
    · apply Prod.ext <;> simp [circleInPlane, complexTwoToEuc4CLE_A8]
  have hKs_U₀ : K_s ⊆ U₀ := fun q hq => hatt_Oc (hKs_att q hq)
  have hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U₀ :=
    hΦ_cd.comp ((hf_cd_Of.mono inter_subset_left).contMDiffOn.comp
      complexTwoToEuc4CLE_A8.symm.contDiff.contMDiff.contMDiffOn (fun _ h => h))
      (fun _ h => h.2)
  have hΨ_bij : ∀ q ∈ U₀, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ q) ∘ Ψ) q) := by
    intro q hq
    let x := complexTwoToEuc4CLE_A8.symm q
    have h1 : DifferentiableAt ℝ (chartAt Euc4 (Φ (f x)) ∘ Φ) (f x) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
          (mem_chart_source Euc4 _))).comp _ (hΦ_cd.contMDiffAt (hW_o.mem_nhds hq.2)))).differentiableAt
        (by simp)
    have h2 : DifferentiableAt ℝ f x :=
      (hOf_dif.localDiffeoAt x hq.1).smoothAt.contDiffAt.differentiableAt (by simp)
    have hch := (h1.hasFDerivAt.comp x h2.hasFDerivAt).comp q
      complexTwoToEuc4CLE_A8.symm.hasFDerivAt
    change Function.Bijective
      (fderiv ℝ (((chartAt Euc4 (Φ (f x)) ∘ Φ) ∘ f) ∘ ⇑complexTwoToEuc4CLE_A8.symm) q)
    rw [hch.fderiv]
    exact ((hΦ_bij (f x) hq.2).comp (p1bStep2_localDiffeoAt_bij_fderiv
      (hOf_dif.localDiffeoAt x hq.1))).comp complexTwoToEuc4CLE_A8.symm.bijective
  have hΨ_inj : InjOn Ψ K_s := fun q₁ hq₁ q₂ hq₂ heq =>
    complexTwoToEuc4CLE_A8.symm.injective
      (hOf_dif.injOn (hKs_U₀ hq₁).1 (hKs_U₀ hq₂).1
        (hΦ_inj (hKs_U₀ hq₁).2 (hKs_U₀ hq₂).2 heq))
  obtain ⟨U_col, Φ_inv, hUcol_o, hKs_Ucol, hUcol_sub, _, hVcol_o, hΦinv_cd, hleft, hright⟩ :=
    exists_open_diffeo_of_compact_injOn hU₀_o hKs_cpt hKs_U₀ hΨ_cd hΨ_bij hΨ_inj
  obtain ⟨η, hη_pos, hη_sub⟩ := hKs_cpt.exists_thickening_subset_open hUcol_o hKs_Ucol
  let δ : ℝ := min (1 / 2) (η / 3)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_lt_eta : 2 * δ < η := by linarith [min_le_right (1 / 2 : ℝ) (η / 3)]
  refine ⟨U_col, Ψ '' U_col, Φ_inv, 1 - δ, 1 + δ, δ, hUcol_o, hVcol_o,
    by linarith, by linarith, by linarith, hδ_pos, ?_, hΨ_cd.mono hUcol_sub,
    fun q hq => hΨ_bij q (hUcol_sub hq), mapsTo_image Ψ U_col, hΦinv_cd, hleft, hright⟩
  intro q ⟨hlo, hhi, hv⟩
  let u := (euc4ToEuc2Prod q).1
  have hu_pos : 0 < ‖u‖ := by linarith
  let u₀ : Euc2 := ‖u‖⁻¹ • u
  have hu₀_sph : u₀ ∈ Metric.sphere (0 : Euc2) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu_pos.ne']
  apply hη_sub
  refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u₀, 0),
    ⟨(u₀, 0), ⟨hu₀_sph, rfl⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm, ← euc2ProdToEuc4_euc4ToEuc2Prod q]
  have hsub_u : ‖u - u₀‖ < δ := by
    have heq : u - u₀ = (‖u‖ - 1) • u₀ := by
      rw [sub_smul, one_smul]; dsimp only [u₀]; rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
    rw [heq, norm_smul, mem_sphere_zero_iff_norm.mp hu₀_sph, mul_one, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have h4 := norm_euc2ProdToEuc4_sub_le u (euc4ToEuc2Prod q).2 u₀ 0
  rw [sub_zero] at h4
  linarith

/-- Local open diffeomorphism for the untwisted (`twist = 1`) Stage-6 `.second` outlet chart at
terminal index `t` of `E : P1BDirectRerootedSixLevelExtra D H5 k`. -/
theorem p1bStep2_untwisted_outlet_localDiffeo
    {ε : ControlRadius} [SecondCountableTopology M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {k : OG.κ} (E : P1BDirectRerootedSixLevelExtra D H5 k)
    (t : E.T6.tower.Terminal) :
    let sp := p1bStep2_terminalStage6Site E t
    let st := E.stage6 sp.1
    let Φ₀ : Euc4 → M :=
      E.T6.Φ ∘ st.surface.chart ∘ st.surface.sites.outletChart sp.2.1 .second 1 ∘
        complexTwoToEuc4CLE_A8.symm
    ∃ (U₀ : Set Euc4) (V₀ : Set M) (Φ₀_inv : M → Euc4) (d₀ R₀ ε₀ : ℝ),
      IsOpen U₀ ∧ IsOpen V₀ ∧
      0 < d₀ ∧ d₀ < 1 ∧ 1 < R₀ ∧ 0 < ε₀ ∧
      {q : Euc4 | d₀ < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R₀ ∧
        ‖(euc4ToEuc2Prod q).2‖ < ε₀} ⊆ U₀ ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ₀ U₀ ∧
      (∀ q ∈ U₀, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ₀ q) ∘ Φ₀) q)) ∧
      MapsTo Φ₀ U₀ V₀ ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ₀_inv V₀ ∧
      (∀ q ∈ U₀, Φ₀_inv (Φ₀ q) = q) ∧
      (∀ y ∈ V₀, Φ₀ (Φ₀_inv y) = y) := by
  intro sp st Φ₀
  let f : complexTwoSpace → complexTwoSpace :=
    st.surface.chart ∘ st.surface.sites.outletChart sp.2.1 .second 1
  have hf_dif : DiffeoOn f attachingCircle :=
    (st.surface.sites.outletChart_diffeoOn .second sp.2.2
      (fun x => SmoothAt.const x (1 : unitCircle))).join
      st.surface.diffeoOn (st.surface.sites.outletChart_maps .second sp.2.2)
  have hf_sub : f '' attachingCircle ⊆ E.T6.W := by
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    have hmem : f (circleInPlane u) ∈ (E.T6.tower.terminalBoundary t).support := by
      rw [p1bStep2_terminalBoundary_eq_stage6_outgoing E t]
      refine ⟨circleInPlane u, circleInPlane_attachingCircle u, ?_⟩
      change st.surface.chart (st.surface.sites.outletChart sp.2.1 .second _ (circleInPlane u)) =
        st.surface.chart (st.surface.sites.outletChart sp.2.1 .second 1 (circleInPlane u))
      simp [HandleSites.outletChart_on_circle]
    exact E.T6.base_sub (Or.inl (E.T6.tower.outlet_subset t hmem))
  exact p1bStep2_diffeoOn_attachingCircle_localDiffeo hf_dif E.T6.openW hf_sub
    E.T6.smooth E.T6.regular E.T6.injective

/-- Local open diffeomorphism for the twisted terminal outlet chart
`TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary t').chart ∘ complexTwoToEuc4CLE_A8.symm`. -/
theorem p1bStep2_twisted_outlet_localDiffeo
    {ε : ControlRadius} [SecondCountableTopology M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {k : OG.κ} {ER : P1BDirectRerootedSixLevelRim D H5 k}
    {m : ER.extra.B_tower.Terminal → ScaledDisk → ℤ}
    (TW : P1BStep2TwistedSixLevel D H5 ER m)
    (t' : TW.T6_tw.tower.Terminal) :
    let Ψ : Euc4 → M :=
      TW.T6_tw.Φ ∘ (TW.T6_tw.tower.terminalBoundary t').chart ∘ complexTwoToEuc4CLE_A8.symm
    ∃ (U_col : Set Euc4) (V_col : Set M) (Φ_inv : M → Euc4) (d_c R_c ε_c : ℝ),
      IsOpen U_col ∧ IsOpen V_col ∧
      0 < d_c ∧ d_c < 1 ∧ 1 < R_c ∧ 0 < ε_c ∧
      {q : Euc4 | d_c < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R_c ∧
        ‖(euc4ToEuc2Prod q).2‖ < ε_c} ⊆ U_col ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_col ∧
      (∀ q ∈ U_col, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ q) ∘ Ψ) q)) ∧
      MapsTo Ψ U_col V_col ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col ∧
      (∀ q ∈ U_col, Φ_inv (Ψ q) = q) ∧
      (∀ y ∈ V_col, Ψ (Φ_inv y) = y) :=
  p1bStep2_diffeoOn_attachingCircle_localDiffeo
    (TW.T6_tw.tower.terminalBoundary t').diffeoOn
    TW.T6_tw.openW
    ((TW.T6_tw.tower.outlet_subset t').trans (subset_union_left.trans TW.T6_tw.base_sub))
    TW.T6_tw.smooth TW.T6_tw.regular TW.T6_tw.injective

end OutletLocalDiffeo

/-! ## Section 2 — `flipV` Positive-Det Alignment, Integer Winding `m_t`, and Collar Blend -/

section WindingAndBlend

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Given a collar-matching, collar-regular `SmoothCap4D b` and a local open diffeomorphism
`(U₀, V₀, Φ₀, Φ₀_inv)` on `{d < ‖u‖ < R ∧ ‖v‖ < ε₀}`, aligns normal-block orientation via
`l4Seam_flipV_positive_det` (`D` or `D.flipV`) and extracts the exact integer winding degree
`w : ℤ` and smooth angle lift `θ₀` on a sub-annulus `{d' < ‖u‖ < R'}` (`d ≤ d' < 1 < R' ≤ R`). -/
theorem p1bStep2_orient_and_extract_winding
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} (D : SmoothCap4D b)
    {U₀ : Set Euc4} {V₀ : Set M} {Φ₀ : Euc4 → M} {Φ₀_inv : M → Euc4}
    (hU₀_o : IsOpen U₀) (hV₀_o : IsOpen V₀)
    {d R ε₀ : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hR1 : 1 < R) (hε₀ : 0 < ε₀)
    (hAnn_sub_U₀ : {q : Euc4 | d < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R ∧
      ‖(euc4ToEuc2Prod q).2‖ < ε₀} ⊆ U₀)
    (hΦ₀_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ₀ U₀)
    (hΦ₀_maps : MapsTo Φ₀ U₀ V₀)
    (hΦ₀inv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ₀_inv V₀)
    (hΦ₀_left : ∀ q ∈ U₀, Φ₀_inv (Φ₀ q) = q)
    (hΦ₀_right : ∀ y ∈ V₀, Φ₀ (Φ₀_inv y) = y)
    (hCore_match : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
      D.disc.extMap (euc2ProdToEuc4 (u, 0)) = Φ₀ (euc2ProdToEuc4 (u, 0)))
    (hCol_reg : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ D.disc.extMap)
          (euc2ProdToEuc4 (u, 0)))) :
    ∃ (w : ℤ) (d' R' : ℝ) (b' : FramedDiskBoundary M K_obs) (D' : SmoothCap4D b') (θ₀ : Euc2 → ℝ),
      d ≤ d' ∧ d' < 1 ∧ 1 < R' ∧ R' ≤ R ∧
      discCoreMap4D D'.disc = discCoreMap4D D.disc ∧
      range D'.disc.core = range D.disc.core ∧
      range D'.disc.framing = range D.disc.framing ∧
      (∀ u : Euc2, d' < ‖u‖ → ‖u‖ < R' →
        0 < LinearMap.det
          (normalBlock4D_A8 (fderiv ℝ (Φ₀_inv ∘ D'.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap) ∧
      ContDiffOn ℝ ∞ θ₀ {u : Euc2 | d' < ‖u‖ ∧ ‖u‖ < R'} ∧
      (∀ u : Euc2, d' < ‖u‖ → ‖u‖ < R' →
        let v₀ := l4Disk_complexMulCLM
          (OAIBridge.circlePow (-w) (radialDirection (complexToEuc2CLE_A8.symm u))).val
          (normalBlock4D_A8 (fderiv ℝ (Φ₀_inv ∘ D'.disc.extMap) (euc2ProdToEuc4 (u, 0)))
            (euc2BasisFun 0))
        Real.cos (θ₀ u) = v₀ 0 / Real.sqrt (v₀ 0 ^ 2 + v₀ 1 ^ 2) ∧
        Real.sin (θ₀ u) = v₀ 1 / Real.sqrt (v₀ 0 ^ 2 + v₀ 1 ^ 2)) := by
  have hMaps (u : Euc2) (h1 : d < ‖u‖) (h2 : ‖u‖ < R) :
      D.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V₀ := by
    rw [hCore_match u h1 h2]
    exact hΦ₀_maps (hAnn_sub_U₀ ⟨by simpa using h1, by simpa using h2, by simpa using hε₀⟩)
  have hDet_ne (u : Euc2) (h1 : d < ‖u‖) (h2 : ‖u‖ < R) :
      LinearMap.det
        (normalBlock4D_A8 (fderiv ℝ (Φ₀_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap ≠ 0 := by
    let H := Φ₀_inv ∘ D.disc.extMap
    let y := D.disc.extMap (euc2ProdToEuc4 (u, 0))
    have hyV : y ∈ V₀ := hMaps u h1 h2
    have hH_at : DifferentiableAt ℝ H (euc2ProdToEuc4 (u, 0)) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((hΦ₀inv_cd.contMDiffAt (hV₀_o.mem_nhds hyV)).comp _
          D.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hH_tan (v : Euc2) :
        fderiv ℝ H (euc2ProdToEuc4 (u, 0)) (euc2ProdToEuc4 (v, 0)) = euc2ProdToEuc4 (v, 0) := by
      let incl : Euc2 →L[ℝ] Euc4 :=
        euc2ProdToEuc4CLE_A8.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2)
      have hev : (H ∘ incl) =ᶠ[𝓝 u] incl := Filter.eventually_of_mem
        (((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨h1, h2⟩)
        fun x hx => by
          change Φ₀_inv (D.disc.extMap (euc2ProdToEuc4 (x, 0))) = euc2ProdToEuc4 (x, 0)
          rw [hCore_match x hx.1 hx.2]
          exact hΦ₀_left _ (hAnn_sub_U₀ ⟨by simpa using hx.1, by simpa using hx.2, by simpa using hε₀⟩)
      have hfd := (hH_at.hasFDerivAt.comp u incl.hasFDerivAt).congr_of_eventuallyEq hev.symm
      exact congrArg (fun L : Euc2 →L[ℝ] Euc4 => L v) (hfd.fderiv.symm.trans incl.fderiv)
    let ey := chartAt Euc4 y
    have hey_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) y
    have hinv_ey_cd : ContDiffAt ℝ ∞ (Φ₀_inv ∘ ey.symm) (ey y) := by
      have h1' : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ₀_inv (ey.symm (ey y)) := by
        rw [ey.left_inv (mem_chart_source Euc4 y)]; exact hΦ₀inv_cd.contMDiffAt (hV₀_o.mem_nhds hyV)
      have h2' := (contMDiffOn_symm_of_mem_maximalAtlas hey_max).contMDiffAt
        (ey.open_target.mem_nhds (ey.map_source (mem_chart_source Euc4 y)))
      exact contMDiffAt_iff_contDiffAt.mp (h1'.comp (ey y) h2')
    have hinv_ey_bij : Function.Bijective (fderiv ℝ (Φ₀_inv ∘ ey.symm) (ey y)) := by
      have hqU : Φ₀_inv y ∈ U₀ := by
        change Φ₀_inv (D.disc.extMap (euc2ProdToEuc4 (u, 0))) ∈ U₀
        rw [hCore_match u h1 h2, hΦ₀_left _
          (hAnn_sub_U₀ ⟨by simpa using h1, by simpa using h2, by simpa using hε₀⟩)]
        exact hAnn_sub_U₀ ⟨by simpa using h1, by simpa using h2, by simpa using hε₀⟩
      have hev_id : ((ey ∘ Φ₀) ∘ (Φ₀_inv ∘ ey.symm)) =ᶠ[𝓝 (ey y)] id := by
        have hO : IsOpen (ey.target ∩ ey.symm ⁻¹' (V₀ ∩ ey.source)) :=
          ey.continuousOn_symm.isOpen_inter_preimage ey.open_target (hV₀_o.inter ey.open_source)
        filter_upwards [hO.mem_nhds ⟨ey.map_source (mem_chart_source Euc4 y), by
          rw [mem_preimage, ey.left_inv (mem_chart_source Euc4 y)]
          exact ⟨hyV, mem_chart_source Euc4 y⟩⟩] with z hz
        change ey (Φ₀ (Φ₀_inv (ey.symm z))) = z
        rw [hΦ₀_right _ hz.2.1, ey.right_inv hz.1]
      have hΦ_ey_cd : ContDiffAt ℝ ∞ (ey ∘ Φ₀) (Φ₀_inv y) := by
        have h1' : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ey (Φ₀ (Φ₀_inv y)) := by
          rw [hΦ₀_right y hyV]; exact contMDiffAt_of_mem_maximalAtlas hey_max (mem_chart_source Euc4 y)
        exact contMDiffAt_iff_contDiffAt.mp (h1'.comp _ (hΦ₀_cd.contMDiffAt (hU₀_o.mem_nhds hqU)))
      have hpt : (Φ₀_inv ∘ ey.symm) (ey y) = Φ₀_inv y := by
        change Φ₀_inv (ey.symm (ey y)) = Φ₀_inv y; rw [ey.left_inv (mem_chart_source Euc4 y)]
      have hΦ_fd : HasFDerivAt (ey ∘ Φ₀) (fderiv ℝ (ey ∘ Φ₀) ((Φ₀_inv ∘ ey.symm) (ey y)))
          ((Φ₀_inv ∘ ey.symm) (ey y)) := by
        rw [hpt]; exact (hΦ_ey_cd.differentiableAt (by simp)).hasFDerivAt
      have hfd := ((hΦ_fd.comp (ey y)
        (hinv_ey_cd.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
        hev_id.symm).fderiv.symm.trans fderiv_id
      have hinj : Injective (fderiv ℝ (Φ₀_inv ∘ ey.symm) (ey y)) := fun a b hab => by
        have ha := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T a) hfd
        have hb := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T b) hfd
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
        exact ha.symm.trans ((congrArg _ hab).trans hb)
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hev_H : H =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))] (Φ₀_inv ∘ ey.symm) ∘ (ey ∘ D.disc.extMap) := by
      filter_upwards [D.disc.contMDiff_extMap.continuous.continuousAt.preimage_mem_nhds
        (ey.open_source.mem_nhds (mem_chart_source Euc4 y))] with z hz
      change Φ₀_inv (D.disc.extMap z) = Φ₀_inv (ey.symm (ey (D.disc.extMap z)))
      rw [ey.left_inv hz]
    have hD_ey_cd : ContDiffAt ℝ ∞ (ey ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)) :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas hey_max (mem_chart_source Euc4 y)).comp _
          D.disc.contMDiff_extMap.contMDiffAt)
    have hch := (hinv_ey_cd.differentiableAt (by simp)).hasFDerivAt.comp (euc2ProdToEuc4 (u, 0))
        (hD_ey_cd.differentiableAt (by simp)).hasFDerivAt
    have hch' := hch.congr_of_eventuallyEq hev_H
    have hH_bij : Function.Bijective (fderiv ℝ H (euc2ProdToEuc4 (u, 0))) := by
      rw [hch'.fderiv]; exact hinv_ey_bij.comp (hCol_reg u h1 h2)
    rw [← det_blockUpper_euc4_A8 _ hH_tan, ← bijective_iff_det_ne_zero_A8]
    exact hH_bij
  obtain ⟨b', D', hCore_eq, hRng_core, hRng_fr, hDet_pos⟩ :=
    l4Seam_flipV_positive_det D hV₀_o hΦ₀inv_cd hd0 hd1 hR1 hMaps hDet_ne
  let F : Euc2 → Euc2 := fun u =>
    normalBlock4D_A8 (fderiv ℝ (Φ₀_inv ∘ D'.disc.extMap) (euc2ProdToEuc4 (u, 0))) (euc2BasisFun 0)
  have hF_cd : ContDiffOn ℝ ∞ F {u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R} := by
    let W_H := D'.disc.extMap ⁻¹' V₀
    have hWH_o : IsOpen W_H := hV₀_o.preimage D'.disc.contMDiff_extMap.continuous
    have hH_cd : ContDiffOn ℝ ∞ (Φ₀_inv ∘ D'.disc.extMap) W_H :=
      contMDiffOn_iff_contDiffOn.mp (hΦ₀inv_cd.comp D'.disc.contMDiff_extMap.contMDiffOn fun _ h => h)
    have hAnn_WH : ∀ u ∈ {u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R}, euc2ProdToEuc4 (u, 0) ∈ W_H :=
      fun u hu => by
        change D'.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V₀
        have he := congrFun hCore_eq u
        change D'.disc.extMap (euc2ProdToEuc4 (u, 0)) = D.disc.extMap (euc2ProdToEuc4 (u, 0)) at he
        rw [he]; exact hMaps u hu.1 hu.2
    have hNB : ContDiffOn ℝ ∞
        (fun p : Euc2 × Euc2 =>
          normalBlock4D_A8 (fderiv ℝ (Φ₀_inv ∘ D'.disc.extMap) (euc2ProdToEuc4 (p.1, 0))) p.2)
        ({u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R} ×ˢ Set.univ) :=
      l4Disk_contDiffOn_normalBlock_fderiv hWH_o hH_cd hAnn_WH
    exact hNB.comp (f := fun u : Euc2 => (u, euc2BasisFun 0))
      (contDiffOn_id.prodMk (contDiffOn_const (c := euc2BasisFun 0)))
      (fun u hu => ⟨hu, mem_univ _⟩)
  have hF_ne (u : Euc2) (h1 : d < ‖u‖) (h2 : ‖u‖ < R) : F u ≠ 0 := by
    intro h0
    have hbij := (bijective_iff_det_ne_zero_A8 _).mpr (hDet_pos u h1 h2).ne'
    have he0 : euc2BasisFun 0 = 0 := hbij.1 (h0.trans (map_zero _).symm)
    have hn : ‖euc2BasisFun 0‖ = 1 := by simp [euc2BasisFun]
    rw [he0, norm_zero] at hn; norm_num at hn
  obtain ⟨w, d', R', θ₀, hd_le, hd'1, h1R', hR'_le, hθ_cd, hθ_cs⟩ :=
    l4Seam_annulus_angleLift_with_winding hd0 hd1 hR1 hF_cd hF_ne
  exact ⟨w, d', R', b', D', θ₀, hd_le, hd'1, h1R', hR'_le, hCore_eq, hRng_core, hRng_fr,
    fun u h1 h2 => hDet_pos u (hd_le.trans_lt h1) (h2.trans_le hR'_le), hθ_cd, hθ_cs⟩

/-- One-stop preparation of a balanced body-clear cap `BC : P1BStep2BalancedBodyClearCap` for the
4D Rodrigues splice: aligns normal orientation (`flipV`), extracts its exact integer boundary-twist
degree `w : ℤ`, and blends the collar normal block to `l4Disk_complexMulCLM (circlePow w (rad u))`
relative to the untwisted (`twist = 1`) Stage-6 `.second` outlet chart `Φ₀`. -/
theorem p1bStep2_bc_orient_and_blend_to_rotW
    {ε : ControlRadius} [SecondCountableTopology M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {R6 : ∀ l, P1BDirectRerootedSixLevelRim D H5 l}
    {k : OG.κ} {t : (R6 k).extra.T6.tower.Terminal}
    (BC : P1BStep2BalancedBodyClearCap D H5 R6 k t) :
    let E := (R6 k).extra
    let sp := p1bStep2_terminalStage6Site E t
    let st := E.stage6 sp.1
    let Φ₀ : Euc4 → M :=
      E.T6.Φ ∘ st.surface.chart ∘ st.surface.sites.outletChart sp.2.1 .second 1 ∘
        complexTwoToEuc4CLE_A8.symm
    ∃ (w : ℤ) (a₁ a₄ R₃ ε_bl : ℝ) (G_bl : Euc4 → M)
      (b' : FramedDiskBoundary M OG.obstacleWExt) (D' : SmoothCap4D b'),
      0 < a₁ ∧ a₁ < a₄ ∧ a₄ < 1 ∧ 1 < R₃ ∧ 0 < ε_bl ∧
      discCoreMap4D D'.disc = discCoreMap4D BC.C.disc ∧
      range D'.disc.framing = range BC.C.disc.framing ∧
      P1BStep2GenericCap P.orient D' ∧
      discSelfInterSignSum P.orient D'.disc = 0 ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_bl
        {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < R₃ ∧ ‖(euc4ToEuc2Prod q).2‖ < ε_bl} ∧
      (∀ u : Euc2, ‖u‖ < R₃ →
        G_bl (euc2ProdToEuc4 (u, 0)) = discCoreMap4D BC.C.disc u) ∧
      (∀ u v : Euc2, ‖u‖ ≤ a₁ → ‖v‖ < ε_bl →
        G_bl (euc2ProdToEuc4 (u, v)) = D'.disc.extMap (euc2ProdToEuc4 (u, v))) ∧
      (∀ u v : Euc2, a₄ ≤ ‖u‖ → ‖u‖ < R₃ → ‖v‖ < ε_bl →
        G_bl (euc2ProdToEuc4 (u, v)) = Φ₀ (euc2ProdToEuc4 (u,
          l4Disk_complexMulCLM
            (OAIBridge.circlePow w (radialDirection (complexToEuc2CLE_A8.symm u))).val v))) ∧
      (∀ u : Euc2, ‖u‖ < R₃ →
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 (G_bl (euc2ProdToEuc4 (u, 0))) ∘ G_bl)
            (euc2ProdToEuc4 (u, 0)))) ∧
      (∀ u v : Euc2, ‖u‖ ≤ 1 → ‖v‖ < ε_bl →
        G_bl (euc2ProdToEuc4 (u, v)) ∈ BC.Ω_star) := by
  intro E sp st Φ₀
  obtain ⟨U₀, V₀, Φ₀_inv, d₀, R₀, ε₀, hU₀_o, hV₀_o, hd₀0, hd₀1, h1R₀, hε₀, hAnn_U₀,
    hΦ₀_cd, hΦ₀_bij, hΦ₀_maps, hΦ₀inv_cd, hΦ₀_left, hΦ₀_right⟩ :=
    p1bStep2_untwisted_outlet_localDiffeo E t
  let d_m := max BC.d d₀
  let R_m := min BC.R R₀
  have hdm0 : 0 < d_m := lt_of_lt_of_le BC.hd_pos (le_max_left _ _)
  have hdm1 : d_m < 1 := max_lt BC.hd_lt1 hd₀1
  have h1Rm : 1 < R_m := lt_min BC.hR_gt1 h1R₀
  have hAnn_m : {q : Euc4 | d_m < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R_m ∧
      ‖(euc4ToEuc2Prod q).2‖ < ε₀} ⊆ U₀ := fun _ hq =>
    hAnn_U₀ ⟨lt_of_le_of_lt (le_max_right _ _) hq.1,
      lt_of_lt_of_le hq.2.1 (min_le_right _ _), hq.2.2⟩
  have hMatch (u : Euc2) (h1 : d_m < ‖u‖) (h2 : ‖u‖ < R_m) :
      BC.C.disc.extMap (euc2ProdToEuc4 (u, 0)) = Φ₀ (euc2ProdToEuc4 (u, 0)) := by
    rw [BC.collar_match u (lt_of_le_of_lt (le_max_left _ _) h1)
      (lt_of_lt_of_le h2 (min_le_left _ _))]
    change E.T6.Φ ((E.T6.tower.terminalBoundary t).chart
      (complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u, 0)))) =
      E.T6.Φ (st.surface.chart (st.surface.sites.outletChart sp.2.1 .second 1
        (complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u, 0)))))
    rw [p1bStep2_terminalBoundary_eq_stage6_outgoing E t, FramedSurface.outgoingBoundary_eq]
    have h0 : complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u, 0)) =
        (complexToEuc2CLE_A8.symm u, 0) := by
      apply Prod.ext <;> simp [complexTwoToEuc4CLE_A8]
    rw [h0]; dsimp only [Function.comp_apply]
    rw [st.surface.sites.outletChart_base .second sp.2.1,
      st.surface.sites.outletChart_base .second sp.2.1]
  have hReg (u : Euc2) (h1 : d_m < ‖u‖) (h2 : ‖u‖ < R_m) :=
    BC.collar_reg u (lt_of_le_of_lt (le_max_left _ _) h1) (lt_of_lt_of_le h2 (min_le_left _ _))
  obtain ⟨w, d', R', b', D', θ₀, hd_le, hd'1, h1R', hR'_le, hCore_eq, hRng_core, hRng_fr,
    hDet_pos, hθ_cd, hθ_cs⟩ :=
    p1bStep2_orient_and_extract_winding BC.C hU₀_o hV₀_o hdm0 hdm1 h1Rm hε₀ hAnn_m
      hΦ₀_cd hΦ₀_maps hΦ₀inv_cd hΦ₀_left hΦ₀_right hMatch hReg
  have hAnn' : {q : Euc4 | d' < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R' ∧
      ‖(euc4ToEuc2Prod q).2‖ < ε₀} ⊆ U₀ := fun _ hq =>
    hAnn_m ⟨hd_le.trans_lt hq.1, hq.2.1.trans_le hR'_le, hq.2.2⟩
  have hMatch' (u : Euc2) (h1 : d' < ‖u‖) (h2 : ‖u‖ < R') :
      D'.disc.extMap (euc2ProdToEuc4 (u, 0)) = Φ₀ (euc2ProdToEuc4 (u, 0)) := by
    have he := congrFun hCore_eq u
    change D'.disc.extMap (euc2ProdToEuc4 (u, 0)) = BC.C.disc.extMap (euc2ProdToEuc4 (u, 0)) at he
    rw [he]; exact hMatch u (hd_le.trans_lt h1) (h2.trans_le hR'_le)
  have hΩ_core' : range D'.disc.core ⊆ BC.Ω_star := by
    rw [hRng_core]
    rintro _ ⟨u, rfl⟩
    exact BC.framing_sub_Ω ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  obtain ⟨a₁, a₄, R₃, ε_bl, G_bl, ha₁_gt, ha₁₄, ha₄1, h1R₃, _, hεbl,
    hG_cd, hG_core, hG_in, hG_out, hG_bij, hG_Ω⟩ :=
    p1bStep2_blend_normalBlock_to_rotW D' hU₀_o hV₀_o (hdm0.trans_le hd_le) hd'1 h1R' hε₀ hAnn'
      hΦ₀_cd hΦ₀_bij hΦ₀_maps hΦ₀inv_cd hΦ₀_left hΦ₀_right hMatch' hDet_pos w θ₀ hθ_cd
      (fun u h1 h2 => (hθ_cs u h1 h2).1) (fun u h1 h2 => (hθ_cs u h1 h2).2)
      BC.Ω_open hΩ_core'
  obtain ⟨hdp', htr', hnt', hsi'⟩ := l4Disk_preserve_dp_invariants_of_eqCore P.orient BC.C D'
    (fun u _ => congrFun hCore_eq u) BC.generic.dp_open BC.generic.transverse BC.generic.no_triple
  have hcore_pt (u : ClosedD2) : D'.disc.core u = BC.C.disc.core u := by
    rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core, hCore_eq]
  have hdp_fin' : {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ D'.disc.core q.1 = D'.disc.core q.2}.Finite := by
    simpa only [hcore_pt] using BC.generic.dp_fin
  exact ⟨w, a₁, a₄, R₃, ε_bl, G_bl, b', D',
    (hdm0.trans_le hd_le).trans ha₁_gt, ha₁₄, ha₄1, h1R₃, hεbl,
    hCore_eq, hRng_fr, ⟨hdp', htr', hnt', hdp_fin'⟩, hsi'.trans BC.balanced,
    hG_cd, fun u hu => (hG_core u hu).trans (congrFun hCore_eq u), hG_in, hG_out, hG_bij, hG_Ω⟩

end WindingAndBlend

/-! ## Section 3 — Pre-Wired Step 2B / Step 2 Closure from `Sub3a` Alone -/

section Step2PreWire

/-- Packs ALREADY-CLOSED `Sub1`, `Sub2`, `Sub3b`, `Sub4` with any `Sub3a` proof into
`P1BDirectV2Step2BSublemmasHyp`. -/
theorem swarm_p1b_2B_sublemmas_of_sub3a
    (hSub3a : P1BDirectV2Step2B_Sub3a_RodriguesBoundaryTwist) :
    P1BDirectV2Step2BSublemmasHyp :=
  ⟨p1bStep2_sub1_bodyClear_uncond,
   p1bStep2_sub2_stage6GaugeTwist_uncond,
   hSub3a,
   p1bStep2_sub3b_clearTwistedStage6Hits_uncond,
   p1bStep2_sub4_outletDiskAndProperThin_uncond⟩

/-- Pre-wired closure of atomic item `2B` (`P1BDirectV2Step2Sub2_CapsFromRimWithGauge`) from `Sub3a`. -/
theorem swarm_p1b_2B_of_sub3a
    (hSub3a : P1BDirectV2Step2B_Sub3a_RodriguesBoundaryTwist) :
    P1BDirectV2Step2Sub2_CapsFromRimWithGauge :=
  swarm_p1bDirectV2_step2B_of_sublemmas (swarm_p1b_2B_sublemmas_of_sub3a hSub3a)

/-- Pre-wired closure of `P1BDirectV2Step2ExtraHyp True P1BDirectV2RouteAExtra2` from `Sub3a`. -/
theorem swarm_p1b_step2Extra_of_sub3a
    (hSub3a : P1BDirectV2Step2B_Sub3a_RodriguesBoundaryTwist) :
    P1BDirectV2Step2ExtraHyp (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) P1BDirectV2RouteAExtra2 :=
  swarm_p1bDirectV2_step2Extra_of_sub2B (swarm_p1b_2B_sublemmas_of_sub3a hSub3a)

/-- Pre-wired closure of untouched `P1BDirectV2Step2` from `Sub3a`. -/
theorem swarm_p1b_step2_of_sub3a
    (hSub3a : P1BDirectV2Step2B_Sub3a_RodriguesBoundaryTwist) :
    P1BDirectV2Step2 :=
  swarm_p1bDirectV2_step2_of_sub2B (swarm_p1b_2B_sublemmas_of_sub3a hSub3a)

end Step2PreWire

#print axioms p1bStep2_untwisted_outlet_localDiffeo
#print axioms p1bStep2_twisted_outlet_localDiffeo
#print axioms p1bStep2_orient_and_extract_winding
#print axioms p1bStep2_bc_orient_and_blend_to_rotW
#print axioms swarm_p1b_2B_of_sub3a
#print axioms swarm_p1b_step2_of_sub3a

end Poincare4DModern.Core
