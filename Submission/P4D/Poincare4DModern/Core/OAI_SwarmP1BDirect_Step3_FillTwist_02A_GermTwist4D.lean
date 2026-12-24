import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_01_Pi1AndSmoothCap4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Fill & Twist 02A: Germ-Preserving Stage-6 Chart Twist
(`OAI_SwarmP1BDirect_Step3_FillTwist_02A_GermTwist4D`)

Unconditional sublemmas for Route-B **3A-4** (`P1BStep3Sub1D_MinusOutletFillsAndTwist`):
1. **`p1bStep3_local_collar_chart_of_embedded`**: builds the local smooth collar inverse
   `(U_col, V_col, Φ_inv, d, R_col, ε_col)` (`0 < d < 1 < R_col`, `0 < ε_col`) around any
   `FramedCircle` embedded via `(W, Φ)` (directly matching `l4Disk_outletDisk_of_balanced_angleLift`
   and `l4Disk_kinkBalanced_outletDisk_of_twistedAngleLift`).
2. **`p1bStep3_transport_outletDisk_of_rechart`**: transports any `SwarmLevel4OutletDisk` across
   any chart update with `T6'.Φ =ᶠ[𝓝ˢ (terminalBoundary t).support] T6₀.Φ`, preserving `b`,
   `disc`, `core`, and `framing` verbatim.
3. **`p1bStep3_twist_grafted_stage6_germ`**: given a grafted `T6₀ : P1BDirectRerootedSixLevel D H5.U k`
   (`T6₀.tower = dec.rebuildTower (dec.replaceMinusStage6 stage_new)`) and **any** integer twist
   vector `twist_m j : ScaledDisk → ℤ` (even or odd — non-spin safe!), twists every `(-)`-side
   Stage-6 stage directly on `T6₀.Φ` via `l4BodyPush_stage3_handleGauge` +
   `l4BodyPush_surfaceGauge_openDiffeo`, producing `T6' : P1BDirectRerootedSixLevel D H5.U k` with:
   - **identical `tower`, `baseCarrier`, `L`, `R`, `t₀`, `innerBoundary`, `collar`, `D_o`, `U_mod`**,
   - `T6'.W ⊆ T6₀.W`, `T6'.Φ '' T6'.W ⊆ T6₀.Φ '' T6₀.W`, `EqOn T6'.Φ T6₀.Φ (T6₀.tower.support ∪ T6₀.L)`,
   - exact normal germ **`T6'.Φ =ᶠ[𝓝ˢ K_keep₀] T6₀.Φ`** (so all `(+)`-side caps transport untouched!),
   - exact untwisted germs on every `(stage_new j).surface.attachingBoundary.support` and `.first` cap,
   - exact twisted normal germs `T6'.Φ =ᶠ[𝓝ˢ ((stage_new j).outletCircle o).support] Φ_tw j` AND
     explicit `swarmNormalGauge (h j) (hh j)` formula on every `(p, .second)` outlet!
4. **`p1bStep3_twist_single_outlet_on_sixLevel`**: single-outlet specialization twisting ONE
   `(-)`-side site `(j₀, p₀)` by `m : ℤ` while fixing `𝓝ˢ` of `K_keep₀`, all other `stage_new j'`,
   and all other `.second` outlets `(q, .second)` (`q ≠ p₀`) verbatim!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Generic Local Collar Chart & Outlet-Disk Rechart Transport -/

section LocalCollarAndTransport

/-- Build an explicit local smooth collar diffeomorphism `(U_col, V_col, Φ_inv, d, R_col, ε_col)`
(`0 < d < 1 < R_col`, `0 < ε_col`) for `Φ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm`. -/
theorem p1bStep3_local_collar_chart_of_embedded
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z))
    (hΦ_inj : InjOn Φ W)
    (g : FramedCircle) (hgW : g.support ⊆ W) :
    ∃ (U_col : Set Euc4) (V_col : Set M) (Φ_inv : M → Euc4) (d R_col ε_col : ℝ),
      IsOpen U_col ∧ IsOpen V_col ∧
      0 < d ∧ d < 1 ∧ 1 < R_col ∧ 0 < ε_col ∧
      {q : Euc4 | d < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R_col ∧
        ‖(euc4ToEuc2Prod q).2‖ < ε_col} ⊆ U_col ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (Φ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm) U_col ∧
      (∀ q ∈ U_col, Function.Bijective
        (fderiv ℝ (chartAt Euc4
          ((Φ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm) q) ∘
          (Φ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm)) q)) ∧
      MapsTo (Φ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm) U_col V_col ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col ∧
      (∀ q ∈ U_col, Φ_inv ((Φ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm) q) = q) ∧
      (∀ y ∈ V_col, (Φ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm) (Φ_inv y) = y) := by
  obtain ⟨H, hHo, hHcont, hHd⟩ := g.diffeoOn.extends_to_open isCompact_attachingCircle
  let U_c := H ∩ g.chart ⁻¹' W
  have hUc_o : IsOpen U_c := hHd.cont.isOpen_inter_preimage hHo hWo
  let F : Euc4 → M := Φ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm
  let U_e : Set Euc4 := complexTwoToEuc4CLE_A8.symm ⁻¹' U_c
  let K_e : Set Euc4 := complexTwoToEuc4CLE_A8 '' attachingCircle
  have hUe_o : IsOpen U_e := hUc_o.preimage complexTwoToEuc4CLE_A8.symm.continuous
  have hKe_cpt : IsCompact K_e := isCompact_attachingCircle.image complexTwoToEuc4CLE_A8.continuous
  have hKe_sub : K_e ⊆ U_e := by
    rintro _ ⟨z, hz, rfl⟩
    change complexTwoToEuc4CLE_A8.symm (complexTwoToEuc4CLE_A8 z) ∈ U_c
    rw [complexTwoToEuc4CLE_A8.symm_apply_apply]
    exact ⟨hHcont hz, hgW (mem_image_of_mem _ hz)⟩
  have hg_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, complexTwoSpace)) ∞ g.chart H := fun x hx =>
    (hHd.smoothAt x hx).contDiffAt.contMDiffAt.contMDiffWithinAt
  have hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U_e :=
    hΦ_cd.comp (hg_cd.comp complexTwoToEuc4CLE_A8.symm.contDiff.contMDiff.contMDiffOn
      fun _ hq => hq.1) fun _ hq => hq.2
  have hF_bij : ∀ q ∈ U_e, Function.Bijective (fderiv ℝ (chartAt Euc4 (F q) ∘ F) q) := fun q hq => by
    let x := complexTwoToEuc4CLE_A8.symm q
    let y := g.chart x
    have hbc_d : DifferentiableAt ℝ g.chart x :=
      (hHd.smoothAt x hq.1).contDiffAt.differentiableAt (by simp)
    have hder := ((contMDiffAt_iff_contDiffAt.mp
      ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
        (mem_chart_source Euc4 _))).comp y (hΦ_cd.contMDiffAt (hWo.mem_nhds hq.2)))).differentiableAt
      (by simp)).hasFDerivAt
    have hcomp := (hder.comp x hbc_d.hasFDerivAt).comp q complexTwoToEuc4CLE_A8.symm.hasFDerivAt
    rw [show chartAt Euc4 (F q) ∘ F = ((chartAt Euc4 (Φ y) ∘ Φ) ∘ g.chart) ∘ complexTwoToEuc4CLE_A8.symm
      from rfl, hcomp.fderiv]
    have hbc_bij : Function.Bijective (fderiv ℝ g.chart x) := by
      rw [← differential_eq_fderiv]; exact (hHd.localDiffeoAt x hq.1).iso.bijective
    exact (hΦ_bij y hq.2).comp (hbc_bij.comp complexTwoToEuc4CLE_A8.symm.bijective)
  have hF_inj : InjOn F K_e := fun _ hq₁ _ hq₂ heq =>
    complexTwoToEuc4CLE_A8.symm.injective
      (hHd.injOn (hKe_sub hq₁).1 (hKe_sub hq₂).1 (hΦ_inj (hKe_sub hq₁).2 (hKe_sub hq₂).2 heq))
  obtain ⟨U_col, Φ_inv, hUcol_o, hKe_sub_U, hUcol_sub, _, hVcol_o, hΦinv_cd, hΦ_left, hΦ_right⟩ :=
    exists_open_diffeo_of_compact_injOn hUe_o hKe_cpt hKe_sub hF_cd hF_bij hF_inj
  have hNear : (fun z : complexTwoSpace => complexTwoToEuc4CLE_A8 z ∈ U_col) =ᶠ[𝓝ˢ attachingCircle]
      (fun _ => True) := by
    filter_upwards [(hUcol_o.preimage complexTwoToEuc4CLE_A8.continuous).mem_nhdsSet.mpr
      fun z hz => hKe_sub_U ⟨z, hz, rfl⟩] with _ hz
    exact propext ⟨fun _ => trivial, fun _ => hz⟩
  obtain ⟨q, s, hq0, hq4, hs0, _, hbox⟩ := exists_annular_box_of_eventuallyEq_attachingCircle_ST hNear
  refine ⟨U_col, F '' U_col, Φ_inv, 1 - q, 1 + q, s, hUcol_o, hVcol_o,
    by linarith, by linarith, by linarith, hs0, ?_, hF_cd.mono hUcol_sub,
    fun x hx => hF_bij x (hUcol_sub hx), mapsTo_image F U_col, hΦinv_cd, hΦ_left, hΦ_right⟩
  intro x hx
  rw [← complexTwoToEuc4CLE_A8.apply_symm_apply x]
  apply (hbox (complexTwoToEuc4CLE_A8.symm x) ?_ ?_ ?_).mpr trivial
  · simpa [complexTwoToEuc4CLE_A8_symm_apply, complexToEuc2CLE_A8_symm_norm] using hx.1
  · simpa [complexTwoToEuc4CLE_A8_symm_apply, complexToEuc2CLE_A8_symm_norm] using hx.2.1
  · simpa [complexTwoToEuc4CLE_A8_symm_apply, complexToEuc2CLE_A8_symm_norm] using hx.2.2

/-- Pull back `Φ₁ =ᶠ[𝓝ˢ g.support] Φ₂` along `g.chart` to `𝓝ˢ attachingCircle`. -/
lemma ft02_germ_comp_framedCircle
    {M : Type} {Φ₁ Φ₂ : complexTwoSpace → M} (g : FramedCircle)
    (h : Φ₁ =ᶠ[𝓝ˢ g.support] Φ₂) :
    (Φ₁ ∘ g.chart) =ᶠ[𝓝ˢ attachingCircle] (Φ₂ ∘ g.chart) := by
  obtain ⟨V, hV_nhd, hV_eq⟩ := Filter.eventually_iff_exists_mem.mp h
  obtain ⟨V', hV'_o, hS_V', hV'_V⟩ := _root_.mem_nhdsSet_iff_exists.mp hV_nhd
  have hpre : g.chart ⁻¹' V' ∈ 𝓝ˢ attachingCircle := by
    rw [mem_nhdsSet_iff_forall]; intro x hx
    exact (g.diffeoOn.localDiffeoAt x hx).smoothAt.continuousAt.preimage_mem_nhds
      (hV'_o.mem_nhds (hS_V' ⟨x, hx, rfl⟩))
  exact Filter.eventually_of_mem hpre fun _ hw => hV_eq _ (hV'_V hw)

/-- Transport a `SwarmLevel4OutletDisk` across any chart update fixing `𝓝ˢ g.support`,
keeping `b` and `disc` (hence `core`, `framing`, `balanced`, `dp_open`, `transverse`, `no_triple`)
**definitionally identical**. -/
def p1bStep3_transport_outletDisk_of_rechart
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {orient : SmoothOrientation4D M} {K : Set M}
    {g : FramedCircle} {Φ₀ Φ₁ : complexTwoSpace → M}
    {D_o : ambientSelfMap} {U_mod : Set complexTwoSpace}
    (F : SwarmLevel4OutletDisk orient K g Φ₀ D_o U_mod)
    (hgerm : Φ₁ =ᶠ[𝓝ˢ g.support] Φ₀) :
    SwarmLevel4OutletDisk orient K g Φ₁ D_o U_mod :=
  { b := F.b, disc := F.disc, dp_open := F.dp_open, transverse := F.transverse,
    no_triple := F.no_triple, balanced := F.balanced,
    collar := (ft02_germ_comp_framedCircle g hgerm).trans F.collar,
    D_diffeo := F.D_diffeo, D_germ := F.D_germ,
    model_open := F.model_open, model_disk := F.model_disk }

end LocalCollarAndTransport

/-! ## Section 2 — Germ-Preserving Stage-6 Normal-Gauge Twist on Grafted 6-Level Towers -/

section GraftedStage6GermTwist

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Canonical `SixLevelTowerDecomp` on `dec.rebuildTower r₆'`, sharing the exact same `r₁..r₅`,
`Stage5Idx`, and `body5Support` as `dec`! -/
private def ft02_rebuiltDecomp {T : Tower} (dec : SixLevelTowerDecomp T)
    (r₆' : dec.Stage5Idx → TowerStage .partiallyCapped) :
    SixLevelTowerDecomp (dec.rebuildTower r₆') where
  r₁ := dec.r₁
  h₁ i₁ := Tower.attach (dec.r₂ i₁) fun i₂ =>
    Tower.attach (dec.r₃ i₁ i₂) fun i₃ =>
      Tower.attach (dec.r₄ i₁ i₂ i₃) fun i₄ =>
        Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) fun i₅ =>
          Tower.singleStage (r₆' ⟨i₁, i₂, i₃, i₄, i₅⟩)
  eq₁ := rfl
  ne₁ := dec.ne₁
  r₂ := dec.r₂
  h₂ i₁ i₂ := Tower.attach (dec.r₃ i₁ i₂) fun i₃ =>
    Tower.attach (dec.r₄ i₁ i₂ i₃) fun i₄ =>
      Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) fun i₅ =>
        Tower.singleStage (r₆' ⟨i₁, i₂, i₃, i₄, i₅⟩)
  eq₂ _ := rfl
  ne₂ := dec.ne₂
  r₃ := dec.r₃
  h₃ i₁ i₂ i₃ := Tower.attach (dec.r₄ i₁ i₂ i₃) fun i₄ =>
    Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) fun i₅ =>
      Tower.singleStage (r₆' ⟨i₁, i₂, i₃, i₄, i₅⟩)
  eq₃ _ _ := rfl
  ne₃ := dec.ne₃
  r₄ := dec.r₄
  h₄ i₁ i₂ i₃ i₄ := Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) fun i₅ =>
    Tower.singleStage (r₆' ⟨i₁, i₂, i₃, i₄, i₅⟩)
  eq₄ _ _ _ := rfl
  ne₄ := dec.ne₄
  r₅ := dec.r₅
  h₅ i₁ i₂ i₃ i₄ i₅ := Tower.singleStage (r₆' ⟨i₁, i₂, i₃, i₄, i₅⟩)
  eq₅ _ _ _ _ := rfl
  ne₅ := dec.ne₅
  r₆ i₁ i₂ i₃ i₄ i₅ := r₆' ⟨i₁, i₂, i₃, i₄, i₅⟩
  h₆ i₁ i₂ i₃ i₄ i₅ i₆ := Tower.terminal ((r₆' ⟨i₁, i₂, i₃, i₄, i₅⟩).outletCircle i₆)
  eq₆ _ _ _ _ _ := rfl
  leaf₆ _ _ _ _ _ _ := rfl

private lemma ft02_isCompact_body5 {T : Tower} (dec : SixLevelTowerDecomp T) :
    IsCompact dec.body5Support := by
  have : Finite dec.r₁.Outlet := inferInstance
  have : ∀ i₁, Finite (dec.r₂ i₁).Outlet := fun _ => inferInstance
  have : ∀ i₁ i₂, Finite (dec.r₃ i₁ i₂).Outlet := fun _ _ => inferInstance
  have : ∀ i₁ i₂ i₃, Finite (dec.r₄ i₁ i₂ i₃).Outlet := fun _ _ _ => inferInstance
  exact (((dec.r₁.compact_support.union
    (isCompact_iUnion fun i₁ => (dec.r₂ i₁).compact_support)).union
    (isCompact_iUnion fun i₁ => isCompact_iUnion fun i₂ => (dec.r₃ i₁ i₂).compact_support)).union
    (isCompact_iUnion fun i₁ => isCompact_iUnion fun i₂ => isCompact_iUnion fun i₃ =>
      (dec.r₄ i₁ i₂ i₃).compact_support)).union
    (isCompact_iUnion fun i₁ => isCompact_iUnion fun i₂ => isCompact_iUnion fun i₃ =>
      isCompact_iUnion fun i₄ => (dec.r₅ i₁ i₂ i₃ i₄).compact_support)

/-- Precompose `T6.Φ` with a smooth self-diffeomorphism `(Ψ, Ψ_inv)` of open `W_tw ⊆ T6.W` fixing
`T6.tower.support ∪ T6.L` pointwise, preserving EVERY structural field (`tower`, `L`, `R`, `t₀`,
`innerBoundary`, `collar`, `D_o`, `U_mod`, and `baseCarrier`) verbatim! -/
private def ft02_precompose_sixLevel
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    {W_tw : Set complexTwoSpace} {Ψ Ψ_inv : complexTwoSpace → complexTwoSpace}
    (hWtw_o : IsOpen W_tw) (hWtw_sub : W_tw ⊆ T6.W)
    (hBase_tw : T6.tower.support ∪ T6.L ⊆ W_tw)
    (hΨ_m : MapsTo Ψ W_tw W_tw) (hΨi_m : MapsTo Ψ_inv W_tw W_tw)
    (hLeft : LeftInvOn Ψ_inv Ψ W_tw) (hRight : RightInvOn Ψ_inv Ψ W_tw)
    (hΨ_cd : ContDiffOn ℝ ∞ Ψ W_tw) (hΨi_cd : ContDiffOn ℝ ∞ Ψ_inv W_tw)
    (hΨ_bij : ∀ z ∈ W_tw, Function.Bijective (fderiv ℝ Ψ z))
    (hΨ_fix : ∀ z ∈ T6.tower.support ∪ T6.L, Ψ z = z) :
    P1BDirectRerootedSixLevel D H5.U k := by
  have hImg_eq : (T6.Φ ∘ Ψ) '' W_tw = T6.Φ '' W_tw := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨Ψ z, hΨ_m hz, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨Ψ_inv w, hΨi_m hw, by simp [hRight hw]⟩
  have hV_tw_o : IsOpen ((T6.Φ ∘ Ψ) '' W_tw) :=
    hImg_eq.symm ▸ ft01_open_image_via_chart T6.openV T6.chart T6.chart_eq hWtw_o hWtw_sub
  have hy_in (y : (T6.Φ ∘ Ψ) '' W_tw) : y.1 ∈ T6.Φ '' W_tw := by rw [← hImg_eq]; exact y.2
  have hch_mem (y : (T6.Φ ∘ Ψ) '' W_tw) :
      (T6.chart ⟨y.1, image_mono hWtw_sub (hy_in y)⟩).1 ∈ W_tw := by
    rcases hy_in y with ⟨w, hw, hwEq⟩
    have : (⟨y.1, image_mono hWtw_sub (hy_in y)⟩ : T6.Φ '' T6.W) = T6.chart.symm ⟨w, hWtw_sub hw⟩ :=
      Subtype.ext (hwEq.symm.trans (T6.chart_eq ⟨w, hWtw_sub hw⟩))
    rw [this, Homeomorph.apply_symm_apply]; exact hw
  let chart' : ((T6.Φ ∘ Ψ) '' W_tw) ≃ₜ W_tw :=
    { toFun := fun y => ⟨Ψ_inv (T6.chart ⟨y.1, image_mono hWtw_sub (hy_in y)⟩).1,
        hΨi_m (hch_mem y)⟩
      invFun := fun z => ⟨T6.Φ (Ψ z.1), mem_image_of_mem (T6.Φ ∘ Ψ) z.2⟩
      left_inv := fun y => Subtype.ext (by
        change T6.Φ (Ψ (Ψ_inv (T6.chart ⟨y.1, _⟩).1)) = y.1
        rw [hRight (hch_mem y), T6.chart_eq, Homeomorph.symm_apply_apply])
      right_inv := fun z => Subtype.ext (by
        change Ψ_inv (T6.chart ⟨T6.Φ (Ψ z.1), image_mono hWtw_sub (hy_in ⟨T6.Φ (Ψ z.1),
          mem_image_of_mem (T6.Φ ∘ Ψ) z.2⟩)⟩).1 = z.1
        have hpt : (⟨T6.Φ (Ψ z.1), image_mono hWtw_sub (hy_in ⟨T6.Φ (Ψ z.1),
            mem_image_of_mem (T6.Φ ∘ Ψ) z.2⟩)⟩ : T6.Φ '' T6.W) =
            T6.chart.symm ⟨Ψ z.1, hWtw_sub (hΨ_m z.2)⟩ :=
          Subtype.ext (T6.chart_eq ⟨Ψ z.1, hWtw_sub (hΨ_m z.2)⟩)
        rw [hpt, Homeomorph.apply_symm_apply, hLeft z.2])
      continuous_toFun := (hΨi_cd.continuousOn.comp_continuous
        (continuous_subtype_val.comp (T6.chart.continuous.comp
          (continuous_subtype_val.subtype_mk fun y => image_mono hWtw_sub (hy_in y))))
        hch_mem).subtype_mk (fun y => hΨi_m (hch_mem y))
      continuous_invFun := (((T6.smooth.comp hΨ_cd.contMDiffOn
        fun _ hz => hWtw_sub (hΨ_m hz)).continuousOn).comp_continuous
        continuous_subtype_val fun z => z.2).subtype_mk (fun z => mem_image_of_mem (T6.Φ ∘ Ψ) z.2) }
  exact
    { tower := T6.tower, admissible := T6.admissible, levels := T6.levels,
      uncapped_nonempty := T6.uncapped_nonempty, W := W_tw, Φ := T6.Φ ∘ Ψ, chart := chart',
      openW := hWtw_o, openV := hV_tw_o, chart_eq := fun _ => rfl,
      smooth := T6.smooth.comp hΨ_cd.contMDiffOn fun _ hz => hWtw_sub (hΨ_m hz),
      regular := fun z hz => by
        have hd1 : DifferentiableAt ℝ (chartAt Euc4 (T6.Φ (Ψ z)) ∘ T6.Φ) (Ψ z) :=
          (contMDiffAt_iff_contDiffAt.mp
            ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
              (mem_chart_source Euc4 _))).comp (Ψ z)
              (T6.smooth.contMDiffAt (T6.openW.mem_nhds (hWtw_sub (hΨ_m hz)))))).differentiableAt (by simp)
        have hd2 : DifferentiableAt ℝ Ψ z := (hΨ_cd.contDiffAt (hWtw_o.mem_nhds hz)).differentiableAt (by simp)
        change Function.Bijective (fderiv ℝ ((chartAt Euc4 (T6.Φ (Ψ z)) ∘ T6.Φ) ∘ Ψ) z)
        rw [(hd1.hasFDerivAt.comp z hd2.hasFDerivAt).fderiv]
        exact (T6.regular (Ψ z) (hWtw_sub (hΨ_m hz))).comp (hΨ_bij z hz),
      injective := fun z₁ hz₁ z₂ hz₂ hEq => by
        have h1 := T6.injective (hWtw_sub (hΨ_m hz₁)) (hWtw_sub (hΨ_m hz₂)) hEq
        rw [← hLeft hz₁, ← hLeft hz₂, h1],
      L := T6.L, compactL := T6.compactL, base_sub := hBase_tw,
      image_sub := hImg_eq ▸ (image_mono hWtw_sub).trans T6.image_sub,
      innerBoundary := T6.innerBoundary, collar := T6.collar,
      collar_sub_stage1 := T6.collar_sub_stage1, R := T6.R, R_pos := T6.R_pos,
      t₀ := T6.t₀, t₀_lt := T6.t₀_lt,
      product_eq := fun p hlo hhi => by
        have hp := T6.product_eq p hlo hhi
        exact ⟨hp.1, by change T6.Φ (Ψ _) = _; rw [hΨ_fix _ (Or.inr hp.1), hp.2]⟩,
      old_inner_far := T6.old_inner_far,
      base_clear := by
        have hEq : (T6.Φ ∘ Ψ) '' T6.tower.interiorSupport = T6.Φ '' T6.tower.interiorSupport :=
          image_congr fun z hz => by change T6.Φ (Ψ z) = T6.Φ z; rw [hΨ_fix z (Or.inl hz.1)]
        rw [hEq]; exact T6.base_clear,
      D_o := T6.D_o, U_mod := T6.U_mod, D_diffeo := T6.D_diffeo, D_germ := T6.D_germ,
      model_open := T6.model_open, model_disk := T6.model_disk,
      model_avoid := T6.model_avoid, model_pair := T6.model_pair }

/-- **Germ-Preserving Grafted Stage-6 Normal-Gauge Twist (`p1bStep3_twist_grafted_stage6_germ`)**:
Applies ANY family of smooth Stage-6 handle gauges `(h j)` (fixing `sphereChartSource` and every
`.first` generator — e.g. from `l4BodyPush_stage3_handleGauge` for ANY integer vector `twist_m j`,
even OR odd, non-spin safe!) directly to a grafted `T6₀ : P1BDirectRerootedSixLevel D H5.U k`,
preserving `tower`, `L`, `R`, `t₀`, `innerBoundary`, `collar`, `D_o`, `U_mod`, and `baseCarrier`
**identically**, keeping exact normal germs on `K_keep₀`, attaching boundaries, and `.first` caps,
AND exporting the **exact twisted normal germ** on every `(-)`-side Stage-6 `.second` outlet! -/
theorem p1bStep3_twist_grafted_stage6_germ_on_finset
    {T_orig : Tower} (dec : SixLevelTowerDecomp T_orig)
    {k : OG.κ} (T6₀ : P1BDirectRerootedSixLevel D H5.U k)
    (stage_new : {j : dec.Stage5Idx // dec.isPlus5 j = false} → TowerStage .partiallyCapped)
    (htow : T6₀.tower = dec.rebuildTower (dec.replaceMinusStage6 stage_new))
    (hL_disj : ∀ j, Disjoint T6₀.L (stage_new j).interiorSupport)
    (h : ∀ j, (stage_new j).surface.sites.ambientSurface → unitCircle)
    (hsm : ∀ j v, SmoothAt (h j) v)
    (hbase : ∀ j, ∀ v ∈ (stage_new j).surface.sites.sphereChartSource,
      h j =ᶠ[𝓝 ((stage_new j).surface.sites.sphereInclusion v)] (fun _ => 1))
    (hfirst : ∀ j, ∀ p ∈ (stage_new j).surface.sites.sites, ∀ x,
      h j =ᶠ[𝓝 ((stage_new j).surface.sites.generatingCircle p .first x)] (fun _ => 1))
    (S : Finset {j : dec.Stage5Idx // dec.isPlus5 j = false}) :
    let K_keep₀ : Set complexTwoSpace :=
      dec.body5Support ∪ T6₀.L ∪
        ⋃ jP : {j : dec.Stage5Idx // dec.isPlus5 j = true}, (dec.stage6 jP.1).support
    ∃ (T6' : P1BDirectRerootedSixLevel D H5.U k)
      (_ht : T6'.tower = T6₀.tower)
      (hh : ∀ j, Continuous (h j)),
      T6'.L = T6₀.L ∧ T6'.R = T6₀.R ∧ T6'.t₀ = T6₀.t₀ ∧
      T6'.innerBoundary = T6₀.innerBoundary ∧
      HEq T6'.collar T6₀.collar ∧
      T6'.collar.collarMap = T6₀.collar.collarMap ∧
      HEq T6'.D_o T6₀.D_o ∧
      HEq T6'.U_mod T6₀.U_mod ∧
      T6'.baseCarrier = T6₀.baseCarrier ∧
      T6'.W ⊆ T6₀.W ∧
      T6'.Φ '' T6'.W ⊆ T6₀.Φ '' T6₀.W ∧
      EqOn T6'.Φ T6₀.Φ (T6₀.tower.support ∪ T6₀.L) ∧
      T6'.Φ =ᶠ[𝓝ˢ K_keep₀] T6₀.Φ ∧
      (∀ j, T6'.Φ =ᶠ[𝓝ˢ (stage_new j).surface.attachingBoundary.support] T6₀.Φ) ∧
      (∀ j, ∀ p ∈ (stage_new j).surface.sites.sites, T6'.Φ =ᶠ[𝓝ˢ ((stage_new j).cap p).image] T6₀.Φ) ∧
      (∀ j ∈ S, ∃ Φ_j : complexTwoSpace → M,
        (∀ o : (stage_new j).Outlet, T6'.Φ =ᶠ[𝓝ˢ ((stage_new j).outletCircle o).support] Φ_j) ∧
        (∀ p : (stage_new j).surface.sites.sites,
          (T6'.Φ ∘ ((stage_new j).surface.outgoingBoundary (p, .second)).chart) =ᶠ[𝓝ˢ attachingCircle]
            (T6₀.Φ ∘ (stage_new j).surface.chart ∘ swarmNormalGauge (h j) (hh j) ∘
              (stage_new j).surface.sites.outletChart p.1 .second 1))) ∧
      (∀ j ∉ S, T6'.Φ =ᶠ[𝓝ˢ (stage_new j).support] T6₀.Φ) := by
  classical
  intro K_keep₀
  let NegIdx := {j : dec.Stage5Idx // dec.isPlus5 j = false}
  let PosIdx := {j : dec.Stage5Idx // dec.isPlus5 j = true}
  have _ : Finite dec.Stage5Idx := dec.finite_stage5Idx
  let _ : Fintype NegIdx := Fintype.ofFinite NegIdx
  have _ : Finite PosIdx := inferInstance
  let r₆' := dec.replaceMinusStage6 stage_new
  have hr₆'_neg (j : NegIdx) : r₆' j.1 = stage_new j := dite_eq_left j.2
  have hr₆'_pos (j : PosIdx) : r₆' j.1 = dec.stage6 j.1 :=
    dite_eq_right (by rw [j.2]; decide)
  let dec' := ft02_rebuiltDecomp dec r₆'
  have hadm' : (dec.rebuildTower r₆').Admissible := htow ▸ T6₀.admissible
  have hdisj_b5 : ∀ j : dec.Stage5Idx, Disjoint (r₆' j).interiorSupport dec.body5Support :=
    p1bStep3_stage6_disj_body5 dec' hadm'
  have hpw6 : Pairwise fun j₁ j₂ : dec.Stage5Idx =>
      Disjoint (r₆' j₁).interiorSupport (r₆' j₂).interiorSupport :=
    p1bStep3_stage6_pw dec' hadm'
  have hatt_b5 (j : dec.Stage5Idx) : (r₆' j).surface.attachingBoundary.support ⊆ dec.body5Support := by
    have he : SameBoundaryGerm (r₆' j).surface.attachingBoundary.chart
        ((dec.r₅ j.1 j.2.1 j.2.2.1 j.2.2.2.1).outletCircle j.2.2.2.2).chart :=
      (((((hadm'.sub j.1).sub j.2.1).sub j.2.2.1).sub j.2.2.2.1).entry j.2.2.2.2)
    rw [he.framedCircle_image_eq]
    exact ((dec.r₅ j.1 j.2.1 j.2.2.1 j.2.2.2.1).tips j.2.2.2.2).trans
      ((dec.r₅ j.1 j.2.1 j.2.2.1 j.2.2.2.1).nostrict.trans fun _ hx =>
        Or.inr (mem_iUnion.mpr ⟨j.1, mem_iUnion.mpr ⟨j.2.1,
          mem_iUnion.mpr ⟨j.2.2.1, mem_iUnion.mpr ⟨j.2.2.2.1, hx⟩⟩⟩⟩))
  have hdisj_other_supp {j₁ j₂ : dec.Stage5Idx} (hne : j₁ ≠ j₂) :
      Disjoint (r₆' j₁).support (r₆' j₂).interiorSupport := by
    rw [Set.disjoint_left]; intro x hx1 hx2
    by_cases hb : x ∈ (r₆' j₁).surface.attachingBoundary.support
    · exact Set.disjoint_left.mp (hdisj_b5 j₂) hx2 (hatt_b5 j₁ hb)
    · exact Set.disjoint_left.mp (hpw6 hne) ((r₆' j₁).interiorSupport_eq.symm ▸ ⟨hx1, hb⟩) hx2
  let K_rest (j : NegIdx) : Set complexTwoSpace :=
    K_keep₀ ∪ ⋃ j' : {j' : NegIdx // j' ≠ j}, (stage_new j'.1).support
  have hKkeep_cpt : IsCompact K_keep₀ :=
    ((ft02_isCompact_body5 dec).union T6₀.compactL).union
      (isCompact_iUnion fun jP => (dec.stage6 jP.1).compact_support)
  have hKrest_cpt (j : NegIdx) : IsCompact (K_rest j) :=
    hKkeep_cpt.union (isCompact_iUnion fun j' => (stage_new j'.1).compact_support)
  have hsupp_eq (j : NegIdx) : (stage_new j).support ∪ K_rest j = T6₀.tower.support ∪ T6₀.L := by
    rw [htow, dec.rebuildTower_support]
    ext x; constructor
    · rintro (hj | (((hb | hL) | hp) | ho))
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j.1, by change x ∈ (r₆' j.1).support; rw [hr₆'_neg j]; exact hj⟩))
      · exact Or.inl (Or.inl hb)
      · exact Or.inr hL
      · rcases mem_iUnion.mp hp with ⟨jP, hjP⟩
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨jP.1, by change x ∈ (r₆' jP.1).support; rw [hr₆'_pos jP]; exact hjP⟩))
      · rcases mem_iUnion.mp ho with ⟨j', hj'⟩
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j'.1.1, by change x ∈ (r₆' j'.1.1).support; rw [hr₆'_neg j'.1]; exact hj'⟩))
    · rintro ((hb | hs) | hL)
      · exact Or.inr (Or.inl (Or.inl (Or.inl hb)))
      · rcases mem_iUnion.mp hs with ⟨j', hj'⟩
        by_cases hn : dec.isPlus5 j' = false
        · have hj's : x ∈ (stage_new ⟨j', hn⟩).support := hr₆'_neg ⟨j', hn⟩ ▸ hj'
          by_cases heq : (⟨j', hn⟩ : NegIdx) = j
          · exact Or.inl (heq ▸ hj's)
          · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨⟨j', hn⟩, heq⟩, hj's⟩))
        · have hp : dec.isPlus5 j' = true := Bool.eq_true_of_not_eq_false hn
          exact Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j', hp⟩, hr₆'_pos ⟨j', hp⟩ ▸ hj'⟩)))
      · exact Or.inr (Or.inl (Or.inl (Or.inr hL)))
  have hKrest_disj (j : NegIdx) : Disjoint (K_rest j) (stage_new j).interiorSupport := by
    refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left ?_ (hL_disj j)) ?_) ?_
    · exact (hr₆'_neg j ▸ hdisj_b5 j.1).symm
    · refine disjoint_iUnion_left.mpr fun jP => ?_
      have hne : jP.1 ≠ j.1 := fun he => by have := jP.2; rw [he, j.2] at this; cases this
      exact (hr₆'_pos jP ▸ hr₆'_neg j ▸ hdisj_other_supp hne)
    · refine disjoint_iUnion_left.mpr fun ⟨j', hne⟩ => ?_
      exact (hr₆'_neg j' ▸ hr₆'_neg j ▸ hdisj_other_supp fun he => hne (Subtype.ext he))
  have hh : ∀ j, Continuous (h j) := fun j =>
    continuous_iff_continuousAt.mpr fun v => (hsm j v).continuousAt
  -- Induct over `s : Finset NegIdx`, precomposing `T_s` via `ft02_precompose_sixLevel` one stage at a time!
  have hind (s : Finset NegIdx) :
      ∃ (T_s : P1BDirectRerootedSixLevel D H5.U k),
        T_s.tower = T6₀.tower ∧ T_s.L = T6₀.L ∧ T_s.R = T6₀.R ∧ T_s.t₀ = T6₀.t₀ ∧
        T_s.innerBoundary = T6₀.innerBoundary ∧
        HEq T_s.collar T6₀.collar ∧ T_s.collar.collarMap = T6₀.collar.collarMap ∧
        HEq T_s.D_o T6₀.D_o ∧ HEq T_s.U_mod T6₀.U_mod ∧
        T_s.W ⊆ T6₀.W ∧ T_s.Φ '' T_s.W ⊆ T6₀.Φ '' T6₀.W ∧
        EqOn T_s.Φ T6₀.Φ (T6₀.tower.support ∪ T6₀.L) ∧
        T_s.Φ =ᶠ[𝓝ˢ K_keep₀] T6₀.Φ ∧
        (∀ j, T_s.Φ =ᶠ[𝓝ˢ (stage_new j).surface.attachingBoundary.support] T6₀.Φ) ∧
        (∀ j, ∀ p ∈ (stage_new j).surface.sites.sites, T_s.Φ =ᶠ[𝓝ˢ ((stage_new j).cap p).image] T6₀.Φ) ∧
        (∀ j ∈ s, ∃ Φ_j : complexTwoSpace → M,
          (∀ o : (stage_new j).Outlet, T_s.Φ =ᶠ[𝓝ˢ ((stage_new j).outletCircle o).support] Φ_j) ∧
          (∀ p : (stage_new j).surface.sites.sites,
            (T_s.Φ ∘ ((stage_new j).surface.outgoingBoundary (p, .second)).chart) =ᶠ[𝓝ˢ attachingCircle]
              (T6₀.Φ ∘ (stage_new j).surface.chart ∘ swarmNormalGauge (h j) (hh j) ∘
                (stage_new j).surface.sites.outletChart p.1 .second 1))) ∧
        (∀ j ∉ s, T_s.Φ =ᶠ[𝓝ˢ (stage_new j).support] T6₀.Φ) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨T6₀, rfl, rfl, rfl, rfl, rfl, HEq.rfl, rfl, HEq.rfl, HEq.rfl, Subset.rfl, Subset.rfl,
        eqOn_refl _ _, EventuallyEq.rfl, fun _ => EventuallyEq.rfl, fun _ _ _ => EventuallyEq.rfl,
        by simp, fun _ _ => EventuallyEq.rfl⟩
    | @insert j₀ s hj₀ ih =>
      obtain ⟨T_s, htw_s, hL_s, hR_s, ht0_s, hib_s, hcolH_s, hcol_s, hDo_s, hUm_s,
        hW_s, hImg_s, hEq_s, hKeep_s, hAtt_s, hCap_s, hDone_s, hRem_s⟩ := ih
      have hBase_s : T6₀.tower.support ∪ T6₀.L ⊆ T_s.W := by
        rw [← htw_s, ← hL_s]; exact T_s.base_sub
      have hSupp_s : (stage_new j₀).support ⊆ T_s.W :=
        (subset_union_left.trans (hsupp_eq j₀).subset).trans hBase_s
      have hRest_s : K_rest j₀ ⊆ T_s.W :=
        (subset_union_right.trans (hsupp_eq j₀).subset).trans hBase_s
      obtain ⟨W_n, ψ, ψ_i, hWno, hWn_sub, hSK_n, hψm, hψim, hLn, hRn,
        hψcd, hψicd, hψbij, hψfix, hψ_rest, hψ_att, hψ_cap, hψ_sec⟩ :=
        l4BodyPush_surfaceGauge_openDiffeo (stage_new j₀) (h j₀) (hsm j₀) (hbase j₀) (hfirst j₀)
          T_s.openW (hKrest_cpt j₀) hSupp_s hRest_s
          ((hKrest_disj j₀).mono_right (sdiff_subset.trans subset_union_left))
      have hBase_n : T_s.tower.support ∪ T_s.L ⊆ W_n := by
        rw [htw_s, hL_s, ← hsupp_eq j₀]; exact hSK_n
      have hFix_n : ∀ z ∈ T_s.tower.support ∪ T_s.L, ψ z = z := fun z hz =>
        hψfix z (by rw [hsupp_eq j₀, ← htw_s, ← hL_s]; exact hz)
      let T_n := ft02_precompose_sixLevel T_s hWno hWn_sub hBase_n hψm hψim hLn hRn
        hψcd hψicd hψbij hFix_n
      have hTn_phi : T_n.Φ = T_s.Φ ∘ ψ := rfl
      have hTn_img : T_n.Φ '' T_n.W ⊆ T_s.Φ '' T_s.W := by
        rintro _ ⟨z, hz, rfl⟩; exact ⟨ψ z, hWn_sub (hψm hz), rfl⟩
      have hTn_rest : T_n.Φ =ᶠ[𝓝ˢ (K_rest j₀)] T_s.Φ := hψ_rest.fun_comp T_s.Φ
      have hOther_sub (j : NegIdx) (hne : j ≠ j₀) : (stage_new j).support ⊆ K_rest j₀ :=
        (subset_iUnion (fun x : {j' : NegIdx // j' ≠ j₀} => (stage_new x.1).support) ⟨j, hne⟩).trans
          subset_union_right
      refine ⟨T_n, htw_s, hL_s, hR_s, ht0_s, hib_s, hcolH_s, hcol_s, hDo_s, hUm_s,
        hWn_sub.trans hW_s, hTn_img.trans hImg_s,
        fun z hz => by
          change T_s.Φ (ψ z) = T6₀.Φ z
          rw [hψfix z ((hsupp_eq j₀).symm ▸ hz)]; exact hEq_s hz,
        (hTn_rest.filter_mono (nhdsSet_mono subset_union_left)).trans hKeep_s,
        fun j => ?_, fun j p hp => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · by_cases heq : j = j₀
        · subst heq; exact (hψ_att.fun_comp T_s.Φ).trans (hAtt_s j)
        · exact (hTn_rest.filter_mono (nhdsSet_mono ((stage_new j).inlet_subset.trans
            (hOther_sub j heq)))).trans (hAtt_s j)
      · by_cases heq : j = j₀
        · subst heq; exact ((hψ_cap p hp).fun_comp T_s.Φ).trans (hCap_s j p hp)
        · have hcap_sub : ((stage_new j).cap p).image ⊆ (stage_new j).support := fun x hx => by
            by_cases hi : x ∈ ((stage_new j).cap p).interiorImage
            · exact Or.inr ⟨rfl, p, hp, hi⟩
            · have hb : x ∈ ((stage_new j).cap p).attachingBoundary.support := by
                rw [FramedSurface.image_eq_interior_union_boundary] at hx; exact hx.resolve_left hi
              rw [((stage_new j).boundaryMatches rfl ⟨p, hp⟩).framedCircle_image_eq] at hb
              exact Or.inl ((stage_new j).surface.outgoingBoundary_subset_interior (⟨p, hp⟩, .first) hb).1
          exact (hTn_rest.filter_mono (nhdsSet_mono (hcap_sub.trans (hOther_sub j heq)))).trans (hCap_s j p hp)
      · rcases Finset.mem_insert.mp hj with hjj | hjs
        · cases hjj.symm
          have hgerm0 : T_s.Φ =ᶠ[𝓝ˢ (stage_new j₀).support] T6₀.Φ := hRem_s j₀ hj₀
          refine ⟨T6₀.Φ ∘ ψ, fun o => ?_, fun p => ?_⟩
          · obtain ⟨V, hVn, hVeq⟩ := Filter.eventually_iff_exists_mem.mp hgerm0
            obtain ⟨V', hV'o, hSV', hV'V⟩ := _root_.mem_nhdsSet_iff_exists.mp hVn
            have hpre : W_n ∩ ψ ⁻¹' V' ∈ 𝓝ˢ ((stage_new j₀).outletCircle o).support :=
              (hψcd.continuousOn.isOpen_inter_preimage hWno hV'o).mem_nhdsSet.mpr fun z hz => by
                have hzs : z ∈ (stage_new j₀).support := (stage_new j₀).nostrict ((stage_new j₀).tips o hz)
                exact ⟨hSK_n (Or.inl hzs), by rw [mem_preimage, hψfix z (Or.inl hzs)]; exact hSV' hzs⟩
            exact Filter.eventually_of_mem hpre fun z hz => hVeq _ (hV'V hz.2)
          · have hcomp0 : (T_s.Φ ∘ (stage_new j₀).surface.chart ∘ swarmNormalGauge (h j₀) (hh j₀) ∘
                (stage_new j₀).surface.sites.outletChart p.1 .second 1) =ᶠ[𝓝ˢ attachingCircle]
                (T6₀.Φ ∘ (stage_new j₀).surface.chart ∘ swarmNormalGauge (h j₀) (hh j₀) ∘
                (stage_new j₀).surface.sites.outletChart p.1 .second 1) := by
              rw [Filter.EventuallyEq, eventually_nhdsSet_iff_forall]
              rintro _ ⟨u, rfl⟩
              have hpt : ((stage_new j₀).surface.chart ∘ swarmNormalGauge (h j₀) (hh j₀) ∘
                  (stage_new j₀).surface.sites.outletChart p.1 .second 1) (circleInPlane u) ∈
                  (stage_new j₀).support := by
                simp only [comp_apply, HandleSites.outletChart_on_circle, swarmNormalGauge_zero]
                exact Or.inl ((stage_new j₀).surface.image_eq ▸
                  ⟨(_, 0), ⟨((stage_new j₀).surface.sites.axisCircles_subset_interior
                    ((stage_new j₀).surface.sites.generatingCircle_axisCircles p.2 .second u)).1, rfl⟩, rfl⟩)
              have hca : ContinuousAt
                  ((stage_new j₀).surface.chart ∘ swarmNormalGauge (h j₀) (hh j₀) ∘
                    (stage_new j₀).surface.sites.outletChart p.1 .second 1) (circleInPlane u) :=
                (((stage_new j₀).surface.diffeoOn.localDiffeoAt _ (by
                    rw [HandleSites.outletChart_on_circle, swarmNormalGauge_zero]
                    exact ⟨((stage_new j₀).surface.sites.axisCircles_subset_interior
                      ((stage_new j₀).surface.sites.generatingCircle_axisCircles p.2 .second u)).1, rfl⟩)).smoothAt.continuousAt.comp
                  (swarmNormalGauge (h j₀) (hh j₀)).continuous.continuousAt).comp
                  (((stage_new j₀).surface.sites.outletChart_diffeoOn .second p.2
                    fun x => SmoothAt.const x (1 : unitCircle)).localDiffeoAt _
                    (circleInPlane_attachingCircle u)).smoothAt.continuousAt
              exact (hgerm0.filter_mono (nhds_le_nhdsSet hpt)).comp_tendsto hca
            exact ((hψ_sec (hh j₀) p).fun_comp T_s.Φ).trans hcomp0
        · have hjne : j ≠ j₀ := fun he => hj₀ (he ▸ hjs)
          obtain ⟨Φ_j, hΦj_o, hΦj_sec⟩ := hDone_s j hjs
          have hgj : T_n.Φ =ᶠ[𝓝ˢ (stage_new j).support] T_s.Φ :=
            hTn_rest.filter_mono (nhdsSet_mono (hOther_sub j hjne))
          refine ⟨Φ_j, fun o => (hgj.filter_mono (nhdsSet_mono
              (((stage_new j).tips o).trans (stage_new j).nostrict))).trans (hΦj_o o), fun p => ?_⟩
          have hsub_o : ((stage_new j).surface.outgoingBoundary (p, .second)).support ⊆ (stage_new j).support :=
            fun _ hx => Or.inl ((stage_new j).surface.outgoingBoundary_subset_interior (p, .second) hx).1
          exact (ft02_germ_comp_framedCircle _ (hgj.filter_mono (nhdsSet_mono hsub_o))).trans (hΦj_sec p)
      · have hjne : j ≠ j₀ := fun he => hj (Finset.mem_insert.mpr (Or.inl he))
        have hjns : j ∉ s := fun hs => hj (Finset.mem_insert.mpr (Or.inr hs))
        exact (hTn_rest.filter_mono (nhdsSet_mono (hOther_sub j hjne))).trans (hRem_s j hjns)
  obtain ⟨T6', htw, hL, hR, ht0, hib, hcolH, hcol, hDo, hUm, hW, hImg, hEq, hKeep, hAtt, hCap, hDone, hRem⟩ :=
    hind S
  have hBaseEq : T6'.baseCarrier = T6₀.baseCarrier := by
    unfold P1BDirectRerootedSixLevel.baseCarrier
    rw [htw, hL, hcol]
    congr 1
    exact image_congr hEq
  exact ⟨T6', htw, hh, hL, hR, ht0, hib, hcolH, hcol, hDo, hUm, hBaseEq, hW, hImg,
    hEq, hKeep, hAtt, hCap, hDone, hRem⟩

theorem p1bStep3_twist_grafted_stage6_germ_of_gauges
    {T_orig : Tower} (dec : SixLevelTowerDecomp T_orig)
    {k : OG.κ} (T6₀ : P1BDirectRerootedSixLevel D H5.U k)
    (stage_new : {j : dec.Stage5Idx // dec.isPlus5 j = false} → TowerStage .partiallyCapped)
    (htow : T6₀.tower = dec.rebuildTower (dec.replaceMinusStage6 stage_new))
    (hL_disj : ∀ j, Disjoint T6₀.L (stage_new j).interiorSupport)
    (h : ∀ j, (stage_new j).surface.sites.ambientSurface → unitCircle)
    (hsm : ∀ j v, SmoothAt (h j) v)
    (hbase : ∀ j, ∀ v ∈ (stage_new j).surface.sites.sphereChartSource,
      h j =ᶠ[𝓝 ((stage_new j).surface.sites.sphereInclusion v)] (fun _ => 1))
    (hfirst : ∀ j, ∀ p ∈ (stage_new j).surface.sites.sites, ∀ x,
      h j =ᶠ[𝓝 ((stage_new j).surface.sites.generatingCircle p .first x)] (fun _ => 1)) :
    let K_keep₀ : Set complexTwoSpace :=
      dec.body5Support ∪ T6₀.L ∪
        ⋃ jP : {j : dec.Stage5Idx // dec.isPlus5 j = true}, (dec.stage6 jP.1).support
    ∃ (T6' : P1BDirectRerootedSixLevel D H5.U k)
      (_ht : T6'.tower = T6₀.tower)
      (hh : ∀ j, Continuous (h j))
      (Φ_tw : {j : dec.Stage5Idx // dec.isPlus5 j = false} → complexTwoSpace → M),
      T6'.L = T6₀.L ∧ T6'.R = T6₀.R ∧ T6'.t₀ = T6₀.t₀ ∧
      T6'.innerBoundary = T6₀.innerBoundary ∧
      HEq T6'.collar T6₀.collar ∧
      T6'.collar.collarMap = T6₀.collar.collarMap ∧
      HEq T6'.D_o T6₀.D_o ∧
      HEq T6'.U_mod T6₀.U_mod ∧
      T6'.baseCarrier = T6₀.baseCarrier ∧
      T6'.W ⊆ T6₀.W ∧
      T6'.Φ '' T6'.W ⊆ T6₀.Φ '' T6₀.W ∧
      EqOn T6'.Φ T6₀.Φ (T6₀.tower.support ∪ T6₀.L) ∧
      T6'.Φ =ᶠ[𝓝ˢ K_keep₀] T6₀.Φ ∧
      (∀ j, T6'.Φ =ᶠ[𝓝ˢ (stage_new j).surface.attachingBoundary.support] T6₀.Φ) ∧
      (∀ j, ∀ p ∈ (stage_new j).surface.sites.sites, T6'.Φ =ᶠ[𝓝ˢ ((stage_new j).cap p).image] T6₀.Φ) ∧
      (∀ j (o : (stage_new j).Outlet),
        T6'.Φ =ᶠ[𝓝ˢ ((stage_new j).outletCircle o).support] Φ_tw j) ∧
      (∀ j (p : (stage_new j).surface.sites.sites),
        (T6'.Φ ∘ ((stage_new j).surface.outgoingBoundary (p, .second)).chart) =ᶠ[𝓝ˢ attachingCircle]
          (T6₀.Φ ∘ (stage_new j).surface.chart ∘ swarmNormalGauge (h j) (hh j) ∘
            (stage_new j).surface.sites.outletChart p.1 .second 1)) := by
  classical
  have _ : Finite dec.Stage5Idx := dec.finite_stage5Idx
  let _ : Fintype {j : dec.Stage5Idx // dec.isPlus5 j = false} := Fintype.ofFinite _
  obtain ⟨T6', htw, hh, hL, hR, ht0, hib, hcolH, hcol, hDo, hUm, hBase, hW, hImg,
    hEq, hKeep, hAtt, hCap, hDone, _⟩ :=
    p1bStep3_twist_grafted_stage6_germ_on_finset dec T6₀ stage_new htow hL_disj
      h hsm hbase hfirst Finset.univ
  have hex_j (j : {j : dec.Stage5Idx // dec.isPlus5 j = false}) := hDone j (Finset.mem_univ j)
  choose Φ_tw hΦtw_o hΦtw_sec using hex_j
  exact ⟨T6', htw, hh, Φ_tw, hL, hR, ht0, hib, hcolH, hcol, hDo, hUm, hBase, hW, hImg,
    hEq, hKeep, hAtt, hCap, hΦtw_o, hΦtw_sec⟩

/-- **Integer-Vector Grafted Stage-6 Twist (`p1bStep3_twist_grafted_stage6_germ`)**:
Specialization of `p1bStep3_twist_grafted_stage6_germ_of_gauges` to ANY integer twist vector
`twist_m j : ScaledDisk → ℤ` (even OR odd — non-spin safe!), realizing
`l4BodyPush_localizedCirclePow (twist_m j p)` on every `(-)`-side Stage-6 `.second` generator
while preserving `tower`, `baseCarrier`, `collar`, `D_o`, `U_mod`, and exact `𝓝ˢ K_keep₀` germs! -/
theorem p1bStep3_twist_grafted_stage6_germ
    {T_orig : Tower} (dec : SixLevelTowerDecomp T_orig)
    {k : OG.κ} (T6₀ : P1BDirectRerootedSixLevel D H5.U k)
    (stage_new : {j : dec.Stage5Idx // dec.isPlus5 j = false} → TowerStage .partiallyCapped)
    (htow : T6₀.tower = dec.rebuildTower (dec.replaceMinusStage6 stage_new))
    (hL_disj : ∀ j, Disjoint T6₀.L (stage_new j).interiorSupport)
    (twist_m : {j : dec.Stage5Idx // dec.isPlus5 j = false} → ScaledDisk → ℤ) :
    let K_keep₀ : Set complexTwoSpace :=
      dec.body5Support ∪ T6₀.L ∪
        ⋃ jP : {j : dec.Stage5Idx // dec.isPlus5 j = true}, (dec.stage6 jP.1).support
    ∃ (T6' : P1BDirectRerootedSixLevel D H5.U k)
      (_ht : T6'.tower = T6₀.tower)
      (h : ∀ j, (stage_new j).surface.sites.ambientSurface → unitCircle)
      (hh : ∀ j, Continuous (h j))
      (Φ_tw : {j : dec.Stage5Idx // dec.isPlus5 j = false} → complexTwoSpace → M),
      T6'.L = T6₀.L ∧ T6'.R = T6₀.R ∧ T6'.t₀ = T6₀.t₀ ∧
      T6'.innerBoundary = T6₀.innerBoundary ∧
      HEq T6'.collar T6₀.collar ∧
      T6'.collar.collarMap = T6₀.collar.collarMap ∧
      HEq T6'.D_o T6₀.D_o ∧
      HEq T6'.U_mod T6₀.U_mod ∧
      T6'.baseCarrier = T6₀.baseCarrier ∧
      T6'.W ⊆ T6₀.W ∧
      T6'.Φ '' T6'.W ⊆ T6₀.Φ '' T6₀.W ∧
      EqOn T6'.Φ T6₀.Φ (T6₀.tower.support ∪ T6₀.L) ∧
      T6'.Φ =ᶠ[𝓝ˢ K_keep₀] T6₀.Φ ∧
      (∀ j, T6'.Φ =ᶠ[𝓝ˢ (stage_new j).surface.attachingBoundary.support] T6₀.Φ) ∧
      (∀ j, ∀ p ∈ (stage_new j).surface.sites.sites, T6'.Φ =ᶠ[𝓝ˢ ((stage_new j).cap p).image] T6₀.Φ) ∧
      (∀ j, ∀ p ∈ (stage_new j).surface.sites.sites,
        h j ∘ (stage_new j).surface.sites.generatingCircle p .second =
          l4BodyPush_localizedCirclePow (twist_m j p)) ∧
      (∀ j (o : (stage_new j).Outlet),
        T6'.Φ =ᶠ[𝓝ˢ ((stage_new j).outletCircle o).support] Φ_tw j) ∧
      (∀ j (p : (stage_new j).surface.sites.sites),
        (T6'.Φ ∘ ((stage_new j).surface.outgoingBoundary (p, .second)).chart) =ᶠ[𝓝ˢ attachingCircle]
          (T6₀.Φ ∘ (stage_new j).surface.chart ∘ swarmNormalGauge (h j) (hh j) ∘
            (stage_new j).surface.sites.outletChart p.1 .second 1)) := by
  classical
  have hg (j : {j : dec.Stage5Idx // dec.isPlus5 j = false}) :=
    l4BodyPush_stage3_handleGauge (stage_new j).surface.sites (twist_m j)
  choose h hsm hgen hbase hfirst using hg
  obtain ⟨T6', ht, hh, Φ_tw, hL, hR, ht0, hib, hcolH, hcol, hDo, hUm, hBase, hW, hImg,
    hEq, hKeep, hAtt, hCap, hΦo, hSec⟩ :=
    p1bStep3_twist_grafted_stage6_germ_of_gauges dec T6₀ stage_new htow hL_disj h hsm hbase hfirst
  exact ⟨T6', ht, h, hh, Φ_tw, hL, hR, ht0, hib, hcolH, hcol, hDo, hUm, hBase, hW, hImg,
    hEq, hKeep, hAtt, hCap, hgen, hΦo, hSec⟩

/-- **Single-Outlet Germ-Preserving Stage-6 Twist (`p1bStep3_twist_single_outlet_on_sixLevel`)**:
Twists **ONLY** one `(-)`-side Stage-6 site `(j₀, p₀)` by `m : ℤ` (`l4BodyPush_localizedCirclePow m`),
fixing `𝓝ˢ` of `K_keep₀`, EVERY other `stage_new j` (`j ≠ j₀`), AND EVERY other `.second` outlet
`(q, .second)` (`q ≠ p₀`) of `stage_new j₀` **identically**! -/
theorem p1bStep3_twist_single_outlet_on_sixLevel
    {T_orig : Tower} (dec : SixLevelTowerDecomp T_orig)
    {k : OG.κ} (T6₀ : P1BDirectRerootedSixLevel D H5.U k)
    (stage_new : {j : dec.Stage5Idx // dec.isPlus5 j = false} → TowerStage .partiallyCapped)
    (htow : T6₀.tower = dec.rebuildTower (dec.replaceMinusStage6 stage_new))
    (hL_disj : ∀ j, Disjoint T6₀.L (stage_new j).interiorSupport)
    (j₀ : {j : dec.Stage5Idx // dec.isPlus5 j = false})
    (p₀ : (stage_new j₀).surface.sites.sites) (m : ℤ) :
    let K_keep₀ : Set complexTwoSpace :=
      dec.body5Support ∪ T6₀.L ∪
        ⋃ jP : {j : dec.Stage5Idx // dec.isPlus5 j = true}, (dec.stage6 jP.1).support
    ∃ (T6' : P1BDirectRerootedSixLevel D H5.U k)
      (_ht : T6'.tower = T6₀.tower)
      (h₀ : (stage_new j₀).surface.sites.ambientSurface → unitCircle)
      (hh₀ : Continuous h₀),
      T6'.baseCarrier = T6₀.baseCarrier ∧
      T6'.L = T6₀.L ∧ T6'.R = T6₀.R ∧ T6'.t₀ = T6₀.t₀ ∧
      T6'.collar.collarMap = T6₀.collar.collarMap ∧
      HEq T6'.D_o T6₀.D_o ∧ HEq T6'.U_mod T6₀.U_mod ∧
      T6'.W ⊆ T6₀.W ∧ T6'.Φ '' T6'.W ⊆ T6₀.Φ '' T6₀.W ∧
      EqOn T6'.Φ T6₀.Φ (T6₀.tower.support ∪ T6₀.L) ∧
      T6'.Φ =ᶠ[𝓝ˢ K_keep₀] T6₀.Φ ∧
      (∀ j, j ≠ j₀ → T6'.Φ =ᶠ[𝓝ˢ (stage_new j).support] T6₀.Φ) ∧
      (∀ q : (stage_new j₀).surface.sites.sites, q ≠ p₀ →
        (T6'.Φ ∘ ((stage_new j₀).surface.outgoingBoundary (q, .second)).chart) =ᶠ[𝓝ˢ attachingCircle]
          (T6₀.Φ ∘ ((stage_new j₀).surface.outgoingBoundary (q, .second)).chart)) ∧
      h₀ ∘ (stage_new j₀).surface.sites.generatingCircle p₀.1 .second =
        l4BodyPush_localizedCirclePow m ∧
      (T6'.Φ ∘ ((stage_new j₀).surface.outgoingBoundary (p₀, .second)).chart) =ᶠ[𝓝ˢ attachingCircle]
        (T6₀.Φ ∘ (stage_new j₀).surface.chart ∘ swarmNormalGauge h₀ hh₀ ∘
          (stage_new j₀).surface.sites.outletChart p₀.1 .second 1) := by
  classical
  obtain ⟨f₀, hf₀_sm, hf₀_gen, hf₀_base, hf₀_other⟩ :=
    (stage_new j₀).surface.sites.extend_circle_map_from_generator p₀.2 .second
      (l4BodyPush_localizedCirclePow_smoothAt m) (l4BodyPush_localizedCirclePow_eq_one_near_compl m)
  let h : ∀ j : {j : dec.Stage5Idx // dec.isPlus5 j = false},
      (stage_new j).surface.sites.ambientSurface → unitCircle := fun j =>
    if hj : j = j₀ then hj ▸ f₀ else fun _ => 1
  have hsm : ∀ j v, SmoothAt (h j) v := fun j v => by
    dsimp only [h]; split_ifs with hj
    · subst hj; exact hf₀_sm v
    · exact SmoothAt.const _ _
  have hbase : ∀ j, ∀ v ∈ (stage_new j).surface.sites.sphereChartSource,
      h j =ᶠ[𝓝 ((stage_new j).surface.sites.sphereInclusion v)] (fun _ => 1) := fun j v hv => by
    dsimp only [h]; split_ifs with hj
    · subst hj; exact hf₀_base v hv
    · exact EventuallyEq.rfl
  have hfirst : ∀ j, ∀ p ∈ (stage_new j).surface.sites.sites, ∀ x,
      h j =ᶠ[𝓝 ((stage_new j).surface.sites.generatingCircle p .first x)] (fun _ => 1) := fun j p hp x => by
    dsimp only [h]; split_ifs with hj
    · subst hj; exact hf₀_other p hp .first (Or.inr (by decide)) x
    · exact EventuallyEq.rfl
  obtain ⟨T6', ht, hh, hL, hR, ht0, _, _, hcol, hDo, hUm, hBase, hW, hImg,
    hEq, hKeep, _, _, hDone, hRem⟩ :=
    p1bStep3_twist_grafted_stage6_germ_on_finset dec T6₀ stage_new htow hL_disj
      h hsm hbase hfirst {j₀}
  obtain ⟨_, _, hSec⟩ := hDone j₀ (Finset.mem_singleton_self j₀)
  have hh₀_eq : h j₀ = f₀ := dite_eq_left rfl
  have hh₀_c : Continuous f₀ := hh₀_eq ▸ hh j₀
  refine ⟨T6', ht, f₀, hh₀_c, hBase, hL, hR, ht0, hcol, hDo, hUm, hW, hImg, hEq, hKeep,
    fun j hne => hRem j (Finset.notMem_singleton.mpr hne), ?_, hf₀_gen, ?_⟩
  · intro q hqne
    have hsec_q := hSec q
    have hq_one : ∀ u : unitCircle,
        f₀ =ᶠ[𝓝 ((stage_new j₀).surface.sites.generatingCircle q.1 .second u)] (fun _ => 1) :=
      fun u => hf₀_other q.1 q.2 .second (Or.inl fun he => hqne (Subtype.ext he.symm)) u
    refine hsec_q.trans ?_
    rw [Filter.EventuallyEq, eventually_nhdsSet_iff_forall]
    rintro _ ⟨u, rfl⟩
    have hca : ContinuousAt
        (Prod.fst ∘ (stage_new j₀).surface.sites.outletChart q.1 .second 1) (circleInPlane u) :=
      continuous_fst.continuousAt.comp
        (((stage_new j₀).surface.sites.outletChart_diffeoOn .second q.2
          fun x => SmoothAt.const x (1 : unitCircle)).localDiffeoAt _
          (circleInPlane_attachingCircle u)).smoothAt.continuousAt
    have hev := (hq_one u).comp_tendsto (show Filter.Tendsto
      (Prod.fst ∘ (stage_new j₀).surface.sites.outletChart q.1 .second 1)
      (𝓝 (circleInPlane u)) (𝓝 ((stage_new j₀).surface.sites.generatingCircle q.1 .second u)) by
      simpa [ContinuousAt, comp_apply, HandleSites.outletChart_on_circle] using hca)
    filter_upwards [hev] with z hz
    change T6₀.Φ ((stage_new j₀).surface.chart
      (swarmNormalGauge (h j₀) (hh j₀) ((stage_new j₀).surface.sites.outletChart q.1 .second 1 z))) =
      T6₀.Φ (((stage_new j₀).surface.outgoingBoundary (q, .second)).chart z)
    have hsw : swarmNormalGauge (h j₀) (hh j₀)
        ((stage_new j₀).surface.sites.outletChart q.1 .second 1 z) =
        (stage_new j₀).surface.sites.outletChart q.1 .second 1 z := by
      apply Prod.ext
      · rfl
      · change (h j₀ _).1 * _ = _
        have hz' : f₀ ((stage_new j₀).surface.sites.outletChart q.1 .second 1 z).1 = 1 := hz
        rw [hh₀_eq, hz']; simp
    have hrot1 : (stage_new j₀).surface.outletRotation (q, .second) = 1 :=
      (stage_new j₀).freeFactorUntwisted (q, .second) (Or.inr rfl)
    rw [hsw, (stage_new j₀).surface.outgoingBoundary_eq, hrot1]
    rfl
  · convert hSec p₀ using 2; simp [hh₀_eq]

end GraftedStage6GermTwist

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_local_collar_chart_of_embedded
#print axioms Poincare4DModern.Core.p1bStep3_transport_outletDisk_of_rechart
#print axioms Poincare4DModern.Core.p1bStep3_twist_grafted_stage6_germ_on_finset
#print axioms Poincare4DModern.Core.p1bStep3_twist_grafted_stage6_germ_of_gauges
#print axioms Poincare4DModern.Core.p1bStep3_twist_grafted_stage6_germ
#print axioms Poincare4DModern.Core.p1bStep3_twist_single_outlet_on_sixLevel

