import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_04B1_P2RichPrep4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_04A3_CloseP3PreRich4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_41_RichInactiveBaseCapPrep4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_23_RichTubeOutput4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_27_PushDownExactAnnuli4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_29_RichLocalityBudget4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_18_LocallyFiniteDriver4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_22_RichTubePrepared4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_23_PatchDualRoom4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_26_RichInnerCapRooms4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_27_RichCoreToFrameClear4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_28_ScaledInnerFamilyGlue4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_M2_04D1A_HandlePrepAndLocalPush4D
import Batteries.Tactic.OpenPrivate

/-!
# Pillar 1B Direct V2 Step 3A — Unconditional Closure of `P1BStep3P181S3_S1_Piece2Rich` (`FillTwist_04B2`)
(`OAI_SwarmP1BDirect_Step3_FillTwist_04B2_CloseP2Rich4D`)

Unconditionally closes **`P1BStep3P181S3_S1_Piece2Rich`** (`P2_rich`, `k = 0`) and reduces
both `P1BStep3Prop181_Step1_Half1Height2AndR6Minus` and the frozen Pillar B theorem
`Poincare4DModern.Core.hP1B_v3` to the **single** remaining assumption
`P1BStep3P181S3_S1_Piece1Rich` (`k = 1`):

- **`p1bStep3_fillTwist_piece2Rich_uncond : P1BStep3P181S3_S1_Piece2Rich`**
- **`p1bStep3_fillTwist_step1_of_P1Rich_only : P1BStep3P181S3_S1_Piece1Rich → P1BStep3Prop181_Step1_Half1Height2AndR6Minus`**
- **`p1bStep3_fillTwist_hP1B_v3_of_P1Rich_only : P1BStep3P181S3_S1_Piece1Rich → hP1B_v3`**

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private close3A_exists_precompact_open from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04A3_CloseP3AndAssemblyK2_4D
open private fplus06c2_rem2_sub_rem34 fplus06c2_rem34_sub_chart fplus06c2_regularInterior_disj_towerAboveRoot from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C2_PushEmbeddedCapsToR3Patch4D
open private fplus06c1_subCap_zero_framing from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C1_UnembedAndPatchNecks4D

section CloseP2Rich

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}
  {P0 : P1BStep3Prop181Step0Data C1 S0}

/-! ## Section 1 — Point-Set, Surface, & Transversality Helpers -/

omit [SecondCountableTopology M] in
private lemma fillTwist_04b2_transv_congr_left
    {f₁ f₂ g : Euc2 → M} {x u : Euc2}
    (hev : f₁ =ᶠ[𝓝 x] f₂)
    (htr : IsManifoldTransverseAt 4 f₁ g x u) :
    IsManifoldTransverseAt 4 f₂ g x u := by
  intro hEq
  have hx : f₁ x = f₂ x := hev.eq_of_nhds
  have hspan := htr (hx.trans hEq)
  dsimp only [IsManifoldTransverseAt] at hspan ⊢
  have hfd : fderiv ℝ (chartAt Euc4 (f₂ x) ∘ f₂) x = fderiv ℝ (chartAt Euc4 (f₁ x) ∘ f₁) x := by
    rw [← hx]
    exact (hev.symm.mono fun w hw => congrArg (chartAt Euc4 (f₁ x)) hw).fderiv_eq
  rw [hfd, ← hx]
  exact hspan

omit [SecondCountableTopology M] in
private lemma fillTwist_04b2_transv_first_scale
    {f g : Euc2 → M} {x u : Euc2} {c : ℝ} (hc : c ≠ 0)
    (hf : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ f)
    (htr : IsManifoldTransverseAt 4 f g (c • x) u) :
    IsManifoldTransverseAt 4 (fun w => f (c • w)) g x u := by
  intro hEq
  let e := chartAt Euc4 (f (c • x))
  have hdiff : DifferentiableAt ℝ (e ∘ f) (c • x) :=
    ((contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds
      (mem_chart_source Euc4 (f (c • x))))).comp _ hf.contMDiffAt).contDiffAt.differentiableAt (by simp)
  have hch : fderiv ℝ (e ∘ fun w : Euc2 => f (c • w)) x =
      (fderiv ℝ (e ∘ f) (c • x)).comp (c • ContinuousLinearMap.id ℝ Euc2) :=
    (hdiff.hasFDerivAt.comp x (c • ContinuousLinearMap.id ℝ Euc2).hasFDerivAt).fderiv
  have hsurj : Function.Surjective (c • ContinuousLinearMap.id ℝ Euc2).toLinearMap :=
    fun z => ⟨c⁻¹ • z, by simp [smul_smul, mul_inv_cancel₀ hc]⟩
  dsimp only [IsManifoldTransverseAt] at htr ⊢
  rw [hch]
  change LinearMap.range ((fderiv ℝ (e ∘ f) (c • x)).toLinearMap.comp
      (c • ContinuousLinearMap.id ℝ Euc2).toLinearMap) ⊔
    LinearMap.range (fderiv ℝ (e ∘ g) u).toLinearMap = ⊤
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)]
  exact htr hEq

private lemma fillTwist_04b2_rem2_ne_torus
    (C : HandleSites) {z : ℂ} (hz : z ∈ C.remainingPlane (closedDisk 2))
    {p : ScaledDisk} (hp : p ∈ C.sites)
    {w : ℂ} (hw : w ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)) :
    C.planeInclusion z ≠ C.torusInclusion p (torusParam w) := by
  intro hEq
  have hz_src : z ∈ C.planeChartSource := fplus06c2_rem34_sub_chart C (fplus06c2_rem2_sub_rem34 C hz)
  have htor_src : torusParam w ∈ torusChartSource := fun ⟨a, ha, haEq⟩ =>
    hw.2 ⟨a, ha, torusParam_eq_of_interior
      (openUnitSquare_subset (punctureDisk_mem_openUnitSquare ((closedDisk_mem.mp ha).trans (by norm_num))))
      hw.1 haEq⟩
  obtain ⟨u, hu_s, hu_pl, _⟩ := C.exists_seam_coordinates hp hz_src htor_src hEq
  exact C.remainingPlane_iff.mp hz p hp (by
    rw [hu_pl, ScaledDisk.op_parametrize]; exact closedDisk_mem.mpr (openSeamAnnulus_closedSeamAnnulus hu_s).2)

private lemma fillTwist_04b2_shrink_fit
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (hC_inj : Function.Injective C.disc.framing)
    {H : Type} (S : Finset H) (U_in U_h : H → Set M)
    (hUh_open : ∀ h, IsOpen (U_h h))
    (hUin_cl_sub : ∀ h, closure (U_in h) ⊆ U_h h) :
    ∃ (ρ : ℝ) (b' : FramedDiskBoundary M K_obs) (C' : SmoothCap4D b'),
      0 < ρ ∧ ρ ≤ 1 ∧
      (∀ z : Euc4, C'.disc.extMap z = C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ • (euc4ToEuc2Prod z).2))) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      range C'.disc.framing ⊆ range C.disc.framing ∧
      range b'.map ⊆ range b.map ∧
      Function.Injective C'.disc.framing ∧
      (∀ h ∈ S, ∀ u : ClosedD2, C'.disc.core u ∈ U_in h → ∀ v : ClosedD2, C'.disc.framing (u, v) ∈ U_h h) := by
  classical
  have hOne (h : H) : ∃ δ : ℝ, 0 < δ ∧
      ∀ (u : ClosedD2), C.disc.core u ∈ closure (U_in h) →
        ∀ (v : ClosedD2), ‖(v : Euc2)‖ ≤ δ → C.disc.extMap (euc2ProdToEuc4 (u.1, v.1)) ∈ U_h h := by
    let Ku : Set Euc2 := ClosedD2 ∩ (discCoreMap4D C.disc) ⁻¹' closure (U_in h)
    have hCoreCont : Continuous (discCoreMap4D C.disc) :=
      C.disc.contMDiff_extMap.continuous.comp
        (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
    have hKu_cpt : IsCompact Ku :=
      (isCompact_closedBall (0 : Euc2) 1).inter_right (isClosed_closure.preimage hCoreCont)
    let K4 : Set Euc4 := euc2ProdToEuc4 '' (Ku ×ˢ {(0 : Euc2)})
    have hK4_cpt : IsCompact K4 := (hKu_cpt.prod isCompact_singleton).image continuous_euc2ProdToEuc4
    have hK4_pre : K4 ⊆ C.disc.extMap ⁻¹' U_h h := by
      rintro _ ⟨⟨u, v⟩, ⟨⟨_, hu⟩, hv⟩, rfl⟩
      have hv0 : v = 0 := hv; subst hv0
      exact hUin_cl_sub h hu
    obtain ⟨δ, hδ0, hδ_sub⟩ := hK4_cpt.exists_thickening_subset_open
      ((hUh_open h).preimage C.disc.contMDiff_extMap.continuous) hK4_pre
    refine ⟨δ / 2, half_pos hδ0, fun u hu v hv => hδ_sub (mem_thickening_iff.mpr ?_)⟩
    refine ⟨euc2ProdToEuc4 (u.1, 0), ⟨(u.1, 0), ⟨⟨u.2, by rwa [discCoreMap4D_eq_core]⟩, rfl⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hn := norm_euc2ProdToEuc4_sub_le u.1 v.1 u.1 0
    rw [sub_self, norm_zero, zero_add, sub_zero] at hn
    exact lt_of_le_of_lt (hn.trans hv) (half_lt_self hδ0)
  choose δ hδ0 hδ_fit using hOne
  have hρ_ex : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ h ∈ S, ρ ≤ δ h := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert h₀ S' _ ih =>
      obtain ⟨ρ', hρ'0, hρ'1, hρ'S⟩ := ih
      refine ⟨min ρ' (δ h₀), lt_min hρ'0 (hδ0 h₀), (min_le_left _ _).trans hρ'1, fun h hh => ?_⟩
      rcases Finset.mem_insert.mp hh with rfl | hS'
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hρ'S h hS')
  obtain ⟨ρ, hρ0, hρ1, hρS⟩ := hρ_ex
  obtain ⟨b', C', hext, hfr, hcore, hsub⟩ := sub1BC05A_shrink_normal_smoothCap C hρ0 hρ1
  let sh (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨ρ • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hρ0.le]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
  have hfr_sh (p : StandardHandle) : C'.disc.framing p = C.disc.framing (sh p) := by
    rw [hfr, ← C.disc.extMap_eq]; rfl
  refine ⟨ρ, b', C', hρ0, hρ1, hext, hcore, hsub, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    rw [← C'.disc.agrees_boundary p, hfr_sh p.1]
    exact ⟨⟨sh p.1, p.2⟩, C.disc.agrees_boundary ⟨sh p.1, p.2⟩⟩
  · intro p q hpq
    rw [hfr_sh, hfr_sh] at hpq
    have hEq := hC_inj hpq
    have h1 : (sh p).1 = (sh q).1 := congrArg Prod.fst hEq
    exact Prod.ext h1 (Subtype.ext (smul_right_injective Euc2 hρ0.ne' (congrArg (fun z : StandardHandle => z.2.1) hEq)))
  · intro h hh u hu v
    rw [hcore u] at hu
    rw [hfr (u, v)]
    let v' : ClosedD2 := ⟨ρ • v.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hρ0.le]; nlinarith [mem_closedBall_zero_iff.mp v.2])⟩
    have hv' : ‖(v' : Euc2)‖ ≤ δ h := by
      change ‖ρ • v.1‖ ≤ δ h
      rw [norm_smul, Real.norm_of_nonneg hρ0.le]
      calc ρ * ‖v.1‖ ≤ ρ * 1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp v.2) hρ0.le
        _ = ρ := mul_one _
        _ ≤ δ h := hρS h hh
    exact hδ_fit h u (subset_closure hu) v' hv'

/-- Helper: Stage-3 planar and torus loci of `h` both lie in `(h₂ h).interiorSupport`,
and `h₂ h` is admissible with `p1bStep2_towerActiveAboveRoot (h₂ h) ⊆ (h₂ h).interiorSupport`. -/
private lemma fillTwist_04b2_h2_loci_in_interior
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (h : P181S3PlusHdl P1.T6₁ P1.dec₁) :
    let T6 := P1.T6₁ h.1
    let dec := P1.dec₁ h.1
    let h₂ := dec.h₂ h.2.1 h.2.2.1
    let S := (dec.r₃ h.2.1 h.2.2.1).surface
    h₂.Admissible ∧
    p1bStep2_towerActiveAboveRoot h₂ ⊆ h₂.interiorSupport ∧
    S.parametrization '' (S.sites.planeInclusion '' (ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4)))) ⊆
      h₂.interiorSupport ∧
    (∀ p ∈ S.sites.sites,
      S.parametrization '' (S.sites.torusInclusion p ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))) ⊆ h₂.interiorSupport) := by
  intro T6 dec h₂ S
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ h.2.1) (dec.h₂ h.2.1)).Admissible := dec.eq₂ h.2.1 ▸ ha₁.sub h.2.1
  have hh2_adm : h₂.Admissible := ha₂.sub h.2.2.1
  have hReg_int : S.parametrization '' S.sites.regularInterior ⊆ h₂.interiorSupport := by
    have h1 : S.parametrization '' S.sites.regularInterior ⊆ S.interiorImage :=
      image_mono fun _ hx => hx.1
    rw [S.interiorImage_eq_image] at h1
    refine h1.trans ?_
    change _ ⊆ (dec.h₂ h.2.1 h.2.2.1).interiorSupport
    rw [dec.eq₃ h.2.1 h.2.2.1]
    exact Tower.stageInterior_subset _ |>.trans' subset_union_left
  refine ⟨hh2_adm, s2p2_activeAboveRoot_sub_interior hh2_adm, ?_, ?_⟩
  · refine (image_mono ?_).trans hReg_int
    rintro _ ⟨z, hz, rfl⟩
    exact (S.sites.planeInclusion_regularInterior (fplus06c2_rem34_sub_chart S.sites hz.2)).mpr
      (mem_ball_zero_iff.mp hz.1)
  · intro p hp
    refine (image_mono ?_).trans hReg_int
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have htor_src : torusParam w ∈ torusChartSource := fun ⟨a, ha, haEq⟩ =>
      hw.2 ⟨a, ha, torusParam_eq_of_interior
        (openUnitSquare_subset (punctureDisk_mem_openUnitSquare ((closedDisk_mem.mp ha).trans (by norm_num))))
        hw.1 haEq⟩
    have h_int : S.sites.torusInclusion p (torusParam w) ∈ S.sites.interior :=
      S.sites.torusInclusion_mem_interior hp htor_src
    refine ⟨h_int, ?_⟩
    rw [S.sites.torusInclusion_axisCircles hp htor_src]
    intro hax
    have hw_open : w ∈ openUnitSquare := hw.1
    rcases hax with ⟨u, hu⟩ | ⟨u, hu⟩
    · have : torusParam w ∈ axes := Or.inl ⟨u, hu.symm⟩
      -- `torusParam w` for `w ∈ openUnitSquare` is never on `axes` since `axes` is `re = 0 ∨ im = 0` mod `ℤ`!
      rcases torusParam_eq_axis_iff.mp this with h0 | h0
      · exact (ne_of_gt hw_open.1.1) h0
      · exact (ne_of_gt hw_open.2.1) h0
    · have : torusParam w ∈ axes := Or.inr ⟨u, hu.symm⟩
      rcases torusParam_eq_axis_iff.mp this with h0 | h0
      · exact (ne_of_gt hw_open.1.1) h0
      · exact (ne_of_gt hw_open.2.1) h0

/-! ## Section 2 — Final Assembly From Post-Driver Glued Caps -/

set_option maxHeartbeats 1800000 in
/-- Given the post-driver glued embedded cap family `C_post` with strict inner-patch base
clearance, finishes `P1BStep3P181S3_S1_Piece2Rich` via `CdxS2P2_23`, `CdxS2P2_22`, and `CdxUltra3A_23`. -/
private lemma fillTwist_04b2_finish_from_glued
    (P1 : P1BStep3P181S3_S1_Piece1RichData C1 S0 P0)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁)
    (hSfor : ∀ k i₁ l, k ≠ l → Disjoint (S_clean k i₁).closedCarrier (P1.T6₁ l).baseCarrier)
    (hSA1 : ∀ k i₁ h, Disjoint (S_clean k i₁).closedCarrier (closure (P1.U_A1 h)))
    (hSD3 : ∀ k i₁ h, Disjoint (S_clean k i₁).closedCarrier (range (P1.D_pos3 h).disc.core))
    (hSmix : ∀ k i₁, ∀ x ∈ (S_clean k i₁).closedCarrier,
      P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt))
    (a_rad : P181S3PlusHdl P1.T6₁ P1.dec₁ → ℝ)
    (η rs' : CdxUltra3APlusTerm P1 → ℝ)
    (hη0 : ∀ b, 0 < η b) (hη32 : ∀ b, η b ≤ 1 / 32)
    (C_post : ∀ b, SmoothCap4D ((P1.cap7_pos b.1 b.2).b.subDisc (α := 0) (by norm_num) (hη0 b) (hη32 b)))
    (hRad : ∀ h, 0 < a_rad h ∧ a_rad h < 1 ∧ ‖P1.u₀ h‖ < a_rad h)
    (hRs' : ∀ b, 1 / 2 ≤ rs' b ∧ rs' b < 1)
    (hAnn' : ∀ b p, rs' b ≤ ‖(p.1 : Euc2)‖ → (C_post b).disc.framing p =
      (P1.cap7_pos b.1 b.2).disc.disc.extMap (euc2ProdToEuc4 (p.1.1, η b • p.2.1)))
    (hCinj : ∀ b, Injective (C_post b).disc.framing)
    (hCpw : Pairwise (fun b c => Disjoint (range (C_post b).disc.framing) (range (C_post c).disc.framing)))
    (hBdyfor : ∀ b l, b.1 ≠ l → Disjoint
      (range ((P1.cap7_pos b.1 b.2).b.subDisc (α := 0) (by norm_num) (hη0 b) (hη32 b)).map) (P1.T6₁ l).baseCarrier)
    (hCS : ∀ b l i, Disjoint (range (C_post b).disc.framing) (S_clean l i).closedCarrier)
    (hCA1 : ∀ b h, Disjoint (range (C_post b).disc.framing) (P1.U_A1 h))
    (hCD : ∀ b h, Disjoint (range (C_post b).disc.framing) (range (P1.D_pos3 h).disc.core))
    (hColF : ∀ b h, Disjoint ((C_post b).disc.framing '' {p : StandardHandle | rs' b ≤ ‖(p.1 : Euc2)‖})
      (range (P1.F_patch h).core))
    (hCB : ∀ b, ((C_post b).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∩
      (⋃ k, (P1.T6₁ k).baseCarrier) ⊆ ⋃ h : P181S3PlusHdl P1.T6₁ P1.dec₁, (P1.F_patch h).core '' {u : ClosedD2 | ‖u.1‖ < a_rad h})
    (hCT : ∀ b h (x : ClosedD2) (u : Euc2), u ∈ OpenD2 →
      IsManifoldTransverseAt 4 (discCoreMap4D (C_post b).disc)
        (fun w => (P1.F_patch h).extMap (euc2ProdToEuc4 (w, 0))) x.1 u)
    (hFin : ∀ h, {p : CdxUltra3APlusTerm P1 × ClosedD2 | (C_post p.1).disc.core p.2 ∈ range (P1.F_patch h).core}.Finite)
    (hMix' : ∀ b x, x ∈ range (C_post b).disc.framing →
      P1BStep3MixedChain r ε 3 8 x ((P1.T6₁ b.1).collar.collarMap p1bStep3_t6_anchorCollarPt)) :
    ∃ (b_pos : ∀ k (_ : {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}),
        FramedDiskBoundary M OG.obstacleWExt)
      (G4_pos : ∀ k t, SmoothModelGrope4D (b_pos k t) 4),
      (∀ k t,
        ((P1.T6₁ k).Φ ∘ ((P1.T6₁ k).tower.terminalBoundary t.1).chart) =ᶠ[𝓝ˢ attachingCircle]
          ((G4_pos k t).stage.baseMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Pairwise (fun a₁ a₂ : CdxUltra3APlusTerm P1 =>
        Disjoint (G4_pos a₁.1 a₁.2).carrier (G4_pos a₂.1 a₂.2).carrier) ∧
      (∀ k t, Disjoint ((G4_pos k t).carrier \ range (b_pos k t).map) (P1.T6₁ k).baseCarrier) ∧
      (∀ k t l, k ≠ l → Disjoint (G4_pos k t).carrier (P1.T6₁ l).baseCarrier) ∧
      (∀ k t l j₁, Disjoint (G4_pos k t).carrier (S_clean l j₁).closedCarrier) ∧
      (∀ k t, ∀ x ∈ (G4_pos k t).carrier,
        P1BStep3MixedChain r ε 3 10 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) := by
  classical
  let A := CdxUltra3APlusTerm P1
  let H := P181S3PlusHdl P1.T6₁ P1.dec₁
  have hPatch (h : H) := cdxS2P2_rich_inner_patch_with_dual_room P1 hCol h (hRad h).1 (hRad h).2.1 (hRad h).2.2
  choose bF F U hF_inj hF_bij hFsub hFC hFm hFclear hUo hUB hUD hU₀ hHit hTr using hPatch
  have hFcore_sub (h : H) : range (F h).core ⊆ range (P1.F_patch h).core := by
    rw [hFC]; exact image_subset_range _ _
  have hCB' (b : A) : ((C_post b).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∩
      (⋃ k, (P1.T6₁ k).baseCarrier) ⊆ ⋃ h : H, range (F h).core := by
    intro x hx
    obtain ⟨h, hh⟩ := mem_iUnion.mp (hCB b hx)
    exact mem_iUnion.mpr ⟨h, by
      rw [hFC]
      obtain ⟨u, hu, he⟩ := hh
      exact ⟨u, le_of_lt hu, he⟩⟩
  have hBaseOld (h : H) : range (P1.F_patch h).core ⊆ (P1.T6₁ h.1).baseCarrier := by
    refine (cdxS2P2_rich_patch_core_interior P1 h).trans ?_
    let d := P1.dec₁ h.1
    have h2 : (d.h₂ h.2.1 h.2.2.1).support ⊆ (d.h₁ h.2.1).support :=
      congrArg Tower.support (d.eq₂ _) ▸ Tower.child_subset _ _
    have h1 : (d.h₁ h.2.1).support ⊆ (P1.T6₁ h.1).tower.support :=
      congrArg Tower.support d.eq₁ ▸ Tower.child_subset _ _
    exact (image_mono (((d.h₂ h.2.1 h.2.2.1).nostrict.trans (h2.trans h1)).trans subset_union_left)).trans subset_union_left
  have hHits (b : A) (h : H) (x : ClosedD2) (hx : (C_post b).disc.core x ∈ range (F h).core) :
      ∃ u ∈ OpenD2, (F h).extMap (euc2ProdToEuc4 (u, 0)) = (C_post b).disc.core x := by
    have hxold := hFcore_sub h hx
    have hxopen : (x : Euc2) ∈ OpenD2 := by
      rw [mem_ball_zero_iff]
      by_contra hn
      push Not at hn
      exact disjoint_left.mp (hColF b h) ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩),
        (hRs' b).2.le.trans hn, rfl⟩ hxold
    have hxB : (C_post b).disc.core x ∈ ⋃ k, (P1.T6₁ k).baseCarrier :=
      mem_iUnion.mpr ⟨h.1, hBaseOld h hxold⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hCB b ⟨⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hxopen, rfl⟩, hxB⟩)
    obtain ⟨u, hu, he⟩ := hj
    have hjh : j = h := by
      by_contra hn
      exact disjoint_left.mp (P1.hWh_pw hn)
        (P1.hOF_sub_W j (P1.hF_sub_OF j ((P1.F_patch j).range_core_subset ⟨u, he⟩)))
        (P1.hOF_sub_W h (P1.hF_sub_OF h ((P1.F_patch h).range_core_subset hxold)))
    subst j
    let w : Euc2 := (a_rad h)⁻¹ • u.1
    have hw : w ∈ OpenD2 := by
      rw [mem_ball_zero_iff]
      change ‖(a_rad h)⁻¹ • u.1‖ < 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hRad h).1.le), inv_mul_lt_iff₀ (hRad h).1, mul_one]
      exact hu
    refine ⟨w, hw, ?_⟩
    change discCoreMap4D (F h) w = _
    rw [hFm]
    have hwu : a_rad h • w = u.1 := by dsimp [w]; rw [smul_smul, mul_inv_cancel₀ (hRad h).1.ne', one_smul]
    rw [hwu, discCoreMap4D_eq_core]
    exact he
  have hCT' (b : A) (h : H) (x : ClosedD2) (u : Euc2) (hu : u ∈ OpenD2) :
      IsManifoldTransverseAt 4 (discCoreMap4D (C_post b).disc)
        (fun w => (F h).extMap (euc2ProdToEuc4 (w, 0))) x.1 u := by
    have hmap : (fun w => (F h).extMap (euc2ProdToEuc4 (w, 0))) =
        fun w => discCoreMap4D (P1.F_patch h) (a_rad h • w) := funext (hFm h)
    rw [hmap]
    refine cdxS2P2_transverse_second_scale (hRad h).1.ne'
      ((P1.F_patch h).contMDiff_extMap.comp
        (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff) ?_
    apply hCT b h x
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hRad h).1.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hu) (hRad h).1).trans_le (by simpa using (hRad h).2.1.le)
  let b_post (b : A) := (P1.cap7_pos b.1 b.2).b.subDisc (α := 0) (by norm_num) (hη0 b) (hη32 b)
  obtain ⟨b_ex, G, hGerm, hGbdy, hGpw, hGmix, hGbase, hGS⟩ :=
    cdxS2P2_rich_tube_prepared P1 hCol S_clean hSfor hSA1 hSD3 hSmix bF F
      (fun h => (a_rad h)⁻¹ • P1.u₀ h) U hF_inj hF_bij hFsub hFcore_sub hFclear hUo hUB hUD hU₀ hHit hTr
      η rs' hη0 hη32 C_post (fun b => (hRs' b).1) (fun b => (hRs' b).2) hAnn' hCinj hCpw hBdyfor
      hCS hCA1 hCD (fun b h => (hColF b h).mono_right (hFcore_sub h)) hCB' hHits hCT'
      (fun h => (hFin h).subset fun p hp => hFcore_sub h hp) hMix'
  have hBdy_S (b : A) (l : OG.κ) (j₁ : (P1.dec₁ l).r₁.Outlet) :
      Disjoint (range (b_post b).map) (S_clean l j₁).closedCarrier :=
    (hCS b l j₁).mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, (C_post b).disc.agrees_boundary p⟩)
  exact cdxUltra3A_rich_tube_output P1 S_clean b_post b_ex G
    hGerm hGbdy hBdyfor hBdy_S hGpw hGmix hGbase hGS

/-! ## Section 3 — Unconditional Closure of `P1BStep3P181S3_S1_Piece2Rich` -/

set_option maxHeartbeats 4800000 in
/-- **Unconditional closure of `P1BStep3P181S3_S1_Piece2Rich` (`P2_rich`)**:
constructs the pairwise-disjoint embedded height-4 positive gropes `G4_pos` on the rich
Step 1 interface with zero assumptions. -/
theorem p1bStep3_fillTwist_piece2Rich_uncond : P1BStep3P181S3_S1_Piece2Rich := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0 P0 P1 S_clean hSfor hScap hSA1 hSD3 hSmix
  let A := CdxUltra3APlusTerm P1
  let H := P181S3PlusHdl P1.T6₁ P1.dec₁
  let B_idx := Σ k, (P1.dec₁ k).r₁.Outlet
  let Z_B : Set M := ⋃ k, (P1.T6₁ k).baseCarrier
  let Z_S : Set M := ⋃ b : B_idx, (S_clean b.1 b.2).closedCarrier
  let Z_UA1 : Set M := ⋃ h : H, closure (P1.U_A1 h)
  let Z_D3 : Set M := ⋃ h : H, range (P1.D_pos3 h).disc.core
  let Z_baseRest : Set M := ⋃ k, cdxS2P2_rich_baseRest P1 k
  let B_h (h : H) : Set M := (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support
  have hZS_cl : IsClosed Z_S :=
    (p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 4) (m_del := 6) (by omega) (by omega) _ hSmix).isClosed_iUnion
      fun b : B_idx => (S_clean b.1 b.2).isCompact_closedCarrier.isClosed
  have hW_lf : LocallyFinite P1.W_h := cdxS2P2_rich_handle_rooms_lf P1
  have hZUA1_cl : IsClosed Z_UA1 :=
    (hW_lf.subset fun h => (P1.hUA1_cl_sub h).trans sdiff_subset).isClosed_iUnion fun _ => isClosed_closure
  have hZD3_cl : IsClosed Z_D3 :=
    (hW_lf.subset fun h => (P1.D_pos3 h).disc.range_core_subset.trans ((P1.hDpos3_sub_Vext h).trans (P1.hVext_sub_W h))).isClosed_iUnion
      fun h => (isCompact_range (P1.D_pos3 h).disc.core.continuous).isClosed
  obtain ⟨hZbr_cl, _, hZbr_disj_h2Int, hZB_cover⟩ := cdxS2P2_rich_baseRest_props P1 hCol
  -- Step 1: Protected unembedding avoiding `Z_S`, `closure U_A1`, `range D_pos3.core`, and `Z_baseRest`.
  obtain ⟨scale0, rs, hs0_0, hs0_32, C_pre0, hRs, hInj0, hPw0, hLf0, hS0, hA1_0, hD3_0, hBdyfor0, hMix0, hAnn0, hBr0, _⟩ :=
    cdxUltra3A_rich_embedded_caps_inactiveBase P1 hCol S_clean hScap hSmix
  -- Step 2: Normal-thin each `C_pre0 a` off `Z_B` on `{rs a ≤ ‖p.1‖ < 1}` and off `⋃ h, range (P1.F_patch h).core` on `{rs a ≤ ‖p.1‖}`.
  have hThin0 (a : A) := fillTwist_04b1_thin_pre_cap_off_base P1 hCol a (hs0_0 a) (hs0_32 a) (C_pre0 a) (hInj0 a) (hAnn0 a)
  choose ρ_th hρ_th0 hρ_th32 hInj_pre hSub_pre hAnn_pre hAnn_disj_B hAnn_disj_F using hThin0
  let C_pre (a : A) := (C_pre0 a).subCap (α := 0) (by norm_num) (hρ_th0 a) (hρ_th32 a)
  let scale (a : A) : ℝ := scale0 a * ρ_th a
  have hsc0 (a : A) : 0 < scale a := mul_pos (hs0_0 a) (hρ_th0 a)
  have hsc32 (a : A) : scale a ≤ 1 / 32 :=
    (mul_le_mul_of_nonneg_right (hs0_32 a) (hρ_th0 a).le).trans (by nlinarith [hρ_th32 a])
  have hPw_pre : Pairwise fun a c => Disjoint (range (C_pre a).disc.framing) (range (C_pre c).disc.framing) :=
    fun _ _ hne => (hPw0 hne).mono (hSub_pre _) (hSub_pre _)
  have hMix_pre (a : A) (x : M) (hx : x ∈ range (C_pre a).disc.framing) :
      P1BStep3MixedChain r ε 3 3 x ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt) :=
    hMix0 a x (hSub_pre a hx)
  -- Step 3: Cut inner caps at `r_cut a := (rs a + 1) / 2` with boundary rooms `O_bdy a` disjoint from `Z_B`.
  let r_cut (a : A) : ℝ := (rs a + 1) / 2
  have hrc0 (a : A) : 0 < r_cut a := by dsimp [r_cut]; linarith [(hRs a).1]
  have hrc1 (a : A) : r_cut a < 1 := by dsimp [r_cut]; linarith [(hRs a).2]
  have hrc_ge_rs (a : A) : rs a ≤ r_cut a := by dsimp [r_cut]; linarith [(hRs a).2]
  have hrc_half (a : A) : 1 / 2 ≤ r_cut a := (hRs a).1.trans (hrc_ge_rs a)
  obtain ⟨b_raw, I_raw, ρ_in, O_bdy, hρin, hIraw_ext, hIraw_sub, hIraw_inj, _, hObdy_open, hBraw_O, hObdy_lf, _, hObdy_disj_B⟩ :=
    cdxS2P2_rich_inner_cap_boundary_rooms P1 _ C_pre scale rs hRs hAnn_pre hInj_pre hPw_pre hMix_pre
  let Z_Obdy : Set M := ⋃ a : A, closure (O_bdy a)
  have hZObdy_cl : IsClosed Z_Obdy := hObdy_lf.isClosed_iUnion fun _ => isClosed_closure
  -- Step 4: Pairwise-disjoint precompact open push rooms `B_h h ⊆ U_in h ⊆ cl(U_in h) ⊆ U_h h ⊆ cl(U_h h) ⊆ R h \ Z_Obdy`.
  obtain ⟨R, hRo, hBR, hRU, hRpw, hRlf⟩ := cdxS2P2_rich_plus_subtree_rooms P1
  have hBh_sub_W (h : H) : ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ (P1.T6₁ h.1).W := by
    let d := P1.dec₁ h.1
    exact ((congrArg Tower.support (d.eq₂ h.2.1) ▸ Tower.child_subset _ h.2.2.1).trans
      (congrArg Tower.support d.eq₁ ▸ Tower.child_subset _ h.2.1)).trans (subset_union_left.trans (P1.T6₁ h.1).base_sub)
  have hBh_sub_ownBase (h : H) : B_h h ⊆ (P1.T6₁ h.1).baseCarrier := by
    let d := P1.dec₁ h.1
    have h21 : (d.h₂ h.2.1 h.2.2.1).support ⊆ (P1.T6₁ h.1).tower.support :=
      (congrArg Tower.support (d.eq₂ h.2.1) ▸ Tower.child_subset _ h.2.2.1).trans
        (congrArg Tower.support d.eq₁ ▸ Tower.child_subset _ h.2.1)
    exact (image_mono (h21.trans subset_union_left)).trans subset_union_left
  have hBh_sub_ZB (h : H) : B_h h ⊆ Z_B :=
    (hBh_sub_ownBase h).trans (subset_iUnion (fun k => (P1.T6₁ k).baseCarrier) h.1)
  have hBh_cpt (h : H) : IsCompact (B_h h) :=
    ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).compact_support.image_of_continuousOn
      ((P1.T6₁ h.1).smooth.continuousOn.mono (hBh_sub_W h))
  have hUh_ex (h : H) : ∃ U : Set M, IsOpen U ∧ B_h h ⊆ U ∧ IsCompact (closure U) ∧ closure U ⊆ R h \ Z_Obdy :=
    close3A_exists_precompact_open (hBh_cpt h) ((hRo h).sdiff hZObdy_cl)
      fun _ hx => ⟨hBR h hx, fun hO => disjoint_left.mp hObdy_disj_B hO (hBh_sub_ZB h hx)⟩
  choose U_h hUh_open hBh_Uh hUh_cl_cpt hUh_cl_sub using hUh_ex
  have hUh_sub_R (h : H) : U_h h ⊆ R h := subset_closure.trans ((hUh_cl_sub h).trans sdiff_subset)
  have hUh_sub_H5U (h : H) : U_h h ⊆ H5.U h.1 := (hUh_sub_R h).trans (hRU h)
  have hUh_pw : Pairwise fun h j => Disjoint (U_h h) (U_h j) :=
    fun _ _ hne => (hRpw hne).mono (hUh_sub_R _) (hUh_sub_R _)
  have hUh_lf : LocallyFinite U_h := hRlf.subset hUh_sub_R
  have hUh_disj_Obdy (h : H) (a : A) : Disjoint (U_h h) (O_bdy a) :=
    disjoint_left.mpr fun _ hxU hxO => (hUh_cl_sub h (subset_closure hxU)).2
      (mem_iUnion.mpr ⟨a, subset_closure hxO⟩)
  have hUin_ex (h : H) : ∃ U : Set M, IsOpen U ∧ B_h h ⊆ U ∧ IsCompact (closure U) ∧ closure U ⊆ U_h h :=
    close3A_exists_precompact_open (hBh_cpt h) (hUh_open h) (hBh_Uh h)
  choose U_in hUin_open hBh_Uin _ hUin_cl_sub using hUin_ex
  -- Step 5: Compute `Active a : Finset H` and normal-shrink `I_raw a` to `I₀ a` satisfying `hFit`.
  have hAct_fin (a : A) : {h : H | (U_h h ∩ range (I_raw a).disc.framing).Nonempty}.Finite :=
    step1_locallyFinite_finite_hits hUh_lf (isCompact_range (I_raw a).disc.framing.continuous)
  let Active (a : A) : Finset H := (hAct_fin a).toFinset
  have hMem_Active (a : A) (h : H) : h ∈ Active a ↔ (range (I_raw a).disc.framing ∩ U_h h).Nonempty := by
    simp only [Active, Finite.mem_toFinset, mem_setOf_eq, inter_comm]
  have hFit_ex (a : A) := fillTwist_04b2_shrink_fit (I_raw a) (hIraw_inj a) (Active a) U_in U_h hUh_open hUin_cl_sub
  choose ρ_fit b₀ I₀ hρfit0 hρfit1 hI₀_ext hI₀_core hI₀_sub_raw hB₀_sub hI₀_inj hI₀_fit_act using hFit_ex
  have hI₀_sub_pre (a : A) : range (I₀ a).disc.framing ⊆ range (C_pre a).disc.framing :=
    (hI₀_sub_raw a).trans (hIraw_sub a)
  have hI₀_sub_0 (a : A) : range (I₀ a).disc.framing ⊆ range (C_pre0 a).disc.framing :=
    (hI₀_sub_pre a).trans (hSub_pre a)
  have hI₀_pw : Pairwise fun a c => Disjoint (range (I₀ a).disc.framing) (range (I₀ c).disc.framing) :=
    fun _ _ hne => (hPw_pre hne).mono (hI₀_sub_pre _) (hI₀_sub_pre _)
  have hB₀_O (a : A) : range (b₀ a).map ⊆ O_bdy a := (hB₀_sub a).trans (hBraw_O a)
  have hI₀_fit (a : A) (h : H) (u : ClosedD2) (hu : (I₀ a).disc.core u ∈ U_in h) (v : ClosedD2) :
      (I₀ a).disc.framing (u, v) ∈ U_h h := by
    have hact : h ∈ Active a := (hMem_Active a h).mpr
      ⟨(I₀ a).disc.core u, hI₀_sub_raw a ((I₀ a).disc.range_core_subset (mem_range_self u)),
        hUin_cl_sub h (subset_closure hu)⟩
    exact hI₀_fit_act a h hact u hu v
  have hs₀_ex (a : A) := cdxUltra3A_outerAnnulus_mem_open (I₀ a) (hObdy_open a) (hB₀_O a)
  choose s₀ hs₀_lo hs₀_hi hs₀_O using hs₀_ex
  -- Outer core annuli `Ann_core a` and their closed global union `Z_Ann`:
  let Ann_core (a : A) : Set M := (C_pre a).disc.core '' {u : ClosedD2 | r_cut a ≤ ‖(u : Euc2)‖}
  have hAnn_core_eq (a : A) :
      Ann_core a = (P1.cap7_pos a.1 a.2).disc.disc.core '' {u : ClosedD2 | r_cut a ≤ ‖(u : Euc2)‖} := by
    ext x; simp only [Ann_core, mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u, hu, ?_⟩
      change (P1.cap7_pos a.1 a.2).disc.disc.core u = (C_pre a).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [hAnn_pre a _ ((hrc_ge_rs a).trans hu), smul_zero, discCoreMap4D_eq_core]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u, hu, ?_⟩
      change (C_pre a).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = (P1.cap7_pos a.1 a.2).disc.disc.core u
      rw [hAnn_pre a _ ((hrc_ge_rs a).trans hu), smul_zero, discCoreMap4D_eq_core]
  have hAnn_core_sub (a : A) : Ann_core a ⊆ range (C_pre a).disc.framing :=
    (image_subset_range _ _).trans (C_pre a).disc.range_core_subset
  let Z_Ann : Set M := ⋃ a : A, Ann_core a
  have hZAnn_cl : IsClosed Z_Ann :=
    (hLf0.subset fun a => (hAnn_core_sub a).trans (hSub_pre a)).isClosed_iUnion fun a =>
      (((isClosed_le continuous_const continuous_subtype_val.norm).isCompact).image
        (C_pre a).disc.core.continuous).isClosed
  have hI₀_open_disj_Ann (a : A) :
      Disjoint ((I₀ a).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Ann_core a) := by
    rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨u, hu, hEq⟩
    let p_pre : StandardHandle :=
      (⟨r_cut a • p.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (hrc0 a).le]
        nlinarith [mem_closedBall_zero_iff.mp p.1.2, hrc1 a])⟩,
       ⟨(ρ_in a * ρ_fit a) • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (mul_pos (hρin a).1 (hρfit0 a)).le]
        have hle1 : ρ_in a * ρ_fit a ≤ 1 := by nlinarith [(hρin a).1, (hρin a).2, hρfit0 a, hρfit1 a]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, mul_pos (hρin a).1 (hρfit0 a)])⟩)
    have hfr : (I₀ a).disc.framing p = (C_pre a).disc.framing p_pre := by
      rw [← (I₀ a).disc.extMap_eq, hI₀_ext, hIraw_ext, euc4ToEuc2Prod_euc2ProdToEuc4,
        euc4ToEuc2Prod_handleToEuc4, smul_smul, mul_comm (ρ_in a) (ρ_fit a), ← (C_pre a).disc.extMap_eq]
      rfl
    have hEq' : (C_pre a).disc.framing p_pre = (C_pre a).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) :=
      hfr.symm.trans hEq.symm
    have hp1 : p_pre.1 = u := congrArg Prod.fst (hInj_pre a hEq')
    have hlt : ‖(p_pre.1 : Euc2)‖ < r_cut a := by
      change ‖r_cut a • p.1.1‖ < r_cut a
      rw [norm_smul, Real.norm_of_nonneg (hrc0 a).le]
      nlinarith [mem_ball_zero_iff.mp hp, hrc0 a]
    exact (not_le_of_gt hlt) (hp1 ▸ hu)
  have hF_core_sub_Bh (h : H) : range (P1.F_patch h).core ⊆ B_h h :=
    (cdxS2P2_rich_patch_core_interior P1 h).trans (image_mono (Tower.nostrict _))
  have hr3_sub_h2 (h : H) : ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image ⊆ ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support :=
    congrArg Tower.support ((P1.dec₁ h.1).eq₃ h.2.1 h.2.2.1) ▸
      ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).body.trans (Tower.stage _)
  have habv_sub_h2 (h : H) : p1bStep2_towerAboveRoot ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1) ⊆
      ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support := by
    rw [(P1.dec₁ h.1).eq₃ h.2.1 h.2.2.1, p1bStep2_towerAboveRoot_support_eq]; exact subset_union_right
  -- Step 6: Countable room driver over `H`!
  let X (a : A) : Type := SmoothCap4D (b₀ a) × Finset H
  let DoneGeom (h : H) (a : A) (I : SmoothCap4D (b₀ a)) : Prop :=
    Disjoint (range I.disc.core) ((P1.T6₁ h.1).Φ '' p1bStep2_towerAboveRoot ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1)) ∧
    {x : ClosedD2 | I.disc.core x ∈ (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image}.Finite ∧
    (∀ x : ClosedD2, I.disc.core x ∈ (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image →
      ∃ u ∈ OpenD2, (P1.F_patch h).extMap (euc2ProdToEuc4 (u, 0)) = I.disc.core x) ∧
    (∀ (x : ClosedD2) (u : Euc2), u ∈ OpenD2 →
      IsManifoldTransverseAt 4 (discCoreMap4D I.disc)
        (fun w : Euc2 => (P1.F_patch h).extMap (euc2ProdToEuc4 (w, 0))) x.1 u)
  let P_inv (a : A) (x : X a) : Prop :=
    Injective x.1.disc.framing ∧
    (∀ p : StandardHandle, (I₀ a).disc.framing p ∉ ⋃ h ∈ Active a, U_h h → x.1.disc.framing p = (I₀ a).disc.framing p) ∧
    (∀ h : H, ∀ p : StandardHandle, (I₀ a).disc.framing p ∈ U_h h → x.1.disc.framing p ∈ U_h h) ∧
    (∀ h : H, h ∉ x.2 → ∀ p : StandardHandle, (I₀ a).disc.framing p ∈ U_h h → x.1.disc.framing p = (I₀ a).disc.framing p) ∧
    (∀ h : H, h ∈ x.2 → DoneGeom h a x.1) ∧
    Disjoint (range x.1.disc.framing) Z_S ∧
    Disjoint (range x.1.disc.framing) Z_UA1 ∧
    Disjoint (range x.1.disc.framing) Z_D3 ∧
    Disjoint (range x.1.disc.framing) Z_baseRest ∧
    (∀ c : A, c ≠ a → Disjoint (range x.1.disc.framing) (Ann_core c)) ∧
    Disjoint (x.1.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Ann_core a)
  let Q_inv (a c : A) (xa : X a) (xc : X c) : Prop :=
    (a ≠ c → Disjoint (range xa.1.disc.framing) (range xc.1.disc.framing)) ∧
    (∀ h : H, h ∈ Active a → h ∈ Active c → (h ∈ xa.2 ↔ h ∈ xc.2))
  let Done (h : H) (a : A) (x : X a) : Prop :=
    (h ∈ Active a → h ∈ x.2) ∧ DoneGeom h a x.1
  have hP_sub (a : A) (x : X a) (hP : P_inv a x) :
      range x.1.disc.framing ⊆ range (I₀ a).disc.framing ∪ ⋃ h ∈ Active a, U_h h := by
    rintro _ ⟨p, rfl⟩
    by_cases hp : (I₀ a).disc.framing p ∈ ⋃ h ∈ Active a, U_h h
    · rcases mem_iUnion₂.mp hp with ⟨h, hh, hpU⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨h, hh, hP.2.2.1 h p hpU⟩)
    · rw [hP.2.1 p hp]; exact Or.inl (mem_range_self p)
  have hP_mix (a : A) (x : X a) (hP : P_inv a x) :
      ∀ y ∈ range x.1.disc.framing,
        P1BStep3MixedChain r ε 3 4 y ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt) := by
    refine cdxUltra3A_rich_push_budget P1 a.1 (fun y hy => hMix_pre a y (hIraw_sub a hy)) ?_
    refine (hP_sub a x hP).trans (union_subset_union (hI₀_sub_raw a) ?_)
    intro y hy
    rcases mem_iUnion₂.mp hy with ⟨h, hh, hyU⟩
    rcases (hMem_Active a h).mp hh with ⟨z, hzR, hzU⟩
    exact mem_iUnion₂.mpr ⟨h.1, ⟨z, hzR, hUh_sub_H5U h hzU⟩, hUh_sub_H5U h hyU⟩
  have hP_iff (a : A) (x : X a) (hP : P_inv a x) (h : H) (p : StandardHandle) :
      x.1.disc.framing p ∈ U_h h ↔ (I₀ a).disc.framing p ∈ U_h h := by
    constructor
    · intro hpx
      by_contra hnot
      by_cases hmem : (I₀ a).disc.framing p ∈ ⋃ j ∈ Active a, U_h j
      · rcases mem_iUnion₂.mp hmem with ⟨j, _, hj⟩
        have hjne : j ≠ h := fun heq => hnot (heq ▸ hj)
        exact disjoint_left.mp (hUh_pw hjne) (hP.2.2.1 j p hj) hpx
      · exact hnot (hP.2.1 p hmem ▸ hpx)
    · exact hP.2.2.1 h p
  have hP_disj_inact (a : A) (x : X a) (hP : P_inv a x) (h : H) (hn : h ∉ Active a) :
      Disjoint (range x.1.disc.framing) (U_h h) := by
    rw [disjoint_left]; rintro _ ⟨p, rfl⟩ hpU
    have hp0 : (I₀ a).disc.framing p ∈ U_h h := (hP_iff a x hP h p).mp hpU
    exact hn ((hMem_Active a h).mpr ⟨(I₀ a).disc.framing p, hI₀_sub_raw a (mem_range_self p), hp0⟩)
  have hDoneGeom_of_disj (a : A) (I : SmoothCap4D (b₀ a)) (h : H)
      (hd : Disjoint (range I.disc.framing) (U_h h)) : DoneGeom h a I := by
    have hdB : Disjoint (range I.disc.core) (B_h h) :=
      hd.mono I.disc.range_core_subset (hBh_Uh h)
    refine ⟨hdB.mono_right (image_mono (habv_sub_h2 h)), ?_, fun x hx => ?_, fun x u hu hEq => ?_⟩
    · have hEmpty : {x : ClosedD2 | I.disc.core x ∈ (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image} = ∅ := by
        ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        intro hx; exact disjoint_left.mp hdB (mem_range_self x) (image_mono (hr3_sub_h2 h) hx)
      rw [hEmpty]; exact finite_empty
    · exact (disjoint_left.mp hdB (mem_range_self x) (image_mono (hr3_sub_h2 h) hx)).elim
    · exfalso
      have h1 : I.disc.core x = (P1.F_patch h).core ⟨u, ball_subset_closedBall hu⟩ := by
        rw [← discCoreMap4D_eq_core, hEq, discCoreMap4D_eq_core]
      exact disjoint_left.mp hdB (mem_range_self x) (hF_core_sub_Bh h ⟨_, h1.symm⟩)
  have hInit (a : A) : P_inv a (I₀ a, ∅) := by
    refine ⟨hI₀_inj a, fun _ _ => rfl, fun _ _ hp => hp, fun _ _ _ _ => rfl,
      fun _ h => (Finset.notMem_empty _ h).elim, ?_, ?_, ?_, ?_, ?_, hI₀_open_disj_Ann a⟩
    · exact disjoint_iUnion_right.mpr fun b => (hS0 a b.1 b.2).mono_left (hI₀_sub_0 a)
    · exact disjoint_iUnion_right.mpr fun h => (hA1_0 a h).mono_left (hI₀_sub_0 a)
    · exact disjoint_iUnion_right.mpr fun h => (hD3_0 a h).mono_left (hI₀_sub_0 a)
    · exact (hBr0 a).mono_left (hI₀_sub_0 a)
    · intro c hne; exact (hPw_pre (Ne.symm hne)).mono (hI₀_sub_pre a) (hAnn_core_sub c)
  have hInitPw (a c : A) : Q_inv a c (I₀ a, ∅) (I₀ c, ∅) :=
    ⟨fun hne => hI₀_pw hne, fun _ _ _ => by simp⟩
  have hLocal : ∀ (h : H) (C : ∀ a, X a),
      (∀ a, P_inv a (C a)) → (∀ a c, Q_inv a c (C a) (C c)) →
      ∃ C' : ∀ a, X a,
        (∀ a, P_inv a (C' a)) ∧
        (∀ a c, Q_inv a c (C' a) (C' c)) ∧
        (∀ a, Done h a (C' a)) ∧
        (∀ j, j ≠ h → ∀ a, Done j a (C a) → Done j a (C' a)) ∧
        (∀ a, h ∉ Active a → C' a = C a) := by
    intro h C hP hQ
    by_cases hVis : ∃ a₀ : A, h ∈ Active a₀ ∧ h ∈ (C a₀).2
    · obtain ⟨a₀, ha₀_act, ha₀_vis⟩ := hVis
      refine ⟨C, hP, hQ, fun a => ?_, fun _ _ _ hD => hD, fun _ _ => rfl⟩
      by_cases ha : h ∈ Active a
      · have hmem : h ∈ (C a).2 := ((hQ a₀ a).2 h ha₀_act ha).mp ha₀_vis
        exact ⟨fun _ => hmem, (hP a).2.2.2.2.1 h hmem⟩
      · exact ⟨fun h' => (ha h').elim, hDoneGeom_of_disj a (C a).1 h (hP_disj_inact a (C a) (hP a) h ha)⟩
    · push Not at hVis
      -- Every `a ∈ Act_h` has `h ∉ (C a).2`, hence agrees with `I₀ a` on `U_h h`!
      have hActh_fin : {a : A | h ∈ Active a}.Finite := by
        refine (step1_locallyFinite_finite_hits hLf0 (hUh_cl_cpt h)).subset ?_
        intro a ha
        rcases (hMem_Active a h).mp ha with ⟨x, hxR, hxU⟩
        exact ⟨x, hSub_pre a (hIraw_sub a hxR), subset_closure hxU⟩
      let n : ℕ := hActh_fin.toFinset.card
      let eAct : Fin n ≃ hActh_fin.toFinset := (Fintype.equivFinOfCardEq (by simp [n])).symm
      let idx (i : Fin n) : A := (eAct i).1
      have hidx_act (i : Fin n) : h ∈ Active (idx i) := hActh_fin.mem_toFinset.mp (eAct i).2
      have hidx_inj : Injective idx := fun i j he => eAct.injective (Subtype.ext he)
      let C_act (i : Fin n) : SmoothCap4D (b₀ (idx i)) := (C (idx i)).1
      -- Build guard ball around `D_pos3 h ∩ r₃` disjoint from compact `K_caps := ⋃ i, range (C_act i).disc.framing`.
      let K_caps : Set M := ⋃ i : Fin n, range (C_act i).disc.framing
      have hKcaps_cpt : IsCompact K_caps := isCompact_iUnion fun i => isCompact_range (C_act i).disc.framing.continuous
      have hKcaps_disj_D3 : Disjoint K_caps (range (P1.D_pos3 h).disc.core) :=
        disjoint_iUnion_left.mpr fun i => (hP (idx i)).2.2.2.2.2.2.2.1.mono_right
          (subset_iUnion (fun j : H => range (P1.D_pos3 j).disc.core) h)
      obtain ⟨r_g, x_safe, hxs_open, hrg0, hBg_sub, hxs_nBg, hKcaps_disj_Bg⟩ :=
        fillTwist_04b1_guard_ball_avoid_compact P1 h hKcaps_cpt hKcaps_disj_D3
      let T6 := P1.T6₁ h.1
      let dec := P1.dec₁ h.1
      let h₂ := dec.h₂ h.2.1 h.2.2.1
      let r₃ := dec.r₃ h.2.1 h.2.2.1
      let u₀ : ClosedD2 := ⟨P1.u₀ h, ball_subset_closedBall (P1.hu₀_open h)⟩
      let z₀ : ℂ := P1.z_patch h u₀
      let Bg_img : Set M := T6.Φ '' (r₃.surface.parametrization '' (r₃.surface.sites.planeInclusion '' closedBall z₀ r_g))
      have hBg_cpt : IsCompact Bg_img := by
        have hSrc : closedBall z₀ r_g ⊆ r₃.surface.sites.planeChartSource :=
          fun z hz => fplus06c2_rem34_sub_chart r₃.surface.sites (fplus06c2_rem2_sub_rem34 r₃.surface.sites (hBg_sub hz).2)
        have hSurf : r₃.surface.sites.planeInclusion '' closedBall z₀ r_g ⊆ r₃.surface.sites.surface := by
          rintro _ ⟨z, hz, rfl⟩
          exact (r₃.surface.sites.planeInclusion_mem_surface_iff (hSrc hz)).mpr
            (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hBg_sub hz).1).le)
        exact (((isCompact_closedBall z₀ r_g).image_of_continuousOn
          (r₃.surface.sites.diffeoOn_planeInclusion.cont.mono hSrc)).image_of_continuousOn
          (r₃.surface.continuousOn_parametrization.mono hSurf)).image_of_continuousOn
          (T6.smooth.continuousOn.mono ((image_mono hSurf).trans (P1.env_r3 h).hr₃_W))
      -- Closed inactive caps, other plus subtrees, and combined closed `Z_prot_h`:
      have hC_lf : LocallyFinite (fun a : A => range (C a).1.disc.framing) :=
        p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 3) (m_del := 4) (by omega) (by omega)
          (fun k t => range (C ⟨k, t⟩).1.disc.framing) (fun k t => hP_mix ⟨k, t⟩ (C ⟨k, t⟩) (hP ⟨k, t⟩))
      let I_inact : Set M := ⋃ a : {a : A // h ∉ Active a}, range (C a.1).1.disc.framing
      have hIinact_cl : IsClosed I_inact :=
        (hC_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun a =>
          (isCompact_range (C a.1).1.disc.framing.continuous).isClosed
      have hIinact_disj_Uh : Disjoint I_inact (U_h h) :=
        disjoint_iUnion_left.mpr fun a => hP_disj_inact a.1 (C a.1) (hP a.1) h a.2
      let Z_other_B : Set M := ⋃ j : {j : H // j ≠ h}, B_h j.1
      have hZotherB_cl : IsClosed Z_other_B :=
        ((hUh_lf.subset hBh_Uh).comp_injective Subtype.val_injective).isClosed_iUnion fun j => (hBh_cpt j.1).isClosed
      have hZotherB_disj_Uh : Disjoint Z_other_B (U_h h) :=
        disjoint_iUnion_left.mpr fun j => (hUh_pw j.2).mono_left (hBh_Uh j.1)
      let O_bdy_h : Set M := ⋃ i : Fin n, O_bdy (idx i)
      have hObdyh_open : IsOpen O_bdy_h := isOpen_iUnion fun i => hObdy_open (idx i)
      have hObdyh_sub_Z : O_bdy_h ⊆ Z_Obdy :=
        iUnion_subset fun i => subset_closure.trans (subset_iUnion (fun a => closure (O_bdy a)) (idx i))
      let Z_prot : Set M :=
        Z_Obdy ∪ OG.obstacleWExt ∪ Z_S ∪ Z_UA1 ∪ Z_D3 ∪ Z_baseRest ∪ Z_other_B ∪ Z_Ann ∪ I_inact ∪ Bg_img
      have hZprot_cl : IsClosed Z_prot :=
        ((((((((hZObdy_cl.union OG.isClosed_obstacleWExt).union hZS_cl).union hZUA1_cl).union hZD3_cl).union
          hZbr_cl).union hZotherB_cl).union hZAnn_cl).union hIinact_cl).union hBg_cpt.isClosed
      obtain ⟨hh2_adm, hAct_int, hPl_int, hTor_int⟩ := fillTwist_04b2_h2_loci_in_interior P1 h
      have hInt_sub_Bh : T6.Φ '' h₂.interiorSupport ⊆ B_h h := image_mono h₂.nostrict
      have hZ_part1_disj_int :
          Disjoint (Z_Obdy ∪ OG.obstacleWExt ∪ Z_S ∪ Z_UA1 ∪ Z_baseRest ∪ Z_other_B ∪ I_inact) (T6.Φ '' h₂.interiorSupport) := by
        refine ((((((hObdy_disj_B.mono_right (hInt_sub_Bh.trans (hBh_sub_ZB h))).union_left ?_).union_left ?_).union_left
          ?_).union_left (hZbr_disj_h2Int h)).union_left (hZotherB_disj_Uh.mono_right (hInt_sub_Bh.trans (hBh_Uh h)))).union_left
          (hIinact_disj_Uh.mono_right (hInt_sub_Bh.trans (hBh_Uh h)))
        · exact disjoint_left.mpr fun _ hxK hxI => (H5.U_sub_ext h.1 (hUh_sub_H5U h (hBh_Uh h (hInt_sub_Bh hxI)))) hxK
        · exact disjoint_iUnion_left.mpr fun b => cdxS2P2_clean_disj_plus_interior P1 hCol S_clean hSfor b.1 b.2 h
        · exact disjoint_iUnion_left.mpr fun j => by
            by_cases hjh : j = h
            · subst j
              exact disjoint_left.mpr fun _ hxU hxI => (P1.hUA1_cl_sub h hxU).2 (hBh_sub_ownBase h (hInt_sub_Bh hxI))
            · exact (P1.hWh_disj_other_h2 j h hjh).mono ((P1.hUA1_cl_sub j).trans sdiff_subset) hInt_sub_Bh
      have hReg_disj_act : Disjoint (T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior))
          (T6.Φ '' p1bStep2_towerActiveAboveRoot h₂) := by
        have hAct_abv := p1bStep2_towerActiveAboveRoot_sub_aboveRoot hh2_adm
        rw [disjoint_left]; rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
        have hy₁W : y₁ ∈ T6.W := (P1.env_r3 h).hr₃_W (by rcases hy₁ with ⟨a, ha, rfl⟩; exact ⟨a, ha.1.1, rfl⟩)
        have hy₂W : y₂ ∈ T6.W := hBh_sub_W h (habv_sub_h2 h (hAct_abv hy₂))
        have h12 := T6.injective hy₁W hy₂W hEq.symm
        exact disjoint_left.mp (fplus06c2_regularInterior_disj_towerAboveRoot r₃ (dec.h₃ h.2.1 h.2.2.1)
          (dec.eq₃ h.2.1 h.2.2.1 ▸ hh2_adm)) hy₁ (h12 ▸ (dec.eq₃ h.2.1 h.2.2.1 ▸ hAct_abv hy₂))
      have hBg_sub_reg : Bg_img ⊆ T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior) := by
        rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
        exact ⟨_, ⟨_, (r₃.surface.sites.planeInclusion_regularInterior
          (fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ (hBg_sub hz).2))).mpr (mem_ball_zero_iff.mp (hBg_sub hz).1), rfl⟩, rfl⟩
      have hD3_disj_offBg : ∀ {E : Set M}, E ⊆ B_h h → Disjoint Bg_img E → Disjoint Z_D3 E := by
        intro E hEB hBgE
        refine disjoint_iUnion_left.mpr fun j => ?_
        by_cases hjh : j = h
        · subst j
          rw [disjoint_left]; rintro _ ⟨u, rfl⟩ hxE
          have hu0 : u = ⟨0, mem_closedBall_self zero_le_one⟩ :=
            P1.hDpos3_core_inter_base h u (hBh_sub_ownBase h (hEB hxE))
          subst u
          have hmem_Bg : (P1.D_pos3 h).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ ∈ Bg_img := by
            rw [P1.hDpos3_hit0 h, discCoreMap4D_eq_core (P1.F_patch h) u₀, (P1.hz_props h u₀).2]
            exact ⟨_, ⟨_, ⟨z₀, mem_closedBall_self hrg0.le, rfl⟩, rfl⟩, rfl⟩
          exact disjoint_left.mp hBgE hmem_Bg hxE
        · exact (P1.hWh_disj_other_h2 j h hjh).mono
            ((P1.D_pos3 j).disc.range_core_subset.trans ((P1.hDpos3_sub_Vext j).trans (P1.hVext_sub_W j))) hEB
      have hBg_disj_act : Disjoint Bg_img (T6.Φ '' p1bStep2_towerActiveAboveRoot h₂) :=
        hReg_disj_act.mono_left hBg_sub_reg
      have hBg_disj_pl : Disjoint Bg_img
          (T6.Φ '' (r₃.surface.parametrization '' (r₃.surface.sites.planeInclusion ''
            ((ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk (3 / 4))) \ closedBall z₀ r_g)))) := by
        rw [disjoint_left]
        rintro _ ⟨_, ⟨_, ⟨z₁, hz₁, rfl⟩, rfl⟩, rfl⟩ ⟨_, ⟨_, ⟨z₂, hz₂, rfl⟩, rfl⟩, hEq⟩
        have h1s : z₁ ∈ r₃.surface.sites.planeChartSource :=
          fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ (hBg_sub hz₁).2)
        have h2s : z₂ ∈ r₃.surface.sites.planeChartSource := fplus06c2_rem34_sub_chart _ hz₂.1.2
        have h1f := (r₃.surface.sites.planeInclusion_mem_surface_iff h1s).mpr (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hBg_sub hz₁).1).le)
        have h2f := (r₃.surface.sites.planeInclusion_mem_surface_iff h2s).mpr (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz₂.1.1).le)
        have hInjΦ := T6.injective ((P1.env_r3 h).hr₃_W ⟨_, h1f, rfl⟩) ((P1.env_r3 h).hr₃_W ⟨_, h2f, rfl⟩) hEq.symm
        have hInjP := r₃.surface.embeddingOn_parametrization.injOn h1f h2f hInjΦ
        have h12 := r₃.surface.sites.diffeoOn_planeInclusion.injOn h1s h2s hInjP
        exact hz₂.2 (h12 ▸ hz₁)
      have hBg_disj_tor (p : ScaledDisk) (hp : p ∈ r₃.surface.sites.sites) :
          Disjoint Bg_img (T6.Φ '' (r₃.surface.parametrization '' (r₃.surface.sites.torusInclusion p ''
            (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))) := by
        rw [disjoint_left]
        rintro _ ⟨_, ⟨_, ⟨z₁, hz₁, rfl⟩, rfl⟩, rfl⟩ ⟨_, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, hEq⟩
        have h1s := fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ (hBg_sub hz₁).2)
        have h1f := (r₃.surface.sites.planeInclusion_mem_surface_iff h1s).mpr (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hBg_sub hz₁).1).le)
        have htor_src : torusParam w ∈ torusChartSource := fun ⟨a, ha, haEq⟩ =>
          hw.2 ⟨a, ha, torusParam_eq_of_interior
            (openUnitSquare_subset (punctureDisk_mem_openUnitSquare ((closedDisk_mem.mp ha).trans (by norm_num))))
            hw.1 haEq⟩
        have h2f : r₃.surface.sites.torusInclusion p (torusParam w) ∈ r₃.surface.sites.surface :=
          (r₃.surface.sites.torusInclusion_mem_interior hp htor_src).1
        have hInjΦ := T6.injective ((P1.env_r3 h).hr₃_W ⟨_, h1f, rfl⟩) ((P1.env_r3 h).hr₃_W ⟨_, h2f, rfl⟩) hEq.symm
        exact fillTwist_04b2_rem2_ne_torus r₃.surface.sites (hBg_sub hz₁).2 hp hw
          (r₃.surface.embeddingOn_parametrization.injOn h1f h2f hInjΦ)
      have hZAnn_disj_act : Disjoint Z_Ann (T6.Φ '' p1bStep2_towerActiveAboveRoot h₂) :=
        disjoint_iUnion_left.mpr fun a => by rw [hAnn_core_eq a]; exact (fillTwist_04b1_annCore_clear P1 a h).1
      have hZAnn_disj_r3 : Disjoint Z_Ann (T6.Φ '' r₃.surface.image) :=
        disjoint_iUnion_left.mpr fun a => by rw [hAnn_core_eq a]; exact (fillTwist_04b1_annCore_clear P1 a h).2
      have hZ_disj_act : Disjoint (closure Z_prot) (T6.Φ '' p1bStep2_towerActiveAboveRoot h₂) := by
        rw [hZprot_cl.closure_eq]
        have h1 := hZ_part1_disj_int.mono_right (image_mono hAct_int)
        have hD := hD3_disj_offBg ((image_mono hAct_int).trans hInt_sub_Bh) hBg_disj_act
        refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left
          (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_) ?_) hD) ?_) ?_)
          hZAnn_disj_act) ?_) hBg_disj_act
        all_goals exact h1.mono_left (by intro x hx; tauto)
      have hPl_sub_r3 : T6.Φ '' (r₃.surface.parametrization '' (r₃.surface.sites.planeInclusion ''
          ((ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk (3 / 4))) \ closedBall z₀ r_g))) ⊆
          T6.Φ '' r₃.surface.image := by
        rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
        exact ⟨_, ⟨_, (r₃.surface.sites.planeInclusion_mem_surface_iff
          (fplus06c2_rem34_sub_chart _ hz.1.2)).mpr (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1.1).le), rfl⟩, rfl⟩
      have hZ_disj_pl : Disjoint (closure Z_prot)
          (T6.Φ '' (r₃.surface.parametrization '' (r₃.surface.sites.planeInclusion ''
            ((ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk (3 / 4))) \ closedBall z₀ r_g)))) := by
        rw [hZprot_cl.closure_eq]
        have hSubI : _ ⊆ T6.Φ '' h₂.interiorSupport :=
          (image_mono (image_mono (image_mono diff_subset))).trans (image_mono hPl_int)
        have h1 := hZ_part1_disj_int.mono_right hSubI
        have hD := hD3_disj_offBg (hSubI.trans hInt_sub_Bh) hBg_disj_pl
        refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left
          (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_) ?_) hD) ?_) ?_)
          (hZAnn_disj_r3.mono_right hPl_sub_r3)) ?_) hBg_disj_pl
        all_goals exact h1.mono_left (by intro x hx; tauto)
      have hZ_disj_tor (p : ScaledDisk) (hp : p ∈ r₃.surface.sites.sites) :
          Disjoint (closure Z_prot) (T6.Φ '' (r₃.surface.parametrization '' (r₃.surface.sites.torusInclusion p ''
            (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))) := by
        rw [hZprot_cl.closure_eq]
        have hSubI : _ ⊆ T6.Φ '' h₂.interiorSupport := image_mono (hTor_int p hp)
        have hSubR3 : _ ⊆ T6.Φ '' r₃.surface.image := by
          rintro _ ⟨_, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, rfl⟩
          have htor_src : torusParam w ∈ torusChartSource := fun ⟨a, ha, haEq⟩ =>
            hw.2 ⟨a, ha, torusParam_eq_of_interior
              (openUnitSquare_subset (punctureDisk_mem_openUnitSquare ((closedDisk_mem.mp ha).trans (by norm_num))))
              hw.1 haEq⟩
          exact ⟨_, ⟨_, (r₃.surface.sites.torusInclusion_mem_interior hp htor_src).1, rfl⟩, rfl⟩
        have h1 := hZ_part1_disj_int.mono_right hSubI
        have hD := hD3_disj_offBg (hSubI.trans hInt_sub_Bh) (hBg_disj_tor p hp)
        refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left
          (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_) ?_) hD) ?_) ?_)
          (hZAnn_disj_r3.mono_right hSubR3)) ?_) (hBg_disj_tor p hp)
        all_goals exact h1.mono_left (by intro x hx; tauto)
      -- Verify `hFit` for each `i : Fin n`: since `h ∉ (C (idx i)).2`, `C_act i = I₀ (idx i)` on `U_h h`!
      have hAct_fit (i : Fin n) (u : ClosedD2) (hu : (C_act i).disc.core u ∈ U_in h) (v : ClosedD2) :
          (C_act i).disc.framing (u, v) ∈ U_h h := by
        have hnh : h ∉ (C (idx i)).2 := hVis (idx i) (hidx_act i)
        have huU : (C_act i).disc.core u ∈ U_h h := hUin_cl_sub h (subset_closure hu)
        have hu0U : (I₀ (idx i)).disc.core u ∈ U_h h := (hP_iff (idx i) (C (idx i)) (hP (idx i)) h (u, ⟨0, mem_closedBall_self zero_le_one⟩)).mp huU
        have huEq : (C_act i).disc.core u = (I₀ (idx i)).disc.core u :=
          (hP (idx i)).2.2.2.1 h hnh (u, ⟨0, mem_closedBall_self zero_le_one⟩) hu0U
        have hv0U : (I₀ (idx i)).disc.framing (u, v) ∈ U_h h := hI₀_fit (idx i) h u (huEq ▸ hu) v
        exact (hP (idx i)).2.2.1 h (u, v) hv0U
      -- Run `m2_04d1a_singleHandle_pushDown_and_slide` on `C_act`!
      obtain ⟨C_new, hCn_inj, hCn_pw, hCn_out, hCn_in, hCn_Z, hCn_abv, hCn_good, hCn_r3, hCn_tr⟩ :=
        m2_04d1a_singleHandle_pushDown_and_slide P.orient OG.isClosed_obstacleWExt
          T6.openW T6.smooth T6.injective T6.reg h₂ r₃ (dec.h₃ h.2.1 h.2.2.1) (dec.eq₃ h.2.1 h.2.2.1) hh2_adm
          (hBh_sub_W h) (P1.F_patch h) (P1.z_patch h) (P1.hF_inj h) (P1.hz_cont h) (P1.hz_inj h)
          (P1.hz_props h) (P1.hF_transv_of_plane h) z₀ hrg0 hBg_sub x_safe hxs_open hxs_nBg
          C_act (fun i => (hP (idx i)).1) (fun i j hij => (hQ (idx i) (idx j)).1 fun heq => hij (hidx_inj heq))
          (fun i => hKcaps_disj_Bg.mono_left (subset_iUnion (fun i => range (C_act i).disc.framing) i))
          (hUin_open h) (hUh_open h) (subset_closure.trans (hUin_cl_sub h)) (hBh_Uin h) hAct_fit
          hObdyh_open (fun i => (hB₀_O (idx i)).trans (subset_iUnion (fun i => O_bdy (idx i)) i))
          (hObdyh_sub_Z.trans (by intro x hx; tauto)) (by intro x hx; tauto) (by intro x hx; tauto)
          hZ_disj_act hZ_disj_pl hZ_disj_tor
          (fun i => (hObdy_disj_B.mono ((hB₀_O (idx i)).trans (subset_closure.trans (subset_iUnion _ (idx i)))) (hBh_sub_ZB h)))
      let C' : ∀ a : A, X a := fun a =>
        if ha : h ∈ Active a then
          let i := eAct.symm ⟨a, hActh_fin.mem_toFinset.mpr ha⟩
          have hi : idx i = a := congrArg Subtype.val (eAct.apply_symm_apply ⟨a, hActh_fin.mem_toFinset.mpr ha⟩)
          (hi ▸ C_new i, insert h (C a).2)
        else C a
      have hC'_inact (a : A) (ha : h ∉ Active a) : C' a = C a := dif_neg ha
      have hC'_act_eq (i : Fin n) : (C' (idx i)).1 = C_new i ∧ (C' (idx i)).2 = insert h (C (idx i)).2 := by
        have ha : h ∈ Active (idx i) := hidx_act i
        dsimp only [C']
        rw [dif_pos ha]
        have hi : eAct.symm ⟨idx i, hActh_fin.mem_toFinset.mpr ha⟩ = i := by
          apply eAct.injective; simp [idx]
        constructor
        · generalize_proofs hEq
          have h1 : ∀ (j : Fin n) (he : idx j = idx i), (he ▸ C_new j : SmoothCap4D (b₀ (idx i))) = C_new i := by
            intro j he; cases hidx_inj he; rfl
          exact h1 _ hEq
        · rfl
      -- Helper: for any `i : Fin n`, `C_new i` preserves `DoneGeom j` for every `j ≠ h`!
      have hPres_DoneGeom (i : Fin n) (j : H) (hjh : j ≠ h) (hDj : DoneGeom j (idx i) (C_act i)) :
          DoneGeom j (idx i) (C_new i) := by
        have hOut_j (p : StandardHandle) (hp : (C_act i).disc.framing p ∈ U_h j) :
            (C_new i).disc.framing p = (C_act i).disc.framing p :=
          hCn_out i p (fun hpH => disjoint_left.mp (hUh_pw hjh) hp hpH)
        have hIff_j (p : StandardHandle) : (C_new i).disc.framing p ∈ U_h j ↔ (C_act i).disc.framing p ∈ U_h j := by
          constructor
          · intro hp'
            have hnotH : (C_act i).disc.framing p ∉ U_h h := fun hpH =>
              disjoint_left.mp (hUh_pw hjh) hp' (hCn_in i p hpH)
            rwa [hCn_out i p hnotH] at hp'
          · intro hp; rw [hOut_j p hp]; exact hp
        have hCore_j (x : ClosedD2) (hx : (C_new i).disc.core x ∈ B_h j) :
            (C_new i).disc.core x = (C_act i).disc.core x ∧ (C_act i).disc.core x ∈ B_h j := by
          have hxU : (C_act i).disc.core x ∈ U_h j := (hIff_j (x, ⟨0, mem_closedBall_self zero_le_one⟩)).mp (hBh_Uh j hx)
          have hEq := hOut_j (x, ⟨0, mem_closedBall_self zero_le_one⟩) hxU
          exact ⟨hEq, hEq ▸ hx⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [disjoint_left]; rintro _ ⟨x, rfl⟩ hxA
          have hxB : (C_new i).disc.core x ∈ B_h j := image_mono (habv_sub_h2 j) hxA
          exact disjoint_left.mp hDj.1 ⟨x, (hCore_j x hxB).1⟩ hxA
        · refine hDj.2.1.subset fun x hx => ?_
          have hxB : (C_new i).disc.core x ∈ B_h j := image_mono (hr3_sub_h2 j) hx
          rwa [← (hCore_j x hxB).1]
        · intro x hx
          have hxB : (C_new i).disc.core x ∈ B_h j := image_mono (hr3_sub_h2 j) hx
          obtain ⟨hEq, _⟩ := hCore_j x hxB
          rw [hEq] at hx ⊢
          exact hDj.2.2.1 x hx
        · intro x u hu hEq
          have hxB : (C_new i).disc.core x ∈ B_h j := by
            rw [← discCoreMap4D_eq_core, hEq, discCoreMap4D_eq_core (P1.F_patch j) ⟨u, ball_subset_closedBall hu⟩]
            exact hF_core_sub_Bh j (mem_range_self _)
          have hxlt1 : ‖(x : Euc2)‖ < 1 := by
            by_contra hge; push Not at hge
            have hx1 : ‖(x : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp x.2) hge
            let pa : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hx1⟩
            have hb : (C_new i).disc.core x ∈ O_bdy (idx i) :=
              hB₀_O (idx i) ⟨pa, ((C_new i).disc.agrees_boundary pa).symm⟩
            exact disjoint_left.mp (hUh_disj_Obdy j (idx i)) (hBh_Uh j hxB) hb
          have hCoreCont : Continuous (discCoreMap4D (C_act i).disc) :=
            (C_act i).disc.contMDiff_extMap.continuous.comp
              (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
          have hOpenN : IsOpen (OpenD2 ∩ (discCoreMap4D (C_act i).disc) ⁻¹' U_h j) :=
            isOpen_ball.inter ((hUh_open j).preimage hCoreCont)
          have hxIn : x.1 ∈ OpenD2 ∩ (discCoreMap4D (C_act i).disc) ⁻¹' U_h j :=
            ⟨mem_ball_zero_iff.mpr hxlt1, by rw [discCoreMap4D_eq_core]; exact hBh_Uh j (hCore_j x hxB).2⟩
          have hev : discCoreMap4D (C_act i).disc =ᶠ[𝓝 x.1] discCoreMap4D (C_new i).disc := by
            filter_upwards [hOpenN.mem_nhds hxIn] with w hw
            let wD : ClosedD2 := ⟨w, ball_subset_closedBall hw.1⟩
            rw [discCoreMap4D_eq_core _ wD, discCoreMap4D_eq_core _ wD]
            exact (hOut_j (wD, ⟨0, mem_closedBall_self zero_le_one⟩) (by rwa [← discCoreMap4D_eq_core])).symm
          exact fillTwist_04b2_transv_congr_left hev (hDj.2.2.2 x u hu) hEq
      have hP' (a : A) : P_inv a (C' a) := by
        by_cases ha : h ∈ Active a
        · let i := eAct.symm ⟨a, hActh_fin.mem_toFinset.mpr ha⟩
          have hi : idx i = a := congrArg Subtype.val (eAct.apply_symm_apply ⟨a, hActh_fin.mem_toFinset.mpr ha⟩)
          subst a
          rcases hC'_act_eq i with ⟨h1, h2⟩
          have hPa := hP (idx i)
          have hZback : ∀ x ∈ Z_prot, x ∈ range (C_new i).disc.framing → x ∈ range (C_act i).disc.framing := hCn_Z i
          refine ⟨by rw [h1]; exact hCn_inj i, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro p hp
            rw [h1]
            have hnotH : (C_act i).disc.framing p ∉ U_h h := fun hpH =>
              hp (mem_iUnion₂.mpr ⟨h, hidx_act i, (hP_iff (idx i) (C (idx i)) hPa h p).mp hpH⟩)
            exact (hCn_out i p hnotH).trans (hPa.2.1 p hp)
          · intro j p hp
            rw [h1]
            by_cases hjh : j = h
            · subst j; exact hCn_in i p (hPa.2.2.1 h p hp)
            · exact (hCn_out i p fun hpH => disjoint_left.mp (hUh_pw hjh) (hPa.2.2.1 j p hp) hpH).symm ▸
                hPa.2.2.1 j p hp
          · intro j hj p hp
            rw [h1]
            rw [h2, Finset.mem_insert, not_or] at hj
            have hnotH : (C_act i).disc.framing p ∉ U_h h := fun hpH =>
              disjoint_left.mp (hUh_pw hj.1) (hPa.2.2.1 j p hp) hpH
            exact (hCn_out i p hnotH).trans (hPa.2.2.2.1 j hj.2 p hp)
          · intro j hj
            rw [h1]
            rw [h2, Finset.mem_insert] at hj
            rcases hj with rfl | hjold
            · exact ⟨hCn_abv i, (hCn_good i).1, hCn_r3 i, hCn_tr i⟩
            · exact hPres_DoneGeom i j (fun heq => hVis (idx i) (hidx_act i) (heq ▸ hjold)) (hPa.2.2.2.2.1 j hjold)
          · rw [h1]; exact disjoint_left.mpr fun x hx hS =>
              disjoint_left.mp hPa.2.2.2.2.2.1 (hZback x (by tauto) hx) hS
          · rw [h1]; exact disjoint_left.mpr fun x hx hU =>
              disjoint_left.mp hPa.2.2.2.2.2.2.1 (hZback x (by tauto) hx) hU
          · rw [h1]; exact disjoint_left.mpr fun x hx hD =>
              disjoint_left.mp hPa.2.2.2.2.2.2.2.1 (hZback x (by tauto) hx) hD
          · rw [h1]; exact disjoint_left.mpr fun x hx hB =>
              disjoint_left.mp hPa.2.2.2.2.2.2.2.2.1 (hZback x (by tauto) hx) hB
          · intro c hne; rw [h1]
            exact disjoint_left.mpr fun x hx hA =>
              disjoint_left.mp (hPa.2.2.2.2.2.2.2.2.2.1 c hne)
                (hZback x (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨c, hA⟩)))) hx) hA
          · rw [h1, disjoint_left]
            rintro _ ⟨p, hpO, rfl⟩ hA
            have hOld : (C_new i).disc.framing p ∈ range (C_act i).disc.framing :=
              hZback _ (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨idx i, hA⟩)))) (mem_range_self p)
            rcases hOld with ⟨q, hqEq⟩
            have hq_notO : (q.1 : Euc2) ∉ OpenD2 := fun hqO =>
              disjoint_left.mp hPa.2.2.2.2.2.2.2.2.2.2 ⟨q, hqO, hqEq⟩ hA
            have hq1 : ‖(q.1 : Euc2)‖ = 1 :=
              le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp (by simpa [mem_ball_zero_iff] using hq_notO))
            let qa : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩
            have hEq_pq : (C_new i).disc.framing p = (C_new i).disc.framing q :=
              hqEq.symm.trans (((C_act i).disc.agrees_boundary qa).trans ((C_new i).disc.agrees_boundary qa).symm)
            have hpq := hCn_inj i hEq_pq
            exact hq_notO (hpq ▸ hpO)
        · rw [hC'_inact a ha]; exact hP a
      have hQ' (a c : A) : Q_inv a c (C' a) (C' c) := by
        constructor
        · intro hne
          by_cases ha : h ∈ Active a <;> by_cases hc : h ∈ Active c
          · let i := eAct.symm ⟨a, hActh_fin.mem_toFinset.mpr ha⟩
            let j := eAct.symm ⟨c, hActh_fin.mem_toFinset.mpr hc⟩
            have hi : idx i = a := congrArg Subtype.val (eAct.apply_symm_apply _)
            have hj : idx j = c := congrArg Subtype.val (eAct.apply_symm_apply _)
            have hij : i ≠ j := fun heq => hne (hi.symm.trans ((congrArg idx heq).trans hj))
            subst a; subst c
            rw [(hC'_act_eq i).1, (hC'_act_eq j).1]; exact hCn_pw hij
          · let i := eAct.symm ⟨a, hActh_fin.mem_toFinset.mpr ha⟩
            have hi : idx i = a := congrArg Subtype.val (eAct.apply_symm_apply _)
            subst a; rw [(hC'_act_eq i).1, hC'_inact c hc]
            exact disjoint_left.mpr fun x hxA hxC =>
              disjoint_left.mp ((hQ (idx i) c).1 hne)
                (hCn_Z i x (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨c, hc⟩, hxC⟩))) hxA) hxC
          · let j := eAct.symm ⟨c, hActh_fin.mem_toFinset.mpr hc⟩
            have hj : idx j = c := congrArg Subtype.val (eAct.apply_symm_apply _)
            subst c; rw [hC'_inact a ha, (hC'_act_eq j).1]
            exact disjoint_left.mpr fun x hxA hxC =>
              disjoint_left.mp ((hQ a (idx j)).1 hne) hxA
                (hCn_Z j x (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨a, ha⟩, hxA⟩))) hxC)
          · rw [hC'_inact a ha, hC'_inact c hc]; exact (hQ a c).1 hne
        · intro j hja hjc
          by_cases hjh : j = h
          · subst j
            let i := eAct.symm ⟨a, hActh_fin.mem_toFinset.mpr hja⟩
            let l := eAct.symm ⟨c, hActh_fin.mem_toFinset.mpr hjc⟩
            have hi : idx i = a := congrArg Subtype.val (eAct.apply_symm_apply _)
            have hl : idx l = c := congrArg Subtype.val (eAct.apply_symm_apply _)
            subst a; subst c
            rw [(hC'_act_eq i).2, (hC'_act_eq l).2]
            simp
          · have hv (b : A) : j ∈ (C' b).2 ↔ j ∈ (C b).2 := by
              by_cases hb : h ∈ Active b
              · let i := eAct.symm ⟨b, hActh_fin.mem_toFinset.mpr hb⟩
                have hi : idx i = b := congrArg Subtype.val (eAct.apply_symm_apply _)
                subst b; rw [(hC'_act_eq i).2, Finset.mem_insert]; exact ⟨fun hm => hm.resolve_left hjh, Or.inr⟩
              · rw [hC'_inact b hb]
            rw [hv a, hv c]; exact (hQ a c).2 j hja hjc
      refine ⟨C', hP', hQ', fun a => ?_, fun j hjh a hDj => ?_, hC'_inact⟩
      · by_cases ha : h ∈ Active a
        · let i := eAct.symm ⟨a, hActh_fin.mem_toFinset.mpr ha⟩
          have hi : idx i = a := congrArg Subtype.val (eAct.apply_symm_apply _)
          subst a
          have hmem : h ∈ (C' (idx i)).2 := by rw [(hC'_act_eq i).2]; exact Finset.mem_insert_self _ _
          exact ⟨fun _ => hmem, (hP' (idx i)).2.2.2.2.1 h hmem⟩
        · exact ⟨fun h' => (ha h').elim, hDoneGeom_of_disj a (C' a).1 h (hP_disj_inact a (C' a) (hP' a) h ha)⟩
      · by_cases ha : h ∈ Active a
        · let i := eAct.symm ⟨a, hActh_fin.mem_toFinset.mpr ha⟩
          have hi : idx i = a := congrArg Subtype.val (eAct.apply_symm_apply _)
          subst a
          refine ⟨fun hja => ?_, ?_⟩
          · rw [(hC'_act_eq i).2]; exact Finset.mem_insert_of_mem (hDj.1 hja)
          · rw [(hC'_act_eq i).1]; exact hPres_DoneGeom i j hjh hDj.2
        · rw [hC'_inact a ha]; exact hDj
  have : Countable H := by
    have : Countable OG.κ := inferInstance
    have : ∀ k, Countable (Σ i₁ : (P1.dec₁ k).r₁.Outlet,
        {i₂ : ((P1.dec₁ k).r₂ i₁).Outlet // (P1.dec₁ k).isPlus2 i₂ = true}) := fun _ => inferInstance
    infer_instance
  obtain ⟨C_fin, hP_fin, hQ_fin, hDone_fin⟩ :=
    cdxS2P2_countable_room_driver X Active P_inv Q_inv Done (fun a => (I₀ a, ∅)) hInit hInitPw hLocal
  let I_fin (a : A) : SmoothCap4D (b₀ a) := (C_fin a).1
  have hIfin_lf : LocallyFinite fun a : A => range (I_fin a).disc.framing :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 3) (m_del := 4) (by omega) (by omega)
      (fun k t => range (I_fin ⟨k, t⟩).disc.framing) (fun k t => hP_mix ⟨k, t⟩ (C_fin ⟨k, t⟩) (hP_fin ⟨k, t⟩))
  -- Step 7: Full-frame clearance via `cdxS2P2_rich_core_to_frame_clear` and global scaled gluing via `cdxS2P2_glue_scaled_inner_family`!
  have hIfin_core_base (a : A) : range (I_fin a).disc.core ∩ Z_B ⊆ ⋃ h : H, range (P1.F_patch h).core := by
    rintro _ ⟨⟨x, rfl⟩, hxB⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hxB
    rcases hZB_cover k hk with hBr | hPlus
    · exact (disjoint_left.mp (hP_fin a).2.2.2.2.2.2.2.2.1 ((I_fin a).disc.range_core_subset (mem_range_self x)) hBr).elim
    · rcases mem_iUnion.mp hPlus with ⟨h, hxBh⟩
      have hxR3 : (I_fin a).disc.core x ∈ (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image := by
        rcases hxBh with ⟨z, hz, hEq⟩
        rw [(P1.dec₁ h.1).eq₃ h.2.1 h.2.2.1, p1bStep2_towerAboveRoot_support_eq] at hz
        rcases hz with hzR3 | hzAbv
        · exact ⟨z, hzR3, hEq⟩
        · exact (disjoint_left.mp (hDone_fin h a).2.1 (mem_range_self x) ⟨z, hzAbv, hEq⟩).elim
      obtain ⟨u, hu, huEq⟩ := (hDone_fin h a).2.2.2.1 x hxR3
      exact mem_iUnion.mpr ⟨h, ⟨u, ball_subset_closedBall hu⟩, (discCoreMap4D_eq_core (P1.F_patch h) _).symm.trans huEq⟩
  have hIfin_interior (h : H) (u : ClosedD2) (hu : (P1.F_patch h).core u ∈ ⋃ a : A, range (I_fin a).disc.core) :
      ‖u.1‖ < 1 := by
    rcases mem_iUnion.mp hu with ⟨a, x, hxEq⟩
    have hxR3 : (I_fin a).disc.core x ∈ (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image := by
      rw [hxEq]
      let S := ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface
      have hz := (P1.hz_props h u).1
      rw [(P1.hz_props h u).2]
      exact ⟨_, ⟨_, (S.sites.planeInclusion_mem_surface_iff
        (fplus06c2_rem34_sub_chart S.sites (fplus06c2_rem2_sub_rem34 S.sites hz.2))).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le), rfl⟩, rfl⟩
    obtain ⟨v, hvO, hvEq⟩ := (hDone_fin h a).2.2.2.1 x hxR3
    have hEq' : (P1.F_patch h).core ⟨v, ball_subset_closedBall hvO⟩ = (P1.F_patch h).core u :=
      (discCoreMap4D_eq_core _ _).symm.trans (hvEq.trans hxEq)
    have hvu : (⟨v, ball_subset_closedBall hvO⟩ : ClosedD2) = u := congrArg Prod.fst (P1.hF_inj h hEq')
    rw [← hvu]; exact mem_ball_zero_iff.mp hvO
  obtain ⟨a_rad, ρ_clr, b_clr, I_clr, hRad, hρclr, hIclr_ext, hIclr_core, hIclr_cm, hIclr_sub, hIclr_inj, hIclr_base⟩ :=
    cdxS2P2_rich_core_to_frame_clear P1 hCol b₀ I_fin (fun a => (hP_fin a).1) hIfin_lf hIfin_core_base hIfin_interior
  let κ (a : A) : ℝ := ρ_in a * ρ_fit a * ρ_clr a
  have hκ0 (a : A) : 0 < κ a := mul_pos (mul_pos (hρin a).1 (hρfit0 a)) (hρclr a).1
  have hκ1 (a : A) : κ a ≤ 1 := by
    have h1 : ρ_in a * ρ_fit a ≤ 1 := by nlinarith [(hρin a).1, (hρin a).2, hρfit0 a, hρfit1 a]
    nlinarith [hρclr a, hρin a, hρfit0 a]
  have hIclr_ann (a : A) (p : StandardHandle) (hp : s₀ a ≤ ‖(p.1 : Euc2)‖) :
      (I_clr a).disc.framing p = (C_pre a).disc.extMap (euc2ProdToEuc4 (r_cut a • p.1.1, κ a • p.2.1)) := by
    let p_shr : StandardHandle :=
      (p.1, ⟨ρ_clr a • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (hρclr a).1.le]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, (hρclr a).2])⟩)
    have h1 : (I_clr a).disc.framing p = (I_fin a).disc.framing p_shr := by
      rw [← (I_clr a).disc.extMap_eq, hIclr_ext, euc4ToEuc2Prod_handleToEuc4, ← (I_fin a).disc.extMap_eq]; rfl
    have hnotU : (I₀ a).disc.framing p_shr ∉ ⋃ h ∈ Active a, U_h h := by
      intro hmem; rcases mem_iUnion₂.mp hmem with ⟨h, _, hpU⟩
      exact disjoint_left.mp (hUh_disj_Obdy h a) hpU (hs₀_O a p_shr hp)
    rw [h1, (hP_fin a).2.1 p_shr hnotU, ← (I₀ a).disc.extMap_eq, hI₀_ext, hIraw_ext,
      euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_handleToEuc4]
    congr 1; apply congrArg euc2ProdToEuc4; refine Prod.ext rfl ?_
    simp only [p_shr, κ, smul_smul]; ring_nf
  have hIclr_own (a : A) :
      Disjoint ((I_clr a).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ s₀ a}) (Ann_core a) := by
    refine (hP_fin a).2.2.2.2.2.2.2.2.2.2.mono_left ?_
    rintro _ ⟨p, hp, rfl⟩
    let p_shr : StandardHandle :=
      (p.1, ⟨ρ_clr a • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (hρclr a).1.le]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, (hρclr a).2])⟩)
    refine ⟨p_shr, mem_ball_zero_iff.mpr (hp.trans_lt (hs₀_hi a)), ?_⟩
    rw [← (I_clr a).disc.extMap_eq, hIclr_ext, euc4ToEuc2Prod_handleToEuc4, ← (I_fin a).disc.extMap_eq]; rfl
  obtain ⟨b_G, G_raw, η_G, hηG, hGinj, hGpw, hGsub, hGout, hGin, hGbEq⟩ :=
    cdxS2P2_glue_scaled_inner_family _ b_clr C_pre I_clr hInj_pre hPw_pre hIclr_inj
      (fun a c hne => ((hQ_fin a c).1 hne).mono (hIclr_sub a) (hIclr_sub c))
      (hIfin_lf.subset hIclr_sub) r_cut s₀ hrc0 hrc1
      (fun a => lt_of_lt_of_le (by norm_num) (hs₀_lo a)) hs₀_hi hκ0 hκ1 hIclr_ann hIclr_own
      (fun a c hne => ((hP_fin a).2.2.2.2.2.2.2.2.2.1 c hne.symm).mono_left (hIclr_sub a))
  -- Re-type `G_raw a` to `SmoothCap4D ((P1.cap7_pos a.1 a.2).b.subDisc 0 (hηtot0 a) (hηtot32 a))`:
  let η_tot (a : A) : ℝ := scale a * (κ a * η_G a)
  have hηtot0 (a : A) : 0 < η_tot a := mul_pos (hsc0 a) (mul_pos (hκ0 a) (hηG a).1)
  have hηtot32 (a : A) : η_tot a ≤ 1 / 32 := by
    have h1 : κ a * η_G a ≤ 1 / 32 := by nlinarith [hκ0 a, hκ1 a, (hηG a).1, (hηG a).2]
    nlinarith [hsc0 a, hsc32 a, h1]
  have hGout_orig (a : A) (p : StandardHandle) (hp : r_cut a ≤ ‖(p.1 : Euc2)‖) :
      (G_raw a).disc.framing p = (P1.cap7_pos a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (p.1.1, η_tot a • p.2.1)) := by
    have h1 : κ a * η_G a ≤ 1 := by nlinarith [hκ0 a, hκ1 a, (hηG a).1, (hηG a).2]
    let q : StandardHandle :=
      (p.1, ⟨(κ a * η_G a) • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (mul_pos (hκ0 a) (hηG a).1).le]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, h1])⟩)
    rw [hGout a p hp]
    change (C_pre a).disc.extMap (handleToEuc4 q) = _
    rw [(C_pre a).disc.extMap_eq, hAnn_pre a q ((hrc_ge_rs a).trans hp)]
    simp only [q, η_tot, smul_smul]
  have hbG_eq (a : A) : b_G a = (P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) (hηtot0 a) (hηtot32 a) := by
    have hm : (b_G a).map = ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) (hηtot0 a) (hηtot32 a)).map := by
      funext p
      have hp : r_cut a ≤ ‖(p.1.1 : Euc2)‖ := by rw [mem_sphere_zero_iff_norm.mp p.2]; exact (hrc1 a).le
      rw [← (G_raw a).disc.agrees_boundary p, hGout_orig a p.1 hp]
      let q := subDiscAttachingCoord (α := 0) (by norm_num) (hηtot0 a) (hηtot32 a) p
      change (P1.cap7_pos a.1 a.2).disc.disc.extMap _ = (P1.cap7_pos a.1 a.2).b.map q
      rw [← (P1.cap7_pos a.1 a.2).disc.disc.agrees_boundary q, ← (P1.cap7_pos a.1 a.2).disc.disc.extMap_eq]
      congr 1; unfold handleToEuc4 q subDiscAttachingCoord; congr 1
      exact Prod.ext rfl (by ext i; fin_cases i <;> simp)
    have hExt : ∀ B₁ B₂ : FramedDiskBoundary M OG.obstacleWExt, B₁.map = B₂.map → B₁ = B₂ := by
      rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; cases h; rfl
    exact hExt _ _ hm
  let C_post (a : A) : SmoothCap4D ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) (hηtot0 a) (hηtot32 a)) :=
    hbG_eq a ▸ G_raw a
  have hCpost_fr (a : A) : (C_post a).disc.framing = (G_raw a).disc.framing := by
    have h : ∀ (b₁ b₂ : FramedDiskBoundary M OG.obstacleWExt) (e : b₁ = b₂) (C : SmoothCap4D b₁),
        (e ▸ C : SmoothCap4D b₂).disc.framing = C.disc.framing := by rintro _ _ rfl _; rfl
    exact h _ _ (hbG_eq a) (G_raw a)
  have hCpost_cm (a : A) : discCoreMap4D (C_post a).disc = discCoreMap4D (G_raw a).disc := by
    have h : ∀ (b₁ b₂ : FramedDiskBoundary M OG.obstacleWExt) (e : b₁ = b₂) (C : SmoothCap4D b₁),
        discCoreMap4D (e ▸ C : SmoothCap4D b₂).disc = discCoreMap4D C.disc := by rintro _ _ rfl _; rfl
    exact h _ _ (hbG_eq a) (G_raw a)
  have hCpost_core (a : A) (u : ClosedD2) : (C_post a).disc.core u = (G_raw a).disc.core u := by
    rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core, hCpost_cm]
  have hGsub_all (a : A) : range (C_post a).disc.framing ⊆ range (I_fin a).disc.framing ∪ range (C_pre0 a).disc.framing := by
    rw [hCpost_fr]
    exact (hGsub a).trans (union_subset_union (hIclr_sub a) ((image_subset_range _ _).trans (hSub_pre a)))
  -- Step 8: Finish via `fillTwist_04b2_finish_from_glued`!
  refine fillTwist_04b2_finish_from_glued P1 hCol S_clean hSfor hSA1 hSD3 hSmix a_rad η_tot r_cut hηtot0 hηtot32 C_post
    hRad (fun a => ⟨hrc_half a, hrc1 a⟩) (fun a p hp => by rw [hCpost_fr]; exact hGout_orig a p hp)
    (fun a => by rw [hCpost_fr]; exact hGinj a)
    (fun a c hne => by change Disjoint (range (C_post a).disc.framing) (range (C_post c).disc.framing); rw [hCpost_fr, hCpost_fr]; exact hGpw hne)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a l hne
    refine (hBdyfor0 a l hne).mono_left ?_
    rintro _ ⟨p, rfl⟩
    have hκn_le : κ a * η_G a ≤ 1 / 32 := by nlinarith [hκ0 a, hκ1 a, (hηG a).1, (hηG a).2]
    have h1 : (b_G a).map p ∈ range (C_pre a).disc.framing := by
      rw [← (G_raw a).disc.agrees_boundary p]
      have hp : r_cut a ≤ ‖(p.1.1 : Euc2)‖ := by rw [mem_sphere_zero_iff_norm.mp p.2]; exact (hrc1 a).le
      rw [hGout a p.1 hp]
      let q : StandardHandle :=
        (p.1.1, ⟨(κ a * η_G a) • p.1.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (mul_pos (hκ0 a) (hηG a).1).le]
          nlinarith [mem_closedBall_zero_iff.mp p.1.2.2, hκn_le])⟩)
      exact ⟨q, ((C_pre a).disc.extMap_eq q).symm⟩
    have h2 : ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) (hηtot0 a) (hηtot32 a)).map p =
        ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) (hs0_0 a) (hs0_32 a)).map
          (subDiscAttachingCoord (α := 0) (by norm_num)
            (mul_pos (hρ_th0 a) (mul_pos (hκ0 a) (hηG a).1))
            (by nlinarith [hρ_th0 a, hρ_th32 a, hκn_le]) p) := by
      rw [← hbG_eq a, ← (G_raw a).disc.agrees_boundary p,
        hGout_orig a p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; exact (hrc1 a).le)]
      let q := subDiscAttachingCoord (α := 0) (by norm_num)
        (mul_pos (hρ_th0 a) (mul_pos (hκ0 a) (hηG a).1))
        (by nlinarith [hρ_th0 a, hρ_th32 a, hκn_le]) p
      rw [← (C_pre0 a).disc.agrees_boundary q,
        hAnn0 a q.1 (by rw [mem_sphere_zero_iff_norm.mp q.2]; exact (hRs a).2.le)]
      congr 1; apply congrArg euc2ProdToEuc4
      refine Prod.ext rfl ?_; ext j; fin_cases j <;> simp [q, subDiscAttachingCoord, η_tot, scale, mul_assoc]
    exact ⟨_, h2.symm⟩
  · intro a l i
    exact ((hP_fin a).2.2.2.2.2.1.mono_right (subset_iUnion (fun b : B_idx => (S_clean b.1 b.2).closedCarrier) ⟨l, i⟩)).union_left
      (hS0 a l i) |>.mono_left (hGsub_all a)
  · intro a h
    exact (((hP_fin a).2.2.2.2.2.2.1.mono_right (subset_closure.trans (subset_iUnion (fun j : H => closure (P1.U_A1 j)) h))).union_left
      ((hA1_0 a h).mono_right subset_closure)).mono_left (hGsub_all a)
  · intro a h
    exact (((hP_fin a).2.2.2.2.2.2.2.1.mono_right (subset_iUnion (fun j : H => range (P1.D_pos3 j).disc.core) h)).union_left
      (hD3_0 a h)).mono_left (hGsub_all a)
  · intro a h
    rw [hCpost_fr]
    refine (hAnn_disj_F a).mono ?_ (subset_iUnion (fun j : H => range (P1.F_patch j).core) h)
    rintro _ ⟨p, hp, rfl⟩
    have hκn1 : κ a * η_G a ≤ 1 := by nlinarith [hκ0 a, hκ1 a, (hηG a).1, (hηG a).2]
    let q : StandardHandle :=
      (p.1, ⟨(κ a * η_G a) • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (mul_pos (hκ0 a) (hηG a).1).le]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, hκn1])⟩)
    rw [hGout a p hp]
    exact ⟨q, (hrc_ge_rs a).trans hp, ((C_pre a).disc.extMap_eq q).symm⟩
  · intro a x ⟨⟨p, hpO, rfl⟩, hxB⟩
    rw [hCpost_fr] at hxB ⊢
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ r_cut a
    · let q : StandardHandle :=
        (⟨(r_cut a)⁻¹ • p.1.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hrc0 a).le), inv_mul_le_iff₀ (hrc0 a), mul_one]
          exact hle)⟩,
         ⟨η_G a • p.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (hηG a).1.le]
          nlinarith [mem_closedBall_zero_iff.mp p.2.2, (hηG a).2])⟩)
      have hmem : (G_raw a).disc.framing p ∈ range (I_clr a).disc.framing := by
        rw [hGin a p hle]; exact ⟨q, ((I_clr a).disc.extMap_eq q).symm⟩
      exact hIclr_base a ⟨hmem, hxB⟩
    · exfalso
      push Not at hle
      have hκn1 : κ a * η_G a ≤ 1 := by nlinarith [hκ0 a, hκ1 a, (hηG a).1, (hηG a).2]
      let q : StandardHandle :=
        (p.1, ⟨(κ a * η_G a) • p.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (mul_pos (hκ0 a) (hηG a).1).le]
          nlinarith [mem_closedBall_zero_iff.mp p.2.2, hκn1])⟩)
      have hmem : (G_raw a).disc.framing p ∈ (C_pre a).disc.framing '' {p : StandardHandle | rs a ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1} := by
        rw [hGout a p hle.le]
        exact ⟨q, ⟨(hrc_ge_rs a).trans hle.le, mem_ball_zero_iff.mp hpO⟩, ((C_pre a).disc.extMap_eq q).symm⟩
      exact disjoint_left.mp (hAnn_disj_B a) hmem hxB
  · intro a h x u hu hEq
    rw [hCpost_cm] at hEq ⊢
    have hx_lt : ‖(x : Euc2)‖ < r_cut a := by
      by_contra hge; push Not at hge
      have hκn1 : κ a * η_G a ≤ 1 := by nlinarith [hκ0 a, hκ1 a, (hηG a).1, (hηG a).2]
      let q : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
      have h1 : (G_raw a).disc.core x = (C_pre a).disc.framing q := by
        change (G_raw a).disc.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) = _
        rw [hGout a _ hge, smul_zero, (C_pre a).disc.extMap_eq]
      have h2 : (G_raw a).disc.core x = (P1.F_patch h).core ⟨u, ball_subset_closedBall hu⟩ := by
        rw [← discCoreMap4D_eq_core, hEq, discCoreMap4D_eq_core]
      exact disjoint_left.mp (hAnn_disj_F a) ⟨q, (hrc_ge_rs a).trans hge, h1.symm⟩
        (mem_iUnion.mpr ⟨h, ⟨_, h2.symm⟩⟩)
    have hev : (fun w : Euc2 => discCoreMap4D (I_fin a).disc ((r_cut a)⁻¹ • w)) =ᶠ[𝓝 x.1] discCoreMap4D (G_raw a).disc := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx_lt] with w hw
      have hw1 : ‖w‖ ≤ 1 := hw.le.trans (hrc1 a).le
      let wD : ClosedD2 := ⟨w, mem_closedBall_zero_iff.mpr hw1⟩
      have hG_at : discCoreMap4D (G_raw a).disc w = (G_raw a).disc.framing (wD, ⟨0, mem_closedBall_self zero_le_one⟩) :=
        discCoreMap4D_eq_core (G_raw a).disc wD
      rw [hG_at, hGin a (wD, ⟨0, mem_closedBall_self zero_le_one⟩) hw.le, smul_zero,
        ← hIclr_cm a]
      rfl
    let x' : ClosedD2 := ⟨(r_cut a)⁻¹ • x.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hrc0 a).le), inv_mul_le_iff₀ (hrc0 a), mul_one]
      exact hx_lt.le)⟩
    have hf_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (I_fin a).disc) :=
      (I_fin a).disc.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    exact fillTwist_04b2_transv_congr_left hev
      (fillTwist_04b2_transv_first_scale (inv_ne_zero (hrc0 a).ne') hf_cd ((hDone_fin h a).2.2.2.2 x' u hu)) hEq
  · intro h
    have hActh_fin : {a : A | h ∈ Active a}.Finite := by
      refine (step1_locallyFinite_finite_hits hLf0 (hUh_cl_cpt h)).subset ?_
      intro a ha; rcases (hMem_Active a h).mp ha with ⟨x, hxR, hxU⟩
      exact ⟨x, hSub_pre a (hIraw_sub a hxR), subset_closure hxU⟩
    let S_all : Set (A × ClosedD2) :=
      ⋃ a ∈ {a : A | h ∈ Active a},
        (fun x : ClosedD2 => (a, ⟨r_cut a • x.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (hrc0 a).le]
          nlinarith [mem_closedBall_zero_iff.mp x.2, hrc1 a])⟩)) ''
        {x : ClosedD2 | (I_fin a).disc.core x ∈ (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image}
    have hSall_fin : S_all.Finite :=
      hActh_fin.biUnion fun a _ => (hDone_fin h a).2.2.1.image _
    refine hSall_fin.subset ?_
    rintro ⟨a, x⟩ hxF
    rw [mem_setOf_eq, hCpost_core] at hxF
    have hx_lt : ‖(x : Euc2)‖ < r_cut a := by
      by_contra hge; push Not at hge
      let q : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
      have h1 : (G_raw a).disc.core x = (C_pre a).disc.framing q := by
        change (G_raw a).disc.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) = _
        rw [hGout a _ hge, smul_zero, (C_pre a).disc.extMap_eq]
      exact disjoint_left.mp (hAnn_disj_F a) ⟨q, (hrc_ge_rs a).trans hge, h1.symm⟩ (mem_iUnion.mpr ⟨h, hxF⟩)
    let x' : ClosedD2 := ⟨(r_cut a)⁻¹ • x.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hrc0 a).le), inv_mul_le_iff₀ (hrc0 a), mul_one]
      exact hx_lt.le)⟩
    have hCoreEq : (G_raw a).disc.core x = (I_fin a).disc.core x' := by
      change (G_raw a).disc.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) = _
      rw [hGin a _ hx_lt.le, smul_zero, ← hIclr_core a x']
      exact discCoreMap4D_eq_core (I_clr a).disc x'
    have hx'F : (I_fin a).disc.core x' ∈ range (P1.F_patch h).core := hCoreEq ▸ hxF
    have hact : h ∈ Active a := by
      by_contra hn
      exact disjoint_left.mp (hP_disj_inact a (C_fin a) (hP_fin a) h hn)
        ((I_fin a).disc.range_core_subset (mem_range_self x')) (hBh_Uh h (hF_core_sub_Bh h hx'F))
    refine mem_iUnion₂.mpr ⟨a, hact, x', ?_, ?_⟩
    · rcases hx'F with ⟨u, huEq⟩
      rw [← huEq]
      let S := ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface
      have hz := (P1.hz_props h u).1
      rw [(P1.hz_props h u).2]
      exact ⟨_, ⟨_, (S.sites.planeInclusion_mem_surface_iff
        (fplus06c2_rem34_sub_chart S.sites (fplus06c2_rem2_sub_rem34 S.sites hz.2))).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le), rfl⟩, rfl⟩
    · refine Prod.ext rfl (Subtype.ext ?_)
      change r_cut a • ((r_cut a)⁻¹ • x.1) = x.1
      rw [smul_smul, mul_inv_cancel₀ (hrc0 a).ne', one_smul]
  · intro a x hx
    rcases hGsub_all a hx with hI | h0
    · exact p1bStep3_mixedChain_mono le_rfl (by omega) (hP_mix a (C_fin a) (hP_fin a) x hI)
    · exact p1bStep3_mixedChain_mono le_rfl (by omega) (hMix0 a x h0)

/-! ## Section 4 — `k = 1` Reductions for Step 1 and Pillar B (`hP1B_v3`) -/

/-- Step 1 (`P1BStep3Prop181_Step1_Half1Height2AndR6Minus`) reduced to the **single**
remaining assumption `P1BStep3P181S3_S1_Piece1Rich` (`k = 1`)! -/
theorem p1bStep3_fillTwist_step1_of_P1Rich_only
    (hP1 : P1BStep3P181S3_S1_Piece1Rich) :
    P1BStep3Prop181_Step1_Half1Height2AndR6Minus :=
  p1bStep3_fillTwist_step1_of_P1Rich_P2Rich hP1 p1bStep3_fillTwist_piece2Rich_uncond

/-- Frozen Pillar B (`Poincare4DModern.Core.hP1B_v3`) reduced to the **single**
remaining assumption `P1BStep3P181S3_S1_Piece1Rich` (`k = 1`)! -/
theorem p1bStep3_fillTwist_hP1B_v3_of_P1Rich_only
    (hP1 : P1BStep3P181S3_S1_Piece1Rich) : hP1B_v3 :=
  p1bStep3_fillTwist_hP1B_v3_of_P1Rich_P2Rich hP1 p1bStep3_fillTwist_piece2Rich_uncond

end CloseP2Rich
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_fillTwist_piece2Rich_uncond
#print axioms Poincare4DModern.Core.p1bStep3_fillTwist_step1_of_P1Rich_only
#print axioms Poincare4DModern.Core.p1bStep3_fillTwist_hP1B_v3_of_P1Rich_only
