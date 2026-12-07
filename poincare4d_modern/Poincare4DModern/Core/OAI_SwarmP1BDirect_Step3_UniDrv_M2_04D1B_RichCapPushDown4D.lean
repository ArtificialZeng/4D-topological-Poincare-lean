import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_M2_04D1A_HandlePrepAndLocalPush4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_13_RichProtectedCaps4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_16_RichInactiveBase4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_17_PlusPushRooms4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_18_LocallyFiniteDriver4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_19_ExactInnerCapGlue4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_29_RichLocalityBudget4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_36_RichActiveLocusProtection4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_P181_03B_NegGenPosAndRooms4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C1_UnembedAndPatchNecks4D
import Batteries.Tactic.OpenPrivate

/-!
# Pillar 1B Direct V2 Step 3 — Rich Cap Unembedding, Push-Down & Patch Sliding (`M2_04D1B`)
(`OAI_SwarmP1BDirect_Step3_UniDrv_M2_04D1B_RichCapPushDown4D`)

Modular 3-stage pipeline taking `P1`, `hCol`, `S_clean`, and `HP : M2RichHandlePrep P1 S_clean`
and building `M2RichPushedCapsData P1 S_clean HP`:
- **Stage 1 (`m2_04d1b_stage1_unembed_and_rooms`)**: protected cap unembedding, outer open-collar
  base avoidance (`C_B0`), buffer annulus `A_buf`, outer core `A_out_core`, pairwise-disjoint rooms
  `Ω_h ⊇ closure U_h ⊇ U_h ⊇ closure U_in ⊇ U_in ⊇ K_h2`, fit-shrunk `C_B1`, and inner caps `C_in0`;
- **Stage 2 (`m2_04d1b_stage2_countable_pushSlide`)**: countable-room driver invoking
  `M2_04D1A.m2_04d1a_singleHandle_pushDown_and_slide` across all plus handles `H` → `I_fin`;
- **Stage 3 (`m2_04d1b_build_pushedCaps`)**: final normal thinning `ρ_fin` + exact annulus glue
  via `CdxS2P2_19.cdxS2P2_glue_inner_embedded_exact` → `M2RichPushedCapsData`.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real

open private fplus06c2_rem2_sub_rem34 fplus06c2_rem34_sub_chart
  fplus06c2_regularInterior_disj_towerAboveRoot from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C2_PushEmbeddedCapsToR3Patch4D

section RichCapPushDownHelpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma m2_04d1b_cast_cap_extMap {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (h : b₁ = b₂) (C : SmoothCap4D b₁) (z : Euc4) :
    (h ▸ C : SmoothCap4D b₂).disc.extMap z = C.disc.extMap z := by
  cases h; rfl

private lemma m2_04d1b_cast_cap_framing {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (h : b₁ = b₂) (C : SmoothCap4D b₁) (p : StandardHandle) :
    (h ▸ C : SmoothCap4D b₂).disc.framing p = C.disc.framing p := by
  cases h; rfl

/-- Helper: re-cast `C.subCap (α := 0)` on a `b.subDisc (α := 0) η₁` boundary back to a
`b.subDisc (α := 0) (η₁ * η₂)` boundary via `step1_subDisc_zero_comp`. -/
private lemma m2_04d1b_subCap_zero_recast
    {K : Set M} {b : FramedDiskBoundary M K}
    {η₁ η₂ : ℝ} (hη10 : 0 < η₁) (hη132 : η₁ ≤ 1 / 32)
    (hη20 : 0 < η₂) (hη232 : η₂ ≤ 1 / 32)
    (C : SmoothCap4D (b.subDisc (α := 0) (by norm_num) hη10 hη132)) :
    ∃ C' : SmoothCap4D (b.subDisc (α := 0) (by norm_num) (mul_pos hη10 hη20) (by nlinarith)),
      (∀ z : Euc4, C'.disc.extMap z =
        C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, η₂ • (euc4ToEuc2Prod z).2))) ∧
      (∀ p : StandardHandle, C'.disc.framing p =
        C.disc.extMap (euc2ProdToEuc4 (p.1.1, η₂ • p.2.1))) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      range C'.disc.framing ⊆ range C.disc.framing ∧
      (Injective C.disc.framing → Injective C'.disc.framing) := by
  have hEqB := step1_subDisc_zero_comp b hη10 hη132 hη20 hη232
  let C0 := C.subCap (α := 0) (by norm_num) hη20 hη232
  let C' : SmoothCap4D (b.subDisc (α := 0) (by norm_num) (mul_pos hη10 hη20) (by nlinarith)) :=
    hEqB ▸ C0
  have hext (z : Euc4) : C'.disc.extMap z =
      C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, η₂ • (euc4ToEuc2Prod z).2)) := by
    rw [m2_04d1b_cast_cap_extMap hEqB C0 z]
    change C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
      WithLp.toLp 2 ![η₂ * (euc4ToEuc2Prod z).2 0, Real.sin 0 + η₂ * (euc4ToEuc2Prod z).2 1])) = _
    congr 1; rw [Real.sin_zero, zero_add]
    apply congrArg euc2ProdToEuc4; refine Prod.ext rfl ?_
    ext i; fin_cases i <;> simp
  have hfr (p : StandardHandle) : C'.disc.framing p = C.disc.extMap (euc2ProdToEuc4 (p.1.1, η₂ • p.2.1)) := by
    rw [← C'.disc.extMap_eq, hext]; simp [handleToEuc4]
  have hsc (p : StandardHandle) :
      ∃ q : StandardHandle, q.1 = p.1 ∧ q.2.1 = η₂ • p.2.1 ∧ C'.disc.framing p = C.disc.framing q := by
    let q : StandardHandle := (p.1, ⟨η₂ • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hη20.le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
    exact ⟨q, rfl, rfl, (hfr p).trans (by rw [← C.disc.extMap_eq]; rfl)⟩
  refine ⟨C', hext, hfr, fun u => ?_, ?_, fun hInj p₁ p₂ hEq => ?_⟩
  · change C'.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [hfr, smul_zero]; exact C.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
  · rintro _ ⟨p, rfl⟩; obtain ⟨q, -, -, hq⟩ := hsc p; exact ⟨q, hq.symm⟩
  · obtain ⟨q₁, hq1a, hq1b, hq1⟩ := hsc p₁
    obtain ⟨q₂, hq2a, hq2b, hq2⟩ := hsc p₂
    have hq : q₁ = q₂ := hInj (hq1.symm.trans (hEq.trans hq2))
    exact Prod.ext (hq1a.symm.trans ((congrArg Prod.fst hq).trans hq2a))
      (Subtype.ext (smul_right_injective Euc2 hη20.ne'
        (hq1b.symm.trans ((congrArg (fun r : StandardHandle => r.2.1) hq).trans hq2b))))

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Helper: boundary of `b.subDisc (α := 0) η₁` contains boundary of `b.subDisc (α := 0) (η₁ * η₂)`. -/
private lemma m2_04d1b_subDisc_zero_range_subset
    {K : Set M} (b : FramedDiskBoundary M K)
    {η₁ η₂ : ℝ} (hη10 : 0 < η₁) (hη132 : η₁ ≤ 1 / 32)
    (hη20 : 0 < η₂) (hη232 : η₂ ≤ 1 / 32) :
    range (b.subDisc (α := 0) (by norm_num) (mul_pos hη10 hη20) (by nlinarith)).map ⊆
      range (b.subDisc (α := 0) (by norm_num) hη10 hη132).map := by
  rw [← step1_subDisc_zero_comp b hη10 hη132 hη20 hη232]
  rintro _ ⟨p, rfl⟩
  exact ⟨subDiscAttachingCoord (α := 0) (by norm_num) hη20 hη232 p, rfl⟩

/-- Helper: `subCap (α := 0)` `extMap` formula on arbitrary `SmoothCap4D b`. -/
private lemma m2_04d1b_subCap_zero_extMap
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32) (z : Euc4) :
    (C.subCap (α := 0) (by norm_num) hρ0 hρ32).disc.extMap z =
      C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ • (euc4ToEuc2Prod z).2)) := by
  change C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
    WithLp.toLp 2 ![ρ * (euc4ToEuc2Prod z).2 0, Real.sin 0 + ρ * (euc4ToEuc2Prod z).2 1])) = _
  congr 1; rw [Real.sin_zero, zero_add]
  apply congrArg euc2ProdToEuc4; refine Prod.ext rfl ?_
  ext i; fin_cases i <;> simp

/-- Helper: scaling the FIRST surface parameter by a nonzero scalar preserves 4D transversality. -/
private lemma m2_04d1b_transverse_first_scale
    {f g : Euc2 → M} {x y : Euc2} {a : ℝ} (ha : a ≠ 0)
    (hF : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ f)
    (hTr : IsManifoldTransverseAt 4 f g (a • x) y) :
    IsManifoldTransverseAt 4 (fun w => f (a • w)) g x y := by
  intro he
  let e := chartAt Euc4 (f (a • x))
  have he' : f (a • x) = g y := he
  have hdiff : DifferentiableAt ℝ (e ∘ f) (a • x) :=
    ((contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds (mem_chart_source Euc4 (f (a • x))))).comp _
      hF.contMDiffAt).contDiffAt.differentiableAt (by simp)
  have hch : fderiv ℝ (e ∘ fun w : Euc2 => f (a • w)) x =
      (fderiv ℝ (e ∘ f) (a • x)).comp (a • ContinuousLinearMap.id ℝ Euc2) :=
    (hdiff.hasFDerivAt.comp x (a • ContinuousLinearMap.id ℝ Euc2).hasFDerivAt).fderiv
  have hsurj : Surjective (a • ContinuousLinearMap.id ℝ Euc2).toLinearMap :=
    fun z => ⟨a⁻¹ • z, by simp [smul_smul, inv_mul_cancel₀ ha]⟩
  dsimp only [IsManifoldTransverseAt] at hTr ⊢
  rw [hch]
  change LinearMap.range ((fderiv ℝ (e ∘ f) (a • x)).toLinearMap.comp
      (a • ContinuousLinearMap.id ℝ Euc2).toLinearMap) ⊔
    LinearMap.range (fderiv ℝ (e ∘ g) y).toLinearMap = ⊤
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)]
  exact hTr he'

omit [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Helper: `IsManifoldTransverseAt 4` is unchanged if the first map agrees on a neighborhood. -/
private lemma m2_04d1b_transverse_congr_first_nhds
    {f₁ f₂ g : Euc2 → M} {x y : Euc2}
    (hev : f₁ =ᶠ[𝓝 x] f₂)
    (hTr : IsManifoldTransverseAt 4 f₁ g x y) :
    IsManifoldTransverseAt 4 f₂ g x y := by
  intro hEq
  have hx : f₁ x = f₂ x := hev.eq_of_nhds
  have hEq1 : f₁ x = g y := hx.trans hEq
  have hspan := hTr hEq1
  dsimp only [IsManifoldTransverseAt] at hspan ⊢
  have hev_ch : (chartAt Euc4 (f₁ x) ∘ f₂) =ᶠ[𝓝 x] (chartAt Euc4 (f₁ x) ∘ f₁) :=
    hev.symm.mono fun w hw => congrArg (chartAt Euc4 (f₁ x)) hw
  have hfd : fderiv ℝ (chartAt Euc4 (f₂ x) ∘ f₂) x = fderiv ℝ (chartAt Euc4 (f₁ x) ∘ f₁) x := by
    rw [← hx]; exact hev_ch.fderiv_eq
  rw [hfd, ← hx]
  exact hspan

/-- Helper: points of `remainingPlane (closedDisk 2)` never meet the torus chart slice. -/
private lemma m2_04d1b_rem2_ne_torus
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

/-- Helper: a Stage-6 terminal boundary in a 6-level tower avoids EVERY Stage-3 surface `r₃ i₁ i₂`. -/
private lemma m2_04d1b_terminalBoundary_disj_r3_surface
    {T : Tower} (dec : SixLevelTowerDecomp T) (hAdm : T.Admissible)
    (t : T.Terminal) (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) :
    Disjoint (T.terminalBoundary t).support (dec.r₃ i₁ i₂).surface.image := by
  have hA₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ hAdm
  have hA₂ (a : dec.r₁.Outlet) : (Tower.attach (dec.r₂ a) (dec.h₂ a)).Admissible :=
    dec.eq₂ a ▸ hA₁.sub a
  have hA₃ (a : dec.r₁.Outlet) (b : (dec.r₂ a).Outlet) :
      (Tower.attach (dec.r₃ a b) (dec.h₃ a b)).Admissible :=
    dec.eq₃ a b ▸ (hA₂ a).sub b
  have hA₄ (a : dec.r₁.Outlet) (b : (dec.r₂ a).Outlet) (c : (dec.r₃ a b).Outlet) :
      (Tower.attach (dec.r₄ a b c) (dec.h₄ a b c)).Admissible :=
    dec.eq₄ a b c ▸ (hA₃ a b).sub c
  have hA₅ (a : dec.r₁.Outlet) (b : (dec.r₂ a).Outlet) (c : (dec.r₃ a b).Outlet) (d : (dec.r₄ a b c).Outlet) :
      (Tower.attach (dec.r₅ a b c d) (dec.h₅ a b c d)).Admissible :=
    dec.eq₅ a b c d ▸ (hA₄ a b c).sub d
  have ht : t = dec.terminalToSigma.symm (dec.terminalToSigma t) := (dec.terminalToSigma.symm_apply_apply t).symm
  rw [ht]
  rcases dec.terminalToSigma t with ⟨⟨a, b, c, d, e⟩, o⟩
  rw [dec.terminalBoundary_symm]
  have h6 : (dec.h₆ a b c d e o).attachingBoundary.support ⊆ (dec.h₅ a b c d e).support :=
    (Tower.inlet_subset _).trans (congrArg Tower.support (dec.eq₆ a b c d e) ▸ Tower.child_subset _ o)
  have h5_int : (dec.h₅ a b c d e).support ⊆ (dec.h₄ a b c d).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₅ a b c d) ▸ (hA₅ a b c d).inside e
  have h4_int : (dec.h₄ a b c d).interiorSupport ⊆ (dec.h₃ a b c).interiorSupport :=
    (Tower.nostrict _).trans (congrArg Tower.interiorSupport (dec.eq₄ a b c) ▸ (hA₄ a b c).inside d)
  have h3_int : (dec.h₃ a b c).interiorSupport ⊆ (dec.h₂ a b).interiorSupport :=
    (Tower.nostrict _).trans (congrArg Tower.interiorSupport (dec.eq₃ a b) ▸ (hA₃ a b).inside c)
  have h2_int : (dec.h₂ a b).interiorSupport ⊆ (dec.h₁ a).interiorSupport :=
    (Tower.nostrict _).trans (congrArg Tower.interiorSupport (dec.eq₂ a) ▸ (hA₂ a).inside b)
  have hR3_sub_h2 : (dec.r₃ i₁ i₂).surface.image ⊆ (dec.h₂ i₁ i₂).support :=
    (dec.r₃ i₁ i₂).body.trans (congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.stage _)
  by_cases ha : a = i₁
  · subst a
    by_cases hb : b = i₂
    · subst b
      exact ((hA₃ i₁ i₂).interior_disjoint c).mono ((h6.trans h5_int).trans h4_int) (dec.r₃ i₁ i₂).body
    · exact ((hA₂ i₁).sibling_interior_disjoint hb).mono (((h6.trans h5_int).trans h4_int).trans h3_int) hR3_sub_h2
  · exact (hA₁.sibling_interior_disjoint ha).mono
      ((((h6.trans h5_int).trans h4_int).trans h3_int).trans h2_int)
      (hR3_sub_h2.trans (congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset _ i₂))

end RichCapPushDownHelpers

section RichCapPushDownMain

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG}
  {H5 : P1BDirectHeight5GropeFamily D}

/-- **Post-Pushdown Embedded Cap Data (`M2RichPushedCapsData`)**:
Packages the pushed-down, patch-slid, outer-collar-glued embedded cap family `C_B3` matching
EVERY cap-side hypothesis of `M2_04C2.p1bStep3_uniDrv_multiPatch_tube_h4_exactCollar_avoidSurf`
and `CdxUltra3A_23.cdxUltra3A_rich_tube_output`! -/
structure M2RichPushedCapsData
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁)
    (HP : M2RichHandlePrep P1 S_clean) where
  η : (Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}) → ℝ
  hη0 : ∀ a, 0 < η a
  hη32 : ∀ a, η a ≤ 1 / 32
  C_B3 : ∀ a, SmoothCap4D ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) (hη0 a) (hη32 a))
  r_in : (Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}) → ℝ
  hrin_lo : ∀ a, 1 / 2 ≤ r_in a
  hrin_lt : ∀ a, r_in a < 1
  hCB_outer : ∀ a (p : StandardHandle), r_in a ≤ ‖(p.1 : Euc2)‖ →
    (C_B3 a).disc.framing p = (P1.cap7_pos a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (p.1.1, η a • p.2.1))
  hCB_inj : ∀ a, Function.Injective (C_B3 a).disc.framing
  hCB_pw : Pairwise fun a₁ a₂ => Disjoint (range (C_B3 a₁).disc.framing) (range (C_B3 a₂).disc.framing)
  hCB_lf : LocallyFinite fun a => range (C_B3 a).disc.framing
  hCB_col_disj_core : ∀ a h,
    Disjoint ((C_B3 a).disc.framing '' {p : StandardHandle | r_in a ≤ ‖(p.1 : Euc2)‖})
      (range (HP.F_patch' h).core)
  hCB_disj_Sclean : ∀ a l i₁, Disjoint (range (C_B3 a).disc.framing) (S_clean l i₁).closedCarrier
  hCB_disj_UA1 : ∀ a h, Disjoint (range (C_B3 a).disc.framing) (P1.U_A1 h)
  hCB_disj_Dext : ∀ a h, Disjoint (range (C_B3 a).disc.framing) (range (HP.D_pos3' h).disc.framing)
  hCB_bdy_for : ∀ a l, a.1 ≠ l →
    Disjoint (range ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) (hη0 a) (hη32 a)).map)
      (P1.T6₁ l).baseCarrier
  hCB_hits_open : ∀ a h (x : ClosedD2), (C_B3 a).disc.core x ∈ range (HP.F_patch' h).core →
    ∃ u ∈ OpenD2, (HP.F_patch' h).extMap (euc2ProdToEuc4 (u, 0)) = (C_B3 a).disc.core x
  hCB_tr : ∀ a h (x : ClosedD2) (u : Euc2), u ∈ OpenD2 →
    IsManifoldTransverseAt 4 (discCoreMap4D (C_B3 a).disc)
      (fun w : Euc2 => (HP.F_patch' h).extMap (euc2ProdToEuc4 (w, 0))) x.1 u
  hCB_finHits : ∀ h, {p : (Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}) × ClosedD2 |
    (C_B3 p.1).disc.core p.2 ∈ range (HP.F_patch' h).core}.Finite
  hCB_open_base : ∀ a,
    ((C_B3 a).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∩
      (⋃ l, (P1.T6₁ l).baseCarrier) ⊆ ⋃ h, range (HP.F_patch' h).core
  hCB_mix : ∀ a, ∀ x ∈ range (C_B3 a).disc.framing,
    P1BStep3MixedChain r ε 3 8 x ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)

/-! ### Stage 1 — Protected Unembedding, Outer Collar Avoidance & Precompact Handle Rooms -/

private structure M2RichStage1Data
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁)
    (HP : M2RichHandlePrep P1 S_clean) where
  b_pre : (Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}) → FramedDiskBoundary M OG.obstacleWExt
  C_pre : ∀ a, SmoothCap4D (b_pre a)
  sc₁ : (Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}) → ℝ
  hsc₁0 : ∀ a, 0 < sc₁ a
  hsc₁32 : ∀ a, sc₁ a ≤ 1 / 32
  C_B0 : ∀ a, SmoothCap4D ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) (hsc₁0 a) (hsc₁32 a))
  ρ_fit : (Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}) → ℝ
  hρf0 : ∀ a, 0 < ρ_fit a
  hρf32 : ∀ a, ρ_fit a ≤ 1 / 32
  C_B1 : ∀ a, SmoothCap4D ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num)
    (mul_pos (hsc₁0 a) (hρf0 a)) (by nlinarith [hsc₁0 a, hsc₁32 a, hρf0 a, hρf32 a]))
  b_in0 : (Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}) → FramedDiskBoundary M OG.obstacleWExt
  C_in0 : ∀ a, SmoothCap4D (b_in0 a)
  r_in : (Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}) → ℝ
  hrin_lo : ∀ a, 1 / 2 ≤ r_in a
  hrin_lt : ∀ a, r_in a < 1
  Ω_h : P181S3PlusHdl P1.T6₁ P1.dec₁ → Set M
  U_in : P181S3PlusHdl P1.T6₁ P1.dec₁ → Set M
  U_h : P181S3PlusHdl P1.T6₁ P1.dec₁ → Set M
  hCpre_pw : Pairwise fun a₁ a₂ => Disjoint (range (C_pre a₁).disc.framing) (range (C_pre a₂).disc.framing)
  hCpre_lf : LocallyFinite fun a => range (C_pre a).disc.framing
  hCpre_disj_keep : ∀ a, Disjoint (range (C_pre a).disc.framing) (⋃ l, cdxS2P2_rich_baseRest P1 l)
  hCpre_disj_UA1 : ∀ a h, Disjoint (range (C_pre a).disc.framing) (closure (P1.U_A1 h))
  hCpre_disj_Dext : ∀ a h, Disjoint (range (C_pre a).disc.framing) (range (HP.D_pos3' h).disc.framing)
  hCpre_disj_guard : ∀ a h, Disjoint (range (C_pre a).disc.framing)
    ((P1.T6₁ h.1).Φ '' (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
      (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion '' closedBall (HP.z_g0 h) (HP.r_g h))))
  hCpre_disj_S : ∀ a l i₁, Disjoint (range (C_pre a).disc.framing) (S_clean l i₁).closedCarrier
  hCpre_mix : ∀ a, ∀ x ∈ range (C_pre a).disc.framing,
    P1BStep3MixedChain r ε 3 3 x ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)
  hB1_bdy_for : ∀ a l, a.1 ≠ l →
    Disjoint (range ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num)
      (mul_pos (hsc₁0 a) (hρf0 a)) (by nlinarith [hsc₁0 a, hsc₁32 a, hρf0 a, hρf32 a])).map) (P1.T6₁ l).baseCarrier
  hCB0_inj : ∀ a, Injective (C_B0 a).disc.framing
  hCB0_sub : ∀ a, range (C_B0 a).disc.framing ⊆ range (C_pre a).disc.framing
  hCB0_ann : ∀ a (p : StandardHandle), r_in a ≤ ‖(p.1 : Euc2)‖ →
    (C_B0 a).disc.framing p = (P1.cap7_pos a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (p.1.1, sc₁ a • p.2.1))
  hCB0_openBase : ∀ a (p : StandardHandle), r_in a ≤ ‖(p.1 : Euc2)‖ → ‖(p.1 : Euc2)‖ < 1 →
    (C_B0 a).disc.framing p ∉ ⋃ l, (P1.T6₁ l).baseCarrier
  hCB1_inj : ∀ a, Injective (C_B1 a).disc.framing
  hCB1_sub : ∀ a, range (C_B1 a).disc.framing ⊆ range (C_B0 a).disc.framing
  hCB1_fr : ∀ a (p : StandardHandle), (C_B1 a).disc.framing p =
    (C_B0 a).disc.extMap (euc2ProdToEuc4 (p.1.1, ρ_fit a • p.2.1))
  hCB1_core : ∀ a (u : ClosedD2), (C_B1 a).disc.core u = (C_B0 a).disc.core u
  hCB1_ann : ∀ a (p : StandardHandle), r_in a ≤ ‖(p.1 : Euc2)‖ →
    (C_B1 a).disc.framing p = (P1.cap7_pos a.1 a.2).disc.disc.extMap
      (euc2ProdToEuc4 (p.1.1, (sc₁ a * ρ_fit a) • p.2.1))
  hCin0_fr : ∀ a (p : StandardHandle), (C_in0 a).disc.framing p =
    (C_B1 a).disc.extMap (affDisc4D 0 ((r_in a + (r_in a + 1) / 2) / 2) (handleToEuc4 p))
  hCin0_inj : ∀ a, Injective (C_in0 a).disc.framing
  hCin0_rng : ∀ a, range (C_in0 a).disc.framing =
    (C_B1 a).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ (r_in a + (r_in a + 1) / 2) / 2}
  hCin0_fit : ∀ a h (u : ClosedD2), (C_in0 a).disc.core u ∈ U_in h →
    ∀ v : ClosedD2, (C_in0 a).disc.framing (u, v) ∈ U_h h
  hΩ_o : ∀ h, IsOpen (Ω_h h)
  hΩ_pw : Pairwise fun h₁ h₂ => Disjoint (Ω_h h₁) (Ω_h h₂)
  hΩ_lf : LocallyFinite Ω_h
  hΩ_H5U : ∀ h, Ω_h h ⊆ H5.U h.1
  hΩ_disj_buf : ∀ h a, Disjoint (Ω_h h)
    ((C_B0 a).disc.framing '' {p : StandardHandle | r_in a ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ ≤ (r_in a + 1) / 2})
  hUin_o : ∀ h, IsOpen (U_in h)
  hUh_o : ∀ h, IsOpen (U_h h)
  hKh2_Uin : ∀ h, (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ U_in h
  hUin_cl_Uh : ∀ h, closure (U_in h) ⊆ U_h h
  hUh_cl_Ω : ∀ h, closure (U_h h) ⊆ Ω_h h
  hUh_cpt : ∀ h, IsCompact (closure (U_h h))

set_option maxHeartbeats 2400000 in
private theorem m2_04d1b_stage1_unembed_and_rooms
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (hCol : P1BStep3CollarAndLShrunk C1)
    {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁)
    (hS_cap : ∀ k i₁ l t, Disjoint (S_clean k i₁).closedCarrier (range (P1.cap7_pos l t).disc.disc.core))
    (hS_mix46 : ∀ k i₁, ∀ x ∈ (S_clean k i₁).closedCarrier,
      P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt))
    (HP : M2RichHandlePrep P1 S_clean) :
    Nonempty (M2RichStage1Data P1 S_clean HP) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  let A := Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
  let H := P181S3PlusHdl P1.T6₁ P1.dec₁
  let Z_base : Set M := ⋃ l, (P1.T6₁ l).baseCarrier
  have hZbase_lf : LocallyFinite (fun l : OG.κ => (P1.T6₁ l).baseCarrier) :=
    p1bStep3_mixedRad_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1) (by omega) (by omega) _
      fun l _ hx => p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ l) hx
  have hWh_lf : LocallyFinite P1.W_h := cdxS2P2_rich_handle_rooms_lf P1
  let Z_keep : Set M := ⋃ l, cdxS2P2_rich_baseRest P1 l
  obtain ⟨hZkeep_cl, hCap_disj_Zkeep, _, _⟩ := cdxS2P2_rich_baseRest_props P1 hCol
  let K_guard (h : H) : Set M :=
    (P1.T6₁ h.1).Φ '' (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
      (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion '' closedBall (HP.z_g0 h) (HP.r_g h)))
  have hKguard_sub_Fcore (h : H) : K_guard h ⊆ range (HP.F_patch' h).core := by
    rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨x, _, rfl⟩ := HP.hBg_sub h hz; exact ⟨x, (HP.hz'_props h x).2⟩
  have hKguard_cpt (h : H) : IsCompact (K_guard h) := by
    let r₃ := (P1.dec₁ h.1).r₃ h.2.1 h.2.2.1
    have hBg_r2 : closedBall (HP.z_g0 h) (HP.r_g h) ⊆ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2) := by
      intro z hz; obtain ⟨x, _, rfl⟩ := HP.hBg_sub h hz; exact (HP.hz'_props h x).1
    have hBg_src : closedBall (HP.z_g0 h) (HP.r_g h) ⊆ r₃.surface.sites.planeChartSource :=
      fun z hz => fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ (hBg_r2 hz).2)
    have hBg_surf : r₃.surface.sites.planeInclusion '' closedBall (HP.z_g0 h) (HP.r_g h) ⊆ r₃.surface.sites.surface := by
      rintro _ ⟨z, hz, rfl⟩
      exact (r₃.surface.sites.planeInclusion_mem_surface_iff (hBg_src hz)).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hBg_r2 hz).1).le)
    have hImg_W : r₃.surface.image ⊆ (P1.T6₁ h.1).W :=
      ((m2_04d1a_r3_sub_h2 P1 h).trans (m2_04d1a_h2_sub_tower P1 h)).trans (subset_union_left.trans (P1.T6₁ h.1).base_sub)
    exact (((isCompact_closedBall (HP.z_g0 h) (HP.r_g h)).image_of_continuousOn
        (r₃.surface.sites.diffeoOn_planeInclusion.cont.mono hBg_src)).image_of_continuousOn
        (r₃.surface.continuousOn_parametrization.mono hBg_surf)).image_of_continuousOn
      ((P1.T6₁ h.1).smooth.continuousOn.mono ((image_mono hBg_surf).trans hImg_W))
  let Z_hdl_h (h : H) : Set M := closure (P1.U_A1 h) ∪ range (HP.D_pos3' h).disc.framing ∪ K_guard h
  have hZhdl_sub_W (h : H) : Z_hdl_h h ⊆ P1.W_h h :=
    union_subset (union_subset ((P1.hUA1_cl_sub h).trans sdiff_subset)
      ((HP.hD'_sub_Vext' h).trans ((HP.hVext'_sub h).trans (P1.hVext_sub_W h))))
      ((hKguard_sub_Fcore h).trans ((HP.F_patch' h).range_core_subset.trans
        ((HP.hF'_sub_OF' h).trans ((HP.hOF'_sub h).trans (P1.hOF_sub_W h)))))
  let Z_hdl : Set M := ⋃ h : H, Z_hdl_h h
  have hZhdl_cl : IsClosed Z_hdl :=
    (hWh_lf.subset hZhdl_sub_W).isClosed_iUnion fun h =>
      (((P1.hUA1_cpt h).union (isCompact_range (HP.D_pos3' h).disc.framing.continuous)).union (hKguard_cpt h)).isClosed
  obtain ⟨b_pre, C_pre, scale₀, rs₀, hsc₀_bnd, hrs₀_bnd, hCpre_inj, hCpre_pw, hCpre_lf,
      hCpre_disj_extra, hCpre_disj_S, hBpre_for, hCpre_mix, hbpre_eq, hCpre_ann⟩ :=
    cdxS2P2_rich_embedded_caps_avoid P1 S_clean hS_cap hS_mix46 (Z_keep ∪ Z_hdl)
      (hZkeep_cl.union hZhdl_cl) fun k t => (hCap_disj_Zkeep k t).union_right
        (disjoint_iUnion_right.mpr fun h => ((P1.hWh_disj_cap7 h k t).mono_left (hZhdl_sub_W h)).symm)
  let C_pre0 (a : A) : SmoothCap4D ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num) (hsc₀_bnd a).1 (hsc₀_bnd a).2) :=
    (hbpre_eq a (hsc₀_bnd a).1 (hsc₀_bnd a).2) ▸ (C_pre a)
  -- Build `C_B0`:
  have hB0_ex : ∀ a : A, ∃ (ρ₀ r_in : ℝ) (hρ0 : 0 < ρ₀) (hρ32 : ρ₀ ≤ 1 / 32)
      (C_B0 : SmoothCap4D ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num)
        (mul_pos (hsc₀_bnd a).1 hρ0) (by nlinarith [(hsc₀_bnd a).1, (hsc₀_bnd a).2, hρ0, hρ32]))),
      1 / 2 ≤ r_in ∧ r_in < 1 ∧
      Injective C_B0.disc.framing ∧
      range C_B0.disc.framing ⊆ range (C_pre a).disc.framing ∧
      (∀ p : StandardHandle, r_in ≤ ‖(p.1 : Euc2)‖ →
        C_B0.disc.framing p = (P1.cap7_pos a.1 a.2).disc.disc.extMap
          (euc2ProdToEuc4 (p.1.1, (scale₀ a * ρ₀) • p.2.1))) ∧
      (∀ p : StandardHandle, r_in ≤ ‖(p.1 : Euc2)‖ → ‖(p.1 : Euc2)‖ < 1 →
        C_B0.disc.framing p ∉ Z_base) := fun a => by
    obtain ⟨q₁, s₁, hq10, _, hs10, hOwn⟩ :=
      p1bStep3_p181_outlet_openBase_disj_baseCarrier (P1.T6₁ a.1) (P1.dec₁ a.1)
        (m2_04d1a_collar_L_shrunk₁ hCol P1 a.1) a.2.1
    obtain ⟨q₂, s₂, hq20, _, hs20, _, hGerm⟩ :=
      exists_annular_box_of_eventuallyEq_attachingCircle_ST (P1.cap7_pos a.1 a.2).collar
    let Z_for : Set M := ⋃ l : {l : OG.κ // l ≠ a.1}, (P1.T6₁ l.1).baseCarrier
    have hZfor_cl : IsClosed Z_for :=
      (hZbase_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun l =>
        (P1.T6₁ l.1).isCompact_baseCarrier.isClosed
    have hAtt_cpt : IsCompact ({p : StandardHandle | ‖(p.1 : Euc2)‖ = 1}) :=
      (isClosed_eq (continuous_subtype_val.comp continuous_fst).norm continuous_const).isCompact
    obtain ⟨δ_for, hδfor0, hδfor_sub⟩ :=
      hAtt_cpt.exists_thickening_subset_open (hZfor_cl.isOpen_compl.preimage (C_pre a).disc.framing.continuous)
        (fun p hp1 hmem => by
          rcases mem_iUnion.mp hmem with ⟨⟨l, hne⟩, hl⟩
          exact disjoint_left.mp (hBpre_for a l (Ne.symm hne))
            ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, ((C_pre a).disc.agrees_boundary _).symm⟩ hl)
    let q₃ : ℝ := min (1 / 2) (δ_for / 2)
    have hq30 : 0 < q₃ := lt_min (by norm_num) (half_pos hδfor0)
    let q_a : ℝ := min q₁ (min q₂ q₃)
    have hqa0 : 0 < q_a := lt_min hq10 (lt_min hq20 hq30)
    let r_in : ℝ := max (rs₀ a) (1 - q_a / 2)
    have hrin_lo : 1 / 2 ≤ r_in := (hrs₀_bnd a).1.trans (le_max_left _ _)
    have hrin_lt : r_in < 1 := max_lt (hrs₀_bnd a).2 (by linarith)
    let s_a : ℝ := min s₁ s₂
    let ρ₀ : ℝ := min (1 / 32) (s_a / (2 * scale₀ a))
    have hρ0 : 0 < ρ₀ := lt_min (by norm_num) (div_pos (lt_min hs10 hs20) (mul_pos two_pos (hsc₀_bnd a).1))
    have hρ32 : ρ₀ ≤ 1 / 32 := min_le_left _ _
    obtain ⟨C_B0, _, hCB0_fr, _, hCB0_sub, hCB0_inj⟩ :=
      m2_04d1b_subCap_zero_recast (hsc₀_bnd a).1 (hsc₀_bnd a).2 hρ0 hρ32 (C_pre0 a)
    have hCB0_to_pre (p : StandardHandle) :
        C_B0.disc.framing p = (C_pre a).disc.framing (p.1, ⟨ρ₀ • p.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg hρ0.le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1, hρ0, hρ32])⟩) := by
      rw [hCB0_fr p, m2_04d1b_cast_cap_extMap (hbpre_eq a (hsc₀_bnd a).1 (hsc₀_bnd a).2) (C_pre a),
        ← (C_pre a).disc.extMap_eq]; rfl
    have hCB0_ann_loc (p : StandardHandle) (hp : r_in ≤ ‖(p.1 : Euc2)‖) :
        C_B0.disc.framing p = (P1.cap7_pos a.1 a.2).disc.disc.extMap
          (euc2ProdToEuc4 (p.1.1, (scale₀ a * ρ₀) • p.2.1)) := by
      let q_pre : StandardHandle := (p.1, ⟨ρ₀ • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hρ0.le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1, hρ0, hρ32])⟩)
      have h1 : C_B0.disc.framing p = (C_pre a).disc.framing q_pre := hCB0_to_pre p
      rw [h1, hCpre_ann a q_pre ((le_max_left _ _).trans hp)]
      congr 1; apply congrArg euc2ProdToEuc4; exact Prod.ext rfl (smul_smul (scale₀ a) ρ₀ p.2.1)
    refine ⟨ρ₀, r_in, hρ0, hρ32, C_B0, hrin_lo, hrin_lt,
      hCB0_inj (fun p₁ p₂ hEq => hCpre_inj a (by
        rwa [m2_04d1b_cast_cap_framing, m2_04d1b_cast_cap_framing] at hEq)),
      hCB0_sub.trans (by rintro _ ⟨p, rfl⟩; exact ⟨p, (m2_04d1b_cast_cap_framing _ _ _).symm⟩),
      hCB0_ann_loc,
      fun p hp_lo hp_lt hyB => ?_⟩
    rcases mem_iUnion.mp hyB with ⟨l, hyl⟩
    by_cases hl : l = a.1
    · subst l
      have hEq_orig : C_B0.disc.framing p = (P1.cap7_pos a.1 a.2).disc.disc.extMap
          (euc2ProdToEuc4 (p.1.1, (scale₀ a * ρ₀) • p.2.1)) := hCB0_ann_loc p hp_lo
      let z₁ : ℂ := complexToEuc2CLE_A8.symm p.1.1
      let z₂ : ℂ := complexToEuc2CLE_A8.symm ((scale₀ a * ρ₀) • p.2.1)
      have hz1_norm : ‖z₁‖ = ‖p.1.1‖ := complexToEuc2CLE_A8_symm_norm p.1.1
      have hz2_norm : ‖z₂‖ = (scale₀ a * ρ₀) * ‖p.2.1‖ := by
        rw [complexToEuc2CLE_A8_symm_norm, norm_smul, Real.norm_of_nonneg (mul_pos (hsc₀_bnd a).1 hρ0).le]
      have hsr : scale₀ a * ρ₀ ≤ s_a / 2 := by
        have hmul := mul_le_mul_of_nonneg_left (min_le_right (1 / 32 : ℝ) (s_a / (2 * scale₀ a))) (hsc₀_bnd a).1.le
        have hcancel : scale₀ a * (s_a / (2 * scale₀ a)) = s_a / 2 := by field_simp [(hsc₀_bnd a).1.ne']
        linarith
      have hz2_lt : ‖z₂‖ < s_a := by
        rw [hz2_norm]; nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1, lt_min hs10 hs20]
      have hqa_le1 : q_a ≤ q₁ := min_le_left _ _
      have hqa_le2 : q_a ≤ q₂ := (min_le_right _ _).trans (min_le_left _ _)
      have hbox := hGerm (z₁, z₂)
        (by change 1 - q₂ < ‖z₁‖; rw [hz1_norm]; linarith [le_max_right (rs₀ a) (1 - q_a / 2)])
        (by change ‖z₁‖ < 1 + q₂; rw [hz1_norm]; linarith [hq20])
        (hz2_lt.trans_le (min_le_right _ _))
      have hCplx : complexTwoToEuc4CLE_A8 (z₁, z₂) = euc2ProdToEuc4 (p.1.1, (scale₀ a * ρ₀) • p.2.1) := by
        rw [complexTwoToEuc4CLE_A8_apply]
        simp only [z₁, z₂, ContinuousLinearEquiv.apply_symm_apply]
      have hbox' : (P1.T6₁ a.1).Φ (((P1.T6₁ a.1).tower.terminalBoundary a.2.1).chart (z₁, z₂)) =
          (P1.cap7_pos a.1 a.2).disc.disc.extMap (complexTwoToEuc4CLE_A8 (z₁, z₂)) := hbox
      rw [hEq_orig, ← hCplx] at hyl
      exact hOwn z₁ z₂ (by rw [hz1_norm]; linarith [le_max_right (rs₀ a) (1 - q_a / 2)])
        (by rw [hz1_norm]; exact hp_lt) (hz2_lt.trans_le (min_le_left _ _)) (hbox'.symm ▸ hyl)
    · let q : StandardHandle := (p.1, ⟨ρ₀ • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hρ0.le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1, hρ0, hρ32])⟩)
      have hnorm_pos : 0 < ‖p.1.1‖ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hrin_lo.trans hp_lo)
      let q_att : StandardHandle := (⟨‖p.1.1‖⁻¹ • p.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne'])⟩, q.2)
      have hdist : dist q q_att < δ_for := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        change dist p.1.1 (‖p.1.1‖⁻¹ • p.1.1) < δ_for
        rw [dist_eq_norm, show p.1.1 - ‖p.1.1‖⁻¹ • p.1.1 = (1 - ‖p.1.1‖⁻¹) • p.1.1 by rw [sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith [(one_le_inv₀ hnorm_pos).mpr hp_lt.le]),
          neg_sub, sub_mul, inv_mul_cancel₀ hnorm_pos.ne', one_mul]
        have hq3_le : q₃ ≤ δ_for / 2 := min_le_right _ _
        have hqa_le3 : q_a ≤ q₃ := (min_le_right _ _).trans (min_le_right _ _)
        linarith [le_max_right (rs₀ a) (1 - q_a / 2)]
      exact hδfor_sub (Metric.mem_thickening_iff.mpr ⟨q_att, by
        change ‖‖p.1.1‖⁻¹ • p.1.1‖ = 1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne'], hdist⟩)
        (hCB0_to_pre p ▸ mem_iUnion.mpr ⟨⟨l, hl⟩, hyl⟩)
  choose ρ₀ r_in hρ0 hρ32 C_B0 hrin_lo hrin_lt hCB0_inj hCB0_sub hCB0_ann hCB0_openBase using hB0_ex
  let sc₁ (a : A) : ℝ := scale₀ a * ρ₀ a
  have hsc₁0 (a : A) : 0 < sc₁ a := mul_pos (hsc₀_bnd a).1 (hρ0 a)
  have hsc₁32 (a : A) : sc₁ a ≤ 1 / 32 := by dsimp [sc₁]; nlinarith [(hsc₀_bnd a).1, (hsc₀_bnd a).2, hρ0 a, hρ32 a]
  -- Build buffer `Z_buf` and rooms `Ω_h ⊇ closure U_h ⊇ U_h ⊇ closure U_in ⊇ U_in ⊇ K_h2`:
  let A_buf (a : A) : Set M :=
    (C_B0 a).disc.framing '' {p : StandardHandle | r_in a ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ ≤ (r_in a + 1) / 2}
  let Z_buf : Set M := ⋃ a : A, A_buf a
  have hZbuf_cl : IsClosed Z_buf :=
    (hCpre_lf.subset fun a => (image_subset_range _ _).trans (hCB0_sub a)).isClosed_iUnion fun a =>
      (((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
        (isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const)).isCompact.image
        (C_B0 a).disc.framing.continuous).isClosed
  let Z_UA1 : Set M := ⋃ h : H, closure (P1.U_A1 h)
  have hZUA1_cl : IsClosed Z_UA1 :=
    (hWh_lf.subset fun h => (P1.hUA1_cl_sub h).trans sdiff_subset).isClosed_iUnion fun h => (P1.hUA1_cpt h).isClosed
  obtain ⟨R_h, hRh_o, hKh2_Rh, hRh_H5U, hRh_pw, hRh_lf⟩ := cdxS2P2_rich_plus_subtree_rooms P1
  let Ω_h (h : H) : Set M := (R_h h ∩ ((P1.T6₁ h.1).Φ '' (P1.T6₁ h.1).W)) \ (Z_UA1 ∪ Z_buf)
  have hΩ_o (h : H) : IsOpen (Ω_h h) := ((hRh_o h).inter (P1.T6₁ h.1).openV).sdiff (hZUA1_cl.union hZbuf_cl)
  have hΩ_lf : LocallyFinite Ω_h := hRh_lf.subset fun _ => sdiff_subset.trans inter_subset_left
  have hRooms_ex : ∀ h : H, ∃ U_in U_h : Set M,
      IsOpen U_in ∧ IsOpen U_h ∧
      (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ U_in ∧
      closure U_in ⊆ U_h ∧ closure U_h ⊆ Ω_h h ∧ IsCompact (closure U_h) := fun h => by
    have hKh2_W : ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ (P1.T6₁ h.1).W :=
      (m2_04d1a_h2_sub_tower P1 h).trans (subset_union_left.trans (P1.T6₁ h.1).base_sub)
    have hKh2_cpt : IsCompact ((P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support) :=
      ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).compact_support.image_of_continuousOn
        ((P1.T6₁ h.1).smooth.continuousOn.mono hKh2_W)
    have hKh2_base : (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ (P1.T6₁ h.1).baseCarrier := by
      rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (m2_04d1a_h2_sub_tower P1 h hz), rfl⟩
    have hKh2_Ω : (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ Ω_h h := fun y hy => by
      refine ⟨⟨hKh2_Rh h hy, image_mono hKh2_W hy⟩, ?_⟩
      rintro (hyU | hyB)
      · rcases mem_iUnion.mp hyU with ⟨h', hy'⟩
        by_cases he : h' = h
        · subst h'; exact (P1.hUA1_cl_sub h hy').2 (hKh2_base hy)
        · exact disjoint_left.mp (P1.hWh_disj_other_h2 h' h he) (P1.hUA1_cl_sub h' hy').1 hy
      · rcases mem_iUnion.mp hyB with ⟨a, p, ⟨hp1, hp2⟩, rfl⟩
        exact hCB0_openBase a p hp1 (hp2.trans_lt (by linarith [hrin_lt a])) (mem_iUnion.mpr ⟨h.1, hKh2_base hy⟩)
    obtain ⟨U_h, hUh_o, hKh2_Uh, hUh_cl, hUh_cpt⟩ :=
      exists_open_between_and_isCompact_closure hKh2_cpt (hΩ_o h) hKh2_Ω
    obtain ⟨U_in, hUin_o, hKh2_Uin, hUin_cl, _⟩ :=
      exists_open_between_and_isCompact_closure hKh2_cpt hUh_o hKh2_Uh
    exact ⟨U_in, U_h, hUin_o, hUh_o, hKh2_Uin, hUin_cl, hUh_cl, hUh_cpt⟩
  choose U_in U_h hUin_o hUh_o hKh2_Uin hUin_cl_Uh hUh_cl_Ω hUh_cpt using hRooms_ex
  -- Build `C_B1` (fit-shrunk) and `C_in0` (inner restriction to `r_inner a`):
  have hB1_ex : ∀ a : A, ∃ (ρ_fit : ℝ) (hρf0 : 0 < ρ_fit) (hρf32 : ρ_fit ≤ 1 / 32)
      (C_B1 : SmoothCap4D ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num)
        (mul_pos (hsc₁0 a) hρf0) (by nlinarith [hsc₁0 a, hsc₁32 a, hρf0, hρf32]))),
      Injective C_B1.disc.framing ∧
      range C_B1.disc.framing ⊆ range (C_B0 a).disc.framing ∧
      (∀ p : StandardHandle, C_B1.disc.framing p = (C_B0 a).disc.extMap (euc2ProdToEuc4 (p.1.1, ρ_fit • p.2.1))) ∧
      (∀ u : ClosedD2, C_B1.disc.core u = (C_B0 a).disc.core u) ∧
      (∀ p : StandardHandle, r_in a ≤ ‖(p.1 : Euc2)‖ →
        C_B1.disc.framing p = (P1.cap7_pos a.1 a.2).disc.disc.extMap
          (euc2ProdToEuc4 (p.1.1, (sc₁ a * ρ_fit) • p.2.1))) ∧
      (∀ h : H, ∀ u : ClosedD2, C_B1.disc.core u ∈ U_in h →
        ∀ v : ClosedD2, C_B1.disc.framing (u, v) ∈ U_h h) := fun a => by
    have hFinH : {h : H | (range (C_B0 a).disc.framing ∩ Ω_h h).Nonempty}.Finite :=
      (step1_locallyFinite_finite_hits hΩ_lf (isCompact_range (C_B0 a).disc.framing.continuous)).subset
        fun _ ⟨y, hy1, hy2⟩ => ⟨y, hy2, hy1⟩
    have hOneH (h : H) : ∃ δ > 0, ∀ (u : ClosedD2), (C_B0 a).disc.core u ∈ closure (U_in h) →
        ∀ v : Euc2, ‖v‖ ≤ δ → (C_B0 a).disc.extMap (euc2ProdToEuc4 (u.1, v)) ∈ U_h h := by
      let K_u : Set Euc4 := (fun u : ClosedD2 => euc2ProdToEuc4 (u.1, 0)) ''
        {u : ClosedD2 | (C_B0 a).disc.core u ∈ closure (U_in h)}
      have hKu_cpt : IsCompact K_u :=
        (isClosed_closure.preimage (C_B0 a).disc.core.continuous).isCompact.image
          (contDiff_euc2ProdToEuc4.continuous.comp (continuous_subtype_val.prodMk continuous_const))
      have hKu_sub : K_u ⊆ (C_B0 a).disc.extMap ⁻¹' U_h h := by
        rintro _ ⟨u, hu, rfl⟩
        show (C_B0 a).disc.extMap (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ U_h h
        rw [(C_B0 a).disc.extMap_eq]
        exact hUin_cl_Uh h hu
      obtain ⟨δ, hδ0, hδ_sub⟩ :=
        hKu_cpt.exists_thickening_subset_open ((hUh_o h).preimage (C_B0 a).disc.contMDiff_extMap.continuous) hKu_sub
      refine ⟨δ / 2, half_pos hδ0, fun u hu v hv => hδ_sub (Metric.mem_thickening_iff.mpr
        ⟨euc2ProdToEuc4 (u.1, 0), ⟨u, hu, rfl⟩, ?_⟩)⟩
      rw [dist_eq_norm]
      have hle := norm_euc2ProdToEuc4_sub_le u.1 v u.1 0
      rw [sub_self, norm_zero, zero_add, sub_zero] at hle; linarith
    choose δ_h hδh0 hδh_spec using hOneH
    let S_δ : Finset ℝ := insert (1 / 32 : ℝ) (hFinH.toFinset.image δ_h)
    let ρ_fit : ℝ := S_δ.min' (Finset.insert_nonempty _ _)
    have hρf0 : 0 < ρ_fit := (Finset.lt_min'_iff _ _).mpr fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx'; · norm_num
      · rcases Finset.mem_image.mp hx' with ⟨h, _, rfl⟩; exact hδh0 h
    have hρf32 : ρ_fit ≤ 1 / 32 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    obtain ⟨C_B1, _, hCB1_fr, hCB1_core, hCB1_sub, hCB1_inj⟩ :=
      m2_04d1b_subCap_zero_recast (hsc₁0 a) (hsc₁32 a) hρf0 hρf32 (C_B0 a)
    refine ⟨ρ_fit, hρf0, hρf32, C_B1, hCB1_inj (hCB0_inj a), hCB1_sub, hCB1_fr, hCB1_core, ?_, fun h u hu v => ?_⟩
    · intro p hp
      let q : StandardHandle := (p.1, ⟨ρ_fit • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hρf0.le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1, hρf0, hρf32])⟩)
      have h1 : C_B1.disc.framing p = (C_B0 a).disc.framing q := by
        rw [hCB1_fr p, ← (C_B0 a).disc.extMap_eq]; rfl
      rw [h1, hCB0_ann a q hp]
      congr 1; apply congrArg euc2ProdToEuc4; exact Prod.ext rfl (smul_smul (sc₁ a) ρ_fit p.2.1)
    · rw [hCB1_core u] at hu
      have hh_mem : h ∈ hFinH.toFinset := hFinH.mem_toFinset.mpr
        ⟨(C_B0 a).disc.core u, (C_B0 a).disc.range_core_subset (mem_range_self u),
          hUh_cl_Ω h (subset_closure (hUin_cl_Uh h (subset_closure hu)))⟩
      have hρ_le : ρ_fit ≤ δ_h h := Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hh_mem))
      rw [hCB1_fr (u, v)]
      refine hδh_spec h u (subset_closure hu) (ρ_fit • v.1) ?_
      rw [norm_smul, Real.norm_of_nonneg hρf0.le]
      nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1]
  choose ρ_fit hρf0 hρf32 C_B1 hCB1_inj hCB1_sub hCB1_fr hCB1_core hCB1_ann hCB1_fit using hB1_ex
  have hIn0_ex : ∀ a : A, ∃ (b_in : FramedDiskBoundary M OG.obstacleWExt) (C_in : SmoothCap4D b_in),
      (∀ p : StandardHandle, C_in.disc.framing p =
        (C_B1 a).disc.extMap (affDisc4D 0 ((r_in a + (r_in a + 1) / 2) / 2) (handleToEuc4 p))) ∧
      Injective C_in.disc.framing ∧
      range C_in.disc.framing =
        (C_B1 a).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ (r_in a + (r_in a + 1) / 2) / 2} := fun a => by
    have hri0 : 0 < (r_in a + (r_in a + 1) / 2) / 2 := by linarith [hrin_lo a, hrin_lt a]
    have hri1 : (r_in a + (r_in a + 1) / 2) / 2 < 1 := by linarith [hrin_lt a]
    obtain ⟨b_in, C_in, _, _, h3, h4, h5, _⟩ :=
      fplus_smoothCap_restrict_inner_disc (C_B1 a) (hCB1_inj a) hri0 hri1
    exact ⟨b_in, C_in, h3, h4, h5⟩
  choose b_in0 C_in0 hCin0_fr hCin0_inj hCin0_rng using hIn0_ex
  refine ⟨{
    b_pre := b_pre, C_pre := C_pre, sc₁ := sc₁, hsc₁0 := hsc₁0, hsc₁32 := hsc₁32, C_B0 := C_B0
    ρ_fit := ρ_fit, hρf0 := hρf0, hρf32 := hρf32, C_B1 := C_B1, b_in0 := b_in0, C_in0 := C_in0
    r_in := r_in, hrin_lo := hrin_lo, hrin_lt := hrin_lt, Ω_h := Ω_h, U_in := U_in, U_h := U_h
    hCpre_pw := hCpre_pw, hCpre_lf := hCpre_lf
    hCpre_disj_keep := fun a => (hCpre_disj_extra a).mono_right subset_union_left
    hCpre_disj_UA1 := fun a h => (hCpre_disj_extra a).mono_right fun _ hx =>
      Or.inr (mem_iUnion.mpr ⟨h, Or.inl (Or.inl hx)⟩)
    hCpre_disj_Dext := fun a h => (hCpre_disj_extra a).mono_right fun _ hx =>
      Or.inr (mem_iUnion.mpr ⟨h, Or.inl (Or.inr hx)⟩)
    hCpre_disj_guard := fun a h => (hCpre_disj_extra a).mono_right fun _ hx =>
      Or.inr (mem_iUnion.mpr ⟨h, Or.inr hx⟩)
    hCpre_disj_S := hCpre_disj_S, hCpre_mix := hCpre_mix
    hB1_bdy_for := fun a l hne => by
      have hsub1 := m2_04d1b_subDisc_zero_range_subset (P1.cap7_pos a.1 a.2).b
        (hsc₁0 a) (hsc₁32 a) (hρf0 a) (hρf32 a)
      have hsub2 := m2_04d1b_subDisc_zero_range_subset (P1.cap7_pos a.1 a.2).b
        (hsc₀_bnd a).1 (hsc₀_bnd a).2 (hρ0 a) (hρ32 a)
      have hsub := hsub1.trans hsub2
      rw [← hbpre_eq a (hsc₀_bnd a).1 (hsc₀_bnd a).2] at hsub
      exact (hBpre_for a l hne).mono_left hsub
    hCB0_inj := hCB0_inj, hCB0_sub := hCB0_sub, hCB0_ann := hCB0_ann, hCB0_openBase := hCB0_openBase
    hCB1_inj := hCB1_inj, hCB1_sub := hCB1_sub, hCB1_fr := hCB1_fr, hCB1_core := hCB1_core, hCB1_ann := hCB1_ann
    hCin0_fr := hCin0_fr, hCin0_inj := hCin0_inj, hCin0_rng := hCin0_rng
    hCin0_fit := fun a h u hu v => by
      let r_in' := (r_in a + (r_in a + 1) / 2) / 2
      have hr'0 : 0 < r_in' := by dsimp [r_in']; linarith [hrin_lo a, hrin_lt a]
      have hr'1 : r_in' < 1 := by dsimp [r_in']; linarith [hrin_lt a]
      let u' : ClosedD2 := ⟨r_in' • u.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hr'0.le]; nlinarith [mem_closedBall_zero_iff.mp u.2, norm_nonneg u.1, hr'0, hr'1])⟩
      have hfr_eq (w : ClosedD2) : (C_in0 a).disc.framing (u, w) = (C_B1 a).disc.framing (u', w) := by
        rw [hCin0_fr a, ← (C_B1 a).disc.extMap_eq]; congr 1; simp [affDisc4D, handleToEuc4, u', r_in']
      rw [hfr_eq v]; exact hCB1_fit a h u' ((hfr_eq ⟨0, mem_closedBall_self zero_le_one⟩) ▸ hu) v
    hΩ_o := hΩ_o
    hΩ_pw := fun _ _ hne => (hRh_pw hne).mono (sdiff_subset.trans inter_subset_left) (sdiff_subset.trans inter_subset_left)
    hΩ_lf := hΩ_lf
    hΩ_H5U := fun h => (sdiff_subset.trans inter_subset_left).trans (hRh_H5U h)
    hΩ_disj_buf := fun h a => disjoint_left.mpr fun _ hyΩ hyB => hyΩ.2 (Or.inr (mem_iUnion.mpr ⟨a, hyB⟩))
    hUin_o := hUin_o, hUh_o := hUh_o, hKh2_Uin := hKh2_Uin, hUin_cl_Uh := hUin_cl_Uh
    hUh_cl_Ω := hUh_cl_Ω, hUh_cpt := hUh_cpt
  }⟩

/-! ### Stage 2 — Countable-Room Push-Down & Patch Sliding on Inner Caps -/

private structure M2RichStage2Data
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁)
    (HP : M2RichHandlePrep P1 S_clean)
    (S1 : M2RichStage1Data P1 S_clean HP) where
  I_fin : ∀ a, SmoothCap4D (S1.b_in0 a)
  hI_inj : ∀ a, Injective (I_fin a).disc.framing
  hI_pw : Pairwise fun a₁ a₂ => Disjoint (range (I_fin a₁).disc.framing) (range (I_fin a₂).disc.framing)
  hI_out : ∀ a (p : StandardHandle), (S1.C_in0 a).disc.framing p ∉ (⋃ h, S1.U_h h) →
    (I_fin a).disc.framing p = (S1.C_in0 a).disc.framing p
  hI_in : ∀ a (h : P181S3PlusHdl P1.T6₁ P1.dec₁) (p : StandardHandle), (S1.C_in0 a).disc.framing p ∈ S1.U_h h →
    (I_fin a).disc.framing p ∈ S1.U_h h
  hI_disj_Sclean : ∀ a l i₁, Disjoint (range (I_fin a).disc.framing) (S_clean l i₁).closedCarrier
  hI_disj_keep : ∀ a, Disjoint (range (I_fin a).disc.framing) (⋃ l, cdxS2P2_rich_baseRest P1 l)
  hI_disj_UA1 : ∀ a (h : P181S3PlusHdl P1.T6₁ P1.dec₁), Disjoint (range (I_fin a).disc.framing) (closure (P1.U_A1 h))
  hI_disj_Dext : ∀ a (h : P181S3PlusHdl P1.T6₁ P1.dec₁), Disjoint (range (I_fin a).disc.framing) (range (HP.D_pos3' h).disc.framing)
  hI_disj_outCore : ∀ a₁ a₂, Disjoint (range (I_fin a₁).disc.framing)
    ((S1.C_B0 a₂).disc.core '' {u : ClosedD2 | (S1.r_in a₂ + 1) / 2 ≤ ‖(u : Euc2)‖})
  hI_abv : ∀ (h : P181S3PlusHdl P1.T6₁ P1.dec₁) a, Disjoint (range (I_fin a).disc.core)
    ((P1.T6₁ h.1).Φ '' p1bStep2_towerAboveRoot ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1))
  hI_fin_r3 : ∀ (h : P181S3PlusHdl P1.T6₁ P1.dec₁) a, {x : ClosedD2 | (I_fin a).disc.core x ∈
    (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image}.Finite
  hI_hits : ∀ (h : P181S3PlusHdl P1.T6₁ P1.dec₁) a (x : ClosedD2), (I_fin a).disc.core x ∈
    (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image →
    ∃ u ∈ OpenD2, (HP.F_patch' h).extMap (euc2ProdToEuc4 (u, 0)) = (I_fin a).disc.core x
  hI_tr : ∀ (h : P181S3PlusHdl P1.T6₁ P1.dec₁) a (x : ClosedD2) (u : Euc2), u ∈ OpenD2 →
    IsManifoldTransverseAt 4 (discCoreMap4D (I_fin a).disc)
      (fun w => (HP.F_patch' h).extMap (euc2ProdToEuc4 (w, 0))) x.1 u

set_option maxHeartbeats 3200000 in
private theorem m2_04d1b_stage2_countable_pushSlide
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (hCol : P1BStep3CollarAndLShrunk C1)
    {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁)
    (hS_for : ∀ k i₁ l, k ≠ l → Disjoint (S_clean k i₁).closedCarrier (P1.T6₁ l).baseCarrier)
    (hS_mix46 : ∀ k i₁, ∀ x ∈ (S_clean k i₁).closedCarrier,
      P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt))
    (HP : M2RichHandlePrep P1 S_clean)
    (S1 : M2RichStage1Data P1 S_clean HP) :
    Nonempty (M2RichStage2Data P1 S_clean HP S1) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
  let A := Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
  let H := P181S3PlusHdl P1.T6₁ P1.dec₁
  let B := Σ k, (P1.dec₁ k).r₁.Outlet
  let r_mid (a : A) : ℝ := (S1.r_in a + 1) / 2
  let r_inner (a : A) : ℝ := (S1.r_in a + r_mid a) / 2
  have hWh_lf : LocallyFinite P1.W_h := cdxS2P2_rich_handle_rooms_lf P1
  have hH_ct : Countable H :=
    countable_of_locallyFinite_nonempty hWh_lf fun h =>
      ⟨(HP.F_patch' h).core ⟨0, mem_closedBall_self zero_le_one⟩,
        P1.hOF_sub_W h (HP.hOF'_sub h (HP.hF'_sub_OF' h ((HP.F_patch' h).range_core_subset (mem_range_self _))))⟩
  let Z_base : Set M := ⋃ l, (P1.T6₁ l).baseCarrier
  let Z_Sclean : Set M := ⋃ b : B, (S_clean b.1 b.2).closedCarrier
  have hZSclean_cl : IsClosed Z_Sclean :=
    (p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 4) (m_del := 6) (by omega) (by omega) _ hS_mix46).isClosed_iUnion
      fun b => (S_clean b.1 b.2).isCompact_closedCarrier.isClosed
  let Z_keep : Set M := ⋃ l, cdxS2P2_rich_baseRest P1 l
  obtain ⟨hZkeep_cl, _, hZkeep_disj_int, _⟩ := cdxS2P2_rich_baseRest_props P1 hCol
  let K_guard (h : H) : Set M :=
    (P1.T6₁ h.1).Φ '' (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
      (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion '' closedBall (HP.z_g0 h) (HP.r_g h)))
  have hBg_r2 (h : H) : closedBall (HP.z_g0 h) (HP.r_g h) ⊆
      ball (0 : ℂ) 1 ∩ ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.remainingPlane (closedDisk 2) := by
    intro z hz; obtain ⟨x, _, rfl⟩ := HP.hBg_sub h hz; exact (HP.hz'_props h x).1
  have hKguard_cpt (h : H) : IsCompact (K_guard h) := by
    let r₃ := (P1.dec₁ h.1).r₃ h.2.1 h.2.2.1
    have hBg_src : closedBall (HP.z_g0 h) (HP.r_g h) ⊆ r₃.surface.sites.planeChartSource :=
      fun z hz => fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ (hBg_r2 h hz).2)
    have hBg_surf : r₃.surface.sites.planeInclusion '' closedBall (HP.z_g0 h) (HP.r_g h) ⊆ r₃.surface.sites.surface := by
      rintro _ ⟨z, hz, rfl⟩
      exact (r₃.surface.sites.planeInclusion_mem_surface_iff (hBg_src hz)).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hBg_r2 h hz).1).le)
    have hImg_W : r₃.surface.image ⊆ (P1.T6₁ h.1).W :=
      ((m2_04d1a_r3_sub_h2 P1 h).trans (m2_04d1a_h2_sub_tower P1 h)).trans (subset_union_left.trans (P1.T6₁ h.1).base_sub)
    exact (((isCompact_closedBall (HP.z_g0 h) (HP.r_g h)).image_of_continuousOn
        (r₃.surface.sites.diffeoOn_planeInclusion.cont.mono hBg_src)).image_of_continuousOn
        (r₃.surface.continuousOn_parametrization.mono hBg_surf)).image_of_continuousOn
      ((P1.T6₁ h.1).smooth.continuousOn.mono ((image_mono hBg_surf).trans hImg_W))
  let Z_hdl_h (h : H) : Set M := closure (P1.U_A1 h) ∪ range (HP.D_pos3' h).disc.framing ∪ K_guard h
  have hZhdl_sub_W (h : H) : Z_hdl_h h ⊆ P1.W_h h :=
    union_subset (union_subset ((P1.hUA1_cl_sub h).trans sdiff_subset)
      ((HP.hD'_sub_Vext' h).trans ((HP.hVext'_sub h).trans (P1.hVext_sub_W h))))
      (Subset.trans (by
        rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
        obtain ⟨x, _, rfl⟩ := HP.hBg_sub h hz; exact ⟨x, (HP.hz'_props h x).2⟩)
        ((HP.F_patch' h).range_core_subset.trans ((HP.hF'_sub_OF' h).trans ((HP.hOF'_sub h).trans (P1.hOF_sub_W h)))))
  let Z_hdl : Set M := ⋃ h : H, Z_hdl_h h
  have hZhdl_cl : IsClosed Z_hdl :=
    (hWh_lf.subset hZhdl_sub_W).isClosed_iUnion fun h =>
      (((P1.hUA1_cpt h).union (isCompact_range (HP.D_pos3' h).disc.framing.continuous)).union (hKguard_cpt h)).isClosed
  let A_buf (a : A) : Set M :=
    (S1.C_B0 a).disc.framing '' {p : StandardHandle | S1.r_in a ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ ≤ r_mid a}
  let Z_buf : Set M := ⋃ a : A, A_buf a
  have hZbuf_cl : IsClosed Z_buf :=
    (S1.hCpre_lf.subset fun a => (image_subset_range _ _).trans (S1.hCB0_sub a)).isClosed_iUnion fun a =>
      (((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
        (isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const)).isCompact.image
        (S1.C_B0 a).disc.framing.continuous).isClosed
  have hZbuf_disj_base : Disjoint Z_buf Z_base := by
    rw [disjoint_left]; intro y hyBuf hyB
    rcases mem_iUnion.mp hyBuf with ⟨a, p, ⟨hp1, hp2⟩, rfl⟩
    exact S1.hCB0_openBase a p hp1 (hp2.trans_lt (by dsimp [r_mid]; linarith [S1.hrin_lt a])) hyB
  let A_out_core (a : A) : Set M := (S1.C_B0 a).disc.core '' {u : ClosedD2 | r_mid a ≤ ‖(u : Euc2)‖}
  let Z_out_core : Set M := ⋃ a : A, A_out_core a
  have hZout_cl : IsClosed Z_out_core :=
    (S1.hCpre_lf.subset fun a => ((image_subset_range _ _).trans (S1.C_B0 a).disc.range_core_subset).trans (S1.hCB0_sub a)).isClosed_iUnion
      fun a => ((isClosed_le continuous_const continuous_subtype_val.norm).isCompact.image (S1.C_B0 a).disc.core.continuous).isClosed
  have hZout_disj_act (h : H) : Disjoint Z_out_core
      ((P1.T6₁ h.1).Φ '' p1bStep2_towerActiveAboveRoot ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1)) := by
    rw [disjoint_left]; intro y hyOut hyAct
    rcases mem_iUnion.mp hyOut with ⟨a, u, hu, rfl⟩
    have hyBase : (S1.C_B0 a).disc.core u ∈ Z_base :=
      mem_iUnion.mpr ⟨h.1, cdxUltra3A_richActive_sub_base P1 h hyAct⟩
    by_cases hu1 : ‖(u : Euc2)‖ < 1
    · exact S1.hCB0_openBase a (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        (by dsimp [r_mid] at hu; linarith [S1.hrin_lt a]) hu1 hyBase
    · have hcore_eq : (S1.C_B0 a).disc.core u = (P1.cap7_pos a.1 a.2).disc.disc.core u := by
        change (S1.C_B0 a).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
        rw [S1.hCB0_ann a (u, ⟨0, mem_closedBall_self zero_le_one⟩) (by dsimp [r_mid] at hu; linarith [S1.hrin_lt a])]
        simp only [smul_zero]; exact (P1.cap7_pos a.1 a.2).disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      exact disjoint_left.mp (cdxUltra3A_richCap7_disj_active P1 a h) (hcore_eq ▸ mem_range_self u) hyAct
  have hZout_disj_r3 (h : H) : Disjoint Z_out_core
      ((P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image) := by
    rw [disjoint_left]; intro y hyOut hyR3
    rcases mem_iUnion.mp hyOut with ⟨a, u, hu, rfl⟩
    have hR3_base : (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image ⊆ (P1.T6₁ h.1).baseCarrier := by
      rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (m2_04d1a_h2_sub_tower P1 h (m2_04d1a_r3_sub_h2 P1 h hz)), rfl⟩
    by_cases hu1 : ‖(u : Euc2)‖ < 1
    · exact S1.hCB0_openBase a (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        (by dsimp [r_mid] at hu; linarith [S1.hrin_lt a]) hu1 (mem_iUnion.mpr ⟨h.1, hR3_base hyR3⟩)
    · have hu_eq1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
      have hcore_eq : (S1.C_B0 a).disc.core u = (P1.cap7_pos a.1 a.2).disc.disc.core u := by
        change (S1.C_B0 a).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
        rw [S1.hCB0_ann a (u, ⟨0, mem_closedBall_self zero_le_one⟩) (by dsimp [r_mid] at hu; linarith [S1.hrin_lt a])]
        simp only [smul_zero]; exact (P1.cap7_pos a.1 a.2).disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hterm : (S1.C_B0 a).disc.core u ∈ (P1.T6₁ a.1).Φ '' ((P1.T6₁ a.1).tower.terminalBoundary a.2.1).support := by
        rw [hcore_eq, ← p1bStep3_outletDisk_core_bdy_eq (P1.cap7_pos a.1 a.2)]; exact ⟨u, hu_eq1, rfl⟩
      by_cases hak : a.1 = h.1
      · rcases a with ⟨k, t⟩; dsimp only at hak; subst k
        rcases hterm with ⟨z₁, hz₁, hEq1⟩; rcases hyR3 with ⟨z₂, hz₂, hEq2⟩
        have hz₁W : z₁ ∈ (P1.T6₁ h.1).W := (P1.T6₁ h.1).base_sub (Or.inl ((P1.T6₁ h.1).tower.outlet_subset t.1 hz₁))
        have hz₂W : z₂ ∈ (P1.T6₁ h.1).W := (P1.T6₁ h.1).base_sub (Or.inl
          (m2_04d1a_h2_sub_tower P1 h (m2_04d1a_r3_sub_h2 P1 h hz₂)))
        exact disjoint_left.mp (m2_04d1b_terminalBoundary_disj_r3_surface (P1.dec₁ h.1) (P1.T6₁ h.1).admissible t.1 h.2.1 h.2.2.1)
          hz₁ ((P1.T6₁ h.1).injective hz₁W hz₂W (hEq1.trans hEq2.symm) ▸ hz₂)
      · exact disjoint_left.mp (p1bStep3_t6_baseCarrier_pairwise_disjoint P1.T6₁ hak)
          (by rcases hterm with ⟨z, hz, hzEq⟩; exact Or.inl ⟨z, Or.inl ((P1.T6₁ a.1).tower.outlet_subset a.2.1 hz), hzEq⟩)
          (hR3_base hyR3)
  have hCin0_sub_pre (a : A) : range (S1.C_in0 a).disc.framing ⊆ range (S1.C_pre a).disc.framing := by
    rw [S1.hCin0_rng a]; exact ((image_subset_range _ _).trans (S1.hCB1_sub a)).trans (S1.hCB0_sub a)
  have hCB1_to_B0 (a : A) (p : StandardHandle) :
      ∃ q : StandardHandle, q.1 = p.1 ∧ (S1.C_B1 a).disc.framing p = (S1.C_B0 a).disc.framing q := by
    let q : StandardHandle := (p.1, ⟨S1.ρ_fit a • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (S1.hρf0 a).le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1, S1.hρf0 a, S1.hρf32 a])⟩)
    exact ⟨q, rfl, (S1.hCB1_fr a p).trans ((S1.C_B0 a).disc.extMap_eq q)⟩
  have hbin0_sub_buf (a : A) : range (S1.b_in0 a).map ⊆ A_buf a := by
    rintro _ ⟨p, rfl⟩
    rw [← (S1.C_in0 a).disc.agrees_boundary p, S1.hCin0_fr a p.1]
    have hr_pos : 0 < r_inner a := by dsimp [r_inner, r_mid]; linarith [S1.hrin_lo a, S1.hrin_lt a]
    have hr_lt : r_inner a < 1 := by dsimp [r_inner, r_mid]; linarith [S1.hrin_lt a]
    let u' : ClosedD2 := ⟨r_inner a • p.1.1.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, mem_sphere_zero_iff_norm.mp p.2, mul_one]; exact hr_lt.le)⟩
    have h1 : (S1.C_B1 a).disc.extMap (affDisc4D 0 (r_inner a) (handleToEuc4 p.1)) = (S1.C_B1 a).disc.framing (u', p.1.2) := by
      rw [← (S1.C_B1 a).disc.extMap_eq]; congr 1; simp [affDisc4D, handleToEuc4, u']
    obtain ⟨q, hq1, hqEq⟩ := hCB1_to_B0 a (u', p.1.2)
    refine ⟨q, ⟨?_, ?_⟩, (h1.trans hqEq).symm⟩
    · rw [hq1]; change S1.r_in a ≤ ‖r_inner a • p.1.1.1‖
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, mem_sphere_zero_iff_norm.mp p.2, mul_one]
      dsimp [r_inner, r_mid]; linarith [S1.hrin_lt a]
    · rw [hq1]; change ‖r_inner a • p.1.1.1‖ ≤ r_mid a
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, mem_sphere_zero_iff_norm.mp p.2, mul_one]
      dsimp [r_inner, r_mid]; linarith [S1.hrin_lt a]
  have hCin0_disj_Zout (a : A) : Disjoint (range (S1.C_in0 a).disc.framing) Z_out_core := by
    rw [disjoint_left]; intro y hyIn hyOut
    rcases mem_iUnion.mp hyOut with ⟨a', u', hu', rfl⟩
    by_cases haa' : a = a'
    · subst a'
      rw [S1.hCin0_rng a] at hyIn; rcases hyIn with ⟨p, hp_le, hpEq⟩
      obtain ⟨q, hq1, hqEq⟩ := hCB1_to_B0 a p
      have hpu : p.1 = u' := hq1.symm.trans (congrArg Prod.fst (S1.hCB0_inj a (hqEq.symm.trans hpEq)))
      change ‖(p.1 : Euc2)‖ ≤ (S1.r_in a + (S1.r_in a + 1) / 2) / 2 at hp_le
      change r_mid a ≤ ‖(u' : Euc2)‖ at hu'
      rw [hpu] at hp_le; dsimp [r_mid] at hu'; linarith [S1.hrin_lt a]
    · exact disjoint_left.mp (S1.hCpre_pw haa') (hCin0_sub_pre a hyIn)
        (S1.hCB0_sub a' ((S1.C_B0 a').disc.range_core_subset (mem_range_self u')))
  have hUh_pw : Pairwise fun h₁ h₂ : H => Disjoint (S1.U_h h₁) (S1.U_h h₂) :=
    fun _ _ hne => (S1.hΩ_pw hne).mono (subset_closure.trans (S1.hUh_cl_Ω _)) (subset_closure.trans (S1.hUh_cl_Ω _))
  let Z_prot_g : Set M := OG.obstacleWExt ∪ Z_Sclean ∪ Z_keep ∪ Z_hdl ∪ Z_buf ∪ Z_out_core
  have hZprotg_cl : IsClosed Z_prot_g :=
    ((((OG.isClosed_obstacleWExt.union hZSclean_cl).union hZkeep_cl).union hZhdl_cl).union hZbuf_cl).union hZout_cl
  have hFinH_in (a : A) : {h : H | (range (S1.C_in0 a).disc.framing ∩ closure (S1.U_h h)).Nonempty}.Finite :=
    (step1_locallyFinite_finite_hits S1.hΩ_lf (isCompact_range (S1.C_in0 a).disc.framing.continuous)).subset
      fun h ⟨y, hy1, hy2⟩ => ⟨y, S1.hUh_cl_Ω h hy2, hy1⟩
  let Active (a : A) : Finset H := (hFinH_in a).toFinset
  let Untouched (h : H) (a : A) (I : SmoothCap4D (S1.b_in0 a)) : Prop :=
    ∀ p : StandardHandle, (S1.C_in0 a).disc.framing p ∈ S1.U_h h → I.disc.framing p = (S1.C_in0 a).disc.framing p
  let Done_inv (h : H) (a : A) (I : SmoothCap4D (S1.b_in0 a)) : Prop :=
    Disjoint (range I.disc.core) ((P1.T6₁ h.1).Φ '' p1bStep2_towerAboveRoot ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1)) ∧
    {x : ClosedD2 | I.disc.core x ∈ (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image}.Finite ∧
    (∀ x : ClosedD2, I.disc.core x ∈ (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image →
      ∃ u ∈ OpenD2, (HP.F_patch' h).extMap (euc2ProdToEuc4 (u, 0)) = I.disc.core x) ∧
    (∀ (x : ClosedD2) (u : Euc2), u ∈ OpenD2 →
      IsManifoldTransverseAt 4 (discCoreMap4D I.disc)
        (fun w => (HP.F_patch' h).extMap (euc2ProdToEuc4 (w, 0))) x.1 u)
  let P_inv (a : A) (I : SmoothCap4D (S1.b_in0 a)) : Prop :=
    Injective I.disc.framing ∧
    (∀ p : StandardHandle, (S1.C_in0 a).disc.framing p ∉ (⋃ h : H, S1.U_h h) →
      I.disc.framing p = (S1.C_in0 a).disc.framing p) ∧
    (∀ (h : H) (p : StandardHandle), (S1.C_in0 a).disc.framing p ∈ S1.U_h h → I.disc.framing p ∈ S1.U_h h) ∧
    (∀ h : H, Untouched h a I ∨ Done_inv h a I) ∧
    (∀ x ∈ Z_prot_g, x ∈ range I.disc.framing → x ∈ range (S1.C_in0 a).disc.framing)
  let Q_inv (a₁ a₂ : A) (I₁ : SmoothCap4D (S1.b_in0 a₁)) (I₂ : SmoothCap4D (S1.b_in0 a₂)) : Prop :=
    (a₁ ≠ a₂ → Disjoint (range I₁.disc.framing) (range I₂.disc.framing)) ∧
    (∀ h : H, ¬ Untouched h a₁ I₁ → Done_inv h a₂ I₂)
  have hP_iff_Uh (a : A) (I : SmoothCap4D (S1.b_in0 a)) (hP : P_inv a I) (h : H) (p : StandardHandle) :
      I.disc.framing p ∈ S1.U_h h ↔ (S1.C_in0 a).disc.framing p ∈ S1.U_h h := by
    constructor
    · intro hpI
      by_cases hU : (S1.C_in0 a).disc.framing p ∈ ⋃ h' : H, S1.U_h h'
      · rcases mem_iUnion.mp hU with ⟨h', hp'⟩
        by_cases he : h' = h
        · exact he ▸ hp'
        · exact (disjoint_left.mp (hUh_pw he) (hP.2.2.1 h' p hp') hpI).elim
      · rw [hP.2.1 p hU] at hpI; exact (hU (mem_iUnion.mpr ⟨h, hpI⟩)).elim
    · exact hP.2.2.1 h p
  have hPres_Done (j h : H) (hne : j ≠ h) (a : A) (I I' : SmoothCap4D (S1.b_in0 a))
      (hOut : ∀ p : StandardHandle, I.disc.framing p ∉ S1.U_h h → I'.disc.framing p = I.disc.framing p)
      (hIn : ∀ p : StandardHandle, I.disc.framing p ∈ S1.U_h h → I'.disc.framing p ∈ S1.U_h h)
      (hD : Done_inv j a I) : Done_inv j a I' := by
    have hKh2_j_Uh : (P1.T6₁ j.1).Φ '' ((P1.dec₁ j.1).h₂ j.2.1 j.2.2.1).support ⊆ S1.U_h j :=
      (S1.hKh2_Uin j).trans (subset_closure.trans (S1.hUin_cl_Uh j))
    have hAbv_sub : p1bStep2_towerAboveRoot ((P1.dec₁ j.1).h₂ j.2.1 j.2.2.1) ⊆ ((P1.dec₁ j.1).h₂ j.2.1 j.2.2.1).support := by
      rw [(P1.dec₁ j.1).eq₃ j.2.1 j.2.2.1, p1bStep2_towerAboveRoot_support_eq]; exact subset_union_right
    have hR3_sub : (P1.T6₁ j.1).Φ '' ((P1.dec₁ j.1).r₃ j.2.1 j.2.2.1).surface.image ⊆
        (P1.T6₁ j.1).Φ '' ((P1.dec₁ j.1).h₂ j.2.1 j.2.2.1).support := image_mono (m2_04d1a_r3_sub_h2 P1 j)
    have hSame_Uj (p : StandardHandle) (hp : I.disc.framing p ∈ S1.U_h j ∨ I'.disc.framing p ∈ S1.U_h j) :
        I'.disc.framing p = I.disc.framing p := by
      rcases hp with hp | hp'
      · exact hOut p fun hm => disjoint_left.mp (hUh_pw hne) hp hm
      · exact hOut p fun hm => disjoint_left.mp (hUh_pw hne) hp' (hIn p hm)
    have hSameCore (x : ClosedD2) (hx : I.disc.core x ∈ S1.U_h j ∨ I'.disc.core x ∈ S1.U_h j) :
        I'.disc.core x = I.disc.core x :=
      hSame_Uj (x, ⟨0, mem_closedBall_self zero_le_one⟩) hx
    have hSetEq : {x : ClosedD2 | I'.disc.core x ∈ (P1.T6₁ j.1).Φ '' ((P1.dec₁ j.1).r₃ j.2.1 j.2.2.1).surface.image} =
        {x : ClosedD2 | I.disc.core x ∈ (P1.T6₁ j.1).Φ '' ((P1.dec₁ j.1).r₃ j.2.1 j.2.2.1).surface.image} := by
      ext x
      change I'.disc.core x ∈ (P1.T6₁ j.1).Φ '' ((P1.dec₁ j.1).r₃ j.2.1 j.2.2.1).surface.image ↔
        I.disc.core x ∈ (P1.T6₁ j.1).Φ '' ((P1.dec₁ j.1).r₃ j.2.1 j.2.2.1).surface.image
      constructor <;> intro hx
      · rwa [← hSameCore x (Or.inr (hKh2_j_Uh (hR3_sub hx)))]
      · rwa [hSameCore x (Or.inl (hKh2_j_Uh (hR3_sub hx)))]
    refine ⟨?_, hSetEq ▸ hD.2.1, fun x hx => ?_, fun x u hu hEq => ?_⟩
    · rw [disjoint_left]; rintro _ ⟨x, rfl⟩ hy
      have hEq := hSameCore x (Or.inr (hKh2_j_Uh (image_mono hAbv_sub hy)))
      exact disjoint_left.mp hD.1 (hEq ▸ mem_range_self x) hy
    · have hEq := hSameCore x (Or.inr (hKh2_j_Uh (hR3_sub hx)))
      rw [hEq] at hx ⊢; exact hD.2.2.1 x hx
    · let uC : ClosedD2 := ⟨u, ball_subset_closedBall hu⟩
      have hF_in_R3 : (HP.F_patch' j).extMap (euc2ProdToEuc4 (u, 0)) ∈
          (P1.T6₁ j.1).Φ '' ((P1.dec₁ j.1).r₃ j.2.1 j.2.2.1).surface.image := by
        have h1 : (HP.F_patch' j).extMap (euc2ProdToEuc4 (u, 0)) = (HP.F_patch' j).core uC :=
          discCoreMap4D_eq_core (HP.F_patch' j) uC
        rw [h1, (HP.hz'_props j uC).2]; have hz := (HP.hz'_props j uC).1
        exact mem_image_of_mem _ (mem_image_of_mem _
          ((((P1.dec₁ j.1).r₃ j.2.1 j.2.2.1).surface.sites.planeInclusion_mem_surface_iff
            (fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ hz.2))).mpr
            (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)))
      have hx_in_Uj : I'.disc.core x ∈ S1.U_h j := by
        rw [← discCoreMap4D_eq_core I'.disc x, hEq]; exact hKh2_j_Uh (hR3_sub hF_in_R3)
      have hx_open : (x : Euc2) ∈ OpenD2 := by
        rw [mem_ball_zero_iff]; by_contra hn; push Not at hn
        have hx1 : ‖(x : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp x.2) hn
        have hB : I'.disc.core x ∈ range (S1.b_in0 a).map :=
          ⟨⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hx1⟩, (I'.disc.agrees_boundary _).symm⟩
        exact disjoint_left.mp (S1.hΩ_disj_buf j a) (S1.hUh_cl_Ω j (subset_closure hx_in_Uj)) (hbin0_sub_buf a hB)
      have hx_old_Uj : I.disc.core x ∈ S1.U_h j := by
        rwa [← hSameCore x (Or.inr hx_in_Uj)]
      have hev : discCoreMap4D I.disc =ᶠ[𝓝 x.1] discCoreMap4D I'.disc := by
        have hcont : Continuous (discCoreMap4D I.disc) :=
          I.disc.contMDiff_extMap.continuous.comp (contDiff_euc2ProdToEuc4.continuous.comp (continuous_id.prodMk continuous_const))
        filter_upwards [isOpen_ball.mem_nhds hx_open,
          hcont.continuousAt.eventually ((S1.hUh_o j).mem_nhds (by rw [discCoreMap4D_eq_core]; exact hx_old_Uj))] with w hwO hwU
        let wC : ClosedD2 := ⟨w, ball_subset_closedBall hwO⟩
        show discCoreMap4D I.disc wC.1 = discCoreMap4D I'.disc wC.1
        rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]
        exact (hSameCore wC (Or.inl (by rwa [← discCoreMap4D_eq_core I.disc wC]))).symm
      exact m2_04d1b_transverse_congr_first_nhds hev (hD.2.2.2 x u hu) hEq
  have hDone_of_nAct (a : A) (I : SmoothCap4D (S1.b_in0 a)) (hP : P_inv a I) (h : H) (hn : h ∉ Active a) :
      Done_inv h a I := by
    have hdisj : Disjoint (range I.disc.framing) (S1.U_h h) := by
      rw [disjoint_left]; rintro _ ⟨p, rfl⟩ hpU
      exact hn ((hFinH_in a).mem_toFinset.mpr ⟨(S1.C_in0 a).disc.framing p, mem_range_self p,
        subset_closure ((hP_iff_Uh a I hP h p).mp hpU)⟩)
    have hdisj_Kh2 : Disjoint (range I.disc.core) ((P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support) :=
      hdisj.mono I.disc.range_core_subset ((S1.hKh2_Uin h).trans (subset_closure.trans (S1.hUin_cl_Uh h)))
    have hAbv_sub : p1bStep2_towerAboveRoot ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1) ⊆ ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support := by
      rw [(P1.dec₁ h.1).eq₃ h.2.1 h.2.2.1, p1bStep2_towerAboveRoot_support_eq]; exact subset_union_right
    have hR3_sub : (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image ⊆
        (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support := image_mono (m2_04d1a_r3_sub_h2 P1 h)
    refine ⟨hdisj_Kh2.mono_right (image_mono hAbv_sub), ?_, fun x hx =>
      (disjoint_left.mp hdisj_Kh2 (mem_range_self x) (hR3_sub hx)).elim, fun x u hu hEq => ?_⟩
    · have hE : {x : ClosedD2 | I.disc.core x ∈ (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hx; exact disjoint_left.mp hdisj_Kh2 (mem_range_self x) (hR3_sub hx)
      rw [hE]; exact finite_empty
    · exfalso; let uC : ClosedD2 := ⟨u, ball_subset_closedBall hu⟩
      have h1 : I.disc.core x = (HP.F_patch' h).core uC := by
        rw [← discCoreMap4D_eq_core I.disc x, hEq]; exact discCoreMap4D_eq_core (HP.F_patch' h) uC
      have hF_in_R3 : (HP.F_patch' h).core uC ∈
          (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image := by
        rw [(HP.hz'_props h uC).2]; have hz := (HP.hz'_props h uC).1
        exact mem_image_of_mem _ (mem_image_of_mem _
          ((((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion_mem_surface_iff
            (fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ hz.2))).mpr
            (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)))
      exact disjoint_left.mp hdisj_Kh2 (mem_range_self x) (hR3_sub (h1.symm ▸ hF_in_R3))
  obtain ⟨I_fin, hIfin_P, hIfin_Q, hIfin_Done⟩ := @cdxS2P2_countable_room_driver H A hH_ct
    (fun a => SmoothCap4D (S1.b_in0 a)) Active P_inv Q_inv Done_inv S1.C_in0
    (fun a => ⟨S1.hCin0_inj a, fun _ _ => rfl, fun _ _ hp => hp, fun _ => Or.inl fun _ _ => rfl, fun _ _ hx => hx⟩)
    (fun _ _ => ⟨fun hne => (S1.hCpre_pw hne).mono (hCin0_sub_pre _) (hCin0_sub_pre _), fun _ hnt => (hnt fun _ _ => rfl).elim⟩)
    (fun h C_cur hP_cur hQ_cur => by
      by_cases hAllUnt : ∀ a : A, Untouched h a (C_cur a)
      · have hCur_fit (a : A) (u : ClosedD2) (hu : (C_cur a).disc.core u ∈ S1.U_in h) (v : ClosedD2) :
            (C_cur a).disc.framing (u, v) ∈ S1.U_h h := by
          have hu0_Uh := (hP_iff_Uh a (C_cur a) (hP_cur a) h (u, ⟨0, mem_closedBall_self zero_le_one⟩)).mp
            (subset_closure.trans (S1.hUin_cl_Uh h) hu)
          exact (hP_cur a).2.2.1 h (u, v) (S1.hCin0_fit a h u (hAllUnt a (u, ⟨0, mem_closedBall_self zero_le_one⟩) hu0_Uh ▸ hu) v)
        have hAh_fin : {a : A | h ∈ Active a}.Finite :=
          (step1_locallyFinite_finite_hits S1.hCpre_lf (S1.hUh_cpt h)).subset fun a ha => by
            rcases (hFinH_in a).mem_toFinset.mp ha with ⟨y, hy1, hy2⟩; exact ⟨y, hCin0_sub_pre a hy1, hy2⟩
        let n : ℕ := hAh_fin.toFinset.card
        let eA : Fin n ≃ hAh_fin.toFinset := (Fintype.equivFinOfCardEq (by simp [n])).symm
        let T_h : Tower := (P1.dec₁ h.1).h₂ h.2.1 h.2.2.1
        let r₃_h : TowerStage .uncapped := (P1.dec₁ h.1).r₃ h.2.1 h.2.2.1
        let h₃_h : r₃_h.Outlet → Tower := (P1.dec₁ h.1).h₃ h.2.1 h.2.2.1
        let Z_prot_h : Set M := (closure (S1.U_h h))ᶜ ∪ Z_prot_g
        have hcl_Zp : closure Z_prot_h ⊆ (S1.U_h h)ᶜ ∪ Z_prot_g := by
          rw [closure_union, hZprotg_cl.closure_eq]
          exact union_subset_union_left _ (closure_minimal (compl_subset_compl.mpr subset_closure) (S1.hUh_o h).isClosed_compl)
        have hKh2_W : T_h.support ⊆ (P1.T6₁ h.1).W := (m2_04d1a_h2_sub_tower P1 h).trans (subset_union_left.trans (P1.T6₁ h.1).base_sub)
        have hKh2_base : (P1.T6₁ h.1).Φ '' T_h.support ⊆ (P1.T6₁ h.1).baseCarrier := by
          rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (m2_04d1a_h2_sub_tower P1 h hz), rfl⟩
        have hH2_sub_Uh : (P1.T6₁ h.1).Φ '' T_h.support ⊆ S1.U_h h := (S1.hKh2_Uin h).trans (subset_closure.trans (S1.hUin_cl_Uh h))
        have hInt_disj_core (y : M) (hyInt : y ∈ (P1.T6₁ h.1).Φ '' T_h.interiorSupport) :
            y ∉ (S1.U_h h)ᶜ ∧ y ∉ OG.obstacleWExt ∧ y ∉ Z_Sclean ∧ y ∉ Z_keep ∧ y ∉ Z_buf ∧
            (∀ h' : H, h' ≠ h → y ∉ Z_hdl_h h') ∧ y ∉ closure (P1.U_A1 h) := by
          have hyKh2 : y ∈ (P1.T6₁ h.1).Φ '' T_h.support := image_mono (Tower.nostrict _) hyInt
          refine ⟨fun h1 => h1 (hH2_sub_Uh hyKh2),
            fun hK => (H5.U_sub_ext h.1 (S1.hΩ_H5U h (S1.hUh_cl_Ω h (subset_closure (hH2_sub_Uh hyKh2))))) hK,
            fun hyS => by rcases mem_iUnion.mp hyS with ⟨b, hb⟩; exact disjoint_left.mp (cdxS2P2_clean_disj_plus_interior P1 hCol S_clean hS_for b.1 b.2 h) hb hyInt,
            fun hyK => disjoint_left.mp (hZkeep_disj_int h) hyK hyInt,
            fun hyB => disjoint_left.mp hZbuf_disj_base hyB (mem_iUnion.mpr ⟨h.1, hKh2_base hyKh2⟩),
            fun h' hne hy' => disjoint_left.mp (P1.hWh_disj_other_h2 h' h hne) (hZhdl_sub_W h' hy') hyKh2,
            fun hyU => (P1.hUA1_cl_sub h hyU).2 (hKh2_base hyKh2)⟩
        have hZhdl_self_to_guard (y : M) (hyB : y ∈ Z_base) (hyH : y ∈ Z_hdl_h h) (hyNU : y ∉ closure (P1.U_A1 h)) :
            y ∈ K_guard h := by
          rcases hyH with (hU | hD) | hG
          · exact (hyNU hU).elim
          · exact (image_mono (image_mono (image_mono ball_subset_closedBall))) (HP.hVext'_inter_base h ⟨HP.hD'_sub_Vext' h hD, hyB⟩)
          · exact hG
        have hR3_W : r₃_h.surface.image ⊆ (P1.T6₁ h.1).W := (m2_04d1a_r3_sub_h2 P1 h).trans hKh2_W
        have hZp_disj_act : Disjoint (closure Z_prot_h) ((P1.T6₁ h.1).Φ '' p1bStep2_towerActiveAboveRoot T_h) := by
          refine Disjoint.mono_left hcl_Zp (disjoint_left.mpr fun y hyP hyAct => ?_)
          have hyInt : y ∈ (P1.T6₁ h.1).Φ '' T_h.interiorSupport :=
            image_mono ((p1bStep2_towerActiveAboveRoot_sub_aboveRoot (m2_04d1a_h2_admissible P1 h)).trans
              (p1bStep2_towerAboveRoot_sub_interior (m2_04d1a_h2_admissible P1 h))) hyAct
          have hC := hInt_disj_core y hyInt
          rcases hyP with hOut | (((((hK | hS) | hKp) | hHd) | hBf) | hOc)
          · exact hC.1 hOut
          · exact hC.2.1 hK
          · exact hC.2.2.1 hS
          · exact hC.2.2.2.1 hKp
          · rcases mem_iUnion.mp hHd with ⟨h', hy'⟩
            by_cases he : h' = h
            · subst h'
              have hyG := hZhdl_self_to_guard y (mem_iUnion.mpr ⟨h.1, cdxUltra3A_richActive_sub_base P1 h hyAct⟩) hy' hC.2.2.2.2.2.2
              rcases hyG with ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, hw1Eq⟩; rcases hyAct with ⟨w₂, hw₂, hw2Eq⟩
              have hz2 := hBg_r2 h hz
              have hreg : r₃_h.surface.sites.planeInclusion z ∈ r₃_h.surface.sites.regularInterior :=
                (r₃_h.surface.sites.planeInclusion_regularInterior
                  (fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ hz2.2))).mpr (mem_ball_zero_iff.mp hz2.1)
              have hw2Ab := p1bStep2_towerActiveAboveRoot_sub_aboveRoot (m2_04d1a_h2_admissible P1 h) hw₂
              have hEq := (P1.T6₁ h.1).injective (hR3_W ⟨_, hreg.1.1, rfl⟩)
                (hKh2_W (Tower.nostrict _ (p1bStep2_towerAboveRoot_sub_interior (m2_04d1a_h2_admissible P1 h) hw2Ab)))
                (hw1Eq.trans hw2Eq.symm)
              exact disjoint_left.mp (fplus06c2_regularInterior_disj_towerAboveRoot r₃_h h₃_h
                ((P1.dec₁ h.1).eq₃ h.2.1 h.2.2.1 ▸ m2_04d1a_h2_admissible P1 h)) ⟨_, hreg, rfl⟩
                ((P1.dec₁ h.1).eq₃ h.2.1 h.2.2.1 ▸ (hEq ▸ hw2Ab))
            · exact hC.2.2.2.2.2.1 h' he hy'
          · exact hC.2.2.2.2.1 hBf
          · exact disjoint_left.mp (hZout_disj_act h) hOc hyAct
        have hZp_disj_pl : Disjoint (closure Z_prot_h)
            ((P1.T6₁ h.1).Φ '' (r₃_h.surface.parametrization '' (r₃_h.surface.sites.planeInclusion ''
              ((ball (0 : ℂ) 1 ∩ r₃_h.surface.sites.remainingPlane (closedDisk (3 / 4))) \ closedBall (HP.z_g0 h) (HP.r_g h))))) := by
          refine Disjoint.mono_left hcl_Zp (disjoint_left.mpr fun y hyP hyPl => ?_)
          rcases hyPl with ⟨_, ⟨_, ⟨z, ⟨hz, hznG⟩, rfl⟩, rfl⟩, rfl⟩
          have hz_src : z ∈ r₃_h.surface.sites.planeChartSource := fplus06c2_rem34_sub_chart _ hz.2
          have hz_reg : r₃_h.surface.sites.planeInclusion z ∈ r₃_h.surface.sites.regularInterior :=
            (r₃_h.surface.sites.planeInclusion_regularInterior hz_src).mpr (mem_ball_zero_iff.mp hz.1)
          have hyInt : (P1.T6₁ h.1).Φ (r₃_h.surface.parametrization (r₃_h.surface.sites.planeInclusion z)) ∈
              (P1.T6₁ h.1).Φ '' T_h.interiorSupport := by
            refine ⟨_, ?_, rfl⟩; dsimp only [T_h]; rw [(P1.dec₁ h.1).eq₃ h.2.1 h.2.2.1]
            exact Tower.stageInterior_subset _ (subset_union_left (r₃_h.surface.interiorImage_eq_image ▸ ⟨_, hz_reg.1, rfl⟩))
          have hC := hInt_disj_core _ hyInt
          rcases hyP with hOut | (((((hK | hS) | hKp) | hHd) | hBf) | hOc)
          · exact hC.1 hOut
          · exact hC.2.1 hK
          · exact hC.2.2.1 hS
          · exact hC.2.2.2.1 hKp
          · rcases mem_iUnion.mp hHd with ⟨h', hy'⟩
            by_cases he : h' = h
            · subst h'
              have hyG := hZhdl_self_to_guard _ (mem_iUnion.mpr ⟨h.1, hKh2_base (image_mono (Tower.nostrict _) hyInt)⟩) hy' hC.2.2.2.2.2.2
              rcases hyG with ⟨_, ⟨_, ⟨z', hz'G, rfl⟩, rfl⟩, hEq⟩
              have hz'_src : z' ∈ r₃_h.surface.sites.planeChartSource :=
                fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ (hBg_r2 h hz'G).2)
              have hz'_s : r₃_h.surface.sites.planeInclusion z' ∈ r₃_h.surface.sites.surface :=
                (r₃_h.surface.sites.planeInclusion_mem_surface_iff hz'_src).mpr
                  (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hBg_r2 h hz'G).1).le)
              have hzz := r₃_h.surface.sites.diffeoOn_planeInclusion.injOn hz'_src hz_src
                (r₃_h.surface.embeddingOn_parametrization.injOn hz'_s hz_reg.1.1
                  ((P1.T6₁ h.1).injective (hR3_W ⟨_, hz'_s, rfl⟩) (hR3_W ⟨_, hz_reg.1.1, rfl⟩) hEq))
              exact hznG (hzz ▸ hz'G)
            · exact hC.2.2.2.2.2.1 h' he hy'
          · exact hC.2.2.2.2.1 hBf
          · exact disjoint_left.mp (hZout_disj_r3 h) hOc ⟨_, ⟨_, hz_reg.1.1, rfl⟩, rfl⟩
        have hZp_disj_tor (p : ScaledDisk) (hp : p ∈ r₃_h.surface.sites.sites) : Disjoint (closure Z_prot_h)
            ((P1.T6₁ h.1).Φ '' (r₃_h.surface.parametrization '' (r₃_h.surface.sites.torusInclusion p ''
              (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))) := by
          refine Disjoint.mono_left hcl_Zp (disjoint_left.mpr fun y hyP hyTor => ?_)
          rcases hyTor with ⟨_, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, rfl⟩
          have htor_src : torusParam w ∈ torusChartSource := fun ⟨a, ha, haEq⟩ =>
            hw.2 ⟨a, ha, torusParam_eq_of_interior
              (openUnitSquare_subset (punctureDisk_mem_openUnitSquare ((closedDisk_mem.mp ha).trans (by norm_num))))
              hw.1 haEq⟩
          have ht_int := r₃_h.surface.sites.torusInclusion_mem_interior hp htor_src
          have hyInt : (P1.T6₁ h.1).Φ (r₃_h.surface.parametrization (r₃_h.surface.sites.torusInclusion p (torusParam w))) ∈
              (P1.T6₁ h.1).Φ '' T_h.interiorSupport := by
            refine ⟨_, ?_, rfl⟩; dsimp only [T_h]; rw [(P1.dec₁ h.1).eq₃ h.2.1 h.2.2.1]
            exact Tower.stageInterior_subset _ (subset_union_left (r₃_h.surface.interiorImage_eq_image ▸ ⟨_, ht_int, rfl⟩))
          have hC := hInt_disj_core _ hyInt
          rcases hyP with hOut | (((((hK | hS) | hKp) | hHd) | hBf) | hOc)
          · exact hC.1 hOut
          · exact hC.2.1 hK
          · exact hC.2.2.1 hS
          · exact hC.2.2.2.1 hKp
          · rcases mem_iUnion.mp hHd with ⟨h', hy'⟩
            by_cases he : h' = h
            · subst h'
              have hyG := hZhdl_self_to_guard _ (mem_iUnion.mpr ⟨h.1, hKh2_base (image_mono (Tower.nostrict _) hyInt)⟩) hy' hC.2.2.2.2.2.2
              rcases hyG with ⟨_, ⟨_, ⟨z', hz'G, rfl⟩, rfl⟩, hEq⟩
              have hz'_src : z' ∈ r₃_h.surface.sites.planeChartSource :=
                fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ (hBg_r2 h hz'G).2)
              have hz'_s : r₃_h.surface.sites.planeInclusion z' ∈ r₃_h.surface.sites.surface :=
                (r₃_h.surface.sites.planeInclusion_mem_surface_iff hz'_src).mpr
                  (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hBg_r2 h hz'G).1).le)
              have hEq' := r₃_h.surface.embeddingOn_parametrization.injOn hz'_s ht_int.1
                ((P1.T6₁ h.1).injective (hR3_W ⟨_, hz'_s, rfl⟩) (hR3_W ⟨_, ht_int.1, rfl⟩) hEq)
              exact m2_04d1b_rem2_ne_torus r₃_h.surface.sites (hBg_r2 h hz'G).2 hp hw hEq'
            · exact hC.2.2.2.2.2.1 h' he hy'
          · exact hC.2.2.2.2.1 hBf
          · exact disjoint_left.mp (hZout_disj_r3 h) hOc ⟨_, ⟨_, ht_int.1, rfl⟩, rfl⟩
        obtain ⟨C_loc, hCloc_inj, hCloc_pw, hCloc_out, hCloc_in, hCloc_Z, hCloc_abv, hCloc_good,
            hCloc_hits, hCloc_tr⟩ :=
          m2_04d1a_singleHandle_pushDown_and_slide P.orient OG.isClosed_obstacleWExt
            (P1.T6₁ h.1).openW (P1.T6₁ h.1).smooth (P1.T6₁ h.1).injective (P1.T6₁ h.1).regular
            T_h r₃_h h₃_h ((P1.dec₁ h.1).eq₃ h.2.1 h.2.2.1) (m2_04d1a_h2_admissible P1 h) hKh2_W
            (HP.F_patch' h) (HP.z_patch' h) (HP.hF'_inj h) (HP.hz'_cont h) (HP.hz'_inj h)
            (HP.hz'_props h) (HP.hF'_transv_of_plane h)
            (HP.z_g0 h) (HP.hrg_pos h) (hBg_r2 h) (HP.x_safe h) (HP.hxsafe_open h) (HP.hxsafe_nBg h)
            (fun i : Fin n => C_cur (eA i).1) (fun i => (hP_cur (eA i).1).1)
            (fun i₁ i₂ hne => (hQ_cur (eA i₁).1 (eA i₂).1).1 (fun he => hne (eA.injective (Subtype.ext he))))
            (fun i => disjoint_left.mpr fun y hyC hyG =>
              disjoint_left.mp (S1.hCpre_disj_guard (eA i).1 h)
                (hCin0_sub_pre (eA i).1 ((hP_cur (eA i).1).2.2.2.2 y
                  (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨h, Or.inr hyG⟩)))) hyC)) hyG)
            (S1.hUin_o h) (S1.hUh_o h) (subset_closure.trans (S1.hUin_cl_Uh h)) (S1.hKh2_Uin h)
            (fun i u hu v => hCur_fit (eA i).1 u hu v)
            isClosed_closure.isOpen_compl
            (fun i => (hbin0_sub_buf (eA i).1).trans fun y hyB hcl =>
              disjoint_left.mp (S1.hΩ_disj_buf h (eA i).1) (S1.hUh_cl_Ω h hcl) hyB)
            subset_union_left
            (fun _ hK => Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hK))))))
            (fun _ hyG => Or.inr (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨h, Or.inr hyG⟩)))))
            hZp_disj_act hZp_disj_pl hZp_disj_tor
            (fun i => hZbuf_disj_base.mono ((hbin0_sub_buf (eA i).1).trans (subset_iUnion A_buf (eA i).1))
              (hKh2_base.trans (subset_iUnion (fun l => (P1.T6₁ l).baseCarrier) h.1)))
        have hAe (a : A) (ha : a ∈ hAh_fin.toFinset) : (eA (eA.symm ⟨a, ha⟩)).1 = a :=
          congrArg Subtype.val (eA.apply_symm_apply ⟨a, ha⟩)
        have hCur_ae (a : A) (ha : a ∈ hAh_fin.toFinset) (p : StandardHandle) :
            (C_cur (eA (eA.symm ⟨a, ha⟩)).1).disc.framing p = (C_cur a).disc.framing p := by
          have hgen : ∀ {b : A}, b = a → (C_cur b).disc.framing p = (C_cur a).disc.framing p := by
            rintro _ rfl; rfl
          exact hgen (hAe a ha)
        let C_next (a : A) : SmoothCap4D (S1.b_in0 a) :=
          if ha : a ∈ hAh_fin.toFinset then (congrArg S1.b_in0 (hAe a ha)) ▸ C_loc (eA.symm ⟨a, ha⟩) else C_cur a
        have hCnext_eq_mem (a : A) (ha : a ∈ hAh_fin.toFinset) :
            C_next a = (congrArg S1.b_in0 (hAe a ha)) ▸ C_loc (eA.symm ⟨a, ha⟩) := by
          simp only [C_next, ha, ↓reduceDIte]
        have hCnext_nmem (a : A) (ha : a ∉ hAh_fin.toFinset) : C_next a = C_cur a := by
          simp only [C_next, ha, ↓reduceDIte]
        have hCnext_fr_mem (a : A) (ha : a ∈ hAh_fin.toFinset) (p : StandardHandle) :
            (C_next a).disc.framing p = (C_loc (eA.symm ⟨a, ha⟩)).disc.framing p := by
          rw [hCnext_eq_mem a ha]
          exact m2_04d1b_cast_cap_framing (congrArg S1.b_in0 (hAe a ha)) (C_loc (eA.symm ⟨a, ha⟩)) p
        have hCnext_rng_mem (a : A) (ha : a ∈ hAh_fin.toFinset) :
            range (C_next a).disc.framing = range (C_loc (eA.symm ⟨a, ha⟩)).disc.framing := by
          ext y; simp only [mem_range, hCnext_fr_mem a ha]
        have hDone_cast (h0 : H) {a₁ a₂ : A} (hEq : a₁ = a₂) (I : SmoothCap4D (S1.b_in0 a₁))
            (hD : Done_inv h0 a₁ I) : Done_inv h0 a₂ ((congrArg S1.b_in0 hEq) ▸ I) := by
          subst hEq; exact hD
        have hCnext_out_h (a : A) (p : StandardHandle) (hp : (C_cur a).disc.framing p ∉ S1.U_h h) :
            (C_next a).disc.framing p = (C_cur a).disc.framing p := by
          by_cases ha : a ∈ hAh_fin.toFinset
          · rw [hCnext_fr_mem a ha p, hCloc_out (eA.symm ⟨a, ha⟩) p (by rw [hCur_ae a ha p]; exact hp), hCur_ae a ha p]
          · rw [hCnext_nmem a ha]
        have hCnext_in_h (a : A) (p : StandardHandle) (hp : (C_cur a).disc.framing p ∈ S1.U_h h) :
            (C_next a).disc.framing p ∈ S1.U_h h := by
          by_cases ha : a ∈ hAh_fin.toFinset
          · rw [hCnext_fr_mem a ha p]
            exact hCloc_in (eA.symm ⟨a, ha⟩) p (by rw [hCur_ae a ha p]; exact hp)
          · rw [hCnext_nmem a ha]; exact hp
        have hDone_next_h (a : A) : Done_inv h a (C_next a) := by
          by_cases ha : a ∈ hAh_fin.toFinset
          · rw [hCnext_eq_mem a ha]; let i := eA.symm ⟨a, ha⟩
            exact hDone_cast h (hAe a ha) (C_loc i) ⟨hCloc_abv i, (hCloc_good i).1, hCloc_hits i, hCloc_tr i⟩
          · rw [hCnext_nmem a ha]
            exact hDone_of_nAct a (C_cur a) (hP_cur a) h fun hm => ha (hAh_fin.mem_toFinset.mpr hm)
        have hUnt_other (j : H) (hne : j ≠ h) (a : A) :
            Untouched j a (C_next a) ↔ Untouched j a (C_cur a) := by
          constructor <;> intro hU p hp0
          · rw [← hCnext_out_h a p (fun hm => disjoint_left.mp (hUh_pw hne) ((hP_cur a).2.2.1 j p hp0) hm)]; exact hU p hp0
          · rw [hCnext_out_h a p (fun hm => disjoint_left.mp (hUh_pw hne) ((hP_cur a).2.2.1 j p hp0) hm)]; exact hU p hp0
        refine ⟨C_next, fun a => ?_, fun a₁ a₂ => ?_, hDone_next_h,
          fun j hne a hD => hPres_Done j h hne a (C_cur a) (C_next a) (hCnext_out_h a) (hCnext_in_h a) hD,
          fun a ha => hCnext_nmem a (fun hm => ha (hAh_fin.mem_toFinset.mp hm))⟩
        · refine ⟨?_, ?_, ?_, fun h' => ?_, ?_⟩
          · by_cases ha : a ∈ hAh_fin.toFinset
            · intro p₁ p₂ hEq
              rw [hCnext_fr_mem a ha p₁, hCnext_fr_mem a ha p₂] at hEq
              exact hCloc_inj _ hEq
            · rw [hCnext_nmem a ha]; exact (hP_cur a).1
          · intro p hp
            have hp_cur := (hP_cur a).2.1 p hp
            rw [hCnext_out_h a p (by rw [hp_cur]; exact fun hm => hp (mem_iUnion.mpr ⟨h, hm⟩)), hp_cur]
          · intro h' p hp0
            by_cases he : h' = h
            · subst h'; exact hCnext_in_h a p ((hP_cur a).2.2.1 h p hp0)
            · rw [hCnext_out_h a p (fun hm => disjoint_left.mp (hUh_pw he) ((hP_cur a).2.2.1 h' p hp0) hm)]
              exact (hP_cur a).2.2.1 h' p hp0
          · by_cases he : h' = h
            · subst h'; exact Or.inr (hDone_next_h a)
            · rcases (hP_cur a).2.2.2.1 h' with hU | hD
              · exact Or.inl ((hUnt_other h' he a).mpr hU)
              · exact Or.inr (hPres_Done h' h he a (C_cur a) (C_next a) (hCnext_out_h a) (hCnext_in_h a) hD)
          · intro x hxZ hxN
            by_cases ha : a ∈ hAh_fin.toFinset
            · rw [hCnext_rng_mem a ha] at hxN
              obtain ⟨p, hp⟩ := hCloc_Z (eA.symm ⟨a, ha⟩) x (Or.inr hxZ) hxN
              exact (hP_cur a).2.2.2.2 x hxZ ⟨p, (hCur_ae a ha p).symm.trans hp⟩
            · rw [hCnext_nmem a ha] at hxN; exact (hP_cur a).2.2.2.2 x hxZ hxN
        · refine ⟨fun hne => ?_, fun h' hnt => ?_⟩
          · rw [disjoint_left]; rintro y ⟨p₁, hp1⟩ ⟨p₂, hp2⟩
            by_cases ha1 : a₁ ∈ hAh_fin.toFinset <;> by_cases ha2 : a₂ ∈ hAh_fin.toFinset
            · rw [hCnext_fr_mem a₁ ha1 p₁] at hp1; rw [hCnext_fr_mem a₂ ha2 p₂] at hp2
              exact disjoint_left.mp (hCloc_pw fun h => hne (congrArg Subtype.val (eA.symm.injective h))) ⟨p₁, hp1⟩ ⟨p₂, hp2⟩
            · rw [hCnext_nmem a₂ ha2] at hp2
              have hy_nh : y ∉ S1.U_h h := fun hyU =>
                ha2 (hAh_fin.mem_toFinset.mpr ((hFinH_in a₂).mem_toFinset.mpr
                  ⟨(S1.C_in0 a₂).disc.framing p₂, mem_range_self p₂,
                    subset_closure ((hP_iff_Uh a₂ (C_cur a₂) (hP_cur a₂) h p₂).mp (hp2.symm ▸ hyU))⟩))
              rw [hCnext_out_h a₁ p₁ (fun hm => hy_nh (hp1 ▸ hCnext_in_h a₁ p₁ hm))] at hp1
              exact disjoint_left.mp ((hQ_cur a₁ a₂).1 hne) ⟨p₁, hp1⟩ ⟨p₂, hp2⟩
            · rw [hCnext_nmem a₁ ha1] at hp1
              have hy_nh : y ∉ S1.U_h h := fun hyU =>
                ha1 (hAh_fin.mem_toFinset.mpr ((hFinH_in a₁).mem_toFinset.mpr
                  ⟨(S1.C_in0 a₁).disc.framing p₁, mem_range_self p₁,
                    subset_closure ((hP_iff_Uh a₁ (C_cur a₁) (hP_cur a₁) h p₁).mp (hp1.symm ▸ hyU))⟩))
              rw [hCnext_out_h a₂ p₂ (fun hm => hy_nh (hp2 ▸ hCnext_in_h a₂ p₂ hm))] at hp2
              exact disjoint_left.mp ((hQ_cur a₁ a₂).1 hne) ⟨p₁, hp1⟩ ⟨p₂, hp2⟩
            · rw [hCnext_nmem a₁ ha1] at hp1; rw [hCnext_nmem a₂ ha2] at hp2
              exact disjoint_left.mp ((hQ_cur a₁ a₂).1 hne) ⟨p₁, hp1⟩ ⟨p₂, hp2⟩
          · by_cases he : h' = h
            · subst h'; exact hDone_next_h a₂
            · exact hPres_Done h' h he a₂ (C_cur a₂) (C_next a₂) (hCnext_out_h a₂) (hCnext_in_h a₂)
                ((hQ_cur a₁ a₂).2 h' fun hm => hnt ((hUnt_other h' he a₁).mpr hm))
      · push Not at hAllUnt; obtain ⟨a₀, ha₀_nt⟩ := hAllUnt
        exact ⟨C_cur, hP_cur, hQ_cur, fun b => (hQ_cur a₀ b).2 h ha₀_nt, fun _ _ _ hD => hD, fun _ _ => rfl⟩)
  refine ⟨{
    I_fin := I_fin
    hI_inj := fun a => (hIfin_P a).1
    hI_pw := fun _ _ hne => (hIfin_Q _ _).1 hne
    hI_out := fun a => (hIfin_P a).2.1
    hI_in := fun a => (hIfin_P a).2.2.1
    hI_disj_Sclean := fun a l i₁ => disjoint_left.mpr fun y hyI hyS =>
      disjoint_left.mp (S1.hCpre_disj_S a l i₁)
        (hCin0_sub_pre a ((hIfin_P a).2.2.2.2 y (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, i₁⟩, hyS⟩)))))) hyI)) hyS
    hI_disj_keep := fun a => disjoint_left.mpr fun y hyI hyK =>
      disjoint_left.mp (S1.hCpre_disj_keep a)
        (hCin0_sub_pre a ((hIfin_P a).2.2.2.2 y (Or.inl (Or.inl (Or.inl (Or.inr hyK)))) hyI)) hyK
    hI_disj_UA1 := fun a h => disjoint_left.mpr fun y hyI hyU =>
      disjoint_left.mp (S1.hCpre_disj_UA1 a h)
        (hCin0_sub_pre a ((hIfin_P a).2.2.2.2 y (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨h, Or.inl (Or.inl hyU)⟩)))) hyI)) hyU
    hI_disj_Dext := fun a h => disjoint_left.mpr fun y hyI hyD =>
      disjoint_left.mp (S1.hCpre_disj_Dext a h)
        (hCin0_sub_pre a ((hIfin_P a).2.2.2.2 y (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨h, Or.inl (Or.inr hyD)⟩)))) hyI)) hyD
    hI_disj_outCore := fun a₁ a₂ => disjoint_left.mpr fun y hyI hyO =>
      disjoint_left.mp (hCin0_disj_Zout a₁)
        ((hIfin_P a₁).2.2.2.2 y (Or.inr (mem_iUnion.mpr ⟨a₂, hyO⟩)) hyI) (mem_iUnion.mpr ⟨a₂, hyO⟩)
    hI_abv := fun h a => (hIfin_Done h a).1
    hI_fin_r3 := fun h a => (hIfin_Done h a).2.1
    hI_hits := fun h a => (hIfin_Done h a).2.2.1
    hI_tr := fun h a => (hIfin_Done h a).2.2.2
  }⟩

/-! ### Stage 3 — Final Normal Thinning & Exact Outer-Annulus Glue (`m2_04d1b_build_pushedCaps`) -/

set_option maxHeartbeats 2800000 in
/-- **Global Rich Cap Unembedding + Countable-Room Push-Down & Patch Sliding
(`m2_04d1b_build_pushedCaps`)**:
Unconditionally builds `M2RichPushedCapsData P1 S_clean HP`! -/
theorem m2_04d1b_build_pushedCaps
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (hCol : P1BStep3CollarAndLShrunk C1)
    {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁)
    (hS_for : ∀ k i₁ l, k ≠ l → Disjoint (S_clean k i₁).closedCarrier (P1.T6₁ l).baseCarrier)
    (hS_cap : ∀ k i₁ l t, Disjoint (S_clean k i₁).closedCarrier (range (P1.cap7_pos l t).disc.disc.core))
    (hS_mix46 : ∀ k i₁, ∀ x ∈ (S_clean k i₁).closedCarrier,
      P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt))
    (HP : M2RichHandlePrep P1 S_clean) :
    Nonempty (M2RichPushedCapsData P1 S_clean HP) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
  obtain ⟨S1⟩ := m2_04d1b_stage1_unembed_and_rooms hCol P1 S_clean hS_cap hS_mix46 HP
  obtain ⟨S2⟩ := m2_04d1b_stage2_countable_pushSlide hCol P1 S_clean hS_for hS_mix46 HP S1
  let A := Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
  let H := P181S3PlusHdl P1.T6₁ P1.dec₁
  let r_mid (a : A) : ℝ := (S1.r_in a + 1) / 2
  let r_inner (a : A) : ℝ := (S1.r_in a + r_mid a) / 2
  let r_buf (a : A) : ℝ := (S1.r_in a + r_inner a) / 2
  have hrin_lt_buf (a : A) : S1.r_in a < r_buf a := by dsimp [r_buf, r_inner, r_mid]; linarith [S1.hrin_lt a]
  have hrbuf_lt_inner (a : A) : r_buf a < r_inner a := by dsimp [r_buf, r_inner, r_mid]; linarith [S1.hrin_lt a]
  have hrinner_lt_mid (a : A) : r_inner a < r_mid a := by dsimp [r_inner, r_mid]; linarith [S1.hrin_lt a]
  have hrmid_lt1 (a : A) : r_mid a < 1 := by dsimp [r_mid]; linarith [S1.hrin_lt a]
  have hrinner_lo (a : A) : 1 / 2 ≤ r_inner a := by dsimp [r_inner, r_mid]; linarith [S1.hrin_lo a, S1.hrin_lt a]
  have hrinner_pos (a : A) : 0 < r_inner a := by linarith [hrinner_lo a]
  have hrinner_lt1 (a : A) : r_inner a < 1 := (hrinner_lt_mid a).trans (hrmid_lt1 a)
  let sc₂ (a : A) : ℝ := S1.sc₁ a * S1.ρ_fit a
  have hsc₂0 (a : A) : 0 < sc₂ a := mul_pos (S1.hsc₁0 a) (S1.hρf0 a)
  have hsc₂32 (a : A) : sc₂ a ≤ 1 / 32 := by dsimp [sc₂]; nlinarith [S1.hsc₁0 a, S1.hsc₁32 a, S1.hρf0 a, S1.hρf32 a]
  have hCin0_sub_pre (a : A) : range (S1.C_in0 a).disc.framing ⊆ range (S1.C_pre a).disc.framing := by
    rw [S1.hCin0_rng a]; exact ((image_subset_range _ _).trans (S1.hCB1_sub a)).trans (S1.hCB0_sub a)
  have hCB1_to_B0 (a : A) (p : StandardHandle) :
      ∃ q : StandardHandle, q.1 = p.1 ∧ (S1.C_B1 a).disc.framing p = (S1.C_B0 a).disc.framing q := by
    let q : StandardHandle := (p.1, ⟨S1.ρ_fit a • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (S1.hρf0 a).le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1, S1.hρf0 a, S1.hρf32 a])⟩)
    exact ⟨q, rfl, (S1.hCB1_fr a p).trans ((S1.C_B0 a).disc.extMap_eq q)⟩
  -- Mixed-chain `(3, 4)` bound & closed `K_in_all`:
  have hI_mix (a : A) : ∀ x ∈ range (S2.I_fin a).disc.framing,
      P1BStep3MixedChain r ε 3 4 x ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt) :=
    cdxUltra3A_rich_push_budget P1 a.1 (S1.hCpre_mix a) (by
      rintro _ ⟨p, rfl⟩
      by_cases hU : (S1.C_in0 a).disc.framing p ∈ ⋃ h : H, S1.U_h h
      · rcases mem_iUnion.mp hU with ⟨h, hpU⟩
        have hSub : S1.U_h h ⊆ H5.U h.1 := (subset_closure.trans (S1.hUh_cl_Ω h)).trans (S1.hΩ_H5U h)
        exact Or.inr (mem_iUnion₂.mpr ⟨h.1, ⟨(S1.C_in0 a).disc.framing p, hCin0_sub_pre a (mem_range_self p), hSub hpU⟩,
          hSub (S2.hI_in a h p hpU)⟩)
      · rw [S2.hI_out a p hU]; exact Or.inl (hCin0_sub_pre a (mem_range_self p)))
  have hI_lf : LocallyFinite (fun a : A => range (S2.I_fin a).disc.framing) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 3) (m_del := 4) (by omega) (by omega)
      (fun k t => range (S2.I_fin ⟨k, t⟩).disc.framing) (fun k t => hI_mix ⟨k, t⟩)
  let K_in_all : Set M := ⋃ a : A, range (S2.I_fin a).disc.framing
  have hKinall_cl : IsClosed K_in_all := hI_lf.isClosed_iUnion fun a => (isCompact_range (S2.I_fin a).disc.framing.continuous).isClosed
  let Z_core : Set M := ⋃ h : H, range (HP.F_patch' h).core
  have hZcore_cl : IsClosed Z_core :=
    ((cdxS2P2_rich_handle_rooms_lf P1).subset fun h => (HP.F_patch' h).range_core_subset.trans
      ((HP.hF'_sub_OF' h).trans ((HP.hOF'_sub h).trans (P1.hOF_sub_W h)))).isClosed_iUnion
      fun h => (isCompact_range (HP.F_patch' h).core.continuous).isClosed
  let U_c_open (h : H) : Set ℂ := HP.z_patch' h '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}
  let K_nonPatch : Set M := (⋃ l, (P1.T6₁ l).baseCarrier) \ ⋃ h : H,
    (P1.T6₁ h.1).Φ '' (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
      (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion '' U_c_open h))
  have hKnonP_cl : IsClosed K_nonPatch :=
    m2_04d1a_baseCarrier_diff_openPlane_isClosed hCol P1 U_c_open (fun h => HP.hz'_open h)
      (fun h z hz => by rcases hz with ⟨x, -, rfl⟩; exact (HP.hz'_props h x).1)
  have hImg_eq_Fcore (h : H) :
      (P1.T6₁ h.1).Φ '' (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
        (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion '' U_c_open h)) =
        (HP.F_patch' h).core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} := by
    ext y; constructor
    · rintro ⟨_, ⟨_, ⟨_, ⟨x, hxO, rfl⟩, rfl⟩, rfl⟩, rfl⟩; exact ⟨x, hxO, (HP.hz'_props h x).2⟩
    · rintro ⟨x, hxO, rfl⟩; exact ⟨_, ⟨_, ⟨HP.z_patch' h x, ⟨x, hxO, rfl⟩, rfl⟩, rfl⟩, (HP.hz'_props h x).2.symm⟩
  obtain ⟨_, _, _, hBase_cover⟩ := cdxS2P2_rich_baseRest_props P1 hCol
  -- Per-cap `ρ_fin` & exact outer-annulus glue via `cdxS2P2_glue_inner_embedded_exact`:
  have hGlue_ex : ∀ a : A, ∃ (ρ_fin : ℝ) (hρ0 : 0 < ρ_fin) (hρ32 : ρ_fin ≤ 1 / 32)
      (C_B3 : SmoothCap4D ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num)
        (mul_pos (mul_pos (hsc₂0 a) hρ0) (by norm_num : (0 : ℝ) < 1 / 32))
        (by nlinarith [hsc₂0 a, hsc₂32 a, hρ0, hρ32]))),
      Injective C_B3.disc.framing ∧
      (∀ p : StandardHandle, r_inner a ≤ ‖(p.1 : Euc2)‖ →
        C_B3.disc.framing p = (P1.cap7_pos a.1 a.2).disc.disc.extMap
          (euc2ProdToEuc4 (p.1.1, (sc₂ a * ρ_fin * (1 / 32 : ℝ)) • p.2.1))) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ r_inner a →
        C_B3.disc.framing p = (S2.I_fin a).disc.extMap
          (euc2ProdToEuc4 ((r_inner a)⁻¹ • p.1.1, (ρ_fin * (1 / 32 : ℝ)) • p.2.1))) ∧
      range C_B3.disc.framing ⊆ range (S2.I_fin a).disc.framing ∪
        ((S1.C_B1 a).disc.framing '' {p : StandardHandle | r_inner a ≤ ‖(p.1 : Euc2)‖}) ∧
      Disjoint (C_B3.disc.framing '' {p : StandardHandle | r_mid a ≤ ‖(p.1 : Euc2)‖}) K_in_all ∧
      Disjoint (C_B3.disc.framing '' {p : StandardHandle | r_inner a ≤ ‖(p.1 : Euc2)‖}) Z_core ∧
      Disjoint (C_B3.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ < r_inner a}) K_nonPatch := fun a => by
    -- 1. `δ₁` off `K_in_all`:
    let K₁ : Set Euc4 := (fun u : ClosedD2 => euc2ProdToEuc4 (u.1, 0)) '' {u : ClosedD2 | r_mid a ≤ ‖(u : Euc2)‖}
    have hK1_cpt : IsCompact K₁ :=
      (isClosed_le continuous_const continuous_subtype_val.norm).isCompact.image
        (contDiff_euc2ProdToEuc4.continuous.comp (continuous_subtype_val.prodMk continuous_const))
    obtain ⟨δ₁, hδ10, hδ1_sub⟩ :=
      hK1_cpt.exists_thickening_subset_open
        (hKinall_cl.isOpen_compl.preimage (S1.C_B1 a).disc.contMDiff_extMap.continuous) (by
          rintro _ ⟨u, hu, rfl⟩ hmem
          have hcore : (S1.C_B1 a).disc.extMap (euc2ProdToEuc4 (u.1, 0)) = (S1.C_B0 a).disc.core u := by
            rw [← S1.hCB1_core a u]; exact (S1.C_B1 a).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
          change (S1.C_B1 a).disc.extMap (euc2ProdToEuc4 (u.1, 0)) ∈ K_in_all at hmem
          rw [hcore] at hmem; rcases mem_iUnion.mp hmem with ⟨a', ha'⟩
          exact disjoint_left.mp (S2.hI_disj_outCore a' a) ha' ⟨u, hu, rfl⟩)
    -- 2. `δ₂` off `Z_core`:
    let K₂ : Set Euc4 := (fun u : ClosedD2 => euc2ProdToEuc4 (u.1, 0)) '' {u : ClosedD2 | r_inner a ≤ ‖(u : Euc2)‖}
    have hK2_cpt : IsCompact K₂ :=
      (isClosed_le continuous_const continuous_subtype_val.norm).isCompact.image
        (contDiff_euc2ProdToEuc4.continuous.comp (continuous_subtype_val.prodMk continuous_const))
    obtain ⟨δ₂, hδ20, hδ2_sub⟩ :=
      hK2_cpt.exists_thickening_subset_open
        (hZcore_cl.isOpen_compl.preimage (S1.C_B1 a).disc.contMDiff_extMap.continuous) (by
          rintro _ ⟨u, hu, rfl⟩ hmem
          have hcore : (S1.C_B1 a).disc.extMap (euc2ProdToEuc4 (u.1, 0)) = (S1.C_B0 a).disc.core u := by
            rw [← S1.hCB1_core a u]; exact (S1.C_B1 a).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
          change (S1.C_B1 a).disc.extMap (euc2ProdToEuc4 (u.1, 0)) ∈ Z_core at hmem
          rw [hcore] at hmem; rcases mem_iUnion.mp hmem with ⟨h, ⟨x, hxEq⟩⟩
          have hxR3 : (HP.F_patch' h).core x ∈ (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image := by
            rw [(HP.hz'_props h x).2]; have hz := (HP.hz'_props h x).1
            exact mem_image_of_mem _ (mem_image_of_mem _
              ((((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion_mem_surface_iff
                (fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ hz.2))).mpr
                (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)))
          have hR3_base : (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image ⊆ (P1.T6₁ h.1).baseCarrier := by
            rintro _ ⟨z, hz, rfl⟩; exact Or.inl ⟨z, Or.inl (m2_04d1a_h2_sub_tower P1 h (m2_04d1a_r3_sub_h2 P1 h hz)), rfl⟩
          have hxBase : (S1.C_B0 a).disc.core u ∈ (P1.T6₁ h.1).baseCarrier := hxEq ▸ hR3_base hxR3
          by_cases hu1 : ‖(u : Euc2)‖ < 1
          · exact S1.hCB0_openBase a (u, ⟨0, mem_closedBall_self zero_le_one⟩)
              (((hrin_lt_buf a).trans (hrbuf_lt_inner a)).le.trans hu) hu1 (mem_iUnion.mpr ⟨h.1, hxBase⟩)
          · have hu_eq1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
            have hce : (S1.C_B0 a).disc.core u = (P1.cap7_pos a.1 a.2).disc.disc.core u := by
              change (S1.C_B0 a).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
              rw [S1.hCB0_ann a (u, ⟨0, mem_closedBall_self zero_le_one⟩) (((hrin_lt_buf a).trans (hrbuf_lt_inner a)).le.trans hu)]
              simp only [smul_zero]; exact (P1.cap7_pos a.1 a.2).disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
            have hterm : (S1.C_B0 a).disc.core u ∈ (P1.T6₁ a.1).Φ '' ((P1.T6₁ a.1).tower.terminalBoundary a.2.1).support := by
              rw [hce, ← p1bStep3_outletDisk_core_bdy_eq (P1.cap7_pos a.1 a.2)]; exact ⟨u, hu_eq1, rfl⟩
            by_cases hak : a.1 = h.1
            · rcases a with ⟨k, t⟩; dsimp only at hak; subst k
              rcases hterm with ⟨z₁, hz₁, hEq1⟩; rcases (hxEq ▸ hxR3) with ⟨z₂, hz₂, hEq2⟩
              exact disjoint_left.mp (m2_04d1b_terminalBoundary_disj_r3_surface (P1.dec₁ h.1) (P1.T6₁ h.1).admissible t.1 h.2.1 h.2.2.1)
                hz₁ ((P1.T6₁ h.1).injective ((P1.T6₁ h.1).base_sub (Or.inl ((P1.T6₁ h.1).tower.outlet_subset t.1 hz₁)))
                  ((P1.T6₁ h.1).base_sub (Or.inl (m2_04d1a_h2_sub_tower P1 h (m2_04d1a_r3_sub_h2 P1 h hz₂))))
                  (hEq1.trans hEq2.symm) ▸ hz₂)
            · exact disjoint_left.mp (p1bStep3_t6_baseCarrier_pairwise_disjoint P1.T6₁ hak)
                (by rcases hterm with ⟨z, hz, hzEq⟩; exact Or.inl ⟨z, Or.inl ((P1.T6₁ a.1).tower.outlet_subset a.2.1 hz), hzEq⟩)
                hxBase)
    -- 3. `δ₃` off `K_nonPatch`:
    let K₃ : Set Euc4 := (fun u : ClosedD2 => euc2ProdToEuc4 (u.1, 0)) '' univ
    have hK3_cpt : IsCompact K₃ :=
      isCompact_univ.image (contDiff_euc2ProdToEuc4.continuous.comp (continuous_subtype_val.prodMk continuous_const))
    obtain ⟨δ₃, hδ30, hδ3_sub⟩ :=
      hK3_cpt.exists_thickening_subset_open
        (hKnonP_cl.isOpen_compl.preimage (S2.I_fin a).disc.contMDiff_extMap.continuous) (by
          rintro _ ⟨u, -, rfl⟩ ⟨hyB, hynP⟩
          have hcore : (S2.I_fin a).disc.extMap (euc2ProdToEuc4 (u.1, 0)) = (S2.I_fin a).disc.core u :=
            (S2.I_fin a).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
          change (S2.I_fin a).disc.extMap (euc2ProdToEuc4 (u.1, 0)) ∈ _ at hyB
          change (S2.I_fin a).disc.extMap (euc2ProdToEuc4 (u.1, 0)) ∉ _ at hynP
          rw [hcore] at hyB hynP; rcases mem_iUnion.mp hyB with ⟨l, hyl⟩
          rcases hBase_cover l hyl with hyKeep | hyPlus
          · exact disjoint_left.mp (S2.hI_disj_keep a) ((S2.I_fin a).disc.range_core_subset (mem_range_self u)) hyKeep
          · rcases mem_iUnion.mp hyPlus with ⟨h, z, hz, hzEq⟩
            rw [(P1.dec₁ h.1).eq₃ h.2.1 h.2.2.1, p1bStep2_towerAboveRoot_support_eq] at hz
            rcases hz with hzR3 | hzAbv
            · obtain ⟨w, hwO, hwEq⟩ := S2.hI_hits h a u ⟨z, hzR3, hzEq⟩
              let wC : ClosedD2 := ⟨w, ball_subset_closedBall hwO⟩
              exact hynP (mem_iUnion.mpr ⟨h, by
                rw [hImg_eq_Fcore h]; exact ⟨wC, hwO, (discCoreMap4D_eq_core (HP.F_patch' h) wC).symm.trans hwEq⟩⟩)
            · exact disjoint_left.mp (S2.hI_abv h a) (mem_range_self u)
                ⟨z, (P1.dec₁ h.1).eq₃ h.2.1 h.2.2.1 ▸ hzAbv, hzEq⟩)
    let ρ_fin : ℝ := min (1 / 32) (min (δ₁ / 2) (min (δ₂ / 2) (δ₃ / 2)))
    have hρ0 : 0 < ρ_fin := lt_min (by norm_num) (lt_min (half_pos hδ10) (lt_min (half_pos hδ20) (half_pos hδ30)))
    have hρ32 : ρ_fin ≤ 1 / 32 := min_le_left _ _
    have hρ_le1 : ρ_fin ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hρ_le2 : ρ_fin ≤ δ₂ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hρ_le3 : ρ_fin ≤ δ₃ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨C_B2, hCB2_ext, hCB2_fr, _, _, hCB2_inj⟩ :=
      m2_04d1b_subCap_zero_recast (hsc₂0 a) (hsc₂32 a) hρ0 hρ32 (S1.C_B1 a)
    let I_2 := (S2.I_fin a).subCap (α := 0) (by norm_num) hρ0 hρ32
    have hI2_ext (z : Euc4) : I_2.disc.extMap z =
        (S2.I_fin a).disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ_fin • (euc4ToEuc2Prod z).2)) :=
      m2_04d1b_subCap_zero_extMap (S2.I_fin a) hρ0 hρ32 z
    have hI2_to_Ifin (p : StandardHandle) :
        ∃ q : StandardHandle, q.1 = p.1 ∧ q.2.1 = ρ_fin • p.2.1 ∧ I_2.disc.framing p = (S2.I_fin a).disc.framing q := by
      let q : StandardHandle := (p.1, ⟨ρ_fin • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hρ0.le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1, hρ0, hρ32])⟩)
      exact ⟨q, rfl, rfl, by rw [← I_2.disc.extMap_eq, hI2_ext, ← (S2.I_fin a).disc.extMap_eq]; simp [handleToEuc4, q]⟩
    have hI2_inj : Injective I_2.disc.framing := fun p₁ p₂ hEq => by
      obtain ⟨q₁, h1a, h1b, h1⟩ := hI2_to_Ifin p₁; obtain ⟨q₂, h2a, h2b, h2⟩ := hI2_to_Ifin p₂
      have hq := S2.hI_inj a (h1.symm.trans (hEq.trans h2))
      exact Prod.ext (h1a.symm.trans ((congrArg Prod.fst hq).trans h2a))
        (Subtype.ext (smul_right_injective Euc2 hρ0.ne' (h1b.symm.trans ((congrArg (fun r : StandardHandle => r.2.1) hq).trans h2b))))
    have hI2_sub : range I_2.disc.framing ⊆ range (S2.I_fin a).disc.framing := by
      rintro _ ⟨p, rfl⟩; obtain ⟨q, -, -, hq⟩ := hI2_to_Ifin p; exact ⟨q, hq.symm⟩
    let s_a : ℝ := r_buf a / r_inner a
    have hsa0 : 0 < s_a := div_pos (by linarith [S1.hrin_lo a, hrin_lt_buf a]) (hrinner_pos a)
    have hsa1 : s_a < 1 := (div_lt_one (hrinner_pos a)).mpr (hrbuf_lt_inner a)
    have hAnn : ∀ p : StandardHandle, s_a ≤ ‖(p.1 : Euc2)‖ →
        I_2.disc.framing p = C_B2.disc.extMap (euc2ProdToEuc4 (r_inner a • p.1.1, p.2.1)) := by
      intro p hp
      obtain ⟨q, hq1, hq2, hqEq⟩ := hI2_to_Ifin p
      let u' : ClosedD2 := ⟨r_inner a • q.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (hrinner_pos a).le]; nlinarith [mem_closedBall_zero_iff.mp q.1.2, norm_nonneg q.1.1, hrinner_pos a, hrinner_lt1 a])⟩
      have hq_fr1 : (S1.C_in0 a).disc.framing q = (S1.C_B1 a).disc.framing (u', q.2) := by
        rw [S1.hCin0_fr a, ← (S1.C_B1 a).disc.extMap_eq]; congr 1; simp [affDisc4D, handleToEuc4, u', r_inner, r_mid]
      obtain ⟨qb, hqb1, hqbEq⟩ := hCB1_to_B0 a (u', q.2)
      have hq_buf : (S1.C_in0 a).disc.framing q ∈
          (S1.C_B0 a).disc.framing '' {p : StandardHandle | S1.r_in a ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ ≤ r_mid a} := by
        refine ⟨qb, ⟨?_, ?_⟩, (hq_fr1.trans hqbEq).symm⟩
        · rw [hqb1]; change S1.r_in a ≤ ‖r_inner a • q.1.1‖
          rw [norm_smul, Real.norm_of_nonneg (hrinner_pos a).le, hq1]
          have h1 : r_buf a ≤ r_inner a * ‖p.1.1‖ := ((div_le_iff₀ (hrinner_pos a)).mp hp).trans_eq (mul_comm _ _)
          linarith [hrin_lt_buf a]
        · rw [hqb1]; change ‖r_inner a • q.1.1‖ ≤ r_mid a
          rw [norm_smul, Real.norm_of_nonneg (hrinner_pos a).le]; nlinarith [mem_closedBall_zero_iff.mp q.1.2, norm_nonneg q.1.1, hrinner_pos a, hrinner_lt_mid a]
      have hq_nU : (S1.C_in0 a).disc.framing q ∉ ⋃ h : H, S1.U_h h := fun hm => by
        rcases mem_iUnion.mp hm with ⟨h, hh⟩
        exact disjoint_left.mp (S1.hΩ_disj_buf h a) (S1.hUh_cl_Ω h (subset_closure hh)) hq_buf
      rw [hqEq, S2.hI_out a q hq_nU, S1.hCin0_fr a q, hCB2_ext]
      simp [affDisc4D, handleToEuc4, hq1, hq2, r_inner, r_mid]
    have hSep : Disjoint (I_2.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (C_B2.disc.framing '' {q : StandardHandle | r_inner a ≤ ‖(q.1 : Euc2)‖}) := by
      rw [disjoint_left]; rintro _ ⟨p, hpO, rfl⟩ ⟨q, hq_ge, hEq⟩
      by_cases hmid : r_mid a ≤ ‖(q.1 : Euc2)‖
      · have hnotK : C_B2.disc.framing q ∉ K_in_all := by
          rw [hCB2_fr q]
          refine hδ1_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (q.1.1, 0), ⟨q.1, hmid, rfl⟩, ?_⟩)
          rw [dist_eq_norm]
          have hle := norm_euc2ProdToEuc4_sub_le q.1.1 (ρ_fin • q.2.1) q.1.1 0
          rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρ0.le] at hle
          nlinarith [mem_closedBall_zero_iff.mp q.2.2, norm_nonneg q.2.1]
        exact hnotK (hEq.symm ▸ mem_iUnion.mpr ⟨a, hI2_sub (mem_range_self p)⟩)
      · push Not at hmid
        have hq_ge' : r_inner a ≤ ‖(q.1 : Euc2)‖ := hq_ge
        let q_b1 : StandardHandle := (q.1, ⟨ρ_fin • q.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg hρ0.le]; nlinarith [mem_closedBall_zero_iff.mp q.2.2, norm_nonneg q.2.1, hρ0, hρ32])⟩)
        have hqb1_Eq : C_B2.disc.framing q = (S1.C_B1 a).disc.framing q_b1 :=
          (hCB2_fr q).trans ((S1.C_B1 a).disc.extMap_eq q_b1)
        obtain ⟨q_b0, hqb0_1, hqb0_Eq⟩ := hCB1_to_B0 a q_b1
        have hq_buf : C_B2.disc.framing q ∈
            (S1.C_B0 a).disc.framing '' {r : StandardHandle | S1.r_in a ≤ ‖(r.1 : Euc2)‖ ∧ ‖(r.1 : Euc2)‖ ≤ r_mid a} :=
          ⟨q_b0, ⟨by rw [hqb0_1]; dsimp [q_b1]; linarith [hrin_lt_buf a, hrbuf_lt_inner a],
            by rw [hqb0_1]; exact hmid.le⟩, (hqb1_Eq.trans hqb0_Eq).symm⟩
        obtain ⟨p', hp'1, _, hp'Eq⟩ := hI2_to_Ifin p
        have hp'_nU : (S1.C_in0 a).disc.framing p' ∉ ⋃ h : H, S1.U_h h := fun hm => by
          rcases mem_iUnion.mp hm with ⟨h, hh⟩
          have h1 := S2.hI_in a h p' hh; rw [← hp'Eq, hEq.symm] at h1
          exact disjoint_left.mp (S1.hΩ_disj_buf h a) (S1.hUh_cl_Ω h (subset_closure h1)) hq_buf
        let u' : ClosedD2 := ⟨r_inner a • p'.1.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (hrinner_pos a).le]; nlinarith [mem_closedBall_zero_iff.mp p'.1.2, norm_nonneg p'.1.1, hrinner_pos a, hrinner_lt1 a])⟩
        have hEq_b1 : (S1.C_B1 a).disc.framing (u', p'.2) = (S1.C_B1 a).disc.framing q_b1 := by
          rw [← hqb1_Eq, hEq, hp'Eq, S2.hI_out a p' hp'_nU, S1.hCin0_fr a p', ← (S1.C_B1 a).disc.extMap_eq]
          congr 1; simp [affDisc4D, handleToEuc4, u', r_inner, r_mid]
        have hu_eq : u' = q.1 := congrArg Prod.fst (S1.hCB1_inj a hEq_b1)
        have hlt : ‖(q.1 : Euc2)‖ < r_inner a := by
          rw [← hu_eq]; change ‖r_inner a • p'.1.1‖ < r_inner a
          rw [norm_smul, Real.norm_of_nonneg (hrinner_pos a).le, hp'1]
          nlinarith [mem_ball_zero_iff.mp hpO, hrinner_pos a]
        linarith
    obtain ⟨G_raw, hGraw_inj, hGraw_out, hGraw_in, hGraw_sub⟩ :=
      cdxS2P2_glue_inner_embedded_exact C_B2 I_2 (hCB2_inj (S1.hCB1_inj a)) hI2_inj
        (hrinner_pos a) (hrinner_lt1 a) hsa0 hsa1 hAnn hSep
    have hEqB3 := step1_subDisc_zero_comp (P1.cap7_pos a.1 a.2).b
      (mul_pos (hsc₂0 a) hρ0) (by nlinarith [hsc₂0 a, hsc₂32 a, hρ0, hρ32]) (by norm_num : (0 : ℝ) < 1 / 32) le_rfl
    let C_B3 : SmoothCap4D ((P1.cap7_pos a.1 a.2).b.subDisc (α := 0) (by norm_num)
        (mul_pos (mul_pos (hsc₂0 a) hρ0) (by norm_num : (0 : ℝ) < 1 / 32)) (by nlinarith [hsc₂0 a, hsc₂32 a, hρ0, hρ32])) :=
      hEqB3 ▸ G_raw
    have hCB3_fr (p : StandardHandle) : C_B3.disc.framing p = G_raw.disc.framing p :=
      m2_04d1b_cast_cap_framing hEqB3 G_raw p
    refine ⟨ρ_fin, hρ0, hρ32, C_B3,
      fun p₁ p₂ hEq => hGraw_inj (by rwa [← hCB3_fr, ← hCB3_fr]), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [hCB3_fr p, hGraw_out p hp, hCB2_ext, euc4ToEuc2Prod_euc2ProdToEuc4]
      let q : StandardHandle := (p.1, ⟨(ρ_fin * (1 / 32 : ℝ)) • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]; nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1, hρ0, hρ32])⟩)
      have h1 : (S1.C_B1 a).disc.extMap (euc2ProdToEuc4 (p.1.1, ρ_fin • ((1 / 32 : ℝ) • p.2.1))) =
          (S1.C_B1 a).disc.framing q := by
        rw [← (S1.C_B1 a).disc.extMap_eq]; congr 1; simp [handleToEuc4, q, smul_smul]
      rw [h1, S1.hCB1_ann a q (((hrin_lt_buf a).trans (hrbuf_lt_inner a)).le.trans hp)]
      congr 1; apply congrArg euc2ProdToEuc4
      refine Prod.ext rfl ?_; dsimp [q, sc₂]; rw [smul_smul]; congr 1; ring
    · intro p hp
      rw [hCB3_fr p, hGraw_in p hp, hI2_ext, euc4ToEuc2Prod_euc2ProdToEuc4]
      congr 1; apply congrArg euc2ProdToEuc4; exact Prod.ext rfl (smul_smul ρ_fin (1 / 32 : ℝ) p.2.1)
    · have hCB3_rng : range C_B3.disc.framing = range G_raw.disc.framing := by ext x; simp [hCB3_fr]
      rw [hCB3_rng]
      refine hGraw_sub.trans (union_subset_union hI2_sub ?_)
      rintro _ ⟨p, hp, rfl⟩
      let q : StandardHandle := (p.1, ⟨ρ_fin • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hρ0.le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1, hρ0, hρ32])⟩)
      exact ⟨q, hp, ((S1.C_B1 a).disc.extMap_eq q).symm.trans (hCB2_fr p).symm⟩
    · rw [disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hmem
      rw [hCB3_fr p, hGraw_out p ((hrinner_lt_mid a).le.trans hp), hCB2_ext, euc4ToEuc2Prod_euc2ProdToEuc4] at hmem
      refine hδ1_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0), ⟨p.1, hp, rfl⟩, ?_⟩) hmem
      rw [dist_eq_norm]; dsimp only; rw [smul_smul]
      have hle := norm_euc2ProdToEuc4_sub_le p.1.1 ((ρ_fin * (1 / 32 : ℝ)) • p.2.1) p.1.1 0
      rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg (by positivity)] at hle
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1, hρ0, hρ_le1]
    · rw [disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hmem
      rw [hCB3_fr p, hGraw_out p hp, hCB2_ext, euc4ToEuc2Prod_euc2ProdToEuc4] at hmem
      refine hδ2_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0), ⟨p.1, hp, rfl⟩, ?_⟩) hmem
      rw [dist_eq_norm]; dsimp only; rw [smul_smul]
      have hle := norm_euc2ProdToEuc4_sub_le p.1.1 ((ρ_fin * (1 / 32 : ℝ)) • p.2.1) p.1.1 0
      rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg (by positivity)] at hle
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1, hρ0, hρ_le2]
    · rw [disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hmem
      rw [hCB3_fr p, hGraw_in p hp.le, hI2_ext, euc4ToEuc2Prod_euc2ProdToEuc4] at hmem
      let u' : ClosedD2 := ⟨(r_inner a)⁻¹ • p.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hrinner_pos a).le),
          inv_mul_le_iff₀ (hrinner_pos a), mul_one]; exact hp.le)⟩
      refine hδ3_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u'.1, 0), ⟨u', trivial, rfl⟩, ?_⟩) hmem
      rw [dist_eq_norm]; dsimp only; rw [smul_smul]
      change ‖euc2ProdToEuc4 (u'.1, (ρ_fin * (1 / 32 : ℝ)) • p.2.1) - euc2ProdToEuc4 (u'.1, 0)‖ < δ₃
      have hle := norm_euc2ProdToEuc4_sub_le u'.1 ((ρ_fin * (1 / 32 : ℝ)) • p.2.1) u'.1 0
      rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg (by positivity)] at hle
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1, hρ0, hρ_le3]
  choose ρ_fin hρfin0 hρfin32 C_B3 hCB3_inj hCB3_out hCB3_in hCB3_sub hCB3_mid_nKin hCB3_col_core hCB3_in_nNonP using hGlue_ex
  let η (a : A) : ℝ := sc₂ a * ρ_fin a * (1 / 32 : ℝ)
  have hη0 (a : A) : 0 < η a := mul_pos (mul_pos (hsc₂0 a) (hρfin0 a)) (by norm_num)
  have hη32 (a : A) : η a ≤ 1 / 32 := by dsimp [η]; nlinarith [hsc₂0 a, hsc₂32 a, hρfin0 a, hρfin32 a]
  have hCB3_sub_IorPre (a : A) : range (C_B3 a).disc.framing ⊆ range (S2.I_fin a).disc.framing ∪ range (S1.C_pre a).disc.framing :=
    (hCB3_sub a).trans (union_subset_union_right _ (((image_subset_range _ _).trans (S1.hCB1_sub a)).trans (S1.hCB0_sub a)))
  have hCB3_mix4 (a : A) : ∀ x ∈ range (C_B3 a).disc.framing,
      P1BStep3MixedChain r ε 3 4 x ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt) := fun x hx => by
    rcases hCB3_sub_IorPre a hx with hxI | hxP
    · exact hI_mix a x hxI
    · exact p1bStep3_mixedChain_mono le_rfl (by omega) (S1.hCpre_mix a x hxP)
  have hCB3_lf : LocallyFinite (fun a : A => range (C_B3 a).disc.framing) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 3) (m_del := 4) (by omega) (by omega)
      (fun k t => range (C_B3 ⟨k, t⟩).disc.framing) (fun k t => hCB3_mix4 ⟨k, t⟩)
  have hCB3_in_mem_I (b : A) (p : StandardHandle) (hp : ‖(p.1 : Euc2)‖ ≤ r_inner b) :
      (C_B3 b).disc.framing p ∈ range (S2.I_fin b).disc.framing := by
    rw [hCB3_in b p hp]
    let q : StandardHandle := (⟨(r_inner b)⁻¹ • p.1.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hrinner_pos b).le), inv_mul_le_iff₀ (hrinner_pos b), mul_one]; exact hp)⟩,
      ⟨(ρ_fin b * (1 / 32 : ℝ)) • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (mul_pos (hρfin0 b) (by norm_num)).le]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1, hρfin0 b, hρfin32 b])⟩)
    exact ⟨q, ((S2.I_fin b).disc.extMap_eq q).symm⟩
  have hCB3_out_to_B0 (b : A) (p : StandardHandle) (hp : r_inner b ≤ ‖(p.1 : Euc2)‖) :
      ∃ r : StandardHandle, r.1 = p.1 ∧ (C_B3 b).disc.framing p = (S1.C_B0 b).disc.framing r := by
    let r : StandardHandle := (p.1, ⟨(S1.ρ_fit b * ρ_fin b * (1 / 32 : ℝ)) • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (mul_pos (mul_pos (S1.hρf0 b) (hρfin0 b)) (by norm_num)).le]
      have hmul1 : S1.ρ_fit b * ρ_fin b ≤ 1 := by nlinarith [S1.hρf0 b, S1.hρf32 b, hρfin0 b, hρfin32 b]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1, hmul1])⟩)
    refine ⟨r, rfl, ?_⟩
    rw [hCB3_out b p hp, S1.hCB0_ann b r (((hrin_lt_buf b).trans (hrbuf_lt_inner b)).le.trans hp)]
    congr 1; apply congrArg euc2ProdToEuc4
    refine Prod.ext rfl ?_; dsimp [r, sc₂]; rw [smul_smul]; congr 1; ring
  have hCB3_pw : Pairwise fun a₁ a₂ : A =>
      Disjoint (range (C_B3 a₁).disc.framing) (range (C_B3 a₂).disc.framing) := by
    intro a₁ a₂ hne
    have hdisj_I_out : ∀ b₁ b₂ : A, b₁ ≠ b₂ →
        Disjoint (range (S2.I_fin b₁).disc.framing) ((C_B3 b₂).disc.framing '' {p : StandardHandle | r_inner b₂ ≤ ‖(p.1 : Euc2)‖}) := by
      intro b₁ b₂ hne'
      rw [disjoint_left]; rintro z ⟨q₁, hq1⟩ ⟨q₂, hq2_ge, hq2⟩
      by_cases hmid : r_mid b₂ ≤ ‖(q₂.1 : Euc2)‖
      · exact disjoint_left.mp (hCB3_mid_nKin b₂) ⟨q₂, hmid, hq2⟩ (mem_iUnion.mpr ⟨b₁, q₁, hq1⟩)
      · push Not at hmid
        have hq2_ge' : r_inner b₂ ≤ ‖(q₂.1 : Euc2)‖ := hq2_ge
        obtain ⟨r, hr1, hrEq⟩ := hCB3_out_to_B0 b₂ q₂ hq2_ge'
        have hq2_buf : z ∈ (S1.C_B0 b₂).disc.framing ''
            {p : StandardHandle | S1.r_in b₂ ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ ≤ r_mid b₂} :=
          ⟨r, ⟨by rw [hr1]; linarith [hrin_lt_buf b₂, hrbuf_lt_inner b₂], by rw [hr1]; exact hmid.le⟩, hrEq.symm.trans hq2⟩
        have hq1_nU : (S1.C_in0 b₁).disc.framing q₁ ∉ ⋃ h : H, S1.U_h h := fun hm => by
          rcases mem_iUnion.mp hm with ⟨h, hh⟩
          exact disjoint_left.mp (S1.hΩ_disj_buf h b₂) (S1.hUh_cl_Ω h (subset_closure (hq1 ▸ S2.hI_in b₁ h q₁ hh))) hq2_buf
        exact disjoint_left.mp (S1.hCpre_pw hne')
          (by rw [← hq1, S2.hI_out b₁ q₁ hq1_nU]; exact hCin0_sub_pre b₁ (mem_range_self q₁))
          (S1.hCB0_sub b₂ ⟨r, hrEq.symm.trans hq2⟩)
    rw [disjoint_left]; rintro y ⟨p₁, rfl⟩ ⟨p₂, hp2⟩
    by_cases h1 : ‖(p₁.1 : Euc2)‖ < r_inner a₁ <;> by_cases h2 : ‖(p₂.1 : Euc2)‖ < r_inner a₂
    · exact disjoint_left.mp (S2.hI_pw hne) (hCB3_in_mem_I a₁ p₁ h1.le) (hp2 ▸ hCB3_in_mem_I a₂ p₂ h2.le)
    · push Not at h2; exact disjoint_left.mp (hdisj_I_out a₁ a₂ hne) (hCB3_in_mem_I a₁ p₁ h1.le) ⟨p₂, h2, hp2⟩
    · push Not at h1; exact disjoint_left.mp (hdisj_I_out a₂ a₁ (Ne.symm hne)) (hp2 ▸ hCB3_in_mem_I a₂ p₂ h2.le) ⟨p₁, h1, rfl⟩
    · push Not at h1 h2
      obtain ⟨r₁, -, hr1⟩ := hCB3_out_to_B0 a₁ p₁ h1; obtain ⟨r₂, -, hr2⟩ := hCB3_out_to_B0 a₂ p₂ h2
      exact disjoint_left.mp (S1.hCpre_pw hne) (S1.hCB0_sub a₁ ⟨r₁, hr1.symm⟩) (hp2 ▸ S1.hCB0_sub a₂ ⟨r₂, hr2.symm⟩)
  have hCB3_core_to_I (a : A) (x : ClosedD2) (hx : ‖(x : Euc2)‖ ≤ r_inner a) :
      (C_B3 a).disc.core x = (S2.I_fin a).disc.core ⟨(r_inner a)⁻¹ • x.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hrinner_pos a).le),
          inv_mul_le_iff₀ (hrinner_pos a), mul_one]; exact hx)⟩ := by
    change (C_B3 a).disc.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [hCB3_in a (x, ⟨0, mem_closedBall_self zero_le_one⟩) hx, smul_zero]
    exact (S2.I_fin a).disc.extMap_eq (⟨(r_inner a)⁻¹ • x.1, _⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  refine ⟨{
    η := η, hη0 := hη0, hη32 := hη32, C_B3 := C_B3, r_in := r_inner, hrin_lo := hrinner_lo, hrin_lt := hrinner_lt1
    hCB_outer := hCB3_out, hCB_inj := hCB3_inj, hCB_pw := hCB3_pw, hCB_lf := hCB3_lf
    hCB_col_disj_core := fun a h => (hCB3_col_core a).mono_right (subset_iUnion (fun h' => range (HP.F_patch' h').core) h)
    hCB_disj_Sclean := fun a l i₁ => ((S2.hI_disj_Sclean a l i₁).union_left (S1.hCpre_disj_S a l i₁)).mono_left (hCB3_sub_IorPre a)
    hCB_disj_UA1 := fun a h =>
      (((S2.hI_disj_UA1 a h).union_left (S1.hCpre_disj_UA1 a h)).mono (hCB3_sub_IorPre a) subset_closure)
    hCB_disj_Dext := fun a h => ((S2.hI_disj_Dext a h).union_left (S1.hCpre_disj_Dext a h)).mono_left (hCB3_sub_IorPre a)
    hCB_bdy_for := fun a l hne => by
      have hsub1 := m2_04d1b_subDisc_zero_range_subset (P1.cap7_pos a.1 a.2).b
        (mul_pos (hsc₂0 a) (hρfin0 a)) (by nlinarith [hsc₂0 a, hsc₂32 a, hρfin0 a, hρfin32 a]) (by norm_num : (0 : ℝ) < 1 / 32) le_rfl
      have hsub2 := m2_04d1b_subDisc_zero_range_subset (P1.cap7_pos a.1 a.2).b
        (hsc₂0 a) (hsc₂32 a) (hρfin0 a) (hρfin32 a)
      exact (S1.hB1_bdy_for a l hne).mono_left (hsub1.trans hsub2)
    hCB_hits_open := fun a h x hx => by
      have hx_lt : ‖(x : Euc2)‖ < r_inner a := by
        by_contra hge; push Not at hge
        exact disjoint_left.mp (hCB3_col_core a) ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩
          (mem_iUnion.mpr ⟨h, hx⟩)
      let x' : ClosedD2 := ⟨(r_inner a)⁻¹ • x.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hrinner_pos a).le),
          inv_mul_le_iff₀ (hrinner_pos a), mul_one]; exact hx_lt.le)⟩
      have hcore_eq : (C_B3 a).disc.core x = (S2.I_fin a).disc.core x' := hCB3_core_to_I a x hx_lt.le
      rw [hcore_eq] at hx ⊢
      have hxR3 : (S2.I_fin a).disc.core x' ∈ (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image := by
        rcases hx with ⟨y, hyEq⟩; rw [← hyEq, (HP.hz'_props h y).2]; have hz := (HP.hz'_props h y).1
        exact mem_image_of_mem _ (mem_image_of_mem _
          ((((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion_mem_surface_iff
            (fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ hz.2))).mpr
            (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)))
      exact S2.hI_hits h a x' hxR3
    hCB_tr := fun a h x u hu hEq => by
      let uC : ClosedD2 := ⟨u, ball_subset_closedBall hu⟩
      have hxF : (C_B3 a).disc.core x ∈ range (HP.F_patch' h).core :=
        ⟨uC, (discCoreMap4D_eq_core (HP.F_patch' h) uC).symm.trans (hEq.symm.trans (discCoreMap4D_eq_core (C_B3 a).disc x))⟩
      have hx_lt : ‖(x : Euc2)‖ < r_inner a := by
        by_contra hge; push Not at hge
        exact disjoint_left.mp (hCB3_col_core a) ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩
          (mem_iUnion.mpr ⟨h, hxF⟩)
      have hev : (fun w => discCoreMap4D (S2.I_fin a).disc ((r_inner a)⁻¹ • w)) =ᶠ[𝓝 x.1] discCoreMap4D (C_B3 a).disc := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx_lt)] with w hw
        let wC : ClosedD2 := ⟨w, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hw).le.trans (hrinner_lt1 a).le)⟩
        show discCoreMap4D (S2.I_fin a).disc ((r_inner a)⁻¹ • w) = discCoreMap4D (C_B3 a).disc wC.1
        rw [discCoreMap4D_eq_core (C_B3 a).disc wC, hCB3_core_to_I a wC (mem_ball_zero_iff.mp hw).le, ← discCoreMap4D_eq_core]
      let x' : ClosedD2 := ⟨(r_inner a)⁻¹ • x.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hrinner_pos a).le),
          inv_mul_le_iff₀ (hrinner_pos a), mul_one]; exact hx_lt.le)⟩
      have hI_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (S2.I_fin a).disc) :=
        (S2.I_fin a).disc.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
      exact m2_04d1b_transverse_congr_first_nhds hev
        (m2_04d1b_transverse_first_scale (inv_ne_zero (hrinner_pos a).ne') hI_cd (S2.hI_tr h a x' u hu)) hEq
    hCB_finHits := fun h => by
      have hFinA : {a : A | (range (C_B3 a).disc.framing ∩ HP.O_F' h).Nonempty}.Finite :=
        (step1_locallyFinite_finite_hits hCB3_lf (HP.hOF'_cpt h)).subset fun _ hh =>
          hh.mono (inter_subset_inter_right _ subset_closure)
      have hPerA (a : A) : {x : ClosedD2 | (C_B3 a).disc.core x ∈ range (HP.F_patch' h).core}.Finite := by
        let g : ClosedD2 → ClosedD2 := fun y => ⟨r_inner a • y.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (hrinner_pos a).le]; nlinarith [mem_closedBall_zero_iff.mp y.2, norm_nonneg y.1, hrinner_pos a, hrinner_lt1 a])⟩
        refine ((S2.hI_fin_r3 h a).image g).subset fun x hx => ?_
        have hx_lt : ‖(x : Euc2)‖ < r_inner a := by
          by_contra hge; push Not at hge
          exact disjoint_left.mp (hCB3_col_core a) ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩ (mem_iUnion.mpr ⟨h, hx⟩)
        let y : ClosedD2 := ⟨(r_inner a)⁻¹ • x.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hrinner_pos a).le),
            inv_mul_le_iff₀ (hrinner_pos a), mul_one]; exact hx_lt.le)⟩
        refine ⟨y, ?_, Subtype.ext (show r_inner a • ((r_inner a)⁻¹ • x.1) = x.1 by
          rw [smul_smul, mul_inv_cancel₀ (hrinner_pos a).ne', one_smul])⟩
        change (C_B3 a).disc.core x ∈ range (HP.F_patch' h).core at hx
        have hcore_eq : (C_B3 a).disc.core x = (S2.I_fin a).disc.core y := hCB3_core_to_I a x hx_lt.le
        rw [hcore_eq] at hx
        change (S2.I_fin a).disc.core y ∈ (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image
        rcases hx with ⟨z, hzEq⟩; rw [← hzEq, (HP.hz'_props h z).2]; have hz := (HP.hz'_props h z).1
        exact mem_image_of_mem _ (mem_image_of_mem _
          ((((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion_mem_surface_iff
            (fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ hz.2))).mpr
            (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)))
      have hSub : {p : A × ClosedD2 | (C_B3 p.1).disc.core p.2 ∈ range (HP.F_patch' h).core} ⊆
          ⋃ a ∈ hFinA.toFinset, (fun x : ClosedD2 => (a, x)) ''
            {x : ClosedD2 | (C_B3 a).disc.core x ∈ range (HP.F_patch' h).core} := by
        rintro ⟨a, x⟩ hx
        exact mem_iUnion₂.mpr ⟨a, hFinA.mem_toFinset.mpr
          ⟨(C_B3 a).disc.core x, (C_B3 a).disc.range_core_subset (mem_range_self x),
            HP.hF'_sub_OF' h ((HP.F_patch' h).range_core_subset hx)⟩, x, hx, rfl⟩
      exact (hFinA.toFinset.finite_toSet.biUnion fun a _ => (hPerA a).image _).subset hSub
    hCB_open_base := fun a => by
      rintro y ⟨⟨p, hpO, rfl⟩, hyB⟩
      by_cases hp : ‖(p.1 : Euc2)‖ < r_inner a
      · have hnNP := disjoint_left.mp (hCB3_in_nNonP a) ⟨p, hp, rfl⟩
        have hmemP : (C_B3 a).disc.framing p ∈ ⋃ h : H, (HP.F_patch' h).core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} := by
          by_contra hnot; refine hnNP ⟨hyB, fun hmem => hnot ?_⟩
          rcases mem_iUnion.mp hmem with ⟨h, hh⟩; exact mem_iUnion.mpr ⟨h, hImg_eq_Fcore h ▸ hh⟩
        rcases mem_iUnion.mp hmemP with ⟨h, u, _, huEq⟩; exact mem_iUnion.mpr ⟨h, u, huEq⟩
      · push Not at hp
        obtain ⟨r, hr1, hrEq⟩ := hCB3_out_to_B0 a p hp
        exact (S1.hCB0_openBase a r (by rw [hr1]; linarith [hrin_lt_buf a, hrbuf_lt_inner a])
          (by rw [hr1]; exact mem_ball_zero_iff.mp hpO) (hrEq ▸ hyB)).elim
    hCB_mix := fun a x hx => p1bStep3_mixedChain_mono le_rfl (by omega) (hCB3_mix4 a x hx)
  }⟩

end RichCapPushDownMain

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.m2_04d1b_build_pushedCaps
