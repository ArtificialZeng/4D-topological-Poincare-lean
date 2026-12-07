import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S1_01_RichStep1Assembly4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_11_RichPatchClearance4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_02B_LocalL175AndRaise4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_03B_CollarAndPatch4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03C2B_Half2SlotsAndFPlus4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_P181_02B1_CollarRestoreAndPushContract4D

/-!
# Pillar 1B Direct V2 Step 3 — `P1_rich` Field (D) Single-Handle Builder (`P181S3_R2_01`)
(`OAI_SwarmP1BDirect_Step3_P181S3_R2_01_PatchAndExtDual3_4D`)

Single-handle Field (D) constructors for `P1BStep3P181S3_Step1Piece1RichData`:
- **`P181S3R2FieldDHandlePkg`**: exact single-handle Field (D) bundle + guard-ball witnesses.
- **`P181S3R2ShiftedPatchPkg`** & **`p181s3_r2_build_shifted_patch`**: embedded planar patch on `r₃⁺`.
- **`p181s3_r2_build_fieldD_from_slot_in_rooms`**: constructs Field (D) inside `(U_A1, V_ext, O_F)`
  from any live height-2 slot `S₀ : P1BStep3UniDualHandleSlot env`, keeping
  `range D_pos3.disc.framing ⊆ range S₀.D_slot.disc.framing`.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section PatchAndExtDual3

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-! ## Section 1 — Exact Single-Handle Field (D) Package -/

/-- Exact single-handle Field (D) package matching EVERY Field (D) component and axiom of
`P1BStep3P181S3_Step1Piece1RichData`, plus guard-ball and off-core localization witnesses. -/
structure P181S3R2FieldDHandlePkg
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (U_A1 V_ext O_F : Set M) where
  b_F : FramedDiskBoundary M OG.obstacleWExt
  F_patch : CInfFramedDisc b_F
  z_patch : ClosedD2 → ℂ
  hF_inj : Function.Injective F_patch.framing
  hF_bij : ∀ p : StandardHandle, Function.Bijective
    (fderiv ℝ (chartAt Euc4 (F_patch.extMap (handleToEuc4 p)) ∘ F_patch.extMap) (handleToEuc4 p))
  hF_sub_OF : range F_patch.framing ⊆ O_F
  hz_cont : Continuous z_patch
  hz_inj : Function.Injective z_patch
  hz_props : ∀ x : ClosedD2,
    let r₃ := dec.r₃ i₁ i₂
    z_patch x ∈ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2) ∧
    F_patch.core x = T6.Φ (r₃.surface.parametrization (r₃.surface.sites.planeInclusion (z_patch x)))
  hF_transv_of_plane : ∀ (α : Euc 2 → M) (y x : Euc 2) (hx : x ∈ OpenD2),
    let r₃ := dec.r₃ i₁ i₂
    α y = discCoreMap4D F_patch x →
    manifoldTransverseSign4D P.orient α
      (fun u => p1bStep2_planeChartMap r₃.surface T6.Φ (euc2ProdToEuc4 (u, 0)))
      y (complexToEuc2CLE_A8 (z_patch ⟨x, ball_subset_closedBall hx⟩)) ≠ 0 →
    manifoldTransverseSign4D P.orient α (discCoreMap4D F_patch) y x ≠ 0
  b_pos3 : FramedDiskBoundary M OG.obstacleWExt
  F_pos3 : SmoothModelGrope4D b_pos3 3
  D_pos3 : SmoothCap4D b_pos3
  u₀ : Euc2
  hu₀_open : u₀ ∈ OpenD2
  hFpos3_sub : F_pos3.carrier ⊆ U_A1
  hDpos3_sub_Vext : range D_pos3.disc.framing ⊆ V_ext
  hFpos3_inter_D : F_pos3.bodyCarrier ∩ range D_pos3.disc.framing = range b_pos3.map
  hFpos3_open_disj_D : Disjoint F_pos3.openCapsCarrier (range D_pos3.disc.framing)
  hDpos3_inj : InjOn D_pos3.disc.framing univ
  hDpos3_hit0 : D_pos3.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
    F_patch.extMap (euc2ProdToEuc4 (u₀, 0))
  hDpos3_uniq0 : ∀ x : ClosedD2, D_pos3.disc.core x ∈ range F_patch.core →
    x = ⟨0, mem_closedBall_self zero_le_one⟩
  hDpos3_tr0 : IsManifoldTransverseAt 4 (discCoreMap4D D_pos3.disc)
    (fun u : Euc2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) 0 u₀
  hDpos3_core_inter_base : ∀ x : ClosedD2, D_pos3.disc.core x ∈ T6.baseCarrier →
    x = ⟨0, mem_closedBall_self zero_le_one⟩
  hDpos3_fr_disj_otherBase :
    Disjoint (range D_pos3.disc.framing) (T6.baseCarrier \ range F_patch.core)
  -- Auxiliary guard-ball and off-core localization witnesses:
  hu₀_eq_zero : u₀ = 0
  r_g : ℝ
  hrg_pos : 0 < r_g
  hz_open_img : IsOpen (z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2})
  hBall_rg_sub : closedBall (z_patch ⟨0, mem_closedBall_self zero_le_one⟩) r_g ⊆
    z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}
  hDpos3_r3_in_rg : range D_pos3.disc.framing ∩ T6.Φ '' (dec.r₃ i₁ i₂).surface.image ⊆
    T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization ''
      ((dec.r₃ i₁ i₂).surface.sites.planeInclusion ''
        ball (z_patch ⟨0, mem_closedBall_self zero_le_one⟩) r_g))
  hDpos3_disj_base_nonR3 :
    Disjoint (range D_pos3.disc.framing) (T6.baseCarrier \ T6.Φ '' (dec.r₃ i₁ i₂).surface.image)
  hF_off_core_disj_r3 :
    Disjoint (range F_patch.framing \ range F_patch.core) (T6.Φ '' (dec.r₃ i₁ i₂).surface.image)

/-! ## Section 2 — Compact Local Helpers & Embedded Planar Patch Builder -/

lemma p181s3_r2_rem2_sub_chart (C : HandleSites) :
    C.remainingPlane (closedDisk 2) ⊆ C.planeChartSource := fun z hz => by
  rw [HandleSites.planeChartSource, C.remainingPlane_iff]
  intro p hp hmem
  exact C.remainingPlane_iff.mp hz p hp
    (closedDisk_mem.mpr ((closedDisk_mem.mp hmem).trans (by norm_num)))

omit [SecondCountableTopology M] in
lemma p181s3_r2_openCaps_sub_caps {K_obs : Set M} :
    ∀ {d : ℕ} {b : FramedDiskBoundary M K_obs} (G : SmoothModelGrope4D b d),
      G.openCapsCarrier ⊆ G.capsCarrier
  | 0, _, _ => image_subset_range _ _
  | _ + 1, _, G => union_subset_union
      (iUnion_mono fun j => p181s3_r2_openCaps_sub_caps (G.childA j))
      (iUnion_mono fun j => p181s3_r2_openCaps_sub_caps (G.childB j))

omit [SecondCountableTopology M] in
private lemma r2_isOpen_of_eq {α : Type*} [TopologicalSpace α] {s t : Set α}
    (ht : IsOpen t) (h : s = t) : IsOpen s := h ▸ ht

omit [SecondCountableTopology M] in
private lemma r2_openCaps_disj_body {K_obs : Set M} :
    ∀ {d : ℕ} {b : FramedDiskBoundary M K_obs} (G : SmoothModelGrope4D b d),
      Disjoint G.openCapsCarrier G.bodyCarrier
  | 0, _, G => G.open_disj_bdy
  | _ + 1, _, G => Disjoint.union_left
      (disjoint_iUnion_left.mpr fun j => G.child_openCaps_disj_body (Sum.inl j))
      (disjoint_iUnion_left.mpr fun j => G.child_openCaps_disj_body (Sum.inr j))

omit [SecondCountableTopology M] in
private lemma r2_transv_congr_affine
    {f₁ f₂ g₁ g₂ : Euc2 → M} {x₀ u₀ : Euc2} {r_c : ℝ} (hrc0 : 0 < r_c)
    (htr : IsManifoldTransverseAt 4 f₁ g₁ x₀ u₀)
    (hg1_cd : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ g₁ u₀)
    (hf : f₁ =ᶠ[𝓝 x₀] f₂)
    (hg : g₂ =ᶠ[𝓝 0] fun u : Euc2 => g₁ (u₀ + r_c • u)) :
    IsManifoldTransverseAt 4 f₂ g₂ x₀ 0 := by
  intro hval
  have hfval : f₂ x₀ = f₁ x₀ := hf.self_of_nhds.symm
  have hgval : g₂ 0 = g₁ u₀ := by simpa using hg.self_of_nhds
  have hval₁ : f₁ x₀ = g₁ u₀ := by rw [← hfval, ← hgval]; exact hval
  have hspan := htr hval₁
  dsimp only at hspan ⊢
  set e := chartAt Euc4 (f₂ x₀)
  have hfe : (e ∘ f₂) =ᶠ[𝓝 x₀] (e ∘ f₁) := hf.symm.fun_comp e
  have hfd_f : fderiv ℝ (e ∘ f₂) x₀ = fderiv ℝ (e ∘ f₁) x₀ := hfe.fderiv_eq
  let g_aff : Euc2 → Euc2 := fun u => u₀ + r_c • u
  have hge : (e ∘ g₂) =ᶠ[𝓝 0] ((e ∘ g₁) ∘ g_aff) := hg.fun_comp e
  have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (g₁ u₀) := by
    have heq : g₁ u₀ = f₂ x₀ := by rw [← hgval, ← hval]
    rw [heq]
    exact contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
  have hdiff_g1 : DifferentiableAt ℝ (e ∘ g₁) u₀ :=
    (contMDiffAt_iff_contDiffAt.mp (hch.comp u₀ hg1_cd)).differentiableAt (by simp)
  have haff_d : HasFDerivAt g_aff (r_c • ContinuousLinearMap.id ℝ Euc2) 0 := by
    have h1 : HasFDerivAt (fun u : Euc2 => u₀ + r_c • u) (0 + r_c • ContinuousLinearMap.id ℝ Euc2) 0 :=
      (hasFDerivAt_const u₀ (0 : Euc2)).add ((hasFDerivAt_id (0 : Euc2)).const_smul r_c)
    simpa only [zero_add] using h1
  have hg0 : g_aff 0 = u₀ := by simp [g_aff]
  have hfd_g : fderiv ℝ (e ∘ g₂) 0 =
      (fderiv ℝ (e ∘ g₁) u₀).comp (r_c • ContinuousLinearMap.id ℝ Euc2) := by
    rw [hge.fderiv_eq, fderiv_comp 0 (by rw [hg0]; exact hdiff_g1) haff_d.differentiableAt,
      haff_d.fderiv, hg0]
  have hrange_g : LinearMap.range (fderiv ℝ (e ∘ g₂) 0).toLinearMap =
      LinearMap.range (fderiv ℝ (e ∘ g₁) u₀).toLinearMap := by
    rw [hfd_g]; ext w; constructor
    · rintro ⟨v, rfl⟩; exact ⟨r_c • v, rfl⟩
    · rintro ⟨v, rfl⟩; exact ⟨r_c⁻¹ • v, by simp [smul_smul, inv_mul_cancel₀ hrc0.ne']⟩
  have he_eq : chartAt Euc4 (f₁ x₀) = e := by simp [e, hfval]
  rw [he_eq] at hspan
  rw [hfd_f, hrange_g]; exact hspan

/-- Reusable embedded planar patch + round guard-ball bundle carved on `env.TM.S_B` around
`extMeridHitPt ... s` strictly inside `O_F \ K_avoid`. -/
structure P181S3R2ShiftedPatchPkg
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {W_h : Set M} (env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h)
    (s : ℝ) (O_F K_avoid : Set M) where
  b_F : FramedDiskBoundary M OG.obstacleWExt
  F_patch : CInfFramedDisc b_F
  z_patch : ClosedD2 → ℂ
  r_c : ℝ
  r_g : ℝ
  hrc0 : 0 < r_c
  hrg0 : 0 < r_g
  hF_inj : Function.Injective F_patch.framing
  hF_bij : ∀ p : StandardHandle, Function.Bijective
    (fderiv ℝ (chartAt Euc4 (F_patch.extMap (handleToEuc4 p)) ∘ F_patch.extMap) (handleToEuc4 p))
  hF_sub : range F_patch.framing ⊆ O_F \ K_avoid
  hz_cont : Continuous z_patch
  hz_inj : Function.Injective z_patch
  hz_open_img : IsOpen (z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2})
  hz_props : ∀ x : ClosedD2,
    let r₃ := dec.r₃ i₁ i₂
    z_patch x ∈ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2) ∧
    F_patch.core x = T6.Φ (r₃.surface.parametrization (r₃.surface.sites.planeInclusion (z_patch x)))
  hF_transv_of_plane : ∀ (α : Euc 2 → M) (y x : Euc 2) (hx : x ∈ OpenD2),
    let r₃ := dec.r₃ i₁ i₂
    α y = discCoreMap4D F_patch x →
    manifoldTransverseSign4D P.orient α
      (fun u => p1bStep2_planeChartMap r₃.surface T6.Φ (euc2ProdToEuc4 (u, 0)))
      y (complexToEuc2CLE_A8 (z_patch ⟨x, ball_subset_closedBall hx⟩)) ≠ 0 →
    manifoldTransverseSign4D P.orient α (discCoreMap4D F_patch) y x ≠ 0
  hF_core : ∀ x : ClosedD2,
    F_patch.core x = env.TM.S_B.baseMap (euc2ProdToEuc4
      (extMeridHitPt env.TM.ε_ext env.TM.Λ_c env.TM.ρ_ext s + r_c • x.1, 0))
  hF_cm : ∀ u : Euc2, ‖u‖ < 6 / 5 →
    discCoreMap4D F_patch u = env.TM.S_B.baseMap (euc2ProdToEuc4
      (extMeridHitPt env.TM.ε_ext env.TM.Λ_c env.TM.ρ_ext s + r_c • u, 0))
  hF_core_sub_SB : range F_patch.core ⊆ env.TM.S_B.toThickened.coreSurface
  hF_off_core_disj_r3 :
    Disjoint (range F_patch.framing \ range F_patch.core) (T6.Φ '' (dec.r₃ i₁ i₂).surface.image)
  hBall_rg_sub : closedBall (z_patch ⟨0, mem_closedBall_self zero_le_one⟩) r_g ⊆
    z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}
  hSB_cd_at : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞
    (fun u : Euc2 => env.TM.S_B.baseMap (euc2ProdToEuc4 (u, 0)))
    (extMeridHitPt env.TM.ε_ext env.TM.Λ_c env.TM.ρ_ext s)

set_option maxHeartbeats 2400000 in
/-- Carves an embedded planar patch `(b_F, F_patch, z_patch)` on `(dec.r₃ i₁ i₂).surface` centered
at `u_c := extMeridHitPt ... s` strictly inside `O_F \ K_avoid` with round guard ball `ball (z_patch 0) r_g`. -/
theorem p181s3_r2_build_shifted_patch
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {W_h : Set M} (env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h)
    {s : ℝ} (hs : |s| ≤ 1 / 8)
    {O_F K_avoid : Set M}
    (hOF_open : IsOpen O_F) (hOF_sub : O_F ⊆ W_h)
    (hKavoid_cl : IsClosed K_avoid)
    (hHit_in : env.TM.S_B.baseMap (euc2ProdToEuc4 (extMeridHitPt env.TM.ε_ext env.TM.Λ_c env.TM.ρ_ext s, 0)) ∈
      O_F \ K_avoid) :
    Nonempty (P181S3R2ShiftedPatchPkg T6 dec i₁ i₂ env s O_F K_avoid) := by
  let u_c : Euc2 := extMeridHitPt env.TM.ε_ext env.TM.Λ_c env.TM.ρ_ext s
  obtain ⟨huc_lo, huc_hi, -, -, -⟩ := env.TM.hDext_hits s hs
  have hAnn_open : IsOpen {u : Euc2 | 1 - env.TM.δ_B' < ‖u‖ ∧ ‖u‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hAnn_dom : ∀ u : Euc2, 1 - env.TM.δ_B' < ‖u‖ → ‖u‖ < 1 →
      euc2ProdToEuc4 (u, 0) ∈ env.TM.S_B.baseOpenDom := by
    intro u hlo hhi
    let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hhi.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    exact env.TM.S_B.base_subset_dom ⟨p_u, fun l => by
      by_contra hlt; push Not at hlt
      have := punctureBall_norm_lt_quarter env.TM.S_B.genus_pos l hlt.le
      linarith [env.TM.hδB8, env.TM.hδB'4], rfl⟩
  let U_patch_dom : Set Euc2 :=
    {u : Euc2 | 1 - env.TM.δ_B' < ‖u‖ ∧ ‖u‖ < 1} ∩
      (fun u : Euc2 => env.TM.S_B.baseMap (euc2ProdToEuc4 (u, 0))) ⁻¹' (O_F \ K_avoid)
  have hUpdom_o : IsOpen U_patch_dom := by
    have hcont : ContinuousOn (fun u : Euc2 => env.TM.S_B.baseMap (euc2ProdToEuc4 (u, 0)))
        {u : Euc2 | 1 - env.TM.δ_B' < ‖u‖ ∧ ‖u‖ < 1} :=
      env.TM.S_B.contMDiffOn_baseMap.continuousOn.comp
        (contDiff_euc2ProdToEuc4.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
        (fun u hu => hAnn_dom u hu.1 hu.2)
    exact hcont.isOpen_inter_preimage hAnn_open (hOF_open.sdiff hKavoid_cl)
  obtain ⟨r_open, hropen0, hropen_sub⟩ :=
    Metric.isOpen_iff.mp hUpdom_o u_c ⟨⟨huc_lo, huc_hi⟩, hHit_in⟩
  let r_c : ℝ := r_open / 3
  have hrc0 : 0 < r_c := by dsimp [r_c]; positivity
  have hBall_sub : closedBall u_c (2 * r_c) ⊆ U_patch_dom :=
    (closedBall_subset_ball (by dsimp [r_c]; linarith)).trans hropen_sub
  have hBall_lo : ∀ u ∈ closedBall u_c (2 * r_c), 1 / 2 < ‖u‖ := fun u hu => by
    have := (hBall_sub hu).1.1; linarith [env.TM.hδB8, env.TM.hδB'4]
  have hBall_hi : ∀ u ∈ closedBall u_c (2 * r_c), ‖u‖ < 1 := fun u hu => (hBall_sub hu).1.2
  obtain ⟨b_F, F_patch, τ_F, hτF0, hτF4, hF_inj, hF_bij, hF_rng_sub, hF_fr, hF_cm, hF_core⟩ :=
    p1bStep3_sub1E_build_flatPatch_on_collar env.TM.S_B hrc0 hBall_lo hBall_hi
      O_F hOF_open (env.hU_obs.mono_left hOF_sub) K_avoid hKavoid_cl (fun u hu => (hBall_sub hu).2)
  have hu_in_ball : ∀ x : ClosedD2, u_c + r_c • x.1 ∈ closedBall u_c (2 * r_c) := fun x => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrc0.le]
    nlinarith only [mem_closedBall_zero_iff.mp x.2, hrc0]
  have hu_pos_all : ∀ x : ClosedD2, 0 < ‖u_c + r_c • x.1‖ := fun x => by
    linarith [hBall_lo _ (hu_in_ball x)]
  let dir_patch : ClosedD2 → BoundaryS1 := fun x =>
    ⟨‖u_c + r_c • x.1‖⁻¹ • (u_c + r_c • x.1), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hu_pos_all x), inv_mul_cancel₀ (hu_pos_all x).ne'])⟩
  let z_patch : ClosedD2 → ℂ := fun x =>
    (1 - env.TM.ρ_tor * (1 + env.TM.Λ_c * (1 - ‖u_c + r_c • x.1‖))) •
      (p1bStep3_pinchBridgeCircle env.TM.lam_tor (unitCircleEquivBoundaryS1_A9.symm (dir_patch x))).val
  have hz_props : ∀ x : ClosedD2,
      z_patch x ∈ ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk 2) ∧
      F_patch.core x = T6.Φ ((dec.r₃ i₁ i₂).surface.parametrization
        ((dec.r₃ i₁ i₂).surface.sites.planeInclusion (z_patch x))) := fun x => by
    obtain ⟨hu_lo, hu_hi⟩ := (hBall_sub (hu_in_ball x)).1
    have hcol := env.TM.hSB_collar_r3 (u_c + r_c • x.1) (by linarith [env.TM.hδB'4]) hu_hi.le
    rw [hF_core x]; exact ⟨hcol.2.1 hu_hi, hcol.2.2⟩
  have hz_cont : Continuous z_patch := by
    have haff : Continuous (fun x : ClosedD2 => u_c + r_c • x.1) :=
      continuous_const.add (continuous_subtype_val.const_smul r_c)
    have hdir_c : Continuous dir_patch :=
      ((haff.norm.inv₀ fun x => (hu_pos_all x).ne').smul haff).subtype_mk _
    exact (continuous_const.sub (continuous_const.mul (continuous_const.add
      (continuous_const.mul (continuous_const.sub haff.norm))))).smul
      (continuous_subtype_val.comp ((uniDual_pinchBridgeCircle_continuous env.TM.hlam0 env.TM.hlam1.le).comp
        (unitCircleEquivBoundaryS1_A9.symm.continuous.comp hdir_c)))
  have hz_inj : Function.Injective z_patch := fun x₁ x₂ hEq => by
    have h1 : F_patch.core x₁ = F_patch.core x₂ := by rw [(hz_props x₁).2, (hz_props x₂).2, hEq]
    exact (Prod.mk.inj (hF_inj h1)).1
  have hz_open_img : IsOpen (z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) := by
    refine r2_isOpen_of_eq (env.TM.huInv_open (ball u_c r_c) isOpen_ball fun u hu => by
      have hm : u ∈ closedBall u_c (2 * r_c) := by
        rw [mem_closedBall]; exact (mem_ball.mp hu).le.trans (by linarith)
      exact ⟨by linarith [(hBall_sub hm).1.1, env.TM.hδB'4], (hBall_sub hm).1.2⟩) ?_
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨u_c + r_c • x.1, by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hrc0.le]
        nlinarith only [mem_ball_zero_iff.mp hx, hrc0], ?_⟩
      dsimp only; rw [dite_eq_right (hu_pos_all x).ne']
    · rintro ⟨u, hu, rfl⟩
      let x : Euc2 := r_c⁻¹ • (u - u_c)
      have hx1 : ‖x‖ < 1 := by
        dsimp [x]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrc0.le), inv_mul_lt_iff₀ hrc0, mul_one]
        exact mem_ball.mp hu
      let xC : ClosedD2 := ⟨x, mem_closedBall_zero_iff.mpr hx1.le⟩
      have hux : u_c + r_c • xC.1 = u := by
        dsimp [xC, x]; rw [smul_smul, mul_inv_cancel₀ hrc0.ne', one_smul, add_sub_cancel]
      refine ⟨xC, mem_ball_zero_iff.mpr hx1, ?_⟩
      dsimp only; rw [dite_eq_right (show ‖u‖ ≠ 0 by rw [← hux]; exact (hu_pos_all xC).ne')]
      dsimp only [z_patch]
      congr 1
      · rw [hux]
      · exact congrArg (fun q => (p1bStep3_pinchBridgeCircle env.TM.lam_tor
          (unitCircleEquivBoundaryS1_A9.symm q)).val) (Subtype.ext (by dsimp only [dir_patch]; rw [hux]))
  let z0 : ℂ := z_patch ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨r_g0, hrg0_pos, hrg0_sub⟩ := Metric.isOpen_iff.mp hz_open_img z0
    ⟨⟨0, mem_closedBall_self zero_le_one⟩, mem_ball_self zero_lt_one, rfl⟩
  let r_g : ℝ := r_g0 / 2
  have hrg0 : 0 < r_g := half_pos hrg0_pos
  have hBall_rg_sub : closedBall z0 r_g ⊆ z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} :=
    (closedBall_subset_ball (by dsimp [r_g]; linarith)).trans hrg0_sub
  have hF_core_sub_SB : range F_patch.core ⊆ env.TM.S_B.toThickened.coreSurface := by
    rintro _ ⟨w, rfl⟩; rw [hF_core w, env.TM.S_B.coreSurface_eq]; left
    let p_w : StandardHandle :=
      (⟨u_c + r_c • w.1, mem_closedBall_zero_iff.mpr (hBall_hi _ (hu_in_ball w)).le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    refine ⟨handleToEuc4 p_w, ⟨p_w, ⟨fun l => ?_, rfl⟩, rfl⟩, rfl⟩
    by_contra hlt; push Not at hlt
    linarith [punctureBall_norm_lt_quarter env.TM.S_B.genus_pos l hlt.le, hBall_lo _ (hu_in_ball w)]
  have hF_off_core_disj_r3 :
      Disjoint (range F_patch.framing \ range F_patch.core) (T6.Φ '' (dec.r₃ i₁ i₂).surface.image) := by
    rw [Set.disjoint_left]; rintro y ⟨⟨p, rfl⟩, hncore⟩ hr3
    have hp2_ne : p.2.1 ≠ 0 := fun h0 => hncore ⟨p.1, by
      change F_patch.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) = F_patch.framing p
      congr 1; exact Prod.ext rfl (Subtype.ext h0.symm)⟩
    rw [hF_fr p] at hr3; have hup_bd := (hBall_sub (hu_in_ball p.1)).1
    have hvp_le : ‖τ_F • p.2.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hτF0.le]; nlinarith only [mem_closedBall_zero_iff.mp p.2.2, hτF0, hτF4]
    exact env.TM.hOff_core (u_c + r_c • p.1.1) (τ_F • p.2.1) hup_bd.1 hup_bd.2 hvp_le (smul_ne_zero hτF0.ne' hp2_ne) hr3
  have hSB_cd_at : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞
      (fun u : Euc2 => env.TM.S_B.baseMap (euc2ProdToEuc4 (u, 0))) u_c := by
    change ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (env.TM.S_B.baseMap ∘ fun u : Euc2 => euc2ProdToEuc4 (u, 0)) u_c
    exact (env.TM.S_B.contMDiffOn_baseMap.contMDiffAt
      (env.TM.S_B.isOpen_baseOpenDom.mem_nhds (hAnn_dom u_c huc_lo huc_hi))).comp u_c
      (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
  exact ⟨{
    b_F := b_F, F_patch := F_patch, z_patch := z_patch, r_c := r_c, r_g := r_g, hrc0 := hrc0, hrg0 := hrg0
    hF_inj := hF_inj, hF_bij := hF_bij, hF_sub := hF_rng_sub
    hz_cont := hz_cont, hz_inj := hz_inj, hz_open_img := hz_open_img, hz_props := hz_props
    hF_transv_of_plane := cdxUltra3A_patch_transv_of_plane T6 dec i₁ i₂ F_patch hF_bij z_patch hz_cont hz_props
    hF_core := hF_core, hF_cm := hF_cm, hF_core_sub_SB := hF_core_sub_SB, hF_off_core_disj_r3 := hF_off_core_disj_r3
    hBall_rg_sub := hBall_rg_sub, hSB_cd_at := hSB_cd_at }⟩

/-- Closed complement on `(dec.r₃ i₁ i₂).surface` outside the open guard ball `ball (z_patch 0) r_g`. -/
lemma p181s3_r2_guardBall_compl_closed
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {W_h : Set M} (env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h)
    {s : ℝ} {O_F K_avoid : Set M}
    (Pch : P181S3R2ShiftedPatchPkg T6 dec i₁ i₂ env s O_F K_avoid) :
    let S3 := (dec.r₃ i₁ i₂).surface
    let z0 := Pch.z_patch ⟨0, mem_closedBall_self zero_le_one⟩
    IsClosed (T6.Φ '' (S3.parametrization '' (S3.sites.surface \ S3.sites.planeInclusion '' ball z0 Pch.r_g))) ∧
    S3.sites.planeInclusion z0 ∈ S3.sites.surface := by
  intro S3 z0
  have hBrg_src : ball z0 Pch.r_g ⊆ S3.sites.planeChartSource := fun z hz => by
    rcases Pch.hBall_rg_sub (ball_subset_closedBall hz) with ⟨x, _, rfl⟩
    exact p181s3_r2_rem2_sub_chart S3.sites (Pch.hz_props x).1.2
  have hUbrg_o : IsOpen (S3.sites.planeInclusion '' ball z0 Pch.r_g) :=
    (S3.sites.diffeoOn_planeInclusion.mono hBrg_src).image isOpen_ball
  refine ⟨((S3.sites.isCompact_surface.diff hUbrg_o).image_of_continuousOn
      (S3.continuousOn_parametrization.mono sdiff_subset)).image_of_continuousOn
      (T6.smooth.continuousOn.mono ((image_mono sdiff_subset).trans env.hr₃_W)) |>.isClosed, ?_⟩
  exact (S3.sites.planeInclusion_mem_surface_iff (hBrg_src (mem_ball_self Pch.hrg0))).mpr
    (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (Pch.hz_props ⟨0, mem_closedBall_self zero_le_one⟩).1.1).le)

/-- Common hit, uniqueness, transversality, and base-clearance package once a cap `D_pos3` matches
`env.TM.D_ext` along slice `s` and avoids the guard-ball complement on `r₃`. -/
lemma p181s3_r2_finalize_cap_contacts
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {W_h : Set M} (env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h)
    {s : ℝ} (hs : |s| ≤ 1 / 8)
    {O_F K_avoid : Set M}
    (Pch : P181S3R2ShiftedPatchPkg T6 dec i₁ i₂ env s O_F K_avoid)
    {b_pos3 : FramedDiskBoundary M OG.obstacleWExt}
    (D_pos3 : SmoothCap4D b_pos3)
    (hDp_rng_TM : range D_pos3.disc.framing ⊆ range env.TM.D_ext.disc.framing)
    (hDp_core_eq : ∀ w : ClosedD2, D_pos3.disc.core w =
      env.TM.D_ext.disc.framing (w, ⟨WithLp.toLp 2 ![0, s],
        mem_closedBall_zero_iff.mpr (uniDual_03C1B_norm_zero_s_le_one hs)⟩))
    (hDp_disj_rem : Disjoint (range D_pos3.disc.framing)
      (T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization ''
        ((dec.r₃ i₁ i₂).surface.sites.surface \
          (dec.r₃ i₁ i₂).surface.sites.planeInclusion ''
            ball (Pch.z_patch ⟨0, mem_closedBall_self zero_le_one⟩) Pch.r_g)))) :
    D_pos3.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ = Pch.F_patch.extMap (euc2ProdToEuc4 (0, 0)) ∧
    (∀ x : ClosedD2, D_pos3.disc.core x ∈ range Pch.F_patch.core →
      x = ⟨0, mem_closedBall_self zero_le_one⟩) ∧
    IsManifoldTransverseAt 4 (discCoreMap4D D_pos3.disc)
      (fun u : Euc2 => Pch.F_patch.extMap (euc2ProdToEuc4 (u, 0))) 0 0 ∧
    (range D_pos3.disc.framing ∩ T6.Φ '' (dec.r₃ i₁ i₂).surface.image ⊆
      T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization ''
        ((dec.r₃ i₁ i₂).surface.sites.planeInclusion ''
          ball (Pch.z_patch ⟨0, mem_closedBall_self zero_le_one⟩) Pch.r_g))) ∧
    Disjoint (range D_pos3.disc.framing) (T6.baseCarrier \ T6.Φ '' (dec.r₃ i₁ i₂).surface.image) ∧
    (∀ x : ClosedD2, D_pos3.disc.core x ∈ T6.baseCarrier →
      x = ⟨0, mem_closedBall_self zero_le_one⟩) ∧
    Disjoint (range D_pos3.disc.framing) (T6.baseCarrier \ range Pch.F_patch.core) := by
  let S3 := (dec.r₃ i₁ i₂).surface
  obtain ⟨-, -, hhit_eq, hhit_uniq, hhit_tr⟩ := env.TM.hDext_hits s hs
  have hHit0 : D_pos3.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
      Pch.F_patch.extMap (euc2ProdToEuc4 (0, 0)) := by
    rw [hDp_core_eq, hhit_eq]
    have h1 : Pch.F_patch.extMap (euc2ProdToEuc4 (0, 0)) =
        Pch.F_patch.core ⟨0, mem_closedBall_self zero_le_one⟩ :=
      Pch.F_patch.extMap_eq (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [h1, Pch.hF_core]; simp
  have hUniq0 : ∀ x : ClosedD2, D_pos3.disc.core x ∈ range Pch.F_patch.core →
      x = ⟨0, mem_closedBall_self zero_le_one⟩ := fun x hxF => by
    have hSB : env.TM.D_ext.disc.framing (x, ⟨WithLp.toLp 2 ![0, s],
        mem_closedBall_zero_iff.mpr (uniDual_03C1B_norm_zero_s_le_one hs)⟩) ∈
        env.TM.S_B.toThickened.coreSurface :=
      hDp_core_eq x ▸ Pch.hF_core_sub_SB hxF
    exact (hhit_uniq x _ hSB rfl).1
  have hTr0 : IsManifoldTransverseAt 4 (discCoreMap4D D_pos3.disc)
      (fun u : Euc2 => Pch.F_patch.extMap (euc2ProdToEuc4 (u, 0))) 0 0 := by
    refine r2_transv_congr_affine Pch.hrc0 hhit_tr Pch.hSB_cd_at ?_ ?_
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (zero_lt_one : (0 : ℝ) < 1))] with x hx
      let xC : ClosedD2 := ⟨x, ball_subset_closedBall hx⟩
      rw [discCoreMap4D_eq_core D_pos3.disc xC, hDp_core_eq xC, env.TM.hDext_formula]; rfl
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 6 / 5))] with u hu
      exact Pch.hF_cm u (mem_ball_zero_iff.mp hu)
  have hDp_r3_in_rg : range D_pos3.disc.framing ∩ T6.Φ '' S3.image ⊆
      T6.Φ '' (S3.parametrization '' (S3.sites.planeInclusion ''
        ball (Pch.z_patch ⟨0, mem_closedBall_self zero_le_one⟩) Pch.r_g)) := by
    rintro y ⟨hyD, ⟨_, ⟨a, ha_s, rfl⟩, rfl⟩⟩
    by_contra hnot
    exact Set.disjoint_left.mp hDp_disj_rem hyD
      ⟨S3.parametrization a, ⟨a, ⟨ha_s, fun ha_b => hnot ⟨S3.parametrization a, ⟨a, ha_b, rfl⟩, rfl⟩⟩, rfl⟩, rfl⟩
  have hDp_nonR3 : Disjoint (range D_pos3.disc.framing) (T6.baseCarrier \ T6.Φ '' S3.image) :=
    Set.disjoint_left.mpr fun _ hyD hB => (env.TM.hDext_clean (hDp_rng_TM hyD)).2 (Or.inl (env.hBase_sub hB))
  obtain ⟨hFr_other, hCore_base⟩ := cdxUltra3A_patch_clearance T6 dec i₁ i₂
    Pch.F_patch D_pos3 Pch.z_patch (fun x => (Pch.hz_props x).2)
    Pch.hBall_rg_sub hDp_r3_in_rg hDp_nonR3 hUniq0
  exact ⟨hHit0, hUniq0, hTr0, hDp_r3_in_rg, hDp_nonR3, hCore_base, hFr_other⟩

/-! ## Section 3 — Single-Handle Field (D) Builder from a Live Height-2 Slot -/

set_option maxHeartbeats 2800000 in
/-- **Single-Handle Field (D) Builder from a Live Height-2 Slot (`p181s3_r2_build_fieldD_from_slot_in_rooms`)**:
Constructs EVERY Field (D) object and axiom of `P1BStep3P181S3_Step1Piece1RichData` inside `(U_A1, V_ext, O_F)`
from any live height-2 slot `S₀ : P1BStep3UniDualHandleSlot env`, preserving
`range D_pos3.disc.framing ⊆ range S₀.D_slot.disc.framing` and `Disjoint (range F_patch.framing) K_avoid_patch`! -/
theorem p181s3_r2_build_fieldD_from_slot_in_rooms
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {W_h : Set M} (env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ W_h)
    (S₀ : P1BStep3UniDualHandleSlot env)
    {U_A1 V_ext O_F K_avoid_patch : Set M}
    (hUA1_open : IsOpen U_A1) (hUA1_sub : U_A1 ⊆ W_h)
    (hVext_open : IsOpen V_ext)
    (hOF_open : IsOpen O_F) (hOF_sub : O_F ⊆ W_h)
    (hKavoid_cl : IsClosed K_avoid_patch)
    (hS0_T_sub : S₀.T_slot.carrier ⊆ U_A1)
    (hS0_D_core_sub : range S₀.D_slot.disc.core ⊆ V_ext)
    (hS0_hit_OF : S₀.D_slot.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ ∈ O_F \ K_avoid_patch) :
    ∃ pkg : P181S3R2FieldDHandlePkg T6 dec i₁ i₂ U_A1 V_ext O_F,
      range pkg.D_pos3.disc.framing ⊆ range S₀.D_slot.disc.framing ∧
      Disjoint (range pkg.F_patch.framing) K_avoid_patch := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
  let S3 := (dec.r₃ i₁ i₂).surface
  let s : ℝ := Real.sin S₀.α_slot
  have hs : |s| ≤ 1 / 8 := (Real.abs_sin_le_abs.trans S₀.hα_slot).trans (by norm_num)
  have hS0_core_eq : ∀ w : ClosedD2, S₀.D_slot.disc.core w =
      env.TM.D_ext.disc.framing (w, ⟨WithLp.toLp 2 ![0, s],
        mem_closedBall_zero_iff.mpr (uniDual_03C1B_norm_zero_s_le_one hs)⟩) := fun w => by
    change S₀.D_slot.disc.framing (w, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [S₀.hD_fr (w, ⟨0, mem_closedBall_self zero_le_one⟩),
      ← (env.TM.D_ext.subCap S₀.hα_slot S₀.hρ_slot0 S₀.hρ_slot32).disc.extMap_eq, ← env.TM.D_ext.disc.extMap_eq]
    apply congrArg env.TM.D_ext.disc.extMap
    ext i; fin_cases i <;> simp [handleToEuc4, euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4, s]
  obtain ⟨-, -, hhit_eq, hhit_uniq, -⟩ := env.TM.hDext_hits s hs
  have hHit_in : env.TM.S_B.baseMap (euc2ProdToEuc4 (extMeridHitPt env.TM.ε_ext env.TM.Λ_c env.TM.ρ_ext s, 0)) ∈
      O_F \ K_avoid_patch := by
    rw [← hhit_eq, ← hS0_core_eq ⟨0, mem_closedBall_self zero_le_one⟩]; exact hS0_hit_OF
  obtain ⟨Pch⟩ := p181s3_r2_build_shifted_patch T6 dec i₁ i₂ env hs hOF_open hOF_sub hKavoid_cl hHit_in
  let z0 : ℂ := Pch.z_patch ⟨0, mem_closedBall_self zero_le_one⟩
  let K_r3_rem : Set M := T6.Φ '' (S3.parametrization '' (S3.sites.surface \ S3.sites.planeInclusion '' ball z0 Pch.r_g))
  obtain ⟨hKr3_cl, hz0_s⟩ := p181s3_r2_guardBall_compl_closed T6 dec i₁ i₂ env Pch
  have hCore_in : range S₀.D_slot.disc.core ⊆ V_ext ∩ K_r3_remᶜ := by
    rintro _ ⟨w, rfl⟩
    refine ⟨hS0_D_core_sub (mem_range_self w), ?_⟩
    rintro ⟨_, ⟨a, ⟨ha_s, ha_n⟩, rfl⟩, hEq⟩
    have hSB : env.TM.D_ext.disc.framing (w, ⟨WithLp.toLp 2 ![0, s],
        mem_closedBall_zero_iff.mpr (uniDual_03C1B_norm_zero_s_le_one hs)⟩) ∈
        env.TM.S_B.toThickened.coreSurface :=
      env.TM.hDext_r3_to_SB _ (mem_range_self _)
        (hS0_core_eq w ▸ hEq ▸ mem_image_of_mem _ (mem_image_of_mem _ ha_s))
    have hw0 := (hhit_uniq w _ hSB rfl).1
    have hpt : S₀.D_slot.disc.core w = T6.Φ (S3.parametrization (S3.sites.planeInclusion z0)) := by
      rw [hw0, hS0_core_eq, hhit_eq, ← (Pch.hz_props ⟨0, mem_closedBall_self zero_le_one⟩).2, Pch.hF_core]; simp
    have ha_eq := S3.embeddingOn_parametrization.injOn ha_s hz0_s
      (T6.injective (env.hr₃_W (mem_image_of_mem _ ha_s)) (env.hr₃_W (mem_image_of_mem _ hz0_s)) (hEq.trans hpt))
    exact ha_n ⟨z0, mem_ball_self Pch.hrg0, ha_eq.symm⟩
  obtain ⟨ρ', hρ'0, hρ'32, b_pos3, T_pos2, D_pos3, -, -, -, -, hTp2_car,
      hDp3_rngV, hDp3_open, hDp3_inj_fn, hDp3_fr⟩ :=
    p1bStep3_p181_slot_shrink_into_open env.TM.D_ext S₀.hα_slot S₀.hρ_slot0 S₀.hρ_slot32
      S₀.T_slot S₀.D_slot S₀.hD_inj S₀.hD_fr (hVext_open.inter hKr3_cl.isOpen_compl) hCore_in zero_lt_one
  have hDp3_sub_S0 : range D_pos3.disc.framing ⊆ range S₀.D_slot.disc.framing :=
    hDp3_rngV.trans inter_subset_left
  have hDp3_sub_Vext : range D_pos3.disc.framing ⊆ V_ext :=
    (hDp3_rngV.trans inter_subset_right).trans inter_subset_left
  have hDp3_disj_rem : Disjoint (range D_pos3.disc.framing) K_r3_rem :=
    Set.disjoint_left.mpr fun _ hy => (hDp3_rngV hy).2.2
  have hTp2_sdiff : T_pos2.carrier \ range b_pos3.map ⊆ U_A1 \ range D_pos3.disc.framing := fun y ⟨hyT, hynb⟩ => by
    refine ⟨hS0_T_sub (hTp2_car hyT), fun hyD => ?_⟩
    rcases hyD with ⟨p, rfl⟩
    by_cases hp : (p.1 : Euc2) ∈ OpenD2
    · exact Set.disjoint_left.mp (S₀.hD_open_disj_T.mono hDp3_open hTp2_car) ⟨p, hp, rfl⟩ hyT
    · have hp1 : ‖(p.1 : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp fun h => hp (mem_ball_zero_iff.mpr h))
      exact hynb ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, (D_pos3.disc.agrees_boundary _).symm⟩
  obtain ⟨F_pos3, hFpos3_sdiff⟩ :=
    p1bStep3_uniEng_raise_height2_to_height3_local P.orient T_pos2 (U_A1 \ range D_pos3.disc.framing)
      (hUA1_open.sdiff (isCompact_range D_pos3.disc.framing.continuous).isClosed)
      (env.hU_obs.mono_left (sdiff_subset.trans hUA1_sub)) hTp2_sdiff
  have hbpos3_sub_UA1 : range b_pos3.map ⊆ U_A1 :=
    (SmoothModelGrope4D.bdry_subset_bodyCarrier T_pos2).trans ((subset_union_left.trans hTp2_car).trans hS0_T_sub)
  have hFpos3_sub : F_pos3.carrier ⊆ U_A1 := fun y hy =>
    if hb : y ∈ range b_pos3.map then hbpos3_sub_UA1 hb else (hFpos3_sdiff ⟨hy, hb⟩).1
  have hFpos3_inter_D : F_pos3.bodyCarrier ∩ range D_pos3.disc.framing = range b_pos3.map := by
    apply Subset.antisymm
    · rintro y ⟨hyB, hyD⟩; by_contra hnb; exact (hFpos3_sdiff ⟨Or.inl hyB, hnb⟩).2 hyD
    · exact subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier F_pos3)
        (fun _ ⟨pa, hpa⟩ => hpa ▸ ⟨pa.1, D_pos3.disc.agrees_boundary pa⟩)
  have hFpos3_open_disj_D : Disjoint F_pos3.openCapsCarrier (range D_pos3.disc.framing) := by
    rw [Set.disjoint_left]; intro y hyO hyD
    have hnb : y ∉ range b_pos3.map := fun hb =>
      Set.disjoint_left.mp (r2_openCaps_disj_body F_pos3) hyO (SmoothModelGrope4D.bdry_subset_bodyCarrier F_pos3 hb)
    exact (hFpos3_sdiff ⟨Or.inr (p181s3_r2_openCaps_sub_caps F_pos3 hyO), hnb⟩).2 hyD
  have hDp3_core_eq : ∀ w : ClosedD2, D_pos3.disc.core w =
      env.TM.D_ext.disc.framing (w, ⟨WithLp.toLp 2 ![0, s],
        mem_closedBall_zero_iff.mpr (uniDual_03C1B_norm_zero_s_le_one hs)⟩) := fun w => by
    change D_pos3.disc.framing (w, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [hDp3_fr, ← (env.TM.D_ext.subCap S₀.hα_slot (mul_pos S₀.hρ_slot0 hρ'0)
      (by nlinarith only [S₀.hρ_slot0, S₀.hρ_slot32, hρ'0, hρ'32])).disc.extMap_eq, ← env.TM.D_ext.disc.extMap_eq]
    apply congrArg env.TM.D_ext.disc.extMap
    ext i; fin_cases i <;> simp [handleToEuc4, euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4, s]
  obtain ⟨hHit0, hUniq0, hTr0, hDp3_r3_in_rg, hDp3_nonR3, hCore_base, hFr_other⟩ :=
    p181s3_r2_finalize_cap_contacts T6 dec i₁ i₂ env hs Pch D_pos3
      (hDp3_sub_S0.trans S₀.hD_rng) hDp3_core_eq hDp3_disj_rem
  exact ⟨{
    b_F := Pch.b_F, F_patch := Pch.F_patch, z_patch := Pch.z_patch, hF_inj := Pch.hF_inj, hF_bij := Pch.hF_bij
    hF_sub_OF := Pch.hF_sub.trans sdiff_subset, hz_cont := Pch.hz_cont, hz_inj := Pch.hz_inj
    hz_props := Pch.hz_props, hF_transv_of_plane := Pch.hF_transv_of_plane
    b_pos3 := b_pos3, F_pos3 := F_pos3, D_pos3 := D_pos3, u₀ := 0, hu₀_open := mem_ball_self zero_lt_one
    hFpos3_sub := hFpos3_sub, hDpos3_sub_Vext := hDp3_sub_Vext, hFpos3_inter_D := hFpos3_inter_D
    hFpos3_open_disj_D := hFpos3_open_disj_D, hDpos3_inj := hDp3_inj_fn.injOn
    hDpos3_hit0 := hHit0, hDpos3_uniq0 := hUniq0, hDpos3_tr0 := hTr0
    hDpos3_core_inter_base := hCore_base, hDpos3_fr_disj_otherBase := hFr_other
    hu₀_eq_zero := rfl, r_g := Pch.r_g, hrg_pos := Pch.hrg0, hz_open_img := Pch.hz_open_img
    hBall_rg_sub := Pch.hBall_rg_sub, hDpos3_r3_in_rg := hDp3_r3_in_rg
    hDpos3_disj_base_nonR3 := hDp3_nonR3, hF_off_core_disj_r3 := Pch.hF_off_core_disj_r3 },
    hDp3_sub_S0, Set.disjoint_left.mpr fun _ hx => (Pch.hF_sub hx).2⟩

end PatchAndExtDual3

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p181s3_r2_build_shifted_patch
#print axioms Poincare4DModern.Core.p181s3_r2_build_fieldD_from_slot_in_rooms
