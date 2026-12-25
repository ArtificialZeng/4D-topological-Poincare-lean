import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03C2B_Half2SlotsAndFPlus4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_02C2_SurfaceClear4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_03D1_Stage3ClearCore4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 (Prop. 18.1 Step 3) — Part 3D2:
# Stage-3 Hit Clearing Using Live Height-2 Dual Slots
(`OAI_SwarmP1BDirect_Step3_UniDual_03D2_Stage3ClearWithSlots4D`)

Eliminates all finite simple transverse Stage-3 intersections of a balanced `SwarmLevel4OutletDisk`
`C` on `((dec.r₃ i₁ i₂).surface)` using ONE private live height-2 slot `S_use` (`03C2B`) while
simultaneously shrinking and protecting `M_oth` unused live slots
`S_oth : Fin M_oth → P1BStep3UniDualHandleSlot env` on the same handle, preserving `K_other`
pointwise and an open neighborhood `O_X ⊇ X_forbid` pointwise + germ-wise!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section UniDual03D2Stage3ClearWithSlots

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι_P : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι_P}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

private lemma p181_03a2_rem2_sub_rem34 (C : HandleSites) :
    C.remainingPlane (closedDisk 2) ⊆ C.remainingPlane (closedDisk (3 / 4)) := by
  intro z hz
  rw [C.remainingPlane_iff] at hz ⊢
  intro p hp hmem
  exact hz p hp (closedDisk_mem.mpr ((closedDisk_mem.mp hmem).trans (by norm_num)))

private lemma p181_03a2_rem34_sub_chart (C : HandleSites) :
    C.remainingPlane (closedDisk (3 / 4)) ⊆ C.planeChartSource := by
  intro z hz
  rw [HandleSites.planeChartSource, C.remainingPlane_iff]
  intro p hp hmem
  exact C.remainingPlane_iff.mp hz p hp (closedDisk_mem.mpr ((closedDisk_mem.mp hmem).trans (by norm_num)))

private lemma p181_03a2_rem2_disj_torus (C : HandleSites) {z : ℂ} (hz : z ∈ C.remainingPlane (closedDisk 2))
    {p : ScaledDisk} (hp : p ∈ C.sites)
    {w : ℂ} (hw : w ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)) :
    C.planeInclusion z ≠ C.torusInclusion p (torusParam w) := by
  intro hEq
  have hz_src : z ∈ C.planeChartSource := p181_03a2_rem34_sub_chart C (p181_03a2_rem2_sub_rem34 C hz)
  have htor_src : torusParam w ∈ torusChartSource := fun ⟨a, ha, haEq⟩ =>
    hw.2 ⟨a, ha, torusParam_eq_of_interior
      (openUnitSquare_subset (punctureDisk_mem_openUnitSquare ((closedDisk_mem.mp ha).trans (by norm_num))))
      hw.1 haEq⟩
  obtain ⟨u, hu_s, hu_pl, _⟩ := C.exists_seam_coordinates hp hz_src htor_src hEq
  exact C.remainingPlane_iff.mp hz p hp (by
    rw [hu_pl, ScaledDisk.op_parametrize]; exact closedDisk_mem.mpr (openSeamAnnulus_closedSeamAnnulus hu_s).2)

private lemma p181_03a2_isOpen_rem2 (C : HandleSites) : IsOpen (C.remainingPlane (closedDisk 2)) := by
  have heq : C.remainingPlane (closedDisk 2) = (⋃ p ∈ C.sites, p.parametrize '' closedDisk 2)ᶜ := by
    ext z; simp only [HandleSites.remainingPlane, mem_compl_iff, mem_iUnion, exists_prop]
  rw [heq]
  exact (C.finite.isCompact_biUnion fun p _ =>
    (isCompact_closedDisk (2 : ℝ)).image p.continuous_parametrize).isClosed.isOpen_compl

private lemma p181_03a2_planeInclusion_mem_regInt (S : FramedSurface) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4))) :
    S.sites.planeInclusion z ∈ S.sites.regularInterior := by
  have hz_src := p181_03a2_rem34_sub_chart S.sites hz.2
  exact ⟨(S.sites.planeInclusion_mem_interior_iff hz_src).mpr (mem_ball_zero_iff.mp hz.1),
    S.sites.planeInclusion_not_mem_axisCircles hz_src⟩

private lemma p181_03a2_torusInclusion_mem_regInt (S : FramedSurface) {p : ScaledDisk} (hp : p ∈ S.sites.sites)
    {w : ℂ} (hw : w ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)) :
    S.sites.torusInclusion p (torusParam w) ∈ S.sites.regularInterior := by
  have htor_src : torusParam w ∈ torusChartSource := fun ⟨a, ha, haEq⟩ =>
    hw.2 ⟨a, ha, torusParam_eq_of_interior
      (openUnitSquare_subset (punctureDisk_mem_openUnitSquare ((closedDisk_mem.mp ha).trans (by norm_num))))
      hw.1 haEq⟩
  have hnot_ax : torusParam w ∉ axes := by
    intro hax
    rw [mem_axes_iff] at hax
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    rcases hax with ⟨_ | _, ⟨u, hu⟩⟩
    · have h0 : ((torusParam w).2 : ℂ) = 1 := by
        have h2 := congrArg (fun p : unitCircle × unitCircle => (p.2 : ℂ)) hu
        simpa [TorusFactor.coordinateCircle] using h2.symm
      have him : w.im ∈ Ioo (0 : ℝ) 1 := hw.1.2
      have hce : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w.im) = 1 := by
        simpa [torusParam, circleParam, Real.fourierChar_apply, Complex.ofReal_mul, mul_comm, mul_left_comm, mul_assoc] using h0
      rw [Complex.exp_eq_one_iff] at hce
      obtain ⟨k, hk⟩ := hce
      have hk' : w.im = (k : ℝ) := by
        have : (w.im : ℂ) = (k : ℂ) := mul_left_cancel₀ hpi (by linear_combination hk)
        exact_mod_cast this
      have hk0 : (0 : ℤ) < k := by exact_mod_cast (hk' ▸ him.1)
      have hk1 : k < 1 := by exact_mod_cast (hk' ▸ him.2)
      omega
    · have h0 : ((torusParam w).1 : ℂ) = 1 := by
        have h1 := congrArg (fun p : unitCircle × unitCircle => (p.1 : ℂ)) hu
        simpa [TorusFactor.coordinateCircle] using h1.symm
      have hre : w.re ∈ Ioo (0 : ℝ) 1 := hw.1.1
      have hce : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w.re) = 1 := by
        simpa [torusParam, circleParam, Real.fourierChar_apply, Complex.ofReal_mul, mul_comm, mul_left_comm, mul_assoc] using h0
      rw [Complex.exp_eq_one_iff] at hce
      obtain ⟨k, hk⟩ := hce
      have hk' : w.re = (k : ℝ) := by
        have : (w.re : ℂ) = (k : ℂ) := mul_left_cancel₀ hpi (by linear_combination hk)
        exact_mod_cast this
      have hk0 : (0 : ℤ) < k := by exact_mod_cast (hk' ▸ hre.1)
      have hk1 : k < 1 := by exact_mod_cast (hk' ▸ hre.2)
      omega
  exact ⟨S.sites.torusInclusion_mem_interior hp htor_src,
    fun h => hnot_ax ((S.sites.torusInclusion_axisCircles hp htor_src).mp h)⟩

omit [SecondCountableTopology M] in
private lemma p181_03a2_collar_nhds_of_bdy
    {K_obs : Set M} {b₁ b₂ : FramedDiskBoundary M K_obs}
    (D₁ : CInfFramedDisc b₁) (D₂ : CInfFramedDisc b₂)
    (hgerm : (D₁.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
      (D₂.extMap ∘ complexTwoToEuc4CLE_A8))
    {u : Euc2} (hu : ‖u‖ = 1) :
    discCoreMap4D D₁ =ᶠ[𝓝 u] discCoreMap4D D₂ := by
  obtain ⟨U, hU_mem, hU_eq⟩ := Filter.eventually_iff_exists_mem.mp hgerm
  obtain ⟨V, hV_open, hatt_V, hVU⟩ := mem_nhdsSet_iff_exists.mp hU_mem
  let φ : Euc2 → complexTwoSpace := fun v => (complexToEuc2CLE_A8.symm v, (0 : ℂ))
  have hφ_cont : Continuous φ := complexToEuc2CLE_A8.symm.continuous.prodMk continuous_const
  have hφu : φ u ∈ attachingCircle :=
    attachingCircle_iff.mpr ⟨by rw [complexToEuc2CLE_A8_symm_norm]; exact hu, rfl⟩
  have hnh : φ ⁻¹' V ∈ 𝓝 u := (hV_open.preimage hφ_cont).mem_nhds (hatt_V hφu)
  filter_upwards [hnh] with v hv
  have hEq := hU_eq (φ v) (hVU hv)
  change D₁.extMap (complexTwoToEuc4CLE_A8 (φ v)) = D₂.extMap (complexTwoToEuc4CLE_A8 (φ v)) at hEq
  have h4 : complexTwoToEuc4CLE_A8 (φ v) = euc2ProdToEuc4 (v, 0) := by
    simp [φ, complexTwoToEuc4CLE_A8_apply]
  simpa [discCoreMap4D, h4] using hEq

/-- Every live height-2 dual slot `S` is 100% disjoint from `T6.baseCarrier \ T6.Φ '' r₃.regularInterior`. -/
lemma p1bStep3_uniDual_03D2_slot_disj_base_nonReg
    {l : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U l}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {Ω_pkg : Set M} {env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ Ω_pkg}
    (S : P1BStep3UniDualHandleSlot env) :
    let S3 := (dec.r₃ i₁ i₂).surface
    Disjoint S.closedCarrier
      (T6.baseCarrier \ T6.Φ '' (S3.parametrization '' S3.sites.regularInterior)) := by
  intro S3
  rw [Set.disjoint_left]
  rintro y (hyT | hyD) ⟨hyB, hyNR⟩
  · exact (S.hT_UZ hyT).2 hyB
  · by_cases hy3 : y ∈ T6.Φ '' S3.image
    · rcases hy3 with ⟨_, ⟨a, ha_s, rfl⟩, rfl⟩
      by_cases ha_ax : a ∈ S3.sites.axisCircles
      · exact Set.disjoint_left.mp S.closedCarrier_disj_h3_and_r3ax (Or.inr hyD)
          (Or.inr ⟨S3.parametrization a, ⟨a, ha_ax, rfl⟩, rfl⟩)
      · have ha_nint : a ∉ S3.sites.interior := fun hi =>
          hyNR ⟨S3.parametrization a, ⟨a, ⟨hi, ha_ax⟩, rfl⟩, rfl⟩
        have ha_bdy : S3.parametrization a ∈ S3.attachingBoundary.support := by
          by_contra hnb
          have hint : S3.parametrization a ∈ S3.interiorImage := ⟨⟨a, ha_s, rfl⟩, hnb⟩
          rw [S3.interiorImage_eq_image] at hint
          rcases hint with ⟨a', ha'_int, haEq⟩
          exact ha_nint ((S3.embeddingOn_parametrization.injOn ha_s ha'_int.1 haEq.symm) ▸ ha'_int)
        have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
        have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
        have hgerm : SameBoundaryGerm S3.attachingBoundary.chart ((dec.r₂ i₁).outletCircle i₂).chart := by
          have h1 := ha₂.entry i₂
          rw [dec.eq₃ i₁ i₂, Tower.attachingBoundary] at h1
          exact h1
        have hr2 : S3.parametrization a ∈ (dec.r₂ i₁).surface.image :=
          ((dec.r₂ i₁).surface.outgoingBoundary_subset_interior i₂.1).trans sdiff_subset
            (hgerm.framedCircle_image_eq ▸ ha_bdy)
        exact (env.TM.hDext_clean (S.hD_rng hyD)).2 (Or.inl (Or.inr (Or.inr ⟨_, hr2, rfl⟩)))
    · exact Set.disjoint_left.mp S.closedCarrier_disj_own_nonR3 (Or.inr hyD) ⟨hyB, hy3⟩

set_option maxHeartbeats 6400000 in
/-- **Stage-3 Hit-Clearing Engine Using Live Height-2 Dual Slots (`p1bStep3_uniDual_03D2_stage3_clear_hits_with_slots`)**:
Clears all Stage-3 intersections of `C` on `((dec.r₃ i₁ i₂).surface)` using ONE private live slot
`S_use`, while shrinking and avoiding `M_oth` unused live slots `S_oth` on the same handle and
preserving `K_other` pointwise and an open neighborhood `O_X ⊇ X_forbid` pointwise + germ-wise! -/
theorem p1bStep3_uniDual_03D2_stage3_clear_hits_with_slots
    {l : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U l}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {Ω_pkg : Set M} {env : P1BStep3UniDualHandleEnv T6 dec i₁ i₂ Ω_pkg}
    {g_C : FramedCircle} {ψ_C : complexTwoSpace → M}
    {D_oC : ambientSelfMap} {U_modC : Set complexTwoSpace}
    (C : SwarmLevel4OutletDisk P.orient OG.obstacleWExt g_C ψ_C D_oC U_modC)
    (hC_dp_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.disc.core p.1 = C.disc.disc.core p.2}.Finite)
    (hC_hits : P1BStep2GoodSurfaceHits P.orient C.disc (dec.r₃ i₁ i₂).surface T6.Φ)
    {K_other X_forbid : Set M}
    (hK_cl : IsClosed K_other)
    (hK_disj_reg : Disjoint K_other
      (T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.regularInterior)))
    (hX_fin : X_forbid.Finite) (hX_sub_K : X_forbid ⊆ K_other)
    (S_use : P1BStep3UniDualHandleSlot env)
    {M_oth : ℕ} (S_oth : Fin M_oth → P1BStep3UniDualHandleSlot env)
    (hSuse_disj_K : Disjoint S_use.closedCarrier K_other)
    (hSuse_disj_C : Disjoint S_use.closedCarrier (range C.disc.disc.core))
    (hSoth_disj_Suse : ∀ r, Disjoint (S_oth r).closedCarrier S_use.closedCarrier)
    (_hSoth_pw : Pairwise fun r₁ r₂ => Disjoint (S_oth r₁).closedCarrier (S_oth r₂).closedCarrier)
    (hSoth_disj_C : ∀ r, Disjoint (S_oth r).closedCarrier (range C.disc.disc.core))
    (hSoth_z_inj : Function.Injective fun r => (S_oth r).zCenter) :
    let S3 := (dec.r₃ i₁ i₂).surface
    ∃ (C' : SwarmLevel4OutletDisk P.orient OG.obstacleWExt g_C ψ_C D_oC U_modC)
      (S_oth' : Fin M_oth → P1BStep3UniDualHandleSlot env)
      (O_X : Set M),
      (∀ r, (S_oth' r).α_slot = (S_oth r).α_slot) ∧
      (∀ r, (S_oth' r).closedCarrier ⊆ (S_oth r).closedCarrier) ∧
      Disjoint (range C'.disc.disc.core) (T6.Φ '' S3.image) ∧
      (∀ r, Disjoint (range C'.disc.disc.core) (S_oth' r).closedCarrier) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.disc.core p.1 = C'.disc.disc.core p.2}.Finite ∧
      Disjoint (range C'.disc.disc.core) OG.obstacleWExt ∧
      range C'.disc.disc.core ⊆
        range C.disc.disc.core ∪
          ((T6.Φ '' T6.W ∪ Ω_pkg) \
            (K_other ∪ (⋃ r, (S_oth' r).closedCarrier) ∪ T6.Φ '' S3.image ∪ OG.obstacleWExt)) ∧
      range C'.disc.disc.core ∩ K_other = range C.disc.disc.core ∩ K_other ∧
      (∀ u : ClosedD2, (C.disc.disc.core u ∈ K_other ∨ C'.disc.disc.core u ∈ K_other) →
        C'.disc.disc.core u = C.disc.disc.core u) ∧
      IsOpen O_X ∧ X_forbid ⊆ O_X ∧
      (∀ u : ClosedD2, (C.disc.disc.core u ∈ O_X ∨ C'.disc.disc.core u ∈ O_X) →
        C'.disc.disc.core u = C.disc.disc.core u) ∧
      (∀ u : ClosedD2, C.disc.disc.core u ∈ O_X →
        discCoreMap4D C'.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc.disc) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  let S3 := (dec.r₃ i₁ i₂).surface
  have hS3_W : S3.image ⊆ T6.W := env.hr₃_W
  have hS3_base : T6.Φ '' S3.image ⊆ T6.baseCarrier := by
    have h1 : S3.image ⊆ T6.tower.support := by
      have h2 := (dec.r₃ i₁ i₂).body.trans (dec.eq₃ i₁ i₂ ▸ Tower.stage (dec.h₃ i₁ i₂))
      have h3 := h2.trans (Tower.child_subset (dec.h₂ i₁) i₂)
      have h4 := h3.trans (dec.eq₂ i₁ ▸ Tower.child_subset dec.h₁ i₁)
      exact dec.eq₁ ▸ h4
    exact (image_mono (h1.trans subset_union_left)).trans subset_union_left
  have hS3_cpt : IsCompact (T6.Φ '' S3.image) :=
    S3.isCompact_image.image_of_continuousOn (T6.smooth.continuousOn.mono hS3_W)
  have hObs_disj_W : Disjoint OG.obstacleWExt (T6.Φ '' T6.W) :=
    Set.disjoint_left.mpr fun _ hO hW => H5.U_sub_ext l (T6.image_sub hW) hO
  -- Zero-hits shortcut: return `(C, S_oth, univ)` immediately!
  by_cases hZero : hC_hits.1.toFinset.card = 0
  · have hDisj_S3 : Disjoint (range C.disc.disc.core) (T6.Φ '' S3.image) := by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ huS
      have hm : u ∈ hC_hits.1.toFinset := hC_hits.1.mem_toFinset.mpr huS
      exact absurd (Finset.card_eq_zero.mp hZero ▸ hm) (Finset.notMem_empty u)
    exact ⟨C, S_oth, univ, fun _ => rfl, fun _ => Subset.rfl, hDisj_S3,
      fun r => (hSoth_disj_C r).symm, hC_dp_fin,
      C.disc.disc.disjoint_K.mono_left C.disc.disc.range_core_subset,
      subset_union_left, rfl, fun _ _ => rfl, isOpen_univ, subset_univ _,
      fun _ _ => rfl, fun _ _ => EventuallyEq.rfl⟩
  -- Step 1: Compress `C`'s boundary into compact-closure open `O_bdy` avoiding `T6.Φ '' S3.image ∪ S_use ∪ ⋃ r, S_oth r`!
  let K_oth_orig : Set M := ⋃ r : Fin M_oth, (S_oth r).closedCarrier
  have hKoth_orig_cpt : IsCompact K_oth_orig := isCompact_iUnion fun r => (S_oth r).isCompact_closedCarrier
  let B_core : Set M := C.disc.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ = 1}
  have hBcore_cpt : IsCompact B_core :=
    (isClosed_eq continuous_subtype_val.norm continuous_const).isCompact.image C.disc.disc.core.continuous
  have hBcore_disj : B_core ⊆ (T6.Φ '' S3.image ∪ S_use.closedCarrier ∪ K_oth_orig)ᶜ := by
    rintro _ ⟨u, hu1, rfl⟩ ((hS | hU) | hO)
    · have hlt := mem_ball_zero_iff.mp (hC_hits.2 u hS).1
      have hu1' : ‖(u : Euc2)‖ = 1 := hu1; linarith
    · exact Set.disjoint_left.mp hSuse_disj_C hU ⟨u, rfl⟩
    · obtain ⟨r, hr⟩ := mem_iUnion.mp hO
      exact Set.disjoint_left.mp (hSoth_disj_C r) hr ⟨u, rfl⟩
  obtain ⟨O_bdy, hObdy_o, hBcore_O, hObdy_cl_sub, hObdy_cl_cpt⟩ :=
    exists_open_between_and_isCompact_closure hBcore_cpt
      ((hS3_cpt.union S_use.isCompact_closedCarrier).union hKoth_orig_cpt).isClosed.isOpen_compl hBcore_disj
  have hObdy_disj_S3 : Disjoint (closure O_bdy) (T6.Φ '' S3.image) :=
    Set.disjoint_left.mpr fun _ h1 h2 => hObdy_cl_sub h1 (Or.inl (Or.inl h2))
  have hObdy_disj_Suse : Disjoint (closure O_bdy) S_use.closedCarrier :=
    Set.disjoint_left.mpr fun _ h1 h2 => hObdy_cl_sub h1 (Or.inl (Or.inr h2))
  obtain ⟨C0, _, hC0_bdy, _, _, hC0_cm, hC0_core⟩ :=
    p1bStep3_sub1E_outletDisk_compressNormal_open_and_bdy C isOpen_univ (subset_univ _) hObdy_o hBcore_O
  have hC0_range : range C0.disc.disc.core = range C.disc.disc.core := by ext y; simp [hC0_core]
  have hC0_gen : P1BStep2GenericCap P.orient C0.disc :=
    ⟨C0.dp_open, C0.transverse, C0.no_triple, by simpa only [hC0_core] using hC_dp_fin⟩
  have hC0_hits : P1BStep2GoodSurfaceHits P.orient C0.disc S3 T6.Φ := by
    refine ⟨by convert hC_hits.1 using 1; ext u; simp [S3, hC0_core], fun u hu => ?_⟩
    rw [hC0_core] at hu
    obtain ⟨ho, hsimp, x, hx_reg, hx_eq, hsg⟩ := hC_hits.2 u hu
    exact ⟨ho, fun v hv => hsimp v (by simpa [hC0_core] using hv),
      x, hx_reg, hx_eq.trans (hC0_core u).symm, by simpa [hC0_cm] using hsg⟩
  -- Step 2: Split `S_use` on demand into `N := hC0_hits.1.toFinset.card` balanced `P1BStep3SurfaceDualSpheres`!
  let N : ℕ := hC0_hits.1.toFinset.card
  let K_avoid : Set M := K_other ∪ closure O_bdy ∪ range C0.disc.disc.core ∪ K_oth_orig
  have hKavoid_cl : IsClosed K_avoid :=
    ((hK_cl.union isClosed_closure).union (isCompact_range C0.disc.disc.core.continuous).isClosed).union
      hKoth_orig_cpt.isClosed
  have hSuse_disj_Kavoid : Disjoint S_use.closedCarrier K_avoid := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right hSuse_disj_K hObdy_disj_Suse.symm)
      (hC0_range.symm ▸ hSuse_disj_C)) ?_
    exact disjoint_iUnion_right.mpr fun r => (hSoth_disj_Suse r).symm
  obtain ⟨DS⟩ := S_use.split hKavoid_cl hSuse_disj_Kavoid N
  -- Step 3: Shrink `DS.V_seam q` to compact `K_V q` with `range (DS.b_m q).map ⊆ interior (K_V q)`.
  have hKV_ex : ∀ q : Fin N, ∃ K_V : Set M, IsCompact K_V ∧ K_V ⊆ DS.V_seam q ∧
      range (DS.b_m q).map ⊆ interior K_V := fun q => by
    have hpt : ∀ x ∈ range (DS.b_m q).map, ∃ Kx : Set M, IsCompact Kx ∧ x ∈ interior Kx ∧ Kx ⊆ DS.V_seam q := fun x hx =>
      exists_compact_subset (DS.V_seam_props q).1 ((DS.V_seam_props q).2.1 hx)
    choose Kx hKx_cpt hKx_int hKx_sub using hpt
    obtain ⟨F, hF_cov⟩ := (isCompact_range (DS.b_m q).isEmbedding.continuous).elim_finite_subcover
      (fun x : range (DS.b_m q).map => interior (Kx x.1 x.2)) (fun _ => isOpen_interior)
      (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hKx_int x hx⟩)
    refine ⟨⋃ x ∈ F, Kx x.1 x.2, F.isCompact_biUnion fun x _ => hKx_cpt x.1 x.2,
      iUnion₂_subset fun x _ => hKx_sub x.1 x.2, fun y hy => ?_⟩
    obtain ⟨x, hxF, hyx⟩ := mem_iUnion₂.mp (hF_cov hy)
    exact interior_mono (subset_biUnion_of_mem hxF) hyx
  choose K_V hKV_cpt hKV_sub hBm_intKV using hKV_ex
  -- Step 4: Choose ONE uniform `r_z > 0` for the combined `Fin (N + M_oth)` centers `z_all`!
  let ψ_pl : ℂ → M := fun z => T6.Φ (S3.parametrization (S3.sites.planeInclusion z))
  let U_pl : Set ℂ := ball (0 : ℂ) 1 ∩ S3.sites.remainingPlane (closedDisk (3 / 4))
  have hψ_inj : InjOn ψ_pl U_pl := fun a ha b hb hEq => by
    have has := (S3.sites.planeInclusion_mem_surface_iff (p181_03a2_rem34_sub_chart S3.sites ha.2)).mpr
      (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp ha.1).le)
    have hbs := (S3.sites.planeInclusion_mem_surface_iff (p181_03a2_rem34_sub_chart S3.sites hb.2)).mpr
      (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hb.1).le)
    exact S3.sites.diffeoOn_planeInclusion.injOn (p181_03a2_rem34_sub_chart S3.sites ha.2)
      (p181_03a2_rem34_sub_chart S3.sites hb.2)
      (S3.embeddingOn_parametrization.injOn has hbs (T6.injective (hS3_W (mem_image_of_mem _ has))
        (hS3_W (mem_image_of_mem _ hbs)) hEq))
  let z_end : Fin N → ℂ := fun q => DS.z_patch ⟨DS.x_end q, ball_subset_closedBall (DS.x_end_open q)⟩
  let z_all : Fin (N + M_oth) → ℂ := Fin.append z_end (fun r => (S_oth r).zCenter)
  have hzall_rem2 : ∀ i : Fin (N + M_oth), z_all i ∈ ball (0 : ℂ) 1 ∩ S3.sites.remainingPlane (closedDisk 2) := by
    refine Fin.addCases (fun q => ?_) (fun r => ?_)
    · simpa [z_all, z_end] using (DS.z_props ⟨DS.x_end q, ball_subset_closedBall (DS.x_end_open q)⟩).1
    · simpa [z_all] using (S_oth r).zCenter_props.1
  have hzall_inj : Function.Injective z_all := by
    intro i₁ i₂ hEq
    refine Fin.addCases (m := N) (n := M_oth) (motive := fun i₁ => z_all i₁ = z_all i₂ → i₁ = i₂)
      (fun q₁ hEq₁ => Fin.addCases (m := N) (n := M_oth) (motive := fun i₂ => z_all (Fin.castAdd M_oth q₁) = z_all i₂ → Fin.castAdd M_oth q₁ = i₂)
        (fun q₂ hEq₂ => by
          have h1 : z_end q₁ = z_end q₂ := by simpa [z_all] using hEq₂
          exact congrArg (Fin.castAdd M_oth) (DS.x_end_inj (congrArg Subtype.val (DS.z_inj h1))))
        (fun r₂ hEq₂ => by
          exfalso
          have h1 : z_end q₁ = (S_oth r₂).zCenter := by simpa [z_all] using hEq₂
          have hpt : DS.F_patch.core ⟨DS.x_end q₁, ball_subset_closedBall (DS.x_end_open q₁)⟩ =
              (S_oth r₂).D_slot.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ :=
            ((DS.z_props _).2.trans (congrArg ψ_pl h1)).trans (S_oth r₂).zCenter_props.2.1.symm
          exact (DS.F_range_sub (DS.F_patch.range_core_subset ⟨_, rfl⟩)).2
            (Or.inr (mem_iUnion.mpr ⟨r₂, Or.inr ((S_oth r₂).D_slot.disc.range_core_subset ⟨_, hpt.symm⟩)⟩)))
        i₂ hEq₁)
      (fun r₁ hEq₁ => Fin.addCases (m := N) (n := M_oth) (motive := fun i₂ => z_all (Fin.natAdd N r₁) = z_all i₂ → Fin.natAdd N r₁ = i₂)
        (fun q₂ hEq₂ => by
          exfalso
          have h1 : (S_oth r₁).zCenter = z_end q₂ := by simpa [z_all] using hEq₂
          have hpt : DS.F_patch.core ⟨DS.x_end q₂, ball_subset_closedBall (DS.x_end_open q₂)⟩ =
              (S_oth r₁).D_slot.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ :=
            ((DS.z_props _).2.trans (congrArg ψ_pl h1.symm)).trans (S_oth r₁).zCenter_props.2.1.symm
          exact (DS.F_range_sub (DS.F_patch.range_core_subset ⟨_, rfl⟩)).2
            (Or.inr (mem_iUnion.mpr ⟨r₁, Or.inr ((S_oth r₁).D_slot.disc.range_core_subset ⟨_, hpt.symm⟩)⟩)))
        (fun r₂ hEq₂ => by
          have h1 : (S_oth r₁).zCenter = (S_oth r₂).zCenter := by simpa [z_all] using hEq₂
          exact congrArg (Fin.natAdd N) (hSoth_z_inj h1))
        i₂ hEq₁)
      i₁ hEq
  have hOpenD2_inf : (OpenD2 : Set Euc2).Infinite := by
    have hsub : (fun t : ℝ => WithLp.toLp 2 ![t, (0 : ℝ)]) '' Ioo (0 : ℝ) 1 ⊆ OpenD2 := by
      rintro _ ⟨t, ht, rfl⟩
      rw [mem_ball_zero_iff, EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq ht.1.le]
      exact ht.2
    exact ((Ioo_infinite zero_lt_one).image fun t₁ _ t₂ _ h => by
      simpa using congrArg (fun u : Euc2 => u 0) h).mono hsub
  obtain ⟨x_safe, hxsafe_open, hxsafe_nend⟩ :=
    hOpenD2_inf.exists_notMem_finite (Set.finite_range DS.x_end)
  let z_safe : ℂ := DS.z_patch ⟨x_safe, ball_subset_closedBall hxsafe_open⟩
  have hzsafe_nall : ∀ i : Fin (N + M_oth), z_all i ≠ z_safe := by
    refine Fin.addCases (fun q hEq => ?_) (fun r hEq => ?_)
    · exact hxsafe_nend ⟨q, congrArg Subtype.val (DS.z_inj (by simpa [z_all, z_end, z_safe] using hEq))⟩
    · have h1 : (S_oth r).zCenter = z_safe := by simpa [z_all] using hEq
      have hpt : DS.F_patch.core ⟨x_safe, ball_subset_closedBall hxsafe_open⟩ =
          (S_oth r).D_slot.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ :=
        ((DS.z_props _).2.trans (congrArg ψ_pl h1.symm)).trans (S_oth r).zCenter_props.2.1.symm
      exact (DS.F_range_sub (DS.F_patch.range_core_subset ⟨_, rfl⟩)).2
        (Or.inr (mem_iUnion.mpr ⟨r, Or.inr ((S_oth r).D_slot.disc.range_core_subset ⟨_, hpt.symm⟩)⟩))
  let hits_z : Set ℂ := {z ∈ U_pl | ψ_pl z ∈ range C0.disc.disc.core}
  have hhitsz_fin : hits_z.Finite := by
    refine Set.Finite.of_finite_image ((hC0_hits.1.image C0.disc.disc.core).subset ?_) (hψ_inj.mono fun _ h => h.1)
    rintro _ ⟨z, ⟨hz1, ⟨u, hu⟩⟩, rfl⟩
    have has := (S3.sites.planeInclusion_mem_surface_iff (p181_03a2_rem34_sub_chart S3.sites hz1.2)).mpr
      (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz1.1).le)
    have huS : C0.disc.disc.core u ∈ T6.Φ '' S3.image := hu.symm ▸ mem_image_of_mem _ (mem_image_of_mem _ has)
    exact ⟨u, huS, hu⟩
  have hzall_nhit : ∀ i : Fin (N + M_oth), z_all i ∉ hits_z := by
    refine Fin.addCases (fun q hmem => ?_) (fun r hmem => ?_)
    · have hEq : ψ_pl (z_all (Fin.castAdd M_oth q)) =
          DS.F_patch.core ⟨DS.x_end q, ball_subset_closedBall (DS.x_end_open q)⟩ := by
        simpa [z_all, z_end] using (DS.z_props ⟨DS.x_end q, ball_subset_closedBall (DS.x_end_open q)⟩).2.symm
      exact (DS.F_range_sub (DS.F_patch.range_core_subset ⟨_, rfl⟩)).2 (Or.inl (Or.inr (hEq ▸ hmem.2)))
    · have hEq : ψ_pl (z_all (Fin.natAdd N r)) = (S_oth r).D_slot.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ := by
        simpa [z_all] using (S_oth r).zCenter_props.2.1.symm
      exact Set.disjoint_left.mp (hSoth_disj_C r)
        (Or.inr ((S_oth r).D_slot.disc.range_core_subset ⟨_, hEq.symm⟩)) (hC0_range ▸ hmem.2)
  have hrz_ex : ∃ r_z : ℝ, 0 < r_z ∧
      (∀ i : Fin (N + M_oth), closedBall (z_all i) r_z ⊆ ball (0 : ℂ) 1 ∩ S3.sites.remainingPlane (closedDisk 2)) ∧
      (Pairwise fun i₁ i₂ : Fin (N + M_oth) => Disjoint (closedBall (z_all i₁) r_z) (closedBall (z_all i₂) r_z)) ∧
      (∀ i : Fin (N + M_oth), Disjoint (closedBall (z_all i) r_z) hits_z) ∧
      (∀ i : Fin (N + M_oth), z_safe ∉ closedBall (z_all i) r_z) := by
    have hopen_r2 : IsOpen (ball (0 : ℂ) 1 ∩ S3.sites.remainingPlane (closedDisk 2)) :=
      isOpen_ball.inter (p181_03a2_isOpen_rem2 S3.sites)
    have hper : ∀ i : Fin (N + M_oth), ∃ ri : ℝ, 0 < ri ∧
        closedBall (z_all i) ri ⊆ ball (0 : ℂ) 1 ∩ S3.sites.remainingPlane (closedDisk 2) ∧
        Disjoint (closedBall (z_all i) ri) hits_z ∧
        z_safe ∉ closedBall (z_all i) ri ∧
        ∀ i' : Fin (N + M_oth), i' ≠ i → 2 * ri < dist (z_all i) (z_all i') := fun i => by
      let K_forb : Set ℂ := hits_z ∪ {z_safe} ∪ (fun i' : {i' : Fin (N + M_oth) // i' ≠ i} => z_all i'.1) '' univ
      have hKf_cl : IsClosed K_forb := ((hhitsz_fin.union (finite_singleton _)).union
        ((Set.finite_univ.image _))).isClosed
      have hi_in : z_all i ∈ (ball (0 : ℂ) 1 ∩ S3.sites.remainingPlane (closedDisk 2)) ∩ K_forbᶜ := by
        refine ⟨hzall_rem2 i, ?_⟩
        rintro ((hh | hs) | ⟨⟨i', hne⟩, -, hEq⟩)
        · exact hzall_nhit i hh
        · exact hzsafe_nall i hs
        · exact hne (hzall_inj hEq)
      obtain ⟨ε_i, hεi_pos, hBε⟩ := Metric.isOpen_iff.mp (hopen_r2.inter hKf_cl.isOpen_compl) (z_all i) hi_in
      refine ⟨ε_i / 4, by positivity,
        (closedBall_subset_ball (by linarith)).trans (hBε.trans inter_subset_left),
        disjoint_left.mpr fun z hz hhit => ((hBε (closedBall_subset_ball (by linarith) hz)).2 (Or.inl (Or.inl hhit))),
        fun hs => (hBε (closedBall_subset_ball (by linarith) hs)).2 (Or.inl (Or.inr rfl)),
        fun i' hne => ?_⟩
      by_contra hle; push Not at hle
      have hmem : z_all i' ∈ ball (z_all i) ε_i := by rw [mem_ball, dist_comm]; linarith
      exact (hBε hmem).2 (Or.inr ⟨⟨i', hne⟩, trivial, rfl⟩)
    choose ri hri_pos hri_r2 hri_hit hri_safe hri_sep using hper
    let rads : Finset ℝ := insert 1 (Finset.univ.image ri)
    let r_z : ℝ := rads.min' (Finset.insert_nonempty _ _)
    have hrz_pos : 0 < r_z := by
      rw [Finset.lt_min'_iff]; intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact zero_lt_one
      · rcases Finset.mem_image.mp hx' with ⟨i, _, rfl⟩; exact hri_pos i
    have hrz_le (i : Fin (N + M_oth)) : r_z ≤ ri i :=
      Finset.min'_le rads _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
    refine ⟨r_z, hrz_pos, fun i => (closedBall_subset_closedBall (hrz_le i)).trans (hri_r2 i),
      fun i₁ i₂ hne => disjoint_left.mpr fun z hz1 hz2 => ?_,
      fun i => (hri_hit i).mono_left (closedBall_subset_closedBall (hrz_le i)),
      fun i h => hri_safe i (closedBall_subset_closedBall (hrz_le i) h)⟩
    have hd : dist (z_all i₁) (z_all i₂) ≤ 2 * r_z := by
      calc dist (z_all i₁) (z_all i₂) ≤ dist (z_all i₁) z + dist z (z_all i₂) := dist_triangle _ _ _
        _ = dist z (z_all i₁) + dist z (z_all i₂) := by rw [dist_comm (z_all i₁) z]
        _ ≤ r_z + r_z := add_le_add (mem_closedBall.mp hz1) (mem_closedBall.mp hz2)
        _ = 2 * r_z := by ring
    linarith [hri_sep i₁ i₂ hne.symm, hrz_le i₁]
  obtain ⟨r_z, hrz_pos, hB_rem2, hB_pw, hB_disj_hits, hB_nsafe⟩ := hrz_ex
  have hB_rem34 (i : Fin (N + M_oth)) : closedBall (z_all i) r_z ⊆ U_pl :=
    (hB_rem2 i).trans (inter_subset_inter_right _ (p181_03a2_rem2_sub_rem34 S3.sites))
  -- Step 5: Shrink every `S_oth r` into `ball (S_oth r).zCenter r_z` (`S_oth' r`) and thin every `DS.M0 q` into `ball (z_end q) r_z` (`M1 q`)!
  have hSoth'_ex : ∀ r : Fin M_oth, ∃ S' : P1BStep3UniDualHandleSlot env,
      S'.α_slot = (S_oth r).α_slot ∧
      S'.closedCarrier ⊆ (S_oth r).closedCarrier ∧
      S'.closedCarrier ∩ T6.Φ '' S3.image ⊆ ψ_pl '' ball (z_all (Fin.natAdd N r)) r_z := fun r => by
    have hB_r : closedBall (S_oth r).zCenter r_z ⊆ ball (0 : ℂ) 1 ∩ S3.sites.remainingPlane (closedDisk 2) := by
      simpa [z_all] using hB_rem2 (Fin.natAdd N r)
    obtain ⟨S', hα', hsub', hloc'⟩ := (S_oth r).shrinkIntoBall hrz_pos hB_r
    refine ⟨S', hα', hsub', ?_⟩
    rintro y ⟨hyC | hyD, hyS⟩
    · exact ((S'.hT_UZ hyC).2 (hS3_base hyS)).elim
    · have h1 := hloc' ⟨hyD, hyS⟩
      simpa [z_all, ψ_pl, image_comp] using h1
  choose S_oth' hSoth'_α hSoth'_sub hSoth'_loc using hSoth'_ex
  let K_oth' : Set M := ⋃ r : Fin M_oth, (S_oth' r).closedCarrier
  have hKoth'_sub_orig : K_oth' ⊆ K_oth_orig := iUnion_mono hSoth'_sub
  have hKoth'_cpt : IsCompact K_oth' := isCompact_iUnion fun r => (S_oth' r).isCompact_closedCarrier
  have hM1_ex : ∀ q : Fin N, ∃ M1 : SmoothCap4D (DS.b_m q),
      range M1.disc.framing ⊆ range (DS.M0 q).disc.framing ∧
      M1.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (DS.M0 q).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ u : ClosedD2, M1.disc.core u = (DS.M0 q).disc.core u) ∧
      (∀ u : Euc2, discCoreMap4D M1.disc u = discCoreMap4D (DS.M0 q).disc u) ∧
      Injective M1.disc.framing ∧
      (∀ p : StandardHandle, 2 / 3 ≤ ‖(p.1 : Euc2)‖ →
        M1.disc.framing p ∈ (DS.M0 q).disc.framing '' {p' : StandardHandle | 2 / 3 ≤ ‖(p'.1 : Euc2)‖}) ∧
      range M1.disc.framing ∩ T6.Φ '' S3.image ⊆ ψ_pl '' ball (z_all (Fin.castAdd M_oth q)) r_z := fun q => by
    let U_b : Set ℂ := ball (z_end q) r_z
    have hBq_r2 : closedBall (z_end q) r_z ⊆ ball (0 : ℂ) 1 ∩ S3.sites.remainingPlane (closedDisk 2) := by
      simpa [z_all] using hB_rem2 (Fin.castAdd M_oth q)
    have hBq_r34 : closedBall (z_end q) r_z ⊆ U_pl := by
      simpa [z_all] using hB_rem34 (Fin.castAdd M_oth q)
    have hUb_sub_src : U_b ⊆ S3.sites.planeChartSource := fun z hz =>
      p181_03a2_rem34_sub_chart S3.sites (hBq_r34 (ball_subset_closedBall hz)).2
    have hUb_open_surf : IsOpen (S3.sites.planeInclusion '' U_b) :=
      (S3.sites.diffeoOn_planeInclusion.mono hUb_sub_src).image isOpen_ball
    let K_Srem : Set M := T6.Φ '' (S3.parametrization '' (S3.sites.surface \ S3.sites.planeInclusion '' U_b))
    have hKSrem_cpt : IsCompact K_Srem :=
      ((S3.sites.isCompact_surface.diff hUb_open_surf).image_of_continuousOn
        (S3.continuousOn_parametrization.mono sdiff_subset)).image_of_continuousOn
        (T6.smooth.continuousOn.mono ((image_mono sdiff_subset).trans hS3_W))
    have hCore_Vg : range (DS.M0 q).disc.core ⊆ K_Sremᶜ := by
      rintro _ ⟨w, rfl⟩ ⟨_, ⟨a, ⟨ha_s, ha_nu⟩, rfl⟩, hEq⟩
      have hw0 : (w : Euc2) = 0 := DS.M_core_S_only q w (hEq ▸ mem_image_of_mem _ (mem_image_of_mem _ ha_s))
      let xC : ClosedD2 := ⟨DS.x_end q, ball_subset_closedBall (DS.x_end_open q)⟩
      have hM0_pt : (DS.M0 q).disc.core w = ψ_pl (z_end q) := by
        rw [← discCoreMap4D_eq_core (DS.M0 q).disc w, hw0, DS.M_hit_eq q,
          discCoreMap4D_eq_core DS.F_patch xC, (DS.z_props xC).2]
      have hz_s : S3.sites.planeInclusion (z_end q) ∈ S3.sites.surface :=
        (S3.sites.planeInclusion_mem_surface_iff (hUb_sub_src (mem_ball_self hrz_pos))).mpr
          (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hBq_r2 (mem_closedBall_self hrz_pos.le)).1).le)
      have ha_eq := S3.embeddingOn_parametrization.injOn ha_s hz_s
        (T6.injective (hS3_W (mem_image_of_mem _ ha_s)) (hS3_W (mem_image_of_mem _ hz_s)) (hEq.trans hM0_pt))
      exact ha_nu ⟨z_end q, mem_ball_self hrz_pos, ha_eq.symm⟩
    have hBdy_Vg : range (DS.b_m q).map ⊆ K_Sremᶜ := fun y hy hK =>
      disjoint_left.mp (DS.Δ_V_disj_S q) (Or.inr ((DS.V_seam_props q).2.1 hy))
        (by rcases hK with ⟨_, ⟨a, ⟨ha_s, _⟩, rfl⟩, rfl⟩; exact mem_image_of_mem _ (mem_image_of_mem _ ha_s))
    obtain ⟨M1, hM1_Vg, hM1_sub, hM1_open, hM1_core, hM1_cm, hM1_inj, hM1_col⟩ :=
      p1bStep3_thinNormal_into_open_of_core_and_bdy (DS.M0 q) hKSrem_cpt.isClosed.isOpen_compl hCore_Vg hBdy_Vg
    refine ⟨M1, hM1_sub, hM1_open, hM1_core, hM1_cm, hM1_inj (DS.M0_inj q), hM1_col, ?_⟩
    rintro y ⟨hyM, ⟨_, ⟨a, ha_s, rfl⟩, rfl⟩⟩
    by_contra hnot
    refine hM1_Vg hyM ⟨_, ⟨a, ⟨ha_s, fun ⟨z, hz, hzEq⟩ => hnot ⟨z, by simpa [z_all, U_b] using hz, by simp [ψ_pl, hzEq]⟩⟩, rfl⟩, rfl⟩
  choose M1 hM1_sub hM1_open hM1_core hM1_cm hM1_inj hM1_col hM1_S_loc using hM1_ex
  let K_dual : Set M := ⋃ q : Fin N, (range (DS.Δ0 q).disc.framing ∪ range (M1 q).disc.framing ∪ K_V q)
  have hKdual_cpt : IsCompact K_dual :=
    isCompact_iUnion fun q => ((isCompact_range (DS.Δ0 q).disc.framing.continuous).union
      (isCompact_range (M1 q).disc.framing.continuous)).union (hKV_cpt q)
  have hKdual_sub_av : K_dual ⊆ Ω_pkg \ K_avoid := by
    rintro y hy; obtain ⟨q, hq⟩ := mem_iUnion.mp hy
    refine DS.sp_sub q ?_
    rcases hq with (h1 | h2) | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (hM1_sub q h2))
    · exact Or.inr (hKV_sub q h3)
  have hC0_disj_Kdual : Disjoint (range C0.disc.disc.core) K_dual :=
    Set.disjoint_left.mpr fun _ hC hD => (hKdual_sub_av hD).2 (Or.inl (Or.inr hC))
  have hC0_disj_Koth' : Disjoint (range C0.disc.disc.core) K_oth' :=
    Set.disjoint_left.mpr fun _ hC hO => by
      obtain ⟨r, hr⟩ := mem_iUnion.mp (hKoth'_sub_orig hO)
      exact Set.disjoint_left.mp (hSoth_disj_C r) hr (hC0_range ▸ hC)
  have hKdual_oth_S_loc : (K_dual ∪ K_oth') ∩ T6.Φ '' S3.image ⊆
      ⋃ i : Fin (N + M_oth), ψ_pl '' ball (z_all i) r_z := by
    rintro y ⟨hD | hO, hyS⟩
    · obtain ⟨q, hq⟩ := mem_iUnion.mp hD
      rcases hq with (hΔ | hM) | hV
      · exact (disjoint_left.mp (DS.Δ_V_disj_S q) (Or.inl hΔ) hyS).elim
      · exact mem_iUnion.mpr ⟨Fin.castAdd M_oth q, hM1_S_loc q ⟨hM, hyS⟩⟩
      · exact (disjoint_left.mp (DS.Δ_V_disj_S q) (Or.inr (hKV_sub q hV)) hyS).elim
    · obtain ⟨r, hr⟩ := mem_iUnion.mp hO
      exact mem_iUnion.mpr ⟨Fin.natAdd N r, hSoth'_loc r ⟨hr, hyS⟩⟩
  -- Step 6: Enumerate the `N` hits `y_hit : Fin N → ClosedD2` and pick `N` target points `x_t : Fin N → ClosedD2` on `DS.F_patch`!
  let eHits : Fin N ≃ hC0_hits.1.toFinset := (Fintype.equivFinOfCardEq (by simp [N])).symm
  let y_hit : Fin N → ClosedD2 := fun i => (eHits i).1
  have hyhit_inj : Injective y_hit := fun i₁ i₂ hEq => eHits.injective (Subtype.ext hEq)
  have hyhit_mem : ∀ i : Fin N, C0.disc.disc.core (y_hit i) ∈ T6.Φ '' S3.image := fun i =>
    hC0_hits.1.mem_toFinset.mp (eHits i).2
  have hxt_ex : ∃ x_t : Fin N → ClosedD2,
      Injective x_t ∧
      (∀ i : Fin N, (x_t i : Euc2) ∈ OpenD2) ∧
      (∀ i : Fin N, ∀ j : Fin (N + M_oth), DS.z_patch (x_t i) ∉ closedBall (z_all j) r_z) ∧
      (∀ i : Fin N, DS.F_patch.core (x_t i) ∉ range C0.disc.disc.core) := by
    let B_cl : Set ℂ := ⋃ j : Fin (N + M_oth), closedBall (z_all j) r_z
    have hBcl_cl : IsClosed B_cl := isClosed_iUnion_of_finite fun _ => isClosed_closedBall
    have hxs_in : (⟨x_safe, ball_subset_closedBall hxsafe_open⟩ : ClosedD2) ∈
        {u : ClosedD2 | (u : Euc2) ∈ OpenD2} ∩ DS.z_patch ⁻¹' B_clᶜ := by
      refine ⟨hxsafe_open, fun h => ?_⟩
      rcases mem_iUnion.mp h with ⟨j, hj⟩; exact hB_nsafe j hj
    have hO_xs : IsOpen ({u : ClosedD2 | (u : Euc2) ∈ OpenD2} ∩ DS.z_patch ⁻¹' B_clᶜ) :=
      (isOpen_ball.preimage continuous_subtype_val).inter (hBcl_cl.isOpen_compl.preimage DS.z_cont)
    obtain ⟨δ_s, hδs_pos, hBδs⟩ := Metric.isOpen_iff.mp hO_xs ⟨x_safe, ball_subset_closedBall hxsafe_open⟩ hxs_in
    let S_pts : Set ClosedD2 := {u : ClosedD2 | dist u.1 x_safe < δ_s}
    have hSpts_inf : S_pts.Infinite := by
      let r_l : ℝ := min (δ_s / 2) ((1 - ‖x_safe‖) / 2)
      have hrl_pos : 0 < r_l := lt_min (by positivity) (by have := mem_ball_zero_iff.mp hxsafe_open; linarith)
      let g_l : Ioo (0 : ℝ) r_l → ClosedD2 := fun t => ⟨x_safe + t.1 • WithLp.toLp 2 ![(1 : ℝ), 0],
        mem_closedBall_zero_iff.mpr (by
          have hn1 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc2)‖ = 1 := by
            rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
          calc ‖x_safe + t.1 • WithLp.toLp 2 ![(1 : ℝ), 0]‖
              ≤ ‖x_safe‖ + t.1 * 1 := by
                simpa [norm_smul, Real.norm_of_nonneg t.2.1.le, hn1] using norm_add_le x_safe (t.1 • WithLp.toLp 2 ![(1 : ℝ), 0])
            _ ≤ 1 := by have := min_le_right (δ_s / 2) ((1 - ‖x_safe‖) / 2); linarith [t.2.2, mem_ball_zero_iff.mp hxsafe_open])⟩
      have hgl_inj : Injective g_l := fun a b hEq => Subtype.ext (by
        have h1 := congrArg (fun u : ClosedD2 => (u.1 - x_safe) 0) hEq; simpa [g_l] using h1)
      have hgl_sub : range g_l ⊆ S_pts := by
        rintro _ ⟨t, rfl⟩
        change dist (x_safe + t.1 • WithLp.toLp 2 ![(1 : ℝ), 0]) x_safe < δ_s
        have hn1 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc2)‖ = 1 := by
          rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.1.le, hn1, mul_one]
        exact t.2.2.trans_le ((min_le_left _ _).trans (by linarith))
      have _ : Infinite (Ioo (0 : ℝ) r_l) := (Ioo_infinite hrl_pos).to_subtype
      exact (Set.infinite_range_of_injective hgl_inj).mono hgl_sub
    obtain ⟨T_fin, hT_sub, hT_card⟩ := hSpts_inf.exists_subset_card_eq N
    let eT : Fin N ≃ T_fin := (Fintype.equivFinOfCardEq (by simp [hT_card])).symm
    refine ⟨fun i => (eT i).1, fun i₁ i₂ hEq => eT.injective (Subtype.ext hEq), ?_, ?_, ?_⟩
    · intro i; exact (hBδs (hT_sub (eT i).2)).1
    · intro i j hmem; exact (hBδs (hT_sub (eT i).2)).2 (mem_iUnion.mpr ⟨j, hmem⟩)
    · intro i hCmem
      exact (DS.F_range_sub (DS.F_patch.range_core_subset ⟨_, rfl⟩)).2 (Or.inl (Or.inr hCmem))
  obtain ⟨x_t, hxt_inj, hxt_open, hxt_nB, hxt_nC⟩ := hxt_ex
  -- Step 7: Slide all `N` hits onto `DS.F_patch.core (x_t i)` fixing `Z_sl` and open `O_X1 ⊇ X_forbid`!
  let Z_base : Set M := K_other ∪ closure O_bdy ∪ OG.obstacleWExt
  have hZbase_cl : IsClosed Z_base := (hK_cl.union isClosed_closure).union OG.isClosed_obstacleWExt
  have hZbase_disj_reg : Disjoint (closure Z_base) (T6.Φ '' (S3.parametrization '' S3.sites.regularInterior)) := by
    rw [hZbase_cl.closure_eq]
    refine (hK_disj_reg.union_left (hObdy_disj_S3.mono_right (image_mono (image_mono (by exact fun _ h => h.1.1))))).union_left
      (hObs_disj_W.mono_right (image_mono ((image_mono (by exact fun _ h => h.1.1)).trans hS3_W)))
  let Z_sl : Set M := Z_base ∪ (K_dual ∪ K_oth')
  have hZsl_cl : IsClosed Z_sl := hZbase_cl.union (hKdual_cpt.union hKoth'_cpt).isClosed
  have hZsl_disj_pl : Disjoint (closure Z_sl)
      (T6.Φ '' (S3.parametrization '' (S3.sites.planeInclusion ''
        (U_pl \ ⋃ j : Fin (N + M_oth), closedBall (z_all j) r_z)))) := by
    rw [hZsl_cl.closure_eq, disjoint_union_left]
    refine ⟨(hZbase_disj_reg.mono_left subset_closure).mono_right (image_mono (image_mono (by
      rintro _ ⟨z, ⟨hz, _⟩, rfl⟩; exact p181_03a2_planeInclusion_mem_regInt S3 hz))), ?_⟩
    rw [disjoint_left]; rintro y hyDO ⟨_, ⟨_, ⟨z, ⟨hz, hznB⟩, rfl⟩, rfl⟩, rfl⟩
    have hyS : ψ_pl z ∈ T6.Φ '' S3.image :=
      mem_image_of_mem _ (mem_image_of_mem _ (p181_03a2_planeInclusion_mem_regInt S3 hz).1.1)
    obtain ⟨j, z', hz'B, hEq⟩ := mem_iUnion.mp (hKdual_oth_S_loc ⟨hyDO, hyS⟩)
    have hzz' := hψ_inj (hB_rem34 j (ball_subset_closedBall hz'B)) hz hEq
    exact hznB (mem_iUnion.mpr ⟨j, hzz' ▸ ball_subset_closedBall hz'B⟩)
  have hZsl_disj_tor : ∀ p ∈ S3.sites.sites, Disjoint (closure Z_sl)
      (T6.Φ '' (S3.parametrization '' (S3.sites.torusInclusion p ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))) := fun p hp => by
    rw [hZsl_cl.closure_eq, disjoint_union_left]
    refine ⟨(hZbase_disj_reg.mono_left subset_closure).mono_right (image_mono (image_mono (by
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact p181_03a2_torusInclusion_mem_regInt S3 hp hw))), ?_⟩
    rw [disjoint_left]; rintro y hyDO ⟨_, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    have hreg := p181_03a2_torusInclusion_mem_regInt S3 hp hw
    have hyS : T6.Φ (S3.parametrization (S3.sites.torusInclusion p (torusParam w))) ∈ T6.Φ '' S3.image :=
      mem_image_of_mem _ (mem_image_of_mem _ hreg.1.1)
    obtain ⟨j, z', hz'B, hEq⟩ := mem_iUnion.mp (hKdual_oth_S_loc ⟨hyDO, hyS⟩)
    have hz'_r2 := hB_rem2 j (ball_subset_closedBall hz'B)
    have hz'_s := (p181_03a2_planeInclusion_mem_regInt S3 (hB_rem34 j (ball_subset_closedBall hz'B))).1.1
    have h2 := S3.embeddingOn_parametrization.injOn hz'_s hreg.1.1
      (T6.injective (hS3_W (mem_image_of_mem _ hz'_s)) (hS3_W (mem_image_of_mem _ hreg.1.1)) hEq)
    exact p181_03a2_rem2_disj_torus S3.sites hz'_r2.2 hp hw h2
  have hSlideLoop : ∀ k : ℕ, k ≤ N →
      ∃ (Φ_k : SmoothDiffeo4D M) (C_k : SmoothCap4D C0.b) (O_Xk : Set M),
        IsOpen O_Xk ∧ X_forbid ⊆ O_Xk ∧
        (∀ x ∉ T6.Φ '' T6.W, Φ_k x = x) ∧
        (∀ x ∈ Z_sl, Φ_k x = x) ∧
        (∀ x ∈ O_Xk, Φ_k x = x) ∧
        range C_k.disc.core = Φ_k '' range C0.disc.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C_k.disc u = Φ_k (discCoreMap4D C0.disc.disc u)) ∧
        P1BStep2GenericCap P.orient C_k ∧
        discSelfInterSignSum P.orient C_k.disc = 0 ∧
        ((C_k.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C0.disc.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        P1BStep2GoodSurfaceHits P.orient C_k S3 T6.Φ ∧
        {u : ClosedD2 | C_k.disc.core u ∈ T6.Φ '' S3.image} = {u : ClosedD2 | C0.disc.disc.core u ∈ T6.Φ '' S3.image} ∧
        (∀ i : Fin N, i.1 < k → C_k.disc.core (y_hit i) = DS.F_patch.core (x_t i)) ∧
        (∀ i : Fin N, k ≤ i.1 → C_k.disc.core (y_hit i) = C0.disc.disc.core (y_hit i)) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨SmoothDiffeo4D.refl M, C0.disc, univ, isOpen_univ, subset_univ _,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        by change range C0.disc.disc.core = id '' range C0.disc.disc.core; simp,
        fun _ => rfl, hC0_gen, C0.balanced, EventuallyEq.rfl, hC0_hits, rfl,
        fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩
    | succ k ih =>
      intro hkle
      obtain ⟨Φ_k, C_k, O_Xk, hOXk_o, hX_OXk, hΦk_out, hΦk_Z, hΦk_OXk, hCok, hCok_pt, hGenk, hsik, hgk, hGoodk, hSetk,
          hDonek, hRemk⟩ := ih (Nat.le_of_succ_le hkle)
      let idx : Fin N := ⟨k, hkle⟩
      have hC_idx_S : C_k.disc.core (y_hit idx) ∈ T6.Φ '' S3.image := by
        rw [hRemk idx le_rfl]; exact hyhit_mem idx
      obtain ⟨hy_open, hy_uniq, x₀, hx₀_reg, hx₀_eq, hx₀_sign⟩ := hGoodk.2 (y_hit idx) hC_idx_S
      let q_tgt : M := DS.F_patch.core (x_t idx)
      let z_tgt : ℂ := DS.z_patch (x_t idx)
      have hqtgt_eq : q_tgt = ψ_pl z_tgt := (DS.z_props (x_t idx)).2
      let X_forb : Set M := X_forbid ∪ ((range C_k.disc.core ∩ T6.Φ '' S3.image) \ {C_k.disc.core (y_hit idx)})
      have hXf_fin : X_forb.Finite := hX_fin.union ((hGoodk.1.image C_k.disc.core |>.subset (by
        rintro _ ⟨⟨u, rfl⟩, huS⟩; exact ⟨u, huS, rfl⟩)).subset sdiff_subset)
      have hp_nX : T6.Φ (S3.parametrization x₀) ∉ X_forb := by
        rintro (h1 | ⟨_, h2⟩)
        · exact Set.disjoint_left.mp hK_disj_reg (hX_sub_K h1) ⟨_, ⟨x₀, hx₀_reg, rfl⟩, rfl⟩
        · exact h2 hx₀_eq
      have hq_nX : q_tgt ∉ X_forb := by
        rintro (h1 | ⟨⟨⟨u, huEq⟩, huS⟩, _⟩)
        · exact (DS.F_range_sub (DS.F_patch.range_core_subset ⟨_, rfl⟩)).2 (Or.inl (Or.inl (Or.inl (hX_sub_K h1))))
        · have hu_mem : u ∈ hC0_hits.1.toFinset := by
            rw [hC0_hits.1.mem_toFinset]
            have h1 : u ∈ {v : ClosedD2 | C_k.disc.core v ∈ T6.Φ '' S3.image} := by
              change C_k.disc.core u ∈ T6.Φ '' S3.image; rw [huEq]; exact huS
            rwa [hSetk] at h1
          let j : Fin N := eHits.symm ⟨u, hu_mem⟩
          have hj_u : y_hit j = u := congrArg Subtype.val (eHits.apply_symm_apply ⟨u, hu_mem⟩)
          have hqt_u : C_k.disc.core (y_hit j) = q_tgt := hj_u ▸ huEq
          by_cases hjk : j.1 < k
          · rw [hDonek j hjk] at hqt_u
            have hxj : x_t j = x_t idx := (Prod.mk.inj (DS.F_inj hqt_u)).1
            exact (Nat.ne_of_lt hjk) (congrArg Fin.val (hxt_inj hxj))
          · rw [hRemk j (not_lt.mp hjk)] at hqt_u
            exact hxt_nC idx ⟨y_hit j, hqt_u⟩
      have hStep : ∃ (Φ_s : SmoothDiffeo4D M) (C_s : SmoothCap4D C0.b) (O_X : Set M),
          IsOpen O_X ∧ X_forb ⊆ O_X ∧
          (∀ x ∉ T6.Φ '' T6.W, Φ_s x = x) ∧ (∀ x ∈ Z_sl, Φ_s x = x) ∧ (∀ x ∈ O_X, Φ_s x = x) ∧
          Φ_s (T6.Φ (S3.parametrization x₀)) = q_tgt ∧
          range C_s.disc.core = Φ_s '' range C_k.disc.core ∧
          (∀ u : Euc2, discCoreMap4D C_s.disc u = Φ_s (discCoreMap4D C_k.disc u)) ∧
          range C_s.disc.core ∩ T6.Φ '' S3.image = ((range C_k.disc.core ∩ T6.Φ '' S3.image) \ {T6.Φ (S3.parametrization x₀)}) ∪ {q_tgt} ∧
          P1BStep2GenericCap P.orient C_s ∧
          discSelfInterSignSum P.orient C_s.disc = discSelfInterSignSum P.orient C_k.disc ∧
          ((C_s.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
            (C_k.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
          (∀ u₀ ∈ ClosedD2, discCoreMap4D C_k.disc u₀ = T6.Φ (S3.parametrization x₀) →
            p1bStep2_surfaceOrientedSign4D P.orient S3 T6.Φ (discCoreMap4D C_s.disc) u₀ (S3.sites.planeInclusion z_tgt) =
              p1bStep2_surfaceOrientedSign4D P.orient S3 T6.Φ (discCoreMap4D C_k.disc) u₀ x₀) := by
        by_cases hpl : ∃ z₀ ∈ U_pl, S3.sites.planeInclusion z₀ = x₀
        · obtain ⟨z₀, ⟨hz₀_b, hz₀_r⟩, rfl⟩ := hpl
          have hz₀_nB : ∀ j : Fin (N + M_oth), z₀ ∉ closedBall (z_all j) r_z := fun j hm => by
            have h1 : ψ_pl z₀ = C0.disc.disc.core (y_hit idx) := hx₀_eq.trans (hRemk idx le_rfl)
            exact disjoint_left.mp (hB_disj_hits j) hm ⟨⟨hz₀_b, hz₀_r⟩, ⟨y_hit idx, h1.symm⟩⟩
          obtain ⟨Φ_s, C_s, O_X, hOX_o, hX_OX, hΦs_out, hΦs_Z, hΦs_OX, hΦsp, _, _, hCos, hCos_pt,
              hHits, hGens, hsis, hgs, hsgns⟩ :=
            p1bStep3_slide_plane_avoiding_balls P.orient C_k S3 T6.openW T6.smooth T6.injective T6.regular hS3_W
              z_all hrz_pos hB_rem34 hB_pw hz₀_b (DS.z_props (x_t idx)).1.1 hz₀_r
              (p181_03a2_rem2_sub_rem34 S3.sites (DS.z_props (x_t idx)).1.2) hz₀_nB (hxt_nB idx)
              T6.openV (image_mono hS3_W) hObdy_o hC0_bdy
              (subset_closure.trans (subset_union_right.trans (subset_union_left.trans subset_union_left)))
              (subset_union_right.trans subset_union_left)
              hXf_fin hZsl_disj_pl (hx₀_eq ▸ ⟨mem_range_self _, hC_idx_S⟩)
              (hx₀_eq ▸ subset_union_right) hp_nX (by change ψ_pl z_tgt ∉ X_forb; rwa [← hqtgt_eq]) hGenk
          exact ⟨Φ_s, C_s, O_X, hOX_o, hX_OX, hΦs_out, hΦs_Z, hΦs_OX, hqtgt_eq.symm ▸ hΦsp,
            hCos, hCos_pt, hqtgt_eq.symm ▸ hHits, hGens, hsis, hgs, hsgns⟩
        · have htor : ∃ p ∈ S3.sites.sites, ∃ w₀ ∈ openUnitSquare \ punctureDisk.openDisk,
              S3.sites.torusInclusion p (torusParam w₀) = x₀ := by
            rcases S3.sites.mem_surface_iff.mp hx₀_reg.1.1 with ⟨z, hz, rfl⟩ | ⟨p, hp, t, ht, rfl⟩
            · exfalso
              have hz_lt : ‖z‖ < 1 := (S3.sites.planeInclusion_mem_interior_iff (S3.sites.puncturedDisk_subset_chart hz)).mp hx₀_reg.1
              have hz_rem : z ∈ S3.sites.remainingPlane (closedDisk (3 / 4)) := by
                rw [S3.sites.remainingPlane_iff]; intro q hq hm
                linarith [S3.sites.mem_puncturedPlane_iff.mp hz.2 q hq, closedDisk_mem.mp hm]
              exact hpl ⟨z, ⟨mem_ball_zero_iff.mpr hz_lt, hz_rem⟩, rfl⟩
            · have ht_nax : t ∉ axes :=
                (S3.sites.torusInclusion_axisCircles hp (puncturedTorus_subset_chart ht)).not.mp hx₀_reg.2
              have ht_mem : t ∈ torusParam '' (openUnitSquare \ punctureDisk.openDisk) := by
                rw [puncturedTorus_openUnitSquare]; exact ⟨ht, ht_nax⟩
              obtain ⟨w₀, hw₀, rfl⟩ := ht_mem
              exact ⟨p, hp, w₀, hw₀, rfl⟩
          obtain ⟨p, hp, w₀, hw₀, rfl⟩ := htor
          have hOpenSq_conv : Convex ℝ openUnitSquare := by
            intro x hx y hy a b ha hb hab
            simp only [openUnitSquare, mem_ofPred_eq, mem_Ioo, Complex.add_re, Complex.add_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, add_zero] at hx hy ⊢
            have h1 := lt_min hx.1.1 hy.1.1; have h2 := max_lt hx.1.2 hy.1.2
            have h3 := lt_min hx.2.1 hy.2.1; have h4 := max_lt hx.2.2 hy.2.2
            exact ⟨⟨by nlinarith [min_le_left x.re y.re, min_le_right x.re y.re],
                    by nlinarith [le_max_left x.re y.re, le_max_right x.re y.re]⟩,
                   ⟨by nlinarith [min_le_left x.im y.im, min_le_right x.im y.im],
                    by nlinarith [le_max_left x.im y.im, le_max_right x.im y.im]⟩⟩
          have hSeam_sq : punctureDisk.parametrize '' unitCircleSet ⊆ openUnitSquare := by
            rintro _ ⟨θ, hθ, rfl⟩
            exact punctureDisk_mem_openUnitSquare ((mem_unitCircleSet.mp hθ).le.trans (by norm_num))
          have hpq_ne : T6.Φ (S3.parametrization (S3.sites.torusInclusion p (torusParam w₀))) ≠ q_tgt := fun hEq => by
            have hzs := (p181_03a2_planeInclusion_mem_regInt S3
              ⟨(DS.z_props (x_t idx)).1.1, p181_03a2_rem2_sub_rem34 S3.sites (DS.z_props (x_t idx)).1.2⟩).1.1
            have h1 := T6.injective (hS3_W (mem_image_of_mem _ hx₀_reg.1.1))
              (hS3_W (mem_image_of_mem _ hzs)) (hEq.trans hqtgt_eq)
            have h2 := S3.embeddingOn_parametrization.injOn hx₀_reg.1.1 hzs h1
            have hw₀_nh : w₀ ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2) :=
              ⟨hw₀.1, fun ⟨a, ha, haEq⟩ => hw₀.2 ⟨a, mem_ball_zero_iff.mpr (by linarith [closedDisk_mem.mp ha]), haEq⟩⟩
            exact p181_03a2_rem2_disj_torus S3.sites (DS.z_props (x_t idx)).1.2 hp hw₀_nh h2.symm
          obtain ⟨θ₀, Φ₁, C₁, O_X1, hθ₀_unit, hmid_nX1, hOX1_o, hX1_OX1, hΦ₁_out, hΦ₁_Z, hΦ₁_OX1, hΦ₁p,
              _, _, hCo₁, hCo₁_pt, hHit₁, hdp₁, htr₁, hnt₁, hsi₁, hgerm₁, hsign₁⟩ :=
            p1bStep2_slide_torus_to_seam P.orient C_k S3 T6.openW T6.smooth T6.injective T6.regular hS3_W hp
              ((isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im))
              hOpenSq_conv Subset.rfl hSeam_sq hw₀.1 hw₀.2
              T6.openV (image_mono hS3_W) hObdy_o hC0_bdy
              (subset_closure.trans (subset_union_right.trans (subset_union_left.trans subset_union_left)))
              (subset_union_right.trans subset_union_left)
              (hXf_fin.union (finite_singleton q_tgt)) (hZsl_disj_tor p hp)
              (hx₀_eq ▸ ⟨mem_range_self _, hC_idx_S⟩) (hx₀_eq ▸ subset_union_right.trans subset_union_left)
              (fun h => h.elim hp_nX hpq_ne) hGenk.dp_open hGenk.transverse hGenk.no_triple
          have hdp_fin₁ : {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ C₁.disc.core q.1 = C₁.disc.core q.2}.Finite := by
            refine hGenk.dp_fin.subset fun q ⟨hne, hEq⟩ => ⟨hne, ?_⟩
            have hpt (u : ClosedD2) : C₁.disc.core u = Φ₁ (C_k.disc.core u) := by
              rw [← discCoreMap4D_eq_core C₁.disc u, hCo₁_pt u.1, discCoreMap4D_eq_core C_k.disc u]
            rw [hpt q.1, hpt q.2] at hEq; exact Φ₁.injective hEq
          let z_mid : ℂ := p.parametrize θ₀
          have hzmid_b : z_mid ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr
            (S3.sites.norm_parametrize_lt_one hp (openSeamAnnulus_closedSeamAnnulus (unitCircle_subset_openSeamAnnulus hθ₀_unit)))
          have hzmid_r : z_mid ∈ S3.sites.remainingPlane (closedDisk (3 / 4)) := by
            have hpd := S3.sites.circle_mem_puncturedDisk hp hθ₀_unit
            rw [S3.sites.remainingPlane_iff]; intro q hq hm
            linarith [S3.sites.mem_puncturedPlane_iff.mp hpd.2 q hq, closedDisk_mem.mp hm]
          have hzmid_nB : ∀ j : Fin (N + M_oth), z_mid ∉ closedBall (z_all j) r_z := fun j hm => by
            have hr2 := (hB_rem2 j hm).2
            exact S3.sites.remainingPlane_iff.mp hr2 p hp (by
              rw [ScaledDisk.op_parametrize]; exact closedDisk_mem.mpr (by rw [mem_unitCircleSet.mp hθ₀_unit]; norm_num))
          let mid_pt : M := ψ_pl z_mid
          have hOther₁ : (range C₁.disc.core ∩ T6.Φ '' S3.image) \ {mid_pt} ⊆ X_forb := by
            rw [hHit₁]; rintro y ⟨(hy | rfl), hne⟩
            · exact Or.inr (hx₀_eq ▸ hy)
            · exact (hne rfl).elim
          obtain ⟨Φ₂, C₂, O_X2, hOX2_o, hX_OX2, hΦ₂_out, hΦ₂_Z, hΦ₂_OX2, hΦ₂p, _, _, hCo₂, hCo₂_pt,
              hHit₂, hGen₂, hsi₂, hgerm₂, hsign₂⟩ :=
            p1bStep3_slide_plane_avoiding_balls P.orient C₁ S3 T6.openW T6.smooth T6.injective T6.regular hS3_W
              z_all hrz_pos hB_rem34 hB_pw hzmid_b (DS.z_props (x_t idx)).1.1 hzmid_r
              (p181_03a2_rem2_sub_rem34 S3.sites (DS.z_props (x_t idx)).1.2) hzmid_nB (hxt_nB idx)
              T6.openV (image_mono hS3_W) hObdy_o hC0_bdy
              (subset_closure.trans (subset_union_right.trans (subset_union_left.trans subset_union_left)))
              (subset_union_right.trans subset_union_left)
              hXf_fin hZsl_disj_pl (by rw [hHit₁]; exact Or.inr rfl) hOther₁
              (fun h => hmid_nX1 (Or.inl h)) (by change ψ_pl z_tgt ∉ X_forb; rwa [← hqtgt_eq]) ⟨hdp₁, htr₁, hnt₁, hdp_fin₁⟩
          refine ⟨Φ₁.trans Φ₂, C₂, O_X1 ∩ O_X2, hOX1_o.inter hOX2_o,
            subset_inter (subset_union_left.trans hX1_OX1) hX_OX2,
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_out x hx, hΦ₂_out x hx],
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_Z x hx, hΦ₂_Z x hx],
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_OX1 x hx.1, hΦ₂_OX2 x hx.2],
            by change Φ₂ (Φ₁ _) = q_tgt; rw [hΦ₁p, hΦ₂p, hqtgt_eq],
            by rw [hCo₂, hCo₁, ← image_comp]; rfl,
            fun u => by change discCoreMap4D C₂.disc u = Φ₂ (Φ₁ (discCoreMap4D C_k.disc u)); rw [hCo₂_pt u, hCo₁_pt u],
            ?_, hGen₂, hsi₂.trans hsi₁, hgerm₂.trans hgerm₁, fun u₀ hu₀ hCu₀ => ?_⟩
          · rw [hHit₂, hHit₁, show T6.Φ (S3.parametrization (S3.sites.planeInclusion (DS.z_patch (x_t idx)))) = q_tgt from hqtgt_eq.symm]
            ext y; simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]
            constructor
            · rintro (⟨(⟨hy, hnp⟩ | rfl), hnm⟩ | rfl)
              · exact Or.inl ⟨hy, hnp⟩
              · exact (hnm rfl).elim
              · exact Or.inr rfl
            · rintro (⟨hy, hnp⟩ | rfl)
              · exact Or.inl ⟨Or.inl ⟨hy, hnp⟩, fun h => hmid_nX1 (Or.inl (Or.inr (by
                  change mid_pt ∈ (range C_k.disc.core ∩ T6.Φ '' S3.image) \ {C_k.disc.core (y_hit idx)}
                  dsimp only [mid_pt, ψ_pl]; rw [← hx₀_eq, ← h]; exact ⟨hy, hnp⟩)))⟩
              · exact Or.inr rfl
          · have hC₁u₀ : discCoreMap4D C₁.disc u₀ = mid_pt := by rw [hCo₁_pt u₀, hCu₀, hΦ₁p]
            exact (hsign₂ u₀ hu₀ hC₁u₀).trans (hsign₁ u₀ hu₀ hCu₀)
      obtain ⟨Φ_s, C_s, O_X, hOX_o, hX_OX, hΦs_out, hΦs_Z, hΦs_OX, hΦsp, hCos, hCos_pt,
          hHits, hGens, hsis, hgs, hsgns⟩ := hStep
      have hCore_s (u : ClosedD2) : C_s.disc.core u = Φ_s (C_k.disc.core u) := by
        rw [← discCoreMap4D_eq_core C_s.disc u, hCos_pt u.1, discCoreMap4D_eq_core C_k.disc u]
      have hSet_s : {u : ClosedD2 | C_s.disc.core u ∈ T6.Φ '' S3.image} =
          {u : ClosedD2 | C_k.disc.core u ∈ T6.Φ '' S3.image} := by
        ext u; simp only [Set.mem_ofPred_eq]; constructor
        · intro huS
          have hmem : C_s.disc.core u ∈ range C_s.disc.core ∩ T6.Φ '' S3.image := ⟨mem_range_self u, huS⟩
          rw [hHits] at hmem
          rcases hmem with ⟨⟨hCk, hS⟩, hne⟩ | hEq
          · have hfix : Φ_s (C_s.disc.core u) = C_s.disc.core u :=
              hΦs_OX _ (hX_OX (Or.inr ⟨⟨hCk, hS⟩, hx₀_eq ▸ hne⟩))
            exact (Φ_s.injective ((hCore_s u).symm.trans hfix.symm)).symm ▸ hS
          · exact (Φ_s.injective ((hCore_s u).symm.trans (hEq.trans hΦsp.symm))).symm ▸ (hx₀_eq ▸ hC_idx_S)
        · intro huS
          by_cases hu_eq : u = y_hit idx
          · subst hu_eq; rw [hCore_s, ← hx₀_eq, hΦsp, hqtgt_eq]
            have hz := (DS.z_props (x_t idx)).1
            exact mem_image_of_mem _ (mem_image_of_mem _
              (p181_03a2_planeInclusion_mem_regInt S3 ⟨hz.1, p181_03a2_rem2_sub_rem34 S3.sites hz.2⟩).1.1)
          · have hne : C_k.disc.core u ≠ T6.Φ (S3.parametrization x₀) := fun h => hu_eq (hy_uniq u (h.trans hx₀_eq))
            rw [hCore_s, hΦs_OX _ (hX_OX (Or.inr ⟨⟨mem_range_self u, huS⟩, hx₀_eq ▸ hne⟩))]; exact huS
      have hGood_s : P1BStep2GoodSurfaceHits P.orient C_s S3 T6.Φ := by
        refine ⟨hSet_s.symm ▸ hGoodk.1, fun u huS => ?_⟩
        have huSk : C_k.disc.core u ∈ T6.Φ '' S3.image := by
          change u ∈ {v : ClosedD2 | C_k.disc.core v ∈ T6.Φ '' S3.image}; rw [← hSet_s]; exact huS
        obtain ⟨hu_open, hu_uniq, xu, hxu_reg, hxu_eq, hxu_sign⟩ := hGoodk.2 u huSk
        have hu_uniq_s : ∀ v : ClosedD2, C_s.disc.core v = C_s.disc.core u → v = u := fun v hv =>
          hu_uniq v (Φ_s.injective ((hCore_s v).symm.trans (hv.trans (hCore_s u))))
        by_cases hu_eq : u = y_hit idx
        · subst hu_eq
          have hz := (DS.z_props (x_t idx)).1
          have hz_reg := p181_03a2_planeInclusion_mem_regInt S3 ⟨hz.1, p181_03a2_rem2_sub_rem34 S3.sites hz.2⟩
          refine ⟨hu_open, hu_uniq_s, S3.sites.planeInclusion z_tgt, hz_reg,
            hqtgt_eq.symm.trans (hΦsp.symm.trans (by rw [hx₀_eq, hCore_s])), ?_⟩
          rw [hsgns (y_hit idx).1 (y_hit idx).2 (by rw [discCoreMap4D_eq_core C_k.disc, hx₀_eq])]; exact hx₀_sign
        · have hne : C_k.disc.core u ≠ C_k.disc.core (y_hit idx) := fun h => hu_eq (hy_uniq u h)
          have hmemO : C_k.disc.core u ∈ O_X := hX_OX (Or.inr ⟨⟨mem_range_self u, huSk⟩, hne⟩)
          have hfix : C_s.disc.core u = C_k.disc.core u := (hCore_s u).trans (hΦs_OX _ hmemO)
          have hev : discCoreMap4D C_s.disc =ᶠ[𝓝 u.1] discCoreMap4D C_k.disc := by
            have hcont : ContinuousAt (discCoreMap4D C_k.disc) u.1 :=
              (C_k.disc.contMDiff_extMap.continuous.comp
                (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))).continuousAt
            filter_upwards [hcont.eventually (hOX_o.mem_nhds (discCoreMap4D_eq_core C_k.disc u ▸ hmemO))] with v hv
            rw [hCos_pt v, hΦs_OX _ hv]
          refine ⟨hu_open, hu_uniq_s, xu, hxu_reg, hxu_eq.trans hfix.symm, ?_⟩
          rw [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen P.orient S3 T6.Φ _ hev]; exact hxu_sign
      refine ⟨Φ_k.trans Φ_s, C_s, O_Xk ∩ O_X, hOXk_o.inter hOX_o,
        subset_inter hX_OXk (subset_union_left.trans hX_OX),
        fun x hx => by change Φ_s (Φ_k x) = x; rw [hΦk_out x hx, hΦs_out x hx],
        fun x hx => by change Φ_s (Φ_k x) = x; rw [hΦk_Z x hx, hΦs_Z x hx],
        fun x hx => by change Φ_s (Φ_k x) = x; rw [hΦk_OXk x hx.1, hΦs_OX x hx.2],
        by rw [hCos, hCok, ← image_comp]; rfl,
        fun u => by change discCoreMap4D C_s.disc u = Φ_s (Φ_k (discCoreMap4D C0.disc.disc u)); rw [hCos_pt u, hCok_pt u],
        hGens, hsis.trans hsik, hgs.trans hgk, hGood_s, hSet_s.trans hSetk, ?_, ?_⟩
      · intro i hi
        by_cases hik : i.1 < k
        · have hne : C_k.disc.core (y_hit i) ≠ C_k.disc.core (y_hit idx) := fun h =>
            (Nat.ne_of_lt hik) (congrArg Fin.val (hyhit_inj (hy_uniq (y_hit i) h)))
          have hiS : C_k.disc.core (y_hit i) ∈ T6.Φ '' S3.image := by
            change y_hit i ∈ {v : ClosedD2 | C_k.disc.core v ∈ T6.Φ '' S3.image}; rw [hSetk]; exact hyhit_mem i
          rw [hCore_s, hΦs_OX _ (hX_OX (Or.inr ⟨⟨mem_range_self _, hiS⟩, hne⟩)), hDonek i hik]
        · have hi_eq : i = idx := Fin.ext (show i.1 = k by omega)
          subst hi_eq; rw [hCore_s, ← hx₀_eq, hΦsp]
      · intro i hi
        have hne_i : i ≠ idx := fun h => by have hv := congrArg Fin.val h; dsimp [idx] at hv; omega
        have hne : C_k.disc.core (y_hit i) ≠ C_k.disc.core (y_hit idx) := fun h =>
          hne_i (hyhit_inj (hy_uniq (y_hit i) h))
        have hiS : C_k.disc.core (y_hit i) ∈ T6.Φ '' S3.image := by
          change y_hit i ∈ {v : ClosedD2 | C_k.disc.core v ∈ T6.Φ '' S3.image}; rw [hSetk]; exact hyhit_mem i
        rw [hCore_s, hΦs_OX _ (hX_OX (Or.inr ⟨⟨mem_range_self _, hiS⟩, hne⟩)), hRemk i (Nat.le_of_succ_le hi)]
  obtain ⟨Φ_sl, C_sl_cap, O_X1, hOX1_o, hX_OX1, hΦsl_out, hΦsl_Z, hΦsl_OX1, hCosl, hCosl_pt,
      hGensl, hsisl, hgsl, hGoodsl, hSetsl, hDonesl, _⟩ := hSlideLoop N le_rfl
  let C_slid : SwarmLevel4OutletDisk P.orient OG.obstacleWExt g_C ψ_C D_oC U_modC :=
    { b := C0.b, disc := C_sl_cap, dp_open := hGensl.dp_open, transverse := hGensl.transverse,
      no_triple := hGensl.no_triple, balanced := hsisl, collar := C0.collar.trans hgsl.symm,
      D_diffeo := C0.D_diffeo, D_germ := C0.D_germ, model_open := C0.model_open, model_disk := C0.model_disk }
  have hCsl_core : ∀ u : ClosedD2, C_slid.disc.disc.core u = Φ_sl (C.disc.disc.core u) := fun u => by
    rw [← discCoreMap4D_eq_core C_sl_cap.disc u, hCosl_pt u.1, hC0_cm, discCoreMap4D_eq_core C.disc.disc u]
  have hCsl_cm : ∀ u : Euc2, discCoreMap4D C_slid.disc.disc u = Φ_sl (discCoreMap4D C.disc.disc u) := fun u => by
    rw [hCosl_pt u, hC0_cm]
  have hCsl_disj_Kdual : Disjoint (range C_slid.disc.disc.core) K_dual := by
    rw [show range C_slid.disc.disc.core = Φ_sl '' range C0.disc.disc.core from hCosl, Set.disjoint_left]
    rintro _ ⟨y, hyC, rfl⟩ hyD
    exact Set.disjoint_left.mp hC0_disj_Kdual hyC ((Φ_sl.injective (hΦsl_Z _ (Or.inr (Or.inl hyD))).symm) ▸ hyD)
  have hCsl_disj_Koth' : Disjoint (range C_slid.disc.disc.core) K_oth' := by
    rw [show range C_slid.disc.disc.core = Φ_sl '' range C0.disc.disc.core from hCosl, Set.disjoint_left]
    rintro _ ⟨y, hyC, rfl⟩ hyO
    exact Set.disjoint_left.mp hC0_disj_Koth' hyC ((Φ_sl.injective (hΦsl_Z _ (Or.inr (Or.inr hyO))).symm) ▸ hyO)
  have hCsl_hit_S : ∀ i : Fin N, C_slid.disc.disc.core (y_hit i) ∈ T6.Φ '' S3.image := fun i => by
    change y_hit i ∈ {u : ClosedD2 | C_sl_cap.disc.core u ∈ T6.Φ '' S3.image}; rw [hSetsl]; exact hyhit_mem i
  have hCsl_transv_F : ∀ i : Fin N,
      manifoldTransverseSign4D P.orient (discCoreMap4D C_slid.disc.disc) (discCoreMap4D DS.F_patch)
        (y_hit i).1 (x_t i).1 ≠ 0 := fun i => by
    obtain ⟨_, _, xi, hxi_reg, hxi_eq, hxi_sign⟩ := hGoodsl.2 (y_hit i) (hCsl_hit_S i)
    have hz := (DS.z_props (x_t i)).1
    have hz_src := p181_03a2_rem34_sub_chart S3.sites (p181_03a2_rem2_sub_rem34 S3.sites hz.2)
    have hz_s := (p181_03a2_planeInclusion_mem_regInt S3 ⟨hz.1, p181_03a2_rem2_sub_rem34 S3.sites hz.2⟩).1.1
    have hxi_eq_z : xi = S3.sites.planeInclusion (DS.z_patch (x_t i)) :=
      S3.embeddingOn_parametrization.injOn hxi_reg.1.1 hz_s
        (T6.injective (hS3_W (mem_image_of_mem _ hxi_reg.1.1)) (hS3_W (mem_image_of_mem _ hz_s))
          (hxi_eq.trans ((hDonesl i i.2).trans (DS.z_props (x_t i)).2)))
    rw [hxi_eq_z, p1bStep2_surfaceOrientedSign4D_plane P.orient S3 T6.Φ _ _ hz_src] at hxi_sign
    have hEq_pt : discCoreMap4D C_sl_cap.disc (y_hit i).1 = discCoreMap4D DS.F_patch (x_t i).1 := by
      rw [discCoreMap4D_eq_core C_sl_cap.disc, discCoreMap4D_eq_core DS.F_patch]; exact hDonesl i i.2
    exact DS.F_transv_of_plane (discCoreMap4D C_sl_cap.disc) (y_hit i).1 (x_t i).1 (hxt_open i) hEq_pt hxi_sign
  -- Step 8: Eliminate all `N` hits on `DS.F_patch` via `p1bStep3_sub1E_eliminate_crossing_coreLoc` + restore collar germ!
  have hF_cpt : IsCompact (range DS.F_patch.core) := isCompact_range DS.F_patch.core.continuous
  have hFfr_cpt : IsCompact (range DS.F_patch.framing) := isCompact_range DS.F_patch.framing.continuous
  have hF_core_S3 : range DS.F_patch.core ⊆ T6.Φ '' S3.image := by
    rintro _ ⟨x, rfl⟩; rw [(DS.z_props x).2]; have hz := (DS.z_props x).1
    exact mem_image_of_mem _ (mem_image_of_mem _
      (p181_03a2_planeInclusion_mem_regInt S3 ⟨hz.1, p181_03a2_rem2_sub_rem34 S3.sites hz.2⟩).1.1)
  have hCsl_bdy_sub : C_slid.disc.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ = 1} ⊆
      (K_dual ∪ range DS.F_patch.core)ᶜ := by
    rintro _ ⟨u, hu1, rfl⟩ (hD | hF)
    · exact Set.disjoint_left.mp hCsl_disj_Kdual ⟨u, rfl⟩ hD
    · have huS : C_slid.disc.disc.core u ∈ T6.Φ '' S3.image := hF_core_S3 hF
      have hu1' : ‖(u : Euc2)‖ = 1 := hu1
      linarith [mem_ball_zero_iff.mp (hGoodsl.2 u huS).1]
  obtain ⟨C1, _, hC1_bdy, _, _, hC1_cm, hC1_core⟩ :=
    p1bStep3_sub1E_outletDisk_compressNormal_open_and_bdy C_slid
      hKdual_cpt.isClosed.isOpen_compl (Set.disjoint_left.mp hCsl_disj_Kdual)
      (hKdual_cpt.union hF_cpt).isClosed.isOpen_compl hCsl_bdy_sub
  -- Choose uniform `ρ_step > 0` separating all `y_hit q` and keeping `closedBall (y_hit q) ρ_step` off `K_other`!
  have hρ_ex : ∃ ρ_step : ℝ, 0 < ρ_step ∧
      (∀ q₁ q₂ : Fin N, q₁ ≠ q₂ → Disjoint (closedBall (y_hit q₁).1 ρ_step) (closedBall (y_hit q₂).1 ρ_step)) ∧
      (∀ q : Fin N, ∀ x : ClosedD2, ‖(x : Euc2) - (y_hit q).1‖ ≤ ρ_step → C1.disc.disc.core x ∉ K_other) := by
    have hpair : ∀ q : Fin N, ∃ r_q : ℝ, 0 < r_q ∧
        (∀ q' : Fin N, q' ≠ q → 2 * r_q < ‖(y_hit q').1 - (y_hit q).1‖) ∧
        (∀ x : ClosedD2, ‖(x : Euc2) - (y_hit q).1‖ ≤ r_q → C1.disc.disc.core x ∉ K_other) := fun q => by
      have hq_nK : C1.disc.disc.core (y_hit q) ∉ K_other := by
        rw [hC1_core, hDonesl q q.2]
        exact fun hK => (DS.F_range_sub (DS.F_patch.range_core_subset ⟨_, rfl⟩)).2 (Or.inl (Or.inl (Or.inl hK)))
      obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp
        (hK_cl.isOpen_compl.preimage C1.disc.disc.core.continuous) (y_hit q) hq_nK
      let S_o : Set Euc2 := (fun q' : Fin N => (y_hit q').1) '' {q' : Fin N | q' ≠ q}
      have hSo_cl : IsClosed S_o := (finite_univ.subset (subset_univ _)).image _ |>.isClosed
      have hq_nSo : (y_hit q).1 ∉ S_o := by rintro ⟨q', hne, hEq⟩; exact hne (hyhit_inj (Subtype.ext hEq))
      obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp hSo_cl.isOpen_compl (y_hit q).1 hq_nSo
      refine ⟨min (r₁ / 2) (r₂ / 3), lt_min (half_pos hr₁_pos) (by positivity), fun q' hne => ?_, fun x hx => ?_⟩
      · have hge : r₂ ≤ ‖(y_hit q').1 - (y_hit q).1‖ := by
          by_contra hlt; push Not at hlt; exact hr₂_sub (by rwa [mem_ball, dist_eq_norm]) ⟨q', hne, rfl⟩
        linarith [min_le_right (r₁ / 2) (r₂ / 3)]
      · exact hr₁_sub (by
          change dist x.1 (y_hit q).1 < r₁; rw [dist_eq_norm]
          exact lt_of_le_of_lt (hx.trans (min_le_left _ _)) (half_lt_self hr₁_pos))
    choose r_q hrq_pos hrq_sep hrq_nK using hpair
    have hNpos : 0 < N := by
      have hEqF : hC0_hits.1.toFinset = hC_hits.1.toFinset := by ext u; simp [hC0_core, S3]
      exact Nat.pos_of_ne_zero (by dsimp only [N]; rwa [hEqF])
    let rads : Finset ℝ := Finset.univ.image r_q
    have hrads_ne : rads.Nonempty := by
      let _ : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩; exact Finset.univ_nonempty.image _
    let ρ_s : ℝ := rads.min' hrads_ne
    have hρs_pos : 0 < ρ_s := by
      rw [Finset.lt_min'_iff]; rintro _ hmem
      rcases Finset.mem_image.mp hmem with ⟨q, _, rfl⟩; exact hrq_pos q
    have hρs_le (q : Fin N) : ρ_s ≤ r_q q := Finset.min'_le rads _ (Finset.mem_image_of_mem r_q (Finset.mem_univ q))
    refine ⟨ρ_s, hρs_pos, fun q₁ q₂ hne => Set.disjoint_left.mpr fun x h1 h2 => ?_,
      fun q x hx => hrq_nK q x (hx.trans (hρs_le q))⟩
    have htri : ‖(y_hit q₂).1 - (y_hit q₁).1‖ ≤ ‖x - (y_hit q₁).1‖ + ‖x - (y_hit q₂).1‖ := by
      calc ‖(y_hit q₂).1 - (y_hit q₁).1‖ = ‖(x - (y_hit q₁).1) - (x - (y_hit q₂).1)‖ := by congr 1; abel
        _ ≤ ‖x - (y_hit q₁).1‖ + ‖x - (y_hit q₂).1‖ := norm_sub_le _ _
    linarith [hrq_sep q₁ q₂ hne.symm, hρs_le q₁, mem_closedBall.mp h1, mem_closedBall.mp h2,
      dist_eq_norm x (y_hit q₁).1, dist_eq_norm x (y_hit q₂).1]
  obtain ⟨ρ_step, hρs_pos, hρs_pw, hρs_nK⟩ := hρ_ex
  let Zone : Fin N → Set M := fun q =>
    range (DS.Δ0 q).disc.core ∪ interior (K_V q) ∪
      ((DS.M0 q).disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖}) ∪
      ((DS.M0 q).disc.core '' {w : ClosedD2 | (w : Euc2) ≠ 0}) ∪
      (range DS.F_patch.framing \ range DS.F_patch.core)
  have hZone_sub_Ω : ∀ q : Fin N, Zone q ⊆ Ω_pkg \ (K_other ∪ K_oth' ∪ T6.Φ '' S3.image ∪ OG.obstacleWExt) := fun q y hy => by
    have hIn : y ∈ Ω_pkg \ K_avoid := by
      rcases hy with (((hΔ | hV) | hMc) | hMw) | hF
      · exact DS.sp_sub q (Or.inl (Or.inl ((DS.Δ0 q).disc.range_core_subset hΔ)))
      · exact DS.sp_sub q (Or.inr (hKV_sub q (interior_subset hV)))
      · exact DS.sp_sub q (Or.inl (Or.inr (image_subset_range _ _ hMc)))
      · exact DS.sp_sub q (Or.inl (Or.inr ((DS.M0 q).disc.range_core_subset (image_subset_range _ _ hMw))))
      · exact DS.F_range_sub hF.1
    refine ⟨hIn.1, ?_⟩
    rintro (((hK | hO) | hS3) | hObs)
    · exact hIn.2 (Or.inl (Or.inl (Or.inl hK)))
    · exact hIn.2 (Or.inr (hKoth'_sub_orig hO))
    · rcases hy with (((hΔ | hV) | hMc) | hMw) | hF
      · exact Set.disjoint_left.mp (DS.Δ_V_disj_S q) (Or.inl ((DS.Δ0 q).disc.range_core_subset hΔ)) hS3
      · exact Set.disjoint_left.mp (DS.Δ_V_disj_S q) (Or.inr (hKV_sub q (interior_subset hV))) hS3
      · exact Set.disjoint_left.mp (DS.M_col_disj_S q) hMc hS3
      · rcases hMw with ⟨w, hwne, rfl⟩; exact hwne (DS.M_core_S_only q w hS3)
      · exact Set.disjoint_left.mp DS.F_off_core_disj_S hF hS3
    · exact Set.disjoint_left.mp env.hU_obs hIn.1 hObs
  have hU_open : IsOpen (OG.obstacleWExtᶜ) := OG.isClosed_obstacleWExt.isOpen_compl
  have hΩ_U : Ω_pkg ⊆ OG.obstacleWExtᶜ := Set.disjoint_left.mp env.hU_obs
  have hInd : ∀ m : ℕ, m ≤ N →
      ∃ D_m : SmoothCap4D C1.b,
        D_m.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ OG.obstacleWExtᶜ ∧
        (∃ R_col : ℝ, R_col < 1 ∧ ∀ p : StandardHandle, R_col ≤ ‖(p.1 : Euc2)‖ →
          D_m.disc.framing p = C1.disc.disc.framing p) ∧
        (∀ x y : ClosedD2, x ≠ y → D_m.disc.core x = D_m.disc.core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D D_m.disc) (discCoreMap4D D_m.disc) x.1 y.1 ≠ 0) ∧
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_m.disc.core p.1 = D_m.disc.core p.2}.Finite ∧
        (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
          D_m.disc.core x = D_m.disc.core y → D_m.disc.core x ≠ D_m.disc.core z) ∧
        discSelfInterSignSum P.orient D_m.disc = 0 ∧
        (∀ x : ClosedD2, (∀ q : Fin N, q.1 < m → ρ_step ≤ ‖(x : Euc2) - (y_hit q).1‖) →
          D_m.disc.core x = C1.disc.disc.core x) ∧
        (∀ x : ClosedD2, (x : Euc2) ∈ OpenD2 →
          (∀ q : Fin N, q.1 < m → ρ_step < ‖(x : Euc2) - (y_hit q).1‖) →
          discCoreMap4D D_m.disc =ᶠ[𝓝 x.1] discCoreMap4D C1.disc.disc) ∧
        (∀ x : ClosedD2, ∀ q : Fin N, q.1 < m → ‖(x : Euc2) - (y_hit q).1‖ < ρ_step →
          D_m.disc.core x = C1.disc.disc.core x ∨ D_m.disc.core x ∈ Zone q) ∧
        (∀ x : ClosedD2, D_m.disc.core x ∈ T6.Φ '' S3.image →
          ∃ q : Fin N, m ≤ q.1 ∧ x = y_hit q) ∧
        (∀ q : Fin N, m ≤ q.1 → Disjoint (range D_m.disc.core)
          (range (DS.Δ0 q).disc.core ∪ range (M1 q).disc.core ∪ K_V q)) := by
    intro m; induction m with
    | zero =>
      intro _
      refine ⟨C1.disc, fun _ ⟨p, _, hp⟩ => Set.disjoint_left.mp C1.disc.disc.disjoint_K ⟨p, hp⟩,
        ⟨0, zero_lt_one, fun _ _ => rfl⟩, ?_, ?_, ?_, C1.balanced,
        fun _ _ => rfl, fun _ _ _ => EventuallyEq.rfl, fun _ q hq => (Nat.not_lt_zero _ hq).elim, ?_, ?_⟩
      · intro x y hne hEq
        have hEq' : discCoreMap4D C1.disc.disc x.1 = discCoreMap4D C1.disc.disc y.1 := by
          rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
        exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq').mpr
          (C1.transverse x.1 x.2 y.1 y.2 (fun h => hne (Subtype.ext h)) hEq')
      · convert hGensl.dp_fin using 1; ext p; simp [hC1_core, C_slid]
      · intro x y z hxy hxz hyz h1 h2
        have h1' : discCoreMap4D C1.disc.disc x.1 = discCoreMap4D C1.disc.disc y.1 := by
          rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact h1
        have h2' : discCoreMap4D C1.disc.disc x.1 = discCoreMap4D C1.disc.disc z.1 := by
          rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact h2
        rcases C1.no_triple x.1 x.2 y.1 y.2 z.1 z.2 h1' h2' with h | h | h
        · exact hxy (Subtype.ext h)
        · exact hxz (Subtype.ext h)
        · exact hyz (Subtype.ext h)
      · intro x hx
        have hmem : x ∈ hC0_hits.1.toFinset := by
          rw [hC0_hits.1.mem_toFinset]
          change x ∈ {v : ClosedD2 | C0.disc.disc.core v ∈ T6.Φ '' S3.image}
          rw [← hSetsl]; change C_slid.disc.disc.core x ∈ T6.Φ '' S3.image; rwa [← hC1_core x]
        exact ⟨eHits.symm ⟨x, hmem⟩, Nat.zero_le _, (congrArg Subtype.val (eHits.apply_symm_apply ⟨x, hmem⟩)).symm⟩
      · intro q _
        rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hq
        refine Set.disjoint_left.mp hCsl_disj_Kdual ⟨u, (hC1_core u).symm⟩ (mem_iUnion.mpr ⟨q, ?_⟩)
        rcases hq with (h1 | h2) | h3
        · exact Or.inl (Or.inl ((DS.Δ0 q).disc.range_core_subset h1))
        · exact Or.inl (Or.inr ((M1 q).disc.range_core_subset h2))
        · exact Or.inr h3
    | succ m ih =>
      intro hm_le
      have hm_lt : m < N := Nat.lt_of_succ_le hm_le
      obtain ⟨D_m, hDm_U, ⟨R_m, hRm_lt, hRm_eq⟩, hDm_sign, hDm_fin, hDm_nt, hDm_bal,
        hDm_out, hDm_nhds, hDm_in, hDm_hits, hDm_disj⟩ := ih (Nat.le_of_lt hm_lt)
      let q : Fin N := ⟨m, hm_lt⟩
      have hDm_core_cpt : IsCompact (range D_m.disc.core) := isCompact_range D_m.disc.core.continuous
      have hCb_cpt : IsCompact (range C1.b.map) := isCompact_range C1.b.isEmbedding.continuous
      have hM_core_V : range (M1 q).disc.core ⊆ (range D_m.disc.core ∪ range C1.b.map)ᶜ := by
        rintro y hy (h1 | h2)
        · exact Set.disjoint_left.mp (hDm_disj q le_rfl) h1 (Or.inl (Or.inr hy))
        · exact hC1_bdy h2 (Or.inl (mem_iUnion.mpr ⟨q, Or.inl (Or.inr ((M1 q).disc.range_core_subset hy))⟩))
      have hM_bdy_V : range (DS.b_m q).map ⊆ (range D_m.disc.core ∪ range C1.b.map)ᶜ := by
        rintro y hy (h1 | h2)
        · exact Set.disjoint_left.mp (hDm_disj q le_rfl) h1 (Or.inr (interior_subset (hBm_intKV q hy)))
        · exact hC1_bdy h2 (Or.inl (mem_iUnion.mpr ⟨q, Or.inr (interior_subset (hBm_intKV q hy))⟩))
      obtain ⟨M_q, hMq_V, hMq_sub_M1, hMq_open_M1, hMq_core, hMq_cm, hMq_inj, hMq_col_M1⟩ :=
        p1bStep3_thinNormal_into_open_of_core_and_bdy (M1 q)
          (hDm_core_cpt.union hCb_cpt).isClosed.isOpen_compl hM_core_V hM_bdy_V
      have hMq_sub_M0 : range M_q.disc.framing ⊆ range (DS.M0 q).disc.framing := hMq_sub_M1.trans (hM1_sub q)
      have hMq_core_M0 (w : ClosedD2) : M_q.disc.core w = (DS.M0 q).disc.core w := (hMq_core w).trans (hM1_core q w)
      have hMq_cm_M0 (u : Euc2) : discCoreMap4D M_q.disc u = discCoreMap4D (DS.M0 q).disc u := (hMq_cm u).trans (hM1_cm q u)
      have hMq_col_M0 : M_q.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖} ⊆
          (DS.M0 q).disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖} := by
        rintro _ ⟨p, hp, rfl⟩
        rcases hMq_col_M1 p hp with ⟨p₁, hp₁, hEq₁⟩
        rw [← hEq₁]; exact hM1_col q p₁ hp₁
      let Z_q : Set Euc2 :=
        ((Finset.univ.image (fun i : Fin N => (x_t i : Euc2)) ∪ Finset.univ.image DS.x_end : Finset Euc2) : Set Euc2) \
          {(x_t q : Euc2), DS.x_end q}
      have hZq_fin : Z_q.Finite := (Finset.finite_toSet _).subset sdiff_subset
      have hxt_ne_xe (q₁ q₂ : Fin N) : (x_t q₁ : Euc2) ≠ DS.x_end q₂ := fun hEq =>
        hxt_nB q₁ (Fin.castAdd M_oth q₂) (by
          have hsub : x_t q₁ = ⟨DS.x_end q₂, ball_subset_closedBall (DS.x_end_open q₂)⟩ := Subtype.ext hEq
          rw [hsub]; simpa [z_all, z_end] using hrz_pos.le)
      have hFarc_sub_S3 : discCoreMap4D DS.F_patch '' (OpenD2 \ Z_q) ⊆ T6.Φ '' S3.image := by
        rintro _ ⟨x, ⟨hxO, _⟩, rfl⟩
        rw [discCoreMap4D_eq_core DS.F_patch ⟨x, ball_subset_closedBall hxO⟩]; exact hF_core_S3 ⟨_, rfl⟩
      let C_avoid_q : Set M :=
        ⋃ q' ∈ {q' : Fin N | q' ≠ q},
          (range (DS.Δ0 q').disc.core ∪ range (M1 q').disc.core ∪ K_V q')
      have hCav_cpt : IsCompact C_avoid_q :=
        (finite_univ.subset (subset_univ _)).isCompact_biUnion fun q' _ =>
          ((isCompact_range (DS.Δ0 q').disc.core.continuous).union
            (isCompact_range (M1 q').disc.core.continuous)).union (hKV_cpt q')
      have hCav_disj : Disjoint (discCoreMap4D DS.F_patch '' (OpenD2 \ Z_q)) C_avoid_q := by
        rw [Set.disjoint_left]; rintro _ ⟨u, ⟨huO, huZ⟩, rfl⟩ hU
        rcases mem_iUnion₂.mp hU with ⟨q', hq'ne, (hΔ | hM) | hV⟩
        · exact Set.disjoint_left.mp (DS.Δ_V_disj_S q') (Or.inl ((DS.Δ0 q').disc.range_core_subset hΔ))
            (hFarc_sub_S3 ⟨u, ⟨huO, huZ⟩, rfl⟩)
        · rcases hM with ⟨w, hwEq⟩
          have hEq := (hM1_core q' w).symm.trans (hwEq.trans (discCoreMap4D_eq_core DS.F_patch ⟨u, ball_subset_closedBall huO⟩))
          have hu_eq : u = DS.x_end q' := (DS.M_hit_uniq q' w ⟨u, ball_subset_closedBall huO⟩ hEq).2
          apply huZ
          refine ⟨Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q', Finset.mem_univ _, hu_eq.symm⟩)), ?_⟩
          rintro (h1 | h2)
          · exact hxt_ne_xe q q' (h1.symm.trans hu_eq)
          · exact hq'ne (DS.x_end_inj (hu_eq.symm.trans h2))
        · exact Set.disjoint_left.mp (DS.Δ_V_disj_S q') (Or.inr (hKV_sub q' hV))
            (hFarc_sub_S3 ⟨u, ⟨huO, huZ⟩, rfl⟩)
      have hBdy_avoid_Cav : Disjoint (range (DS.b_m q).map) C_avoid_q := by
        rw [Set.disjoint_left]; rintro y hy hU
        rcases mem_iUnion₂.mp hU with ⟨q', hq'ne, hmem⟩
        have hy_q : y ∈ range (DS.Δ0 q).disc.framing ∪ range (DS.M0 q).disc.framing ∪ DS.V_seam q :=
          Or.inr ((DS.V_seam_props q).2.1 hy)
        have hy_q' : y ∈ range (DS.Δ0 q').disc.framing ∪ range (DS.M0 q').disc.framing ∪ DS.V_seam q' := by
          rcases hmem with (h1 | h2) | h3
          · exact Or.inl (Or.inl ((DS.Δ0 q').disc.range_core_subset h1))
          · exact Or.inl (Or.inr (hM1_sub q' ((M1 q').disc.range_core_subset h2)))
          · exact Or.inr (hKV_sub q' h3)
        exact Set.disjoint_left.mp (DS.sp_pw hq'ne.symm) hy_q hy_q'
      have huq_out_prev : ∀ q' : Fin N, q'.1 < m → ρ_step < ‖(y_hit q).1 - (y_hit q').1‖ := fun q' hq' => by
        by_contra hle; push Not at hle
        have hne : q' ≠ q := fun h => by have := congrArg Fin.val h; dsimp [q] at this; omega
        exact Set.disjoint_left.mp (hρs_pw q' q hne) (mem_closedBall_self hρs_pos.le)
          (mem_closedBall.mpr (by rw [dist_eq_norm, norm_sub_rev]; exact hle))
      have hDm_at_q : D_m.disc.core (y_hit q) = discCoreMap4D DS.F_patch (x_t q).1 := by
        rw [hDm_out (y_hit q) (fun q' hq' => (huq_out_prev q' hq').le), hC1_core, hDonesl q q.2,
          discCoreMap4D_eq_core DS.F_patch (x_t q)]
      have hDm_nhds_q : discCoreMap4D D_m.disc =ᶠ[𝓝 (y_hit q).1] discCoreMap4D C1.disc.disc :=
        hDm_nhds (y_hit q) (hGoodsl.2 (y_hit q) (hCsl_hit_S q)).1 huq_out_prev
      obtain ⟨D_next, ρ₀, hρ₀_pos, hρ₀_le, hDn_U, ⟨R_n, hRn_lt, hRn_eq⟩, hDn_sign, hDn_fin, hDn_nt,
        hDn_bal, hDn_out, hDn_nhds, hDn_in⟩ :=
        p1bStep3_sub1E_eliminate_crossing_coreLoc P.orient DS.F_patch DS.F_bij D_m hDm_sign hDm_fin hDm_nt
          M_q (hMq_inj (hM1_inj q)) (DS.Δ0 q)
          ((DS.Δ_open_disj_M q).mono_right (hMq_open_M1.trans (hM1_open q)))
          (DS.Δ_sign q) (DS.Δ_fin q) (DS.Δ_nt q) (DS.Δ_bal q)
          (hxt_open q) (DS.x_end_open q) (hxt_ne_xe q q) hZq_fin (fun h => h.2 (Or.inl rfl))
          (fun h => h.2 (Or.inr rfl)) (hGoodsl.2 (y_hit q) (hCsl_hit_S q)).1
          ((discCoreMap4D_eq_core D_m.disc (y_hit q)).trans hDm_at_q)
          (by
            rw [manifoldTransverseSign4D_congr_nhds P.orient hDm_nhds_q EventuallyEq.rfl, hC1_cm]
            exact hCsl_transv_F q)
          (by rw [hMq_cm_M0]; exact DS.M_hit_eq q)
          (by rw [show discCoreMap4D M_q.disc = discCoreMap4D (DS.M0 q).disc from funext hMq_cm_M0]; exact DS.M_hit_transv q)
          (fun x₁ x₂ hx₁ hx₂ hEq => by
            have h1 := DS.F_inj (by
              have hc1 := discCoreMap4D_eq_core DS.F_patch ⟨x₁, ball_subset_closedBall hx₁.1⟩
              have hc2 := discCoreMap4D_eq_core DS.F_patch ⟨x₂, ball_subset_closedBall hx₂.1⟩
              exact hc1.symm.trans (hEq.trans hc2))
            exact congrArg (fun p : StandardHandle => (p.1 : Euc2)) h1)
          (fun x₁ hx₁ x₂ hEq => by
            have h1 := DS.F_inj (hEq.trans (discCoreMap4D_eq_core DS.F_patch ⟨x₁, ball_subset_closedBall hx₁.1⟩))
            exact congrArg (fun p : StandardHandle => (p.1 : Euc2)) h1)
          (fun x hx => by
            obtain ⟨q', hq'ge, rfl⟩ := hDm_hits x (hFarc_sub_S3 hx)
            rcases hx with ⟨u, ⟨huO, huZ⟩, huEq⟩
            have hEq_q' : D_m.disc.core (y_hit q') = discCoreMap4D DS.F_patch (x_t q').1 := by
              rw [hDm_out (y_hit q') (fun q'' hq'' => by
                by_contra hlt; push Not at hlt
                have hne : q'' ≠ q' := fun h => by have := congrArg Fin.val h; omega
                exact Set.disjoint_left.mp (hρs_pw q'' q' hne) (mem_closedBall_self hρs_pos.le)
                  (mem_closedBall.mpr (by rw [dist_eq_norm, norm_sub_rev]; exact hlt.le))),
                hC1_core, hDonesl q' q'.2, discCoreMap4D_eq_core DS.F_patch (x_t q')]
            have hu_eq : u = (x_t q').1 := by
              have h1 := DS.F_inj (by
                have hc1 := discCoreMap4D_eq_core DS.F_patch ⟨u, ball_subset_closedBall huO⟩
                have hc2 := discCoreMap4D_eq_core DS.F_patch (x_t q')
                exact hc1.symm.trans ((huEq.trans hEq_q').trans hc2))
              exact congrArg (fun p : StandardHandle => (p.1 : Euc2)) h1
            by_contra hne
            have hq'ne : q' ≠ q := fun h => hne (by subst h; rfl)
            apply huZ
            refine ⟨Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q', Finset.mem_univ _, hu_eq.symm⟩)), ?_⟩
            rintro (h1 | h2)
            · exact hq'ne (hxt_inj (Subtype.ext (hu_eq.symm.trans h1)))
            · exact hxt_ne_xe q' q (hu_eq.symm.trans h2))
          (fun x hne hEq => by
            have hEq' : D_m.disc.core x ∈ T6.Φ '' S3.image := by
              rw [hEq, hDm_at_q, discCoreMap4D_eq_core DS.F_patch (x_t q)]; exact hF_core_S3 ⟨_, rfl⟩
            obtain ⟨q', _, rfl⟩ := hDm_hits x hEq'
            have hEq0 : C1.disc.disc.core (y_hit q') = C1.disc.disc.core (y_hit q) := by
              rw [← hDm_out (y_hit q') (fun q'' hq'' => by
                    by_contra hlt; push Not at hlt
                    have hne'' : q'' ≠ q' := fun h => by have := congrArg Fin.val h; omega
                    exact Set.disjoint_left.mp (hρs_pw q'' q' hne'') (mem_closedBall_self hρs_pos.le)
                      (mem_closedBall.mpr (by rw [dist_eq_norm, norm_sub_rev]; exact hlt.le))),
                  ← hDm_out (y_hit q) (fun q'' hq'' => (huq_out_prev q'' hq'').le)]
              exact hEq
            exact hne (congrArg Subtype.val ((hGoodsl.2 (y_hit q) (hCsl_hit_S q)).2.1 (y_hit q') (by simpa [hC1_core] using hEq0))))
          (fun w hw => by
            rcases hw with ⟨u, ⟨huO, _⟩, huEq⟩
            have h1 : (DS.M0 q).disc.core w = DS.F_patch.core ⟨u, ball_subset_closedBall huO⟩ :=
              (hMq_core_M0 w).symm.trans (huEq.symm.trans (discCoreMap4D_eq_core DS.F_patch ⟨u, ball_subset_closedBall huO⟩))
            exact (DS.M_hit_uniq q w _ h1).1)
          ((DS.M_col_disj_S q).mono hMq_col_M0 hFarc_sub_S3)
          ((DS.Δ_V_disj_S q).mono ((DS.Δ0 q).disc.range_core_subset.trans subset_union_left) hFarc_sub_S3)
          (interior (K_V q)) isOpen_interior (hBm_intKV q)
          ((DS.V_seam_props q).2.2.mono_left (interior_subset.trans (hKV_sub q)))
          ((DS.Δ_V_disj_S q).mono ((DS.V_seam_props q).2.1.trans subset_union_right) hFarc_sub_S3)
          ((hDm_disj q le_rfl).mono_right (subset_union_left.trans subset_union_left))
          (Set.disjoint_left.mpr fun y h1 h2 => hMq_V h2 (Or.inl h1))
          ((hDm_disj q le_rfl).mono_right (interior_subset.trans subset_union_right))
          (Set.disjoint_left.mpr fun y h1 h2 => hC1_bdy h1 (Or.inl (mem_iUnion.mpr ⟨q, Or.inl (Or.inl h2)⟩)))
          (Set.disjoint_left.mpr fun y h1 h2 => hMq_V h2 (Or.inr h1))
          (Set.disjoint_left.mpr fun y h1 h2 => hC1_bdy h1 (Or.inl (mem_iUnion.mpr ⟨q, Or.inr (interior_subset h2)⟩)))
          (Set.disjoint_left.mpr fun y h1 h2 => by
            rcases h2 with ⟨u, ⟨huO, _⟩, rfl⟩
            exact hC1_bdy h1 (Or.inr ⟨⟨u, ball_subset_closedBall huO⟩, (discCoreMap4D_eq_core DS.F_patch _).symm⟩))
          hCav_cpt hCav_disj hBdy_avoid_Cav hU_open hDm_U
          (((subset_union_left.trans subset_union_left).trans ((DS.sp_sub q).trans (sdiff_subset.trans hΩ_U))))
          (hMq_sub_M0.trans ((subset_union_right.trans subset_union_left).trans ((DS.sp_sub q).trans (sdiff_subset.trans hΩ_U))))
          ((interior_subset.trans (hKV_sub q)).trans (subset_union_right.trans ((DS.sp_sub q).trans (sdiff_subset.trans hΩ_U))))
          (hFarc_sub_S3.trans ((image_mono hS3_W).trans (Set.disjoint_right.mp hObs_disj_W)))
          hρs_pos
      have hNew_prop : ∀ x : ClosedD2, ‖(x : Euc2) - (y_hit q).1‖ < ρ₀ →
          D_next.disc.core x ∈ Zone q ∧
          (∀ q' : Fin N, q' ≠ q → D_next.disc.core x ∉
            range (DS.Δ0 q').disc.core ∪ range (M1 q').disc.core ∪ K_V q') := fun x hx => by
        have hloc := hDn_in x hx
        have hZ : D_next.disc.core x ∈ Zone q := by
          rcases hloc with (((h1 | h2) | h3) | h4) | h5
          · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
          · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
          · exact Or.inl (Or.inl (Or.inr (hMq_col_M0 h3)))
          · rcases h4 with ⟨w, hw, hEq⟩
            exact Or.inl (Or.inr ⟨w, hw, (hMq_core_M0 w).symm.trans hEq⟩)
          · exact Or.inr h5.1
        have hnOther : ∀ q' : Fin N, q' ≠ q → D_next.disc.core x ∉
            range (DS.Δ0 q').disc.core ∪ range (M1 q').disc.core ∪ K_V q' := fun q' hq'ne hmem => by
          have hmem' : D_next.disc.core x ∈ range (DS.Δ0 q').disc.framing ∪ range (DS.M0 q').disc.framing ∪ DS.V_seam q' := by
            rcases hmem with (h1 | h2) | h3
            · exact Or.inl (Or.inl ((DS.Δ0 q').disc.range_core_subset h1))
            · exact Or.inl (Or.inr (hM1_sub q' ((M1 q').disc.range_core_subset h2)))
            · exact Or.inr (hKV_sub q' h3)
          rcases hloc with (((h1 | h2) | h3) | h4) | h5
          · exact Set.disjoint_left.mp (DS.sp_pw hq'ne.symm)
              (Or.inl (Or.inl ((DS.Δ0 q).disc.range_core_subset h1))) hmem'
          · exact Set.disjoint_left.mp (DS.sp_pw hq'ne.symm)
              (Or.inr (hKV_sub q (interior_subset h2))) hmem'
          · exact Set.disjoint_left.mp (DS.sp_pw hq'ne.symm)
              (Or.inl (Or.inr (image_subset_range _ _ (hMq_col_M0 h3)))) hmem'
          · rcases h4 with ⟨w, _, hwEq⟩
            exact Set.disjoint_left.mp (DS.sp_pw hq'ne.symm)
              (Or.inl (Or.inr ((DS.M0 q).disc.range_core_subset ⟨w, (hMq_core_M0 w).symm.trans hwEq⟩))) hmem'
          · exact h5.2.2 (mem_iUnion₂.mpr ⟨q', hq'ne, hmem⟩)
        exact ⟨hZ, hnOther⟩
      refine ⟨D_next, hDn_U, ⟨max R_m R_n, max_lt hRm_lt hRn_lt, fun p hp =>
          (hRn_eq p ((le_max_right R_m R_n).trans hp)).trans (hRm_eq p ((le_max_left R_m R_n).trans hp))⟩,
        hDn_sign, hDn_fin, hDn_nt, hDn_bal.trans hDm_bal, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rw [hDn_out x (hρ₀_le.trans (hx q (Nat.lt_succ_self m)))]
        exact hDm_out x (fun q' hq' => hx q' (Nat.lt_succ_of_lt hq'))
      · intro x hxo hx
        exact (hDn_nhds x hxo (lt_of_le_of_lt hρ₀_le (hx q (Nat.lt_succ_self m)))).trans
          (hDm_nhds x hxo (fun q' hq' => hx q' (Nat.lt_succ_of_lt hq')))
      · intro x q' hq' hx
        by_cases hEq : q' = q
        · subst hEq
          by_cases hlt : ‖(x : Euc2) - (y_hit q).1‖ < ρ₀
          · exact Or.inr (hNew_prop x hlt).1
          · left; rw [hDn_out x (not_lt.mp hlt)]
            exact hDm_out x (fun q'' hq'' => by
              by_contra hlt2; push Not at hlt2
              have hne : q'' ≠ q := fun h => by have := congrArg Fin.val h; dsimp [q] at this; omega
              exact Set.disjoint_left.mp (hρs_pw q'' q hne)
                (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt2.le))
                (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hx.le)))
        · have hlt : q'.1 < m := by have : q'.1 ≠ m := fun h => hEq (Fin.ext h); omega
          have hge_q : ρ_step ≤ ‖(x : Euc2) - (y_hit q).1‖ := by
            by_contra hlt2; push Not at hlt2
            exact Set.disjoint_left.mp (hρs_pw q' q hEq)
              (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hx.le))
              (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt2.le))
          rw [hDn_out x (hρ₀_le.trans hge_q)]
          exact hDm_in x q' hlt hx
      · intro x hx
        by_cases hlt : ‖(x : Euc2) - (y_hit q).1‖ < ρ₀
        · exact ((hZone_sub_Ω q (hNew_prop x hlt).1).2 (Or.inl (Or.inr hx))).elim
        · have hge := not_lt.mp hlt
          rw [hDn_out x hge] at hx
          obtain ⟨q', hq'ge, rfl⟩ := hDm_hits x hx
          have hq'ne : q' ≠ q := fun h => by subst h; simp only [sub_self, norm_zero] at hge; linarith
          exact ⟨q', by have : q'.1 ≠ m := fun h => hq'ne (Fin.ext h); omega, rfl⟩
      · intro q' hq'
        have hq'ne : q' ≠ q := fun h => by have := congrArg Fin.val h; dsimp [q] at this; omega
        rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hmem
        by_cases hlt : ‖(x : Euc2) - (y_hit q).1‖ < ρ₀
        · exact (hNew_prop x hlt).2 q' hq'ne hmem
        · rw [hDn_out x (not_lt.mp hlt)] at hmem
          exact Set.disjoint_left.mp (hDm_disj q' (Nat.le_of_succ_le hq')) ⟨x, rfl⟩ hmem
  obtain ⟨D_N, _, ⟨R_col, hRcol_lt, hRcol_eq⟩, hDN_sign, hDN_fin, hDN_nt, hDN_bal,
    hDN_out, hDN_nhds, hDN_in, hDN_hits, _⟩ := hInd N le_rfl
  obtain ⟨b_G, D_fixed, _, _, hDF_core, hDF_cm_open, hDF_bal, hDF_germ⟩ :=
    p1bStep3_sub1E_restore_collar_germ C1.disc D_N hRcol_lt hRcol_eq
  have hDF_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D D_fixed.disc u = discCoreMap4D D_fixed.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1 := by
    intro u hu v hv huv hEq
    have hEq' : D_fixed.disc.core ⟨u, hu⟩ = D_fixed.disc.core ⟨v, hv⟩ := by
      rw [← discCoreMap4D_eq_core D_fixed.disc ⟨u, hu⟩, ← discCoreMap4D_eq_core D_fixed.disc ⟨v, hv⟩]; exact hEq
    have h1 : ∀ a c : ClosedD2, a ≠ c → D_fixed.disc.core a = D_fixed.disc.core c → ‖(a : Euc2)‖ < 1 := by
      intro a c hac he; by_contra hge
      have ha1 : ‖(a : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp a.2) (le_of_not_gt hge)
      exact hac (Subtype.ext (D_fixed.zeroSheetPush_boundary_unique ha1 c.2
        ((D_fixed.zeroSheetPush_eq_core a).trans (he.trans (D_fixed.zeroSheetPush_eq_core c).symm))).symm)
    exact ⟨h1 ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h)) hEq',
           h1 ⟨v, hv⟩ ⟨u, hu⟩ (fun h => huv (congrArg Subtype.val h).symm) hEq'.symm⟩
  have hDF_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D D_fixed.disc u = discCoreMap4D D_fixed.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D D_fixed.disc) (discCoreMap4D D_fixed.disc) u v := by
    intro u hu v hv huv hEq
    obtain ⟨ho1, ho2⟩ := hDF_dp_open u hu v hv huv hEq
    have hEqN : D_N.disc.core ⟨u, hu⟩ = D_N.disc.core ⟨v, hv⟩ := by
      rw [← hDF_core, ← hDF_core, ← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq
    have hsgn := hDN_sign ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h)) hEqN
    rw [← manifoldTransverseSign4D_congr_nhds P.orient (hDF_cm_open u (mem_ball_zero_iff.mpr ho1))
      (hDF_cm_open v (mem_ball_zero_iff.mpr ho2))] at hsgn
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp hsgn
  have hDF_nt : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D D_fixed.disc u = discCoreMap4D D_fixed.disc v →
      discCoreMap4D D_fixed.disc u = discCoreMap4D D_fixed.disc w → u = v ∨ u = w ∨ v = w := by
    intro u hu v hv w hw h1 h2
    by_contra hno; push Not at hno
    have h1' : D_N.disc.core ⟨u, hu⟩ = D_N.disc.core ⟨v, hv⟩ := by
      rw [← hDF_core, ← hDF_core, ← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact h1
    have h2' : D_N.disc.core ⟨u, hu⟩ = D_N.disc.core ⟨w, hw⟩ := by
      rw [← hDF_core, ← hDF_core, ← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact h2
    exact hDN_nt ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ (fun h => hno.1 (congrArg Subtype.val h))
      (fun h => hno.2.1 (congrArg Subtype.val h)) (fun h => hno.2.2 (congrArg Subtype.val h)) h1' h2'
  let C' : SwarmLevel4OutletDisk P.orient OG.obstacleWExt g_C ψ_C D_oC U_modC :=
    { b := b_G, disc := D_fixed, dp_open := hDF_dp_open, transverse := hDF_tr, no_triple := hDF_nt,
      balanced := (hDF_bal P.orient).trans hDN_bal, collar := C1.collar.trans hDF_germ.symm,
      D_diffeo := C1.D_diffeo, D_germ := C1.D_germ, model_open := C1.model_open, model_disk := C1.model_disk }
  -- Step 9: Package `O_X := O_X1 ∩ K_badᶜ` and verify ALL invariants!
  let K_bad : Set M :=
    (⋃ q : Fin N, (range (DS.Δ0 q).disc.framing ∪ range (DS.M0 q).disc.framing ∪ K_V q)) ∪
      range DS.F_patch.framing ∪
      ⋃ q : Fin N, C1.disc.disc.core '' {x : ClosedD2 | ‖(x : Euc2) - (y_hit q).1‖ ≤ ρ_step}
  have hKbad_cpt : IsCompact K_bad :=
    ((isCompact_iUnion fun q => ((isCompact_range (DS.Δ0 q).disc.framing.continuous).union
      (isCompact_range (DS.M0 q).disc.framing.continuous)).union (hKV_cpt q)).union hFfr_cpt).union
      (isCompact_iUnion fun q =>
        (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).isCompact.image
          C1.disc.disc.core.continuous)
  let O_X3 : Set M := K_badᶜ
  have hX_OX3 : X_forbid ⊆ O_X3 := fun x hx hbad => by
    have hK : x ∈ K_other := hX_sub_K hx
    rcases hbad with (hSp | hFr) | hB
    · rcases mem_iUnion.mp hSp with ⟨q, (h1 | h2) | h3⟩
      · exact (DS.sp_sub q (Or.inl (Or.inl h1))).2 (Or.inl (Or.inl (Or.inl hK)))
      · exact (DS.sp_sub q (Or.inl (Or.inr h2))).2 (Or.inl (Or.inl (Or.inl hK)))
      · exact (DS.sp_sub q (Or.inr (hKV_sub q h3))).2 (Or.inl (Or.inl (Or.inl hK)))
    · exact (DS.F_range_sub hFr).2 (Or.inl (Or.inl (Or.inl hK)))
    · rcases mem_iUnion.mp hB with ⟨q, u, hu, rfl⟩
      exact hρs_nK q u hu hK
  have hZone_sub_Kbad : ∀ q : Fin N, Zone q ⊆ K_bad := fun q y hy => by
    rcases hy with (((h1 | h2) | h3) | h4) | h5
    · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨q, Or.inl (Or.inl ((DS.Δ0 q).disc.range_core_subset h1))⟩))
    · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨q, Or.inr (interior_subset h2)⟩))
    · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨q, Or.inl (Or.inr (image_subset_range _ _ h3))⟩))
    · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨q, Or.inl (Or.inr ((DS.M0 q).disc.range_core_subset (image_subset_range _ _ h4)))⟩))
    · exact Or.inl (Or.inr h5.1)
  have hDisj_S3 : Disjoint (range C'.disc.disc.core) (T6.Φ '' S3.image) := by
    rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hx
    change D_fixed.disc.core x ∈ T6.Φ '' S3.image at hx; rw [hDF_core x] at hx
    obtain ⟨q, hq, _⟩ := hDN_hits x hx; exact absurd hq (not_le.mpr q.2)
  have hC'_disj_Koth' : Disjoint (range C'.disc.disc.core) K_oth' := by
    rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hxO
    change D_fixed.disc.core x ∈ K_oth' at hxO; rw [hDF_core x] at hxO
    by_cases hall : ∀ q : Fin N, ρ_step ≤ ‖(x : Euc2) - (y_hit q).1‖
    · rw [hDN_out x (fun q _ => hall q), hC1_core x] at hxO
      exact Set.disjoint_left.mp hCsl_disj_Koth' ⟨x, rfl⟩ hxO
    · push Not at hall; obtain ⟨q, hq⟩ := hall
      rcases hDN_in x q q.2 hq with hEq | hZ
      · rw [hEq, hC1_core x] at hxO
        exact Set.disjoint_left.mp hCsl_disj_Koth' ⟨x, rfl⟩ hxO
      · exact (hZone_sub_Ω q hZ).2 (Or.inl (Or.inl (Or.inr hxO)))
  have hC'_K_sl : ∀ u : ClosedD2, (C_slid.disc.disc.core u ∈ K_other ∨ C'.disc.disc.core u ∈ K_other) →
      C'.disc.disc.core u = C_slid.disc.disc.core u := fun u hu => by
    change D_fixed.disc.core u = C_slid.disc.disc.core u
    rw [hDF_core u, ← hC1_core u]
    by_cases hall : ∀ q : Fin N, ρ_step ≤ ‖(u : Euc2) - (y_hit q).1‖
    · exact hDN_out u (fun q _ => hall q)
    · push Not at hall; obtain ⟨q, hq⟩ := hall
      rcases hDN_in u q q.2 hq with hEq | hZ
      · exact hEq
      · exfalso
        rcases hu with h1 | h2
        · exact hρs_nK q u hq.le (hC1_core u ▸ h1)
        · exact (hZone_sub_Ω q hZ).2 (Or.inl (Or.inl (Or.inl (hDF_core u ▸ h2))))
  have hK_pt : ∀ u : ClosedD2, (C.disc.disc.core u ∈ K_other ∨ C'.disc.disc.core u ∈ K_other) →
      C'.disc.disc.core u = C.disc.disc.core u := fun u hu => by
    rcases hu with h1 | h2
    · have hsl : C_slid.disc.disc.core u = C.disc.disc.core u :=
        (hCsl_core u).trans (hΦsl_Z _ (Or.inl (Or.inl (Or.inl h1))))
      exact (hC'_K_sl u (Or.inl (hsl.symm ▸ h1))).trans hsl
    · have h1 := hC'_K_sl u (Or.inr h2)
      have hslK : C_slid.disc.disc.core u ∈ K_other := h1 ▸ h2
      exact h1.trans (Φ_sl.injective ((hCsl_core u).symm.trans (hΦsl_Z _ (Or.inl (Or.inl (Or.inl hslK)))).symm)).symm
  have hK_inter : range C'.disc.disc.core ∩ K_other = range C.disc.disc.core ∩ K_other := by
    ext y; constructor
    · rintro ⟨⟨u, rfl⟩, hyK⟩; exact ⟨⟨u, (hK_pt u (Or.inr hyK)).symm⟩, hyK⟩
    · rintro ⟨⟨u, rfl⟩, hyK⟩; exact ⟨⟨u, hK_pt u (Or.inl hyK)⟩, hyK⟩
  have hC'_OX3 : ∀ u : ClosedD2, (C_slid.disc.disc.core u ∈ O_X3 ∨ C'.disc.disc.core u ∈ O_X3) →
      C'.disc.disc.core u = C_slid.disc.disc.core u := fun u hu => by
    change D_fixed.disc.core u = C_slid.disc.disc.core u
    rw [hDF_core u, ← hC1_core u]
    by_cases hall : ∀ q : Fin N, ρ_step ≤ ‖(u : Euc2) - (y_hit q).1‖
    · exact hDN_out u (fun q _ => hall q)
    · push Not at hall; obtain ⟨q, hq⟩ := hall
      exfalso
      rcases hu with h1 | h2
      · exact h1 (Or.inr (mem_iUnion.mpr ⟨q, u, hq.le, hC1_core u⟩))
      · rcases hDN_in u q q.2 hq with hEq | hZ
        · exact h2 (Or.inr (mem_iUnion.mpr ⟨q, u, hq.le, ((hDF_core u).trans hEq).symm⟩))
        · exact h2 (hZone_sub_Kbad q (hDF_core u ▸ hZ))
  let O_X : Set M := O_X1 ∩ O_X3
  have hOX_pt : ∀ u : ClosedD2, (C.disc.disc.core u ∈ O_X ∨ C'.disc.disc.core u ∈ O_X) →
      C'.disc.disc.core u = C.disc.disc.core u := fun u hu => by
    rcases hu with h1 | h2
    · have hsl : C_slid.disc.disc.core u = C.disc.disc.core u := (hCsl_core u).trans (hΦsl_OX1 _ h1.1)
      exact (hC'_OX3 u (Or.inl (hsl.symm ▸ h1.2))).trans hsl
    · have h1 := hC'_OX3 u (Or.inr h2.2)
      have hslOX : C_slid.disc.disc.core u ∈ O_X := h1 ▸ h2
      exact h1.trans (Φ_sl.injective ((hCsl_core u).symm.trans (hΦsl_OX1 _ hslOX.1).symm)).symm
  refine ⟨C', S_oth', O_X, hSoth'_α, hSoth'_sub, hDisj_S3,
    fun r => hC'_disj_Koth'.mono_right (subset_iUnion (fun r' => (S_oth' r').closedCarrier) r),
    by convert hDN_fin using 1; ext p; change (p.1 ≠ p.2 ∧ D_fixed.disc.core p.1 = D_fixed.disc.core p.2) ↔ _; simp [hDF_core],
    C'.disc.disc.disjoint_K.mono_left C'.disc.disc.range_core_subset, ?_, hK_inter, hK_pt,
    hOX1_o.inter hKbad_cpt.isClosed.isOpen_compl, subset_inter hX_OX1 hX_OX3, hOX_pt, ?_⟩
  · rintro _ ⟨x, rfl⟩
    have hnS3 : C'.disc.disc.core x ∉ T6.Φ '' S3.image := Set.disjoint_left.mp hDisj_S3 ⟨x, rfl⟩
    have hnOth : C'.disc.disc.core x ∉ K_oth' := Set.disjoint_left.mp hC'_disj_Koth' ⟨x, rfl⟩
    have hnObs : C'.disc.disc.core x ∉ OG.obstacleWExt :=
      Set.disjoint_left.mp (C'.disc.disc.disjoint_K.mono_left C'.disc.disc.range_core_subset) ⟨x, rfl⟩
    change D_fixed.disc.core x ∉ _ at hnS3 hnOth hnObs
    change D_fixed.disc.core x ∈ _
    rw [hDF_core x] at hnS3 hnOth hnObs ⊢
    by_cases hNew : ∃ q : Fin N, ‖(x : Euc2) - (y_hit q).1‖ < ρ_step ∧ D_N.disc.core x ∈ Zone q
    · obtain ⟨q, _, hZ⟩ := hNew
      have hΩ := hZone_sub_Ω q hZ
      exact Or.inr ⟨Or.inr hΩ.1, hΩ.2⟩
    · have hEq_sl : D_N.disc.core x = C_slid.disc.disc.core x := by
        rw [← hC1_core x]
        by_cases hall : ∀ q : Fin N, ρ_step ≤ ‖(x : Euc2) - (y_hit q).1‖
        · exact hDN_out x (fun q _ => hall q)
        · push Not at hall; obtain ⟨q, hq⟩ := hall
          rcases hDN_in x q q.2 hq with hEq | hZ
          · exact hEq
          · exact (hNew ⟨q, hq, hZ⟩).elim
      rw [hEq_sl, hCsl_core x] at hnS3 hnOth hnObs ⊢
      by_cases hW : C.disc.disc.core x ∈ T6.Φ '' T6.W
      · by_cases hK : Φ_sl (C.disc.disc.core x) ∈ K_other
        · exact Or.inl ⟨x, (Φ_sl.injective (hΦsl_Z _ (Or.inl (Or.inl (Or.inl hK))))).symm⟩
        · have hW' : Φ_sl (C.disc.disc.core x) ∈ T6.Φ '' T6.W := by
            by_contra hno
            exact hno ((Φ_sl.injective (hΦsl_out _ hno)).symm ▸ hW)
          exact Or.inr ⟨Or.inl hW', fun h => by rcases h with ((h1 | h2) | h3) | h4; exact hK h1; exact hnOth h2; exact hnS3 h3; exact hnObs h4⟩
      · left; rw [hΦsl_out _ hW]; exact ⟨x, rfl⟩
  · intro u hu
    have hsl : C_slid.disc.disc.core u = C.disc.disc.core u := (hCsl_core u).trans (hΦsl_OX1 _ hu.1)
    have h1 : discCoreMap4D C'.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D C_slid.disc.disc := by
      by_cases huo : (u : Euc2) ∈ OpenD2
      · have hgt : ∀ q : Fin N, q.1 < N → ρ_step < ‖(u : Euc2) - (y_hit q).1‖ := fun q _ => by
          by_contra hle; push Not at hle
          exact (hsl.symm ▸ hu.2) (Or.inr (mem_iUnion.mpr ⟨q, u, hle, hC1_core u⟩))
        exact (hDF_cm_open u.1 huo).trans ((hDN_nhds u huo hgt).trans (Filter.EventuallyEq.of_eq hC1_cm))
      · have hu1 : ‖(u : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp (by simpa [OpenD2, mem_ball_zero_iff] using huo))
        exact (p181_03a2_collar_nhds_of_bdy D_fixed.disc C1.disc.disc hDF_germ hu1).trans
          (Filter.EventuallyEq.of_eq hC1_cm)
    have h2 : discCoreMap4D C_slid.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc.disc :=
      (Filter.EventuallyEq.of_eq (funext hCsl_cm)).trans
        (p1bStep2_diffeo_ev_eq_at C.disc Φ_sl hOX1_o hΦsl_OX1 hu.1)
    exact h1.trans h2

end UniDual03D2Stage3ClearWithSlots

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniDual_03D2_slot_disj_base_nonReg
#print axioms Poincare4DModern.Core.p1bStep3_uniDual_03D2_stage3_clear_hits_with_slots
