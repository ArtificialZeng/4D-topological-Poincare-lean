import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_01A_Pi1Helpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Fill & Twist 01B: `r₁`-Free Stage-1 Child Interior `π₁`-Nullity
(`OAI_SwarmP1BDirect_Step3_FillTwist_01B_Stage1ChildPi14D`)

Exports `p1bStep3_stage1_child_inessential_avoiding` and `p1bStep3_stage1_child_inessential`:
for each Stage-1 child `dec.h₁ i₁`, yields an open `U_in' ⊆ W'` containing the **entire**
`T6.Φ '' (dec.h₁ i₁).interiorSupport` (`= T6.Φ '' ((dec.h₁ i₁).support \ dec.r₁.support)`)
with `InessentialIn W' U_in'` inside `W' := W_pi1 \ (r₁ ∪ L_min ∪ outerCollarClosedHalf)` (3-hop!).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section Stage1ChildPi1

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

set_option maxHeartbeats 800000 in
/-- **`r₁`-Free Stage-1 Child Interior `π₁`-Nullity (`p1bStep3_stage1_child_inessential_avoiding`)**:
For each Stage-1 child `dec.h₁ i₁` and ANY closed `Z_excl ⊆ T6.baseCarrier` disjoint from
`T6.Φ '' (dec.h₁ i₁).interiorSupport`, produces an open `U_in' ⊆ W_pi1 \ Z_excl` containing the
**entire** `T6.Φ '' (dec.h₁ i₁).interiorSupport` (`= T6.Φ '' ((dec.h₁ i₁).support \ dec.r₁.support)`)
with `InessentialIn (W_pi1 \ Z_excl) U_in'`. -/
theorem p1bStep3_stage1_child_inessential_avoiding
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    {W_pi1 Z_excl : Set M} (hW_open : IsOpen W_pi1) (hZ_cl : IsClosed Z_excl)
    (hW_sub : T6.Φ '' T6.W ⊆ W_pi1) (hZ_base : Z_excl ⊆ T6.baseCarrier)
    (cap7 : ∀ t : T6.tower.Terminal,
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        (T6.tower.terminalBoundary t) T6.Φ (T6.D_o t) (T6.U_mod t))
    (hCap_sub : ∀ t, range (cap7 t).disc.disc.core ⊆ W_pi1)
    (hCap_open : ∀ t, Disjoint
      ((cap7 t).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      T6.baseCarrier)
    (i₁ : dec.r₁.Outlet)
    (hint_disj : Disjoint (T6.Φ '' (dec.h₁ i₁).interiorSupport) Z_excl) :
    ∃ U_in' : Set M,
      IsOpen U_in' ∧
      T6.Φ '' (dec.h₁ i₁).interiorSupport ⊆ U_in' ∧
      U_in' ⊆ W_pi1 \ Z_excl ∧
      InessentialIn (W_pi1 \ Z_excl) U_in' := by
  classical
  have : LocallyPathConnectedSpace M := ft01_locallyPathConnected_manifold
  let W' := W_pi1 \ Z_excl
  let r₂ := dec.r₂ i₁
  let h₂ := dec.h₂ i₁
  let C := r₂.surface.sites
  let f := r₂.surface.parametrization
  let g : ℂ → complexTwoSpace := f ∘ C.planeInclusion
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach r₂ h₂).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  let W_sub : Set complexTwoSpace := T6.W ∩ T6.Φ ⁻¹' W'
  obtain ⟨chart_sub, hWso, hVso, hVW', hcs_eq⟩ :=
    ft01_restrict_chart T6.openW T6.openV (hW_open.sdiff hZ_cl)
      T6.smooth.continuousOn T6.chart T6.chart_eq
  have hΦc : ContinuousOn T6.Φ W_sub := T6.smooth.continuousOn.mono inter_subset_left
  have hΦi : InjOn T6.Φ W_sub := T6.injective.mono inter_subset_left
  have hh1_sub_W : (dec.h₁ i₁).support ⊆ T6.W := fun x hx =>
    T6.base_sub (Or.inl (by rw [dec.eq₁]; exact Tower.child_subset dec.h₁ i₁ hx))
  have hint_sub_Ws : (dec.h₁ i₁).interiorSupport ⊆ W_sub := fun z hz =>
    ⟨hh1_sub_W hz.1, hW_sub ⟨z, hh1_sub_W hz.1, rfl⟩,
      Set.disjoint_left.mp hint_disj ⟨z, hz, rfl⟩⟩
  have hh2_sub_int (i₂ : r₂.Outlet) : (h₂ i₂).support ⊆ (dec.h₁ i₁).interiorSupport := by
    intro x hx; rw [dec.eq₂ i₁]
    refine ⟨Tower.child_subset h₂ i₂ hx, fun hb => ?_⟩
    have hcont : x ∈ (h₂ i₂).attachingBoundary.support :=
      ha₂.contact i₂ ▸ ⟨subset_union_left (r₂.surface.attachingBoundary_subset_image hb), hx⟩
    rw [(ha₂.entry i₂).framedCircle_image_eq] at hcont
    exact (r₂.surface.outgoingBoundary_subset_interior i₂.1 hcont).2 hb
  -- Step 1: Apply gated `p1bStep3_tower_hasInessentialNeighborhood` to every Stage-2 child `h₂ i₂`.
  have hchild (i₂ : r₂.Outlet) :
      HasInessentialNeighborhood W' (T6.Φ '' (h₂ i₂).support) ∧
      TrivialBoundaryTransport W' (T6.Φ ∘ (h₂ i₂).attachingBoundary.circle) :=
    p1bStep3_subtower_inessential_avoiding T6 hW_open hZ_cl hW_sub (ha₂.sub i₂)
      ((hh2_sub_int i₂).trans (fun _ h => hh1_sub_W h.1))
      (hint_disj.mono_left (image_mono (hh2_sub_int i₂)))
      (ft01_h2_term_fills dec hCap_sub hCap_open hZ_base i₁ i₂
        (hint_disj.mono_left (image_mono (hh2_sub_int i₂))))
  have hgen : ∀ p ∈ C.sites, ∀ tf : TorusFactor,
      TrivialBoundaryTransport W' (T6.Φ ∘ f ∘ C.generatingCircle p tf) := fun p hp tf => by
    let i₂ : r₂.Outlet := ⟨(⟨p, hp⟩, tf), Or.inl rfl⟩
    have htr := (hchild i₂).2
    rw [(ha₂.entry i₂).circle_eq] at htr
    simpa [TowerStage.outletCircle, FramedSurface.circle_outgoingBoundary, i₂, f] using htr
  -- Step 2: Shrink radius `1 - η < ρ' < ρ < 1` strictly outside all handle sites of `r₂`.
  obtain ⟨η, hη0, hη_half, hη_sites⟩ := p1bStep3_sites_exists_eta C
  let ρ' : ℝ := 1 - 3 * η / 4
  let ρ : ℝ := 1 - η / 2
  have hρ'_pos : 0 < ρ' := by dsimp [ρ']; linarith
  have hρ'_lt_ρ : ρ' < ρ := by dsimp [ρ', ρ]; linarith
  have hρ_pos : 0 < ρ := hρ'_pos.trans hρ'_lt_ρ
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith
  have hsite_lt (p : ScaledDisk) (hp : p ∈ C.sites) {z : ℂ} (hz : z ∈ p.closedDisk) : ‖z‖ < ρ' := by
    rcases hz with ⟨u, hu, rfl⟩
    calc ‖p.parametrize u‖ = ‖p.center + p.radius • u‖ := rfl
      _ ≤ ‖p.center‖ + ‖p.radius • u‖ := norm_add_le _ _
      _ = ‖p.center‖ + p.radius * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg p.radius_pos.le]
      _ ≤ ‖p.center‖ + p.radius * 1 := by
          have := mem_closedUnitDisk_iff.mp hu; nlinarith [p.radius_pos]
      _ < 1 - η := by linarith [p.radius_pos, hη_sites p hp]
      _ < ρ' := by dsimp [ρ']; linarith
  have hring_mem {z : ℂ} (hlo : ρ' ≤ ‖z‖) (hhi : ‖z‖ ≤ 1) : z ∈ C.puncturedDisk := by
    refine ⟨mem_closedUnitDisk_iff.mpr hhi, C.mem_puncturedPlane_iff.mpr fun p hp => ?_⟩
    exact (p.not_mem_openDisk_iff).mp fun hmem =>
      not_lt_of_ge hlo (hsite_lt p hp (p.openDisk_subset_closedDisk hmem))
  have hfc : ContinuousOn f C.surface := r₂.surface.continuousOn_parametrization
  have hfi : InjOn f C.surface := r₂.surface.embeddingOn_parametrization.injOn
  have hv : MapsTo C.planeInclusion C.puncturedDisk C.surface := fun _ => C.plane_mem_surface
  have hgc : ContinuousOn g C.puncturedDisk := hfc.comp C.puncturedDisk_cont hv
  have hgi : InjOn g C.puncturedDisk :=
    hfi.comp (C.diffeoOn_planeInclusion.injOn.mono C.puncturedDisk_subset_chart) hv
  have hg_int {z : ℂ} (hz : z ∈ C.puncturedDisk) (hlt : ‖z‖ < 1) : g z ∈ (dec.h₁ i₁).interiorSupport := by
    rw [dec.eq₂ i₁]
    refine ⟨Tower.stage h₂ (Or.inl ⟨C.planeInclusion z, hv hz, rfl⟩), fun hb => ?_⟩
    change g z ∈ r₂.surface.attachingBoundary.support at hb
    rw [r₂.surface.attachingBoundary.image_eq_range_circle] at hb
    rcases hb with ⟨u, hu⟩
    have hu_eq : r₂.surface.attachingBoundary.circle u = g u.1 := by
      simp [g, f, C, FramedSurface.circle_attachingBoundary, HandleSites.boundaryCircle, restrictedFamily]
    rw [hu_eq] at hu
    have hzu := hgi (C.unitCircle_subset_puncturedDisk (mem_unitCircleSet.mpr (unitSphere.unit u))) hz hu
    have : ‖u.1‖ = 1 := unitSphere.unit u
    linarith [hzu ▸ hlt]
  have htor_int (p : ScaledDisk) (hp : p ∈ C.sites) {t : twoTorus} (ht : t ∈ puncturedTorus) :
      f (C.torusInclusion p t) ∈ (dec.h₁ i₁).interiorSupport := by
    rw [dec.eq₂ i₁]
    refine ⟨Tower.stage h₂ (Or.inl ⟨_, C.torus_mem_surface hp t ht, rfl⟩), fun hb => ?_⟩
    change f (C.torusInclusion p t) ∈ r₂.surface.attachingBoundary.support at hb
    rw [r₂.surface.attachingBoundary.image_eq_range_circle] at hb
    rcases hb with ⟨u, hu⟩
    have hu_eq : r₂.surface.attachingBoundary.circle u = g u.1 := by
      simp [g, f, C, FramedSurface.circle_attachingBoundary, HandleSites.boundaryCircle, restrictedFamily]
    rw [hu_eq] at hu
    have heq := hfi (hv (C.unitCircle_subset_puncturedDisk (mem_unitCircleSet.mpr (unitSphere.unit u))))
      (C.torus_mem_surface hp t ht) hu
    obtain ⟨w, hw, hw_eq, _⟩ := C.exists_circle_coordinates hp
      (C.unitCircle_subset_puncturedDisk (mem_unitCircleSet.mpr (unitSphere.unit u))).2 ht heq
    have hlt := hsite_lt p hp (show u.1 ∈ p.closedDisk from
      ⟨w, mem_closedUnitDisk_iff.mpr (mem_unitCircleSet.mp hw).le, hw_eq.symm⟩)
    linarith [unitSphere.unit u, hρ'_lt_ρ, hρ_lt1]
  -- Step 3: Compact base disk `D_ρ := C.puncturedDisk ∩ closedBall 0 ρ` is inessential in `W'`.
  let D_ρ : Set ℂ := C.puncturedDisk ∩ closedBall (0 : ℂ) ρ
  have hDρ_cpt : IsCompact D_ρ := C.isCompact_puncturedDisk.inter_right isClosed_closedBall
  have hclamp_Dρ (z : ℂ) (hz : z ∈ C.puncturedDisk) : clampRadius ρ z ∈ D_ρ := by
    rcases le_total ‖z‖ ρ with hle | hge
    · rw [clampRadius_of_norm_le hρ_pos hle]; exact ⟨hz, mem_closedBall_zero_iff.mpr hle⟩
    · have hn : ‖clampRadius ρ z‖ = ρ := norm_clampRadius_of_ge hρ_pos hge
      exact ⟨hring_mem (by linarith) (by linarith), mem_closedBall_zero_iff.mpr hn.le⟩
  have hDρ_iness : HasInessentialNeighborhood W' (T6.Φ '' (g '' D_ρ)) := by
    have hKc := hDρ_cpt.image_of_continuousOn (hgc.mono inter_subset_left)
    obtain ⟨hinv_c, hinv_m, hinv_e⟩ := invFunOn_spec hDρ_cpt (hgc.mono inter_subset_left)
      (hgi.mono inter_subset_left)
    obtain ⟨j, hj_c, hj_eq⟩ := tietze_flat hKc.isClosed hinv_c
    let r_ρ : complexTwoSpace → ℂ := clampRadius ρ ∘ C.avoidSites ∘ j
    let U₀ := W_sub ∩ j ⁻¹' C.siteCentersᶜ
    have hU₀o : IsOpen U₀ := hWso.inter (C.finite_siteCenters.isClosed.isOpen_compl.preimage hj_c)
    have hKU₀ : g '' D_ρ ⊆ U₀ := fun z hz => by
      rcases hz with ⟨w, hw, rfl⟩
      exact ⟨hint_sub_Ws (hg_int hw.1 ((mem_closedBall_zero_iff.mp hw.2).trans_lt hρ_lt1)),
        by rw [mem_preimage, hj_eq ⟨w, hw, rfl⟩]; exact C.puncturedPlane_avoids_centers (hinv_m ⟨w, hw, rfl⟩).1.2⟩
    have hrρ_c : ContinuousOn r_ρ U₀ := fun z hz =>
      ((continuous_clampRadius hρ_pos).continuousAt.comp
        ((C.avoidSites_cont.continuousAt
          (C.finite_siteCenters.isClosed.isOpen_compl.mem_nhds hz.2)).comp
          hj_c.continuousAt)).continuousWithinAt
    have hrρ_m : MapsTo r_ρ U₀ D_ρ := fun _ hz => hclamp_Dρ _ (C.avoidSites_mem_puncturedDisk hz.2)
    have hrρ_fix : ∀ z ∈ g '' D_ρ, g (r_ρ z) = z := fun z hz => by
      have hjz : j z ∈ D_ρ := by rw [hj_eq hz]; exact hinv_m hz
      dsimp only [r_ρ, comp_apply]
      rw [C.avoidSites_puncturedDisk hjz.1, clampRadius_of_norm_le hρ_pos (mem_closedBall_zero_iff.mp hjz.2),
        hj_eq hz]
      exact (hinv_e hz).symm
    obtain ⟨U_m, hUmo, hKUm, hUmU₀, hHom⟩ := ft01_open_straightLine_retract hWso hU₀o
      inter_subset_left hKU₀ ((hgc.mono inter_subset_left).comp hrρ_c hrρ_m) hrρ_fix
    refine ⟨T6.Φ '' U_m, ft01_open_image_via_chart hVso chart_sub hcs_eq hUmo (hUmU₀.trans inter_subset_left),
      image_mono hKUm, (image_mono (hUmU₀.trans inter_subset_left)).trans hVW',
      ft01_hasIness_of_retract hVso hVW' hΦc chart_sub hcs_eq hUmo (hUmU₀.trans inter_subset_left) hHom ?_⟩
    intro G _ H hH δ hδ hde
    have hmap_W' : MapsTo (T6.Φ ∘ g ∘ clampRadius ρ) C.puncturedDisk W' := fun w hw =>
      hVW' ⟨_, hint_sub_Ws (hg_int (hclamp_Dρ w hw).1
        ((mem_closedBall_zero_iff.mp (hclamp_Dρ w hw).2).trans_lt hρ_lt1)), rfl⟩
    have hcont_cl : ContinuousOn (T6.Φ ∘ g ∘ clampRadius ρ) C.puncturedDisk :=
      hΦc.comp ((hgc.mono inter_subset_left).comp (continuous_clampRadius hρ_pos).continuousOn hclamp_Dρ)
        fun w hw => hint_sub_Ws (hg_int (hclamp_Dρ w hw).1
          ((mem_closedBall_zero_iff.mp (hclamp_Dρ w hw).2).trans_lt hρ_lt1))
    have htriv_disk : TrivialHolonomyOn (fun l => H ((T6.Φ ∘ g ∘ clampRadius ρ) ∘ l)) C.puncturedDisk :=
      C.puncturedDisk_trivialHolonomy (hH.pullback hcont_cl hmap_W') fun p hp l hl hle => by
      have htor_c : ContinuousOn (T6.Φ ∘ f ∘ C.torusInclusion p) puncturedTorus :=
        hΦc.comp (hfc.comp ((C.diffeoOn_torusInclusion hp).cont.mono puncturedTorus_subset_chart)
          (C.torus_mem_surface hp)) fun _ ht => hint_sub_Ws (htor_int p hp ht)
      have htor_m : MapsTo (T6.Φ ∘ f ∘ C.torusInclusion p) puncturedTorus W' :=
        fun _ ht => hVW' ⟨_, hint_sub_Ws (htor_int p hp ht), rfl⟩
      have hcomm : Commute (H (circlePath (T6.Φ ∘ f ∘ C.generatingCircle p .first)))
          (H (circlePath (T6.Φ ∘ f ∘ C.generatingCircle p .second))) := by
        rw [(hgen p hp .first).trivialTransport H hH]; exact Commute.one_left _
      let b := punctureDisk.parametrize ∘ p.inverse.parametrize
      have ht := trivialHolonomy_puncturedSquare (hH.pullback htor_c htor_m) hcomm
        (hl.comp (punctureDisk.continuous_parametrize.comp p.inverse.continuous_parametrize).continuousOn
          fun {x} wx => by
            have e := mem_image_of_mem punctureDisk.parametrize (ScaledDisk.mem_image_iff.mp wx)
            exact ⟨openUnitSquare_subset (seam_subset_openSquare e),
              punctureDisk.attachingEdge_avoids_openDisk e⟩)
        (congrArg b hle)
      have hu : (T6.Φ ∘ f ∘ C.torusInclusion p) ∘ torusParam ∘ (b ∘ l) =
          (T6.Φ ∘ g ∘ clampRadius ρ) ∘ l := by
        funext t
        have hlt : ‖l t‖ < ρ := (hsite_lt p hp (by
          have hm : l t ∈ p.attachingEdge := hl.mapsInto t
          exact ⟨p.inverse.parametrize (l t),
            mem_closedUnitDisk_iff.mpr (mem_unitCircleSet.mp (ScaledDisk.mem_image_iff.mp hm)).le,
            p.parametrize_op ..⟩)).trans hρ'_lt_ρ
        change T6.Φ (f (C.torusInclusion p (torusParam (b (l t))))) =
          T6.Φ (f (C.planeInclusion (clampRadius ρ (l t))))
        rw [clampRadius_of_norm_le hρ_pos hlt.le]
        exact congrArg (T6.Φ ∘ f)
          ((C.circle_identification hp (ScaledDisk.mem_image_iff.mp (hl.mapsInto t))).symm.trans
            (congrArg C.planeInclusion (p.parametrize_op ..)))
      exact (congrArg H hu).symm.trans ht
    have hlp : ContinuousInto (r_ρ ∘ δ) C.puncturedDisk :=
      ⟨hrρ_c.comp_continuous hδ.continuous fun t => hUmU₀ (hδ.mapsInto t),
        fun t => (hrρ_m (hUmU₀ (hδ.mapsInto t))).1⟩
    have hcl_id : (T6.Φ ∘ g ∘ clampRadius ρ) ∘ (r_ρ ∘ δ) = (T6.Φ ∘ g ∘ r_ρ) ∘ δ := by
      funext t; change T6.Φ (g (clampRadius ρ (r_ρ (δ t)))) = T6.Φ (g (r_ρ (δ t)))
      rw [clampRadius_of_norm_le hρ_pos (mem_closedBall_zero_iff.mp (hrρ_m (hUmU₀ (hδ.mapsInto t))).2)]
    rw [show (T6.Φ ∘ (g ∘ r_ρ)) ∘ δ = (T6.Φ ∘ g ∘ clampRadius ρ) ∘ (r_ρ ∘ δ) from hcl_id.symm]
    exact htriv_disk hlp (congrArg r_ρ hde)
  -- Step 4: Glue all handles `torusInclusion p '' puncturedTorus` onto `D_ρ`.
  let S_ρ := C.planeInclusion '' D_ρ ∪ ⋃ p ∈ C.sites, C.torusInclusion p '' puncturedTorus
  have hSρ_sub_int : f '' S_ρ ⊆ (dec.h₁ i₁).interiorSupport := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩ | ht, rfl⟩
    · exact hg_int hw.1 ((mem_closedBall_zero_iff.mp hw.2).trans_lt hρ_lt1)
    · rcases mem_iUnion₂.mp ht with ⟨p, hp, t, htm, rfl⟩; exact htor_int p hp htm
  have hSρ_iness : HasInessentialNeighborhood W' (T6.Φ '' (f '' S_ρ)) := by
    suffices ∀ S : Set ScaledDisk, S.Finite → S ⊆ C.sites →
        HasInessentialNeighborhood W' (T6.Φ '' (f '' (C.planeInclusion '' D_ρ ∪
          ⋃ p ∈ S, C.torusInclusion p '' puncturedTorus))) from this _ C.finite Subset.rfl
    intro S hSf
    induction S, hSf using Set.Finite.induction_on with
    | empty =>
      intro _
      simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty, union_empty]
      rw [← image_comp f C.planeInclusion]; exact hDρ_iness
    | @insert p S hpS hSf ih =>
      intro hsub; obtain ⟨hp, hS⟩ := insert_subset_iff.mp hsub
      rw [biUnion_insert, union_comm (C.torusInclusion p '' _), ← union_assoc, image_union, image_union]
      let K_s := C.planeInclusion '' D_ρ ∪ ⋃ q ∈ S, C.torusInclusion q '' puncturedTorus
      have hKv : K_s ⊆ C.surface := union_subset (image_subset_iff.mpr fun _ h => hv h.1)
        (iUnion₂_subset fun q hq => image_subset_iff.mpr (C.torus_mem_surface (hS hq)))
      have hK_W : f '' K_s ⊆ W_sub := by
        rintro _ ⟨x, hx, rfl⟩
        exact hint_sub_Ws (hSρ_sub_int ⟨x,
          hx.elim Or.inl (fun h => Or.inr (biUnion_mono hS (fun _ _ => Subset.rfl) h)), rfl⟩)
      have htp_W : f '' (C.torusInclusion p '' puncturedTorus) ⊆ W_sub := by
        rintro _ ⟨_, ⟨_, ht, rfl⟩, rfl⟩; exact hint_sub_Ws (htor_int p hp ht)
      have htc := (C.diffeoOn_torusInclusion hp).cont.mono puncturedTorus_subset_chart
      have hKc : IsCompact K_s := (hDρ_cpt.image_of_continuousOn (C.puncturedDisk_cont.mono inter_subset_left)).union
        (hSf.isCompact_biUnion fun q hq => isCompact_puncturedTorus.image_of_continuousOn
          ((C.diffeoOn_torusInclusion (hS hq)).cont.mono puncturedTorus_subset_chart))
      refine HasInessentialNeighborhood.union
        ((hKc.image_of_continuousOn (hfc.mono hKv)).image_of_continuousOn (hΦc.mono hK_W))
        (((isCompact_puncturedTorus.image_of_continuousOn htc).image_of_continuousOn
          (hfc.mono (image_subset_iff.mpr (C.torus_mem_surface hp)))).image_of_continuousOn (hΦc.mono htp_W))
        ?_ (ih hS) ?_
      · rw [← hΦi.image_inter hK_W htp_W, ← hfi.image_inter hKv (image_subset_iff.mpr (C.torus_mem_surface hp))]
        have hKinter : K_s ∩ C.torusInclusion p '' puncturedTorus =
            C.torusInclusion p '' (diskInTorus '' unitCircleSet) := by
          ext x; constructor
          · rintro ⟨⟨w, hw, rfl⟩ | s, t, b, hEq⟩
            · obtain ⟨_, u, -, rfl⟩ := C.exists_circle_coordinates hp hw.1.2 b hEq.symm
              exact ⟨_, mem_image_of_mem _ u, hEq⟩
            · obtain ⟨q, t', _, m, z⟩ := mem_iUnion₂.mp s
              exact (hpS ((C.torusInclusion_eq (hS t') hp (puncturedTorus_subset_chart m)
                (puncturedTorus_subset_chart b) (z.trans hEq.symm)).1 ▸ t')).elim
          · rintro ⟨_, ⟨w, u, rfl⟩, rfl⟩
            have hlt := (hsite_lt p hp ⟨w, mem_closedUnitDisk_iff.mpr (mem_unitCircleSet.mp u).le, rfl⟩).trans hρ'_lt_ρ
            exact ⟨Or.inl ⟨_, ⟨C.circle_mem_puncturedDisk hp u, mem_closedBall_zero_iff.mpr hlt.le⟩,
              C.circle_identification hp u⟩, _, diskInTorus_mem_of_circle u, rfl⟩
        rw [hKinter]
        exact (((preconnected_unitCircle.image diskInTorus continuous_diskInTorus.continuousOn).image _
          (htc.mono (image_subset_iff.mpr fun _ d => diskInTorus_mem_of_circle d))).image f
          (hfc.mono (by rintro _ ⟨_, ⟨_, u, rfl⟩, rfl⟩; exact C.torus_mem_surface hp _ (diskInTorus_mem_of_circle u)))).image T6.Φ
          (hΦc.mono (by rintro _ ⟨_, ⟨_, ⟨_, u, rfl⟩, rfl⟩, rfl⟩; exact hint_sub_Ws (htor_int p hp (diskInTorus_mem_of_circle u))))
      · rw [← image_comp f (C.torusInclusion p)]
        exact ft01_puncturedTorus_hasIness hWso hVso hVW' hΦc chart_sub hcs_eq
          (hfc.comp htc (C.torus_mem_surface hp))
          (fun _ ht => hint_sub_Ws (htor_int p hp ht))
          (hfi.comp ((C.diffeoOn_torusInclusion hp).injOn.mono puncturedTorus_subset_chart) (C.torus_mem_surface hp))
          (hgen p hp)
  -- Step 5: Glue all Stage-2 children `(h₂ i₂).support` onto `f '' S_ρ` → compact `K_ρ`.
  let K_ρ : Set complexTwoSpace := f '' S_ρ ∪ ⋃ i₂ : r₂.Outlet, (h₂ i₂).support
  have hSρ_cpt : IsCompact (f '' S_ρ) :=
    ((hDρ_cpt.image_of_continuousOn (C.puncturedDisk_cont.mono inter_subset_left)).union
      (C.finite.isCompact_biUnion fun p hp => isCompact_puncturedTorus.image_of_continuousOn
        ((C.diffeoOn_torusInclusion hp).cont.mono puncturedTorus_subset_chart))).image_of_continuousOn
      (hfc.mono (union_subset (image_subset_iff.mpr fun _ h => hv h.1)
        (iUnion₂_subset fun _ hp => image_subset_iff.mpr (C.torus_mem_surface hp))))
  have hKρ_cpt : IsCompact K_ρ := hSρ_cpt.union (isCompact_iUnion fun i₂ => (h₂ i₂).compact_support)
  have hKρ_iness : HasInessentialNeighborhood W' (T6.Φ '' K_ρ) := by
    have : Finite r₂.Outlet := inferInstance
    suffices ∀ S : Set r₂.Outlet, S.Finite →
        HasInessentialNeighborhood W' (T6.Φ '' (f '' S_ρ ∪ ⋃ i₂ ∈ S, (h₂ i₂).support)) by
      simpa [K_ρ] using this univ finite_univ
    intro S hSf
    induction S, hSf using Set.Finite.induction_on with
    | empty => simpa using hSρ_iness
    | @insert i₂ S hi₂S hSf ihS =>
      rw [biUnion_insert, union_comm ((h₂ i₂).support), ← union_assoc, image_union]
      let K_s := f '' S_ρ ∪ ⋃ o' ∈ S, (h₂ o').support
      have hKs_W : K_s ⊆ W_sub := union_subset (hSρ_sub_int.trans hint_sub_Ws)
        (iUnion₂_subset fun o' _ => (hh2_sub_int o').trans hint_sub_Ws)
      have ho_W : (h₂ i₂).support ⊆ W_sub := (hh2_sub_int i₂).trans hint_sub_Ws
      refine HasInessentialNeighborhood.union
        ((hSρ_cpt.union (hSf.isCompact_biUnion fun o' _ => (h₂ o').compact_support)).image_of_continuousOn
          (hΦc.mono hKs_W))
        ((h₂ i₂).compact_support.image_of_continuousOn (hΦc.mono ho_W)) ?_ ihS (hchild i₂).1
      rw [← hΦi.image_inter hKs_W ho_W]
      have hinter : K_s ∩ (h₂ i₂).support = (h₂ i₂).attachingBoundary.support := by
        ext x; constructor
        · rintro ⟨hr | hcs, hxo⟩
          · refine ha₂.contact i₂ ▸ ⟨Or.inl ?_, hxo⟩
            rcases hr with ⟨y, ⟨w, hw, rfl⟩ | h, rfl⟩
            · exact ⟨C.planeInclusion w, hv hw.1, rfl⟩
            · rcases mem_iUnion₂.mp h with ⟨p, hp, t, htm, rfl⟩
              exact ⟨C.torusInclusion p t, C.torus_mem_surface hp t htm, rfl⟩
          · rcases mem_iUnion₂.mp hcs with ⟨o', ho'S, hxo'⟩
            have hne : o' ≠ i₂ := fun h => hi₂S (h ▸ ho'S)
            have hsub := ha₂.sibling_inter_subset (i := o') (j := i₂) hne ⟨hxo', hxo⟩
            have : x ∈ r₂.support ∩ (h₂ i₂).support := ⟨hsub, hxo⟩
            rwa [ha₂.contact i₂] at this
        · intro hb
          have hmem : x ∈ (r₂.outletCircle i₂).support := (ha₂.entry i₂).framedCircle_image_eq ▸ hb
          rw [(r₂.outletCircle i₂).image_eq_range_circle] at hmem
          rcases hmem with ⟨u, rfl⟩
          have hx_in : (r₂.outletCircle i₂).circle u ∈ (h₂ i₂).support :=
            ((ha₂.contact i₂).symm ▸ hb : (r₂.outletCircle i₂).circle u ∈ r₂.support ∩ (h₂ i₂).support).2
          refine ⟨Or.inl ⟨C.generatingCircle i₂.1.1.1 i₂.1.2 u,
            Or.inr (mem_iUnion₂.mpr ⟨i₂.1.1.1, i₂.1.1.2, i₂.1.2.coordinateCircle u,
              axes_subset_puncturedTorus (coordinateCircle_axes ..), rfl⟩), ?_⟩, hx_in⟩
          exact (congrFun (r₂.surface.circle_outgoingBoundary i₂.1) u).symm
      rw [hinter]
      exact (FramedCircle.isPreconnected_image _).image T6.Φ
        (hΦc.mono ((ha₂.contact i₂ ▸ inter_subset_right).trans ho_W))
  -- Step 6: Open boundary annulus `g '' {ρ ≤ ‖z‖ < 1}` retracts radially onto `g '' {‖z‖ = ρ} ⊆ K_ρ`!
  obtain ⟨A_core, hAo, hKρ_A, _, hA_iness⟩ := hKρ_iness
  let A_mod := W_sub ∩ T6.Φ ⁻¹' A_core
  have hAmo : IsOpen A_mod := hΦc.isOpen_inter_preimage hWso hAo
  have hKρ_Am : K_ρ ⊆ A_mod := fun z hz => by
    refine ⟨hint_sub_Ws ?_, hKρ_A ⟨z, hz, rfl⟩⟩
    rcases hz with hs | hc
    · exact hSρ_sub_int hs
    · rcases mem_iUnion.mp hc with ⟨i₂, hi₂⟩; exact hh2_sub_int i₂ hi₂
  let Ann_cl : Set ℂ := {z : ℂ | ρ' ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  have hAnn_sub : Ann_cl ⊆ C.puncturedDisk := fun _ h => hring_mem h.1 h.2
  have hAnn_cpt : IsCompact Ann_cl := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    fun _ h => mem_closedBall_zero_iff.mpr h.2
  obtain ⟨hj_inv_c, hj_inv_m, hj_inv_e⟩ := invFunOn_spec hAnn_cpt (hgc.mono hAnn_sub) (hgi.mono hAnn_sub)
  obtain ⟨j_a, hja_c, hja_eq⟩ := tietze_flat (hAnn_cpt.image_of_continuousOn (hgc.mono hAnn_sub)).isClosed hj_inv_c
  let Ann_op : Set ℂ := {z : ℂ | ρ' < ‖z‖ ∧ ‖z‖ < 1}
  have hAnn_op_o : IsOpen Ann_op :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let U_a0 := W_sub ∩ j_a ⁻¹' Ann_op
  have hUa0_o : IsOpen U_a0 := hWso.inter (hAnn_op_o.preimage hja_c)
  let S_ann := g '' {z : ℂ | ρ ≤ ‖z‖ ∧ ‖z‖ < 1}
  have hSann_sub : S_ann ⊆ U_a0 := by
    rintro _ ⟨w, ⟨hlo, hhi⟩, rfl⟩
    have hwa : w ∈ Ann_cl := ⟨hρ'_lt_ρ.le.trans hlo, hhi.le⟩
    refine ⟨hint_sub_Ws (hg_int (hAnn_sub hwa) hhi), ?_⟩
    change j_a (g w) ∈ Ann_op
    have hinv_w : invFunOn g Ann_cl (g w) = w :=
      hgi.mono hAnn_sub (hj_inv_m ⟨w, hwa, rfl⟩) hwa (hj_inv_e ⟨w, hwa, rfl⟩).symm
    rw [hja_eq ⟨w, hwa, rfl⟩, hinv_w]; exact ⟨hρ'_lt_ρ.trans_le hlo, hhi⟩
  obtain ⟨B_mod, hBmo, hSann_Bm, hBmUa0, hHom_ann⟩ := ft01_open_straightLine_retract hWso hUa0_o
    inter_subset_left hSann_sub
    ((hgc.mono hAnn_sub).comp hja_c.continuousOn fun _ hz => ⟨hz.2.1.le, hz.2.2.le⟩)
    (fun z ⟨w, ⟨hlo, hhi⟩, hwe⟩ => by
      subst hwe
      change g (j_a (g w)) = g w
      rw [hja_eq ⟨w, ⟨hρ'_lt_ρ.le.trans hlo, hhi.le⟩, rfl⟩]
      exact (hj_inv_e ⟨w, ⟨hρ'_lt_ρ.le.trans hlo, hhi.le⟩, rfl⟩).symm)
  have hB_iness : InessentialIn W' (T6.Φ '' B_mod) := by
    refine ft01_hasIness_of_retract hVso hVW' hΦc chart_sub hcs_eq hBmo (hBmUa0.trans inter_subset_left) hHom_ann ?_
    intro G _ H hH δ hδ hde
    let rad_ρ : ℂ → ℂ := fun w => (ρ / ‖w‖) • w
    let h_rad : ℝ × ℂ → ℂ := fun p => ((1 - p.1) + p.1 * (ρ / ‖p.2‖)) • p.2
    have hrad_in (p : ℝ × ℂ) (hp : p ∈ timeInterval ×ˢ Ann_op) : h_rad p ∈ Ann_op := by
      have hw0 : 0 < ‖p.2‖ := hρ'_pos.trans hp.2.1
      have hsc_pos : 0 ≤ (1 - p.1) + p.1 * (ρ / ‖p.2‖) := by
        have := hp.1.1; have := hp.1.2; positivity
      have hn : ‖h_rad p‖ = (1 - p.1) * ‖p.2‖ + p.1 * ρ := by
        dsimp only [h_rad]; rw [norm_smul, Real.norm_of_nonneg hsc_pos, add_mul, mul_assoc,
          div_mul_cancel₀ _ hw0.ne']
      exact ⟨by
          rw [hn]
          rcases eq_or_lt_of_le hp.1.1 with h0 | hpos
          · rw [← h0]; linarith [hp.2.1]
          · nlinarith [hp.1.2, hp.2.1, hρ'_lt_ρ],
        by
          rw [hn]
          rcases eq_or_lt_of_le hp.1.1 with h0 | hpos
          · rw [← h0]; linarith [hp.2.2]
          · nlinarith [hp.1.2, hp.2.2, hρ_lt1]⟩
    have hrad_hom : HomotopicOn g (g ∘ rad_ρ) Ann_op W_sub := by
      refine ⟨g ∘ h_rad, (hgc.mono hAnn_sub).comp ?_ (fun p hp => ⟨(hrad_in p hp).1.le, (hrad_in p hp).2.le⟩),
        fun p hp => hint_sub_Ws (hg_int (hAnn_sub ⟨(hrad_in p hp).1.le, (hrad_in p hp).2.le⟩) (hrad_in p hp).2),
        fun _ _ => by simp [h_rad], fun _ _ => by simp [h_rad, rad_ρ], fun _ _ _ _ m => m.elim⟩
      exact ((continuousOn_const.sub continuousOn_fst).add
        (continuousOn_fst.mul (continuousOn_const.div (continuous_norm.comp continuous_snd).continuousOn
          (by exact fun _ hp => (hρ'_pos.trans hp.2.1).ne')))).smul continuousOn_snd
    have hjd : ContinuousInto (j_a ∘ δ) Ann_op :=
      ⟨hja_c.comp hδ.continuous, fun t => (hBmUa0 (hδ.mapsInto t)).2⟩
    change H ((T6.Φ ∘ g) ∘ (j_a ∘ δ)) = 1
    refine hH.homotopicOn (hrad_hom.join hΦc fun _ hz => hVW' ⟨_, hz, rfl⟩) hjd (congrArg j_a hde) ?_
    have hrad_c : ContinuousOn rad_ρ Ann_op :=
      (continuousOn_const.div continuous_norm.continuousOn (by exact fun _ hw => (hρ'_pos.trans hw.1).ne')).smul
        continuousOn_id
    refine hA_iness H hH ⟨(hΦc.comp ((hgc.mono hAnn_sub).comp hrad_c
        (fun w hw => by
          have hw0 : 0 < ‖w‖ := hρ'_pos.trans hw.1
          have hn : ‖rad_ρ w‖ = ρ := by
            dsimp only [rad_ρ]; rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hw0.ne']
          exact ⟨by linarith [hρ'_lt_ρ], by linarith [hρ_lt1]⟩))
        (fun w hw => by
          have hw0 : 0 < ‖w‖ := hρ'_pos.trans hw.1
          have hn : ‖rad_ρ w‖ = ρ := by
            dsimp only [rad_ρ]; rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hw0.ne']
          exact hint_sub_Ws (hg_int (hring_mem (by linarith) (by linarith)) (by linarith)))).comp_continuous
        hjd.continuous hjd.mapsInto, fun t => ?_⟩ (congrArg (T6.Φ ∘ g ∘ rad_ρ ∘ j_a) hde)
    have hw0 : 0 < ‖j_a (δ t)‖ := hρ'_pos.trans (hjd.mapsInto t).1
    have hn : ‖rad_ρ (j_a (δ t))‖ = ρ := by
      dsimp only [rad_ρ]; rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hw0.ne']
    exact hKρ_A ⟨_, Or.inl ⟨_, Or.inl ⟨rad_ρ (j_a (δ t)),
      ⟨hring_mem (by linarith) (by linarith), mem_closedBall_zero_iff.mpr hn.le⟩, rfl⟩, rfl⟩, rfl⟩
  -- Step 7: Glue `A_mod` (around `K_ρ`) and `B_mod` (around `S_ann`) along the circle `g '' {‖z‖ = ρ}`!
  let K_2 : Set complexTwoSpace := g '' {z : ℂ | ρ ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  have hK2_cpt : IsCompact K_2 := ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    fun _ h => mem_closedBall_zero_iff.mpr h.2).image_of_continuousOn
      (hgc.mono fun _ h => hring_mem (hρ'_lt_ρ.le.trans h.1) h.2)
  have hInter_eq : K_ρ ∩ K_2 = g '' {z : ℂ | ‖z‖ = ρ} := by
    ext x; constructor
    · rintro ⟨hxK, w, ⟨hlo, hhi⟩, rfl⟩
      have hwc : w ∈ C.puncturedDisk := hring_mem (hρ'_lt_ρ.le.trans hlo) hhi
      have hweq : ‖w‖ = ρ := by
        rcases hxK with ⟨y, ⟨w', hw', rfl⟩ | ht, hyEq⟩ | hch
        · have := hgi hw'.1 hwc hyEq
          exact le_antisymm (this ▸ mem_closedBall_zero_iff.mp hw'.2) hlo
        · rcases mem_iUnion₂.mp ht with ⟨p, hp, t, htm, rfl⟩
          have heq := hfi (C.torus_mem_surface hp t htm) (hv hwc) hyEq
          obtain ⟨u, hu, hu_eq, _⟩ := C.exists_circle_coordinates hp hwc.2 htm heq.symm
          linarith [hsite_lt p hp (show w ∈ p.closedDisk from
            ⟨u, mem_closedUnitDisk_iff.mpr (mem_unitCircleSet.mp hu).le, hu_eq.symm⟩), hρ'_lt_ρ]
        · rcases mem_iUnion.mp hch with ⟨i₂, hi₂⟩
          have hb : g w ∈ (r₂.outletCircle i₂).support :=
            (ha₂.entry i₂).framedCircle_image_eq ▸ (ha₂.contact i₂ ▸ ⟨Or.inl ⟨_, hv hwc, rfl⟩, hi₂⟩)
          rw [(r₂.outletCircle i₂).image_eq_range_circle] at hb
          rcases hb with ⟨u, hu⟩
          rw [TowerStage.outletCircle, congrFun (r₂.surface.circle_outgoingBoundary i₂.1) u] at hu
          have heq := hfi (C.torus_mem_surface i₂.1.1.2 (i₂.1.2.coordinateCircle u)
            (axes_subset_puncturedTorus (coordinateCircle_axes ..))) (hv hwc) hu
          obtain ⟨v, hv_u, hv_eq, _⟩ := C.exists_circle_coordinates i₂.1.1.2 hwc.2
            (axes_subset_puncturedTorus (coordinateCircle_axes ..)) heq.symm
          linarith [hsite_lt _ i₂.1.1.2 (show w ∈ i₂.1.1.1.closedDisk from
            ⟨v, mem_closedUnitDisk_iff.mpr (mem_unitCircleSet.mp hv_u).le, hv_eq.symm⟩), hρ'_lt_ρ]
      exact ⟨w, hweq, rfl⟩
    · rintro ⟨w, hwn, rfl⟩
      have hwn' : ‖w‖ = ρ := hwn
      exact ⟨Or.inl ⟨_, Or.inl ⟨w, ⟨hring_mem (by linarith) (by linarith),
        mem_closedBall_zero_iff.mpr hwn'.le⟩, rfl⟩, rfl⟩, w, ⟨hwn'.ge, by linarith⟩, rfl⟩
  have hInter_pre : IsPreconnected (K_ρ ∩ K_2) := by
    rw [hInter_eq]
    have hcirc_eq : {z : ℂ | ‖z‖ = ρ} = (fun u : ℂ => ρ • u) '' unitCircleSet := by
      ext z; constructor
      · intro hz; refine ⟨ρ⁻¹ • z, mem_unitCircleSet.mpr ?_, smul_inv_smul₀ hρ_pos.ne' z⟩
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le), hz, inv_mul_cancel₀ hρ_pos.ne']
      · rintro ⟨u, hu, rfl⟩
        change ‖ρ • u‖ = ρ
        rw [norm_smul, Real.norm_of_nonneg hρ_pos.le, mem_unitCircleSet.mp hu, mul_one]
    rw [hcirc_eq]
    exact (preconnected_unitCircle.image (fun u : ℂ => ρ • u) (continuous_id.const_smul ρ).continuousOn).image g
      (hgc.mono (by
        rintro _ ⟨u, hu, rfl⟩
        have hn : ‖ρ • u‖ = ρ := by
          rw [norm_smul, Real.norm_of_nonneg hρ_pos.le, mem_unitCircleSet.mp hu, mul_one]
        exact hring_mem (by linarith) (by linarith)))
  have hInter_sub : K_ρ ∩ K_2 ⊆ A_mod ∩ B_mod := fun z hz => by
    have hzg := hInter_eq ▸ hz
    rcases hzg with ⟨w, hwn, rfl⟩
    have hwn' : ‖w‖ = ρ := hwn
    exact ⟨hKρ_Am hz.1, hSann_Bm ⟨w, ⟨hwn'.ge, by linarith⟩, rfl⟩⟩
  obtain ⟨W_j, hWjo, hInter_Wj, hWj_join⟩ :=
    exists_joined_neighborhood hInter_pre (hAmo.inter hBmo) hInter_sub
  obtain ⟨P_o, Q_o, hPo, hQo, hKρ_P, hK2_Q, hPQ_Wj⟩ :=
    exists_neighborhoods_inter_subset hKρ_cpt hK2_cpt hWjo hInter_Wj
  let U_m := (A_mod ∩ P_o) ∪ (B_mod ∩ Q_o)
  have hUmW : U_m ⊆ W_sub := union_subset (inter_subset_left.trans inter_subset_left)
    (inter_subset_left.trans (hBmUa0.trans inter_subset_left))
  refine ⟨T6.Φ '' U_m, ft01_open_image_via_chart hVso chart_sub hcs_eq
      ((hAmo.inter hPo).union (hBmo.inter hQo)) hUmW,
    image_mono ?_, (image_mono hUmW).trans hVW', ?_⟩
  · intro x hx
    rw [dec.eq₂ i₁] at hx
    rcases hx.1 with (⟨y, ⟨w, hw, rfl⟩ | ht, rfl⟩ | hcap) | hch
    · rcases le_or_gt ‖w‖ ρ with hle | hgt
      · exact Or.inl ⟨hKρ_Am (Or.inl ⟨_, Or.inl ⟨w, ⟨hw, mem_closedBall_zero_iff.mpr hle⟩, rfl⟩, rfl⟩),
          hKρ_P (Or.inl ⟨_, Or.inl ⟨w, ⟨hw, mem_closedBall_zero_iff.mpr hle⟩, rfl⟩, rfl⟩)⟩
      · have hlt1 : ‖w‖ < 1 := lt_of_le_of_ne (mem_closedUnitDisk_iff.mp hw.1) fun h1 => by
          apply hx.2
          change r₂.surface.parametrization (r₂.surface.sites.planeInclusion w) ∈ r₂.surface.attachingBoundary.support
          rw [r₂.surface.attachingBoundary.image_eq_range_circle]
          exact ⟨⟨w, mem_sphere_zero_iff_norm.mpr h1⟩, by
            simp [FramedSurface.circle_attachingBoundary, HandleSites.boundaryCircle, restrictedFamily]⟩
        exact Or.inr ⟨hSann_Bm ⟨w, ⟨hgt.le, hlt1⟩, rfl⟩, hK2_Q ⟨w, ⟨hgt.le, hlt1.le⟩, rfl⟩⟩
    · exact Or.inl ⟨hKρ_Am (Or.inl ⟨_, Or.inr ht, rfl⟩), hKρ_P (Or.inl ⟨_, Or.inr ht, rfl⟩)⟩
    · exact (by rcases hcap with ⟨h, _⟩; cases h)
    · exact Or.inl ⟨hKρ_Am (Or.inr hch), hKρ_P (Or.inr hch)⟩
  · rw [image_union]
    intro G _ H hH
    have hAmW : A_mod ⊆ W_sub := inter_subset_left
    have hBmW : B_mod ⊆ W_sub := hBmUa0.trans inter_subset_left
    have hA_tr : TrivialHolonomyOn H (T6.Φ '' A_mod) :=
      (hA_iness.restrict Subset.rfl (by rintro _ ⟨_, h, rfl⟩; exact h.2)) H hH
    intro p
    exact TrivialHolonomyOn.union hH ((image_mono hAmW).trans hVW') ((image_mono hBmW).trans hVW')
      hA_tr (hB_iness H hH)
      (ft01_open_image_via_chart hVso chart_sub hcs_eq (hAmo.inter hPo) (inter_subset_left.trans hAmW))
      (ft01_open_image_via_chart hVso chart_sub hcs_eq (hBmo.inter hQo) (inter_subset_left.trans hBmW))
      (image_mono inter_subset_left) (image_mono inter_subset_left) (by
        rintro x ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hxEq⟩⟩ y ⟨⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂, hyEq⟩⟩
        have hx12 : x₂ = x₁ := hΦi (hBmW hx₂.1) (hAmW hx₁.1) hxEq
        have hy12 : y₂ = y₁ := hΦi (hBmW hy₂.1) (hAmW hy₁.1) hyEq
        subst hx12; subst hy12
        obtain ⟨γ, hγ⟩ := hWj_join x₂ (hPQ_Wj ⟨hx₁.2, hx₂.2⟩) y₂ (hPQ_Wj ⟨hy₁.2, hy₂.2⟩)
        exact ⟨γ.map' (hΦc.mono (by rintro _ ⟨t, rfl⟩; exact hAmW (hγ t).1)),
          fun t => ⟨⟨γ t, (hγ t).1, rfl⟩, ⟨γ t, (hγ t).2, rfl⟩⟩⟩)

/-- **Unconditional `r₁`-Free Stage-1 Child `π₁`-Nullity (`p1bStep3_stage1_child_inessential`)**:
Instantiates `p1bStep3_stage1_child_inessential_avoiding` on `S0 : P1BStep3Stage0Data C1` inside
`W'_{k} := S0.W_pi1 k \ (T6.Φ '' (dec.r₁.support ∪ S0.L_min k) ∪ T6.collar.collarMap '' outerCollarClosedHalf)`
(3-hop, avoiding `OG.obstacleWExt`, `r₁(k)`, `L_min(k)`, AND `outerCollarClosedHalf`). -/
theorem p1bStep3_stage1_child_inessential
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (S0 : P1BStep3Stage0Data C1) (k : OG.κ)
    (hL_disj : Disjoint (S0.L_min k) (⋃ i₁ : (S0.dec k).r₁.Outlet, ((S0.dec k).h₁ i₁).support))
    (i₁ : (S0.dec k).r₁.Outlet) :
    let T6 := C1.T6 k
    let dec := S0.dec k
    let W' := S0.W_pi1 k \
      (T6.Φ '' (dec.r₁.support ∪ S0.L_min k) ∪ T6.collar.collarMap '' outerCollarClosedHalf)
    ∃ U_in' : Set M,
      IsOpen W' ∧ IsOpen U_in' ∧
      W' ⊆ OG.obstacleWExtᶜ ∧
      (∀ x ∈ W', P1BStep3SymEps1Chain r ε 3 x (T6.collar.collarMap p1bStep3_t6_anchorCollarPt)) ∧
      T6.Φ '' (dec.h₁ i₁).interiorSupport ⊆ U_in' ∧
      U_in' ⊆ W' ∧
      InessentialIn W' U_in' := by
  intro T6 dec W'
  let Z := T6.Φ '' (dec.r₁.support ∪ S0.L_min k) ∪ T6.collar.collarMap '' outerCollarClosedHalf
  have hr1_sub : dec.r₁.support ⊆ T6.tower.support := fun x hx => by
    rw [dec.eq₁]; exact Tower.stage dec.h₁ hx
  have hr1L_sub : dec.r₁.support ∪ S0.L_min k ⊆ T6.W :=
    union_subset (hr1_sub.trans (subset_union_left.trans T6.base_sub))
      ((S0.L_min_sub k).trans (subset_union_right.trans T6.base_sub))
  have hZ_cl : IsClosed Z :=
    (((dec.r₁.compact_support.union (S0.L_min_cpt k)).image_of_continuousOn
      (T6.smooth.continuousOn.mono hr1L_sub)).union
      (isCompact_outerCollarClosedHalf.image T6.collar.isEmbedding.continuous)).isClosed
  have hZ_base : Z ⊆ T6.baseCarrier :=
    union_subset (subset_union_left.trans' (image_mono (union_subset_union hr1_sub (S0.L_min_sub k))))
      (subset_union_right.trans' (image_subset_range _ _))
  have hh1_sub_W : (dec.h₁ i₁).interiorSupport ⊆ T6.W := fun _ h =>
    T6.base_sub (Or.inl (dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁ h.1))
  have hint_disj : Disjoint (T6.Φ '' (dec.h₁ i₁).interiorSupport) Z := by
    refine Disjoint.union_right ?_
      (T6.base_clear.mono_left (image_mono (by exact fun _ h => ft01_h1_sub_tower_int dec T6.admissible i₁ h.1)))
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyEq⟩
    have hxy := T6.injective (hr1L_sub hy) (hh1_sub_W hx) hyEq
    subst hxy
    rcases hy with hr1 | hL
    · exact Set.disjoint_left.mp (ft01_h1_int_disj_r1 dec T6.admissible i₁) hx hr1
    · exact Set.disjoint_left.mp hL_disj hL (mem_iUnion.mpr ⟨i₁, hx.1⟩)
  obtain ⟨U_in', hUo, hsub, hUW, hiness⟩ :=
    p1bStep3_stage1_child_inessential_avoiding T6 dec (S0.W_pi1_open k) hZ_cl (S0.W_sub_pi1 k)
      hZ_base (S0.cap7_gp k) (S0.cap_sub_pi1 k) (fun t => S0.cap7_open_base k t k) i₁ hint_disj
  exact ⟨U_in', (S0.W_pi1_open k).sdiff hZ_cl, hUo, sdiff_subset.trans (S0.W_pi1_ext k),
    fun x hx => S0.W_pi1_hop3 k x hx.1, hsub, hUW, hiness⟩

end Stage1ChildPi1

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_stage1_child_inessential_avoiding
#print axioms Poincare4DModern.Core.p1bStep3_stage1_child_inessential
