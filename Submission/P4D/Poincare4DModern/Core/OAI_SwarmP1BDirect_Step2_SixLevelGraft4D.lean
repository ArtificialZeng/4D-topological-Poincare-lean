import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_RerootPatch4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4BodyPush_RerootedOutlets4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 2B-1: Depth-`d` Rim-Clear Incoming Guard & Pattern-Polymorphic Outlet Grafting (`OAI_SwarmP1BDirect_Step2_SixLevelGraft4D`)

Provides the arbitrary-depth model-chart plumbing needed to pass from a 5-level `.uncapped`
`BodyStagesChartD_ST` to a re-rooted 6-level `p1bSixLevelBodyPattern` chart with separated
Stage-6 outlet disks and `AllUncappedNonempty`:
1. `p1bStep2_allUncappedNonempty_extend`: `Tower.extend` preserves `AllUncappedNonempty`.
2. `p1bStep2_bodyD_local_inlet_model` & `p1bStep2_bodyD_exists_rimClear_guard`: generalizes
   `swarm_body_exists_incoming_guard` + `swarm_incoming_guard_shrink_rim` to any depth `n + 1 ≥ 1`
   `BodyStagesChartD_ST`, with an arbitrary lower radius bound `ρ_min < 1` (used to keep the guard
   outside `D.Q.patch k` and inside the radial collar push box).
3. `p1bStep2_graft_with_outlets`: pattern-polymorphic controlled `.partiallyCapped` grafting
   onto any non-empty pattern `m :: rest` (in particular `List.replicate 5 .uncapped`), lifting
   per-stage `.second` outlet disks via `l4ro_extendTerminalEquiv` and exposing exact inverse
   smoothness + Stage-6 interior localization.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy
`OAI_SwarmTower_BodyStages4D` imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

open private exists_annular_box_of_mem_nhdsSet_ST from Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_BodyStagesRecovery4D

/-! ## Section 1 — `AllUncappedNonempty` Preservation under `Tower.extend` -/

theorem p1bStep2_allUncappedNonempty_extend :
    ∀ (T : Tower) (child : T.Terminal → Tower),
      AllUncappedNonempty T → (∀ t, AllUncappedNonempty (child t)) →
      AllUncappedNonempty (T.extend child)
  | .terminal _, _, _, hc => hc ()
  | @Tower.attach .uncapped _ h, child, hT, hc =>
      ⟨hT.1, fun i => p1bStep2_allUncappedNonempty_extend (h i) (fun t => child ⟨i, t⟩)
        (hT.2 i) (fun t => hc ⟨i, t⟩)⟩
  | @Tower.attach .partiallyCapped _ h, child, hT, hc =>
      fun i => p1bStep2_allUncappedNonempty_extend (h i) (fun t => child ⟨i, t⟩)
        (hT i) (fun t => hc ⟨i, t⟩)

lemma p1bStep2_hasLevels_replicate_succ_attach {n : ℕ} {T : Tower}
    (hl : T.HasLevels (List.replicate (n + 1) .uncapped)) :
    ∃ (r₁ : TowerStage .uncapped) (kid : r₁.Outlet → Tower),
      T = Tower.attach r₁ kid ∧
      ∀ o, (kid o).HasLevels (List.replicate n .uncapped) := by
  cases T with
  | terminal g => exact nomatch hl
  | @attach m r₁ kid =>
      rcases hl with ⟨rest, hEq, hkids⟩
      cases m with
      | uncapped =>
          have hrest : rest = List.replicate n .uncapped := by
            simpa [List.replicate_succ] using hEq.symm
          subst hrest
          exact ⟨r₁, kid, rfl, hkids⟩
      | partiallyCapped =>
          simp [List.replicate_succ] at hEq

/-! ## Section 2 — Depth-`d` Rim-Clear Incoming Product Guard -/

section RimClearGuard

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M} {b : FramedDiskBoundary M K} {n : ℕ}
  {G : SmoothModelGrope4D b (n + 1)} {U : Set M}

omit [SecondCountableTopology M] in
theorem p1bStep2_bodyD_local_inlet_model (B : BodyStagesChartD_ST G U) :
    ∀ x ∈ attachingCircle, ∀ᶠ y in 𝓝 x,
      y ∈ B.tower.support ↔ y ∈ zeroSlice closedUnitDisk := by
  obtain ⟨r₁, kid, hTeq, _⟩ := p1bStep2_hasLevels_replicate_succ_attach B.hasLevels
  have hAdm : (Tower.attach r₁ kid).Admissible := hTeq ▸ B.admissible
  have hGerm : SameBoundaryGerm r₁.surface.attachingBoundary.chart id := by
    have h := B.attaching_germ
    rw [hTeq] at h
    exact h
  let F : Set complexTwoSpace := ⋃ o, (kid o).support
  have hFc : IsClosed F := (isCompact_iUnion fun o => (kid o).compact_support).isClosed
  have hAtt : r₁.surface.attachingBoundary.support = attachingCircle := by
    change r₁.surface.attachingBoundary.chart '' attachingCircle = _
    rw [hGerm.image_attachingCircle_eq, image_id]
  have hAttF : Disjoint F attachingCircle := by
    rw [← hAtt, disjoint_iUnion_left]
    intro o
    exact hAdm.internal o
  intro x hx
  have hxF : x ∈ Fᶜ := fun h => disjoint_left.mp hAttF h hx
  have hModel : BoundaryModel standardFramedCircle_A8 r₁.surface.image closedUnitDisk :=
    r₁.surface.boundaryModel.congrNear hGerm.symm
  filter_upwards [hFc.isOpen_compl.mem_nhds hxF, hModel x hx] with y hy hm
  have he : B.tower.support = r₁.surface.image ∪ F := by
    rw [hTeq, Tower.support, r₁.support_of_single_sheet (by simp)]
  rw [he]
  change (y ∈ r₁.surface.image ∨ y ∈ F) ↔ _
  exact ⟨fun h => hm.mp (h.resolve_right hy), fun h => Or.inl (hm.mpr h)⟩

omit [SecondCountableTopology M] in
/-- Constructs a compact incoming product guard `swarmIncomingGuard t R` for any depth `n + 1 ≥ 1`
`BodyStagesChartD_ST` with `ρ_min < t < 1`, `3/4 < t`, `0 < R ≤ B.R_in`, avoiding every model
outlet disk interior and excluding every `B.tower.interiorSupport` point on its outer rim `{‖z.1‖ = 1}`. -/
theorem p1bStep2_bodyD_exists_rimClear_guard (B : BodyStagesChartD_ST G U)
    {ρ_min : ℝ} (hρ_lt : ρ_min < 1) :
    ∃ t R : ℝ, 3 / 4 < t ∧ ρ_min < t ∧ t < 1 ∧ 0 < R ∧ R ≤ B.R_in ∧ B.t₀_in ≤ t ∧
      swarmIncomingGuard t R ⊆ B.W ∧
      (∀ j, Disjoint (B.outletDisk j '' zeroSlice (ball (0 : ℂ) 1)) (swarmIncomingGuard t R)) ∧
      B.Φ '' swarmIncomingGuard t R ⊆ G.stage.toThickened.thickening ∧
      (∀ z ∈ swarmIncomingGuard t R, ‖z.1‖ = 1 → z ∉ B.tower.interiorSupport) ∧
      (∀ u v : Euc2, t ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        let z : complexTwoSpace := (oaiEuc2Iso u, R • oaiEuc2Iso v)
        z ∈ swarmIncomingGuard t R ∧
          B.tower.attachingBoundary.chart z = z ∧
          B.Φ z = G.stage.baseMap (euc2ProdToEuc4 (u, (2 * R) • v))) := by
  let A (j : B.tower.Terminal) := B.outletDisk j '' zeroSlice closedUnitDisk
  have hAc (j : B.tower.Terminal) : IsCompact (A j) :=
    (isCompact_closedUnitDisk.prod isCompact_singleton).image_of_continuousOn (B.outletDisk_diffeo j).cont
  have hAtt : B.tower.attachingBoundary.support = attachingCircle := by
    change B.tower.attachingBoundary.chart '' attachingCircle = attachingCircle
    rw [B.attaching_germ.image_attachingCircle_eq, image_id]
  have hTermDisj : ∀ (T : Tower) (hl : T.HasLevels (List.replicate (n + 1) .uncapped))
      (ha : T.Admissible) (j : T.Terminal),
      Disjoint (T.terminalBoundary j).support T.attachingBoundary.support := by
    intro T hl ha j
    cases T with
    | terminal _ => exact nomatch hl
    | attach r₁ kid => exact disjoint_left.mpr fun x hx hbd => (ha.prior j hx).2 hbd
  have hAdisj (j : B.tower.Terminal) : Disjoint (A j) attachingCircle := by
    rw [← hAtt, disjoint_left]
    rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩ hbd
    have hw0 : w = 0 := hw; subst hw0
    rcases (mem_closedUnitDisk_iff.mp hz).eq_or_lt with h1 | hlt
    · have hp : (z, (0 : ℂ)) ∈ attachingCircle := attachingCircle_iff.mpr ⟨h1, rfl⟩
      have hmem : B.outletDisk j (z, 0) ∈ (B.tower.terminalBoundary j).support := by
        rw [(B.outletDisk_germ j).eqOn_attachingCircle hp]
        exact mem_image_of_mem _ hp
      exact disjoint_left.mp (hTermDisj B.tower B.hasLevels B.admissible j) hmem hbd
    · exact disjoint_left.mp (B.outletDisk_disj_body j)
        (mem_image_of_mem _ (⟨mem_ball_zero_iff.mpr hlt, rfl⟩ : (z, (0 : ℂ)) ∈ zeroSlice (ball 0 1)))
        (B.tower.inlet_subset hbd)
  let O := (⋃ j, A j)ᶜ
  have hO : IsOpen O := (isCompact_iUnion hAc).isClosed.isOpen_compl
  have hAttO : attachingCircle ⊆ O := fun p hp hmem => by
    obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
    exact disjoint_left.mp (hAdisj j) hj hp
  obtain ⟨d₁, hd₁, _, hBox₁⟩ := exists_annular_box_of_mem_nhdsSet_ST (hO.mem_nhdsSet.mpr hAttO)
  have hN : {z : complexTwoSpace | z ∈ B.tower.support ↔ z ∈ zeroSlice closedUnitDisk} ∈ 𝓝ˢ attachingCircle := by
    rw [mem_nhdsSet_iff_forall]
    exact p1bStep2_bodyD_local_inlet_model B
  obtain ⟨d₂, hd₂, _, hBox₂⟩ := exists_annular_box_of_mem_nhdsSet_ST hN
  let d := min d₁ d₂
  have hd : 0 < d := lt_min hd₁ hd₂
  let ρ' := (ρ_min + 1) / 2
  have hρ_lt' : ρ_min < ρ' := by dsimp [ρ']; linarith
  have hρ'_lt : ρ' < 1 := by dsimp [ρ']; linarith
  let t := max ρ' (max B.t₀_in (max (7 / 8 : ℝ) (1 - d / 2)))
  let R := min B.R_in (d / 2)
  have ht1 : t < 1 := max_lt hρ'_lt (max_lt B.t₀_in_lt (max_lt (by norm_num) (by linarith)))
  have hR : 0 < R := lt_min B.R_in_pos (half_pos hd)
  have hRle : R ≤ B.R_in := min_le_left _ _
  have ht0 : B.t₀_in ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have htρ : ρ_min < t := hρ_lt'.trans_le (le_max_left _ _)
  have htq : 3 / 4 < t := by
    have h78 : (7 / 8 : ℝ) ≤ t :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    linarith
  have htd : 1 - d / 2 ≤ t :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hProd (u v : Euc2) (hu : t ≤ ‖u‖) (hu1 : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
      let z : complexTwoSpace := (oaiEuc2Iso u, R • oaiEuc2Iso v)
      z ∈ B.W ∧ B.tower.attachingBoundary.chart z = z ∧
        B.Φ z = G.stage.baseMap (euc2ProdToEuc4 (u, (2 * R) • v)) := by
    let v' : Euc2 := (R / B.R_in) • v
    have hv' : ‖v'‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le B.R_in_pos.le)]
      exact (mul_le_mul_of_nonneg_left hv (div_nonneg hR.le B.R_in_pos.le)).trans
        (by simpa using (div_le_one B.R_in_pos).mpr hRle)
    have h := B.incoming_collar_eq u v' (ht0.trans hu) hu1 hv'
    have heq : B.R_in • oaiEuc2Iso v' = R • oaiEuc2Iso v := by
      unfold v'; rw [LinearIsometryEquiv.map_smul]
      change B.R_in • ((R / B.R_in) • oaiEuc2Iso v) = R • oaiEuc2Iso v
      rw [smul_smul, show B.R_in * (R / B.R_in) = R by field_simp [B.R_in_pos.ne']]
    have heq' : (2 * B.R_in) • v' = (2 * R) • v := by
      dsimp [v']; rw [smul_smul, show 2 * B.R_in * (R / B.R_in) = 2 * R by field_simp [B.R_in_pos.ne']]
    rwa [heq, heq'] at h
  have hDecomp (z : complexTwoSpace) (hz : z ∈ swarmIncomingGuard t R) :
      ∃ u v : Euc2, t ≤ ‖u‖ ∧ ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ z = (oaiEuc2Iso u, R • oaiEuc2Iso v) := by
    let u : Euc2 := oaiEuc2Iso.symm z.1
    let v : Euc2 := oaiEuc2Iso.symm (R⁻¹ • z.2)
    refine ⟨u, v, by simpa [u] using hz.1, by simpa [u] using hz.2.1, ?_, ?_⟩
    · dsimp [v]; rw [LinearIsometryEquiv.norm_map, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      exact (mul_le_mul_of_nonneg_left hz.2.2 (inv_nonneg.mpr hR.le)).trans
        (by rw [inv_mul_cancel₀ hR.ne'])
    · ext
      · simp [u]
      · dsimp [v]; rw [LinearIsometryEquiv.apply_symm_apply,
          ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hR.ne', Complex.ofReal_one, one_mul]
  have hLW : swarmIncomingGuard t R ⊆ B.W := fun z hz => by
    obtain ⟨u, v, hu, hu1, hv, rfl⟩ := hDecomp z hz
    exact (hProd u v hu hu1 hv).1
  have hLmod (j : B.tower.Terminal) :
      Disjoint (B.outletDisk j '' zeroSlice (ball (0 : ℂ) 1)) (swarmIncomingGuard t R) := by
    rw [disjoint_right]
    intro z hz hmem
    have hOmem : z ∈ O := hBox₁ z
      (by linarith [hz.1, min_le_left d₁ d₂])
      (by linarith [hz.2.1, min_le_left d₁ d₂])
      (by linarith [hz.2.2, min_le_right B.R_in (d / 2), min_le_left d₁ d₂])
    exact hOmem (mem_iUnion.mpr ⟨j, image_mono (Set.prod_mono ball_subset_closedBall Subset.rfl) hmem⟩)
  have hLroot : B.Φ '' swarmIncomingGuard t R ⊆ G.stage.toThickened.thickening := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨u, v, hu, hu1, hv, rfl⟩ := hDecomp z hz
    rw [(hProd u v hu hu1 hv).2.2, G.stage.thickening_eq]
    have h2R : 2 * R ≤ 1 := by linarith [B.R_in_lt_quarter]
    have hv' : ‖(2 * R) • v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * R)]; nlinarith
    let q : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨(2 * R) • v, mem_closedBall_zero_iff.mpr hv'⟩)
    refine Or.inl ⟨handleToEuc4 q, ⟨q, fun j => ?_, rfl⟩, rfl⟩
    have h1 := norm_sub_norm_le u (punctureCenter G.stage.toThickened.genus j)
    have h2 := punctureCenter_norm_add_radius_lt_quarter G.stage.genus_pos j
    change punctureRadius G.stage.toThickened.genus ≤ ‖u - punctureCenter G.stage.toThickened.genus j‖
    linarith
  have hRim (z : complexTwoSpace) (hz : z ∈ swarmIncomingGuard t R) (hnorm : ‖z.1‖ = 1) :
      z ∉ B.tower.interiorSupport := by
    intro hInt
    have hm := hBox₂ z
      (by rw [hnorm]; linarith [min_le_right d₁ d₂])
      (by rw [hnorm]; linarith [min_le_right d₁ d₂])
      (by linarith [hz.2.2, min_le_right B.R_in (d / 2), min_le_right d₁ d₂])
    have hz0 := (hm.mp hInt.1).2
    exact hInt.2 (hAtt.symm ▸ attachingCircle_iff.mpr ⟨hnorm, hz0⟩)
  refine ⟨t, R, htq, htρ, ht1, hR, hRle, ht0, hLW, hLmod, hLroot, hRim, fun u v hu hu1 hv => ?_⟩
  have h := hProd u v hu hu1 hv
  refine ⟨⟨by simpa using hu, by simpa using hu1, by
    rw [norm_smul, Real.norm_of_nonneg hR.le, LinearIsometryEquiv.norm_map]; nlinarith⟩, h.2⟩

end RimClearGuard

/-! ## Section 3 — Pattern-Polymorphic Controlled Graft with Separated Outlet Disks -/

section PolymorphicGraftWithOutlets

set_option maxHeartbeats 3000000 in
/-- Pattern-polymorphic upgrade of `l4BodyPush_level3_graft_with_outlets`: grafts resolved
`.partiallyCapped` stages `(C t).stage` onto EVERY terminal of a base tower `T_base` of ANY
non-empty level pattern `m :: rest` (specifically `List.replicate 5 .uncapped`), preserving
`AllUncappedNonempty`, lifting per-stage `.second` outlet disks via `l4ro_extendTerminalEquiv`,
and exposing smooth chart inverse + per-stage interior room localization. -/
theorem p1bStep2_graft_with_outlets
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {m : StageType} {rest : List StageType}
    (T_base : Tower) (ha : T_base.Admissible)
    (hl : T_base.HasLevels (m :: rest))
    (hNonempty : AllUncappedNonempty T_base)
    {W₀ : Set complexTwoSpace} (hW₀ : IsOpen W₀)
    (ψ : complexTwoSpace → M)
    (hψcd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ ψ W₀)
    (hψbij : ∀ z ∈ W₀, Function.Bijective (fderiv ℝ (chartAt Euc4 (ψ z) ∘ ψ) z))
    (hψinj : InjOn ψ W₀)
    (L : Set complexTwoSpace) (hLc : IsCompact L)
    (hBase : T_base.support ∪ L ⊆ W₀)
    (Ω : Set M) (hψΩ : ψ '' W₀ ⊆ Ω)
    (D_o : T_base.Terminal → ambientSelfMap)
    (U_mod : T_base.Terminal → Set complexTwoSpace)
    (V_t : T_base.Terminal → Set M)
    (hU_mod_open : ∀ t, IsOpen (U_mod t))
    (hU_mod_disj_base : ∀ t, Disjoint (U_mod t) (T_base.support ∪ L))
    (hU_mod_pw : Pairwise fun t₁ t₂ => Disjoint (U_mod t₁) (U_mod t₂))
    (hV_open : ∀ t, IsOpen (V_t t))
    (hV_disj_base : ∀ t, Disjoint (V_t t) (ψ '' (T_base.support ∪ L)))
    (hV_pw : Pairwise fun t₁ t₂ => Disjoint (V_t t₁) (V_t t₂))
    (δ ε : T_base.Terminal → ℝ)
    (C : ∀ t, SwarmLevel4StageChart (T_base.terminalBoundary t) ψ (D_o t)
      (U_mod t) Ω (V_t t) (δ t) (ε t))
    (D_st : ∀ t, (C t).stage.Outlet → ambientSelfMap)
    (hDst_diffeo : ∀ t i, DiffeoOn (D_st t i) (zeroSlice closedUnitDisk))
    (hDst_germ : ∀ t i, SameBoundaryGerm (D_st t i) ((C t).stage.outletCircle i).chart)
    (hDst_model : ∀ t i, D_st t i '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_mod t)
    (hDst_disj : ∀ t i, Disjoint (D_st t i '' zeroSlice (ball (0 : ℂ) 1)) (C t).stage.support)
    (hDst_pair : ∀ t, Pairwise (fun i₁ i₂ =>
      Disjoint (D_st t i₁ '' zeroSlice (ball (0 : ℂ) 1))
        (D_st t i₂ '' zeroSlice (ball (0 : ℂ) 1)))) :
    let T_ext : Tower := T_base.extend fun t =>
      Tower.attach (C t).stage (fun o => Tower.terminal ((C t).stage.outletCircle o))
    ∃ (W : Set complexTwoSpace) (Φ : complexTwoSpace → M) (φ : (Φ '' W) ≃ₜ W)
      (D_out : T_ext.Terminal → ambientSelfMap),
      T_ext.Admissible ∧ T_ext.HasLevels ((m :: rest) ++ [.partiallyCapped]) ∧
      AllUncappedNonempty T_ext ∧
      T_ext.attachingBoundary = T_base.attachingBoundary ∧
      T_ext.support = T_base.support ∪ ⋃ t, (C t).stage.interiorSupport ∧
      T_ext.interiorSupport = T_base.interiorSupport ∪ ⋃ t, (C t).stage.interiorSupport ∧
      IsOpen W ∧ IsOpen (Φ '' W) ∧ T_ext.support ∪ L ⊆ W ∧ Φ '' W ⊆ Ω ∧
      (∀ z : W, Φ z.1 = (φ.symm z).1) ∧
      ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W ∧
      (∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)) ∧
      (∃ Ξ : M → complexTwoSpace,
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Ξ (Φ '' W) ∧
        ∀ y : Φ '' W, Ξ y.1 = (φ y).1) ∧
      EqOn Φ ψ (T_base.support ∪ L) ∧
      (∀ x ∈ T_base.support ∪ L, Φ =ᶠ[𝓝 x] ψ) ∧
      (∀ t, EqOn Φ (C t).Φ (C t).stage.support) ∧
      (∀ t, Φ '' (C t).stage.interiorSupport ⊆ V_t t) ∧
      (∀ j : T_ext.Terminal, DiffeoOn (D_out j) (zeroSlice closedUnitDisk)) ∧
      (∀ j : T_ext.Terminal, SameBoundaryGerm (D_out j) (T_ext.terminalBoundary j).chart) ∧
      (∀ j : T_ext.Terminal, Disjoint (D_out j '' zeroSlice (ball (0 : ℂ) 1)) (T_ext.support ∪ L)) ∧
      Pairwise (fun j₁ j₂ => Disjoint (D_out j₁ '' zeroSlice (ball (0 : ℂ) 1))
        (D_out j₂ '' zeroSlice (ball (0 : ℂ) 1))) := by
  classical
  intro T_ext
  let T := T_base.Terminal
  let K_base := T_base.support ∪ L
  let stage (t : T) := (C t).stage
  let W_t (t : T) := (C t).W
  let Φ_t (t : T) := (C t).Φ
  let child : T → Tower := fun t =>
    Tower.attach (stage t) (fun o => Tower.terminal ((stage t).outletCircle o))
  have hchild_supp (t : T) : (child t).support = (stage t).support := by
    rw [Tower.support, union_eq_left]
    exact iUnion_subset fun o => ((stage t).tips o).trans (stage t).nostrict
  have hchild_int (t : T) : (child t).interiorSupport = (stage t).interiorSupport := by
    rw [Tower.interiorSupport, hchild_supp t, (stage t).interiorSupport_eq]; rfl
  have hchild_adm (t : T) : (child t).Admissible :=
    Tower.Admissible.make (fun _ => Tower.admissible_leaf)
      (fun _ => SameBoundaryGerm.refl)
      (fun _ => by simp [Tower.interiorSupport, Tower.support])
      (fun _ _ _ => by simp [Tower.interiorSupport, Tower.support])
  have hchild_levels (t : T) : (child t).HasLevels [.partiallyCapped] := ⟨[], rfl, fun _ => rfl⟩
  have hdisjExt : T_base.DisjointExtensions child := by
    refine ⟨ha, hchild_adm, fun t => (C t).model_germ, ?_, ?_⟩
    · intro t; rw [hchild_int t]
      exact (hU_mod_disj_base t).mono (C t).interior_model subset_union_left
    · intro t₁ t₂ hne; rw [hchild_int t₁, hchild_int t₂]
      exact (hU_mod_pw hne).mono (C t₁).interior_model (C t₂).interior_model
  have h_adm_ext : T_ext.Admissible := hdisjExt.admissible_graft
  have h_levels_ext : T_ext.HasLevels ((m :: rest) ++ [.partiallyCapped]) :=
    Tower.depth_graft hl hchild_levels
  have h_nonempty_ext : AllUncappedNonempty T_ext :=
    p1bStep2_allUncappedNonempty_extend T_base child hNonempty (fun _ _ => trivial)
  have hsupp_eq : T_ext.support = T_base.support ∪ ⋃ t, (stage t).interiorSupport := by
    dsimp only [T_ext]; rw [hdisjExt.compatible.W_extend]; simp_rw [hchild_int]; rfl
  have hint_eq : T_ext.interiorSupport = T_base.interiorSupport ∪ ⋃ t, (stage t).interiorSupport := by
    dsimp only [T_ext]; rw [hdisjExt.interiorSupport_extend]; simp_rw [hchild_int]; rfl
  have hex_patch (t : T) :
      ∃ (O_t W_ti : Set complexTwoSpace),
        IsOpen O_t ∧ IsOpen W_ti ∧
        (T_base.terminalBoundary t).support ⊆ O_t ∧
        O_t ⊆ W₀ ∩ W_t t ∧
        EqOn (Φ_t t) ψ O_t ∧
        (stage t).support \ O_t ⊆ W_ti ∧
        W_ti ⊆ W_t t ∧
        closure W_ti ⊆ U_mod t ∧
        Φ_t t '' W_ti ⊆ V_t t := by
    have hEq_nhd : {x | x ∈ W₀ ∧ x ∈ W_t t ∧ Φ_t t x = ψ x} ∈ 𝓝ˢ (T_base.terminalBoundary t).support :=
      Filter.inter_mem
        (hW₀.mem_nhdsSet.mpr ((T_base.outlet_subset t).trans (subset_union_left.trans hBase)))
        (Filter.inter_mem
          ((C t).open_W.mem_nhdsSet.mpr
            (((C t).model_germ.framedCircle_image_eq.symm ▸ (stage t).inlet_subset).trans (C t).support_subset))
          (C t).manifold_germ)
    obtain ⟨O_t, hO_open, hg_sub_O, hO_prop⟩ := _root_.mem_nhdsSet_iff_exists.mp hEq_nhd
    have hK_int_comp : IsCompact ((stage t).support \ O_t) :=
      (hchild_supp t ▸ (child t).compact_support).diff hO_open
    have hK_int_sub_int : (stage t).support \ O_t ⊆ (stage t).interiorSupport := by
      rintro x ⟨hx_s, hx_nO⟩
      rw [(stage t).interiorSupport_eq]
      exact ⟨hx_s, fun hx_b => hx_nO (hg_sub_O ((C t).model_germ.framedCircle_image_eq ▸ hx_b))⟩
    let U_ti : Set complexTwoSpace := (W_t t ∩ U_mod t) ∩ (W_t t ∩ (Φ_t t ⁻¹' V_t t))
    have hU_ti_open : IsOpen U_ti :=
      ((C t).open_W.inter (hU_mod_open t)).inter
        ((C t).smooth.continuousOn.isOpen_inter_preimage (C t).open_W (hV_open t))
    have hK_int_sub_Uti : (stage t).support \ O_t ⊆ U_ti := fun x hx =>
      let hx_int := hK_int_sub_int hx
      ⟨⟨(C t).support_subset hx.1, (C t).interior_model hx_int⟩,
       ⟨(C t).support_subset hx.1, (C t).interior_room (mem_image_of_mem _ hx_int)⟩⟩
    obtain ⟨W_ti, hW_ti_open, hK_sub_Wti, hcl_Wti⟩ :=
      exists_open_closure_subset_of_compact_A8 hK_int_comp hU_ti_open hK_int_sub_Uti
    refine ⟨O_t, W_ti, hO_open, hW_ti_open, hg_sub_O,
      fun _ hx => ⟨(hO_prop hx).1, (hO_prop hx).2.1⟩, fun _ hx => (hO_prop hx).2.2,
      hK_sub_Wti, fun _ hx => (hcl_Wti (subset_closure hx)).1.1,
      hcl_Wti.trans (fun _ h => h.1.2),
      image_subset_iff.mpr fun _ hx => (hcl_Wti (subset_closure hx)).2.2⟩
  choose O_t W_ti hO_open hWti_open _ hO_sub hO_eq hKint_sub hWti_sub_Wt hcl_Wti _ using hex_patch
  let W_body_s : Set complexTwoSpace := W₀ \ ⋃ t : T, closure (W_ti t)
  have hW_body_s_open : IsOpen W_body_s := hW₀.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  have hK_base_sub_Wbs : K_base ⊆ W_body_s := fun x hx =>
    ⟨hBase hx, fun hmem => by
      obtain ⟨t, ht⟩ := mem_iUnion.mp hmem
      exact disjoint_left.mp (hU_mod_disj_base t) (hcl_Wti t ht) hx⟩
  let O_t' (t : T) : Set complexTwoSpace := O_t t \ ⋃ t' : {t' : T // t' ≠ t}, closure (W_ti t'.1)
  have hO'_open (t : T) : IsOpen (O_t' t) :=
    (hO_open t).sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  let W_t_s (t : T) : Set complexTwoSpace := O_t' t ∪ W_ti t
  have hWt_s_open (t : T) : IsOpen (W_t_s t) := (hO'_open t).union (hWti_open t)
  have hWt_s_sub_Wt (t : T) : W_t_s t ⊆ W_t t :=
    union_subset (sdiff_subset.trans ((hO_sub t).trans inter_subset_right)) (hWti_sub_Wt t)
  have hst_sub_Wts (t : T) : (stage t).support ⊆ W_t_s t := fun x hx => by
    by_cases hxO : x ∈ O_t t
    · refine Or.inl ⟨hxO, fun hmem => ?_⟩
      obtain ⟨⟨t', hne⟩, ht'⟩ := mem_iUnion.mp hmem
      have hxU' : x ∈ U_mod t' := hcl_Wti t' ht'
      by_cases hxb : x ∈ (stage t).surface.attachingBoundary.support
      · rw [(C t).model_germ.framedCircle_image_eq] at hxb
        exact disjoint_left.mp (hU_mod_disj_base t') hxU' (Or.inl (T_base.outlet_subset t hxb))
      · exact disjoint_left.mp (hU_mod_pw hne) hxU'
          ((C t).interior_model ((stage t).interiorSupport_eq.symm ▸ ⟨hx, hxb⟩))
    · exact Or.inr (hKint_sub t ⟨hx, hxO⟩)
  have h_agree_body (t : T) {x : complexTwoSpace} (hxt : x ∈ W_t_s t) (hxb : x ∈ W_body_s) :
      Φ_t t x = ψ x := by
    rcases hxt with hxO | hxti
    · exact hO_eq t hxO.1
    · exact (hxb.2 (mem_iUnion.mpr ⟨t, subset_closure hxti⟩)).elim
  have h_agree_pair (t₁ t₂ : T) {x : complexTwoSpace} (hx₁ : x ∈ W_t_s t₁) (hx₂ : x ∈ W_t_s t₂) :
      Φ_t t₁ x = Φ_t t₂ x := by
    by_cases heq : t₁ = t₂
    · subst heq; rfl
    · have hn₁ : x ∉ W_ti t₁ := fun h1 => by
        rcases hx₂ with hxO₂ | hxti₂
        · exact hxO₂.2 (mem_iUnion.mpr ⟨⟨t₁, heq⟩, subset_closure h1⟩)
        · exact disjoint_left.mp (hU_mod_pw heq) (hcl_Wti t₁ (subset_closure h1))
            (hcl_Wti t₂ (subset_closure hxti₂))
      have hn₂ : x ∉ W_ti t₂ := fun h2 => by
        rcases hx₁ with hxO₁ | hxti₁
        · exact hxO₁.2 (mem_iUnion.mpr ⟨⟨t₂, Ne.symm heq⟩, subset_closure h2⟩)
        · exact disjoint_left.mp (hU_mod_pw heq) (hcl_Wti t₁ (subset_closure hxti₁))
            (hcl_Wti t₂ (subset_closure h2))
      rw [hO_eq t₁ (hx₁.resolve_right hn₁).1, hO_eq t₂ (hx₂.resolve_right hn₂).1]
  let W_glued : Set complexTwoSpace := W_body_s ∪ ⋃ t : T, W_t_s t
  have hW_glued_open : IsOpen W_glued := hW_body_s_open.union (isOpen_iUnion hWt_s_open)
  let Φ_glued : complexTwoSpace → M := fun x =>
    if h : ∃ t : T, x ∈ W_t_s t then Φ_t (Classical.choose h) x else ψ x
  have hΦ_glued_eq_t (t : T) : EqOn Φ_glued (Φ_t t) (W_t_s t) := fun x hx => by
    have hex : ∃ t' : T, x ∈ W_t_s t' := ⟨t, hx⟩
    dsimp only [Φ_glued]; rw [dite_eq_left hex]
    exact h_agree_pair (Classical.choose hex) t (Classical.choose_spec hex) hx
  have hΦ_glued_eq_body : EqOn Φ_glued ψ W_body_s := fun x hx => by
    dsimp only [Φ_glued]; split_ifs with hex
    · exact h_agree_body (Classical.choose hex) (Classical.choose_spec hex) hx
    · rfl
  have hΦ_glued_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_glued W_glued := by
    intro x hx
    rcases hx with hxb | hxt
    · exact ((hψcd.contMDiffAt (hW₀.mem_nhds hxb.1)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hW_body_s_open.mem_nhds hxb) fun _ hy => hΦ_glued_eq_body hy)).contMDiffWithinAt
    · obtain ⟨t, hxt⟩ := mem_iUnion.mp hxt
      exact (((C t).smooth.contMDiffAt ((C t).open_W.mem_nhds (hWt_s_sub_Wt t hxt))).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((hWt_s_open t).mem_nhds hxt) fun _ hy => hΦ_glued_eq_t t hy)).contMDiffWithinAt
  have hΦ_glued_bij : ∀ z ∈ W_glued, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_glued z) ∘ Φ_glued) z) := by
    intro z hz
    rcases hz with hzb | hzt
    · have hev : Φ_glued =ᶠ[𝓝 z] ψ :=
        Filter.eventually_of_mem (hW_body_s_open.mem_nhds hzb) fun _ hy => hΦ_glued_eq_body hy
      rw [hev.eq_of_nhds, (hev.fun_comp (chartAt Euc4 (ψ z))).fderiv_eq]; exact hψbij z hzb.1
    · obtain ⟨t, hzt⟩ := mem_iUnion.mp hzt
      have hev : Φ_glued =ᶠ[𝓝 z] Φ_t t :=
        Filter.eventually_of_mem ((hWt_s_open t).mem_nhds hzt) fun _ hy => hΦ_glued_eq_t t hy
      rw [hev.eq_of_nhds, (hev.fun_comp (chartAt Euc4 (Φ_t t z))).fderiv_eq]
      exact (C t).regular z (hWt_s_sub_Wt t hzt)
  have hΦ_glued_Ω : Φ_glued '' W_glued ⊆ Ω := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with hxb | hxt
    · rw [hΦ_glued_eq_body hxb]; exact hψΩ (mem_image_of_mem _ hxb.1)
    · obtain ⟨t, hxt⟩ := mem_iUnion.mp hxt
      rw [hΦ_glued_eq_t t hxt]; exact (C t).room (mem_image_of_mem _ (hWt_s_sub_Wt t hxt))
  let K_tot : Set complexTwoSpace := T_ext.support ∪ L
  have hK_tot_eq : K_tot = K_base ∪ ⋃ t : T, (stage t).interiorSupport := by
    dsimp only [K_tot, K_base]; rw [hsupp_eq]; exact union_right_comm _ _ _
  have hK_tot_sub : K_tot ⊆ W_glued := by
    rw [hK_tot_eq]
    exact union_subset (hK_base_sub_Wbs.trans subset_union_left)
      (iUnion_subset fun t => (((stage t).nostrict).trans (hst_sub_Wts t)).trans
        ((subset_iUnion W_t_s t).trans subset_union_right))
  have hK_tot_inj : InjOn Φ_glued K_tot := by
    intro x hx y hy hEq
    rw [hK_tot_eq] at hx hy
    have hbase_mem (z : complexTwoSpace) (hz : z ∈ K_base) : Φ_glued z ∈ ψ '' K_base := by
      rw [hΦ_glued_eq_body (hK_base_sub_Wbs hz)]; exact mem_image_of_mem _ hz
    have hcap_mem (t : T) (z : complexTwoSpace) (hz : z ∈ (stage t).interiorSupport) :
        Φ_glued z ∈ V_t t := by
      rw [hΦ_glued_eq_t t (hst_sub_Wts t ((stage t).nostrict hz))]
      exact (C t).interior_room (mem_image_of_mem _ hz)
    rcases hx with hxb | hxc <;> rcases hy with hyb | hyc
    · rw [hΦ_glued_eq_body (hK_base_sub_Wbs hxb), hΦ_glued_eq_body (hK_base_sub_Wbs hyb)] at hEq
      exact hψinj (hBase hxb) (hBase hyb) hEq
    · obtain ⟨t, hyt⟩ := mem_iUnion.mp hyc
      exact (disjoint_left.mp (hV_disj_base t) (hcap_mem t y hyt) (hEq ▸ hbase_mem x hxb)).elim
    · obtain ⟨t, hxt⟩ := mem_iUnion.mp hxc
      exact (disjoint_left.mp (hV_disj_base t) (hcap_mem t x hxt) (hEq.symm ▸ hbase_mem y hyb)).elim
    · obtain ⟨t₁, hxt₁⟩ := mem_iUnion.mp hxc
      obtain ⟨t₂, hyt₂⟩ := mem_iUnion.mp hyc
      by_cases hteq : t₁ = t₂
      · subst hteq
        rw [hΦ_glued_eq_t t₁ (hst_sub_Wts t₁ ((stage t₁).nostrict hxt₁)),
            hΦ_glued_eq_t t₁ (hst_sub_Wts t₁ ((stage t₁).nostrict hyt₂))] at hEq
        exact (C t₁).injective ((C t₁).support_subset ((stage t₁).nostrict hxt₁))
          ((C t₁).support_subset ((stage t₁).nostrict hyt₂)) hEq
      · exact (disjoint_left.mp (hV_pw hteq) (hcap_mem t₁ x hxt₁) (hEq ▸ hcap_mem t₂ y hyt₂)).elim
  let U_euc : Set Euc4 := complexTwoToEuc4CLE_A8.symm ⁻¹' W_glued
  let K_euc : Set Euc4 := complexTwoToEuc4CLE_A8.symm ⁻¹' K_tot
  let F_euc : Euc4 → M := Φ_glued ∘ complexTwoToEuc4CLE_A8.symm
  have hK_euc_comp : IsCompact K_euc := by
    have heq : K_euc = complexTwoToEuc4CLE_A8 '' K_tot := by
      ext z; constructor
      · intro hz; exact ⟨complexTwoToEuc4CLE_A8.symm z, hz, ContinuousLinearEquiv.apply_symm_apply _ _⟩
      · rintro ⟨x, hx, rfl⟩
        change complexTwoToEuc4CLE_A8.symm (complexTwoToEuc4CLE_A8 x) ∈ K_tot
        rwa [ContinuousLinearEquiv.symm_apply_apply]
    rw [heq]; exact (T_ext.compact_support.union hLc).image complexTwoToEuc4CLE_A8.continuous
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
      (hW_glued_open.preimage complexTwoToEuc4CLE_A8.symm.continuous) hK_euc_comp
      (preimage_mono hK_tot_sub)
      (hΦ_glued_cd.comp complexTwoToEuc4CLE_A8.symm.contDiff.contMDiff.contMDiffOn fun _ h => h)
      hF_euc_bij (fun _ hx _ hy hEq => complexTwoToEuc4CLE_A8.symm.injective (hK_tot_inj hx hy hEq))
  let W_3 : Set complexTwoSpace := complexTwoToEuc4CLE_A8 ⁻¹' W_euc
  have hW_3_open : IsOpen W_3 := hW_euc_open.preimage complexTwoToEuc4CLE_A8.continuous
  have hW_3_sub_glued : W_3 ⊆ W_glued := fun _ hx => by simpa [U_euc] using hWeuc_sub_U hx
  have hK_tot_sub_W3 : K_tot ⊆ W_3 := fun _ hx => hK_sub_Weuc (by simpa [K_euc] using hx)
  let Φ_inv_3 : M → complexTwoSpace := complexTwoToEuc4CLE_A8.symm ∘ inv_euc
  have hΦ_inv_left : ∀ z ∈ W_3, Φ_inv_3 (Φ_glued z) = z := fun z hz => by
    dsimp only [Φ_inv_3, Function.comp_apply]
    have h1 : inv_euc (F_euc (complexTwoToEuc4CLE_A8 z)) = complexTwoToEuc4CLE_A8 z := hinv_left _ hz
    simp only [F_euc, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] at h1
    rw [h1, ContinuousLinearEquiv.symm_apply_apply]
  have hΦ_inv_right : ∀ y ∈ Φ_glued '' W_3, Φ_glued (Φ_inv_3 y) = y := by
    rintro _ ⟨z, hz, rfl⟩; rw [hΦ_inv_left z hz]
  have hV_3_eq : Φ_glued '' W_3 = F_euc '' W_euc := by
    ext m; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨complexTwoToEuc4CLE_A8 x, hx, by simp [F_euc]⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨complexTwoToEuc4CLE_A8.symm z, by simpa [W_3] using hz, rfl⟩
  have hinv_cd_3 : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Φ_inv_3 (Φ_glued '' W_3) := by
    rw [hV_3_eq]
    exact complexTwoToEuc4CLE_A8.symm.contDiff.contMDiff.comp_contMDiffOn hinv_cd
  have hV_3_open : IsOpen (Φ_glued '' W_3) := hV_3_eq ▸ hFW_open
  let chart_3 : (Φ_glued '' W_3) ≃ₜ W_3 :=
    { toFun := fun y => ⟨Φ_inv_3 y.1, by rcases y.2 with ⟨x, hx, hEq⟩; rwa [← hEq, hΦ_inv_left x hx]⟩
      invFun := fun z => ⟨Φ_glued z.1, mem_image_of_mem _ z.2⟩
      left_inv := fun y => Subtype.ext (hΦ_inv_right y.1 y.2)
      right_inv := fun z => Subtype.ext (hΦ_inv_left z.1 z.2)
      continuous_toFun := (hinv_cd_3.continuousOn.comp_continuous continuous_subtype_val fun y => y.2).subtype_mk
        (fun y => by rcases y.2 with ⟨x, hx, hEq⟩; change Φ_inv_3 y.1 ∈ W_3; rwa [← hEq, hΦ_inv_left x hx])
      continuous_invFun := ((hΦ_glued_cd.mono hW_3_sub_glued).continuousOn.comp_continuous
        continuous_subtype_val fun z => z.2).subtype_mk (fun z => mem_image_of_mem Φ_glued z.2) }
  let e := l4ro_extendTerminalEquiv T_base stage
  let D_out : T_ext.Terminal → ambientSelfMap := fun j => D_st (e j).1 (e j).2
  have hDout_diffeo (j : T_ext.Terminal) : DiffeoOn (D_out j) (zeroSlice closedUnitDisk) :=
    hDst_diffeo (e j).1 (e j).2
  have hDout_germ (j : T_ext.Terminal) : SameBoundaryGerm (D_out j) (T_ext.terminalBoundary j).chart := by
    rw [l4ro_extendTerminalEquiv_boundary T_base stage j]
    exact hDst_germ (e j).1 (e j).2
  have hDout_avoid (j : T_ext.Terminal) :
      Disjoint (D_out j '' zeroSlice (ball (0 : ℂ) 1)) (T_ext.support ∪ L) := by
    change Disjoint (D_st (e j).1 (e j).2 '' zeroSlice (ball (0 : ℂ) 1)) K_tot
    rw [hK_tot_eq, disjoint_union_right]
    refine ⟨(hU_mod_disj_base (e j).1).mono_left (hDst_model (e j).1 (e j).2),
      disjoint_iUnion_right.mpr fun t' => ?_⟩
    by_cases hteq : t' = (e j).1
    · subst hteq; exact (hDst_disj (e j).1 (e j).2).mono_right (stage (e j).1).nostrict
    · exact (hU_mod_pw (Ne.symm hteq)).mono (hDst_model (e j).1 (e j).2) (C t').interior_model
  have hDout_pair : Pairwise (fun j₁ j₂ =>
      Disjoint (D_out j₁ '' zeroSlice (ball (0 : ℂ) 1))
        (D_out j₂ '' zeroSlice (ball (0 : ℂ) 1))) := by
    intro j₁ j₂ hne
    by_cases hteq : (e j₁).1 = (e j₂).1
    · have h12 : (e j₁) ≠ (e j₂) := fun h => hne (e.injective h)
      have hheq : ¬ HEq (e j₁).2 (e j₂).2 := fun hh => h12 (Sigma.ext hteq hh)
      rcases e1 : e j₁ with ⟨t₁, i₁⟩
      rcases e2 : e j₂ with ⟨t₂, i₂⟩
      rw [e1, e2] at hteq hheq
      subst hteq
      have hi : i₁ ≠ i₂ := fun hi => hheq (by subst hi; exact HEq.rfl)
      change Disjoint (D_st (e j₁).1 (e j₁).2 '' _) (D_st (e j₂).1 (e j₂).2 '' _)
      rw [e1, e2]; exact hDst_pair t₁ hi
    · exact (hU_mod_pw hteq).mono (hDst_model (e j₁).1 (e j₁).2) (hDst_model (e j₂).1 (e j₂).2)
  have hStageIntV (t : T) : Φ_glued '' (stage t).interiorSupport ⊆ V_t t := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hΦ_glued_eq_t t (hst_sub_Wts t ((stage t).nostrict hx))]
    exact (C t).interior_room (mem_image_of_mem _ hx)
  refine ⟨W_3, Φ_glued, chart_3, D_out, h_adm_ext, h_levels_ext, h_nonempty_ext,
    (by cases T_base with | terminal _ => exact nomatch hl | attach _ _ => rfl),
    hsupp_eq, hint_eq, hW_3_open, hV_3_open, hK_tot_sub_W3,
    (image_mono hW_3_sub_glued).trans hΦ_glued_Ω,
    fun _ => rfl, hΦ_glued_cd.mono hW_3_sub_glued,
    fun z hz => hΦ_glued_bij z (hW_3_sub_glued hz),
    ⟨Φ_inv_3, hinv_cd_3, fun _ => rfl⟩,
    fun _ hx => hΦ_glued_eq_body (hK_base_sub_Wbs hx),
    fun x hx => Filter.eventually_of_mem (hW_body_s_open.mem_nhds (hK_base_sub_Wbs hx))
      fun _ hy => hΦ_glued_eq_body hy,
    fun t _ hx => hΦ_glued_eq_t t (hst_sub_Wts t hx),
    hStageIntV, hDout_diffeo, hDout_germ, hDout_avoid, hDout_pair⟩

end PolymorphicGraftWithOutlets

/-! ## Section 4 — Shared Grope-Carrier, Guard-Decomposition & Outer-Radius Helpers -/

section SharedHelpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Every leaf cap framing of a `SmoothModelGrope4D b h` lies inside `SmoothModelGrope4D.capsCarrier G`. -/
lemma p1bStep2_gropeLeafCap_framing_sub_capsCarrier {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h) (i : GropeLeafCapIndex G),
      range (gropeLeafCap G i).disc.framing ⊆ SmoothModelGrope4D.capsCarrier G
  | 0, _, _, () => Subset.rfl
  | _ + 1, _, G, ⟨j, Sum.inl s⟩ =>
      (p1bStep2_gropeLeafCap_framing_sub_capsCarrier (G.childA j) s).trans
        ((subset_iUnion (fun l => SmoothModelGrope4D.capsCarrier (G.childA l)) j).trans subset_union_left)
  | _ + 1, _, G, ⟨j, Sum.inr s⟩ =>
      (p1bStep2_gropeLeafCap_framing_sub_capsCarrier (G.childB j) s).trans
        ((subset_iUnion (fun l => SmoothModelGrope4D.capsCarrier (G.childB l)) j).trans subset_union_right)

lemma p1bStep2_gropeLeafCap_framing_sub_carrier {K : Set M} {h : ℕ} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b h) (i : GropeLeafCapIndex G) :
    range (gropeLeafCap G i).disc.framing ⊆ SmoothModelGrope4D.carrier G :=
  (p1bStep2_gropeLeafCap_framing_sub_capsCarrier G i).trans subset_union_right

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma p1bStep2_outerPoint_not_seam {K₁ K₂ : Set M} {b₀ : FramedDiskBoundary M K₁}
    {b₁ : FramedDiskBoundary M K₂} (C : OuterWhitneyCollar4D b₀ b₁)
    (p : outerCollarAnnulus) (hp : 1 / 2 < ‖(p.1.1 : Euc2)‖) :
    C.collarMap p ∉ range b₀.map := by
  rintro ⟨q, hq⟩
  have he : C.collarMap (oaiSeamPoint q) = b₀.map q := C.seam_eq q
  have h := C.isEmbedding.injective (he.trans hq)
  have hn := congrArg (fun x : outerCollarAnnulus => ‖(x.1.1 : Euc2)‖) h
  rw [oaiSeamPoint_norm q] at hn
  linarith

lemma p1bStep2_guard_decomp {t R : ℝ} (hR : 0 < R) {z : complexTwoSpace}
    (hz : z ∈ swarmIncomingGuard t R) :
    ∃ u v : Euc2, t ≤ ‖u‖ ∧ ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ z = (oaiEuc2Iso u, R • oaiEuc2Iso v) := by
  let u : Euc2 := oaiEuc2Iso.symm z.1
  let v : Euc2 := oaiEuc2Iso.symm (R⁻¹ • z.2)
  refine ⟨u, v, by simpa [u] using hz.1, by simpa [u] using hz.2.1, ?_, ?_⟩
  · dsimp [v]; rw [LinearIsometryEquiv.norm_map, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    exact (mul_le_mul_of_nonneg_left hz.2.2 (inv_nonneg.mpr hR.le)).trans (by rw [inv_mul_cancel₀ hR.ne'])
  · ext
    · simp [u]
    · dsimp [v]; rw [LinearIsometryEquiv.apply_symm_apply, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hR.ne', Complex.ofReal_one, one_mul]

/-- Compactness cutoff on `S'.baseMap` finding `ρ ∈ (3/4, 1)` such that `{ρ ≤ ‖q.1‖}` avoids any
closed set `Z` disjoint from `range b'.map`. -/
lemma p1bStep2_exists_outer_radius_avoiding {K : Set M}
    {b' : FramedDiskBoundary M K} (S' : SmoothModelSurfaceStage4D b')
    {Z : Set M} (hZ_cl : IsClosed Z) (hZ_disj : Disjoint Z (range b'.map)) :
    ∃ ρ : ℝ, 3 / 4 < ρ ∧ ρ < 1 ∧
      ∀ q : StandardHandle, ρ ≤ ‖(q.1 : Euc2)‖ → S'.baseMap (handleToEuc4 q) ∉ Z := by
  let A : Set StandardHandle := {q : StandardHandle | (3 / 4 : ℝ) ≤ ‖(q.1 : Euc2)‖}
  have hA_sub : A ⊆ puncturedDiscBase S'.toThickened.genus S'.genus_pos := fun q hq j => by
    have h1 := norm_sub_norm_le q.1.1 (punctureCenter S'.toThickened.genus j)
    have h2 := punctureCenter_norm_add_radius_lt_quarter S'.genus_pos j
    have hq' : (3 / 4 : ℝ) ≤ ‖q.1.1‖ := hq
    change punctureRadius S'.toThickened.genus ≤ ‖q.1.1 - punctureCenter S'.toThickened.genus j‖
    linarith
  have hA_cpt : IsCompact A := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have hf_cont : ContinuousOn (S'.baseMap ∘ handleToEuc4) A :=
    S'.contMDiffOn_baseMap.continuousOn.comp
      (continuous_euc2ProdToEuc4.comp (continuous_subtype_val.prodMap continuous_subtype_val)).continuousOn
      (fun q hq => S'.base_subset_dom (mem_image_of_mem _ (hA_sub hq)))
  let Kz : Set StandardHandle := A ∩ (S'.baseMap ∘ handleToEuc4) ⁻¹' Z
  have hKz_cpt : IsCompact Kz := by
    have hcl_sub : IsClosed {q : A | (S'.baseMap ∘ handleToEuc4) q.1 ∈ Z} :=
      hZ_cl.preimage (continuousOn_iff_continuous_domRestrict.mp hf_cont)
    have : CompactSpace A := isCompact_iff_compactSpace.mp hA_cpt
    have hEq : Kz = Subtype.val '' {q : A | (S'.baseMap ∘ handleToEuc4) q.1 ∈ Z} := by
      ext q; constructor
      · rintro ⟨hqA, hqZ⟩; exact ⟨⟨q, hqA⟩, hqZ, rfl⟩
      · rintro ⟨⟨q, hqA⟩, hqZ, rfl⟩; exact ⟨hqA, hqZ⟩
    rw [hEq]; exact hcl_sub.isCompact.image continuous_subtype_val
  by_cases hne : Kz.Nonempty
  · obtain ⟨q₀, hq₀_mem, hq₀_max⟩ := hKz_cpt.exists_isMaxOn hne
      (continuous_subtype_val.comp continuous_fst).norm.continuousOn
    have hlt1 : ‖(q₀.1 : Euc2)‖ < 1 := by
      rcases (mem_closedBall_zero_iff.mp q₀.1.2).eq_or_lt with h1 | hlt
      · exfalso
        let qa : attachingRegion := ⟨q₀, mem_sphere_zero_iff_norm.mpr h1⟩
        have hb : S'.baseMap (handleToEuc4 q₀) = b'.map qa := S'.agrees_b qa
        exact disjoint_left.mp hZ_disj hq₀_mem.2 ⟨qa, hb.symm⟩
      · exact hlt
    let ρ := max (7 / 8 : ℝ) ((‖(q₀.1 : Euc2)‖ + 1) / 2)
    refine ⟨ρ, by dsimp [ρ]; linarith [le_max_left (7 / 8 : ℝ) ((‖(q₀.1 : Euc2)‖ + 1) / 2)],
      max_lt (by norm_num) (by linarith), fun q hq hZ => ?_⟩
    have hqA : q ∈ A := by
      change (3 / 4 : ℝ) ≤ ‖(q.1 : Euc2)‖
      linarith [le_max_left (7 / 8 : ℝ) ((‖(q₀.1 : Euc2)‖ + 1) / 2)]
    have hle : ‖(q.1 : Euc2)‖ ≤ ‖(q₀.1 : Euc2)‖ := hq₀_max ⟨hqA, hZ⟩
    linarith [le_max_right (7 / 8 : ℝ) ((‖(q₀.1 : Euc2)‖ + 1) / 2)]
  · rw [not_nonempty_iff_eq_empty] at hne
    refine ⟨7 / 8, by norm_num, by norm_num, fun q hq hZ => ?_⟩
    have hqA : q ∈ A := by change (3 / 4 : ℝ) ≤ ‖(q.1 : Euc2)‖; linarith
    have hmem : q ∈ Kz := ⟨hqA, hZ⟩
    rw [hne] at hmem; exact hmem

lemma p1bStep2_stageEq_basisA {K : Set M} {b : FramedDiskBoundary M K}
    {S₁ S₂ : SmoothModelSurfaceStage4D b} (h : S₁ = S₂)
    (j : Fin S₁.toThickened.genus) (p : attachingRegion) :
    (S₂.toThickened.basisA (j.cast (congrArg (fun st => st.toThickened.genus) h))).map p =
      (S₁.toThickened.basisA j).map p := by
  subst h; rfl

lemma p1bStep2_stageEq_basisB {K : Set M} {b : FramedDiskBoundary M K}
    {S₁ S₂ : SmoothModelSurfaceStage4D b} (h : S₁ = S₂)
    (j : Fin S₁.toThickened.genus) (p : attachingRegion) :
    (S₂.toThickened.basisB (j.cast (congrArg (fun st => st.toThickened.genus) h))).map p =
      (S₁.toThickened.basisB j).map p := by
  subst h; rfl

lemma p1bStep2_stageEq_torus {K : Set M} {b : FramedDiskBoundary M K}
    {S₁ S₂ : SmoothModelSurfaceStage4D b} (h : S₁ = S₂)
    (j : Fin S₁.toThickened.genus) :
    S₁.torusMap j '' modelPuncturedTorus4D =
      S₂.torusMap (j.cast (congrArg (fun st => st.toThickened.genus) h)) '' modelPuncturedTorus4D := by
  subst h; rfl

end SharedHelpers

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_allUncappedNonempty_extend
#print axioms Poincare4DModern.Core.p1bStep2_bodyD_exists_rimClear_guard
#print axioms Poincare4DModern.Core.p1bStep2_graft_with_outlets
