import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_InitialCaps4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_LocalizedPush4D
import Submission.P4D.Poincare4DModern.Core.OAIV3ParallelDualShift4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 4A-1b: Stage-1 Dual Uniqueness & Collar-Clearing Cap Push (`OAI_SwarmP1BDirect_Step2_CollarPush4D`)

Provides the Stage-1 dual uniqueness and collar-clearing infrastructure for Modules 4A-2, 4B, and 5:
1. `p1bStep2_bW_sub_obstacleWExt`: `range (OG.b_W l).map ⊆ OG.obstacleWExt`.
2. `p1bStep2_stage1_dual_unique_hit` & `p1bStep2_shifted_dual_unique_hit`: for every normal fiber
   coordinate `v₀ : ClosedD2`, `(D.Q.dual l).framing (s, v₀) ∈ (E l).T6.baseCarrier ↔ s = D.Q.hitSphere l`,
   inherited verbatim by every parallel shift `Q'` from `D.Q.exists_shifted_handoff_avoiding`.
3. `p1bStep2_thin_smoothCap`: normal-fiber thinning of `C : SmoothCap4D b` into any open `O_bdy`
   around its boundary core circle, preserving `extMap (u, 0)` on ALL `u : Euc2`, `collar_reg`,
   `dp_open`, `transverse`, `no_triple`, `discSelfInterSignSum`, and `range framing` inclusion.
4. `p1bStep2_terminalBoundary_disj_pushBox` & `p1bStep2_clear_collar_preserving_cap`: pushes any
   smooth Level-7 cap cleanly off `range (E l).T6.collar.collarMap ∪ (E l).T6.Φ '' (E l).T6.L`
   inside `(H5.U l ∩ interior (D.N₀ l)) \ (closure O_bdy ∪ ⋃ m ≠ l, (E m).T6.baseCarrier)`.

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

open private cinfFramedDisc_of_global_smooth_l4 from Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D

section CollarPushAndDualHit

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

/-- `range (OG.b_W l).map ⊆ OG.obstacleWExt` via the inner seam of `OG.outerCollar l`. -/
lemma p1bStep2_bW_sub_obstacleWExt (l : OG.κ) :
    range (OG.b_W l).map ⊆ OG.obstacleWExt := by
  rintro _ ⟨p, rfl⟩
  refine Or.inr (mem_iUnion.mpr ⟨l, oaiSeamPoint p, ?_, (OG.outerCollar l).seam_eq p⟩)
  change (1 / 2 : ℝ) ≤ ‖((oaiSeamPoint p).1.1 : Euc2)‖
  rw [oaiSeamPoint_norm p]

/-- **Stage-1 Dual Unique Hit for Every Normal Fiber**:
For every `v₀ : ClosedD2` and `s : SphereS2`, `(D.Q.dual l).framing (s, v₀)` meets
`(E l).T6.baseCarrier` if and only if `s = D.Q.hitSphere l`! -/
theorem p1bStep2_stage1_dual_unique_hit
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {l : OG.κ} (E : P1BDirectRerootedSixLevelExtra D H5 l)
    (v₀ : ClosedD2) (s : SphereS2) :
    (D.Q.dual l).framing (s, v₀) ∈ E.T6.baseCarrier ↔ s = D.Q.hitSphere l := by
  have hLvl : E.T6.tower.HasLevels p1bSixLevelBodyPattern := E.T6.levels
  cases hT : E.T6.tower with
  | terminal _ => simp [p1bSixLevelBodyPattern, hT] at hLvl
  | @attach τ r₁ h₁ =>
    cases τ with
    | partiallyCapped => simp [p1bSixLevelBodyPattern, hT] at hLvl
    | uncapped =>
      have hsup : E.T6.tower.support = r₁.surface.image ∪ ⋃ i : r₁.Outlet, (h₁ i).support := by
        rw [hT, Tower.support, r₁.support_of_single_sheet (by simp)]
      constructor
      · intro hmem
        rcases hmem with hΦ | hcol
        · by_cases hs : s ∈ range (D.Q.patch l)
          · obtain ⟨u, rfl⟩ := hs
            rw [D.Q.product_patch l u v₀] at hΦ
            let w : Euc2 := D.Q.hitBase l + D.Q.patchRadius l • v₀.1
            have hw : ‖w - D.Q.hitBase l‖ ≤ D.Q.patchRadius l := by
              dsimp [w]; rw [add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg (D.Q.patchRadius_pos l).le]
              nlinarith [D.Q.patchRadius_pos l, mem_closedBall_zero_iff.mp v₀.2]
            have hv : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
            rcases hΦ with ⟨x, hx, hEqx⟩
            rcases hx with hsup_x | hLx
            · rw [hsup] at hsup_x
              rcases hsup_x with hr1 | hhi
              · have hIn : (D.G_W l).stage1.baseMap (euc2ProdToEuc4 (w, u.1)) ∈ E.T6.Φ '' r₁.surface.image :=
                  ⟨x, hr1, hEqx⟩
                have hu0 : u.1 = 0 := (E.stage1_patch_core_iff r₁ h₁ hT w u.1 hw hv).mp hIn
                have hu_eq : u = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext hu0
                rw [hu_eq, D.Q.patch_center l]
              · obtain ⟨i, hi⟩ := mem_iUnion.mp hhi
                have hmemHi : (D.Q.dual l).framing (D.Q.patch l u, v₀) ∈ E.T6.Φ '' (h₁ i).support := by
                  rw [D.Q.product_patch l u v₀]; exact ⟨x, hi, hEqx⟩
                exact (disjoint_left.mp (E.dual_higher_clear r₁ h₁ hT i) (mem_range_self _) hmemHi).elim
            · have hInL : (D.G_W l).stage1.baseMap (euc2ProdToEuc4 (w, u.1)) ∈ E.T6.Φ '' E.T6.L :=
                ⟨x, hLx, hEqx⟩
              obtain ⟨_, ⟨⟨w', v'⟩, ⟨hlo', hhi', hv'⟩, rfl⟩, hEqL⟩ :=
                E.collar_L_sub_pushBox (Or.inr hInL)
              have hw1 : ‖w‖ ≤ 1 := by
                have := norm_add_le (D.Q.hitBase l) (D.Q.patchRadius l • v₀.1)
                rw [norm_smul, Real.norm_of_nonneg (D.Q.patchRadius_pos l).le] at this
                nlinarith [D.Q.hit_room l, D.Q.patchRadius_pos l, mem_closedBall_zero_iff.mp v₀.2]
              have hw_pd : ∀ j : Fin (D.G_W l).stage1.toThickened.genus,
                  punctureRadius (D.G_W l).stage1.toThickened.genus ≤
                    ‖w - punctureCenter (D.G_W l).stage1.toThickened.genus j‖ := fun j => by
                have htri : ‖D.Q.hitBase l - punctureCenter (D.G_W l).stage1.toThickened.genus j‖ ≤
                    ‖w - punctureCenter (D.G_W l).stage1.toThickened.genus j‖ + ‖w - D.Q.hitBase l‖ := by
                  have he : D.Q.hitBase l - punctureCenter (D.G_W l).stage1.toThickened.genus j =
                      (w - punctureCenter (D.G_W l).stage1.toThickened.genus j) - (w - D.Q.hitBase l) := by abel
                  calc ‖D.Q.hitBase l - punctureCenter (D.G_W l).stage1.toThickened.genus j‖
                      = ‖(w - punctureCenter (D.G_W l).stage1.toThickened.genus j) - (w - D.Q.hitBase l)‖ :=
                        congrArg norm he
                    _ ≤ _ := norm_sub_le _ _
                linarith [D.Q.hit_avoids_punctures l j]
              have hw'1 : ‖w'‖ ≤ 1 := by
                have hmemC : w' ∈ D.Q.diskReparam l '' ClosedD2 :=
                  ⟨(D.Q.diskReparam l).symm w', mem_closedBall_zero_iff.mpr hhi', (D.Q.diskReparam l).apply_symm_apply w'⟩
                rw [D.Q.diskReparam_closed l] at hmemC; exact mem_closedBall_zero_iff.mp hmemC
              have hw'_pd : ∀ j : Fin (D.G_W l).stage1.toThickened.genus,
                  punctureRadius (D.G_W l).stage1.toThickened.genus ≤
                    ‖w' - punctureCenter (D.G_W l).stage1.toThickened.genus j‖ := fun j => by
                by_contra! hlt
                have hlt2 := E.hδ_push_punc j ((D.Q.diskReparam l).symm w')
                  (by rw [(D.Q.diskReparam l).apply_symm_apply]; exact hlt.le)
                linarith [E.hδ_push_pos]
              let p₁ : StandardHandle := (⟨w', mem_closedBall_zero_iff.mpr hw'1⟩, ⟨v', mem_closedBall_zero_iff.mpr hv'⟩)
              let p₂ : StandardHandle := (⟨w, mem_closedBall_zero_iff.mpr hw1⟩, u)
              have hEq4 := (D.G_W l).stage1.injOn_base ⟨p₁, hw'_pd, rfl⟩ ⟨p₂, hw_pd, rfl⟩ hEqL
              have hww' : w' = w := by
                simpa [handleToEuc4, p₁, p₂] using congrArg (fun z => (euc4ToEuc2Prod z).1) hEq4
              rw [hww'] at hlo'
              linarith [E.hδ_push_patch v₀, E.hδ_push_pos]
          · exact (disjoint_left.mp E.dual_outside_patch_clear ⟨(s, v₀), hs, rfl⟩ hΦ).elim
        · exact (disjoint_left.mp E.dual_collar_clear (mem_range_self _) hcol).elim
      · rintro rfl
        have hEq0 : (D.Q.dual l).framing (D.Q.hitSphere l, v₀) =
            (D.G_W l).stage1.baseMap (euc2ProdToEuc4 (D.Q.hitBase l + D.Q.patchRadius l • v₀.1, 0)) := by
          rw [← D.Q.patch_center l, D.Q.product_patch l ⟨0, mem_closedBall_self zero_le_one⟩ v₀]
        rw [hEq0]
        have hw : ‖(D.Q.hitBase l + D.Q.patchRadius l • v₀.1) - D.Q.hitBase l‖ ≤ D.Q.patchRadius l := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (D.Q.patchRadius_pos l).le]
          nlinarith [D.Q.patchRadius_pos l, mem_closedBall_zero_iff.mp v₀.2]
        have hr1 : (D.G_W l).stage1.baseMap (euc2ProdToEuc4 (D.Q.hitBase l + D.Q.patchRadius l • v₀.1, 0)) ∈
            E.T6.Φ '' r₁.surface.image :=
          (E.stage1_patch_core_iff r₁ h₁ hT _ 0 hw (by simp)).mpr rfl
        exact Or.inl (image_mono (fun x hx => Or.inl (hsup.symm ▸ Or.inl hx)) hr1)

/-- Corollary of `p1bStep2_stage1_dual_unique_hit` for any shifted handoff `Q'` from
`P1BGeometricHandoffV3.exists_shifted_handoff_avoiding`. -/
theorem p1bStep2_shifted_dual_unique_hit
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {l : OG.κ} (E : P1BDirectRerootedSixLevelExtra D H5 l)
    {Q' : P1BGeometricHandoffV3 OG D.N₀ D.G_W}
    (hHitSph : Q'.hitSphere l = D.Q.hitSphere l)
    (hShift : ∀ (s : SphereS2) (w : ClosedD2), ∃ w' : ClosedD2,
      (Q'.dual l).framing (s, w) = (D.Q.dual l).framing (s, w'))
    (w : ClosedD2) (s : SphereS2) :
    (Q'.dual l).framing (s, w) ∈ E.T6.baseCarrier ↔ s = Q'.hitSphere l := by
  obtain ⟨w', hw'⟩ := hShift s w
  rw [hw', hHitSph]
  exact p1bStep2_stage1_dual_unique_hit E w' s

/-- **Normal-Fiber Thinning (`p1bStep2_thin_smoothCap`)**:
Shrinks the normal fiber of a `SmoothCap4D b` by `ρ ∈ (0, 1]` via `scaleV4D ρ` so `range b'.map`
lies inside any open neighborhood `O_bdy` of its boundary core circle `C.disc.core '' BoundaryS1`,
preserving `extMap (u, 0)` on ALL `u : Euc2`, `collar_reg`, `range framing` inclusion, `dp_open`,
`transverse`, `no_triple`, and `discSelfInterSignSum`. -/
theorem p1bStep2_thin_smoothCap
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    {O_bdy : Set M} (hO_open : IsOpen O_bdy)
    (hO_core : ∀ z : BoundaryS1, C.disc.core (boundaryS1ToD2 z) ∈ O_bdy)
    (h_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v)
    (h_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w) :
    ∃ (ρ : ℝ) (b' : FramedDiskBoundary M K_obs) (C' : SmoothCap4D b'),
      0 < ρ ∧ ρ ≤ 1 ∧
      C'.disc.extMap = C.disc.extMap ∘ scaleV4D ρ ∧
      (∀ u : Euc2, C'.disc.extMap (euc2ProdToEuc4 (u, 0)) = C.disc.extMap (euc2ProdToEuc4 (u, 0))) ∧
      (∀ u : Euc2,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C.disc.extMap)
          (euc2ProdToEuc4 (u, 0))) →
        Function.Bijective (fderiv ℝ (chartAt Euc4 (C'.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C'.disc.extMap)
          (euc2ProdToEuc4 (u, 0)))) ∧
      range C'.disc.framing ⊆ range C.disc.framing ∧
      range b'.map ⊆ O_bdy ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc w → u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc := by
  let K_s1 : Set Euc4 := euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)})
  have hKs1_cpt : IsCompact K_s1 :=
    ((isCompact_sphere (0 : Euc2) 1).prod isCompact_singleton).image continuous_euc2ProdToEuc4
  have hKs1_sub : K_s1 ⊆ C.disc.extMap ⁻¹' O_bdy := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    change C.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ O_bdy
    have := hO_core ⟨u, hu⟩
    rwa [← discCoreMap4D_eq_core C.disc] at this
  obtain ⟨η, hη_pos, hη_sub⟩ :=
    hKs1_cpt.exists_thickening_subset_open (hO_open.preimage C.disc.contMDiff_extMap.continuous) hKs1_sub
  let ρ : ℝ := min 1 (η / 2)
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (half_pos hη_pos)
  have hρ_le1 : ρ ≤ 1 := min_le_left _ _
  have hρ_ltη : ρ < η := (min_le_right _ _).trans_lt (half_lt_self hη_pos)
  let Eρ : Euc4 → M := C.disc.extMap ∘ scaleV4D ρ
  have hEρ_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Eρ :=
    C.disc.contMDiff_extMap.comp (contDiff_scaleV4D ρ).contMDiff
  have hscale0 (u : Euc2) : scaleV4D ρ (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
    unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
  have hEρ_0 (u : Euc2) : Eρ (euc2ProdToEuc4 (u, 0)) = C.disc.extMap (euc2ProdToEuc4 (u, 0)) :=
    congrArg C.disc.extMap (hscale0 u)
  let shrinkH : StandardHandle → StandardHandle := fun p =>
    (p.1, ⟨ρ • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
  have hsh_eq (p : StandardHandle) : scaleV4D ρ (handleToEuc4 p) = handleToEuc4 (shrinkH p) := by
    unfold scaleV4D handleToEuc4 shrinkH; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hEρ_eq_fr (p : StandardHandle) : Eρ (handleToEuc4 p) = C.disc.framing (shrinkH p) := by
    change C.disc.extMap (scaleV4D ρ (handleToEuc4 p)) = _; rw [hsh_eq, C.disc.extMap_eq]
  have hEρ_bij_gen (z : Euc4)
      (h : Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap (scaleV4D ρ z)) ∘ C.disc.extMap) (scaleV4D ρ z))) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Eρ z) ∘ Eρ) z) := by
    have hAt : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (C.disc.extMap (scaleV4D ρ z)) ∘ C.disc.extMap) (scaleV4D ρ z) :=
      (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        C.disc.contMDiff_extMap.contMDiffAt
    have hch := ((contMDiffAt_iff_contDiffAt.mp hAt).differentiableAt (by simp)).hasFDerivAt.comp z
      ((contDiff_scaleV4D ρ).differentiable (by simp) z).hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (C.disc.extMap (scaleV4D ρ z)) ∘ C.disc.extMap) ∘
      scaleV4D ρ) z)
    rw [hch.fderiv]
    exact h.comp (scaleV4D_bijective_fderiv hρ_pos.ne' z)
  have hEρ_bij (p : StandardHandle) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Eρ (handleToEuc4 p)) ∘ Eρ) (handleToEuc4 p)) :=
    hEρ_bij_gen (handleToEuc4 p) (by rw [hsh_eq]; exact C.bij_fderiv (shrinkH p))
  have hEρ_sub : Eρ '' (handleToEuc4 '' (Set.univ : Set StandardHandle)) ⊆ range C.disc.framing := by
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; exact ⟨shrinkH p, (hEρ_eq_fr p).symm⟩
  have hEρ_disjK : Disjoint (Eρ '' (handleToEuc4 '' (Set.univ : Set StandardHandle))) K_obs :=
    C.disc.disjoint_K.mono_left hEρ_sub
  have hBdy_inj : Injective (fun p : attachingRegion => Eρ (handleToEuc4 p.1)) := fun p q hEq => by
    have h1 : b.map ⟨shrinkH p.1, p.2⟩ = b.map ⟨shrinkH q.1, q.2⟩ := by
      rw [← C.disc.agrees_boundary, ← C.disc.agrees_boundary, ← hEρ_eq_fr, ← hEρ_eq_fr]; exact hEq
    have h2 : shrinkH p.1 = shrinkH q.1 := congrArg Subtype.val (b.isEmbedding.injective h1)
    have hp1 : p.1.1 = q.1.1 := by simpa [shrinkH] using congrArg Prod.fst h2
    have hp2 : ρ • p.1.2.1 = ρ • q.1.2.1 := by simpa [shrinkH] using congrArg (fun x : StandardHandle => x.2.1) h2
    exact Subtype.ext (Prod.ext hp1 (Subtype.ext (smul_right_injective Euc2 hρ_pos.ne' hp2)))
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage
      (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
  let b' : FramedDiskBoundary M K_obs :=
    { map := fun p => Eρ (handleToEuc4 p.1)
      isEmbedding := ((hEρ_cd.continuous.comp
        (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding hBdy_inj).isEmbedding
      disjoint_obstacle := hEρ_disjK.mono_left (by
        rintro _ ⟨p, rfl⟩; exact ⟨handleToEuc4 p.1, ⟨p.1, mem_univ _, rfl⟩, rfl⟩) }
  let disc' : CInfFramedDisc b' :=
    cinfFramedDisc_of_global_smooth_l4 b' Eρ hEρ_cd (fun _ => rfl) hEρ_disjK hEρ_bij
  have hOpen_disj : Disjoint (disc'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b'.map) := by
    rw [disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    have hEq : Eρ (handleToEuc4 p) = Eρ (handleToEuc4 q.1) := hq.symm
    have h1 : C.disc.framing (shrinkH p) = b.map ⟨shrinkH q.1, q.2⟩ := by
      rw [← C.disc.agrees_boundary, ← hEρ_eq_fr p, ← hEρ_eq_fr q.1]; exact hEq
    exact disjoint_left.mp C.open_disj_bdy ⟨shrinkH p, hp, rfl⟩ ⟨⟨shrinkH q.1, q.2⟩, h1.symm⟩
  let C' : SmoothCap4D b' := ⟨disc', hEρ_bij, hOpen_disj⟩
  have hCoreEq : ∀ u ∈ ClosedD2, discCoreMap4D C'.disc u = discCoreMap4D C.disc u := fun u _ => hEρ_0 u
  have hInv := l4Disk_preserve_dp_invariants_of_eqCore orient C C' hCoreEq h_dp_open h_tr h_no_triple
  have hBdy_O : range b'.map ⊆ O_bdy := by
    rintro _ ⟨p, rfl⟩
    have hdist : dist (scaleV4D ρ (handleToEuc4 p.1)) (euc2ProdToEuc4 (p.1.1.1, 0)) < η := by
      rw [dist_eq_norm]; unfold scaleV4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hsub := norm_euc2ProdToEuc4_sub_le p.1.1.1 (ρ • p.1.2.1) p.1.1.1 0
      rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρ_pos.le] at hsub
      have : ρ * ‖p.1.2.1‖ ≤ ρ := by nlinarith [mem_closedBall_zero_iff.mp p.1.2.2]
      linarith
    exact hη_sub (mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1.1, 0),
      ⟨(p.1.1.1, 0), ⟨p.2, rfl⟩, rfl⟩, hdist⟩)
  refine ⟨ρ, b', C', hρ_pos, hρ_le1, rfl, hEρ_0, fun u hu => ?_, ?_, hBdy_O, hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2⟩
  · exact hEρ_bij_gen (euc2ProdToEuc4 (u, 0)) (by rw [hscale0]; exact hu)
  · rintro _ ⟨p, rfl⟩; exact ⟨shrinkH p, (hEρ_eq_fr p).symm⟩

/-- Every Level-6 terminal boundary circle `(E k).T6.Φ '' ((E k).T6.tower.terminalBoundary t).support`
is disjoint from the closed Stage-1 outer-annulus push box of `(E l)` for ALL `k, l : OG.κ`! -/
theorem p1bStep2_terminalBoundary_disj_pushBox
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    (E : ∀ m : OG.κ, P1BDirectRerootedSixLevelExtra D H5 m)
    (k : OG.κ) (t : (E k).T6.tower.Terminal) (l : OG.κ) :
    Disjoint ((E k).T6.Φ '' ((E k).T6.tower.terminalBoundary t).support)
      ((D.G_W l).stage1.baseMap '' (handleToEuc4 ''
        (puncturedDiscBase (D.G_W l).stage1.toThickened.genus (D.G_W l).stage1.genus_pos ∩
          {p : StandardHandle | 1 / 2 - 2 * (E l).δ_push ≤ ‖(D.Q.diskReparam l).symm p.1.1‖}))) := by
  by_cases hkl : k = l
  · subst hkl
    have hgen : ∀ (T : Tower) (hEq : T = (E k).B_tower.extend
          (fun s => Tower.attach ((E k).stage6 s) (fun o => Tower.terminal (((E k).stage6 s).outletCircle o))))
          (j : T.Terminal), ∃ s : (E k).B_tower.Terminal, (T.terminalBoundary j).support ⊆ ((E k).stage6 s).interiorSupport := by
      rintro _ rfl j
      let e := l4ro_extendTerminalEquiv (E k).B_tower (E k).stage6
      refine ⟨(e j).1, ?_⟩
      rw [l4ro_extendTerminalEquiv_boundary (E k).B_tower (E k).stage6 j]
      exact ((E k).stage6 (e j).1).tips (e j).2
    obtain ⟨s, hs⟩ := hgen (E k).T6.tower (E k).tower_eq t
    exact ((E k).stage6_int_disj_annulus s).mono_left (image_mono hs)
  · rw [disjoint_left]
    rintro y ⟨x, hx, rfl⟩ ⟨_, ⟨p, ⟨hp_pd, _⟩, rfl⟩, hyEq⟩
    have hyUk : (E k).T6.Φ x ∈ H5.U k :=
      (E k).T6.image_sub (mem_image_of_mem _ ((E k).T6.base_sub (Or.inl ((E k).T6.tower.outlet_subset t hx))))
    have hySt1 : (D.G_W l).stage1.baseMap (handleToEuc4 p) ∈ (H5.G5 l).stage.toThickened.thickening := by
      rw [H5.stage1_eq l]; exact (D.G_W l).stage1.thickening_eq ▸ Or.inl ⟨handleToEuc4 p, ⟨p, hp_pd, rfl⟩, rfl⟩
    by_cases hb : (D.G_W l).stage1.baseMap (handleToEuc4 p) ∈ range (OG.b_W l).map
    · exact H5.U_sub_ext k (hyEq ▸ hyUk) (p1bStep2_bW_sub_obstacleWExt l hb)
    · exact disjoint_left.mp (H5.U_pw hkl) (hyEq ▸ hyUk) (H5.carrier_sdiff_sub l ⟨Or.inl (Or.inl (Or.inl hySt1)), hb⟩)

set_option maxHeartbeats 2400000 in
/-- **Localized Collar-Preserving Stage-1 Collar+Guard Push (`p1bStep2_clear_collar_preserving_cap`)**:
Clears `range (E l).T6.collar.collarMap ∪ (E l).T6.Φ '' (E l).T6.L` from a smooth cap `C` via a
diffeomorphism `Φ` supported strictly inside `(H5.U l ∩ interior (D.N₀ l)) \ (closure O_bdy ∪ ⋃ m ≠ l, (E m).T6.baseCarrier)`,
preserving the two-sided collar match, `collar_reg`, `OG.obstacleWExt` clearance, ALL foreign
`(E m).T6.baseCarrier` disjointness, `dp_open`, `transverse`, `no_triple`, and `discSelfInterSignSum`! -/
theorem p1bStep2_clear_collar_preserving_cap
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    (E : ∀ m : OG.κ, P1BDirectRerootedSixLevelExtra D H5 m)
    (k : OG.κ) (t : (E k).T6.tower.Terminal) (l : OG.κ)
    {b : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b)
    {d₀ R₀ : ℝ} (hd₀_pos : 0 < d₀) (hd₀_lt1 : d₀ < 1) (hR₀_gt1 : 1 < R₀)
    (hCol_match : ∀ u : Euc2, d₀ < ‖u‖ → ‖u‖ < R₀ →
      C.disc.extMap (euc2ProdToEuc4 (u, 0)) =
        ((E k).T6.Φ ∘ ((E k).T6.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm)
          (euc2ProdToEuc4 (u, 0)))
    (hCol_reg : ∀ u : Euc2, d₀ < ‖u‖ → ‖u‖ < R₀ →
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (C.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C.disc.extMap)
          (euc2ProdToEuc4 (u, 0))))
    (h_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v)
    (h_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w) :
    ∃ (b' : FramedDiskBoundary M OG.obstacleWExt) (C' : SmoothCap4D b') (Φ : SmoothDiffeo4D M)
      (d₁ R₁ : ℝ),
      d₀ < d₁ ∧ d₁ < 1 ∧ 1 < R₁ ∧ R₁ < R₀ ∧
      (∀ x, x ∉ H5.U l ∩ interior (D.N₀ l) → Φ x = x) ∧
      (∀ m, m ≠ l → ∀ x ∈ (E m).T6.baseCarrier, Φ x = x) ∧
      range C'.disc.framing ⊆ Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ (H5.U l ∩ interior (D.N₀ l)) ∧
      Disjoint (range C'.disc.framing) (range (E l).T6.collar.collarMap ∪ (E l).T6.Φ '' (E l).T6.L) ∧
      Disjoint (range C'.disc.framing) OG.obstacleWExt ∧
      (∀ u : Euc2, d₁ < ‖u‖ → ‖u‖ < R₁ →
        C'.disc.extMap (euc2ProdToEuc4 (u, 0)) =
          ((E k).T6.Φ ∘ ((E k).T6.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm)
            (euc2ProdToEuc4 (u, 0))) ∧
      (∀ u : Euc2, d₁ < ‖u‖ → ‖u‖ < R₁ →
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 (C'.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C'.disc.extMap)
            (euc2ProdToEuc4 (u, 0)))) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc w → u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum P.orient C'.disc = discSelfInterSignSum P.orient C.disc := by
  classical
  let bc := (E k).T6.tower.terminalBoundary t
  let γ : Set M := (E k).T6.Φ '' bc.support
  have hγ_cpt : IsCompact γ :=
    (isCompact_attachingCircle.image_of_continuousOn bc.diffeoOn.cont).image_of_continuousOn
      ((E k).T6.smooth.continuousOn.mono (fun _ hx => (E k).T6.base_sub (Or.inl ((E k).T6.tower.outlet_subset t hx))))
  let S1 := (D.G_W l).stage1
  let K_box : Set M := S1.baseMap '' (handleToEuc4 ''
    (puncturedDiscBase S1.toThickened.genus S1.genus_pos ∩
      {p : StandardHandle | 1 / 2 - 2 * (E l).δ_push ≤ ‖(D.Q.diskReparam l).symm p.1.1‖}))
  have hKbox_cpt : IsCompact K_box := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hcl : IsClosed (puncturedDiscBase S1.toThickened.genus S1.genus_pos ∩
        {p : StandardHandle | 1 / 2 - 2 * (E l).δ_push ≤ ‖(D.Q.diskReparam l).symm p.1.1‖}) :=
      (isCompact_puncturedDiscBase S1.toThickened.genus S1.genus_pos).isClosed.inter
        (isClosed_le continuous_const ((D.Q.diskReparam l).symm.continuous.comp
          (continuous_subtype_val.comp continuous_fst)).norm)
    exact (hcl.isCompact.image isEmbedding_handleToEuc4.continuous).image_of_continuousOn
      (S1.contMDiffOn_baseMap.continuousOn.mono (fun _ hx => S1.base_subset_dom (image_mono inter_subset_left hx)))
  have hγ_disj_box : Disjoint γ K_box := p1bStep2_terminalBoundary_disj_pushBox E k t l
  obtain ⟨η, hη_pos, hη_sub⟩ := hγ_cpt.exists_thickening_subset_open hKbox_cpt.isClosed.isOpen_compl
    (disjoint_left.mp hγ_disj_box)
  let O_bdy : Set M := Metric.thickening (η / 2) γ
  have hObdy_o : IsOpen O_bdy := Metric.isOpen_thickening
  have hClObdy_disj : Disjoint (closure O_bdy) K_box := by
    rw [disjoint_left]; intro x hx hxK
    obtain ⟨y, hyO, hyx⟩ := Metric.mem_closure_iff.mp hx (η / 2) (half_pos hη_pos)
    obtain ⟨z, hzγ, hzy⟩ := Metric.mem_thickening_iff.mp hyO
    exact hη_sub (Metric.mem_thickening_iff.mpr ⟨z, hzγ, (dist_triangle x y z).trans_lt (by linarith)⟩) hxK
  have hCore_in_γ (z : BoundaryS1) : C.disc.core (boundaryS1ToD2 z) ∈ γ := by
    rw [← discCoreMap4D_eq_core C.disc]
    change C.disc.extMap (euc2ProdToEuc4 (z.1, 0)) ∈ γ
    have hz1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    rw [hCol_match z.1 (by linarith) (by linarith)]
    refine ⟨bc.chart (complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (z.1, 0))),
      ⟨complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (z.1, 0)), ?_, rfl⟩, rfl⟩
    rw [attachingCircle_iff]
    have hEq : complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (z.1, 0)) = (complexToEuc2CLE_A8.symm z.1, 0) := by
      apply complexTwoToEuc4CLE_A8.injective; rw [complexTwoToEuc4CLE_A8.apply_symm_apply]
      symm
      change euc2ProdToEuc4 (complexToEuc2CLE_A8 (complexToEuc2CLE_A8.symm z.1), complexToEuc2CLE_A8 0) = _
      rw [complexToEuc2CLE_A8.apply_symm_apply, map_zero]
    rw [hEq]; exact ⟨by rw [complexToEuc2CLE_A8_symm_norm, hz1], rfl⟩
  obtain ⟨_, b', C_th, _, _, _, hCth_0, hCth_reg, hCth_sub, hb'_O, hth_dp, hth_tr, hth_nt, hth_sum⟩ :=
    p1bStep2_thin_smoothCap P.orient C hObdy_o (fun z => Metric.self_subset_thickening (half_pos hη_pos) _ (hCore_in_γ z))
      h_dp_open h_tr h_no_triple
  have hS1_pre : Metric.sphere (0 : Euc2) 1 ⊆ (discCoreMap4D C_th.disc) ⁻¹' O_bdy := fun u hu => by
    change C_th.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ O_bdy
    rw [hCth_0 u]
    have := hCore_in_γ ⟨u, hu⟩
    rw [← discCoreMap4D_eq_core C.disc] at this
    exact Metric.self_subset_thickening (half_pos hη_pos) _ this
  obtain ⟨δ_c, hδc_pos, hδc_sub⟩ := (isCompact_sphere (0 : Euc2) 1).exists_thickening_subset_open
    (hObdy_o.preimage (C_th.disc.contMDiff_extMap.continuous.comp
      (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const)))) hS1_pre
  let d₁ : ℝ := max ((d₀ + 1) / 2) (1 - δ_c / 2)
  let R₁ : ℝ := min ((1 + R₀) / 2) (1 + δ_c / 2)
  have hd₁_gt : d₀ < d₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hd₁_lt1 : d₁ < 1 := max_lt (by linarith) (by linarith)
  have hR₁_gt1 : 1 < R₁ := lt_min (by linarith) (by linarith)
  have hR₁_ltR₀ : R₁ < R₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hCol_in_O (u : Euc2) (hu1 : d₁ < ‖u‖) (hu2 : ‖u‖ < R₁) :
      C_th.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ O_bdy := by
    have hu_pos : 0 < ‖u‖ := by linarith
    let u1 : Euc2 := ‖u‖⁻¹ • u
    have hu1_s : u1 ∈ Metric.sphere (0 : Euc2) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hdist : dist u u1 < δ_c := by
      rw [dist_eq_norm, show u - u1 = (1 - ‖u‖⁻¹) • u by dsimp [u1]; rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs]
      have habs : |1 - ‖u‖⁻¹| * ‖u‖ = |‖u‖ - 1| := by
        rw [show |1 - ‖u‖⁻¹| * ‖u‖ = |1 - ‖u‖⁻¹| * |‖u‖| by rw [abs_of_pos hu_pos], ← abs_mul]
        congr 1; field_simp [hu_pos.ne']
      rw [habs, abs_lt]
      have h1 : 1 - δ_c / 2 < ‖u‖ := (le_max_right _ _).trans_lt hu1
      have h2 : ‖u‖ < 1 + δ_c / 2 := hu2.trans_le (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    exact hδc_sub (mem_thickening_iff.mpr ⟨u1, hu1_s, hdist⟩)
  let Z_for : Set M := ⋃ m : {m : OG.κ // m ≠ l}, (E m.1).T6.baseCarrier
  have hZfor_cl : IsClosed Z_for :=
    ((p1bStep2_baseCarrier_locallyFinite D H5 E).comp_injective Subtype.val_injective).isClosed_iUnion
      fun m => (E m.1).T6.isCompact_baseCarrier.isClosed
  let Ω_push : Set M := (H5.U l ∩ interior (D.N₀ l)) \ (closure O_bdy ∪ Z_for)
  have hΩ_open : IsOpen Ω_push := ((H5.U_open l).inter isOpen_interior).sdiff (isClosed_closure.union hZfor_cl)
  have hBox_sub_Ω : S1.baseMap '' (euc2ProdToEuc4 ''
      {p : Euc2 × Euc2 | 1 / 2 - 2 * (E l).δ_push ≤ ‖(D.Q.diskReparam l).symm p.1‖ ∧
        ‖(D.Q.diskReparam l).symm p.1‖ < 1 ∧ ‖p.2‖ ≤ 1}) ⊆ Ω_push := by
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hlo, hhi, hv⟩, rfl⟩, rfl⟩
    have hu_open : ‖u‖ < 1 := by
      have hdO : D.Q.diskReparam l '' OpenD2 = OpenD2 := by
        have hi := (D.Q.diskReparam l).image_interior ClosedD2
        rw [D.Q.diskReparam_closed l, interior_closedBall _ (by norm_num)] at hi
        simpa [interior_closedBall] using hi
      have hmem : u ∈ D.Q.diskReparam l '' OpenD2 :=
        ⟨(D.Q.diskReparam l).symm u, mem_ball_zero_iff.mpr hhi, (D.Q.diskReparam l).apply_symm_apply u⟩
      rw [hdO] at hmem; exact mem_ball_zero_iff.mp hmem
    have hu_pd : ∀ j : Fin S1.toThickened.genus, punctureRadius S1.toThickened.genus ≤ ‖u - punctureCenter S1.toThickened.genus j‖ := by
      intro j; by_contra! hlt
      have := (E l).hδ_push_punc j ((D.Q.diskReparam l).symm u) (by rw [(D.Q.diskReparam l).apply_symm_apply]; exact hlt.le)
      linarith
    let pH : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu_open.le⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩)
    have hpK : S1.baseMap (euc2ProdToEuc4 (u, v)) ∈ K_box :=
      ⟨handleToEuc4 pH, ⟨pH, ⟨hu_pd, hlo⟩, rfl⟩, rfl⟩
    have hnot_bW : S1.baseMap (euc2ProdToEuc4 (u, v)) ∉ range (OG.b_W l).map := by
      rintro ⟨q, hq⟩
      rw [← S1.agrees_b q] at hq
      have hEq4 := S1.injOn_base ⟨q.1, fun j => by
        have h1 := norm_sub_norm_le q.1.1.1 (punctureCenter S1.toThickened.genus j)
        have h2 := punctureCenter_norm_add_radius_lt_quarter S1.genus_pos j
        rw [mem_sphere_zero_iff_norm.mp q.2] at h1; linarith, rfl⟩ ⟨pH, hu_pd, rfl⟩ hq
      have huq : q.1.1.1 = u := by simpa [handleToEuc4, pH] using congrArg (fun z => (euc4ToEuc2Prod z).1) hEq4
      rw [← huq] at hu_open; linarith [mem_sphere_zero_iff_norm.mp q.2]
    have hSt1_mem : S1.baseMap (euc2ProdToEuc4 (u, v)) ∈ S1.toThickened.thickening :=
      S1.thickening_eq ▸ Or.inl ⟨handleToEuc4 pH, ⟨pH, hu_pd, rfl⟩, rfl⟩
    have hSt1_G5 : S1.baseMap (euc2ProdToEuc4 (u, v)) ∈ (H5.G5 l).stage.toThickened.thickening := by
      rw [H5.stage1_eq l]; exact hSt1_mem
    have hUl : S1.baseMap (euc2ProdToEuc4 (u, v)) ∈ H5.U l :=
      H5.carrier_sdiff_sub l ⟨Or.inl (Or.inl (Or.inl hSt1_G5)), hnot_bW⟩
    have hN₀l : S1.baseMap (euc2ProdToEuc4 (u, v)) ∈ interior (D.N₀ l) :=
      D.hGW_int l ⟨Or.inl (Or.inl hSt1_mem), hnot_bW⟩
    refine ⟨⟨hUl, hN₀l⟩, ?_⟩
    rintro (hO | hFor)
    · exact disjoint_left.mp hClObdy_disj hO hpK
    · obtain ⟨⟨m, hml⟩, hm⟩ := mem_iUnion.mp hFor
      rcases hm with hΦm | hcolm
      · exact disjoint_left.mp (H5.U_pw hml.symm) hUl ((E m).T6.image_sub (image_mono (E m).T6.base_sub hΦm))
      · exact disjoint_left.mp (D.hBody_pw hml.symm) (Or.inl (Or.inl hSt1_mem))
          (Or.inl (Or.inl ((E m).T6.collar_sub_stage1 hcolm)))
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨Φ, hΦ_id, hΦ_disj⟩ := p1bStep2_localized_radialCollarPush D.Q l (E l).hδ_push_pos (E l).hδ_push_lt
    (E l).hδ_push_punc (isCompact_range C_th.disc.framing.continuous)
    (C_th.disc.disjoint_K.mono_right (p1bStep2_bW_sub_obstacleWExt l)) hΩ_open hBox_sub_Ω
  have hΦ_O (x : M) (hx : x ∈ O_bdy) : Φ x = x := hΦ_id x fun h => h.2 (Or.inl (subset_closure hx))
  have hΦ_fix (p : attachingRegion) : Φ (b'.map p) = b'.map p := hΦ_O _ (hb'_O (mem_range_self p))
  have hΦ_obs : Disjoint (Φ '' range C_th.disc.framing) OG.obstacleWExt := by
    rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hobs
    have hno : Φ x ∉ Ω_push := fun h => H5.U_sub_ext l h.1.1 hobs
    have hx_eq : Φ x = x := Φ.injective (hΦ_id (Φ x) hno)
    exact disjoint_left.mp C_th.disc.disjoint_K hx (hx_eq ▸ hobs)
  let C' := C_th.mapDiffeoRel Φ hΦ_obs hΦ_fix
  have hInv := l4Disk_mapDiffeoRel_preserves_invariants_of_openId P.orient C_th Φ hΦ_obs hΦ_fix
    hObdy_o hb'_O hΦ_O hth_dp hth_tr hth_nt
  have hRange_eq : range C'.disc.framing = Φ '' range C_th.disc.framing := by
    ext y; constructor
    · rintro ⟨p, rfl⟩; exact ⟨C_th.disc.framing p, ⟨p, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, rfl⟩
  refine ⟨b', C', Φ, d₁, R₁, hd₁_gt, hd₁_lt1, hR₁_gt1, hR₁_ltR₀,
    fun x hx => hΦ_id x (fun h => hx h.1),
    fun m hml x hx => hΦ_id x (fun h => h.2 (Or.inr (mem_iUnion.mpr ⟨⟨m, hml⟩, hx⟩))),
    hRange_eq.le.trans (image_mono hCth_sub), ?_,
    (hRange_eq.symm ▸ hΦ_disj).mono_right (E l).collar_L_sub_pushBox,
    C'.disc.disjoint_K, ?_, ?_, hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1.trans hth_sum⟩
  · rintro _ ⟨p, rfl⟩
    change Φ (C_th.disc.framing p) ∈ _
    by_cases hΩ : C_th.disc.framing p ∈ Ω_push
    · right
      by_contra hnot
      have h1 : Φ (Φ (C_th.disc.framing p)) = Φ (C_th.disc.framing p) := hΦ_id _ (fun h => hnot h.1)
      have h2 := Φ.injective h1
      exact hnot (h2.symm ▸ hΩ.1)
    · left; rw [hΦ_id _ hΩ]; exact hCth_sub ⟨p, rfl⟩
  · intro u hu1 hu2
    change Φ (C_th.disc.extMap (euc2ProdToEuc4 (u, 0))) = _
    rw [hΦ_O _ (hCol_in_O u hu1 hu2), hCth_0 u, hCol_match u (hd₁_gt.trans hu1) (hu2.trans hR₁_ltR₀)]
  · intro u hu1 hu2
    have hV_o : IsOpen {w : Euc4 | C_th.disc.extMap w ∈ O_bdy} := hObdy_o.preimage C_th.disc.contMDiff_extMap.continuous
    have hev : C'.disc.extMap =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))] C_th.disc.extMap :=
      Filter.eventually_of_mem (hV_o.mem_nhds (hCol_in_O u hu1 hu2)) fun w hw => hΦ_O _ hw
    have hev2 : chartAt Euc4 (C'.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C'.disc.extMap =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))]
        chartAt Euc4 (C_th.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C_th.disc.extMap := by
      rw [hev.eq_of_nhds]; exact hev.fun_comp _
    rw [hev2.fderiv_eq]
    exact hCth_reg u (hCol_reg u (hd₁_gt.trans hu1) (hu2.trans hR₁_ltR₀))

end CollarPushAndDualHit

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_bW_sub_obstacleWExt
#print axioms Poincare4DModern.Core.p1bStep2_stage1_dual_unique_hit
#print axioms Poincare4DModern.Core.p1bStep2_shifted_dual_unique_hit
#print axioms Poincare4DModern.Core.p1bStep2_thin_smoothCap
#print axioms Poincare4DModern.Core.p1bStep2_terminalBoundary_disj_pushBox
#print axioms Poincare4DModern.Core.p1bStep2_clear_collar_preserving_cap
