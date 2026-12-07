import Poincare4DModern.Core.OAI_SwarmSep_AltCrossBridge_ExteriorDual4D
import Poincare4DModern.Core.OAI_SwarmSep_CrossShell_ExteriorTube4D

/-!
# AltCrossBridge (Part 2B) — Embedded Exterior-Dual Splitting & Dual-Preserving Root-Crossing Elimination
(`OAI_SwarmSep_AltCrossBridge_SplitDual4D`)

Connects Part 2 (`altCross_exists_exteriorDualSphereFamily_4d`) directly into AGY #24 v2's
`swarm_crossShell_exterior_eliminate_crossing_balanced_radius_ST`:

1. **`altCross_embeddedCap_balance`**:
   Any embedded `SmoothCap4D b` has `discSelfInterSignSum orient D.disc = 0`.
2. **`altCross_exists_dualAvoiding_rootBaseGuideDisc`**:
   For any two distinct strict base points `p, q ∈ strictRootPuncturedBase` outside the dual patch
   disc `closedBall (Q.hitBase k) (Q.patchRadius k)` and any finite set `Z ⊆ Euc2` avoiding `p, q`,
   constructs a smooth embedded regular framed guide disc `F` on `(G_W k).stage1.baseMap` whose
   **entire 4D framing `range F.framing` is disjoint from ALL `range (Q.dual l).framing`
   (including `l = k`!)**, all Stage-2 bodies of `G_W k`, and `range (OG.b_W k).map`!
3. **`altCross_split_exteriorDual_into_caps_4d`**:
   Splits any embedded regular exterior parallel dual sphere `g_ext` hitting
   `(G_W k).stage1.toThickened.coreSurface` uniquely & transversely at `(s_hit, p_hit)` into an
   embedded meridional cap `D_merid`, an embedded balanced contraction cap `D_contr`
   (`discSelfInterSignSum = 0`, completely disjoint from `stage1.coreSurface`), and an open seam
   room `V_seam` avoiding `stage1.coreSurface` and `OG.obstacleW`.
4. **`altCross_eliminate_single_rootCrossing_via_exteriorDual_ST`**:
   Eliminates a single simple transverse strict-base crossing `(y_D, p_cross)` of any smooth
   self-transverse finite triple-free cap `D` with `(G_W k).stage1.toThickened.coreSurface` via an
   exterior parallel dual sphere `g_ext` + dual-avoiding guide disc `F`, strictly preserving
   `discSelfInterSignSum = 0`, outer collars, room confinement, AND **full `cap_dual` clearance
   for ALL `l : OG.κ` (including `l = k`!)**.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Topology Manifold ContDiff BigOperators

/-! ## Part 1 — Embedded Cap Algebraic Balance & `v3LatitudePlus` Local Diffeomorphism -/

/-- Any embedded `SmoothCap4D b` automatically has `discSelfInterSignSum orient D.disc = 0`. -/
theorem altCross_embeddedCap_balance
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K' : Set M} {b : FramedDiskBoundary M K'}
    (D : SmoothCap4D b) (hInj : Function.Injective D.disc.core) :
    discSelfInterSignSum orient D.disc = 0 := by
  have hEmpty : orderedDPSet4D (discCoreMap4D D.disc) = ∅ := by
    ext ⟨u, v⟩
    simp only [orderedDPSet4D, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨hu, hv, hne, hEq⟩
    have hcore : D.disc.core ⟨u, hu⟩ = D.disc.core ⟨v, hv⟩ := by
      rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq
    exact hne (congrArg Subtype.val (hInj hcore))
  unfold discSelfInterSignSum selfInterSignSum4D
  rw [show (fun u : Euc2 => D.disc.extMap (euc2ProdToEuc4 (u, 0))) = discCoreMap4D D.disc from rfl]
  have hfin : (orderedDPSet4D (discCoreMap4D D.disc)).Finite := hEmpty ▸ finite_empty
  rw [dite_eq_left hfin]
  have hfset : hfin.toFinset = ∅ := by ext p; simp [hEmpty]
  rw [hfset, Finset.sum_empty]
  norm_num

private lemma altCross_v3LatitudePlus_injective (s₀ : SphereS2) :
    Function.Injective (v3LatitudePlus s₀) := fun u v hEq => by
  have h1 := congrArg (fun x : SphereS2 => sphereReflectTo s₀ x.1) hEq
  change sphereReflectTo s₀ (sphereReflectTo s₀ (sphereS2HemispherePlus u)) =
    sphereReflectTo s₀ (sphereReflectTo s₀ (sphereS2HemispherePlus v)) at h1
  rw [sphereReflectTo_involutive, sphereReflectTo_involutive] at h1
  have hstU : 0 < stereoDenom u := by unfold stereoDenom; positivity
  have hstV : 0 < stereoDenom v := by unfold stereoDenom; positivity
  have h1z : ∀ w : Euc2, 1 + sphereS2HemispherePlus w 2 = 2 / stereoDenom w := fun w => by
    change 1 + (1 - w 0 ^ 2 - w 1 ^ 2) / (1 + w 0 ^ 2 + w 1 ^ 2) = 2 / (1 + w 0 ^ 2 + w 1 ^ 2)
    have hst : 1 + w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by positivity
    field_simp [hst]; ring
  have h2eq : 1 + sphereS2HemispherePlus u 2 = 1 + sphereS2HemispherePlus v 2 := by rw [h1]
  rw [h1z u, h1z v] at h2eq
  have hst_eq : stereoDenom u = stereoDenom v := by linarith [(div_eq_div_iff hstU.ne' hstV.ne').mp h2eq]
  ext i; fin_cases i
  · change u 0 = v 0
    have h0 := congrArg (fun x : Euc3 => x 0) h1
    change 2 * u 0 / stereoDenom u = 2 * v 0 / stereoDenom v at h0
    rw [hst_eq] at h0; linarith [(div_left_inj' hstV.ne').mp h0]
  · change u 1 = v 1
    have h0 := congrArg (fun x : Euc3 => x 1) h1
    change 2 * u 1 / stereoDenom u = 2 * v 1 / stereoDenom v at h0
    rw [hst_eq] at h0; linarith [(div_left_inj' hstV.ne').mp h0]

/-- Shared local diffeomorphism chart transition for `u ↦ sphereReflectTo s_hit (sphereS2HemispherePlus u)`
at any `u₀ : Euc2` into the stereographic chart `sphereLocalParam4D q` at `q := v3LatitudePlus s_hit u₀`. -/
private lemma altCross_v3LatitudePlus_local_diffeo (s_hit : SphereS2) (u₀ : Euc2) :
    let q : SphereS2 := v3LatitudePlus s_hit u₀
    let h : Euc2 → Euc2 := fun u =>
      altCross_sphereLocalCoordMap q (sphereReflectTo s_hit (sphereS2HemispherePlus u))
    h u₀ = sphereLocalCoord4D q ∧
    ContDiffAt ℝ ∞ h u₀ ∧
    Function.Bijective (fderiv ℝ h u₀) ∧
    (∀ᶠ u in 𝓝 u₀, sphereLocalParam4D q (h u) = sphereReflectTo s_hit (sphereS2HemispherePlus u)) := by
  let q : SphereS2 := v3LatitudePlus s_hit u₀
  let ψ : Euc2 → Euc3 := fun u => sphereReflectTo s_hit (sphereS2HemispherePlus u)
  let h : Euc2 → Euc2 := fun u => altCross_sphereLocalCoordMap q (ψ u)
  let h_inv : Euc2 → Euc2 := fun u =>
    let y := sphereReflectTo s_hit (sphereLocalParam4D q u)
    WithLp.toLp 2 ![y 0 / (1 + y 2), y 1 / (1 + y 2)]
  have hψ_cd : ContDiff ℝ ∞ ψ := (contDiff_sphereReflectTo s_hit).comp contDiff_sphereS2HemispherePlus
  have hh_at : h u₀ = sphereLocalCoord4D q := rfl
  have hh_cd : ContDiffAt ℝ ∞ h u₀ :=
    (altCross_sphereLocalCoordMap_contDiffAt q (by change dist q.1 q.1 < 1 / 2; simp)).comp u₀ hψ_cd.contDiffAt
  have hinv_cd : ContDiffAt ℝ ∞ h_inv (sphereLocalCoord4D q) := by
    have hy_at : sphereReflectTo s_hit (sphereLocalParam4D q (sphereLocalCoord4D q)) = sphereS2HemispherePlus u₀ := by
      rw [altCross_sphereLocalParam_atCoord q]; exact sphereReflectTo_involutive s_hit _
    have hden_pos : 0 < 1 + (sphereS2HemispherePlus u₀) 2 := by
      change 0 < 1 + (1 - u₀ 0 ^ 2 - u₀ 1 ^ 2) / (1 + u₀ 0 ^ 2 + u₀ 1 ^ 2)
      have hd : 0 < 1 + u₀ 0 ^ 2 + u₀ 1 ^ 2 := by positivity
      have heq : 1 + (1 - u₀ 0 ^ 2 - u₀ 1 ^ 2) / (1 + u₀ 0 ^ 2 + u₀ 1 ^ 2) =
          2 / (1 + u₀ 0 ^ 2 + u₀ 1 ^ 2) := by field_simp [hd.ne']; ring
      rw [heq]; exact div_pos zero_lt_two hd
    have hmap_cd : ContDiff ℝ ∞ (fun u => sphereReflectTo s_hit (sphereLocalParam4D q u)) :=
      (contDiff_sphereReflectTo s_hit).comp (altCross_sphereLocalParam_cd q)
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.comp _ hmap_cd.contDiffAt).div
        (contDiffAt_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp _ hmap_cd.contDiffAt))
        (by rw [hy_at]; exact hden_pos.ne')
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.comp _ hmap_cd.contDiffAt).div
        (contDiffAt_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp _ hmap_cd.contDiffAt))
        (by rw [hy_at]; exact hden_pos.ne')
  have hparam_ev : ∀ᶠ u in 𝓝 u₀, sphereLocalParam4D q (h u) = ψ u := by
    have hopen : {y : Euc3 | dist y q.1 < 1 / 2} ∈ 𝓝 (ψ u₀) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num))
    filter_upwards [hψ_cd.continuous.continuousAt.preimage_mem_nhds hopen] with u hu
    exact altCross_sphereLocalParam_coord_rightInv q
      (sphereReflectTo_mem_sphere s_hit (sphereS2HemispherePlus_mem_sphere u)) hu
  have hh_left : h_inv ∘ h =ᶠ[𝓝 u₀] id := by
    filter_upwards [hparam_ev] with u hu
    change WithLp.toLp 2 ![sphereReflectTo s_hit (sphereLocalParam4D q (h u)) 0 /
        (1 + sphereReflectTo s_hit (sphereLocalParam4D q (h u)) 2),
      sphereReflectTo s_hit (sphereLocalParam4D q (h u)) 1 /
        (1 + sphereReflectTo s_hit (sphereLocalParam4D q (h u)) 2)] = u
    rw [hu]; dsimp only [ψ]; rw [sphereReflectTo_involutive]
    have hd : 0 < 1 + u 0 ^ 2 + u 1 ^ 2 := by positivity
    ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom] <;> (field_simp [hd.ne']; ring)
  have hh_bij : Function.Bijective (fderiv ℝ h u₀) := by
    have hcomp := (((hh_at ▸ hinv_cd).differentiableAt (by simp)).hasFDerivAt.comp u₀
      (hh_cd.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hh_left.symm
    have he := hcomp.unique (hasFDerivAt_id u₀)
    have hinj : Function.Injective (fderiv ℝ h u₀) := fun a b hab => by
      have ha := DFunLike.congr_fun he a; have hb := DFunLike.congr_fun he b
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, ← hb, hab]
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact ⟨hh_at, hh_cd, hh_bij, hparam_ev⟩

section SplitDualSection

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-! ## Part 2 — Dual-Avoiding Root-Base Guide Disc (`altCross_exists_dualAvoiding_rootBaseGuideDisc`) -/

private lemma altCross_roundBall_disc (c : Euc2) {ρ : ℝ} (hρ : 0 < ρ) :
    (EmbeddedDisc2D.ofRoundBall c hρ).disc = Metric.closedBall c ρ := by
  ext x; constructor
  · rintro ⟨u, hu, rfl⟩
    change c + ρ • u ∈ Metric.closedBall c ρ
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.mp hu)
  · intro hx
    have hx' : ‖x - c‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    refine ⟨ρ⁻¹ • (x - c), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, inv_mul_eq_div, div_le_one hρ]
      exact hx'
    · change c + ρ • (ρ⁻¹ • (x - c)) = x
      rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, add_sub_cancel]

/-- **Dual-Avoiding Framed Root-Base Guide Disc**:
Given any two distinct points `p, q ∈ strictRootPuncturedBase` outside the dual-patch disc
`closedBall (Q.hitBase k) (Q.patchRadius k)` and any finite set `Z ⊆ Euc2` avoiding `p` and `q`,
constructs a smooth planar diffeomorphism `ψ : SmoothEucDiffeo 2`, interior points `a, b ∈ OpenD2`
with `ψ a = p`, `ψ b = q`, and an embedded regular framed guide disc `F : CInfFramedDisc bF` on
`(G_W k).stage1.baseMap` whose **entire 4D framing `range F.framing` is disjoint from ALL
`range (Q.dual l).framing` (including `l = k`!)**, all Stage-2 bodies of `G_W k`, and
`range (OG.b_W k).map`! -/
theorem altCross_exists_dualAvoiding_rootBaseGuideDisc
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ)
    {p q : Euc2}
    (hp : p ∈ strictRootPuncturedBase (G_W k).stage1.toThickened.genus)
    (hq : q ∈ strictRootPuncturedBase (G_W k).stage1.toThickened.genus)
    (hpq : p ≠ q)
    (hp_patch : p ∉ Metric.closedBall (Q.hitBase k) (Q.patchRadius k))
    (hq_patch : q ∉ Metric.closedBall (Q.hitBase k) (Q.patchRadius k))
    {Z : Set Euc2} (hZ : Z.Finite) (hpZ : p ∉ Z) (hqZ : q ∉ Z) :
    ∃ (ψ : SmoothEucDiffeo 2) (a b : Euc2)
      (bF : FramedDiskBoundary M OG.obstacleW) (F : CInfFramedDisc bF),
      a ∈ OpenD2 ∧ b ∈ OpenD2 ∧ a ≠ b ∧ ψ.toEquiv a = p ∧ ψ.toEquiv b = q ∧
      (∀ u : Euc2, ‖u‖ ≤ 1 →
        ψ.toEquiv u ∈ strictRootPuncturedBase (G_W k).stage1.toThickened.genus ∧
        ψ.toEquiv u ∉ Z ∧
        ψ.toEquiv u ∉ Metric.closedBall (Q.hitBase k) (Q.patchRadius k)) ∧
      (∀ x : StandardHandle, F.extMap (handleToEuc4 x) =
        (G_W k).stage1.baseMap (euc2ProdToEuc4 (ψ.toEquiv x.1.1, (1 / 2 : ℝ) • x.2.1))) ∧
      Function.Injective F.framing ∧
      (∀ x : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 x)) ∘ F.extMap) (handleToEuc4 x))) ∧
      range F.framing ⊆ (G_W k).stage1.toThickened.intSet ∧
      Disjoint (range F.framing) (range (OG.b_W k).map) ∧
      (∀ l : OG.κ, Disjoint (range F.framing) (range (Q.dual l).framing)) ∧
      (∀ j, Disjoint (range F.framing) ((G_W k).stage2A j).toThickened.thickening) ∧
      (∀ j, Disjoint (range F.framing) ((G_W k).stage2B j).toThickened.thickening) := by
  let S := (G_W k).stage1
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  let D_patch : EmbeddedDisc2D := EmbeddedDisc2D.ofRoundBall (Q.hitBase k) (Q.patchRadius_pos k)
  let D : Fin (g + 1) → EmbeddedDisc2D :=
    Fin.lastCases D_patch (fun j : Fin g => EmbeddedDisc2D.ofRoundBall (punctureCenter g j) (punctureRadius_pos hg))
  have hd_last : (D (Fin.last g)).disc = Metric.closedBall (Q.hitBase k) (Q.patchRadius k) := by
    simp only [D, Fin.lastCases_last, D_patch]; exact altCross_roundBall_disc _ _
  have hd_cast (j : Fin g) : (D j.castSucc).disc = Metric.closedBall (punctureCenter g j) (punctureRadius g) := by
    simp only [D, Fin.lastCases_castSucc]; exact altCross_roundBall_disc _ _
  let Z' : Set Euc2 := Z ∩ strictRootPuncturedBase g ∩ (Metric.closedBall (Q.hitBase k) (Q.patchRadius k))ᶜ
  have hZ' : Z'.Finite := hZ.subset (inter_subset_left.trans inter_subset_left)
  have hDsub : ∀ i : Fin (g + 1), (D i).disc ⊆ OpenD2 := fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro x hx; rw [hd_last, Metric.mem_closedBall, dist_eq_norm] at hx
      rw [OpenD2, mem_ball_zero_iff]
      have htri := norm_add_le (x - Q.hitBase k) (Q.hitBase k)
      rw [sub_add_cancel] at htri; linarith [Q.hit_room k]
    · intro x hx; rw [hd_cast, Metric.mem_closedBall, dist_eq_norm] at hx
      exact mem_ball_zero_iff.mpr (lt_trans (punctureBall_norm_lt_quarter hg j hx) (by norm_num))
  have hDpw : Pairwise (fun i₁ i₂ : Fin (g + 1) => Disjoint (D i₁).disc (D i₂).disc) := by
    intro i₁ i₂
    refine Fin.lastCases ?_ (fun j₁ => ?_) i₁
    · refine Fin.lastCases (fun h => absurd rfl h) (fun j₂ _ => ?_) i₂
      dsimp only; rw [Set.disjoint_left, hd_last, hd_cast]
      intro x hx1 hx2
      rw [Metric.mem_closedBall, dist_eq_norm] at hx1 hx2
      have htri := norm_add_le (Q.hitBase k - x) (x - punctureCenter g j₂)
      rw [show Q.hitBase k - x + (x - punctureCenter g j₂) = Q.hitBase k - punctureCenter g j₂ by abel,
        norm_sub_rev (Q.hitBase k) x] at htri
      linarith [Q.hit_avoids_punctures k j₂]
    · refine Fin.lastCases (fun _ => ?_) (fun j₂ hij => ?_) i₂
      · dsimp only; rw [Set.disjoint_left, hd_cast, hd_last]
        intro x hx1 hx2
        rw [Metric.mem_closedBall, dist_eq_norm] at hx1 hx2
        have htri := norm_add_le (Q.hitBase k - x) (x - punctureCenter g j₁)
        rw [show Q.hitBase k - x + (x - punctureCenter g j₁) = Q.hitBase k - punctureCenter g j₁ by abel,
          norm_sub_rev (Q.hitBase k) x] at htri
        linarith [Q.hit_avoids_punctures k j₁]
      · have hne' : j₁ ≠ j₂ := fun h => hij (congrArg Fin.castSucc h)
        dsimp only; rw [Set.disjoint_left, hd_cast, hd_cast]
        intro x hx1 hx2
        rw [Metric.mem_closedBall, dist_eq_norm] at hx1 hx2
        have htri := norm_add_le (punctureCenter g j₁ - x) (x - punctureCenter g j₂)
        rw [show punctureCenter g j₁ - x + (x - punctureCenter g j₂) =
            punctureCenter g j₁ - punctureCenter g j₂ by abel,
          norm_sub_rev (punctureCenter g j₁) x] at htri
        linarith [punctureCenter_sep hg hne', punctureRadius_pos hg]
  have hDab : ∀ i : Fin (g + 1), p ∉ (D i).disc ∧ q ∉ (D i).disc := fun i =>
    Fin.lastCases (by rw [hd_last]; exact ⟨hp_patch, hq_patch⟩)
      (fun j => by rw [hd_cast]; simp only [Metric.mem_closedBall, dist_eq_norm]
                   exact ⟨not_le_of_gt (hp.2 j), not_le_of_gt (hq.2 j)⟩) i
  have hDZ : ∀ i : Fin (g + 1), Disjoint (D i).disc Z' := fun i =>
    Fin.lastCases (by rw [Set.disjoint_left, hd_last]; intro x hx hx'; exact hx'.2 hx)
      (fun j => by rw [Set.disjoint_left, hd_cast]; intro x hx hx'
                   exact (not_le_of_gt (hx'.1.2.2 j)) (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx)) i
  obtain ⟨Ψ, y, δ, hδ, hΨ, hΨinv, _, hea, heb, hstrip⟩ :=
    exists_arc_avoiding_disjoint_closedDiscs_openD2 p q hpq
      (mem_ball_zero_iff.mpr hp.1) (mem_ball_zero_iff.mpr hq.1)
      hZ' (fun h => hpZ h.1.1) (fun h => hqZ h.1.1) D hDsub hDpw hDab hDZ
  let s : ℝ := 1 / 4 + δ / 2
  let t : ℝ := δ / 2
  have hs : 0 < s := by dsimp [s]; linarith
  have ht : 0 < t := half_pos hδ
  let L : SmoothEucDiffeo 2 :=
    { toEquiv :=
        { toFun := fun u => WithLp.toLp 2 ![s * u 0, y + t * u 1]
          invFun := fun u => WithLp.toLp 2 ![u 0 / s, (u 1 - y) / t]
          left_inv := fun u => by
            ext i; fin_cases i
            · change (s * u 0) / s = u 0; exact mul_div_cancel_left₀ _ hs.ne'
            · change (y + t * u 1 - y) / t = u 1
              rw [show y + t * u 1 - y = t * u 1 by ring, mul_div_cancel_left₀ _ ht.ne']
          right_inv := fun u => by
            ext i; fin_cases i
            · change s * (u 0 / s) = u 0; exact mul_div_cancel₀ _ hs.ne'
            · change y + t * ((u 1 - y) / t) = u 1; rw [mul_div_cancel₀ _ ht.ne']; ring }
      contDiff_toFun := by
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
        fin_cases i
        · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        · exact contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
      contDiff_invFun := by
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.div_const s
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).div_const t }
  let ψ : SmoothEucDiffeo 2 := L.trans ⟨Ψ.toEquiv, hΨ, hΨinv⟩
  let a : Euc2 := (-(1 / 4 : ℝ) / s) • torusBaseE0
  let b : Euc2 := ((1 / 4 : ℝ) / s) • torusBaseE0
  have ha : a ∈ OpenD2 := by
    apply mem_ball_zero_iff.mpr
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg hs.le, altCross_norm_baseE0, mul_one]
    norm_num; exact (div_lt_one hs).mpr (by dsimp [s]; linarith)
  have hb : b ∈ OpenD2 := by
    apply mem_ball_zero_iff.mpr
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg hs.le, altCross_norm_baseE0, mul_one]
    norm_num; exact (div_lt_one hs).mpr (by dsimp [s]; linarith)
  have hap : ψ.toEquiv a = p := by
    have haL : L.toEquiv a = WithLp.toLp 2 ![-(1 / 4 : ℝ), y] := by
      ext i; fin_cases i
      · change s * ((-(1 / 4 : ℝ) / s) * torusBaseE0 0) = -(1 / 4 : ℝ)
        simp [torusBaseE0, mul_div_cancel₀ _ hs.ne']
      · change y + t * ((-(1 / 4 : ℝ) / s) * torusBaseE0 1) = y; simp [torusBaseE0]
    change Ψ (L.toEquiv a) = p; rw [haL, hea]
  have hbq : ψ.toEquiv b = q := by
    have hbL : L.toEquiv b = WithLp.toLp 2 ![(1 / 4 : ℝ), y] := by
      ext i; fin_cases i
      · change s * (((1 / 4 : ℝ) / s) * torusBaseE0 0) = (1 / 4 : ℝ)
        simp [torusBaseE0, mul_div_cancel₀ _ hs.ne']
      · change y + t * (((1 / 4 : ℝ) / s) * torusBaseE0 1) = y; simp [torusBaseE0]
    change Ψ (L.toEquiv b) = q; rw [hbL, heb]
  have hψ_prop : ∀ u : Euc2, ‖u‖ ≤ 1 →
      ψ.toEquiv u ∈ strictRootPuncturedBase g ∧ ψ.toEquiv u ∉ Z ∧
      ψ.toEquiv u ∉ Metric.closedBall (Q.hitBase k) (Q.patchRadius k) := fun u hu => by
    have hcoord (i : Fin 2) : |u i| ≤ 1 :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i : |u i| ≤ ‖u‖).trans hu
    have hx : |L.toEquiv u 0| ≤ 1 / 4 + δ := by
      change |s * u 0| ≤ 1 / 4 + δ; rw [abs_mul, abs_of_pos hs]
      exact (mul_le_of_le_one_right hs.le (hcoord 0)).trans (by dsimp [s]; linarith)
    have hy : |L.toEquiv u 1 - y| ≤ δ := by
      change |y + t * u 1 - y| ≤ δ
      rw [show y + t * u 1 - y = t * u 1 by ring, abs_mul, abs_of_pos ht]
      exact (mul_le_of_le_one_right ht.le (hcoord 1)).trans (by dsimp [t]; linarith)
    obtain ⟨hopen, havoid, hhole⟩ := hstrip (L.toEquiv u) hx hy
    have hstrict : ψ.toEquiv u ∈ strictRootPuncturedBase g := by
      refine ⟨mem_ball_zero_iff.mp hopen, fun j => ?_⟩
      have h := hhole j.castSucc; rw [hd_cast, Metric.mem_closedBall, dist_eq_norm] at h
      exact lt_of_not_ge h
    have hnot_patch : ψ.toEquiv u ∉ Metric.closedBall (Q.hitBase k) (Q.patchRadius k) := by
      have h := hhole (Fin.last g); rwa [hd_last] at h
    exact ⟨hstrict, fun hz => havoid ⟨⟨hz, hstrict⟩, hnot_patch⟩, hnot_patch⟩
  obtain ⟨bF, F, hF_eq, hF_inj, hF_bij, hF_int, hF_s2A, hF_s2B⟩ :=
    (G_W k).exists_framedGuideDisc_of_diffeo ψ (fun u hu => (hψ_prop u hu).1)
  have hF_disj_bdy : Disjoint (range F.framing) (range (OG.b_W k).map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨q_b, hEq⟩
    rw [← F.extMap_eq x, hF_eq x, ← S.agrees_b q_b] at hEq
    have hst := (hψ_prop x.1.1 (norm_le_one_of_closedD2 x.1)).1
    let shX : StandardHandle := (⟨ψ.toEquiv x.1.1, mem_closedBall_zero_iff.mpr hst.1.le⟩,
      ⟨(1 / 2 : ℝ) • x.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact (mul_le_of_le_one_right (by norm_num) (norm_le_one_of_closedD2 x.2)).trans (by norm_num))⟩)
    have hshX : shX ∈ puncturedDiscBase g hg := fun j => (hst.2 j).le
    have hqb_pdb : q_b.1 ∈ puncturedDiscBase g hg := fun j => by
      have hlt : ‖punctureCenter g j‖ < 1 / 4 :=
        punctureBall_norm_lt_quarter hg j (by rw [sub_self, norm_zero]; exact (punctureRadius_pos hg).le)
      have hnorm1 : ‖(q_b.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q_b.2
      have htri := norm_add_le (q_b.1.1.1 - punctureCenter g j) (punctureCenter g j)
      rw [sub_add_cancel] at htri
      have hrad : punctureRadius g < 1 / 2 := by
        have hpr := punctureRadius_pos hg
        have hc : ‖punctureCenter g j + punctureRadius g • torusBaseE0‖ < 1 / 4 :=
          punctureBall_norm_lt_quarter hg j (by
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hpr, altCross_norm_baseE0, mul_one])
        have htri2 := norm_add_le (punctureCenter g j + punctureRadius g • torusBaseE0) (-punctureCenter g j)
        rw [add_neg_cancel_comm, norm_smul, Real.norm_eq_abs, abs_of_pos hpr, altCross_norm_baseE0, mul_one, norm_neg] at htri2
        linarith
      linarith
    have heq_sh := isEmbedding_handleToEuc4.injective
      (S.injOn_base ⟨q_b.1, hqb_pdb, rfl⟩ ⟨shX, hshX, rfl⟩ hEq)
    have h1 : (q_b.1.1 : Euc2) = ψ.toEquiv x.1.1 := congrArg (fun p : StandardHandle => (p.1 : Euc2)) heq_sh
    have hnorm1 : ‖(q_b.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q_b.2
    rw [h1] at hnorm1; exact hst.1.ne hnorm1
  have hF_disj_dual : ∀ l : OG.κ, Disjoint (range F.framing) (range (Q.dual l).framing) := fun l => by
    by_cases hlk : l = k
    · subst l; rw [Set.disjoint_left]
      rintro _ ⟨x, rfl⟩ ⟨⟨s_d, v_d⟩, hEq⟩
      by_cases hsp : s_d ∈ range (Q.patch k)
      · obtain ⟨u_d, rfl⟩ := hsp
        rw [Q.product_patch k u_d v_d, ← F.extMap_eq x, hF_eq x] at hEq
        have hst := (hψ_prop x.1.1 (norm_le_one_of_closedD2 x.1)).1
        have hnot := (hψ_prop x.1.1 (norm_le_one_of_closedD2 x.1)).2.2
        have hpv := Q.patchBase_strict k v_d
        let shX : StandardHandle := (⟨ψ.toEquiv x.1.1, mem_closedBall_zero_iff.mpr hst.1.le⟩,
          ⟨(1 / 2 : ℝ) • x.2.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            exact (mul_le_of_le_one_right (by norm_num) (norm_le_one_of_closedD2 x.2)).trans (by norm_num))⟩)
        let shV : StandardHandle := (⟨Q.hitBase k + Q.patchRadius k • v_d.1, mem_closedBall_zero_iff.mpr hpv.1.le⟩, u_d)
        have heq_sh := isEmbedding_handleToEuc4.injective
          (S.injOn_base ⟨shV, fun j => (hpv.2 j).le, rfl⟩ ⟨shX, fun j => (hst.2 j).le, rfl⟩ hEq)
        have h1 : Q.hitBase k + Q.patchRadius k • v_d.1 = ψ.toEquiv x.1.1 :=
          congrArg (fun p : StandardHandle => (p.1 : Euc2)) heq_sh
        apply hnot; rw [← h1, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
          norm_smul, Real.norm_eq_abs, abs_of_pos (Q.patchRadius_pos k)]
        exact mul_le_of_le_one_right (Q.patchRadius_pos k).le (norm_le_one_of_closedD2 v_d)
      · have hmem_body : F.framing x ∈ (G_W k).toEmbeddedCappedGrope4D.bodyCarrier :=
          Or.inl (Or.inl (S.toThickened.intSet_subset (hF_int ⟨x, rfl⟩)))
        exact Set.disjoint_left.mp (Q.dual_outside_patch_clear k) ⟨(s_d, v_d), hsp, hEq⟩ hmem_body
    · exact ((Q.dual_foreign_body_clear l k hlk).symm).mono_left
        (hF_int.trans (S.toThickened.intSet_subset.trans fun _ hx => Or.inl (Or.inl hx)))
  exact ⟨ψ, a, b, bF, F, ha, hb, fun hab => hpq (hap.symm.trans ((congrArg ψ.toEquiv hab).trans hbq)),
    hap, hbq, hψ_prop, hF_eq, hF_inj, hF_bij, hF_int, hF_disj_bdy, hF_disj_dual, hF_s2A, hF_s2B⟩

/-! ## Part 3 — Embedded Balanced Hemisphere Splitting of an Exterior Dual Sphere -/

/-- **Embedded Exterior-Dual Hemisphere Splitting (`altCross_split_exteriorDual_into_caps_4d`)**:
Splits ANY embedded regular framed 2-sphere `g_ext : CInfFramedSphere M OG.obstacleWExt` meeting
`(G_W k).stage1.toThickened.coreSurface` uniquely & transversely at `(s_hit, p_hit)` (at equator
`R = 1`) into embedded `D_merid`, embedded balanced `D_contr` (`discSelfInterSignSum = 0`), and
open seam neighborhood `V_seam` avoiding `stage1.coreSurface` and `OG.obstacleW`. -/
theorem altCross_split_exteriorDual_into_caps_4d
    (g_ext : CInfFramedSphere M OG.obstacleWExt)
    (hInj : Function.Injective g_ext.framing)
    (hReg : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g_ext.framing (x, v)) ∘ sphereLocalFramedMap4D g_ext x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (k : OG.κ) (s_hit : SphereS2) (p_hit : Euc2)
    (hHit_eq : g_ext.core s_hit = (G_W k).stage1.baseMap (euc2ProdToEuc4 (p_hit, 0)))
    (hHit_uniq : ∀ s : SphereS2, g_ext.core s ∈ (G_W k).stage1.toThickened.coreSurface → s = s_hit)
    (hHit_sign : manifoldTransverseSign4D P.orient
      (fun u : Euc2 => (G_W k).stage1.baseMap (euc2ProdToEuc4 (u, 0)))
      (sphereLocalCoreMap4D g_ext s_hit) p_hit (sphereLocalCoord4D s_hit) ≠ 0)
    {U_room : Set M} (hU_open : IsOpen U_room)
    (hg_in_U : range g_ext.framing ⊆ U_room) :
    ∃ (b_merid : FramedDiskBoundary M OG.obstacleW)
      (D_merid D_contr : SmoothCap4D b_merid) (V_seam : Set M),
      Function.Injective D_merid.disc.framing ∧
      Function.Injective D_contr.disc.framing ∧
      range D_merid.disc.framing ⊆ range g_ext.framing ∧
      range D_contr.disc.framing ⊆ range g_ext.framing ∧
      Disjoint (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      discCoreMap4D D_merid.disc 0 = (G_W k).stage1.baseMap (euc2ProdToEuc4 (p_hit, 0)) ∧
      manifoldTransverseSign4D P.orient
        (fun u : Euc2 => (G_W k).stage1.baseMap (euc2ProdToEuc4 (u, 0)))
        (discCoreMap4D D_merid.disc) p_hit 0 ≠ 0 ∧
      (∀ w : ClosedD2, D_merid.disc.core w ∈ (G_W k).stage1.toThickened.coreSurface → (w : Euc2) = 0) ∧
      Disjoint (D_merid.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖})
        (G_W k).stage1.toThickened.coreSurface ∧
      Disjoint (range D_contr.disc.framing) (G_W k).stage1.toThickened.coreSurface ∧
      discSelfInterSignSum P.orient D_contr.disc = 0 ∧
      IsOpen V_seam ∧ range b_merid.map ⊆ V_seam ∧ V_seam ⊆ U_room ∧
      Disjoint V_seam OG.obstacleW ∧
      Disjoint V_seam (G_W k).stage1.toThickened.coreSurface := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let S := (G_W k).stage1
  have h1pos : (0 : ℝ) < 1 := zero_lt_one
  have hCore_cl : IsClosed S.toThickened.coreSurface := S.toThickened.isCompact_coreSurface.isClosed
  let K_S2_off : Set SphereS2 :=
    ((fun u : ClosedD2 => v3LatitudePlus s_hit u.1) '' {u : ClosedD2 | 2 / 3 ≤ ‖(u : Euc2)‖}) ∪
    range (puncturedSphereCap s_hit h1pos)
  have hrefl_self : sphereReflectTo s_hit s_hit.1 = northPoleS2.1 := by
    rw [← sphereReflectTo_northPole s_hit, sphereReflectTo_involutive]
  have hKoff_disj0 : ∀ s ∈ K_S2_off, g_ext.core s ∉ S.toThickened.coreSurface := by
    intro s hs hmem
    have hs_eq : s = s_hit := hHit_uniq s hmem
    rw [hs_eq] at hs
    rcases hs with ⟨u, hu_ge, hEq⟩ | ⟨u, hEq⟩
    · have h1 := congrArg (fun x : SphereS2 => sphereReflectTo s_hit x.1) hEq
      change sphereReflectTo s_hit (sphereReflectTo s_hit (sphereS2HemispherePlus u.1)) =
        sphereReflectTo s_hit s_hit.1 at h1
      rw [sphereReflectTo_involutive, hrefl_self] at h1
      have h2 := congrArg (fun x : Euc3 => x 2) h1
      simp only [northPoleS2, sphereS2HemispherePlus, stereoDenom, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ] at h2
      have hd : 0 < 1 + u.1 0 ^ 2 + u.1 1 ^ 2 := by positivity
      have h3 : 1 - u.1 0 ^ 2 - u.1 1 ^ 2 = 1 * (1 + u.1 0 ^ 2 + u.1 1 ^ 2) := (div_eq_iff hd.ne').mp h2
      have hnorm0 : ‖(u : Euc2)‖ = 0 := by have := euc2_norm_sq_expand u.1; nlinarith [norm_nonneg u.1]
      have hge : 2 / 3 ≤ ‖(u : Euc2)‖ := hu_ge
      linarith
    · have h1 := congrArg (fun x : SphereS2 => sphereReflectTo s_hit x.1) hEq
      change sphereReflectTo s_hit (sphereReflectTo s_hit (sphereS2HemisphereMinus ((1 : ℝ)⁻¹ • u.1))) =
        sphereReflectTo s_hit s_hit.1 at h1
      rw [sphereReflectTo_involutive, hrefl_self, inv_one, one_smul] at h1
      have h2 := congrArg (fun x : Euc3 => x 2) h1
      simp only [northPoleS2, sphereS2HemisphereMinus, stereoDenom, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ] at h2
      have hd : 0 < 1 + u.1 0 ^ 2 + u.1 1 ^ 2 := by positivity
      have h3 : u.1 0 ^ 2 + u.1 1 ^ 2 - 1 = 1 * (1 + u.1 0 ^ 2 + u.1 1 ^ 2) := (div_eq_iff hd.ne').mp h2
      linarith
  have hKoff_cpt : IsCompact K_S2_off := by
    have hcl1 : IsClosed {u : ClosedD2 | 2 / 3 ≤ ‖(u : Euc2)‖} :=
      isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)
    have hc1 := hcl1.isCompact.image ((v3LatitudePlus_continuous s_hit).comp continuous_subtype_val)
    have hc2 : IsCompact (range (puncturedSphereCap s_hit h1pos)) :=
      isCompact_range (by
        have hcont : Continuous (fun u : ClosedD2 =>
            sphereReflectTo s_hit (sphereS2HemisphereMinus ((1 : ℝ)⁻¹ • u.1))) :=
          (continuous_sphereReflectTo s_hit).comp
            (contDiff_sphereS2HemisphereMinus.continuous.comp
              ((continuous_const (y := (1 : ℝ)⁻¹)).smul continuous_subtype_val))
        exact hcont.subtype_mk _)
    exact hc1.union hc2
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ :=
    (hKoff_cpt.prod (isCompact_singleton (x := (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)))).exists_thickening_subset_open
      (hCore_cl.isOpen_compl.preimage g_ext.framing.continuous)
      (by rintro ⟨s, v⟩ ⟨hs, hv⟩
          change v ∈ ({⟨0, mem_closedBall_self zero_le_one⟩} : Set ClosedD2) at hv
          rw [mem_singleton_iff.mp hv]; exact hKoff_disj0 s hs)
  let ρ_n : ℝ := min (ρ₀ / 2) 1
  have hρ_n0 : 0 < ρ_n := lt_min (half_pos hρ₀_pos) zero_lt_one
  have hρ_n1 : ρ_n ≤ 1 := min_le_right _ _
  let vScale (v : ClosedD2) : ClosedD2 := ⟨ρ_n • v.1, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_n0]
    exact (mul_le_of_le_one_right hρ_n0.le (norm_le_one_of_closedD2 v)).trans hρ_n1)⟩
  have hρ_n_avoid : ∀ s ∈ K_S2_off, ∀ v : ClosedD2, g_ext.framing (s, vScale v) ∉ S.toThickened.coreSurface :=
    fun s hs v => by
      refine hρ₀_sub (a := (s, vScale v)) ?_
      rw [Metric.mem_thickening_iff]
      refine ⟨(s, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hs, mem_singleton _⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨by simp [hρ₀_pos], ?_⟩
      rw [Subtype.dist_eq, dist_zero_right]; dsimp only [vScale]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_n0]
      exact lt_of_le_of_lt (mul_le_of_le_one_right hρ_n0.le (norm_le_one_of_closedD2 v))
        (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ₀_pos))
  have hg_th_inj_fn : Function.Injective (fun p : SphereS2 × ClosedD2 => g_ext.extMap (p.1.1, 0 + ρ_n • p.2.1)) :=
    fun ⟨s₁, v₁⟩ ⟨s₂, v₂⟩ hEq => by
      dsimp only at hEq; rw [zero_add, zero_add] at hEq
      have hEq' : g_ext.framing (s₁, vScale v₁) = g_ext.framing (s₂, vScale v₂) := by
        rw [← g_ext.extMap_eq s₁ (vScale v₁), ← g_ext.extMap_eq s₂ (vScale v₂)]; exact hEq
      have hp := hInj hEq'
      exact Prod.ext (Prod.mk.inj hp).1
        (Subtype.ext (smul_right_injective Euc2 hρ_n0.ne' (congrArg Subtype.val (Prod.mk.inj hp).2)))
  let g_th : CInfFramedSphere M OG.obstacleW :=
    altCross_makeShiftedSphere g_ext 0 ρ_n
      (fun s v hK => by
        rw [zero_add] at hK
        have hEq := g_ext.extMap_eq s (vScale v)
        exact Set.disjoint_left.mp g_ext.disjoint_K ⟨(s, vScale v), rfl⟩ (Or.inl (hEq ▸ hK)))
      hg_th_inj_fn
  have hg_th_framing_eq : ∀ (s : SphereS2) (v : ClosedD2), g_th.framing (s, v) = g_ext.framing (s, vScale v) :=
    fun s v => by
      change g_ext.extMap (s.1, 0 + ρ_n • v.1) = _; rw [zero_add]; exact g_ext.extMap_eq s (vScale v)
  have hg_th_inj : Function.Injective g_th.framing := hg_th_inj_fn
  have hg_th_sub : range g_th.framing ⊆ range g_ext.framing := by
    rintro _ ⟨⟨s, v⟩, rfl⟩; rw [hg_th_framing_eq]; exact ⟨(s, vScale v), rfl⟩
  have hg_th_reg : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g_th.framing (x, v)) ∘ sphereLocalFramedMap4D g_th x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := fun x v => by
    refine altCross_scaledExtSphere_regular g_ext g_th 0 hρ_n0 (fun _ => rfl) x v ?_
    have hr := hReg x (vScale v)
    rw [zero_add, g_ext.extMap_eq x (vScale v)]; exact hr
  have hb_cont : Continuous (fun p : attachingRegion => g_th.framing (v3LatitudePlus s_hit p.1.1.1, p.1.2)) :=
    g_th.framing.continuous.comp
      (((v3LatitudePlus_continuous s_hit).comp (continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val))).prodMk
        (continuous_snd.comp continuous_subtype_val))
  have hb_inj : Function.Injective (fun p : attachingRegion => g_th.framing (v3LatitudePlus s_hit p.1.1.1, p.1.2)) :=
    fun p q hEq => by
      have hp := hg_th_inj hEq
      exact Subtype.ext (Prod.ext (Subtype.ext (altCross_v3LatitudePlus_injective s_hit (Prod.mk.inj hp).1))
        (Prod.mk.inj hp).2)
  let b_merid : FramedDiskBoundary M OG.obstacleW :=
    { map := fun p => g_th.framing (v3LatitudePlus s_hit p.1.1.1, p.1.2)
      isEmbedding := by
        let _ : CompactSpace attachingRegion :=
          isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
            (continuous_subtype_val.comp continuous_fst)).isCompact
        exact (hb_cont.isClosedEmbedding hb_inj).isEmbedding
      disjoint_obstacle := Set.disjoint_left.mpr (by
        rintro _ ⟨p, rfl⟩ hK; exact Set.disjoint_left.mp g_th.disjoint_K ⟨_, rfl⟩ hK) }
  let meridExt : Euc4 → M := fun z =>
    g_th.extMap (sphereReflectTo s_hit (sphereS2HemispherePlus (euc4ToEuc2Prod z).1), (euc4ToEuc2Prod z).2)
  have hmerid_reg : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (meridExt (handleToEuc4 p)) ∘ meridExt) (handleToEuc4 p)) := fun p => by
    let q : SphereS2 := v3LatitudePlus s_hit p.1.1
    let z := handleToEuc4 p
    have hz : euc4ToEuc2Prod z = (p.1.1, p.2.1) := euc4ToEuc2Prod_handleToEuc4 p
    obtain ⟨hh_at, hh_cd, hh_bij, hparam_ev⟩ := altCross_v3LatitudePlus_local_diffeo s_hit p.1.1
    let h : Euc2 → Euc2 := fun u => altCross_sphereLocalCoordMap q (sphereReflectTo s_hit (sphereS2HemispherePlus u))
    let loc : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (h (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)
    have hloc_z : loc z = euc2ProdToEuc4 (sphereLocalCoord4D q, p.2.1) := by
      dsimp only [loc]; rw [hz]; exact congrArg (fun u => euc2ProdToEuc4 (u, p.2.1)) hh_at
    have hloc_fd : HasFDerivAt loc
        (euc4ProdCLE.symm.toContinuousLinearMap.comp
          (((fderiv ℝ h p.1.1).prodMap (ContinuousLinearMap.id ℝ Euc2)).comp
            euc4ProdCLE.toContinuousLinearMap)) z := by
      have h1 : HasFDerivAt (fun pq : Euc2 × Euc2 => (h pq.1, pq.2))
          ((fderiv ℝ h p.1.1).prodMap (ContinuousLinearMap.id ℝ Euc2)) (euc4ToEuc2Prod z) := by
        rw [hz]; exact HasFDerivAt.prodMap (p.1.1, p.2.1) (hh_cd.differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_id p.2.1)
      exact euc4ProdCLE.symm.toContinuousLinearMap.hasFDerivAt.comp z (h1.comp z euc4ProdCLE.toContinuousLinearMap.hasFDerivAt)
    have hloc_bij : Function.Bijective (fderiv ℝ loc z) := by
      rw [hloc_fd.fderiv]
      exact euc4ProdCLE.symm.bijective.comp
        ((show Function.Bijective ((fderiv ℝ h p.1.1).prodMap (ContinuousLinearMap.id ℝ Euc2)) from
          ⟨fun a b he => Prod.ext (hh_bij.1 (congrArg Prod.fst he)) (by simpa using congrArg Prod.snd he),
           fun ⟨a, b⟩ => let ⟨u, hu⟩ := hh_bij.2 a; ⟨(u, b), Prod.ext hu rfl⟩⟩).comp euc4ProdCLE.bijective)
    have hev' : meridExt =ᶠ[𝓝 z] sphereLocalFramedMap4D g_th q ∘ loc := by
      have hf_eq : (euc4ProdCLE z).1 = p.1.1 := congrArg Prod.fst hz
      have hp_ev : ∀ᶠ w in 𝓝 z, sphereLocalParam4D q (h (euc4ToEuc2Prod w).1) =
          sphereReflectTo s_hit (sphereS2HemispherePlus (euc4ToEuc2Prod w).1) := by
        have hc : ContinuousAt (fun w : Euc4 => (euc4ToEuc2Prod w).1) z :=
          euc4ProdCLE.continuous.fst.continuousAt
        exact hc.eventually (by change ∀ᶠ u in 𝓝 (euc4ToEuc2Prod z).1, _; rw [hz]; exact hparam_ev)
      filter_upwards [hp_ev] with w hw
      simp only [meridExt, sphereLocalFramedMap4D, loc, Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4, hw]
    have hval : meridExt z = g_th.framing (q, p.2) := by
      change g_th.extMap (sphereReflectTo s_hit (sphereS2HemispherePlus (euc4ToEuc2Prod z).1), (euc4ToEuc2Prod z).2) = _
      rw [hz]; exact g_th.extMap_eq q p.2
    let ch := chartAt Euc4 (g_th.framing (q, p.2))
    have hfd : DifferentiableAt ℝ (ch ∘ sphereLocalFramedMap4D g_th q) (loc z) := by
      have hsm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalFramedMap4D g_th q) :=
        g_th.contMDiff_extMap.comp (((altCross_sphereLocalParam_cd q).comp euc4FstCLM.contDiff).prodMk
          euc4SndCLM.contDiff).contMDiff
      have hch_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch (sphereLocalFramedMap4D g_th q (loc z)) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (g_th.framing (q, p.2)))).contMDiffAt
          (ch.open_source.mem_nhds (by rw [show sphereLocalFramedMap4D g_th q (loc z) = g_th.framing (q, p.2) from
            hev'.self_of_nhds.symm.trans hval]; exact mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch_at.comp (loc z) hsm.contMDiffAt)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ (chartAt Euc4 (meridExt z) ∘ meridExt) z)
    rw [hval, (hev'.fun_comp ch).fderiv_eq]
    change Function.Bijective (fderiv ℝ ((ch ∘ sphereLocalFramedMap4D g_th q) ∘ loc) z)
    rw [fderiv_comp z hfd hloc_fd.differentiableAt, hloc_z]
    exact (hg_th_reg q p.2).comp hloc_bij
  let fr_merid : C(StandardHandle, M) :=
    ⟨fun p => g_th.framing (v3LatitudePlus s_hit p.1.1, p.2),
      g_th.framing.continuous.comp
        (((v3LatitudePlus_continuous s_hit).comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)⟩
  let D_merid : SmoothCap4D b_merid :=
    { disc :=
        { framing := fr_merid
          agrees_boundary := fun _ => rfl
          disjoint_K := Set.disjoint_left.mpr (by
            rintro _ ⟨p, rfl⟩ hK; exact Set.disjoint_left.mp g_th.disjoint_K ⟨_, rfl⟩ hK)
          locally_injective := fun _ => ⟨Set.univ, univ_mem, fun p₁ _ p₂ _ hEq => by
            have hp := hg_th_inj hEq
            exact Prod.ext (Subtype.ext (altCross_v3LatitudePlus_injective s_hit (Prod.mk.inj hp).1)) (Prod.mk.inj hp).2⟩
          extMap := meridExt
          contMDiff_extMap := g_th.contMDiff_extMap.comp
            (((contDiff_sphereReflectTo s_hit).comp (contDiff_sphereS2HemispherePlus.comp euc4FstCLM.contDiff)).prodMk
              euc4SndCLM.contDiff).contMDiff
          extMap_eq := fun p => by
            change g_th.extMap (sphereReflectTo s_hit (sphereS2HemispherePlus (euc4ToEuc2Prod (handleToEuc4 p)).1),
              (euc4ToEuc2Prod (handleToEuc4 p)).2) = _
            rw [euc4ToEuc2Prod_handleToEuc4]; exact g_th.extMap_eq (v3LatitudePlus s_hit p.1.1) p.2 }
      bij_fderiv := hmerid_reg
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hEq⟩
        have hpair := hg_th_inj hEq.symm
        have hu := altCross_v3LatitudePlus_injective s_hit (Prod.mk.inj hpair).1
        have h1 : ‖(p.1 : Euc2)‖ = 1 := by rw [hu]; exact mem_sphere_zero_iff_norm.mp q.2
        exact (mem_ball_zero_iff.mp hp).ne h1 }
  let fr_contr : C(StandardHandle, M) :=
    ⟨fun p => g_th.framing (puncturedSphereCap s_hit h1pos p.1, p.2),
      g_th.framing.continuous.comp
        ((((continuous_sphereReflectTo s_hit).comp
          (contDiff_sphereS2HemisphereMinus.continuous.comp
            ((continuous_const (y := (1 : ℝ)⁻¹)).smul (continuous_subtype_val.comp continuous_fst)))).subtype_mk _).prodMk
          continuous_snd)⟩
  let D_contr : SmoothCap4D b_merid :=
    { disc :=
        { framing := fr_contr
          agrees_boundary := fun q => by
            change g_th.framing (puncturedSphereCap s_hit h1pos q.1.1, q.1.2) =
              g_th.framing (v3LatitudePlus s_hit q.1.1.1, q.1.2)
            have hq_bdy : q.1.1 = boundaryS1ToD2 ⟨q.1.1.1, q.2⟩ := rfl
            rw [hq_bdy, puncturedSphereCap_eq_v3Latitude s_hit h1pos ⟨q.1.1.1, q.2⟩, one_smul]
            rfl
          disjoint_K := Set.disjoint_left.mpr (by
            rintro _ ⟨p, rfl⟩ hK; exact Set.disjoint_left.mp g_th.disjoint_K ⟨_, rfl⟩ hK)
          locally_injective := fun _ => ⟨Set.univ, univ_mem, fun p₁ _ p₂ _ hEq => by
            have hp := hg_th_inj hEq
            exact Prod.ext (puncturedSphereCap_injective_v3 s_hit h1pos (Prod.mk.inj hp).1) (Prod.mk.inj hp).2⟩
          extMap := puncturedSphereFramedMap4D g_th s_hit 1
          contMDiff_extMap := puncturedSphereFramedMap4D_smooth g_th s_hit 1
          extMap_eq := fun p => puncturedSphereFramedMap4D_eq g_th s_hit h1pos p }
      bij_fderiv := puncturedSphereFramedMap4D_regular g_th hg_th_reg s_hit h1pos
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hEq⟩
        have hq_bdy : q.1.1 = boundaryS1ToD2 ⟨q.1.1.1, q.2⟩ := rfl
        have hEq' : g_th.framing (puncturedSphereCap s_hit h1pos q.1.1, q.1.2) =
            g_th.framing (puncturedSphereCap s_hit h1pos p.1, p.2) := by
          rw [hq_bdy, puncturedSphereCap_eq_v3Latitude s_hit h1pos ⟨q.1.1.1, q.2⟩, one_smul]; exact hEq
        have hpair := hg_th_inj hEq'
        have hu := puncturedSphereCap_injective_v3 s_hit h1pos (Prod.mk.inj hpair).1
        have h1 : ‖(p.1 : Euc2)‖ = 1 := by rw [← hu]; exact mem_sphere_zero_iff_norm.mp q.2
        exact (mem_ball_zero_iff.mp hp).ne h1 }
  have hDisj_open : Disjoint
      (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hEq⟩
    have hs := (Prod.mk.inj (hg_th_inj hEq)).1
    have h1 := congrArg (fun x : SphereS2 => (sphereReflectTo s_hit x.1) 2) hs
    change (sphereReflectTo s_hit (sphereReflectTo s_hit (sphereS2HemispherePlus q.1.1))) 2 =
      (sphereReflectTo s_hit (sphereReflectTo s_hit (sphereS2HemisphereMinus ((1 : ℝ)⁻¹ • p.1.1)))) 2 at h1
    rw [sphereReflectTo_involutive, sphereReflectTo_involutive, inv_one, one_smul] at h1
    simp only [sphereS2HemispherePlus, sphereS2HemisphereMinus, stereoDenom, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ] at h1
    have hq_sq : q.1.1 0 ^ 2 + q.1.1 1 ^ 2 < 1 := by
      have := euc2_norm_sq_expand q.1.1; nlinarith [norm_nonneg q.1.1, mem_ball_zero_iff.mp hq]
    have hp_sq : p.1.1 0 ^ 2 + p.1.1 1 ^ 2 < 1 := by
      have := euc2_norm_sq_expand p.1.1; nlinarith [norm_nonneg p.1.1, mem_ball_zero_iff.mp hp]
    have hpos_q : 0 < (1 - q.1.1 0 ^ 2 - q.1.1 1 ^ 2) / (1 + q.1.1 0 ^ 2 + q.1.1 1 ^ 2) :=
      div_pos (by linarith) (by positivity)
    have hneg_p : (p.1.1 0 ^ 2 + p.1.1 1 ^ 2 - 1) / (1 + p.1.1 0 ^ 2 + p.1.1 1 ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith
  let V_seam : Set M := (U_room ∩ OG.obstacleWExtᶜ) \ S.toThickened.coreSurface
  have hDmerid_inj : Function.Injective D_merid.disc.framing := fun p₁ p₂ hEq => by
    have hp := hg_th_inj hEq
    exact Prod.ext (Subtype.ext (altCross_v3LatitudePlus_injective s_hit (Prod.mk.inj hp).1)) (Prod.mk.inj hp).2
  have hDcontr_inj : Function.Injective D_contr.disc.framing := fun p₁ p₂ hEq => by
    have hp := hg_th_inj hEq
    exact Prod.ext (puncturedSphereCap_injective_v3 s_hit h1pos (Prod.mk.inj hp).1) (Prod.mk.inj hp).2
  have hM0 : discCoreMap4D D_merid.disc 0 = S.baseMap (euc2ProdToEuc4 (p_hit, 0)) := by
    rw [discCoreMap4D_eq_core D_merid.disc ⟨0, mem_closedBall_self zero_le_one⟩]
    change g_th.framing (v3LatitudePlus s_hit 0, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [v3LatitudePlus_zero, hg_th_framing_eq]
    have hv0 : vScale ⟨0, mem_closedBall_self zero_le_one⟩ = ⟨0, mem_closedBall_self zero_le_one⟩ := by
      apply Subtype.ext; simp [vScale]
    rw [hv0]; exact hHit_eq
  have hM0_sign : manifoldTransverseSign4D P.orient
      (fun u : Euc2 => S.baseMap (euc2ProdToEuc4 (u, 0)))
      (discCoreMap4D D_merid.disc) p_hit 0 ≠ 0 := by
    obtain ⟨hh0_at, hh0_cd, hh0_bij, hpar_ev⟩ := altCross_v3LatitudePlus_local_diffeo s_hit 0
    let ψ_m : Euc2 → Euc2 := fun u =>
      altCross_sphereLocalCoordMap (v3LatitudePlus s_hit 0) (sphereReflectTo s_hit (sphereS2HemispherePlus u))
    have hq0 : v3LatitudePlus s_hit 0 = s_hit := v3LatitudePlus_zero s_hit
    have hψm_0 : ψ_m 0 = sphereLocalCoord4D s_hit := by
      dsimp only [ψ_m]; rw [show altCross_sphereLocalCoordMap (v3LatitudePlus s_hit 0)
        (sphereReflectTo s_hit (sphereS2HemispherePlus 0)) = sphereLocalCoord4D (v3LatitudePlus s_hit 0) from hh0_at, hq0]
    have hcore_ev : discCoreMap4D D_merid.disc =ᶠ[𝓝 (0 : Euc2)] sphereLocalCoreMap4D g_ext s_hit ∘ ψ_m := by
      filter_upwards [hpar_ev] with u hu
      change g_ext.extMap (sphereReflectTo s_hit (sphereS2HemispherePlus (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1),
        0 + ρ_n • (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2) =
        g_ext.extMap (sphereLocalParam4D s_hit (ψ_m u), 0)
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero, add_zero]
      have hu' : sphereReflectTo s_hit (sphereS2HemispherePlus u) = sphereLocalParam4D s_hit (ψ_m u) := by
        dsimp only [ψ_m]; rw [hq0] at hu ⊢; exact hu.symm
      exact congrArg (fun x => g_ext.extMap (x, 0)) hu'
    have hSph_diff : DifferentiableAt ℝ
        (chartAt Euc4 (S.baseMap (euc2ProdToEuc4 (p_hit, 0))) ∘ sphereLocalCoreMap4D g_ext s_hit)
        (sphereLocalCoord4D s_hit) := by
      have h1 : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalCoreMap4D g_ext s_hit) :=
        g_ext.contMDiff_extMap.comp ((altCross_sphereLocalParam_cd s_hit).prodMk contDiff_const).contMDiff
      have hval : sphereLocalCoreMap4D g_ext s_hit (sphereLocalCoord4D s_hit) = S.baseMap (euc2ProdToEuc4 (p_hit, 0)) := by
        unfold sphereLocalCoreMap4D; rw [altCross_sphereLocalParam_atCoord s_hit]
        exact (g_ext.extMap_eq s_hit ⟨0, mem_closedBall_self zero_le_one⟩).trans hHit_eq
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (S.baseMap (euc2ProdToEuc4 (p_hit, 0))))
          (sphereLocalCoreMap4D g_ext s_hit (sphereLocalCoord4D s_hit)) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (by rw [hval]; exact mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp _ h1.contMDiffAt)).differentiableAt (by simp)
    have hSph_diff' : DifferentiableAt ℝ
        (chartAt Euc4 (S.baseMap (euc2ProdToEuc4 (p_hit, 0))) ∘ sphereLocalCoreMap4D g_ext s_hit) (ψ_m 0) := by
      rw [hψm_0]; exact hSph_diff
    have hψm_diff : DifferentiableAt ℝ ψ_m 0 := hh0_cd.differentiableAt (by simp)
    have hψm_det : LinearMap.det (fderiv ℝ ψ_m 0).toLinearMap ≠ 0 := det_ne_zero_of_bijective_euc2 hh0_bij
    rw [manifoldTransverseSign4D_congr_nhds P.orient EventuallyEq.rfl hcore_ev,
      manifoldTransverseSign4D_comp_diffeo_right P.orient hSph_diff' hψm_diff hψm_det, hψm_0]
    exact mul_ne_zero (by split_ifs <;> norm_num) hHit_sign
  refine ⟨b_merid, D_merid, D_contr, V_seam,
    hDmerid_inj, hDcontr_inj,
    (by rintro _ ⟨p, rfl⟩; exact hg_th_sub ⟨_, rfl⟩),
    (by rintro _ ⟨p, rfl⟩; exact hg_th_sub ⟨_, rfl⟩),
    hDisj_open, hM0, hM0_sign, ?_, ?_, ?_,
    altCross_embeddedCap_balance P.orient D_contr (fun u₁ u₂ hEq => congrArg Prod.fst (hDcontr_inj hEq)),
    (hU_open.inter OG.isClosed_obstacleWExt.isOpen_compl).sdiff hCore_cl,
    ?_, sdiff_subset.trans inter_subset_left,
    Set.disjoint_left.mpr fun _ hx hK => hx.1.2 (Or.inl hK),
    disjoint_sdiff_left⟩
  · intro w hw
    have hv0 : vScale ⟨0, mem_closedBall_self zero_le_one⟩ = ⟨0, mem_closedBall_self zero_le_one⟩ := by
      apply Subtype.ext; simp [vScale]
    have hs_eq : v3LatitudePlus s_hit w.1 = s_hit := by
      apply hHit_uniq
      change g_th.framing (v3LatitudePlus s_hit w.1, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ _ at hw
      rw [hg_th_framing_eq, hv0] at hw; exact hw
    exact altCross_v3LatitudePlus_injective s_hit (hs_eq.trans (v3LatitudePlus_zero s_hit).symm)
  · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hmem
    change g_th.framing (v3LatitudePlus s_hit p.1.1, p.2) ∈ _ at hmem
    rw [hg_th_framing_eq] at hmem
    exact hρ_n_avoid (v3LatitudePlus s_hit p.1.1) (Or.inl ⟨p.1, hp, rfl⟩) p.2 hmem
  · rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hmem
    change g_th.framing (puncturedSphereCap s_hit h1pos p.1, p.2) ∈ _ at hmem
    rw [hg_th_framing_eq] at hmem
    exact hρ_n_avoid (puncturedSphereCap s_hit h1pos p.1) (Or.inr ⟨p.1, rfl⟩) p.2 hmem
  · rintro _ ⟨q, rfl⟩
    have hmem_ext : b_merid.map q ∈ range g_ext.framing := hg_th_sub ⟨_, rfl⟩
    refine ⟨⟨hg_in_U hmem_ext, Set.disjoint_left.mp g_ext.disjoint_K hmem_ext⟩, ?_⟩
    change g_th.framing (v3LatitudePlus s_hit q.1.1.1, q.1.2) ∉ _
    rw [hg_th_framing_eq]
    exact hρ_n_avoid _ (Or.inl ⟨q.1.1, by change 2 / 3 ≤ ‖(q.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num, rfl⟩) q.1.2

/-! ## Part 4 — Single Root-Crossing Elimination Preserving `cap_dual` (Including `l = k`!) -/

/-- **Dual-Preserving Balanced Root-Crossing Elimination (`altCross_eliminate_single_rootCrossing_via_exteriorDual_ST`)**:
When `Q.dual k` is embedded and disjoint from foreign `Q.dual l` (`l ≠ k`), eliminates a single
simple transverse strict-base crossing `(y_D, p_cross)` of any smooth self-transverse finite
triple-free cap `D : SmoothCap4D b_D` with `(G_W k).stage1.toThickened.coreSurface`, via an
exterior parallel dual sphere `g_ext` + dual-avoiding root guide disc `F` + AGY #24's
`swarm_crossShell_exterior_eliminate_crossing_balanced_radius_ST`:
1. **Preserves `discSelfInterSignSum P.orient D_out.disc = discSelfInterSignSum P.orient D.disc`**,
2. **Preserves FULL `cap_dual` clearance `∀ l : OG.κ, Disjoint (range D_out.disc.framing) (range (Q.dual l).framing)` (including `l = k`!)**,
3. Preserves open-room confinement `U_room`, Stage-2 & foreign body clearances, exact outer collar
   agreement, self-transversality, finiteness, triple-freeness, and compact obstacle `C_avoid`
   avoidance (outside `D`),
4. Strictly eliminates the root crossing `(y_D, p_cross)` without adding any new hit on
   `(G_W k).stage1.toThickened.coreSurface`! -/
theorem altCross_eliminate_single_rootCrossing_via_exteriorDual_ST
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hGW_sub : ∀ l : OG.κ, (G_W l).toEmbeddedCappedGrope4D.carrier ⊆ N₀ l)
    (hBody_pw : Pairwise (fun l₁ l₂ => Disjoint (G_W l₁).toEmbeddedCappedGrope4D.bodyCarrier
      (G_W l₂).toEmbeddedCappedGrope4D.bodyCarrier))
    (hlf : LocallyFinite N₀)
    (k : OG.κ)
    (hDual_inj : Function.Injective (Q.dual k).framing)
    (hDual_disj_other : ∀ l : OG.κ, l ≠ k →
      Disjoint (range (Q.dual k).framing) (range (Q.dual l).framing))
    {b_D : FramedDiskBoundary M OG.obstacleW} (D : SmoothCap4D b_D)
    (hD_dual : ∀ l : OG.κ, Disjoint (range D.disc.framing) (range (Q.dual l).framing))
    (hD_foreign : ∀ l : OG.κ, l ≠ k →
      Disjoint (range D.disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hD_s2A : ∀ h : Fin (G_W k).stage1.toThickened.genus,
      Disjoint (range D.disc.framing) ((G_W k).stage2A h).toThickened.thickening)
    (hD_s2B : ∀ h : Fin (G_W k).stage1.toThickened.genus,
      Disjoint (range D.disc.framing) ((G_W k).stage2B h).toThickened.thickening)
    (hD_sign : ∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) x.1 y.1 ≠ 0)
    (hD_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}.Finite)
    (hD_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D.disc.core x = D.disc.core y → D.disc.core x ≠ D.disc.core z)
    (hbD_avoid_stage1 : Disjoint (range b_D.map) (G_W k).stage1.toThickened.coreSurface)
    {y_D p_cross : Euc2} (hy_D : y_D ∈ OpenD2)
    (hp_cross_strict : p_cross ∈ strictRootPuncturedBase (G_W k).stage1.toThickened.genus)
    (hD_cross_eq : discCoreMap4D D.disc y_D = (G_W k).stage1.baseMap (euc2ProdToEuc4 (p_cross, 0)))
    (hD_cross_transv : manifoldTransverseSign4D P.orient (discCoreMap4D D.disc)
      (fun u : Euc2 => (G_W k).stage1.baseMap (euc2ProdToEuc4 (u, 0))) y_D p_cross ≠ 0)
    (hD_yD_simple : ∀ x : ClosedD2, (x : Euc2) ≠ y_D →
      D.disc.core x ≠ D.disc.core ⟨y_D, ball_subset_closedBall hy_D⟩)
    {Z_bad : Set Euc2} (hZ_bad_fin : Z_bad.Finite) (hp_cross_notZ : p_cross ∉ Z_bad)
    (hD_other_in_Z : ∀ (x : ClosedD2) (u : Euc2),
      u ∈ strictRootPuncturedBase (G_W k).stage1.toThickened.genus →
      D.disc.core x = (G_W k).stage1.baseMap (euc2ProdToEuc4 (u, 0)) →
      u ∉ Z_bad → x.1 = y_D)
    {C_avoid : Set M} (hC_cpt : IsCompact C_avoid)
    (hD_disj_C : Disjoint (range D.disc.framing) C_avoid)
    (hC_disj_dual : Disjoint (range (Q.dual k).framing) C_avoid)
    (hC_disj_base : ∀ u : Euc2, u ∈ strictRootPuncturedBase (G_W k).stage1.toThickened.genus →
      u ∉ Z_bad → (G_W k).stage1.baseMap (euc2ProdToEuc4 (u, 0)) ∉ C_avoid)
    {U_room : Set M} (hU_open : IsOpen U_room)
    (hD_open_U : D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room)
    (hDual_in_U : range (Q.dual k).framing ⊆ U_room)
    (hStage1_int_in_U : (G_W k).stage1.toThickened.intSet ⊆ U_room)
    {ρ_max : ℝ} (hρ_max : 0 < ρ_max) :
    ∃ (bF : FramedDiskBoundary M OG.obstacleW) (F : CInfFramedDisc bF) (D_out : SmoothCap4D b_D),
      range F.core ⊆ (G_W k).stage1.toThickened.coreSurface ∧
      discCoreMap4D D.disc y_D ∈ range F.core ∧
      D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room ∧
      (∀ l : OG.κ, Disjoint (range D_out.disc.framing) (range (Q.dual l).framing)) ∧
      (∀ l : OG.κ, l ≠ k →
        Disjoint (range D_out.disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ h : Fin (G_W k).stage1.toThickened.genus,
        Disjoint (range D_out.disc.framing) ((G_W k).stage2A h).toThickened.thickening) ∧
      (∀ h : Fin (G_W k).stage1.toThickened.genus,
        Disjoint (range D_out.disc.framing) ((G_W k).stage2B h).toThickened.thickening) ∧
      Disjoint (range D_out.disc.framing) C_avoid ∧
      (∃ R_col : ℝ, R_col < 1 ∧ ∀ p : StandardHandle, R_col ≤ ‖(p.1 : Euc2)‖ →
        D_out.disc.framing p = D.disc.framing p) ∧
      (∀ x y : ClosedD2, x ≠ y → D_out.disc.core x = D_out.disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D D_out.disc) (discCoreMap4D D_out.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_out.disc.core p.1 = D_out.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D_out.disc.core x = D_out.disc.core y → D_out.disc.core x ≠ D_out.disc.core z) ∧
      discSelfInterSignSum P.orient D_out.disc = discSelfInterSignSum P.orient D.disc ∧
      (∀ x : ClosedD2, D_out.disc.core x ∈ range F.core →
        D.disc.core x ∈ range F.core ∧ (x : Euc2) ≠ y_D) ∧
      (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ ρ_max ∧
        (∀ x : ClosedD2, ρ₀ ≤ ‖(x : Euc 2) - y_D‖ → D_out.disc.core x = D.disc.core x) ∧
        (∀ x : ClosedD2, (x : Euc 2) ∈ OpenD2 → ρ₀ < ‖(x : Euc 2) - y_D‖ →
          discCoreMap4D D_out.disc =ᶠ[𝓝 x.1] discCoreMap4D D.disc)) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let S := (G_W k).stage1
  -- Step 1: Produce 1 embedded exterior parallel dual sphere `g_ext` avoiding `D`, `C_avoid`, `U_roomᶜ`,
  -- and finite `S.baseMap '' Z_bad`!
  let Z_bad_pts : Set M := (fun u : Euc2 => S.baseMap (euc2ProdToEuc4 (u, 0))) '' Z_bad
  let Z_ob : Set M := range D.disc.framing ∪ C_avoid ∪ U_roomᶜ ∪
    (Z_bad_pts \ range (Q.dual k).framing)
  have hZ_ob_cl : IsClosed Z_ob :=
    (((isCompact_range D.disc.framing.continuous).isClosed.union hC_cpt.isClosed).union hU_open.isClosed_compl).union
      ((hZ_bad_fin.image _).subset sdiff_subset).isClosed
  have hZ_ob_disj : Disjoint (range (Q.dual k).framing) Z_ob := by
    rw [Set.disjoint_left]; rintro x hx (((hD | hC) | hUc) | hZb)
    · exact Set.disjoint_left.mp (hD_dual k) hD hx
    · exact Set.disjoint_left.mp hC_disj_dual hx hC
    · exact hUc (hDual_in_U hx)
    · exact hZb.2 hx
  obtain ⟨g_ext_fam, s_hit_fam, p_hit_fam, hG_inj, _, hG_dual, hG_int, hG_obs, hG_Z,
      hG_for, hG_s2A, hG_s2B, hG_reg, hG_strict, hG_eq, hG_uniq, hG_sign⟩ :=
    altCross_exists_exteriorDualSphereFamily_4d Q hGW_sub hlf k hDual_inj hDual_disj_other hZ_ob_cl hZ_ob_disj 1
  let g_ext := g_ext_fam 0
  let s_hit := s_hit_fam 0
  let p_hit := p_hit_fam 0
  have hg_in_U_clear : range g_ext.framing ⊆ U_room \ (range D.disc.framing ∪ C_avoid) := by
    rintro x hx
    have hnotZ : x ∉ Z_ob := Set.disjoint_left.mp (hG_Z 0) hx
    exact ⟨by by_contra hnc; exact hnotZ (Or.inl (Or.inr hnc)),
      fun hDC => hnotZ (Or.inl (Or.inl hDC))⟩
  -- Check `p_cross ∉ patch`, `p_hit ∉ patch`, `p_hit ∉ Z_bad`, `p_cross ≠ p_hit`!
  have hnot_patch_of_disj : ∀ {u : Euc2},
      S.baseMap (euc2ProdToEuc4 (u, 0)) ∉ range (Q.dual k).framing →
      u ∉ Metric.closedBall (Q.hitBase k) (Q.patchRadius k) := fun {u} hnot hmem => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem
    let v : ClosedD2 := ⟨(Q.patchRadius k)⁻¹ • (u - Q.hitBase k), mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (Q.patchRadius_pos k), inv_mul_eq_div,
        div_le_one (Q.patchRadius_pos k)]; exact hmem)⟩
    have hv_eq : Q.hitBase k + Q.patchRadius k • v.1 = u := by
      dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ (Q.patchRadius_pos k).ne', one_smul, add_sub_cancel]
    have hpp := Q.product_patch k ⟨0, mem_closedBall_self zero_le_one⟩ v
    rw [hv_eq] at hpp
    exact hnot ⟨(Q.patch k ⟨0, mem_closedBall_self zero_le_one⟩, v), hpp⟩
  have hp_cross_not_patch : p_cross ∉ Metric.closedBall (Q.hitBase k) (Q.patchRadius k) :=
    hnot_patch_of_disj fun hmem => Set.disjoint_left.mp (hD_dual k)
      (by rw [← hD_cross_eq, discCoreMap4D_eq_core D.disc ⟨y_D, ball_subset_closedBall hy_D⟩]; exact ⟨_, rfl⟩) hmem
  have hp_hit_not_patch : p_hit ∉ Metric.closedBall (Q.hitBase k) (Q.patchRadius k) :=
    hnot_patch_of_disj fun hmem => Set.disjoint_left.mp (hG_dual 0 k)
      (by rw [← hG_eq 0]; exact ⟨(s_hit, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩) hmem
  have hp_hit_notZ : p_hit ∉ Z_bad := fun hmem => by
    have hx_g : S.baseMap (euc2ProdToEuc4 (p_hit, 0)) ∈ range g_ext.framing :=
      ⟨(s_hit, ⟨0, mem_closedBall_self zero_le_one⟩), hG_eq 0⟩
    have hx_nd : S.baseMap (euc2ProdToEuc4 (p_hit, 0)) ∉ range (Q.dual k).framing :=
      Set.disjoint_left.mp (hG_dual 0 k) hx_g
    exact Set.disjoint_left.mp (hG_Z 0) hx_g (Or.inr ⟨⟨p_hit, hmem, rfl⟩, hx_nd⟩)
  have hcross_ne_hit : p_cross ≠ p_hit := fun hEq => by
    have hx_g : S.baseMap (euc2ProdToEuc4 (p_cross, 0)) ∈ range g_ext.framing := by
      rw [hEq]; exact ⟨(s_hit, ⟨0, mem_closedBall_self zero_le_one⟩), hG_eq 0⟩
    have hx_D : S.baseMap (euc2ProdToEuc4 (p_cross, 0)) ∈ range D.disc.framing := by
      rw [← hD_cross_eq, discCoreMap4D_eq_core D.disc ⟨y_D, ball_subset_closedBall hy_D⟩]; exact ⟨_, rfl⟩
    exact (hg_in_U_clear hx_g).2 (Or.inl hx_D)
  -- Step 2: Split `g_ext` into `(D_merid, D_contr, V_seam)` inside `U_room \ (range D ∪ C_avoid ∪ all duals ∪ foreign bodies ∪ stage2 bodies)`!
  let F_allDual : Set M := ⋃ l : OG.κ, range (Q.dual l).framing
  have hFallDual_cl : IsClosed F_allDual :=
    (hlf.subset fun l => (Q.dual_sub l).trans interior_subset).isClosed_iUnion
      fun l => (isCompact_range (Q.dual l).framing.continuous).isClosed
  let F_forBody : Set M := ⋃ l : {l : OG.κ // l ≠ k}, (G_W l.1).toEmbeddedCappedGrope4D.bodyCarrier
  have hFforBody_cl : IsClosed F_forBody :=
    ((hlf.subset fun l => (G_W l).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans (hGW_sub l)).comp_injective
      Subtype.val_injective).isClosed_iUnion fun l => (G_W l.1).isCompact_bodyCarrier_v2.isClosed
  let S2_body : Set M :=
    (⋃ h : Fin S.toThickened.genus, ((G_W k).stage2A h).toThickened.thickening) ∪
    (⋃ h : Fin S.toThickened.genus, ((G_W k).stage2B h).toThickened.thickening)
  have hS2_cl : IsClosed S2_body :=
    (isClosed_iUnion_of_finite fun h => ((G_W k).stage2A h).toThickened.isCompact_thickening.isClosed).union
      (isClosed_iUnion_of_finite fun h => ((G_W k).stage2B h).toThickened.isCompact_thickening.isClosed)
  let U_split : Set M := U_room \ (range D.disc.framing ∪ C_avoid ∪ F_allDual ∪ F_forBody ∪ S2_body)
  have hUsplit_open : IsOpen U_split :=
    hU_open.sdiff (((((isCompact_range D.disc.framing.continuous).isClosed.union hC_cpt.isClosed).union
      hFallDual_cl).union hFforBody_cl).union hS2_cl)
  have hg_in_Usplit : range g_ext.framing ⊆ U_split := fun x hx =>
    ⟨(hg_in_U_clear hx).1, fun h => by
      rcases h with (((hD | hC) | hFd) | hFb) | hS2
      · exact (hg_in_U_clear hx).2 (Or.inl hD)
      · exact (hg_in_U_clear hx).2 (Or.inr hC)
      · rcases mem_iUnion.mp hFd with ⟨l, hl⟩; exact Set.disjoint_left.mp (hG_dual 0 l) hx hl
      · rcases mem_iUnion.mp hFb with ⟨⟨l, hlk⟩, hl⟩; exact Set.disjoint_left.mp (hG_for 0 l hlk) hx hl
      · rcases hS2 with hA | hB
        · rcases mem_iUnion.mp hA with ⟨h, hh⟩; exact Set.disjoint_left.mp (hG_s2A 0 h) hx hh
        · rcases mem_iUnion.mp hB with ⟨h, hh⟩; exact Set.disjoint_left.mp (hG_s2B 0 h) hx hh⟩
  obtain ⟨b_merid, D_merid, D_contr, V_seam,
      hM_inj, hC_inj, hM_sub, hC_sub, hC_disj_M, hM0, hM0_sign, hM_only_core,
      hM_col_core, hC_disj_core, hC_bal, hV_open, hV_bdy, hV_sub_split, hV_obsW, hV_disj_core⟩ :=
    altCross_split_exteriorDual_into_caps_4d g_ext (hG_inj 0) (hG_reg 0) k s_hit p_hit
      (hG_eq 0) (hG_uniq 0) (hG_sign 0) hUsplit_open hg_in_Usplit
  -- Step 3: Build dual-avoiding framed guide disc `F` on `stage1.baseMap` from `p_cross` to `p_hit` avoiding `Z_bad`!
  obtain ⟨ψ, x_start, x_end, bF, F, hx_start, hx_end, hx_ne, hψ_start, hψ_end,
      hψ_prop, hF_eq, hF_inj, hF_bij, hF_int, _, hF_dual, hF_s2A, hF_s2B⟩ :=
    altCross_exists_dualAvoiding_rootBaseGuideDisc Q k hp_cross_strict (hG_strict 0)
      hcross_ne_hit hp_cross_not_patch hp_hit_not_patch hZ_bad_fin hp_cross_notZ hp_hit_notZ
  have hF_core_eq : ∀ u : Euc2, ‖u‖ ≤ 1 →
      discCoreMap4D F u = S.baseMap (euc2ProdToEuc4 (ψ.toEquiv u, 0)) := fun u hu => by
    let sh : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    change F.extMap (handleToEuc4 sh) = _; rw [hF_eq sh, smul_zero]
  have hF_core_sub_stage1 : range F.core ⊆ S.toThickened.coreSurface := by
    rintro _ ⟨u, rfl⟩
    rw [← discCoreMap4D_eq_core F u, hF_core_eq u.1 (norm_le_one_of_closedD2 u)]
    have hst := (hψ_prop u.1 (norm_le_one_of_closedD2 u)).1
    rw [S.coreSurface_eq]
    exact Or.inl ⟨euc2ProdToEuc4 (ψ.toEquiv u.1, 0),
      ⟨(⟨ψ.toEquiv u.1, mem_closedBall_zero_iff.mpr hst.1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
       ⟨fun j => (hst.2 j).le, rfl⟩, rfl⟩, rfl⟩
  have hF_ev_start : discCoreMap4D F =ᶠ[𝓝 x_start] (fun u : Euc2 => S.baseMap (euc2ProdToEuc4 (u, 0))) ∘ ψ.toEquiv := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx_start] with u hu
    exact hF_core_eq u (ball_subset_closedBall hu |> mem_closedBall_zero_iff.mp)
  have hF_ev_end : discCoreMap4D F =ᶠ[𝓝 x_end] (fun u : Euc2 => S.baseMap (euc2ProdToEuc4 (u, 0))) ∘ ψ.toEquiv := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx_end] with u hu
    exact hF_core_eq u (ball_subset_closedBall hu |> mem_closedBall_zero_iff.mp)
  have hBase_diff_at : ∀ {p0 : Euc2}, p0 ∈ strictRootPuncturedBase S.toThickened.genus →
      DifferentiableAt ℝ (chartAt Euc4 (S.baseMap (euc2ProdToEuc4 (p0, 0))) ∘
        fun u : Euc2 => S.baseMap (euc2ProdToEuc4 (u, 0))) p0 := fun {p0} hp0 => by
    have hdom : euc2ProdToEuc4 (p0, 0) ∈ S.baseOpenDom :=
      S.base_subset_dom ⟨(⟨p0, mem_closedBall_zero_iff.mpr hp0.1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
        fun j => (hp0.2 j).le, rfl⟩
    have h1 : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (fun u : Euc2 => S.baseMap (euc2ProdToEuc4 (u, 0))) p0 :=
      (S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hdom)).comp p0
        (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (S.baseMap (euc2ProdToEuc4 (p0, 0)))) (S.baseMap (euc2ProdToEuc4 (p0, 0))) :=
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
    exact (contMDiffAt_iff_contDiffAt.mp (h2.comp p0 h1)).differentiableAt (by simp)
  have hDF_transv : manifoldTransverseSign4D P.orient (discCoreMap4D D.disc) (discCoreMap4D F) y_D x_start ≠ 0 := by
    rw [manifoldTransverseSign4D_congr_nhds P.orient EventuallyEq.rfl hF_ev_start]
    have hBase_diff_D : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D.disc y_D) ∘
        fun u : Euc2 => S.baseMap (euc2ProdToEuc4 (u, 0))) (ψ.toEquiv x_start) := by
      rw [hD_cross_eq, hψ_start]; exact hBase_diff_at hp_cross_strict
    rw [manifoldTransverseSign4D_comp_diffeo_right P.orient hBase_diff_D
      ((ψ.contDiff_toFun.differentiable (by simp)) x_start)
      (det_ne_zero_of_bijective_euc2 (ψ.bijective_fderiv x_start)), hψ_start]
    exact mul_ne_zero (by split_ifs <;> norm_num) hD_cross_transv
  have hMF_transv : manifoldTransverseSign4D P.orient (discCoreMap4D F) (discCoreMap4D D_merid.disc) x_end 0 ≠ 0 := by
    rw [manifoldTransverseSign4D_congr_nhds P.orient hF_ev_end EventuallyEq.rfl]
    rw [manifoldTransverseSign4D_comp_diffeo_left P.orient (hψ_end.symm ▸ hBase_diff_at (hG_strict 0))
      ((ψ.contDiff_toFun.differentiable (by simp)) x_end)
      (det_ne_zero_of_bijective_euc2 (ψ.bijective_fderiv x_end)), hψ_end]
    exact mul_ne_zero (by split_ifs <;> norm_num) hM0_sign
  -- Step 4: Invoke AGY #24 v2's `swarm_crossShell_exterior_eliminate_crossing_balanced_radius_ST`!
  have hC_core_inj : Function.Injective D_contr.disc.core := fun u₁ u₂ h => congrArg Prod.fst (hC_inj h)
  have hF_core_inj : Function.Injective F.core := fun u₁ u₂ h => congrArg Prod.fst (hF_inj h)
  have hFarc_sub_stage1 : discCoreMap4D F '' (OpenD2 \ (∅ : Set (Euc 2))) ⊆ S.toThickened.coreSurface := by
    rintro _ ⟨u, hu, rfl⟩
    exact hF_core_sub_stage1 ⟨⟨u, ball_subset_closedBall hu.1⟩, (discCoreMap4D_eq_core F ⟨u, ball_subset_closedBall hu.1⟩).symm⟩
  obtain ⟨D_out, hDout_open, hDout_sub, hDout_col, hDout_sign, hDout_fin, hDout_nt,
      hDout_bal, hDout_elim, ρ₀, hρ₀_pos, hρ₀_le, hDout_ext, hDout_germ, _⟩ :=
    swarm_crossShell_exterior_eliminate_crossing_balanced_radius_ST P.orient
      F hF_bij D hD_sign hD_fin hD_nt D_merid hM_inj D_contr hC_disj_M
      (fun x y hne hEq => absurd (hC_core_inj hEq) hne)
      (by convert finite_empty; ext ⟨x, y⟩; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨hne, hEq⟩; exact hne (hC_core_inj hEq))
      (fun x y _ hne _ _ hEq => absurd (hC_core_inj hEq) hne)
      hC_bal hx_start hx_end hx_ne (finite_empty : (∅ : Set (Euc 2)).Finite)
      (notMem_empty _) (notMem_empty _) hy_D
      (hD_cross_eq.trans (by rw [← hψ_start]; exact (hF_core_eq x_start (ball_subset_closedBall hx_start |> mem_closedBall_zero_iff.mp)).symm))
      hDF_transv
      (hM0.trans (by dsimp only [p_hit]; rw [← hψ_end]; exact (hF_core_eq x_end (ball_subset_closedBall hx_end |> mem_closedBall_zero_iff.mp)).symm))
      hMF_transv
      (fun x₁ x₂ hx₁ hx₂ hEq => by
        have h1 : F.core ⟨x₁, ball_subset_closedBall hx₁.1⟩ = F.core ⟨x₂, ball_subset_closedBall hx₂.1⟩ := by
          rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq
        exact congrArg Subtype.val (hF_core_inj h1))
      (fun x₁ hx₁ x₂ hEq => by
        rw [discCoreMap4D_eq_core F ⟨x₁, ball_subset_closedBall hx₁.1⟩] at hEq
        exact congrArg Subtype.val (hF_core_inj hEq))
      (fun x ⟨u, hu, hEq⟩ => by
        rw [hF_core_eq u (ball_subset_closedBall hu.1 |> mem_closedBall_zero_iff.mp)] at hEq
        have hpr := hψ_prop u (ball_subset_closedBall hu.1 |> mem_closedBall_zero_iff.mp)
        exact hD_other_in_Z x (ψ.toEquiv u) hpr.1 hEq.symm hpr.2.1)
      hD_yD_simple
      (fun w ⟨u, hu, hEq⟩ => hM_only_core w (hEq ▸ hFarc_sub_stage1 ⟨u, hu, rfl⟩))
      (fun w u hEq => hM_only_core w (hEq ▸ hF_core_sub_stage1 ⟨u, rfl⟩))
      (hM_col_core.mono_right hFarc_sub_stage1)
      (hM_col_core.mono_right hF_core_sub_stage1)
      ((hC_disj_core.mono_left (by rintro _ ⟨u, rfl⟩; exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)).mono_right hFarc_sub_stage1)
      V_seam hV_open hV_bdy hV_obsW
      ((hV_disj_core.mono_left hV_bdy).mono_right hFarc_sub_stage1)
      (hV_disj_core.mono_right hF_core_sub_stage1)
      (Set.disjoint_left.mpr (by rintro _ ⟨u, rfl⟩ ⟨v, hEq⟩
                                 exact (hg_in_U_clear (hC_sub ⟨_, hEq⟩)).2 (Or.inl ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)))
      (Set.disjoint_left.mpr (by rintro _ ⟨u, rfl⟩ hM
                                 exact (hg_in_U_clear (hM_sub hM)).2 (Or.inl ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)))
      (Set.disjoint_left.mpr (by rintro _ ⟨u, rfl⟩ hV
                                 exact (hV_sub_split hV).2 (Or.inl (Or.inl (Or.inl (Or.inl ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩))))))
      (Set.disjoint_left.mpr (by rintro _ ⟨q, rfl⟩ hC
                                 exact (hg_in_U_clear (hC_sub hC)).2 (Or.inl ⟨q.1, D.disc.agrees_boundary q⟩)))
      (Set.disjoint_left.mpr (by rintro _ ⟨q, rfl⟩ hM
                                 exact (hg_in_U_clear (hM_sub hM)).2 (Or.inl ⟨q.1, D.disc.agrees_boundary q⟩)))
      (Set.disjoint_left.mpr (by rintro _ ⟨q, rfl⟩ hV
                                 exact (hV_sub_split hV).2 (Or.inl (Or.inl (Or.inl (Or.inl ⟨q.1, D.disc.agrees_boundary q⟩))))))
      (hbD_avoid_stage1.mono_right hFarc_sub_stage1)
      hC_cpt
      (Set.disjoint_left.mpr (by
        rintro _ ⟨u, hu, rfl⟩ hC
        rw [hF_core_eq u (ball_subset_closedBall hu.1 |> mem_closedBall_zero_iff.mp)] at hC
        have hpr := hψ_prop u (ball_subset_closedBall hu.1 |> mem_closedBall_zero_iff.mp)
        exact hC_disj_base (ψ.toEquiv u) hpr.1 hpr.2.1 hC))
      (Set.disjoint_left.mpr fun _ hb hC => (hV_sub_split (hV_bdy hb)).2 (Or.inl (Or.inl (Or.inl (Or.inr hC)))))
      hU_open hD_open_U
      (hC_sub.trans fun _ hx => (hg_in_U_clear hx).1)
      (hM_sub.trans fun _ hx => (hg_in_U_clear hx).1)
      (hV_sub_split.trans sdiff_subset)
      (by rintro _ ⟨u, hu, rfl⟩
          exact hStage1_int_in_U (hF_int ⟨(⟨u, ball_subset_closedBall hu.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
            (discCoreMap4D_eq_core F ⟨u, ball_subset_closedBall hu.1⟩).symm⟩))
      hρ_max
  -- Step 5: Verify full `cap_dual` preservation (including `l = k`!), body clearances, `C_avoid`, and crossing drop!
  have hDout_dual : ∀ l : OG.κ, Disjoint (range D_out.disc.framing) (range (Q.dual l).framing) := fun l => by
    rw [Set.disjoint_left]; rintro x hx hdl
    rcases hDout_sub hx with ((hD | hC) | hM) | ⟨hFV, _⟩
    · exact Set.disjoint_left.mp (hD_dual l) hD hdl
    · exact Set.disjoint_left.mp (hG_dual 0 l) (hC_sub hC) hdl
    · exact Set.disjoint_left.mp (hG_dual 0 l) (hM_sub hM) hdl
    · rcases hFV with hF | hV
      · exact Set.disjoint_left.mp (hF_dual l) hF hdl
      · exact (hV_sub_split hV).2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hdl⟩))))
  have hDout_for : ∀ l : OG.κ, l ≠ k →
      Disjoint (range D_out.disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := fun l hlk => by
    rw [Set.disjoint_left]; rintro x hx hbl
    rcases hDout_sub hx with ((hD | hC) | hM) | ⟨hFV, _⟩
    · exact Set.disjoint_left.mp (hD_foreign l hlk) hD hbl
    · exact Set.disjoint_left.mp (hG_for 0 l hlk) (hC_sub hC) hbl
    · exact Set.disjoint_left.mp (hG_for 0 l hlk) (hM_sub hM) hbl
    · rcases hFV with hF | hV
      · exact Set.disjoint_left.mp (hBody_pw hlk.symm)
          (Or.inl (Or.inl (S.toThickened.intSet_subset (hF_int hF)))) hbl
      · exact (hV_sub_split hV).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hlk⟩, hbl⟩)))
  have hDout_s2A : ∀ h : Fin S.toThickened.genus,
      Disjoint (range D_out.disc.framing) ((G_W k).stage2A h).toThickened.thickening := fun h => by
    rw [Set.disjoint_left]; rintro x hx hbl
    rcases hDout_sub hx with ((hD | hC) | hM) | ⟨hFV, _⟩
    · exact Set.disjoint_left.mp (hD_s2A h) hD hbl
    · exact Set.disjoint_left.mp (hG_s2A 0 h) (hC_sub hC) hbl
    · exact Set.disjoint_left.mp (hG_s2A 0 h) (hM_sub hM) hbl
    · rcases hFV with hF | hV
      · exact Set.disjoint_left.mp (hF_s2A h) hF hbl
      · exact (hV_sub_split hV).2 (Or.inr (Or.inl (mem_iUnion.mpr ⟨h, hbl⟩)))
  have hDout_s2B : ∀ h : Fin S.toThickened.genus,
      Disjoint (range D_out.disc.framing) ((G_W k).stage2B h).toThickened.thickening := fun h => by
    rw [Set.disjoint_left]; rintro x hx hbl
    rcases hDout_sub hx with ((hD | hC) | hM) | ⟨hFV, _⟩
    · exact Set.disjoint_left.mp (hD_s2B h) hD hbl
    · exact Set.disjoint_left.mp (hG_s2B 0 h) (hC_sub hC) hbl
    · exact Set.disjoint_left.mp (hG_s2B 0 h) (hM_sub hM) hbl
    · rcases hFV with hF | hV
      · exact Set.disjoint_left.mp (hF_s2B h) hF hbl
      · exact (hV_sub_split hV).2 (Or.inr (Or.inr (mem_iUnion.mpr ⟨h, hbl⟩)))
  have hDout_C : Disjoint (range D_out.disc.framing) C_avoid := by
    rw [Set.disjoint_left]; rintro x hx hC
    rcases hDout_sub hx with ((hD | hCr) | hMr) | ⟨_, hnotC⟩
    · exact Set.disjoint_left.mp hD_disj_C hD hC
    · exact (hg_in_U_clear (hC_sub hCr)).2 (Or.inr hC)
    · exact (hg_in_U_clear (hM_sub hMr)).2 (Or.inr hC)
    · exact hnotC.2 hC
  have hCross_in_F : discCoreMap4D D.disc y_D ∈ range F.core := by
    refine ⟨⟨x_start, ball_subset_closedBall hx_start⟩, ?_⟩
    rw [← discCoreMap4D_eq_core F, hF_core_eq x_start (ball_subset_closedBall hx_start |> mem_closedBall_zero_iff.mp),
      hψ_start, hD_cross_eq]
  have hElim_F : ∀ x : ClosedD2, D_out.disc.core x ∈ range F.core →
      D.disc.core x ∈ range F.core ∧ (x : Euc2) ≠ y_D := fun x hxF =>
    hDout_elim x hxF fun hxC =>
      Set.disjoint_left.mp hC_disj_core
        (by rcases hxC with ⟨u, hu⟩; exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu⟩)
        (hF_core_sub_stage1 hxF)
  exact ⟨bF, F, D_out, hF_core_sub_stage1, hCross_in_F, hDout_open, hDout_dual, hDout_for,
    hDout_s2A, hDout_s2B, hDout_C, hDout_col, hDout_sign, hDout_fin, hDout_nt, hDout_bal,
    hElim_F, ⟨ρ₀, hρ₀_pos, hρ₀_le, hDout_ext, hDout_germ⟩⟩

end SplitDualSection

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.altCross_embeddedCap_balance
#print axioms Poincare4DModern.Core.altCross_exists_dualAvoiding_rootBaseGuideDisc
#print axioms Poincare4DModern.Core.altCross_split_exteriorDual_into_caps_4d
#print axioms Poincare4DModern.Core.altCross_eliminate_single_rootCrossing_via_exteriorDual_ST
