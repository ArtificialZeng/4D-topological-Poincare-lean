import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04D_SmoothHandleReparam4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 04E1 — thinning the normal framing; clean core ⇒ the `whitney k` fields

Last step of the Whitney-disc line of `SWARM_STAGE4_REPORT.md` (§000.5, steps 1–2). The obligation
field `whitney k : CInfFramedDisc (b_W k)` asks that the WHOLE thickened disc (every normal offset
`‖w‖ ≤ 1`, not only the core) misses `stage3WhitneyObstacle P A.F = K ∪ ⋃ ∂ ∪ ⋃ F'.core`.
Tubing (library `disc_tube_along_guiding_arc_4d`) only controls the CORE. This module closes the
gap from "the core misses the `F'` cores" to the exact field type:

- `swarmW04EWeight s a` : a smooth radial weight, `= s` on `‖x‖² ≤ a`, `= 1` on `‖x‖² ≥ 1`;
- `swarmW04EThin s a` : the normal rescaling `(x, w) ↦ (x, σ(x) w)`, a diffeomorphism of `Euc4`
  (`swarmW04E_thin_bij`: bijective derivative everywhere);
- `swarmW04EThinDisc D` : the thinned disc. It is a `CInfFramedDisc` on the SAME framed boundary,
  with the SAME core (`swarmW04EThinDisc_core`), thickening inside the old one
  (`…_range_subset`), and bijective chart derivative at every handle point when `D` has it
  (`…_bij`);
- **`swarmW04E_exists_thin_avoid`** : if the core and the framed boundary of `D` miss a closed set
  `Z`, some thinning misses `Z` with its whole thickening;
- **`swarmW04E_whitney_of_cleanCore`** : for Casson data `A` and a disc `D` on a boundary `b`
  whose map is that of `b_W : FramedDiskBoundary M (stage3WhitneyObstacle P A.F)`, if `D` avoids
  `K ∪ ⋃ ∂` and its CORE misses every `F'` core, then there is `W : CInfFramedDisc b_W` (the exact
  type of the `whitney k` field) with the same core, thickening inside `D`'s, and the
  `whitney_bij_fderiv` property. The fields `whitney_dp_open` / `whitney_finite_dp` depend only on
  the core and `whitney_small` only on the range, so they transfer from `D`.

All results are unconditional (`[propext, Classical.choice, Quot.sound]`).

What this module does NOT do: produce the disc with clean core. That is the tubing of the finitely
many hits of `SwarmW04BCleanFamily.exists_reparam`'s disc into push-offs of the dual spheres; see
the report.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Weight

/-- Smooth radial weight `σ(x) = s + (1 - s) φ((‖x‖² - a)/(1 - a))`, `φ = smoothTransition`. -/
def swarmW04EWeight (s a : ℝ) (x : Euc 2) : ℝ :=
  s + (1 - s) * Real.smoothTransition ((‖x‖ ^ 2 - a) / (1 - a))

variable {s a : ℝ}

lemma swarmW04E_weight_contDiff : ContDiff ℝ ∞ (swarmW04EWeight s a) := by
  unfold swarmW04EWeight
  exact contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)))

lemma swarmW04E_weight_eq_one (ha : a < 1) {x : Euc 2} (hx : 1 ≤ ‖x‖ ^ 2) :
    swarmW04EWeight s a x = 1 := by
  unfold swarmW04EWeight
  have h1a : 0 < 1 - a := by linarith
  rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ h1a]; linarith)]
  ring

lemma swarmW04E_weight_eq_s {x : Euc 2} (hx : ‖x‖ ^ 2 ≤ a) (ha : a < 1) :
    swarmW04EWeight s a x = s := by
  unfold swarmW04EWeight
  have h1a : 0 < 1 - a := by linarith
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) h1a.le)]
  ring

lemma swarmW04E_weight_ge (hs1 : s ≤ 1) (x : Euc 2) : s ≤ swarmW04EWeight s a x := by
  unfold swarmW04EWeight
  have := Real.smoothTransition.nonneg ((‖x‖ ^ 2 - a) / (1 - a))
  nlinarith

lemma swarmW04E_weight_le (hs1 : s ≤ 1) (x : Euc 2) : swarmW04EWeight s a x ≤ 1 := by
  unfold swarmW04EWeight
  have := Real.smoothTransition.le_one ((‖x‖ ^ 2 - a) / (1 - a))
  nlinarith

lemma swarmW04E_weight_pos (hs : 0 < s) (hs1 : s ≤ 1) (x : Euc 2) : 0 < swarmW04EWeight s a x :=
  lt_of_lt_of_le hs (swarmW04E_weight_ge hs1 x)

end Weight

section Thin

variable {s a : ℝ}

/-- The normal rescaling `(x, w) ↦ (x, σ(x) w)` of `Euc4 = Euc 2 × Euc 2`. -/
def swarmW04EThin (s a : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
    swarmW04EWeight s a (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)

/-- Its inverse `(x, v) ↦ (x, σ(x)⁻¹ v)`. -/
def swarmW04EThinInv (s a : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
    (swarmW04EWeight s a (euc4ToEuc2Prod z).1)⁻¹ • (euc4ToEuc2Prod z).2)

lemma swarmW04E_thin_contDiff : ContDiff ℝ ∞ (swarmW04EThin s a) :=
  swarmW04C_contDiff_euc2ProdToEuc4.comp (swarmW04C_contDiff_fst.prodMk
    ((swarmW04E_weight_contDiff.comp swarmW04C_contDiff_fst).smul swarmW04C_contDiff_snd))

lemma swarmW04E_thinInv_contDiff (hs : 0 < s) (hs1 : s ≤ 1) :
    ContDiff ℝ ∞ (swarmW04EThinInv s a) :=
  swarmW04C_contDiff_euc2ProdToEuc4.comp (swarmW04C_contDiff_fst.prodMk
    (((swarmW04E_weight_contDiff.comp swarmW04C_contDiff_fst).inv
      fun _ => (swarmW04E_weight_pos hs hs1 _).ne').smul swarmW04C_contDiff_snd))

lemma swarmW04E_thinInv_thin (hs : 0 < s) (hs1 : s ≤ 1) (z : Euc4) :
    swarmW04EThinInv s a (swarmW04EThin s a z) = z := by
  unfold swarmW04EThinInv swarmW04EThin
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [smul_smul, inv_mul_cancel₀ (swarmW04E_weight_pos hs hs1 _).ne', one_smul, Prod.mk.eta,
    euc2ProdToEuc4_euc4ToEuc2Prod]

lemma swarmW04E_thin_thinInv (hs : 0 < s) (hs1 : s ≤ 1) (z : Euc4) :
    swarmW04EThin s a (swarmW04EThinInv s a z) = z := by
  unfold swarmW04EThinInv swarmW04EThin
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [smul_smul, mul_inv_cancel₀ (swarmW04E_weight_pos hs hs1 _).ne', one_smul, Prod.mk.eta,
    euc2ProdToEuc4_euc4ToEuc2Prod]

/-- The rescaling has bijective derivative everywhere (it is a diffeomorphism). -/
lemma swarmW04E_thin_bij (hs : 0 < s) (hs1 : s ≤ 1) (z : Euc4) :
    Function.Bijective (fderiv ℝ (swarmW04EThin s a) z) := by
  have hcomp : swarmW04EThinInv s a ∘ swarmW04EThin s a = id :=
    funext (swarmW04E_thinInv_thin hs hs1)
  have hc := fderiv_comp z ((swarmW04E_thinInv_contDiff (a := a) hs hs1).differentiable (by simp)
    (swarmW04EThin s a z)) ((swarmW04E_thin_contDiff (s := s) (a := a)).differentiable (by simp) z)
  rw [hcomp, fderiv_id] at hc
  have hinj : Function.Injective (fderiv ℝ (swarmW04EThin s a) z).toLinearMap := fun v₁ v₂ hv => by
    have h1 := congrArg (fun f : Euc4 →L[ℝ] Euc4 => f v₁) hc
    have h2 := congrArg (fun f : Euc4 →L[ℝ] Euc4 => f v₂) hc
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    have hv' : fderiv ℝ (swarmW04EThin s a) z v₁ = fderiv ℝ (swarmW04EThin s a) z v₂ := hv
    rw [h1, h2, hv']
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

lemma swarmW04E_weight_smul_mem (hs : 0 < s) (hs1 : s ≤ 1) (x : Euc 2) (w : ClosedD2) :
    swarmW04EWeight s a x • (w : Euc 2) ∈ ClosedD2 := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
    abs_of_pos (swarmW04E_weight_pos hs hs1 x)]
  have h1 := swarmW04E_weight_le (a := a) hs1 x
  have h2 := norm_le_one_of_closedD2 w
  have h3 := (swarmW04E_weight_pos (a := a) hs hs1 x).le
  nlinarith [norm_nonneg (w : Euc 2)]

/-- The rescaling restricted to the handle. -/
def swarmW04EThinH (hs : 0 < s) (hs1 : s ≤ 1) (p : StandardHandle) : StandardHandle :=
  (p.1, ⟨swarmW04EWeight s a (p.1 : Euc 2) • (p.2 : Euc 2), swarmW04E_weight_smul_mem hs hs1 _ _⟩)

lemma swarmW04E_thin_handle (hs : 0 < s) (hs1 : s ≤ 1) (p : StandardHandle) :
    swarmW04EThin s a (handleToEuc4 p) = handleToEuc4 (swarmW04EThinH (a := a) hs hs1 p) := by
  unfold swarmW04EThin
  rw [euc4ToEuc2Prod_handleToEuc4]
  rfl

lemma swarmW04E_thinH_continuous (hs : 0 < s) (hs1 : s ≤ 1) :
    Continuous (swarmW04EThinH (a := a) hs hs1) := by
  refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
  exact ((swarmW04E_weight_contDiff.continuous.comp (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp continuous_snd))

lemma swarmW04E_thinH_injective (hs : 0 < s) (hs1 : s ≤ 1) :
    Function.Injective (swarmW04EThinH (a := a) hs hs1) := by
  intro p q h
  have h1 : p.1 = q.1 := by
    have := congrArg Prod.fst h
    exact this
  have h2 : swarmW04EWeight s a (p.1 : Euc 2) • (p.2 : Euc 2) =
      swarmW04EWeight s a (q.1 : Euc 2) • (q.2 : Euc 2) := by
    have := congrArg (fun r : StandardHandle => (r.2 : Euc 2)) h
    exact this
  rw [h1] at h2
  exact Prod.ext h1 (Subtype.ext
    (smul_right_injective (Euc 2) (swarmW04E_weight_pos (a := a) hs hs1 (q.1 : Euc 2)).ne' h2))

lemma swarmW04E_thinH_core (hs : 0 < s) (hs1 : s ≤ 1) (x : ClosedD2) :
    swarmW04EThinH (a := a) hs hs1 (x, ⟨0, mem_closedBall_self zero_le_one⟩) =
      (x, ⟨0, mem_closedBall_self zero_le_one⟩) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  simp [swarmW04EThinH]

lemma swarmW04E_thinH_boundary (hs : 0 < s) (hs1 : s ≤ 1) (ha : a < 1) (p : attachingRegion) :
    swarmW04EThinH (a := a) hs hs1 p.1 = p.1 := by
  have hn : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  refine Prod.ext rfl (Subtype.ext ?_)
  simp only [swarmW04EThinH]
  rw [swarmW04E_weight_eq_one ha (by rw [hn]; norm_num), one_smul]

end Thin

section ThinDisc

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K₁ : Set M} {b : FramedDiskBoundary M K₁}

/-- **The thinned disc** `(x, w) ↦ D.extMap (x, σ(x) w)`: same framed boundary, same core. -/
def swarmW04EThinDisc (D : CInfFramedDisc b) {s a : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (ha : a < 1) :
    CInfFramedDisc b where
  framing := ⟨fun p => D.framing (swarmW04EThinH (a := a) hs hs1 p),
    D.framing.continuous.comp (swarmW04E_thinH_continuous hs hs1)⟩
  agrees_boundary := fun p => by
    change D.framing (swarmW04EThinH (a := a) hs hs1 p.1) = b.map p
    rw [swarmW04E_thinH_boundary hs hs1 ha p]
    exact D.agrees_boundary p
  disjoint_K := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hK
    exact Set.disjoint_left.mp D.disjoint_K ⟨_, rfl⟩ hK
  locally_injective := fun p => by
    obtain ⟨U, hU, hinj⟩ := D.locally_injective (swarmW04EThinH (a := a) hs hs1 p)
    refine ⟨swarmW04EThinH (a := a) hs hs1 ⁻¹' U,
      (swarmW04E_thinH_continuous hs hs1).continuousAt.preimage_mem_nhds hU, ?_⟩
    intro q₁ hq₁ q₂ hq₂ h
    exact swarmW04E_thinH_injective hs hs1 (hinj hq₁ hq₂ h)
  extMap := D.extMap ∘ swarmW04EThin s a
  contMDiff_extMap := D.contMDiff_extMap.comp swarmW04E_thin_contDiff.contMDiff
  extMap_eq := fun p => by
    change D.extMap (swarmW04EThin s a (handleToEuc4 p)) = D.framing (swarmW04EThinH hs hs1 p)
    rw [swarmW04E_thin_handle hs hs1 p, D.extMap_eq]

variable (D : CInfFramedDisc b) {s a : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (ha : a < 1)

theorem swarmW04EThinDisc_framing (p : StandardHandle) :
    (swarmW04EThinDisc D hs hs1 ha).framing p = D.framing (swarmW04EThinH (a := a) hs hs1 p) := rfl

theorem swarmW04EThinDisc_extMap :
    (swarmW04EThinDisc D hs hs1 ha).extMap = D.extMap ∘ swarmW04EThin s a := rfl

/-- Same core. -/
theorem swarmW04EThinDisc_core (x : ClosedD2) :
    (swarmW04EThinDisc D hs hs1 ha).core x = D.core x := by
  change D.framing (swarmW04EThinH (a := a) hs hs1 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) =
    D.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  rw [swarmW04E_thinH_core]

/-- The thickening lies inside the old thickening. -/
theorem swarmW04EThinDisc_range_subset :
    Set.range (swarmW04EThinDisc D hs hs1 ha).framing ⊆ Set.range D.framing := by
  rintro _ ⟨p, rfl⟩
  exact ⟨_, rfl⟩

/-- `whitney_bij_fderiv` survives thinning. -/
theorem swarmW04EThinDisc_bij
    (hbij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (p : StandardHandle) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((swarmW04EThinDisc D hs hs1 ha).extMap (handleToEuc4 p)) ∘
        (swarmW04EThinDisc D hs hs1 ha).extMap) (handleToEuc4 p)) := by
  rw [swarmW04EThinDisc_extMap]
  have hT := swarmW04E_thin_handle (a := a) hs hs1 p
  refine swarmW04D_bij_comp (D.contMDiff_extMap _) ?_
    (swarmW04E_thin_contDiff.differentiable (by simp) _) (swarmW04E_thin_bij hs hs1 _)
  rw [hT]
  exact hbij _

end ThinDisc

section Avoid

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K₁ : Set M} {b : FramedDiskBoundary M K₁}

lemma swarmW04E_compactSpace_handle : CompactSpace StandardHandle := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  infer_instance

/-- **Thinning avoids a closed set.** If the core and the framed boundary of `D` miss a closed set
`Z`, then for suitable parameters the WHOLE thinned thickening misses `Z`. -/
theorem swarmW04E_exists_thin_avoid (D : CInfFramedDisc b) {Z : Set M} (hZ : IsClosed Z)
    (hcore : ∀ x : ClosedD2, D.core x ∉ Z) (hb : ∀ p : attachingRegion, b.map p ∉ Z) :
    ∃ (s a : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (ha : a < 1),
      Disjoint (Set.range (swarmW04EThinDisc D hs hs1 ha).framing) Z := by
  classical
  have := swarmW04E_compactSpace_handle
  -- (1) a uniform normal radius `δ` around the core
  set C₀ : Set Euc4 := (fun x : Euc 2 => euc2ProdToEuc4 (x, 0)) '' Metric.closedBall (0 : Euc 2) 1
    with hC₀_def
  have hC₀ : IsCompact C₀ :=
    (isCompact_closedBall 0 1).image (swarmW04C_contDiff_euc2ProdToEuc4.continuous.comp
      (continuous_id.prodMk continuous_const))
  have hO : IsOpen (D.extMap ⁻¹' Zᶜ) := hZ.isOpen_compl.preimage D.contMDiff_extMap.continuous
  have hC₀O : C₀ ⊆ D.extMap ⁻¹' Zᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    have h := D.extMap_eq (⟨x, hx⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    change D.extMap (euc2ProdToEuc4 (x, 0)) ∉ Z
    exact fun hz => hcore ⟨x, hx⟩ (h ▸ hz)
  obtain ⟨δ, hδ, hsub⟩ := hC₀.exists_thickening_subset_open hO hC₀O
  -- (2) the bad set of the old thickening stays away from the boundary circle
  set B : Set StandardHandle := {p | D.framing p ∈ Z} with hB_def
  have hBc : IsCompact B := (hZ.preimage D.framing.continuous).isCompact
  have hfc : Continuous fun p : StandardHandle => ‖(p.1 : Euc 2)‖ :=
    (continuous_subtype_val.comp continuous_fst).norm
  obtain ⟨m, hm0, hm1, hmB⟩ : ∃ m : ℝ, 0 ≤ m ∧ m < 1 ∧ ∀ p ∈ B, ‖(p.1 : Euc 2)‖ ≤ m := by
    by_cases hne : B.Nonempty
    · obtain ⟨p₀, hp₀, hmax⟩ := hBc.exists_isMaxOn hne hfc.continuousOn
      refine ⟨‖(p₀.1 : Euc 2)‖, norm_nonneg _, ?_, fun p hp => hmax hp⟩
      refine lt_of_le_of_ne (norm_le_one_of_closedD2 p₀.1) fun h1 => ?_
      have hatt : p₀ ∈ attachingRegion := mem_sphere_zero_iff_norm.mpr h1
      have := D.agrees_boundary ⟨p₀, hatt⟩
      exact hb ⟨p₀, hatt⟩ (this ▸ hp₀)
    · refine ⟨0, le_rfl, one_pos, fun p hp => absurd ⟨p, hp⟩ hne⟩
  -- (3) parameters
  set a : ℝ := ((1 + m) / 2) ^ 2 with ha_def
  have hm2 : (1 + m) / 2 < 1 := by linarith
  have hm2' : 0 ≤ (1 + m) / 2 := by linarith
  have ha1 : a < 1 := by
    rw [ha_def]; nlinarith
  set s : ℝ := min (δ / 2) 1 with hs_def
  have hs : 0 < s := lt_min (by linarith) one_pos
  have hs1 : s ≤ 1 := min_le_right _ _
  refine ⟨s, a, hs, hs1, ha1, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ hpZ
  change D.framing (swarmW04EThinH (a := a) hs hs1 p) ∈ Z at hpZ
  by_cases hx : ‖(p.1 : Euc 2)‖ ^ 2 ≤ a
  · -- inner region: weight `s`, the point is within `δ` of the core
    have hw : swarmW04EWeight s a (p.1 : Euc 2) = s := swarmW04E_weight_eq_s hx ha1
    have hmem : euc2ProdToEuc4 ((p.1 : Euc 2), s • (p.2 : Euc 2)) ∈
        Metric.thickening δ C₀ := by
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 ((p.1 : Euc 2), 0),
        ⟨(p.1 : Euc 2), p.1.2, rfl⟩, ?_⟩
      rw [dist_eq_norm, swarmW04D_euc2_sub, swarmW04D_norm_euc2_zero_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hs]
      have h2 := norm_le_one_of_closedD2 p.2
      have h3 : s ≤ δ / 2 := min_le_left _ _
      nlinarith [norm_nonneg (p.2 : Euc 2)]
    have hval : D.framing (swarmW04EThinH (a := a) hs hs1 p) =
        D.extMap (euc2ProdToEuc4 ((p.1 : Euc 2), s • (p.2 : Euc 2))) := by
      rw [← D.extMap_eq]
      simp only [handleToEuc4, swarmW04EThinH, hw]
    exact hsub hmem (hval ▸ hpZ)
  · -- outer region: the first coordinate exceeds the bad radius `m`
    push Not at hx
    have hgt : (1 + m) / 2 < ‖(p.1 : Euc 2)‖ :=
      lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by rw [← ha_def]; exact hx)
    have hle := hmB _ hpZ
    have : ‖((swarmW04EThinH (a := a) hs hs1 p).1 : Euc 2)‖ = ‖(p.1 : Euc 2)‖ := rfl
    linarith

end Avoid

section CleanCore

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}

/-- The union of the `F'` cores is closed (local finiteness of the Casson family). -/
theorem swarmW04E_isClosed_coreUnion {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P δ) : IsClosed (⋃ i, Set.range (A.F i).core) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  refine LocallyFinite.isClosed_iUnion (A.FG_lf.subset fun j => ?_) fun j =>
    (isCompact_range (A.F j).core.continuous).isClosed
  rintro _ ⟨y, rfl⟩
  exact Or.inl ((A.F j).range_core_subset ⟨y, rfl⟩)

/-- **Clean core ⇒ the exact `whitney k` field.** Let `b_W` be a framed boundary typed for the full
Whitney obstacle and `D` a smooth framed disc on a boundary `b` with the same map, avoiding
`K ∪ ⋃ ∂`. If the CORE of `D` misses every `F'` core, there is `W : CInfFramedDisc b_W` with the
same core, thickening inside `D`'s, and `whitney_bij_fderiv` whenever `D` has it. -/
theorem swarmW04E_whitney_of_cleanCore {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P δ)
    (b_W : FramedDiskBoundary M (stage3WhitneyObstacle P A.F))
    {K₁ : Set M} (b : FramedDiskBoundary M K₁) (hmap : ∀ p, b_W.map p = b.map p)
    (hK₁ : K ∪ (⋃ i, Set.range (P.boundary i).map) ⊆ K₁)
    (D : CInfFramedDisc b)
    (hbij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hclean : ∀ (x : ClosedD2) (i : ι) (y : ClosedD2), D.core x ≠ (A.F i).core y) :
    ∃ W : CInfFramedDisc b_W,
      (∀ x : ClosedD2, W.core x = D.core x) ∧
      Set.range W.framing ⊆ Set.range D.framing ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (W.extMap (handleToEuc4 p)) ∘ W.extMap) (handleToEuc4 p))) := by
  set Z : Set M := ⋃ i, Set.range (A.F i).core
  have hZ : IsClosed Z := swarmW04E_isClosed_coreUnion A
  have hcore : ∀ x : ClosedD2, D.core x ∉ Z := fun x hx => by
    obtain ⟨i, y, hy⟩ := mem_iUnion.mp hx
    exact hclean x i y hy.symm
  have hb : ∀ p : attachingRegion, b.map p ∉ Z := fun p hp => by
    have hW := Set.disjoint_left.mp b_W.disjoint_obstacle ⟨p, hmap p⟩
    exact hW (Or.inr hp)
  obtain ⟨s, a, hs, hs1, ha, hdisj⟩ := swarmW04E_exists_thin_avoid D hZ hcore hb
  set D₁ := swarmW04EThinDisc D hs hs1 ha
  have hobs : Disjoint (Set.range D₁.framing) (stage3WhitneyObstacle P A.F) := by
    refine Disjoint.union_right ?_ hdisj
    exact (D.disjoint_K.mono_left (swarmW04EThinDisc_range_subset D hs hs1 ha)).mono_right hK₁
  refine ⟨swarmW04CReobstacle D₁ b_W hmap hobs, fun x => swarmW04EThinDisc_core D hs hs1 ha x,
    swarmW04EThinDisc_range_subset D hs hs1 ha, fun p => ?_⟩
  rw [swarmW04CReobstacle_extMap]
  exact swarmW04EThinDisc_bij D hs hs1 ha hbij p

/-- The four disc fields of the obligation (`whitney`, `whitney_small`, `whitney_bij_fderiv`,
`whitney_dp_open`, `whitney_finite_dp`) at the exact types, from a clean-core disc. -/
theorem swarmW04E_whitneyFields_of_cleanCore {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P δ) {δ_3 : ControlRadius}
    (b_W : FramedDiskBoundary M (stage3WhitneyObstacle P A.F))
    {K₁ : Set M} (b : FramedDiskBoundary M K₁) (hmap : ∀ p, b_W.map p = b.map p)
    (hK₁ : K ∪ (⋃ i, Set.range (P.boundary i).map) ⊆ K₁)
    (D : CInfFramedDisc b)
    (hbij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hsmall : HasControlDiameter r δ_3 (Set.range D.framing))
    (hdp : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y →
      (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2)
    (hfin : {pq : ClosedD2 × ClosedD2 | pq.1 ≠ pq.2 ∧ D.core pq.1 = D.core pq.2}.Finite)
    (hclean : ∀ (x : ClosedD2) (i : ι) (y : ClosedD2), D.core x ≠ (A.F i).core y) :
    ∃ W : CInfFramedDisc b_W,
      Set.range W.framing ⊆ Set.range D.framing ∧
      HasControlDiameter r δ_3 (Set.range W.framing) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (W.extMap (handleToEuc4 p)) ∘ W.extMap) (handleToEuc4 p))) ∧
      (∀ x y : ClosedD2, x ≠ y → W.core x = W.core y →
        (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2) ∧
      {pq : ClosedD2 × ClosedD2 | pq.1 ≠ pq.2 ∧ W.core pq.1 = W.core pq.2}.Finite := by
  obtain ⟨W, hcore, hrange, hWbij⟩ :=
    swarmW04E_whitney_of_cleanCore A b_W b hmap hK₁ D hbij hclean
  refine ⟨W, hrange, hsmall.mono hrange, hWbij, fun x y hne h => hdp x y hne ?_, ?_⟩
  · rw [← hcore, ← hcore]; exact h
  · refine hfin.subset fun pq hpq => ⟨hpq.1, ?_⟩
    rw [← hcore, ← hcore]; exact hpq.2

end CleanCore

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.swarmW04E_thin_bij
#print axioms Poincare4DModern.Core.swarmW04EThinDisc
#print axioms Poincare4DModern.Core.swarmW04EThinDisc_core
#print axioms Poincare4DModern.Core.swarmW04EThinDisc_bij
#print axioms Poincare4DModern.Core.swarmW04E_exists_thin_avoid
#print axioms Poincare4DModern.Core.swarmW04E_isClosed_coreUnion
#print axioms Poincare4DModern.Core.swarmW04E_whitney_of_cleanCore
#print axioms Poincare4DModern.Core.swarmW04E_whitneyFields_of_cleanCore
