import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_TowerDecomp4D
import Submission.P4D.OAI.DifferentialTopology.Handles.NewCap

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Module 2B: OAI Torus Transverse Annuli & Stage-6 Inner Contraction

Explicit 4D torus-handle transverse annulus geometry and Stage-6 inner framed-disk contraction
for OAI `FramedSurface` / `TowerStage`:
1. **Half-space separation (`p1bStep3_outletCoordinates_halfSpace`, `_first_pos`, `_second_neg`)**:
   `.first` exits into `w.re > 0`, `.second` exits into `w.re < 0`, `r.surface.image` lies at `w = 0`.
2. **Explicit Embedded Transverse Annulus (`p1bStep3_torusAnnulusMap`)**:
   In `thickenedTorus = twoTorus × ℂ`, avoids `twoTorus × {0}` and `u.swap`'s open exit, meets
   `u`'s exit sheet in a UNIQUE point `(θ = 1, φ = 0, z = 1 - ε)`, and matches exact parallel
   copies `z.2 = ±i (ε sin δ)` of `u.swap.outletCoordinates` along its two boundary circles
   `φ = ±(π - δ)`.
3. **Stage-6 Inner Framed Disk Contraction (`p1bStep3_stage6_innerContract`,
   `p1bStep3_framedDisk_uniformTube`)**:
   Contracts any `r₆ : TowerStage .partiallyCapped` into a smooth framed immersed disk inside
   any open neighborhood `U ⊇ r₆.interiorSupport`, with uniform normal-tube compactness.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — OAI Torus-Handle Half-Space Separation & Explicit Transverse Annulus -/

section TorusHandleTransverseAnnulus

lemma p1bStep3_outletCoordinates_halfSpace (u : TorusFactor) (z : ℂ) :
    (u.outletCoordinates (z, 0)).2 = toComplex (u.signedDistance (1 - ‖z‖)) 0 := by
  simp [TorusFactor.outletCoordinates]

lemma p1bStep3_outletCoordinates_first_pos {z : ℂ} (hz : ‖z‖ < 1) :
    0 < (TorusFactor.first.outletCoordinates (z, 0)).2.re := by
  rw [p1bStep3_outletCoordinates_halfSpace]; simp [TorusFactor.signedDistance]; linarith

lemma p1bStep3_outletCoordinates_second_neg {z : ℂ} (hz : ‖z‖ < 1) :
    (TorusFactor.second.outletCoordinates (z, 0)).2.re < 0 := by
  rw [p1bStep3_outletCoordinates_halfSpace]; simp [TorusFactor.signedDistance]; linarith

/-- Explicit `C^∞` embedded transverse annulus in `thickenedTorus = twoTorus × ℂ` around the
opposite circle `(p1bStep3_swapFactor u).coordinateCircle` at radius `ε > 0`. -/
def p1bStep3_torusAnnulusMap (u : TorusFactor) (ε : ℝ) (θ : unitCircle) (φ : ℝ) :
    thickenedTorus :=
  ((p1bStep3_swapFactor u).coordinateCircle θ,
    toComplex (u.signedDistance (ε * Real.cos φ)) (ε * Real.sin φ))

lemma p1bStep3_torusAnnulusMap_ne_zero (u : TorusFactor) {ε : ℝ} (hε : 0 < ε)
    (θ : unitCircle) (φ : ℝ) :
    (p1bStep3_torusAnnulusMap u ε θ φ).2 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [p1bStep3_torusAnnulusMap, toComplex_re, toComplex_im, Complex.zero_re, Complex.zero_im] at hre him
  have hcos : ε * Real.cos φ = 0 := by
    cases u <;> simp only [TorusFactor.signedDistance, neg_eq_zero] at hre <;> exact hre
  have hsq := Real.cos_sq_add_sin_sq φ
  have : ε ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) = 0 := by nlinarith
  rw [hsq, mul_one] at this
  exact (pow_pos hε 2).ne' this

/-- Elementary trig injectivity on `(-π, π)`. -/
private lemma eq_of_cos_sin_eq_Ioo {φ₁ φ₂ : ℝ}
    (h1 : -Real.pi < φ₁ ∧ φ₁ < Real.pi) (h2 : -Real.pi < φ₂ ∧ φ₂ < Real.pi)
    (hc : Real.cos φ₁ = Real.cos φ₂) (hs : Real.sin φ₁ = Real.sin φ₂) :
    φ₁ = φ₂ := by
  have hexp : Complex.exp ((φ₁ : ℂ) * Complex.I) = Complex.exp ((φ₂ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hk_real : φ₁ = φ₂ + k * (2 * Real.pi) := by
    have hmul := congrArg Complex.im hk
    simp [mul_assoc] at hmul; linarith
  have hk0 : k = 0 := by
    by_contra hkne
    rcases lt_or_gt_of_ne hkne with hklt | hkgt
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hklt
      nlinarith [Real.pi_pos]
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkgt
      nlinarith [Real.pi_pos]
  subst hk0; simp at hk_real; exact hk_real

/-- Injectivity of `p1bStep3_torusAnnulusMap` on `unitCircle × Icc (-(π - δ)) (π - δ)`. -/
lemma p1bStep3_torusAnnulusMap_injOn (u : TorusFactor) {ε δ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) :
    InjOn (fun p : unitCircle × ℝ => p1bStep3_torusAnnulusMap u ε p.1 p.2)
      (univ ×ˢ Icc (-(Real.pi - δ)) (Real.pi - δ)) := by
  rintro ⟨θ₁, φ₁⟩ ⟨_, hφ₁⟩ ⟨θ₂, φ₂⟩ ⟨_, hφ₂⟩ heq
  have hθ : θ₁ = θ₂ := (p1bStep3_swapFactor u).coordinateCircle_injective (congrArg Prod.fst heq)
  have h2 := congrArg Prod.snd heq
  have hre := congrArg Complex.re h2
  have him := congrArg Complex.im h2
  simp only [p1bStep3_torusAnnulusMap, toComplex_re, toComplex_im] at hre him
  have hcos : Real.cos φ₁ = Real.cos φ₂ :=
    mul_left_cancel₀ hε.ne' (u.injective_signedDistance hre)
  have hsin : Real.sin φ₁ = Real.sin φ₂ := mul_left_cancel₀ hε.ne' him
  exact Prod.ext hθ (eq_of_cos_sin_eq_Ioo ⟨by linarith [hφ₁.1], by linarith [hφ₁.2]⟩
    ⟨by linarith [hφ₂.1], by linarith [hφ₂.2]⟩ hcos hsin)

/-- `p1bStep3_torusAnnulusMap` avoids the entire open exit sheet of `p1bStep3_swapFactor u`
for `φ ∈ [-(π - δ), π - δ]`. -/
lemma p1bStep3_torusAnnulusMap_disjoint_swapExit (u : TorusFactor) {ε δ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ)
    (θ : unitCircle) {φ : ℝ} (hφ : φ ∈ Icc (-(Real.pi - δ)) (Real.pi - δ))
    {z : ℂ} (hz : ‖z‖ < 1) :
    p1bStep3_torusAnnulusMap u ε θ φ ≠ (p1bStep3_swapFactor u).outletCoordinates (z, 0) := by
  intro h
  have h2 := congrArg Prod.snd h
  have hre := congrArg Complex.re h2
  have him := congrArg Complex.im h2
  simp only [p1bStep3_torusAnnulusMap, p1bStep3_outletCoordinates_halfSpace, toComplex_re, toComplex_im] at hre him
  have hsin : Real.sin φ = 0 := (mul_eq_zero.mp him).resolve_left hε.ne'
  have hcos_neg : Real.cos φ < 0 := by
    have hneg : ε * Real.cos φ = -(1 - ‖z‖) := by
      cases u <;> simp [p1bStep3_swapFactor, TorusFactor.signedDistance] at hre ⊢ <;> linarith
    nlinarith
  have hcos_eq : Real.cos φ = -1 := by nlinarith [Real.cos_sq_add_sin_sq φ]
  have hpi : |φ| < Real.pi := abs_lt.mpr ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  rcases le_total 0 φ with h0 | h0
  · have hlt : φ < Real.pi := (abs_lt.mp hpi).2
    have hstrict := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨h0, le_of_lt hlt⟩)
      (Set.mem_Icc.mpr ⟨Real.pi_pos.le, le_rfl⟩) hlt
    rw [Real.cos_pi] at hstrict; linarith
  · have hgt : -Real.pi < φ := (abs_lt.mp hpi).1
    have hstrict := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩)
      (Set.mem_Icc.mpr ⟨Real.pi_pos.le, le_rfl⟩) (show -φ < Real.pi by linarith)
    rw [Real.cos_neg, Real.cos_pi] at hstrict; linarith

/-- `p1bStep3_torusAnnulusMap` meets `u`'s exit sheet `u.outletCoordinates (z, 0)` (`‖z‖ < 1`)
at the **UNIQUE** point `(θ = 1, φ = 0, z = (1 - ε : ℂ))`! -/
lemma p1bStep3_torusAnnulusMap_unique_hit (u : TorusFactor) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (θ : unitCircle) {φ : ℝ} (hφ : φ ∈ Icc (-(Real.pi - δ)) (Real.pi - δ))
    {z : ℂ} (hz : ‖z‖ < 1) :
    p1bStep3_torusAnnulusMap u ε θ φ = u.outletCoordinates (z, 0) ↔
      θ = 1 ∧ φ = 0 ∧ z = ((1 - ε : ℝ) : ℂ) := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [p1bStep3_torusAnnulusMap, TorusFactor.outletCoordinates, Complex.zero_re,
      circleParam_zero] at h1 h2
    have ⟨hθ1, hrad1⟩ := TorusFactor.coordinateCircle_intersection (p1bStep3_swapFactor_ne u)
      (show (p1bStep3_swapFactor u).coordinateCircle θ = u.coordinateCircle (radialDirection z) from h1)
    have hre := congrArg Complex.re h2
    have him := congrArg Complex.im h2
    simp only [toComplex_re, toComplex_im, Complex.zero_im] at hre him
    have hsin : Real.sin φ = 0 := (mul_eq_zero.mp him).resolve_left hε0.ne'
    have hcos_eq : ε * Real.cos φ = 1 - ‖z‖ := u.injective_signedDistance hre
    have hcos_pos : 0 < Real.cos φ := by nlinarith
    have hcos_1 : Real.cos φ = 1 := by nlinarith [Real.cos_sq_add_sin_sq φ]
    have hφ0 : φ = 0 :=
      eq_of_cos_sin_eq_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
        ⟨by linarith [Real.pi_pos], Real.pi_pos⟩ (by simpa using hcos_1) (by simpa using hsin)
    have hnorm : ‖z‖ = 1 - ε := by rw [hφ0, Real.cos_zero, mul_one] at hcos_eq; linarith
    have hscale : ‖z‖ • (radialDirection z).val = z := scale_radialDirection z
    rw [hrad1, hnorm] at hscale
    have hz_eq : z = ((1 - ε : ℝ) : ℂ) := by
      have : ((1 - ε : ℝ) : ℂ) = (1 - ε) • (1 : unitCircle).val := by simp [Complex.real_smul]
      rw [this, ← hscale]
    exact ⟨hθ1, hφ0, hz_eq⟩
  · rintro ⟨rfl, rfl, rfl⟩
    have hpos : 0 < 1 - ε := by linarith
    have hnorm : ‖((1 - ε : ℝ) : ℂ)‖ = 1 - ε := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    have hrad : radialDirection ((1 - ε : ℝ) : ℂ) = 1 := by
      apply Subtype.ext
      have hsc : ‖((1 - ε : ℝ) : ℂ)‖ • (radialDirection ((1 - ε : ℝ) : ℂ)).val = ((1 - ε : ℝ) : ℂ) :=
        scale_radialDirection _
      rw [hnorm] at hsc
      have hmul : ((1 - ε : ℝ) : ℂ) * (radialDirection ((1 - ε : ℝ) : ℂ)).val = ((1 - ε : ℝ) : ℂ) * 1 := by
        rw [mul_one, ← Complex.real_smul]; exact hsc
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne') hmul
    apply Prod.ext
    · change (p1bStep3_swapFactor u).coordinateCircle 1 =
        u.permute (radialDirection ((1 - ε : ℝ) : ℂ), circleParam 0)
      rw [hrad, circleParam_zero]
      cases u <;> rfl
    · have hnorm' : ‖(1 : ℂ) - (ε : ℂ)‖ = 1 - ε := by
        simpa [Complex.ofReal_sub, Complex.ofReal_one] using hnorm
      simp [p1bStep3_torusAnnulusMap, TorusFactor.outletCoordinates, hnorm']

/-- Exact boundary matching at `φ = ±(π - δ)`: both boundary circles of `p1bStep3_torusAnnulusMap`
lie on the parallel normal pushoffs `z.2 = ±i (ε sin δ)` of `(p1bStep3_swapFactor u).outletCoordinates`! -/
lemma p1bStep3_torusAnnulusMap_boundary_eq (u : TorusFactor) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ2 : δ < Real.pi / 2)
    (θ : unitCircle) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let r_bdy : ℝ := 1 - ε * Real.cos δ
    p1bStep3_torusAnnulusMap u ε θ (s * (Real.pi - δ)) =
      (p1bStep3_swapFactor u).outletCoordinates (r_bdy • θ.val, toComplex 0 (s * (ε * Real.sin δ))) := by
  intro r_bdy
  have hcos_pos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ2⟩
  have hcos_le : Real.cos δ ≤ 1 := Real.cos_le_one δ
  have hr_pos : 0 < r_bdy := by dsimp only [r_bdy]; nlinarith
  have hθ_norm : ‖θ.val‖ = 1 := mem_sphere_zero_iff_norm.mp θ.prop
  have hr_norm : ‖r_bdy • θ.val‖ = r_bdy := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hθ_norm, mul_one]
  have hrad : radialDirection (r_bdy • θ.val) = θ := by
    apply Subtype.ext
    have hsc : ‖r_bdy • θ.val‖ • (radialDirection (r_bdy • θ.val)).val = r_bdy • θ.val :=
      scale_radialDirection _
    rw [hr_norm] at hsc
    have hmul : (r_bdy : ℂ) * (radialDirection (r_bdy • θ.val)).val = (r_bdy : ℂ) * θ.val := by
      rw [← Complex.real_smul, ← Complex.real_smul]; exact hsc
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne') hmul
  have hcos_bdy : Real.cos (s * (Real.pi - δ)) = -Real.cos δ := by
    rcases hs with rfl | rfl <;> simp
  have hsin_bdy : Real.sin (s * (Real.pi - δ)) = s * Real.sin δ := by
    rcases hs with rfl | rfl <;> simp
  apply Prod.ext
  · change (p1bStep3_swapFactor u).coordinateCircle θ =
      (p1bStep3_swapFactor u).permute (radialDirection (r_bdy • θ.val), circleParam 0)
    rw [hrad, circleParam_zero]; rfl
  · simp only [p1bStep3_torusAnnulusMap, TorusFactor.outletCoordinates, toComplex_re, toComplex_im,
      hr_norm, hcos_bdy, hsin_bdy]
    congr 1
    · dsimp only [r_bdy]
      cases u <;> simp [p1bStep3_swapFactor, TorusFactor.signedDistance]
    · ring

end TorusHandleTransverseAnnulus

/-! ## Section 2 — Stage-6 Inner Framed Disk Contraction Inside `T6.W ⊆ H5.U k` -/

section Stage6InnerContract

/-- **Stage-6 Inner Framed Disk Contraction (`p1bStep3_stage6_innerContract`)**:
For ANY Stage-6 `r₆ : TowerStage .partiallyCapped` and ANY open neighborhood
`U ⊇ r₆.interiorSupport`, contracts `r₆` (using its own embedded `.first` caps inside `U`,
zero external `cap7` needed!) into a smooth framed immersed disk `d : ambientSelfMap` with
exact `SameBoundaryGerm d r₆.surface.attachingBoundary.chart` and `FramedDisk d U`! -/
theorem p1bStep3_stage6_innerContract (r₆ : TowerStage .partiallyCapped)
    {U : Set complexTwoSpace} (hUo : IsOpen U) (hU : r₆.interiorSupport ⊆ U) :
    ∃ d : ambientSelfMap,
      SameBoundaryGerm d r₆.surface.attachingBoundary.chart ∧
      FramedDisk d U :=
  (Tower.singleStage_ok r₆).exists_framedDisk (Tower.singleStage_hasLevels r₆) (by simp)
    (Tower.singleStage_interiorSupport r₆ ▸ hU) hUo

/-- Uniform normal-tube compactness lemma for any `FramedDisk d U`: for every `r_in ∈ (0, 1)`,
there exists `ρ > 0` such that `d` is a local diffeomorphism on `closedBall 0 r_in ×ˢ closedBall 0 ρ`
and maps it strictly inside `U`. -/
theorem p1bStep3_framedDisk_uniformTube {d : ambientSelfMap} {U : Set complexTwoSpace}
    (hUo : IsOpen U) (hd : FramedDisk d U) {r_in : ℝ} (hr1 : r_in < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ z ∈ closedBall (0 : ℂ) r_in ×ˢ closedBall (0 : ℂ) ρ, LocalDiffeoAt d z ∧ d z ∈ U) := by
  have hK_cpt : IsCompact (closedBall (0 : ℂ) r_in ×ˢ ({(0 : ℂ)} : Set ℂ)) :=
    (isCompact_closedBall (0 : ℂ) r_in).prod isCompact_singleton
  have hAt : ∀ z ∈ closedBall (0 : ℂ) r_in ×ˢ ({(0 : ℂ)} : Set ℂ),
      ∀ᶠ w in 𝓝 z, LocalDiffeoAt d w ∧ d w ∈ U := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    have hv0 : v = 0 := hv; subst hv0
    have hu1 : u ∈ closedUnitDisk :=
      mem_closedUnitDisk_iff.mpr ((mem_closedBall_zero_iff.mp hu).trans hr1.le)
    have hld : LocalDiffeoAt d (u, 0) := hd.localDiffeoAt (u, 0) ⟨hu1, rfl⟩
    have hin : d (u, 0) ∈ U := hd.image u ((mem_closedBall_zero_iff.mp hu).trans_lt hr1)
    exact hld.near.and (hld.smoothAt.continuousAt.eventually (hUo.mem_nhds hin))
  let Good : Set complexTwoSpace := {w | LocalDiffeoAt d w ∧ d w ∈ U}
  have hNhds : Good ∈ 𝓝ˢ (closedBall (0 : ℂ) r_in ×ˢ ({(0 : ℂ)} : Set ℂ)) :=
    mem_nhdsSet_iff_forall.mpr hAt
  obtain ⟨O, hOo, hKO, hOG⟩ := _root_.mem_nhdsSet_iff_exists.mp hNhds
  obtain ⟨η, hη0, hThick⟩ := hK_cpt.exists_thickening_subset_open hOo hKO
  refine ⟨η / 2, by positivity, fun z hz => hOG (hThick (Metric.mem_thickening_iff.mpr ?_))⟩
  refine ⟨(z.1, 0), ⟨hz.1, rfl⟩, ?_⟩
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  have : dist z.2 (0 : ℂ) ≤ η / 2 := mem_closedBall.mp hz.2
  linarith

end Stage6InnerContract

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_torusAnnulusMap_injOn
#print axioms Poincare4DModern.Core.p1bStep3_torusAnnulusMap_disjoint_swapExit
#print axioms Poincare4DModern.Core.p1bStep3_torusAnnulusMap_unique_hit
#print axioms Poincare4DModern.Core.p1bStep3_torusAnnulusMap_boundary_eq
#print axioms Poincare4DModern.Core.p1bStep3_stage6_innerContract
#print axioms Poincare4DModern.Core.p1bStep3_framedDisk_uniformTube
