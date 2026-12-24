import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Decomposition.USC
import Submission.P4D.Poincare4DModern.Decomposition.BingShrinking
import Submission.P4D.Poincare4DModern.Decomposition.RecursivelyStarlike
import Submission.P4D.Poincare4DModern.Decomposition.BallToBall
import Submission.P4D.Poincare4DModern.Core.RedBloodCell
import Submission.P4D.Poincare4DModern.Core.CollarAdding
import Submission.P4D.Poincare4DModern.Core.DesignQuotient
import Submission.P4D.Poincare4DModern.Core.CantorDesignCombinatorics
import Submission.P4D.Poincare4DModern.Core.SkyscraperDesignGeometry
import Submission.P4D.Poincare4DModern.Core.SmoothDETInterface

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Skyscrapers Are Standard (BKKPR Theorem 27.1 & Chapter 28.6)

This module assembles the full verified Layer B + Part IV stack to prove **BKKPR Theorem 27.1**
(*Every skyscraper is homeomorphic to the standard 2-handle `D² × D²` relative to its attaching
region `S¹ × D²`*) and connects it directly to `SmoothDETInterface.EmbeddedSkyscraper.IsStandard`:

1. **Part 1 — Standard 2-Handle Geometry & The α-Shrink Theorem (BKKPR Proposition 28.21)**:
   - Identifies `StandardHandleH := ClosedUnitBall 2 × ClosedUnitBall 2` with `StandardHandle`
     (`standardHandleH_homeomorph_standardHandle`) and constructs an explicit boundary-preserving
     homeomorphism `handleToBall4 : StandardHandleH ≃ₜ Ball4` extending to
     `handleCollar_homeomorph_ball4 : AttachCollar StandardHandleH HandleBoundary Subtype.val ≃ₜ Ball4`.
   - Defines `SkyscraperDesignPackage S` encoding the closed design `Ψ : Design_S ≃ₜ Design_H`,
     the red-blood-cell holes⁺ decomposition `H_plus` (H1), the null gaps⁺ decomposition `G_plus`
     in compatible bijection `Φ_el` with `H_plus` (H2), local avoidance of `H_plus` (H3), and
     the collar-adding witness `AttachCollar S ∂S Subtype.val ≃ₜ Ball4` (H4).
   - Proves **`alpha_shrink_skyscraper`** via `RedBloodCell.null_redBloodCell_decomposition_shrinks`
     and **`common_quotient_homeo_ball4`** via `SkyscraperDesignGeometry.holes_gaps_common_quotient`
     and `CollarAdding.prodDiscs_homeomorph_ball4`.

2. **Part 2 — The β-Shrink Theorem via Collar Adding + Ball-to-Ball (BKKPR §28.6.3,
   Lemmas 28.24–28.25)**:
   - Proves **`lemma_28_24_nullity_in_ball4`** via `isNullCollection_image_of_homeomorph`
     (BKKPR Lemma 28.22), transporting nullity of `G_plus` in `S` to `G_col` in
     `AttachCollar S ∂S Subtype.val` and to `Ball4`.
   - Proves **`lemma_28_25_nowhereDense_singularImage`** via
     `isNowhereDense_elementsImage_of_local_avoidance` (BKKPR Proposition 28.23), transporting
     nowhere-density of the singular image across the common quotient and the external collar
     into `Ball4`.
   - Constructs the BKKPR (28.9)–(28.10) map `f : Ball4 → Ball4`, invokes
     `BallToBall.ball_to_ball_theorem_4d` to prove **`beta_shrink_collared_skyscraper`**, and
     restricts back to `S` via `DesignQuotient.restrict_homeomorph_of_range_image` to obtain
     **`beta_shrink_skyscraper`**.

3. **Part 3 — BKKPR Theorem 27.1 (`skyscraper_standard_theorem_27_1`) & Smooth DET Bridge**:
   - Combines `alpha_shrink_skyscraper`, `holes_gaps_common_quotient`, and `beta_shrink_skyscraper`
     to construct `e : S ≃ₜ StandardHandle` restricting to the identity on `S¹ × D²`, agreeing
     with `Ψ` on the attaching collar `c₋(∂₋S × [0, 1]) ∪ ∂S`, and mapping `S \ ∂S` onto
     `handleInterior`.
   - Proves **`embeddedSkyscraper_isStandard_of_design`** and
     **`controlledDETOutput_of_design_skyscrapers`**, plugging directly into
     `SmoothDETInterface.controlledDETOutput_of_standard_skyscrapers`.
-/

set_option autoImplicit false

noncomputable section

open scoped Topology Manifold ContDiff
open Set Metric Topology Poincare4DModern.Decomposition

namespace Poincare4DModern.Core

/-! ## Section 1: Standard 2-Handle Geometry and Boundary-Preserving Identification with `Ball4` -/

/-- The standard 4-dimensional 2-handle `D² × D²` matching `RedBloodCell.lean` and
`CollarAdding.lean`. -/
abbrev StandardHandleH := ClosedUnitBall 2 × ClosedUnitBall 2

/-- Definitional identification between `StandardHandleH = ClosedUnitBall 2 × ClosedUnitBall 2`
and `DiscEmbeddingInterface.StandardHandle = ClosedD2 × ClosedD2`. -/
def standardHandleH_homeomorph_standardHandle : StandardHandleH ≃ₜ StandardHandle :=
  Homeomorph.refl _

lemma attachingRegion_eq_attachingBoundaryH :
    (attachingRegion : Set StandardHandleH) = attachingBoundaryH := by
  ext p
  simp only [attachingRegion, attachingBoundaryH, BoundaryS1, mem_ofPred_eq,
    mem_sphere_zero_iff_norm]

/-- Canonical homeomorphism between `DiscEmbeddingInterface.attachingRegion` and
`SkyscraperDesignGeometry.attachingBoundaryH`. -/
def attachingRegionEquivH : attachingRegion ≃ₜ attachingBoundaryH :=
  Homeomorph.setCongr attachingRegion_eq_attachingBoundaryH

private lemma setCongr_coe {X : Type*} [TopologicalSpace X] {s t : Set X} (h : s = t) (p : s) :
    ((Homeomorph.setCongr h p : t) : X) = p.1 := rfl

@[simp] lemma attachingRegionEquivH_coe (p : attachingRegion) :
    (attachingRegionEquivH p : StandardHandleH) = p.1 :=
  setCongr_coe attachingRegion_eq_attachingBoundaryH p

lemma attachingBoundaryH_subset_handleBoundary : attachingBoundaryH ⊆ HandleBoundary := by
  intro p hp
  left
  rw [UnitSphere, mem_sphere_zero_iff_norm]
  exact hp

lemma attachingRegion_subset_handleBoundary :
    (attachingRegion : Set StandardHandleH) ⊆ HandleBoundary := by
  rw [attachingRegion_eq_attachingBoundaryH]
  exact attachingBoundaryH_subset_handleBoundary

lemma handleBoundary_eq_union :
    HandleBoundary = attachingBoundaryH ∪ verticalBoundaryH := by
  ext p
  simp only [HandleBoundary, attachingBoundaryH, verticalBoundaryH, UnitSphere,
    mem_union, mem_ofPred_eq, mem_sphere_zero_iff_norm]

lemma handleInterior_eq_compl_handleBoundary :
    (handleInterior : Set StandardHandleH) = HandleBoundaryᶜ := by
  ext p
  simp only [handleInterior, HandleBoundary, OpenD2, UnitSphere, mem_compl_iff, mem_ofPred_eq,
    mem_ball_zero_iff, mem_sphere_zero_iff_norm, not_or]
  have h1 : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  have h2 : ‖(p.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨ne_of_lt ha, ne_of_lt hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨lt_of_le_of_ne h1 ha, lt_of_le_of_ne h2 hb⟩

/-- The attaching collar `C₋(∂₋H × [0, 1]) ⊆ StandardHandleH`. -/
def attachingCollarH : Set StandardHandleH :=
  Set.range (Function.uncurry collarMinus)

lemma isClosed_attachingCollarH : IsClosed attachingCollarH := by
  have : CompactSpace attachingBoundaryH :=
    isCompact_iff_compactSpace.mp isClosed_attachingBoundaryH.isCompact
  exact (isCompact_range collarMinus_isEmbedding.continuous).isClosed

lemma attachingBoundaryH_subset_attachingCollarH : attachingBoundaryH ⊆ attachingCollarH := by
  intro p hp
  exact ⟨(⟨p, hp⟩, 0), collarMinus_zero ⟨p, hp⟩⟩

lemma range_sphereToBall4_eq_ballBdry :
    Set.range sphereToBall4 = BallBdry 4 := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact u.2
  · intro hx
    exact ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩

/-! ### Explicit Boundary-Preserving Radial Homeomorphism `StandardHandleH ≃ₜ Ball4` -/

section HandleToBall4

private def splitToEuc4 (p : Euc 2 × Euc 2) : Euc 4 :=
  mkEuc4 (p.1 0) (p.1 1) (p.2 0) (p.2 1)

private def euc4ToSplit (x : Euc 4) : Euc 2 × Euc 2 :=
  (mkEuc2 (x 0) (x 1), mkEuc2 (x 2) (x 3))

private lemma euc4ToSplit_splitToEuc4 (p : Euc 2 × Euc 2) :
    euc4ToSplit (splitToEuc4 p) = p := by
  ext i
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl

private lemma splitToEuc4_euc4ToSplit (x : Euc 4) :
    splitToEuc4 (euc4ToSplit x) = x := by
  ext i
  fin_cases i <;> rfl

private lemma splitToEuc4_smul (c : ℝ) (p : Euc 2 × Euc 2) :
    splitToEuc4 (c • p) = c • splitToEuc4 p := by
  ext i
  fin_cases i <;> rfl

private lemma euc4ToSplit_smul (c : ℝ) (x : Euc 4) :
    euc4ToSplit (c • x) = c • euc4ToSplit x := by
  ext i
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl

private lemma norm_sq_splitToEuc4 (p : Euc 2 × Euc 2) :
    ‖splitToEuc4 p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  rw [norm_sq_eq_rXY_sq_add_sZW_sq, rXY_sq, sZW_sq, euc2_norm_sq, euc2_norm_sq]
  rfl

private lemma norm_splitToEuc4_ge_max (p : Euc 2 × Euc 2) :
    max ‖p.1‖ ‖p.2‖ ≤ ‖splitToEuc4 p‖ := by
  refine max_le ?_ ?_
  · have h1 : ‖p.1‖ ^ 2 ≤ ‖splitToEuc4 p‖ ^ 2 := by
      rw [norm_sq_splitToEuc4]; nlinarith [sq_nonneg ‖p.2‖]
    nlinarith [norm_nonneg p.1, norm_nonneg (splitToEuc4 p)]
  · have h2 : ‖p.2‖ ^ 2 ≤ ‖splitToEuc4 p‖ ^ 2 := by
      rw [norm_sq_splitToEuc4]; nlinarith [sq_nonneg ‖p.1‖]
    nlinarith [norm_nonneg p.2, norm_nonneg (splitToEuc4 p)]

private lemma continuous_splitToEuc4 : Continuous splitToEuc4 := by
  have h : Continuous (fun p : Euc 2 × Euc 2 => ![p.1 0, p.1 1, p.2 0, p.2 1]) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_fst
    · exact (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_fst
    · exact (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd
    · exact (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp h

private lemma continuous_euc4ToSplit : Continuous euc4ToSplit := by
  refine Continuous.prodMk ?_ ?_
  · have h : Continuous (fun x : Euc 4 => ![x 0, x 1]) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact (EuclideanSpace.proj (0 : Fin 4)).continuous
      · exact (EuclideanSpace.proj (1 : Fin 4)).continuous
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp h
  · have h : Continuous (fun x : Euc 4 => ![x 2, x 3]) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact (EuclideanSpace.proj (2 : Fin 4)).continuous
      · exact (EuclideanSpace.proj (3 : Fin 4)).continuous
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp h

private def radialToBall4Map (p : Euc 2 × Euc 2) : Euc 4 :=
  if p = 0 then 0 else (max ‖p.1‖ ‖p.2‖ / ‖splitToEuc4 p‖) • splitToEuc4 p

private def radialFromBall4Map (x : Euc 4) : Euc 2 × Euc 2 :=
  if x = 0 then 0 else (‖x‖ / max ‖(euc4ToSplit x).1‖ ‖(euc4ToSplit x).2‖) • euc4ToSplit x

private lemma max_norm_pos_of_ne_zero {p : Euc 2 × Euc 2} (hp : p ≠ 0) :
    0 < max ‖p.1‖ ‖p.2‖ := by
  by_contra hle
  push Not at hle
  have h1 : p.1 = 0 := norm_le_zero_iff.mp (le_trans (le_max_left _ _) hle)
  have h2 : p.2 = 0 := norm_le_zero_iff.mp (le_trans (le_max_right _ _) hle)
  exact hp (Prod.ext h1 h2)

private lemma norm_radialToBall4Map (p : Euc 2 × Euc 2) :
    ‖radialToBall4Map p‖ = max ‖p.1‖ ‖p.2‖ := by
  unfold radialToBall4Map
  split_ifs with hp
  · subst hp; simp
  · have hm := max_norm_pos_of_ne_zero hp
    have hn : 0 < ‖splitToEuc4 p‖ := lt_of_lt_of_le hm (norm_splitToEuc4_ge_max p)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hm hn), div_mul_cancel₀ _ hn.ne']

private lemma max_norm_radialFromBall4Map (x : Euc 4) :
    max ‖(radialFromBall4Map x).1‖ ‖(radialFromBall4Map x).2‖ = ‖x‖ := by
  unfold radialFromBall4Map
  split_ifs with hx
  · subst hx; simp
  · have hp : euc4ToSplit x ≠ 0 := fun h0 => hx (by
      rw [← splitToEuc4_euc4ToSplit x, h0]
      ext i; fin_cases i <;> rfl)
    have hm := max_norm_pos_of_ne_zero hp
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hc : 0 < ‖x‖ / max ‖(euc4ToSplit x).1‖ ‖(euc4ToSplit x).2‖ := div_pos hxpos hm
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
      ← mul_max_of_nonneg _ _ hc.le, div_mul_cancel₀ _ hm.ne']

/-- Explicit radial homeomorphism `StandardHandleH ≃ₜ Ball4` preserving the Euclidean/max-norm
radius `‖handleToBall4 p‖ = max ‖p.1‖ ‖p.2‖` and therefore identifying `HandleBoundary` with
`BallBdry 4`. -/
def handleToBall4 : StandardHandleH ≃ₜ Ball4 where
  toFun p := ⟨radialToBall4Map (p.1.1, p.2.1), by
    rw [mem_closedBall_zero_iff, norm_radialToBall4Map]
    exact max_le (mem_closedBall_zero_iff.mp p.1.2) (mem_closedBall_zero_iff.mp p.2.2)⟩
  invFun x :=
    (⟨(radialFromBall4Map x.1).1, by
        rw [mem_closedBall_zero_iff]
        exact le_trans (le_max_left _ _)
          ((max_norm_radialFromBall4Map x.1).symm ▸ mem_closedBall_zero_iff.mp x.2)⟩,
     ⟨(radialFromBall4Map x.1).2, by
        rw [mem_closedBall_zero_iff]
        exact le_trans (le_max_right _ _)
          ((max_norm_radialFromBall4Map x.1).symm ▸ mem_closedBall_zero_iff.mp x.2)⟩)
  left_inv p := by
    have hgf : radialFromBall4Map (radialToBall4Map (p.1.1, p.2.1)) = (p.1.1, p.2.1) := by
      set q : Euc 2 × Euc 2 := (p.1.1, p.2.1)
      by_cases hq : q = 0
      · rw [hq]; simp [radialToBall4Map, radialFromBall4Map]
      · have hm := max_norm_pos_of_ne_zero hq
        have hn : 0 < ‖splitToEuc4 q‖ := lt_of_lt_of_le hm (norm_splitToEuc4_ge_max q)
        have hfp_ne : radialToBall4Map q ≠ 0 := by
          intro h0
          have := norm_radialToBall4Map q
          rw [h0, norm_zero] at this
          linarith
        have hc : 0 < max ‖q.1‖ ‖q.2‖ / ‖splitToEuc4 q‖ := div_pos hm hn
        have he : euc4ToSplit (radialToBall4Map q) = (max ‖q.1‖ ‖q.2‖ / ‖splitToEuc4 q‖) • q := by
          unfold radialToBall4Map
          rw [ite_eq_right hq, euc4ToSplit_smul, euc4ToSplit_splitToEuc4]
        unfold radialFromBall4Map
        rw [ite_eq_right hfp_ne, norm_radialToBall4Map q, he]
        simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
          ← mul_max_of_nonneg _ _ hc.le, smul_smul]
        have hscal : max ‖q.1‖ ‖q.2‖ / (max ‖q.1‖ ‖q.2‖ / ‖splitToEuc4 q‖ * max ‖q.1‖ ‖q.2‖) *
            (max ‖q.1‖ ‖q.2‖ / ‖splitToEuc4 q‖) = 1 := by
          field_simp [hm.ne', hn.ne']
        rw [hscal, one_smul]
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hgf)) (Subtype.ext (congrArg Prod.snd hgf))
  right_inv x := by
    apply Subtype.ext
    change radialToBall4Map (radialFromBall4Map x.1) = x.1
    by_cases hx : x.1 = 0
    · simp [hx, radialToBall4Map, radialFromBall4Map]
    · have hp : euc4ToSplit x.1 ≠ 0 := fun h0 => hx (by
        rw [← splitToEuc4_euc4ToSplit x.1, h0]
        ext i; fin_cases i <;> rfl)
      have hm := max_norm_pos_of_ne_zero hp
      have hxpos : 0 < ‖x.1‖ := norm_pos_iff.mpr hx
      have hc : 0 < ‖x.1‖ / max ‖(euc4ToSplit x.1).1‖ ‖(euc4ToSplit x.1).2‖ := div_pos hxpos hm
      have hgx_ne : radialFromBall4Map x.1 ≠ 0 := by
        intro h0
        have := max_norm_radialFromBall4Map x.1
        rw [h0] at this
        simp only [Prod.fst_zero, Prod.snd_zero, norm_zero, max_self] at this
        exact hx (norm_eq_zero.mp this.symm)
      have hpe : splitToEuc4 (radialFromBall4Map x.1) =
          (‖x.1‖ / max ‖(euc4ToSplit x.1).1‖ ‖(euc4ToSplit x.1).2‖) • x.1 := by
        unfold radialFromBall4Map
        rw [ite_eq_right hx, splitToEuc4_smul, splitToEuc4_euc4ToSplit]
      unfold radialToBall4Map
      rw [ite_eq_right hgx_ne, max_norm_radialFromBall4Map x.1, hpe, norm_smul,
        Real.norm_eq_abs, abs_of_pos hc, smul_smul]
      have hscal : ‖x.1‖ / (‖x.1‖ / max ‖(euc4ToSplit x.1).1‖ ‖(euc4ToSplit x.1).2‖ * ‖x.1‖) *
          (‖x.1‖ / max ‖(euc4ToSplit x.1).1‖ ‖(euc4ToSplit x.1).2‖) = 1 := by
        field_simp [hm.ne', hxpos.ne']
      rw [hscal, one_smul]
  continuous_toFun := by
    have hf_cont : Continuous radialToBall4Map := by
      rw [continuous_iff_continuousAt]
      intro p
      by_cases hp : p = 0
      · subst hp
        rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨ε, hε, fun q hq => ?_⟩
        have hq' : max ‖q.1‖ ‖q.2‖ < ε := by
          rw [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, dist_zero_right, dist_zero_right] at hq
          exact hq
        have h0 : radialToBall4Map 0 = 0 := by simp [radialToBall4Map]
        rw [h0, dist_zero_right, norm_radialToBall4Map q]
        exact hq'
      · have hn : 0 < ‖splitToEuc4 p‖ :=
          lt_of_lt_of_le (max_norm_pos_of_ne_zero hp) (norm_splitToEuc4_ge_max p)
        have hsc : ContinuousAt (fun q : Euc 2 × Euc 2 => max ‖q.1‖ ‖q.2‖ / ‖splitToEuc4 q‖) p :=
          ((continuous_norm.comp continuous_fst).continuousAt.max
            (continuous_norm.comp continuous_snd).continuousAt).div
            (continuous_norm.comp continuous_splitToEuc4).continuousAt hn.ne'
        have hcont : ContinuousAt
            (fun q : Euc 2 × Euc 2 => (max ‖q.1‖ ‖q.2‖ / ‖splitToEuc4 q‖) • splitToEuc4 q) p :=
          hsc.smul continuous_splitToEuc4.continuousAt
        refine hcont.congr ?_
        filter_upwards [isOpen_ne.mem_nhds hp] with q hq
        simp [radialToBall4Map, hq]
    exact continuous_induced_rng.mpr
      (hf_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)))
  continuous_invFun := by
    have hg_cont : Continuous radialFromBall4Map := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x = 0
      · subst hx
        rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨ε, hε, fun y hy => ?_⟩
        have hy' : ‖y‖ < ε := by simpa [dist_zero_right] using hy
        have h0 : radialFromBall4Map 0 = 0 := by simp [radialFromBall4Map]
        have hgy : dist (radialFromBall4Map y) 0 =
            max ‖(radialFromBall4Map y).1‖ ‖(radialFromBall4Map y).2‖ := by
          rw [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, dist_zero_right, dist_zero_right]
        rw [h0, hgy, max_norm_radialFromBall4Map y]
        exact hy'
      · have hp : euc4ToSplit x ≠ 0 := fun h0 => hx (by
          rw [← splitToEuc4_euc4ToSplit x, h0]
          ext i; fin_cases i <;> rfl)
        have hsc : ContinuousAt
            (fun y : Euc 4 => ‖y‖ / max ‖(euc4ToSplit y).1‖ ‖(euc4ToSplit y).2‖) x :=
          continuous_norm.continuousAt.div
            ((continuous_norm.comp (continuous_fst.comp continuous_euc4ToSplit)).continuousAt.max
              (continuous_norm.comp (continuous_snd.comp continuous_euc4ToSplit)).continuousAt)
            (max_norm_pos_of_ne_zero hp).ne'
        have hcont : ContinuousAt
            (fun y : Euc 4 =>
              (‖y‖ / max ‖(euc4ToSplit y).1‖ ‖(euc4ToSplit y).2‖) • euc4ToSplit y) x :=
          hsc.smul continuous_euc4ToSplit.continuousAt
        refine hcont.congr ?_
        filter_upwards [isOpen_ne.mem_nhds hx] with y hy
        simp [radialFromBall4Map, hy]
    refine Continuous.prodMk ?_ ?_
    · exact continuous_induced_rng.mpr (continuous_fst.comp (hg_cont.comp continuous_subtype_val))
    · exact continuous_induced_rng.mpr (continuous_snd.comp (hg_cont.comp continuous_subtype_val))

lemma norm_handleToBall4 (p : StandardHandleH) :
    ‖(handleToBall4 p : Euc 4)‖ = max ‖p.1.1‖ ‖p.2.1‖ :=
  norm_radialToBall4Map (p.1.1, p.2.1)

lemma handleToBall4_mem_ballBdry_iff (p : StandardHandleH) :
    handleToBall4 p ∈ BallBdry 4 ↔ p ∈ HandleBoundary := by
  rw [mem_ballBdry_iff, norm_handleToBall4]
  have h1 : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  have h2 : ‖(p.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
  simp only [HandleBoundary, UnitSphere, mem_ofPred_eq, mem_sphere_zero_iff_norm]
  constructor
  · intro hmax
    rcases le_total ‖p.1.1‖ ‖p.2.1‖ with hle | hle
    · right; rwa [max_eq_right hle] at hmax
    · left; rwa [max_eq_left hle] at hmax
  · rintro (h | h)
    · rw [h, max_eq_left h2]
    · rw [h, max_eq_right h1]

/-- Boundary restriction of `handleToBall4`: `∂(D² × D²) ≃ₜ S³`. -/
def handleBoundaryHomeoUnitSphere4 : HandleBoundary ≃ₜ UnitSphere 4 := by
  haveI : CompactSpace HandleBoundary :=
    isCompact_iff_compactSpace.mp isClosed_handleBoundary.isCompact
  let toFun : HandleBoundary → UnitSphere 4 := fun p =>
    ⟨(handleToBall4 p.1 : Euc 4), (handleToBall4_mem_ballBdry_iff p.1).mpr p.2⟩
  have hcont : Continuous toFun :=
    (continuous_subtype_val.comp (handleToBall4.continuous.comp continuous_subtype_val)).subtype_mk _
  have hinj : Function.Injective toFun := fun p₁ p₂ h => by
    have hval : (handleToBall4 p₁.1 : Euc 4) = (handleToBall4 p₂.1 : Euc 4) :=
      congrArg (Subtype.val : UnitSphere 4 → Euc 4) h
    exact Subtype.ext (handleToBall4.injective (Subtype.ext hval))
  have hsurj : Function.Surjective toFun := fun u => by
    let p : StandardHandleH := handleToBall4.symm (sphereToBall4 u)
    have hp : p ∈ HandleBoundary :=
      (handleToBall4_mem_ballBdry_iff p).mp (by
        rw [handleToBall4.apply_symm_apply]
        exact u.2)
    refine ⟨⟨p, hp⟩, Subtype.ext ?_⟩
    change (handleToBall4 (handleToBall4.symm (sphereToBall4 u)) : Euc 4) = u.1
    rw [handleToBall4.apply_symm_apply]
    rfl
  exact hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toFun ⟨hinj, hsurj⟩)

lemma handleToBall4_on_boundary (p : HandleBoundary) :
    handleToBall4 p.1 = sphereToBall4 (handleBoundaryHomeoUnitSphere4 p) :=
  Subtype.ext rfl

/-- The externally collared standard 2-handle `H ∪_{∂H} (∂H × [0, 1])`. -/
abbrev CollaredHandleH := AttachCollar StandardHandleH HandleBoundary Subtype.val

/-- Explicit homeomorphism `H ∪_{∂H} (∂H × [0, 1]) ≃ₜ Ball4` identifying the outer collar
boundary `∂H × {1}` with `BallBdry 4 = Set.range sphereToBall4`. -/
def handleCollar_homeomorph_ball4 :
    { e : CollaredHandleH ≃ₜ Ball4 //
      (∀ p : HandleBoundary,
        e (attachCollarInr Subtype.val (p, 1)) =
          sphereToBall4 (handleBoundaryHomeoUnitSphere4 p)) ∧
      e '' (Set.range fun p : HandleBoundary =>
          attachCollarInr (Subtype.val : HandleBoundary → StandardHandleH) (p, 1)) =
        BallBdry 4 } := by
  obtain ⟨e₁, -, he₁_inr⟩ :=
    attachCollar_map_homeomorph (i₁ := (Subtype.val : HandleBoundary → StandardHandleH))
      (i₂ := sphereToBall4) handleToBall4 handleBoundaryHomeoUnitSphere4 handleToBall4_on_boundary
  obtain ⟨e₂, -, he₂_inr⟩ := attachCollar_ball4_homeomorph_collaredBall4
  let e : CollaredHandleH ≃ₜ Ball4 := (e₁.trans e₂).trans collaredBall4_homeomorph_ball4
  have houter : ∀ p : HandleBoundary,
      e (attachCollarInr Subtype.val (p, 1)) =
        sphereToBall4 (handleBoundaryHomeoUnitSphere4 p) := by
    intro p
    change collaredBall4_homeomorph_ball4 (e₂ (e₁ (attachCollarInr Subtype.val (p, 1)))) =
      sphereToBall4 (handleBoundaryHomeoUnitSphere4 p)
    rw [he₁_inr p 1]
    have h2 : e₂ (attachCollarInr sphereToBall4 (handleBoundaryHomeoUnitSphere4 p, 1)) =
        outerSphereToCollared (handleBoundaryHomeoUnitSphere4 p) := by
      apply Subtype.ext
      rw [he₂_inr]
      change (1 + (1 : ℝ)) • (handleBoundaryHomeoUnitSphere4 p).1 =
        (2 : ℝ) • (handleBoundaryHomeoUnitSphere4 p).1
      norm_num
    rw [h2, collaredBall4_homeomorph_ball4_outer]
  refine ⟨e, houter, ?_⟩
  ext x
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    rw [houter p]
    exact (handleBoundaryHomeoUnitSphere4 p).2
  · intro hx
    let u : UnitSphere 4 := ⟨x.1, hx⟩
    let p : HandleBoundary := handleBoundaryHomeoUnitSphere4.symm u
    refine ⟨attachCollarInr Subtype.val (p, 1), ⟨p, rfl⟩, ?_⟩
    rw [houter p, handleBoundaryHomeoUnitSphere4.apply_symm_apply]
    exact Subtype.ext rfl

end HandleToBall4

/-! ## Section 2: Point-Set & Collar Utilities -/

section CollarAndPointSetHelpers

lemma attachCollar_eq_inl_or_inr_pos {Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B]
    (i : B → Y) (a : AttachCollar Y B i) :
    (∃ y : Y, a = attachCollarInl i y) ∨
    (∃ (b : B) (t : unitInterval), 0 < (t : ℝ) ∧ a = attachCollarInr i (b, t)) := by
  induction a using Quotient.ind with
  | _ s =>
    cases s with
    | inl y => exact Or.inl ⟨y, rfl⟩
    | inr p =>
      rcases p with ⟨b, t⟩
      by_cases ht0 : (t : ℝ) = 0
      · have ht : t = 0 := Subtype.ext ht0
        subst ht
        exact Or.inl ⟨i b, Quotient.sound ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨b, t, lt_of_le_of_ne t.2.1 (Ne.symm ht0), rfl⟩

lemma attachCollarInr_ne_inl_of_pos {Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B]
    (i : B → Y) {b : B} {t : unitInterval} (ht : 0 < (t : ℝ)) (y : Y) :
    attachCollarInr i (b, t) ≠ attachCollarInl i y := by
  intro h
  have hrel : AttachCollarRel i (Sum.inr (b, t)) (Sum.inl y) := Quotient.exact h
  have ht0 : (t : ℝ) = 0 := congrArg Subtype.val hrel.1
  linarith

lemma attachCollarInr_eq_inl_zero {Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B]
    (i : B → Y) (b : B) :
    attachCollarInr i (b, 0) = attachCollarInl i (i b) :=
  Quotient.sound ⟨rfl, rfl⟩

lemma attachCollarInr_inj_of_pos {Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B]
    (i : B → Y) {b₁ b₂ : B} {t₁ t₂ : unitInterval} (ht₁ : 0 < (t₁ : ℝ))
    (h : attachCollarInr i (b₁, t₁) = attachCollarInr i (b₂, t₂)) :
    b₁ = b₂ ∧ t₁ = t₂ := by
  have hrel : AttachCollarRel i (Sum.inr (b₁, t₁)) (Sum.inr (b₂, t₂)) := Quotient.exact h
  rcases hrel with ⟨hb, ht⟩ | ⟨ht0, _, _⟩
  · exact ⟨hb, ht⟩
  · have : (t₁ : ℝ) = 0 := congrArg Subtype.val ht0
    linarith

lemma attachCollarInl_mem_range_inr_iff {Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B]
    (i : B → Y) (y : Y) :
    attachCollarInl i y ∈ Set.range (attachCollarInr i) ↔ y ∈ Set.range i := by
  constructor
  · rintro ⟨⟨b, t⟩, h⟩
    have hrel : AttachCollarRel i (Sum.inr (b, t)) (Sum.inl y) := Quotient.exact h
    exact ⟨b, hrel.2.symm⟩
  · rintro ⟨b, rfl⟩
    exact ⟨(b, 0), attachCollarInr_eq_inl_zero i b⟩

lemma isClosedEmbedding_attachCollarInl {Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B]
    [CompactSpace Y] (i : B → Y) [T2Space (AttachCollar Y B i)] :
    IsClosedEmbedding (attachCollarInl i) :=
  (continuous_quotient_mk'.comp continuous_inl).isClosedEmbedding (attachCollarInl_injective i)

/-- A closed embedding preserves nowhere-dense subsets. -/
lemma isNowhereDense_image_of_isClosedEmbedding {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsClosedEmbedding f) {A : Set X} (hA : IsNowhereDense A) :
    IsNowhereDense (f '' A) := by
  have hcl : closure (f '' A) = f '' closure A := by
    apply Set.Subset.antisymm
    · exact closure_minimal (Set.image_mono subset_closure) (hf.isClosedMap _ isClosed_closure)
    · exact image_closure_subset_closure_image hf.continuous
  change interior (closure (f '' A)) = ∅
  rw [hcl]
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  obtain ⟨x, hxcl, rfl⟩ := interior_subset hy
  let U : Set X := f ⁻¹' interior (f '' closure A)
  have hU_open : IsOpen U := isOpen_interior.preimage hf.continuous
  have hU_sub : U ⊆ closure A := by
    intro z hz
    have hz' : f z ∈ f '' closure A := interior_subset hz
    rcases hz' with ⟨w, hw, hwf⟩
    exact hf.injective hwf ▸ hw
  have hx_int : x ∈ interior (closure A) := interior_maximal hU_sub hU_open hy
  rw [hA] at hx_int
  exact hx_int

/-- A homeomorphism preserves nowhere-dense subsets. -/
lemma isNowhereDense_image_of_homeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {A : Set X} (hA : IsNowhereDense A) :
    IsNowhereDense (e '' A) :=
  isNowhereDense_image_of_isClosedEmbedding e.isClosedEmbedding hA

/-- Monotonicity of `IsNowhereDense`. -/
lemma IsNowhereDense.mono {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hB : IsNowhereDense B) (hAB : A ⊆ B) : IsNowhereDense A := by
  change interior (closure A) = ∅
  exact Set.eq_empty_of_subset_empty ((interior_mono (closure_mono hAB)).trans hB.subset)

/-- Singular values transform functorially under pre- and post-composition by homeomorphisms. -/
lemma singularValues_comp_homeomorph {W X Y Z : Type*}
    [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : W ≃ₜ X) (φ : X → Y) (h : Y ≃ₜ Z) :
    SingularValues (h ∘ φ ∘ g) = h '' SingularValues φ := by
  ext z
  constructor
  · rintro ⟨w₁, hw₁, w₂, hw₂, hne⟩
    refine ⟨h.symm z, ?_, h.apply_symm_apply z⟩
    refine ⟨g w₁, ?_, g w₂, ?_, fun hEq => hne (g.injective hEq)⟩
    · exact h.injective (by simpa [Function.comp_apply, h.apply_symm_apply] using hw₁)
    · exact h.injective (by simpa [Function.comp_apply, h.apply_symm_apply] using hw₂)
  · rintro ⟨y, ⟨x₁, hx₁, x₂, hx₂, hne⟩, rfl⟩
    refine ⟨g.symm x₁, ?_, g.symm x₂, ?_, fun hEq => hne (g.symm.injective hEq)⟩
    · change h (φ (g (g.symm x₁))) = h y
      rw [g.apply_symm_apply, show φ x₁ = y from hx₁]
    · change h (φ (g (g.symm x₂))) = h y
      rw [g.apply_symm_apply, show φ x₂ = y from hx₂]

/-- Output of `CollarAdding.collar_adding_lemma` satisfies the outer-boundary condition `(H4)`. -/
lemma collarHomeo_outer_of_collar_adding
    {S : Type*} [TopologicalSpace S] {bdryS : Set S}
    (β : UnitSphere 4 ≃ₜ bdryS)
    (F : AttachCollar S bdryS Subtype.val ≃ₜ Ball4)
    (hF : ∀ u : UnitSphere 4, F (attachCollarInr Subtype.val (β u, 1)) = sphereToBall4 u) :
    F '' (Set.range fun b : bdryS => attachCollarInr (Subtype.val : bdryS → S) (b, 1)) =
      BallBdry 4 := by
  ext x
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    have h1 := hF (β.symm b)
    rw [β.apply_symm_apply] at h1
    rw [h1]
    exact (β.symm b).2
  · intro hx
    let u : UnitSphere 4 := ⟨x.1, hx⟩
    refine ⟨attachCollarInr Subtype.val (β u, 1), ⟨β u, rfl⟩, ?_⟩
    rw [hF u]
    exact Subtype.ext rfl

end CollarAndPointSetHelpers

/-! ## Section 3: `SkyscraperDesignPackage` and Part 1 — The α-Shrink Theorem (Prop. 28.21) -/

/-- Complete skyscraper design, red-blood-cell holes⁺, null gaps⁺, local avoidance, and
collar-adding package on a compact Hausdorff skyscraper `S` (BKKPR Ch. 25, 27, 28). -/
structure SkyscraperDesignPackage (S : Type*) [tS : TopologicalSpace S]
    [CompactSpace S] [T2Space S] where
  /-- Boundary `∂S` split into attaching boundary `∂₋S ≃ₜ S¹ × D²` and vertical boundary `∂₊S`. -/
  bdryS : Set S
  attachingBdryS : Set S
  verticalBdryS : Set S
  isClosed_bdryS : IsClosed bdryS
  isClosed_attachingBdryS : IsClosed attachingBdryS
  bdryS_eq_union : bdryS = attachingBdryS ∪ verticalBdryS
  /-- Attaching homeomorphism `Φ : S¹ × D² ≃ₜ ∂₋S`. -/
  attachingHomeo : attachingRegion ≃ₜ attachingBdryS
  /-- Attaching collar `c₋ : ∂₋S × [0, 1] ↪ S` with `c₋(p, 0) = p`. -/
  collarMinusS : attachingBdryS → unitInterval → S
  collarMinusS_isEmbedding : IsEmbedding (Function.uncurry collarMinusS)
  collarMinusS_zero : ∀ p : attachingBdryS, collarMinusS p 0 = p.1
  /-- Closed design subsets `Design_S ⊆ S`, `Design_H ⊆ D² × D²` and design homeomorphism `Ψ`. -/
  Design_S : Set S
  Design_H : Set StandardHandleH
  isClosed_Design_S : IsClosed Design_S
  isClosed_Design_H : IsClosed Design_H
  bdryS_subset_Design_S : bdryS ⊆ Design_S
  handleBoundary_subset_Design_H : HandleBoundary ⊆ Design_H
  attachingCollarS_subset_Design_S : Set.range (Function.uncurry collarMinusS) ⊆ Design_S
  Psi : Design_S ≃ₜ Design_H
  Psi_mem_handleBoundary_iff : ∀ x : Design_S, (Psi x).1 ∈ HandleBoundary ↔ x.1 ∈ bdryS
  Psi_collarMinus : ∀ (p : attachingRegion) (t : unitInterval),
    (Psi ⟨collarMinusS (attachingHomeo p) t,
      attachingCollarS_subset_Design_S ⟨(attachingHomeo p, t), rfl⟩⟩).1 =
      collarMinus (attachingRegionEquivH p) t
  /-- Holes⁺ decomposition `H_plus` of `D² × D²` and gaps⁺ decomposition `G_plus` of `S`. -/
  H_plus : Decomposition StandardHandleH
  G_plus : Decomposition S
  /-- (H1) `H_plus` is a null decomposition of `D² × D²` into red blood cells avoiding
  `attachingCollarH ∪ HandleBoundary`. -/
  H_plus_null : IsNullCollection H_plus.elements
  H_plus_rbc : ∀ Δ ∈ H_plus.elements, IsRedBloodCell Δ
  H_plus_disjoint : ∀ Δ ∈ H_plus.elements, Disjoint Δ (attachingCollarH ∪ HandleBoundary)
  /-- (H2) `G_plus` is a null decomposition of `S` into closed subsets in design-compatible
  bijection `Φ_el` with `H_plus` covering `S \ Design_S` and `H \ Design_H`. -/
  G_plus_closed : ∀ Δ ∈ G_plus.elements, IsClosed Δ
  G_plus_null : ∃ (m : MetricSpace S),
    m.toUniformSpace.toTopologicalSpace = tS ∧
    @IsNullCollection S m.toPseudoMetricSpace G_plus.elements
  Phi_el : G_plus.elements ≃ H_plus.elements
  Phi_compat : ∀ (x : Design_S) (Δ : G_plus.elements),
    x.1 ∈ Δ.1 ↔ (Psi x).1 ∈ (Phi_el Δ).1
  G_plus_cover : ∀ x : S, x ∉ Design_S → ∃ Δ ∈ G_plus.elements, x ∈ Δ
  H_plus_cover : ∀ y : StandardHandleH, y ∉ Design_H → ∃ Δ ∈ H_plus.elements, y ∈ Δ
  G_plus_meet : ∀ Δ ∈ G_plus.elements, (Δ ∩ Design_S).Nonempty
  /-- (H3) Local avoidance of `H_plus` (BKKPR §28.6.3 / Proposition 28.23). -/
  H_plus_local_avoidance :
    ∀ Δ ∈ H_plus.elements, ∀ U : Set StandardHandleH, IsOpen U → Δ ⊆ U →
      ∃ V : Set StandardHandleH, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
        ∀ Δ' ∈ H_plus.elements, Disjoint V Δ'
  /-- (H4) Collar-adding witness on `S`: `AttachCollar S ∂S Subtype.val ≃ₜ Ball4` sending the
  outer collar boundary `∂S × {1}` onto `BallBdry 4` (from `CollarAdding.collar_adding_lemma`). -/
  collarHomeo : AttachCollar S bdryS Subtype.val ≃ₜ Ball4
  collarHomeo_outer :
    collarHomeo '' (Set.range fun b : bdryS => attachCollarInr (Subtype.val : bdryS → S) (b, 1)) =
      BallBdry 4

namespace SkyscraperDesignPackage

variable {S : Type*} [tS : TopologicalSpace S] [CompactSpace S] [T2Space S]

/-- The attaching collar `c₋(∂₋S × [0, 1]) ⊆ S`. -/
def attachingCollarS (P : SkyscraperDesignPackage S) : Set S :=
  Set.range (Function.uncurry P.collarMinusS)

/-- The externally collared skyscraper `S_col = S ∪_{∂S} (∂S × [0, 1])`. -/
abbrev CollaredSkyscraper (P : SkyscraperDesignPackage S) :=
  AttachCollar S P.bdryS Subtype.val

/-- The extended decomposition `G_col` of `S_col` (same elements as `G_plus`, singletons in the
open external collar). -/
abbrev G_col (P : SkyscraperDesignPackage S) : Decomposition P.CollaredSkyscraper :=
  extendDecompToCollar P.G_plus Subtype.val

/-- The external collar `∂S × [0, 1] ⊆ S_col`. -/
def externalCollarS (P : SkyscraperDesignPackage S) : Set P.CollaredSkyscraper :=
  Set.range (attachCollarInr (Subtype.val : P.bdryS → S))

/-- The closed fixed region `Ẽ = (∂S × [0, 1]) ∪ c₋(∂₋S × [0, 1]) ⊆ S_col` (BKKPR p. 444). -/
def fixedCollarRegionS (P : SkyscraperDesignPackage S) : Set P.CollaredSkyscraper :=
  P.externalCollarS ∪ (attachCollarInl Subtype.val '' P.attachingCollarS)

lemma attachingBdryS_subset_bdryS (P : SkyscraperDesignPackage S) :
    P.attachingBdryS ⊆ P.bdryS := by
  rw [P.bdryS_eq_union]
  exact Set.subset_union_left

lemma isClosed_attachingCollarS (P : SkyscraperDesignPackage S) :
    IsClosed P.attachingCollarS := by
  have : CompactSpace P.attachingBdryS :=
    isCompact_iff_compactSpace.mp P.isClosed_attachingBdryS.isCompact
  exact (isCompact_range P.collarMinusS_isEmbedding.continuous).isClosed

lemma Psi_attaching (P : SkyscraperDesignPackage S) (p : attachingRegion) :
    (P.Psi ⟨(P.attachingHomeo p).1,
      P.bdryS_subset_Design_S (P.attachingBdryS_subset_bdryS (P.attachingHomeo p).2)⟩).1 = p.1 := by
  have h0 := P.Psi_collarMinus p 0
  have heq :
      (⟨P.collarMinusS (P.attachingHomeo p) 0,
        P.attachingCollarS_subset_Design_S ⟨(P.attachingHomeo p, 0), rfl⟩⟩ : P.Design_S) =
      ⟨(P.attachingHomeo p).1,
        P.bdryS_subset_Design_S (P.attachingBdryS_subset_bdryS (P.attachingHomeo p).2)⟩ :=
    Subtype.ext (P.collarMinusS_zero (P.attachingHomeo p))
  rw [heq, collarMinus_zero] at h0
  exact h0.trans (attachingRegionEquivH_coe p)

lemma Psi_mem_attachingCollarH_iff (P : SkyscraperDesignPackage S) (x : P.Design_S) :
    (P.Psi x).1 ∈ attachingCollarH ↔ x.1 ∈ P.attachingCollarS := by
  constructor
  · rintro ⟨⟨qH, t⟩, hqt⟩
    let p : attachingRegion := attachingRegionEquivH.symm qH
    let y : P.Design_S :=
      ⟨P.collarMinusS (P.attachingHomeo p) t,
        P.attachingCollarS_subset_Design_S ⟨(P.attachingHomeo p, t), rfl⟩⟩
    have hy : (P.Psi y).1 = (P.Psi x).1 := by
      have h1 := P.Psi_collarMinus p t
      have h2 : attachingRegionEquivH p = qH := attachingRegionEquivH.apply_symm_apply qH
      rw [h2] at h1
      exact h1.trans hqt
    have hxy : y = x := P.Psi.injective (Subtype.ext hy)
    rw [← hxy]
    exact ⟨(P.attachingHomeo p, t), rfl⟩
  · rintro ⟨⟨qS, t⟩, hqt⟩
    let p : attachingRegion := P.attachingHomeo.symm qS
    have hq : P.attachingHomeo p = qS := P.attachingHomeo.apply_symm_apply qS
    have hx : x =
        ⟨P.collarMinusS (P.attachingHomeo p) t,
          P.attachingCollarS_subset_Design_S ⟨(P.attachingHomeo p, t), rfl⟩⟩ := by
      apply Subtype.ext
      rw [hq]
      exact hqt.symm
    rw [hx, P.Psi_collarMinus p t]
    exact ⟨(attachingRegionEquivH p, t), rfl⟩

lemma attachingCollarH_subset_Design_H (P : SkyscraperDesignPackage S) :
    attachingCollarH ⊆ P.Design_H := by
  rintro _ ⟨⟨qH, t⟩, rfl⟩
  let p : attachingRegion := attachingRegionEquivH.symm qH
  have h1 := P.Psi_collarMinus p t
  have h2 : attachingRegionEquivH p = qH := attachingRegionEquivH.apply_symm_apply qH
  rw [h2] at h1
  change collarMinus qH t ∈ P.Design_H
  rw [← h1]
  exact (P.Psi _).2

/-- Every gap⁺ in `G_plus` automatically avoids `attachingCollarS ∪ ∂S`. -/
lemma G_plus_disjoint (P : SkyscraperDesignPackage S) :
    ∀ Δ ∈ P.G_plus.elements, Disjoint Δ (P.attachingCollarS ∪ P.bdryS) := by
  intro Δ hΔ
  rw [Set.disjoint_left]
  intro x hxΔ hxU
  have hxD : x ∈ P.Design_S := by
    rcases hxU with hxCol | hxB
    · exact P.attachingCollarS_subset_Design_S hxCol
    · exact P.bdryS_subset_Design_S hxB
  have hΨΔ : (P.Psi ⟨x, hxD⟩).1 ∈ (P.Phi_el ⟨Δ, hΔ⟩).1 :=
    (P.Phi_compat ⟨x, hxD⟩ ⟨Δ, hΔ⟩).mp hxΔ
  have hΨU : (P.Psi ⟨x, hxD⟩).1 ∈ attachingCollarH ∪ HandleBoundary := by
    rcases hxU with hxCol | hxB
    · exact Or.inl ((P.Psi_mem_attachingCollarH_iff ⟨x, hxD⟩).mpr hxCol)
    · exact Or.inr ((P.Psi_mem_handleBoundary_iff ⟨x, hxD⟩).mpr hxB)
  exact Set.disjoint_left.mp (P.H_plus_disjoint _ (P.Phi_el ⟨Δ, hΔ⟩).2) hΨΔ hΨU

lemma H_plus_isUSC (P : SkyscraperDesignPackage S) : P.H_plus.IsUSC :=
  P.H_plus.isUSC_of_isNull P.H_plus_null fun Δ hΔ =>
    (isRecursivelyStarlikeEquiv_of_isRedBloodCell (P.H_plus_rbc Δ hΔ)).isCompact

lemma G_plus_isUSC (P : SkyscraperDesignPackage S) : P.G_plus.IsUSC := by
  obtain ⟨m, hm, hnull⟩ := P.G_plus_null
  let m' : MetricSpace S := m.replaceTopology hm.symm
  have hnull' : @IsNullCollection S m'.toPseudoMetricSpace P.G_plus.elements :=
    (isNullCollection_iff_of_topology_eq m m' hm (hm.symm ▸ inferInstance) _).mp hnull
  let _ : MetricSpace S := m'
  exact P.G_plus.isUSC_of_isNull hnull' fun Δ hΔ => (P.G_plus_closed Δ hΔ).isCompact

/-- Nullity of `G_plus` holds with respect to ANY metric compatible with the topology of `S`
(BKKPR Lemma 28.22). -/
lemma G_plus_isNull_of_metric (P : SkyscraperDesignPackage S) (m : MetricSpace S)
    (hm : m.toUniformSpace.toTopologicalSpace = tS) :
    @IsNullCollection S m.toPseudoMetricSpace P.G_plus.elements := by
  obtain ⟨m₀, hm₀, hnull₀⟩ := P.G_plus_null
  exact (isNullCollection_iff_of_topology_eq m₀ m (hm₀.trans hm.symm)
    (hm₀.symm ▸ inferInstance) _).mp hnull₀

/-- The canonical common quotient homeomorphism `q : S / G⁺ ≃ₜ H / H⁺` (BKKPR Lemma 28.20). -/
def commonQuotient (P : SkyscraperDesignPackage S) :
    { q : P.G_plus.QuotSpace ≃ₜ P.H_plus.QuotSpace //
      (∀ x : P.Design_S, q (P.G_plus.proj x.1) = P.H_plus.proj (P.Psi x).1) ∧
      (∀ (Δ : P.G_plus.elements), ∀ x ∈ Δ.1, ∀ y ∈ (P.Phi_el Δ).1,
        q (P.G_plus.proj x) = P.H_plus.proj y) } :=
  holes_gaps_common_quotient P.isClosed_Design_S P.isClosed_Design_H P.Psi
    P.G_plus P.G_plus_isUSC P.H_plus P.H_plus_isUSC
    P.Phi_el P.Phi_compat P.G_plus_cover P.H_plus_cover P.G_plus_meet

lemma G_plus_proj_inj_on_bdry (P : SkyscraperDesignPackage S) :
    Function.Injective (fun b : P.bdryS => P.G_plus.proj b.1) := by
  intro b₁ b₂ hEq
  rcases P.G_plus.proj_eq_iff.mp hEq with h | ⟨Δ, hΔ, hb₁, _⟩
  · exact Subtype.ext h
  · exact (Set.disjoint_left.mp (P.G_plus_disjoint Δ hΔ) hb₁ (Or.inr b₁.2)).elim

lemma H_plus_proj_inj_on_bdry (P : SkyscraperDesignPackage S) :
    Function.Injective (fun p : HandleBoundary => P.H_plus.proj p.1) := by
  intro p₁ p₂ hEq
  rcases P.H_plus.proj_eq_iff.mp hEq with h | ⟨Δ, hΔ, hp₁, _⟩
  · exact Subtype.ext h
  · exact (Set.disjoint_left.mp (P.H_plus_disjoint Δ hΔ) hp₁ (Or.inr p₁.2)).elim

end SkyscraperDesignPackage

/-- **Part 1 — The α-Shrink Theorem (BKKPR Proposition 28.21)**:
For every `SkyscraperDesignPackage S`, the red-blood-cell holes⁺ decomposition `H_plus` of
`StandardHandleH = D² × D²` shrinks to a homeomorphism `α : D² × D² ≃ₜ H / H⁺` agreeing with
`H_plus.proj` on `attachingCollarH ∪ HandleBoundary`. -/
theorem alpha_shrink_skyscraper
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (P : SkyscraperDesignPackage S) :
    ∃ α : StandardHandleH ≃ₜ P.H_plus.QuotSpace,
      ∀ p ∈ attachingCollarH ∪ HandleBoundary, α p = P.H_plus.proj p :=
  null_redBloodCell_decomposition_shrinks P.H_plus P.H_plus_null P.H_plus_rbc
    isClosed_attachingCollarH P.H_plus_disjoint

/-- **Common Quotient Identification with `D² × D²` and `D⁴` (BKKPR §28.6.2)**:
Combining `alpha_shrink_skyscraper`, `SkyscraperDesignGeometry.holes_gaps_common_quotient`, and
`CollarAdding.prodDiscs_homeomorph_ball4`, the common quotient `G_plus.QuotSpace` is homeomorphic
to both `StandardHandleH = D² × D²` and `Ball4 = ClosedUnitBall 4`. -/
theorem common_quotient_homeo_ball4
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (P : SkyscraperDesignPackage S) :
    Nonempty (P.G_plus.QuotSpace ≃ₜ StandardHandleH) ∧
    Nonempty (P.G_plus.QuotSpace ≃ₜ Ball4) := by
  obtain ⟨α, -⟩ := alpha_shrink_skyscraper P
  let q := P.commonQuotient.1
  let eH : P.G_plus.QuotSpace ≃ₜ StandardHandleH := q.trans α.symm
  exact ⟨⟨eH⟩, ⟨eH.trans prodDiscs_homeomorph_ball4⟩⟩

/-! ## Section 4: Part 2 — The β-Shrink Theorem via Collar Adding + Ball-to-Ball
(BKKPR §28.6.3, Lemmas 28.24–28.25) -/

/-- **BKKPR Lemma 28.24 (Nullity in `S_col` and `Ball4`)**:
Using `SkyscraperDesignGeometry.isNullCollection_image_of_homeomorph` (BKKPR Lemma 28.22),
nullity of `G_plus` in `S` transports to nullity of the extended decomposition `G_col` in
`AttachCollar S ∂S Subtype.val` (for any compatible metric) AND to nullity of the pushed-forward
decomposition in `Ball4` with its standard Euclidean metric! -/
theorem lemma_28_24_nullity_in_ball4
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (P : SkyscraperDesignPackage S) :
    IsNullCollection ((fun E => P.collarHomeo '' E) '' P.G_col.elements) ∧
    ∀ (m_col : MetricSpace P.CollaredSkyscraper),
      m_col.toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace P.CollaredSkyscraper) →
      @IsNullCollection P.CollaredSkyscraper m_col.toPseudoMetricSpace P.G_col.elements := by
  have : T2Space P.CollaredSkyscraper := P.collarHomeo.isEmbedding.t2Space
  have : CompactSpace P.CollaredSkyscraper := P.collarHomeo.symm.compactSpace
  obtain ⟨m, hm, hnull⟩ := P.G_plus_null
  let m' : MetricSpace S := m.replaceTopology hm.symm
  have hnull' : @IsNullCollection S m'.toPseudoMetricSpace P.G_plus.elements :=
    (isNullCollection_iff_of_topology_eq m m' hm (hm.symm ▸ inferInstance) _).mp hnull
  let _ : MetricSpace S := m'
  let j : S → Ball4 := P.collarHomeo ∘ attachCollarInl Subtype.val
  have hj_emb : IsEmbedding j :=
    P.collarHomeo.isEmbedding.comp (isClosedEmbedding_attachCollarInl Subtype.val).isEmbedding
  let e_j : S ≃ₜ Set.range j := hj_emb.toHomeomorph
  have : CompactSpace (Set.range j) :=
    isCompact_iff_compactSpace.mp (isCompact_range hj_emb.continuous)
  have hnull_range : IsNullCollection ((fun Δ => e_j '' Δ) '' P.G_plus.elements) :=
    (isNullCollection_image_of_homeomorph e_j P.G_plus.elements).mp hnull'
  have hnull_ball4_j : IsNullCollection ((fun Δ => j '' Δ) '' P.G_plus.elements) := by
    have hstep := hnull_range.image_of_uniformContinuous
      (f := (Subtype.val : Set.range j → Ball4))
      isometry_subtype_coe.uniformContinuous
      (fun _ _ => Metric.isBounded_of_compactSpace)
    have hEq :
        ((fun T => ((↑) : Set.range j → Ball4) '' T) ''
          ((fun Δ => e_j '' Δ) '' P.G_plus.elements)) =
        (fun Δ => j '' Δ) '' P.G_plus.elements := by
      ext U
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨Δ, hΔ, rfl⟩, rfl⟩
        refine ⟨Δ, hΔ, ?_⟩
        ext y
        simp [e_j, j]
      · rintro ⟨Δ, hΔ, rfl⟩
        refine ⟨e_j '' Δ, ⟨Δ, hΔ, rfl⟩, ?_⟩
        ext y
        simp [e_j, j]
    rwa [hEq] at hstep
  have hEq_col :
      ((fun E => P.collarHomeo '' E) '' P.G_col.elements) =
      (fun Δ => j '' Δ) '' P.G_plus.elements := by
    ext U
    simp only [SkyscraperDesignPackage.G_col, extendDecompToCollar, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨Δ, hΔ, rfl⟩, rfl⟩
      exact ⟨Δ, hΔ, Set.image_comp P.collarHomeo (attachCollarInl Subtype.val) Δ⟩
    · rintro ⟨Δ, hΔ, rfl⟩
      exact ⟨attachCollarInl Subtype.val '' Δ, ⟨Δ, hΔ, rfl⟩,
        (Set.image_comp P.collarHomeo (attachCollarInl Subtype.val) Δ).symm⟩
  have hnull_ball4 : IsNullCollection ((fun E => P.collarHomeo '' E) '' P.G_col.elements) :=
    hEq_col.symm ▸ hnull_ball4_j
  refine ⟨hnull_ball4, fun m_col hm_col => ?_⟩
  let m_col' : MetricSpace P.CollaredSkyscraper := m_col.replaceTopology hm_col.symm
  have hnull_m' : @IsNullCollection P.CollaredSkyscraper m_col'.toPseudoMetricSpace
      P.G_col.elements := by
    let _ : MetricSpace P.CollaredSkyscraper := m_col'
    exact (isNullCollection_image_of_homeomorph P.collarHomeo P.G_col.elements).mpr hnull_ball4
  exact (isNullCollection_iff_of_topology_eq m_col' m_col hm_col.symm inferInstance _).mp hnull_m'

/-- **BKKPR Proposition 28.23 + Lemma 28.25 (Nowhere-Dense Singular Image in `G_col.QuotSpace`)**:
Local avoidance of `H_plus` implies that the singular image of `G_col.proj` is nowhere dense in
`G_col.QuotSpace`. -/
theorem lemma_28_25_nowhereDense_singularImage_quot
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (P : SkyscraperDesignPackage S) :
    IsNowhereDense (SingularValues P.G_col.proj) := by
  have : T2Space P.H_plus.QuotSpace := P.H_plus.t2Space_quotSpace P.H_plus_isUSC
  have : CompactSpace P.H_plus.QuotSpace := P.H_plus.compactSpace_quotSpace
  have : T2Space P.G_plus.QuotSpace := P.G_plus.t2Space_quotSpace P.G_plus_isUSC
  have : CompactSpace P.G_plus.QuotSpace := P.G_plus.compactSpace_quotSpace
  have : T2Space P.CollaredSkyscraper := P.collarHomeo.isEmbedding.t2Space
  have : CompactSpace P.CollaredSkyscraper := P.collarHomeo.symm.compactSpace
  -- Step 1: By BKKPR Proposition 28.23, the elements-image of `H_plus` is nowhere dense in `H / H⁺`.
  have hND_H : IsNowhereDense (P.H_plus.proj '' (⋃ Δ ∈ P.H_plus.elements, Δ)) :=
    isNowhereDense_elementsImage_of_local_avoidance P.H_plus P.H_plus_local_avoidance
  -- Step 2: Transport across `q⁻¹ : H / H⁺ ≃ₜ S / G⁺` to show `SingularValues G_plus.proj` is ND.
  obtain ⟨q, hq_des, hq_el⟩ := P.commonQuotient
  have hSing_G_sub :
      SingularValues P.G_plus.proj ⊆
        q.symm '' (P.H_plus.proj '' (⋃ Δ ∈ P.H_plus.elements, Δ)) := by
    intro p hp
    rcases P.G_plus.preimage_proj_singleton_eq_or_singleton p with ⟨Δ, hΔ, hfib⟩ | ⟨x, hfib⟩
    · have hne : Δ.Nonempty := hfib ▸ hp.nonempty
      rcases hne with ⟨x, hxΔ⟩
      have hpx : P.G_plus.proj x = p := by
        have hxmem : x ∈ P.G_plus.proj ⁻¹' {p} := hfib.symm ▸ hxΔ
        exact hxmem
      have hne' : (P.Phi_el ⟨Δ, hΔ⟩).1.Nonempty :=
        (P.H_plus_rbc _ (P.Phi_el ⟨Δ, hΔ⟩).2).nonempty
      rcases hne' with ⟨y, hyΔ'⟩
      have hqp : q p = P.H_plus.proj y := hpx ▸ hq_el ⟨Δ, hΔ⟩ x hxΔ y hyΔ'
      refine ⟨P.H_plus.proj y, ⟨y, Set.mem_iUnion₂.mpr ⟨_, (P.Phi_el ⟨Δ, hΔ⟩).2, hyΔ'⟩, rfl⟩, ?_⟩
      rw [← hqp, q.symm_apply_apply]
    · exfalso
      change (P.G_plus.proj ⁻¹' {p}).Nontrivial at hp
      rw [hfib] at hp
      exact Set.not_nontrivial_singleton hp
  have hND_G : IsNowhereDense (SingularValues P.G_plus.proj) :=
    (isNowhereDense_image_of_homeomorph q.symm hND_H).mono hSing_G_sub
  -- Step 3: Lift across the closed embedding `G_plus.QuotSpace ↪ G_col.QuotSpace` via
  -- `attachCollar_quotient_homeomorph`!
  obtain ⟨e_quot, he_quot_inl, -⟩ :=
    attachCollar_quotient_homeomorph P.G_plus (Subtype.val : P.bdryS → S)
      P.G_plus_proj_inj_on_bdry
  -- Prove `G_col.QuotSpace` is T2 by transferring `H_col ≃ₜ Ball4` through `α_shrink`.
  obtain ⟨α, hα_agree⟩ := alpha_shrink_skyscraper P
  let bdryQ : Set P.H_plus.QuotSpace := P.H_plus.proj '' HandleBoundary
  have hα_bdry_img : α '' HandleBoundary = bdryQ := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (hα_agree p (Or.inr hp)).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, hα_agree p (Or.inr hp)⟩
  let α_bdry : HandleBoundary ≃ₜ bdryQ :=
    (α.image HandleBoundary).trans (Homeomorph.setCongr hα_bdry_img)
  have hα_bdry_coe : ∀ p : HandleBoundary, (α_bdry p).1 = α p.1 := fun _ => rfl
  obtain ⟨aleph, -, -⟩ :=
    attachCollar_map_homeomorph (i₁ := (Subtype.val : HandleBoundary → StandardHandleH))
      (i₂ := (Subtype.val : bdryQ → P.H_plus.QuotSpace)) α α_bdry
      (fun p => (hα_bdry_coe p).symm)
  have : CompactSpace P.bdryS := isCompact_iff_compactSpace.mp P.isClosed_bdryS.isCompact
  let β_bdryFun : P.bdryS → bdryQ := fun b =>
    ⟨q (P.G_plus.proj b.1), by
      rw [hq_des ⟨b.1, P.bdryS_subset_Design_S b.2⟩]
      exact ⟨(P.Psi ⟨b.1, P.bdryS_subset_Design_S b.2⟩).1,
        (P.Psi_mem_handleBoundary_iff _).mpr b.2, rfl⟩⟩
  have hβ_bdry_cont : Continuous β_bdryFun :=
    (q.continuous.comp (P.G_plus.proj_continuous.comp continuous_subtype_val)).subtype_mk _
  have hβ_bdry_inj : Function.Injective β_bdryFun := fun b₁ b₂ h =>
    P.G_plus_proj_inj_on_bdry (q.injective (congrArg Subtype.val h))
  have hβ_bdry_surj : Function.Surjective β_bdryFun := by
    rintro ⟨_, p, hp, rfl⟩
    let d : P.Design_S := P.Psi.symm ⟨p, P.handleBoundary_subset_Design_H hp⟩
    have hd_bdry : d.1 ∈ P.bdryS :=
      (P.Psi_mem_handleBoundary_iff d).mp (by
        have hEq : (P.Psi d).1 = p := congrArg Subtype.val (P.Psi.apply_symm_apply _)
        exact hEq.symm ▸ hp)
    refine ⟨⟨d.1, hd_bdry⟩, Subtype.ext ?_⟩
    change q (P.G_plus.proj d.1) = P.H_plus.proj p
    rw [hq_des d]
    exact congrArg P.H_plus.proj (congrArg Subtype.val (P.Psi.apply_symm_apply _))
  let β_bdry : P.bdryS ≃ₜ bdryQ :=
    hβ_bdry_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective β_bdryFun ⟨hβ_bdry_inj, hβ_bdry_surj⟩)
  obtain ⟨e_toQcol, -, -⟩ :=
    attachCollar_map_homeomorph (i₁ := P.G_plus.proj ∘ (Subtype.val : P.bdryS → S))
      (i₂ := (Subtype.val : bdryQ → P.H_plus.QuotSpace)) q β_bdry (fun _ => rfl)
  let e_Hcol := handleCollar_homeomorph_ball4.1
  let e_Gcol_ball4 : P.G_col.QuotSpace ≃ₜ Ball4 :=
    (e_quot.symm.trans e_toQcol).trans (aleph.symm.trans e_Hcol)
  have : T2Space P.G_col.QuotSpace := e_Gcol_ball4.isEmbedding.t2Space
  have : T2Space (AttachCollar P.G_plus.QuotSpace P.bdryS (P.G_plus.proj ∘ Subtype.val)) :=
    e_quot.isEmbedding.t2Space
  let jG : P.G_plus.QuotSpace → P.G_col.QuotSpace :=
    e_quot ∘ attachCollarInl (P.G_plus.proj ∘ Subtype.val)
  have hjG_closed : IsClosedEmbedding jG :=
    e_quot.isClosedEmbedding.comp (isClosedEmbedding_attachCollarInl _)
  have hSing_Gcol_sub : SingularValues P.G_col.proj ⊆ jG '' SingularValues P.G_plus.proj := by
    intro y hy
    rcases P.G_col.preimage_proj_singleton_eq_or_singleton y with
      ⟨_, ⟨Δ, hΔ, rfl⟩, hfib⟩ | ⟨a, hfib⟩
    · have hne : (attachCollarInl Subtype.val '' Δ).Nonempty := hfib ▸ hy.nonempty
      rcases hne with ⟨_, x, hxΔ, rfl⟩
      have hy_eq : P.G_col.proj (attachCollarInl Subtype.val x) = y := by
        have hxmem : attachCollarInl Subtype.val x ∈ P.G_col.proj ⁻¹' {y} :=
          hfib.symm ▸ ⟨x, hxΔ, rfl⟩
        exact hxmem
      have hnt_Δ : Δ.Nontrivial := by
        rcases hy with ⟨a₁, ha₁, a₂, ha₂, hne12⟩
        rw [hfib] at ha₁ ha₂
        rcases ha₁ with ⟨x₁, hx₁, rfl⟩
        rcases ha₂ with ⟨x₂, hx₂, rfl⟩
        exact ⟨x₁, hx₁, x₂, hx₂, fun hEq => hne12 (congrArg _ hEq)⟩
      refine ⟨P.G_plus.proj x, ?_, ?_⟩
      · change (P.G_plus.proj ⁻¹' {P.G_plus.proj x}).Nontrivial
        rw [P.G_plus.preimage_proj_singleton_of_mem hΔ hxΔ]
        exact hnt_Δ
      · change e_quot (attachCollarInl (P.G_plus.proj ∘ Subtype.val) (P.G_plus.proj x)) = y
        rw [he_quot_inl x, hy_eq]
    · exfalso
      change (P.G_col.proj ⁻¹' {y}).Nontrivial at hy
      rw [hfib] at hy
      exact Set.not_nontrivial_singleton hy
  exact (isNowhereDense_image_of_isClosedEmbedding hjG_closed hND_G).mono hSing_Gcol_sub

/-- **BKKPR Lemma 28.25 (Nowhere-Dense Singular Image in `Ball4`)**:
For any identification `ψ : G_col.QuotSpace ≃ₜ Ball4`, the singular image of the induced
ball-to-ball map `ψ ∘ G_col.proj ∘ collarHomeo⁻¹ : Ball4 → Ball4` is nowhere dense in `Ball4`. -/
theorem lemma_28_25_nowhereDense_singularImage_ball4
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (P : SkyscraperDesignPackage S)
    (ψ : P.G_col.QuotSpace ≃ₜ Ball4) :
    IsNowhereDense (SingularValues (ψ ∘ P.G_col.proj ∘ P.collarHomeo.symm)) := by
  rw [singularValues_comp_homeomorph P.collarHomeo.symm P.G_col.proj ψ]
  exact isNowhereDense_image_of_homeomorph ψ (lemma_28_25_nowhereDense_singularImage_quot P)

/-- **Part 2 — The Collared β-Shrink Theorem (BKKPR §28.6.3, Diagram (28.9)–(28.10))**:
Builds the continuous surjection `f : Ball4 → Ball4` representing
`S_col → S_col / G_col ≃ₜ Q_col ≃ₜ H_col ≃ₜ Ball4`, proves all hypotheses of
`BallToBall.ball_to_ball_theorem_4d` (using `lemma_28_24_nullity_in_ball4` and
`lemma_28_25_nowhereDense_singularImage_quot`), and pulls back the resulting homeomorphism to
`β_col : S_col ≃ₜ G_col.QuotSpace` agreeing with `G_col.proj` on the entire external collar
`∂S × [0, 1]` and attaching collar `c₋(∂₋S × [0, 1])`. -/
theorem beta_shrink_collared_skyscraper
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (P : SkyscraperDesignPackage S) :
    ∃ β_col : P.CollaredSkyscraper ≃ₜ P.G_col.QuotSpace,
      ∀ a ∈ P.fixedCollarRegionS, β_col a = P.G_col.proj a := by
  have : T2Space P.H_plus.QuotSpace := P.H_plus.t2Space_quotSpace P.H_plus_isUSC
  have : CompactSpace P.H_plus.QuotSpace := P.H_plus.compactSpace_quotSpace
  have : T2Space P.G_plus.QuotSpace := P.G_plus.t2Space_quotSpace P.G_plus_isUSC
  have : CompactSpace P.G_plus.QuotSpace := P.G_plus.compactSpace_quotSpace
  have : CompactSpace P.bdryS := isCompact_iff_compactSpace.mp P.isClosed_bdryS.isCompact
  have : CompactSpace HandleBoundary :=
    isCompact_iff_compactSpace.mp isClosed_handleBoundary.isCompact
  have : T2Space P.CollaredSkyscraper := P.collarHomeo.isEmbedding.t2Space
  have : CompactSpace P.CollaredSkyscraper := P.collarHomeo.symm.compactSpace
  -- Step 1: Assemble BKKPR Diagram (28.9): `α`, `q`, `ℵ : H_col ≃ₜ Q_col`, `q_col : G_col.QuotSpace ≃ₜ Q_col`.
  obtain ⟨α, hα_agree⟩ := alpha_shrink_skyscraper P
  obtain ⟨q, hq_des, -⟩ := P.commonQuotient
  let bdryQ : Set P.H_plus.QuotSpace := P.H_plus.proj '' HandleBoundary
  have hα_bdry_img : α '' HandleBoundary = bdryQ := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (hα_agree p (Or.inr hp)).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, hα_agree p (Or.inr hp)⟩
  let α_bdry : HandleBoundary ≃ₜ bdryQ :=
    (α.image HandleBoundary).trans (Homeomorph.setCongr hα_bdry_img)
  have hα_bdry_coe : ∀ p : HandleBoundary, (α_bdry p).1 = α p.1 := fun _ => rfl
  let Q_col := AttachCollar P.H_plus.QuotSpace bdryQ Subtype.val
  obtain ⟨aleph, haleph_inl, haleph_inr⟩ :=
    attachCollar_map_homeomorph (i₁ := (Subtype.val : HandleBoundary → StandardHandleH))
      (i₂ := (Subtype.val : bdryQ → P.H_plus.QuotSpace)) α α_bdry
      (fun p => (hα_bdry_coe p).symm)
  let β_bdryFun : P.bdryS → bdryQ := fun b =>
    ⟨q (P.G_plus.proj b.1), by
      rw [hq_des ⟨b.1, P.bdryS_subset_Design_S b.2⟩]
      exact ⟨(P.Psi ⟨b.1, P.bdryS_subset_Design_S b.2⟩).1,
        (P.Psi_mem_handleBoundary_iff _).mpr b.2, rfl⟩⟩
  have hβ_bdry_cont : Continuous β_bdryFun :=
    (q.continuous.comp (P.G_plus.proj_continuous.comp continuous_subtype_val)).subtype_mk _
  have hβ_bdry_inj : Function.Injective β_bdryFun := fun b₁ b₂ h =>
    P.G_plus_proj_inj_on_bdry (q.injective (congrArg Subtype.val h))
  have hβ_bdry_surj : Function.Surjective β_bdryFun := by
    rintro ⟨_, p, hp, rfl⟩
    let d : P.Design_S := P.Psi.symm ⟨p, P.handleBoundary_subset_Design_H hp⟩
    have hd_bdry : d.1 ∈ P.bdryS :=
      (P.Psi_mem_handleBoundary_iff d).mp (by
        have hEq : (P.Psi d).1 = p := congrArg Subtype.val (P.Psi.apply_symm_apply _)
        exact hEq.symm ▸ hp)
    refine ⟨⟨d.1, hd_bdry⟩, Subtype.ext ?_⟩
    change q (P.G_plus.proj d.1) = P.H_plus.proj p
    rw [hq_des d]
    exact congrArg P.H_plus.proj (congrArg Subtype.val (P.Psi.apply_symm_apply _))
  let β_bdry : P.bdryS ≃ₜ bdryQ :=
    hβ_bdry_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective β_bdryFun ⟨hβ_bdry_inj, hβ_bdry_surj⟩)
  obtain ⟨e_quot, he_quot_inl, he_quot_inr⟩ :=
    attachCollar_quotient_homeomorph P.G_plus (Subtype.val : P.bdryS → S)
      P.G_plus_proj_inj_on_bdry
  obtain ⟨e_toQcol, he_toQcol_inl, he_toQcol_inr⟩ :=
    attachCollar_map_homeomorph (i₁ := P.G_plus.proj ∘ (Subtype.val : P.bdryS → S))
      (i₂ := (Subtype.val : bdryQ → P.H_plus.QuotSpace)) q β_bdry (fun _ => rfl)
  let q_col : P.G_col.QuotSpace ≃ₜ Q_col := e_quot.symm.trans e_toQcol
  have hq_col_inl : ∀ x : S,
      q_col (P.G_col.proj (attachCollarInl Subtype.val x)) =
        attachCollarInl Subtype.val (q (P.G_plus.proj x)) := by
    intro x
    change e_toQcol (e_quot.symm (P.G_col.proj (attachCollarInl Subtype.val x))) = _
    rw [← he_quot_inl x, e_quot.symm_apply_apply, he_toQcol_inl]
  have hq_col_inr : ∀ (b : P.bdryS) (t : unitInterval),
      q_col (P.G_col.proj (attachCollarInr Subtype.val (b, t))) =
        attachCollarInr Subtype.val (β_bdry b, t) := by
    intro b t
    change e_toQcol (e_quot.symm (P.G_col.proj (attachCollarInr Subtype.val (b, t)))) = _
    rw [← he_quot_inr b t, e_quot.symm_apply_apply, he_toQcol_inr]
  obtain ⟨e_Hcol, he_Hcol_outer, he_Hcol_outer_img⟩ := handleCollar_homeomorph_ball4
  -- Step 2: Construct `f : C(Ball4, Ball4)` of BKKPR (28.10).
  let ψ_post : P.G_col.QuotSpace ≃ₜ Ball4 := q_col.trans (aleph.symm.trans e_Hcol)
  let fFun : Ball4 → Ball4 := fun y => ψ_post (P.G_col.proj (P.collarHomeo.symm y))
  let f : C(Ball4, Ball4) :=
    ⟨fFun, ψ_post.continuous.comp (P.G_col.proj_continuous.comp P.collarHomeo.symm.continuous)⟩
  have hf_surj : Function.Surjective f :=
    ψ_post.surjective.comp (P.G_col.proj_surjective.comp P.collarHomeo.symm.surjective)
  -- Step 3: Verify `f` restricts to a homeomorphism `e_bdry : BallBdry 4 ≃ₜ BallBdry 4`.
  let outerS : Set P.CollaredSkyscraper :=
    Set.range fun b : P.bdryS => attachCollarInr (Subtype.val : P.bdryS → S) (b, 1)
  have h_bdry_map : ∀ b : P.bdryS,
      ψ_post (P.G_col.proj (attachCollarInr Subtype.val (b, 1))) =
        sphereToBall4 (handleBoundaryHomeoUnitSphere4 (α_bdry.symm (β_bdry b))) := by
    intro b
    change e_Hcol (aleph.symm (q_col (P.G_col.proj (attachCollarInr Subtype.val (b, 1))))) = _
    rw [hq_col_inr b 1]
    have h1 : aleph.symm (attachCollarInr Subtype.val (β_bdry b, 1)) =
        attachCollarInr Subtype.val (α_bdry.symm (β_bdry b), 1) := by
      apply aleph.injective
      rw [aleph.apply_symm_apply, haleph_inr, α_bdry.apply_symm_apply]
    rw [h1, he_Hcol_outer]
  have hf_bdry_mem : ∀ x : BallBdry 4, f x.1 ∈ BallBdry 4 := by
    intro x
    have hx : x.1 ∈ P.collarHomeo '' outerS := P.collarHomeo_outer.symm ▸ x.2
    rcases hx with ⟨_, ⟨b, rfl⟩, hxb⟩
    change ψ_post (P.G_col.proj (P.collarHomeo.symm x.1)) ∈ BallBdry 4
    rw [← hxb, P.collarHomeo.symm_apply_apply, h_bdry_map b]
    exact (handleBoundaryHomeoUnitSphere4 (α_bdry.symm (β_bdry b))).2
  let e_bdryFun : BallBdry 4 → BallBdry 4 := fun x => ⟨f x.1, hf_bdry_mem x⟩
  have he_bdry_cont : Continuous e_bdryFun :=
    (f.continuous.comp continuous_subtype_val).subtype_mk _
  have he_bdry_inj : Function.Injective e_bdryFun := by
    intro x₁ x₂ hEq
    have hx₁ : x₁.1 ∈ P.collarHomeo '' outerS := P.collarHomeo_outer.symm ▸ x₁.2
    have hx₂ : x₂.1 ∈ P.collarHomeo '' outerS := P.collarHomeo_outer.symm ▸ x₂.2
    rcases hx₁ with ⟨_, ⟨b₁, rfl⟩, h₁⟩
    rcases hx₂ with ⟨_, ⟨b₂, rfl⟩, h₂⟩
    have hval : f x₁.1 = f x₂.1 := congrArg Subtype.val hEq
    change ψ_post (P.G_col.proj (P.collarHomeo.symm x₁.1)) =
      ψ_post (P.G_col.proj (P.collarHomeo.symm x₂.1)) at hval
    rw [← h₁, ← h₂, P.collarHomeo.symm_apply_apply, P.collarHomeo.symm_apply_apply,
      h_bdry_map b₁, h_bdry_map b₂] at hval
    have hb : b₁ = b₂ :=
      β_bdry.injective (α_bdry.symm.injective (handleBoundaryHomeoUnitSphere4.injective
        (isEmbedding_sphereToBall4.injective hval)))
    subst hb
    exact Subtype.ext (h₁.symm.trans h₂)
  have he_bdry_surj : Function.Surjective e_bdryFun := by
    intro y
    let u : UnitSphere 4 := ⟨y.1.1, y.2⟩
    let b : P.bdryS := β_bdry.symm (α_bdry (handleBoundaryHomeoUnitSphere4.symm u))
    let xVal : Ball4 := P.collarHomeo (attachCollarInr Subtype.val (b, 1))
    have hxB : xVal ∈ BallBdry 4 :=
      P.collarHomeo_outer ▸ ⟨attachCollarInr Subtype.val (b, 1), ⟨b, rfl⟩, rfl⟩
    refine ⟨⟨xVal, hxB⟩, Subtype.ext ?_⟩
    change ψ_post (P.G_col.proj (P.collarHomeo.symm xVal)) = y.1
    rw [show P.collarHomeo.symm xVal = attachCollarInr Subtype.val (b, 1) from
      P.collarHomeo.symm_apply_apply _, h_bdry_map b]
    simp only [b, β_bdry.apply_symm_apply, α_bdry.symm_apply_apply,
      handleBoundaryHomeoUnitSphere4.apply_symm_apply]
    exact Subtype.ext rfl
  have : CompactSpace (BallBdry 4) := isCompact_iff_compactSpace.mp (isClosed_ballBdry 4).isCompact
  let e_bdry : BallBdry 4 ≃ₜ BallBdry 4 :=
    he_bdry_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e_bdryFun ⟨he_bdry_inj, he_bdry_surj⟩)
  -- Step 4: Closed set `E ⊆ Ball4`, exact preimage `f ⁻¹' E = γ '' Ẽ`, and homeomorphism `f⁻¹(E) ≃ₜ E`.
  let externalCollarH : Set CollaredHandleH :=
    Set.range (attachCollarInr (Subtype.val : HandleBoundary → StandardHandleH))
  let E_Hcol : Set CollaredHandleH :=
    externalCollarH ∪ (attachCollarInl Subtype.val '' attachingCollarH)
  let E : Set Ball4 := e_Hcol '' E_Hcol
  have hE_closed : IsClosed E := by
    have : T2Space CollaredHandleH := e_Hcol.isEmbedding.t2Space
    have hc1 : IsCompact externalCollarH :=
      isCompact_range (continuous_quotient_mk'.comp continuous_inr)
    have hc2 :
        IsCompact (attachCollarInl (Subtype.val : HandleBoundary → StandardHandleH) ''
          attachingCollarH) :=
      isClosed_attachingCollarH.isCompact.image (continuous_quotient_mk'.comp continuous_inl)
    exact ((hc1.union hc2).image e_Hcol.continuous).isClosed
  have hE_bdry : BallBdry 4 ⊆ E := by
    rw [← he_Hcol_outer_img]
    refine Set.image_mono (Set.Subset.trans ?_ Set.subset_union_left)
    rintro _ ⟨p, rfl⟩
    exact ⟨(p, 1), rfl⟩
  have hpre_E : f ⁻¹' E = P.collarHomeo '' P.fixedCollarRegionS := by
    ext y
    obtain ⟨a, rfl⟩ := P.collarHomeo.surjective y
    have hmem_lhs : P.collarHomeo a ∈ f ⁻¹' E ↔ q_col (P.G_col.proj a) ∈ aleph '' E_Hcol := by
      change e_Hcol (aleph.symm (q_col (P.G_col.proj (P.collarHomeo.symm (P.collarHomeo a))))) ∈
          e_Hcol '' E_Hcol ↔ _
      rw [P.collarHomeo.symm_apply_apply]
      constructor
      · rintro ⟨w, hw, hEq⟩
        have hw' : aleph.symm (q_col (P.G_col.proj a)) = w := e_Hcol.injective hEq.symm
        exact ⟨w, hw, by rw [← hw', aleph.apply_symm_apply]⟩
      · rintro ⟨w, hw, hEq⟩
        exact ⟨w, hw, by rw [← hEq, aleph.symm_apply_apply]⟩
    have hmem_rhs : P.collarHomeo a ∈ P.collarHomeo '' P.fixedCollarRegionS ↔
        a ∈ P.fixedCollarRegionS :=
      ⟨fun ⟨a', ha', hEq⟩ => P.collarHomeo.injective hEq ▸ ha', fun ha => ⟨a, ha, rfl⟩⟩
    rw [hmem_lhs, hmem_rhs]
    have haleph_E : aleph '' E_Hcol =
        Set.range (attachCollarInr (Subtype.val : bdryQ → P.H_plus.QuotSpace)) ∪
        attachCollarInl Subtype.val '' (P.H_plus.proj '' attachingCollarH) := by
      ext z
      constructor
      · rintro ⟨w, (⟨⟨p, t⟩, rfl⟩ | ⟨p, hp, rfl⟩), rfl⟩
        · exact Or.inl ⟨(α_bdry p, t), (haleph_inr p t).symm⟩
        · refine Or.inr ⟨P.H_plus.proj p, ⟨p, hp, rfl⟩, ?_⟩
          rw [haleph_inl p, hα_agree p (Or.inl hp)]
      · rintro (⟨⟨u, t⟩, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
        · refine ⟨attachCollarInr Subtype.val (α_bdry.symm u, t), Or.inl ⟨(α_bdry.symm u, t), rfl⟩, ?_⟩
          rw [haleph_inr, α_bdry.apply_symm_apply]
        · refine ⟨attachCollarInl Subtype.val p, Or.inr ⟨p, hp, rfl⟩, ?_⟩
          rw [haleph_inl p, hα_agree p (Or.inl hp)]
    rw [haleph_E]
    rcases attachCollar_eq_inl_or_inr_pos (Subtype.val : P.bdryS → S) a with
      ⟨x, rfl⟩ | ⟨b, t, -, rfl⟩
    · rw [hq_col_inl x]
      constructor
      · rintro (hExt | ⟨_, ⟨p, hpCol, rfl⟩, hEq⟩)
        · have hmem : q (P.G_plus.proj x) ∈ Set.range (Subtype.val : bdryQ → P.H_plus.QuotSpace) :=
            (attachCollarInl_mem_range_inr_iff Subtype.val _).mp hExt
          rcases hmem with ⟨u, hu⟩
          let b : P.bdryS := β_bdry.symm u
          have hqb : q (P.G_plus.proj b.1) = u.1 := congrArg Subtype.val (β_bdry.apply_symm_apply u)
          have hGeq : P.G_plus.proj x = P.G_plus.proj b.1 :=
            q.injective (hu.symm.trans hqb.symm)
          have hxb : x = b.1 := by
            rcases P.G_plus.proj_eq_iff.mp hGeq with h | ⟨Δ, hΔ, _, hbΔ⟩
            · exact h
            · exact (Set.disjoint_left.mp (P.G_plus_disjoint Δ hΔ) hbΔ (Or.inr b.2)).elim
          subst hxb
          exact Or.inl ⟨(b, 0), attachCollarInr_eq_inl_zero Subtype.val b⟩
        · have hqEq : q (P.G_plus.proj x) = P.H_plus.proj p :=
            (attachCollarInl_injective Subtype.val hEq).symm
          let d : P.Design_S := P.Psi.symm ⟨p, P.attachingCollarH_subset_Design_H hpCol⟩
          have hd_col : d.1 ∈ P.attachingCollarS :=
            (P.Psi_mem_attachingCollarH_iff d).mp (by
              have hEq' : (P.Psi d).1 = p := congrArg Subtype.val (P.Psi.apply_symm_apply _)
              exact hEq'.symm ▸ hpCol)
          have hqd : q (P.G_plus.proj d.1) = P.H_plus.proj p := by
            rw [hq_des d]
            exact congrArg P.H_plus.proj (congrArg Subtype.val (P.Psi.apply_symm_apply _))
          have hGeq : P.G_plus.proj x = P.G_plus.proj d.1 := q.injective (hqEq.trans hqd.symm)
          have hxd : x = d.1 := by
            rcases P.G_plus.proj_eq_iff.mp hGeq with h | ⟨Δ, hΔ, _, hdΔ⟩
            · exact h
            · exact (Set.disjoint_left.mp (P.G_plus_disjoint Δ hΔ) hdΔ (Or.inl hd_col)).elim
          subst hxd
          exact Or.inr ⟨d.1, hd_col, rfl⟩
      · rintro (hExt | ⟨x', hx'Col, hEq⟩)
        · have hxB : x ∈ P.bdryS := by
            have := (attachCollarInl_mem_range_inr_iff Subtype.val x).mp hExt
            rcases this with ⟨b, rfl⟩
            exact b.2
          left
          rw [attachCollarInl_mem_range_inr_iff]
          exact ⟨β_bdry ⟨x, hxB⟩, rfl⟩
        · have hxx' : x = x' := (attachCollarInl_injective Subtype.val hEq).symm
          subst hxx'
          right
          have hxD : x ∈ P.Design_S := P.attachingCollarS_subset_Design_S hx'Col
          refine ⟨P.H_plus.proj (P.Psi ⟨x, hxD⟩).1,
            ⟨(P.Psi ⟨x, hxD⟩).1, (P.Psi_mem_attachingCollarH_iff ⟨x, hxD⟩).mpr hx'Col, rfl⟩, ?_⟩
          rw [hq_des ⟨x, hxD⟩]
    · rw [hq_col_inr b t]
      exact ⟨fun _ => Or.inl ⟨(b, t), rfl⟩, fun _ => Or.inl ⟨(β_bdry b, t), rfl⟩⟩
  have hE_inj : ∀ x₁ x₂ : Ball4, f x₁ = f x₂ → f x₁ ∈ E → x₁ = x₂ := by
    intro x₁ x₂ hEq hx₁E
    have hx₁_pre : x₁ ∈ f ⁻¹' E := hx₁E
    rw [hpre_E] at hx₁_pre
    rcases hx₁_pre with ⟨a₁, ha₁E, rfl⟩
    obtain ⟨a₂, rfl⟩ := P.collarHomeo.surjective x₂
    have hproj : P.G_col.proj a₁ = P.G_col.proj a₂ := by
      have h1 : ψ_post (P.G_col.proj a₁) = ψ_post (P.G_col.proj a₂) := by
        simpa [f, fFun, P.collarHomeo.symm_apply_apply] using hEq
      exact ψ_post.injective h1
    rcases P.G_col.proj_eq_iff.mp hproj with h | ⟨_, ⟨Δ, hΔ, rfl⟩, ⟨x, hxΔ, hxa₁⟩, _⟩
    · rw [h]
    · exfalso
      rcases ha₁E with ⟨⟨b, t⟩, hbt⟩ | ⟨x', hx'Col, hx'a₁⟩
      · have hrel : AttachCollarRel (Subtype.val : P.bdryS → S) (Sum.inr (b, t)) (Sum.inl x) :=
          Quotient.exact (hbt.trans hxa₁.symm)
        exact Set.disjoint_left.mp (P.G_plus_disjoint Δ hΔ) hxΔ (Or.inr (hrel.2.symm ▸ b.2))
      · have hxx' : x = x' := attachCollarInl_injective Subtype.val (hxa₁.trans hx'a₁.symm)
        exact Set.disjoint_left.mp (P.G_plus_disjoint Δ hΔ) hxΔ (Or.inl (hxx'.symm ▸ hx'Col))
  let eEFun : ↥(f ⁻¹' E) → ↥E := fun x => ⟨f x.1, x.2⟩
  have heE_cont : Continuous eEFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
  have heE_inj : Function.Injective eEFun := fun x₁ x₂ h =>
    Subtype.ext (hE_inj x₁.1 x₂.1 (congrArg Subtype.val h) x₁.2)
  have heE_surj : Function.Surjective eEFun := fun y => by
    obtain ⟨x, hx⟩ := hf_surj y.1
    exact ⟨⟨x, show f x ∈ E from hx ▸ y.2⟩, Subtype.ext hx⟩
  have : CompactSpace ↥(f ⁻¹' E) :=
    isCompact_iff_compactSpace.mp (hE_closed.preimage f.continuous).isCompact
  let eE : ↥(f ⁻¹' E) ≃ₜ ↥E :=
    heE_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective eEFun ⟨heE_inj, heE_surj⟩)
  -- Step 5: Verify `hnull` (Lemma 28.24) and `hND` (Lemma 28.25) for `f : Ball4 → Ball4`.
  have hnull_f :
      IsNullCollection {T : Set Ball4 | ∃ y ∈ SingularValues f, T = f ⁻¹' {y}} := by
    refine (lemma_28_24_nullity_in_ball4 P).1.mono ?_
    rintro T ⟨y, hySing, rfl⟩
    have hpre_eq : f ⁻¹' {y} = P.collarHomeo '' (P.G_col.proj ⁻¹' {ψ_post.symm y}) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image]
      constructor
      · intro hz
        refine ⟨P.collarHomeo.symm z, ?_, P.collarHomeo.apply_symm_apply z⟩
        exact ψ_post.injective (by simpa [f, fFun, ψ_post.apply_symm_apply] using hz)
      · rintro ⟨a, ha, rfl⟩
        change ψ_post (P.G_col.proj (P.collarHomeo.symm (P.collarHomeo a))) = y
        rw [P.collarHomeo.symm_apply_apply, show P.G_col.proj a = ψ_post.symm y from ha,
          ψ_post.apply_symm_apply]
    have hnt : (P.G_col.proj ⁻¹' {ψ_post.symm y}).Nontrivial := by
      change (f ⁻¹' {y}).Nontrivial at hySing
      rw [hpre_eq] at hySing
      rcases hySing with ⟨_, ⟨a₁, ha₁, rfl⟩, _, ⟨a₂, ha₂, rfl⟩, hne⟩
      exact ⟨a₁, ha₁, a₂, ha₂, fun h => hne (congrArg _ h)⟩
    rcases P.G_col.preimage_proj_singleton_eq_or_singleton (ψ_post.symm y) with
      ⟨E', hE', hfib⟩ | ⟨a, hfib⟩
    · exact ⟨E', hE', by rw [hpre_eq, hfib]⟩
    · exfalso
      rw [hfib] at hnt
      exact Set.not_nontrivial_singleton hnt
  have hND_f : IsNowhereDense (SingularValues f) :=
    lemma_28_25_nowhereDense_singularImage_ball4 P ψ_post
  -- Step 6: Invoke the 4D Ball to Ball Theorem (`BallToBall.ball_to_ball_theorem_4d`)!
  have happrox :=
    ball_to_ball_theorem_4d f hf_surj e_bdry (fun _ => rfl) E hE_closed hE_bdry
      eE (fun _ => rfl) hnull_f hND_f
  obtain ⟨h_ball, hh_agree, -⟩ := happrox 1 one_pos
  -- Step 7: Pull `h_ball : Ball4 ≃ₜ Ball4` back to `β_col : S_col ≃ₜ G_col.QuotSpace`.
  let β_col : P.CollaredSkyscraper ≃ₜ P.G_col.QuotSpace :=
    (P.collarHomeo.trans h_ball).trans ψ_post.symm
  refine ⟨β_col, fun a ha => ?_⟩
  change ψ_post.symm (h_ball (P.collarHomeo a)) = P.G_col.proj a
  have hmem : P.collarHomeo a ∈ f ⁻¹' E := hpre_E.symm ▸ ⟨a, ha, rfl⟩
  rw [hh_agree (P.collarHomeo a) hmem]
  change ψ_post.symm (ψ_post (P.G_col.proj (P.collarHomeo.symm (P.collarHomeo a)))) = P.G_col.proj a
  rw [P.collarHomeo.symm_apply_apply, ψ_post.symm_apply_apply]

/-- **Part 2 — The β-Shrink Theorem on `S` (BKKPR §28.6.3)**:
Restricting `beta_shrink_collared_skyscraper` from `S_col` to `S` via
`DesignQuotient.restrict_homeomorph_of_range_image` produces the exact β-shrink homeomorphism
`β : S ≃ₜ G_plus.QuotSpace` agreeing with `G_plus.proj` on `attachingCollarS ∪ ∂S`. -/
theorem beta_shrink_skyscraper
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (P : SkyscraperDesignPackage S) :
    ∃ β : S ≃ₜ P.G_plus.QuotSpace,
      ∀ x ∈ P.attachingCollarS ∪ P.bdryS, β x = P.G_plus.proj x := by
  have : T2Space P.CollaredSkyscraper := P.collarHomeo.isEmbedding.t2Space
  have : CompactSpace P.CollaredSkyscraper := P.collarHomeo.symm.compactSpace
  obtain ⟨β_col, hβ_col⟩ := beta_shrink_collared_skyscraper P
  have : T2Space P.G_col.QuotSpace := β_col.symm.isEmbedding.t2Space
  have : CompactSpace P.G_plus.QuotSpace := P.G_plus.compactSpace_quotSpace
  obtain ⟨e_quot, he_quot_inl, he_quot_inr⟩ :=
    attachCollar_quotient_homeomorph P.G_plus (Subtype.val : P.bdryS → S)
      P.G_plus_proj_inj_on_bdry
  have : T2Space (AttachCollar P.G_plus.QuotSpace P.bdryS (P.G_plus.proj ∘ Subtype.val)) :=
    e_quot.isEmbedding.t2Space
  let iS : S → P.CollaredSkyscraper := attachCollarInl Subtype.val
  let iQ : P.G_plus.QuotSpace → P.G_col.QuotSpace :=
    e_quot ∘ attachCollarInl (P.G_plus.proj ∘ Subtype.val)
  have hiS : IsEmbedding iS := (isClosedEmbedding_attachCollarInl Subtype.val).isEmbedding
  have hiQ : IsEmbedding iQ :=
    e_quot.isEmbedding.comp (isClosedEmbedding_attachCollarInl _).isEmbedding
  have hiQ_proj : ∀ x : S, iQ (P.G_plus.proj x) = P.G_col.proj (iS x) := he_quot_inl
  -- Show `β_col` maps the open external collar `(range iS)ᶜ` onto `(range iQ)ᶜ`, hence
  -- `β_col '' range iS = range iQ`!
  have hcompl_img : β_col '' (Set.range iS)ᶜ = (Set.range iQ)ᶜ := by
    ext y
    constructor
    · rintro ⟨a, ha_not, rfl⟩ ⟨z, hz⟩
      rcases attachCollar_eq_inl_or_inr_pos (Subtype.val : P.bdryS → S) a with
        ⟨x, rfl⟩ | ⟨b, t, ht, rfl⟩
      · exact ha_not ⟨x, rfl⟩
      · have hmem : attachCollarInr Subtype.val (b, t) ∈ P.fixedCollarRegionS :=
          Or.inl ⟨(b, t), rfl⟩
        rw [hβ_col _ hmem, ← he_quot_inr b t] at hz
        have hEq := e_quot.injective hz
        exact attachCollarInr_ne_inl_of_pos (P.G_plus.proj ∘ Subtype.val) ht z hEq.symm
    · intro hy_not
      let w := e_quot.symm y
      rcases attachCollar_eq_inl_or_inr_pos (P.G_plus.proj ∘ (Subtype.val : P.bdryS → S)) w with
        ⟨z, hz⟩ | ⟨b, t, ht, hbt⟩
      · exfalso
        apply hy_not
        refine ⟨z, ?_⟩
        change e_quot (attachCollarInl _ z) = y
        rw [← hz, e_quot.apply_symm_apply]
      · refine ⟨attachCollarInr Subtype.val (b, t), ?_, ?_⟩
        · rintro ⟨x, hx⟩
          exact attachCollarInr_ne_inl_of_pos Subtype.val ht x hx.symm
        · have hmem : attachCollarInr Subtype.val (b, t) ∈ P.fixedCollarRegionS :=
            Or.inl ⟨(b, t), rfl⟩
          rw [hβ_col _ hmem, ← he_quot_inr b t, ← hbt, e_quot.apply_symm_apply]
  have himg : β_col '' Set.range iS = Set.range iQ := by
    have h1 := Set.image_compl_eq β_col.bijective (s := Set.range iS)
    rw [h1] at hcompl_img
    exact compl_injective hcompl_img
  obtain ⟨β, hβ⟩ := restrict_homeomorph_of_range_image hiS hiQ β_col himg
  refine ⟨β, fun x hx => ?_⟩
  apply hiQ.injective
  rw [hβ x, hiQ_proj x]
  have hmem : iS x ∈ P.fixedCollarRegionS := by
    rcases hx with hxCol | hxB
    · exact Or.inr ⟨x, hxCol, rfl⟩
    · exact Or.inl ⟨(⟨x, hxB⟩, 0), attachCollarInr_eq_inl_zero Subtype.val ⟨x, hxB⟩⟩
  exact hβ_col (iS x) hmem

/-! ## Section 5: Part 3 — BKKPR Theorem 27.1 (`skyscraper_standard_theorem_27_1`) & Smooth DET Bridge -/

/-- **BKKPR Theorem 27.1 (Skyscrapers Are Standard)**:
Given ANY `SkyscraperDesignPackage S` satisfying (H1)–(H4), combining `alpha_shrink_skyscraper`,
`holes_gaps_common_quotient`, and `beta_shrink_skyscraper` yields an exact relative homeomorphism
`e : S ≃ₜ StandardHandle` such that:
1. `e` restricts to the identity on the attaching region `S¹ × D²`: `e (attachingHomeo p) = p`,
2. `e` maps `∂S` onto `HandleBoundary` and `S \ ∂S` onto `handleInterior`,
3. `e` agrees with the design homeomorphism `Ψ` on `attachingCollarS ∪ ∂S`, and in particular
   identifies the attaching collars `c₋(∂₋S × [0, 1]) → C₋(∂₋H × [0, 1])`! -/
theorem skyscraper_standard_theorem_27_1
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (P : SkyscraperDesignPackage S) :
    ∃ e : S ≃ₜ StandardHandle,
      (∀ p : attachingRegion, e (P.attachingHomeo p).1 = p.1) ∧
      e '' P.bdryS = HandleBoundary ∧
      e '' P.bdrySᶜ = handleInterior ∧
      (∀ x : P.Design_S, x.1 ∈ P.attachingCollarS ∪ P.bdryS → e x.1 = (P.Psi x).1) ∧
      (∀ (p : attachingRegion) (t : unitInterval),
        e (P.collarMinusS (P.attachingHomeo p) t) = collarMinus (attachingRegionEquivH p) t) := by
  obtain ⟨α, hα_agree⟩ := alpha_shrink_skyscraper P
  obtain ⟨q, hq_des, -⟩ := P.commonQuotient
  obtain ⟨β, hβ_agree⟩ := beta_shrink_skyscraper P
  let e : S ≃ₜ StandardHandle :=
    ((β.trans q).trans α.symm).trans standardHandleH_homeomorph_standardHandle
  have he_agree : ∀ x : P.Design_S, x.1 ∈ P.attachingCollarS ∪ P.bdryS → e x.1 = (P.Psi x).1 := by
    intro x hx
    change α.symm (q (β x.1)) = (P.Psi x).1
    rw [hβ_agree x.1 hx, hq_des x]
    have hΨ_mem : (P.Psi x).1 ∈ attachingCollarH ∪ HandleBoundary := by
      rcases hx with hxCol | hxB
      · exact Or.inl ((P.Psi_mem_attachingCollarH_iff x).mpr hxCol)
      · exact Or.inr ((P.Psi_mem_handleBoundary_iff x).mpr hxB)
    rw [← hα_agree (P.Psi x).1 hΨ_mem, α.symm_apply_apply]
  have he_bdry : e '' P.bdryS = HandleBoundary := by
    ext y
    constructor
    · rintro ⟨x, hxB, rfl⟩
      rw [he_agree ⟨x, P.bdryS_subset_Design_S hxB⟩ (Or.inr hxB)]
      exact (P.Psi_mem_handleBoundary_iff _).mpr hxB
    · intro hyB
      let x : P.Design_S := P.Psi.symm ⟨y, P.handleBoundary_subset_Design_H hyB⟩
      have hxB : x.1 ∈ P.bdryS :=
        (P.Psi_mem_handleBoundary_iff x).mp (by
          have hEq : (P.Psi x).1 = y := congrArg Subtype.val (P.Psi.apply_symm_apply _)
          exact hEq.symm ▸ hyB)
      refine ⟨x.1, hxB, ?_⟩
      rw [he_agree x (Or.inr hxB)]
      exact congrArg Subtype.val (P.Psi.apply_symm_apply _)
  have he_int : e '' P.bdrySᶜ = handleInterior := by
    rw [Set.image_compl_eq e.bijective, he_bdry, handleInterior_eq_compl_handleBoundary]
  refine ⟨e, ?_, he_bdry, he_int, he_agree, ?_⟩
  · intro p
    let x : P.Design_S :=
      ⟨(P.attachingHomeo p).1,
        P.bdryS_subset_Design_S (P.attachingBdryS_subset_bdryS (P.attachingHomeo p).2)⟩
    have hxB : x.1 ∈ P.bdryS := P.attachingBdryS_subset_bdryS (P.attachingHomeo p).2
    exact (he_agree x (Or.inr hxB)).trans (P.Psi_attaching p)
  · intro p t
    let x : P.Design_S :=
      ⟨P.collarMinusS (P.attachingHomeo p) t,
        P.attachingCollarS_subset_Design_S ⟨(P.attachingHomeo p, t), rfl⟩⟩
    have hxCol : x.1 ∈ P.attachingCollarS := ⟨(P.attachingHomeo p, t), rfl⟩
    exact (he_agree x (Or.inl hxCol)).trans (P.Psi_collarMinus p t)

/-- **Direct Bridge to `SmoothDETInterface.EmbeddedSkyscraper.IsStandard`**:
Every `EmbeddedSkyscraper b` admitting a `SkyscraperDesignPackage` satisfies `S.IsStandard`
(BKKPR Theorem 27.1), ready to plug directly into
`SmoothDETInterface.controlledDETOutput_of_standard_skyscrapers`! -/
theorem embeddedSkyscraper_isStandard_of_design
    {M : Type*} [TopologicalSpace M] {K : Set M} {b : FramedDiskBoundary M K}
    (S : EmbeddedSkyscraper b)
    (P : SkyscraperDesignPackage S.carrier)
    (hAtt : ∀ p : attachingRegion, S.attaching p = (P.attachingHomeo p).1)
    (hInt : S.interiorSet = P.bdrySᶜ) :
    S.IsStandard := by
  obtain ⟨e, he_att, -, he_int, -, -⟩ := skyscraper_standard_theorem_27_1 P
  exact ⟨e, fun p => by rw [hAtt p, he_att p], by rw [hInt, he_int]⟩

/-- **End-to-End Controlled Disc Embedding Assembly from Skyscraper Design Packages**:
Combines `embeddedSkyscraper_isStandard_of_design` with
`SmoothDETInterface.controlledDETOutput_of_standard_skyscrapers` to produce a full
`ControlledDETOutput P ε` directly from a locally finite, pairwise disjoint, `ε`-controlled
family of embedded skyscrapers equipped with `SkyscraperDesignPackage`s! -/
theorem controlledDETOutput_of_design_skyscrapers
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ ε : ControlRadius} {K : Set M} {ι : Type*}
    (P : ControlledDETInput r δ K ι)
    (S : ∀ i, EmbeddedSkyscraper (P.boundary i))
    (D : ∀ i, SkyscraperDesignPackage (S i).carrier)
    (hAtt : ∀ i (p : attachingRegion), (S i).attaching p = ((D i).attachingHomeo p).1)
    (hInt : ∀ i, (S i).interiorSet = (D i).bdrySᶜ)
    (hDisj : Pairwise (fun i j => Disjoint (Set.range (S i).embed) (Set.range (S j).embed)))
    (hLF : LocallyFinite (fun i => Set.range (S i).embed))
    (hSmall : ∀ i, HasControlDiameter r ε (Set.range (S i).embed)) :
    Nonempty (ControlledDETOutput P ε) :=
  controlledDETOutput_of_standard_skyscrapers P S
    (fun i => embeddedSkyscraper_isStandard_of_design (S i) (D i) (hAtt i) (hInt i))
    hDisj hLF hSmall

end Poincare4DModern.Core
