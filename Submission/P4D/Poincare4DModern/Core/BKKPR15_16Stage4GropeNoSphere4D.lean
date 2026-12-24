import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4Prop16_2Gropes4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Sphere-free assembly of the controlled Proposition 16.2 geometry

This module separates the controlled height-two grope realization and seam-neighbourhood
construction from the independent problem of closing a transverse meridian sphere.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

private theorem seam_disjoint_outerHalf_noSphere
    {M : Type} [MetricSpace M] {K K_int : Set M}
    {b : FramedDiskBoundary M K_int} {b_full : FramedDiskBoundary M K}
    (C : OuterWhitneyCollar4D b b_full) :
    Disjoint (Set.range b.map) (C.collarMap '' outerCollarOuterHalf) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq, heq⟩
  have hp : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hseam_norm : ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖ = 1 / 2 := by
    rw [norm_smul, hp]
    norm_num
  have hnorm := congrArg (fun a : outerCollarAnnulus => ‖(a.1.1 : Euc 2)‖)
    (C.isEmbedding.injective (heq.trans (C.seam_eq p).symm))
  change ‖(q.1.1 : Euc 2)‖ = ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖ at hnorm
  change (1 / 2 : ℝ) < ‖(q.1.1 : Euc 2)‖ at hq
  rw [hnorm, hseam_norm] at hq
  exact (lt_irrefl _ hq)

section Controlled

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
variable {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
variable {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
variable (OG : TwoScaleProp16_1Output P δ_out η_fill)

set_option maxHeartbeats 600000 in
/-- Controlled collar-seam neighbourhoods for small realized gropes. The neighbourhood
contains the full carrier, except that the attaching region need not lie in its interior.
No transverse sphere is needed for this neighbourhood construction. -/
theorem exists_stage4_grope_neighborhoods_noSphere
    (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
    (hSmall : ∀ k, HasControlDiameter r
      (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
      (G_W k).toEmbeddedCappedGrope4D.carrier)
    (hOwn : ∀ k, Disjoint ((G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map)
      ((OG.outerCollar k).collarMap '' outerCollarClosedHalf))
    (hCross : ∀ k l, k ≠ l →
      Disjoint (G_W k).toEmbeddedCappedGrope4D.carrier
        (Set.range (OG.outerCollar l).collarMap)) :
    ∃ N₀ : OG.κ → Set M,
      (∀ k, Disjoint (N₀ k) OG.obstacleW) ∧
      (∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k)) ∧
      (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) ∧
      (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k)) ∧
      (∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf)) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap)) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hAnnulus : IsCompact (outerCollarAnnulus : Set StandardHandle) :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hAnnulus
  let A (k : OG.κ) := (G_W k).toEmbeddedCappedGrope4D.carrier
  let Foreign (k : OG.κ) := ⋃ l : {l : OG.κ // k ≠ l}, Set.range (OG.outerCollar l.1).collarMap
  let ClosedHalf (k : OG.κ) := (OG.outerCollar k).collarMap '' outerCollarClosedHalf
  have hK (k : OG.κ) : IsClosed (OG.obstacleW ∪ Foreign k) :=
    OG.isClosed_obstacleW.union
      ((OG.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion
        (fun l => (isCompact_range (OG.outerCollar l.1).isEmbedding.continuous).isClosed))
  have hA (k : OG.κ) : Disjoint (A k) (OG.obstacleW ∪ Foreign k) :=
    Disjoint.union_right (G_W k).toEmbeddedCappedGrope4D.disjoint_K
      (disjoint_iUnion_right.mpr fun l => hCross k l.1 l.2)
  have hExists (k : OG.κ) :
      ∃ U : Set M, A k ⊆ interior U ∧ Disjoint U (OG.obstacleW ∪ Foreign k) ∧
        HasControlDiameter r (gropeHeightRaisingRadius δ_out) U := by
    obtain ⟨U, _, hAU, hUavoid, _, _, hUsmall⟩ :=
      exists_disjoint_controlled_compact_nbhds P.continuous_r P.proper_r (hK k)
        (A := fun _ : Unit => A k)
        (fun _ => (G_W k).toEmbeddedCappedGrope4D.isCompact_carrier)
        (fun _ => hA k) (fun a b hab => (hab (Subsingleton.elim a b)).elim)
        (locallyFinite_of_finite _) (fun _ => hSmall k)
    exact ⟨U (), hAU (), hUavoid (), hUsmall ()⟩
  choose U hAU hUavoid hUsmall using hExists
  let V (k : OG.κ) := interior (U k) \ ClosedHalf k
  let N₀ (k : OG.κ) := V k ∪ Set.range (OG.b_W k).map
  have hNsub (k : OG.κ) : N₀ k ⊆ U k := by
    refine union_subset (Set.sdiff_subset.trans interior_subset) ?_
    exact (G_W k).toEmbeddedCappedGrope4D.bdry_subset_carrier.trans
      ((hAU k).trans interior_subset)
  have hVint (k : OG.κ) : V k ⊆ interior (N₀ k) :=
    interior_maximal Set.subset_union_left
      (isOpen_interior.sdiff
        (isCompact_outerCollarClosedHalf.image (OG.outerCollar k).isEmbedding.continuous).isClosed)
  have hForeign (k l : OG.κ) (hkl : k ≠ l) :
      Disjoint (N₀ k) (Set.range (OG.outerCollar l).collarMap) :=
    (hUavoid k).mono (hNsub k)
      ((Set.subset_iUnion (fun j : {j : OG.κ // k ≠ j} => Set.range (OG.outerCollar j.1).collarMap)
        ⟨l, hkl⟩).trans Set.subset_union_right)
  refine ⟨N₀, fun k => (hUavoid k).mono (hNsub k) Set.subset_union_left,
    fun k => (hUsmall k).mono (hNsub k), ?_, ?_, ?_, hForeign⟩
  · intro k x hx
    by_cases hb : x ∈ Set.range (OG.b_W k).map
    · exact Or.inr hb
    · exact Or.inl ⟨hAU k hx, fun hh => Set.disjoint_left.mp (hOwn k) ⟨hx, hb⟩ hh⟩
  · intro k x hx
    exact hVint k ⟨hAU k hx.1, fun hh => Set.disjoint_left.mp (hOwn k) hx hh⟩
  · intro k l
    by_cases hkl : k = l
    · subst l
      refine Disjoint.union_left ?_ (seam_disjoint_outerHalf_noSphere (OG.outerCollar k))
      rw [Set.disjoint_left]
      rintro x hx ⟨p, hp, rfl⟩
      change (1 / 2 : ℝ) < ‖(p.1.1 : Euc 2)‖ at hp
      have hp' : p ∈ outerCollarClosedHalf := hp.le
      exact hx.2 ⟨p, hp', rfl⟩
    · exact (hForeign k l hkl).mono_right (Set.image_subset_range _ _)

variable (T : ∀ k : OG.κ, Stage1PuncturedTubing (OG.b_W k)
  ((OG.outerCollar k).collarMap '' outerCollarInnerOpen))
variable (A : ∀ k : OG.κ, Stage2BasisAttachments (T k).stage)

/-- The geometric estimates required on the tubed surfaces and upper-stage
attachments themselves, before making any ambient neighbourhood choices.
The caps may meet other caps but must avoid the bodies across indices. -/
structure Prop16_2GropePieceControl where
  bodyPairwise : Pairwise (Disjoint on fun k : OG.κ => (A k).grope.bodyCarrier)
  openCapsAvoidForeignBody : ∀ k l : OG.κ, k ≠ l →
    Disjoint (A k).grope.openCapsCarrier (A l).grope.bodyCarrier
  bodyAvoidOwnExterior : ∀ k : OG.κ,
    Disjoint ((A k).grope.bodyCarrier \ Set.range (OG.b_W k).map)
      ((OG.outerCollar k).collarMap '' outerCollarClosedHalf)
  openCapsAvoidOwnExterior : ∀ k : OG.κ,
    Disjoint (A k).grope.openCapsCarrier ((OG.outerCollar k).collarMap '' outerCollarClosedHalf)
  bodyAndOpenCapsAvoidForeignCollar : ∀ k l : OG.κ, k ≠ l →
    Disjoint ((A k).grope.bodyCarrier ∪ (A k).grope.openCapsCarrier)
      (Set.range (OG.outerCollar l).collarMap)
  small : ∀ k : OG.κ,
    HasControlDiameter r (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
      ((A k).grope.bodyCarrier ∪ (A k).grope.openCapsCarrier)

set_option maxHeartbeats 800000 in
/-- Complete the sphere-free height-two grope clauses from smooth punctured-base tubing
and the stage-two basis attachments, keeping the original collar seam exactly. -/
theorem assemble_twoScale_prop16_2_gropes_noSphere
    (h : Prop16_2GropePieceControl OG T A) :
    ∃ (N₀ : OG.κ → Set M)
      (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)),
      (∀ k, Disjoint (N₀ k) OG.obstacleW) ∧
      (∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k)) ∧
      (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) ∧
      (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k)) ∧
      (∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf)) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap)) ∧
      Pairwise (fun k₁ k₂ =>
        Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
          (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ →
        Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
          (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        (G_W k).stage1.toThickened.intSet) := by
  let G_W (k : OG.κ) := (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints
  have hSmall (k : OG.κ) :
      HasControlDiameter r (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
        (G_W k).toEmbeddedCappedGrope4D.carrier := by
    simp only [G_W, SmoothModelGrope4D.toSmoothModelHeight2Grope4D_carrier]
    exact (h.small k).mono (stage4_grope_carrier_subset_body_union_openCaps _)
  have hOwn (k : OG.κ) :
      Disjoint ((G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map)
        ((OG.outerCollar k).collarMap '' outerCollarClosedHalf) := by
    simp only [G_W, SmoothModelGrope4D.toSmoothModelHeight2Grope4D_carrier]
    refine ((h.bodyAvoidOwnExterior k).union_left (h.openCapsAvoidOwnExterior k)).mono_left ?_
    rintro x ⟨hx, hnot⟩
    rcases stage4_grope_carrier_subset_body_union_openCaps _ hx with hb | hc
    · exact Or.inl ⟨hb, hnot⟩
    · exact Or.inr hc
  have hCross (k l : OG.κ) (hkl : k ≠ l) :
      Disjoint (G_W k).toEmbeddedCappedGrope4D.carrier
        (Set.range (OG.outerCollar l).collarMap) := by
    simp only [G_W, SmoothModelGrope4D.toSmoothModelHeight2Grope4D_carrier]
    exact (h.bodyAndOpenCapsAvoidForeignCollar k l hkl).mono_left
      (stage4_grope_carrier_subset_body_union_openCaps _)
  obtain ⟨N₀, hAvoid, hDiam, hGrope, hGropeInt, hOuter, hOther⟩ :=
    exists_stage4_grope_neighborhoods_noSphere OG G_W hSmall hOwn hCross
  refine ⟨N₀, G_W, hAvoid, hDiam, hGrope, hGropeInt, hOuter, hOther, ?_, ?_, ?_⟩
  · simpa only [G_W, SmoothModelGrope4D.toSmoothModelHeight2Grope4D_bodyCarrier]
      using h.bodyPairwise
  · intro k l hkl
    simp only [G_W, SmoothModelGrope4D.toSmoothModelHeight2Grope4D_capsCarrier,
      SmoothModelGrope4D.toSmoothModelHeight2Grope4D_bodyCarrier]
    exact ((h.bodyPairwise hkl).union_left (h.openCapsAvoidForeignBody k l hkl)).mono_left
      (subset_union_right.trans (stage4_grope_carrier_subset_body_union_openCaps _))
  · intro k
    exact ((T k).protected_subset_openPuncturedBase).trans
      (T k).stage.puncturedBaseInterior_subset_intSet

end Controlled

#print axioms exists_stage4_grope_neighborhoods_noSphere
#print axioms assemble_twoScale_prop16_2_gropes_noSphere

end Poincare4DModern.Core
