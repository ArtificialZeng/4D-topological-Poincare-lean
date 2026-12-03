import Poincare4DModern.Core.BKKPR13_2ModelPuncturedTorusBing4D

/-!
# Cubical U-bars and the product obstruction for the marked punctured torus

The two proposed cubical U-bars are compact, disjoint, and avoid the equatorial
wall. The marked complement cannot be compared with the punctured-torus model
by a three-dimensional map crossed with the identity on an interval. The
obstruction is a singleton normal slice of the given A-basis attaching region.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric
open Poincare4DModern.Decomposition

namespace PuncturedTorusUBar

/-- The inverted U-bar in the `x = 0` slab. -/
def barA : Set (ℝ × ℝ × ℝ) :=
  Icc (-(1 / 4 : ℝ)) (1 / 4) ×ˢ
    ((Icc (-(3 / 2 : ℝ)) (-1) ×ˢ Icc (-1) (2 / 3)) ∪
      (Icc (-(3 / 2 : ℝ)) (3 / 2) ×ˢ Icc (1 / 3) (2 / 3)) ∪
      (Icc (1 : ℝ) (3 / 2) ×ˢ Icc (-1) (2 / 3)))

/-- The upright U-bar in the `y = 0` slab. -/
def barB : Set (ℝ × ℝ × ℝ) :=
  (Icc (-(3 / 2 : ℝ)) (-1) ×ˢ
      (Icc (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Icc (-(2 / 3 : ℝ)) 1)) ∪
    (Icc (-(3 / 2 : ℝ)) (3 / 2) ×ˢ
      (Icc (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Icc (-(2 / 3 : ℝ)) (-(1 / 3 : ℝ)))) ∪
    (Icc (1 : ℝ) (3 / 2) ×ˢ
      (Icc (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Icc (-(2 / 3 : ℝ)) 1))

theorem isCompact_barA : IsCompact barA :=
  isCompact_Icc.prod
    (((isCompact_Icc.prod isCompact_Icc).union (isCompact_Icc.prod isCompact_Icc)).union
      (isCompact_Icc.prod isCompact_Icc))

theorem isCompact_barB : IsCompact barB :=
  ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).union
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).union
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

theorem disjoint_bars : Disjoint barA barB := by
  rw [Set.disjoint_left]
  rintro ⟨x, y, z⟩ ⟨⟨hx₁, hx₂⟩, ha⟩ hb
  change (_ ∨ _) ∨ _ at hb
  rcases hb with (⟨⟨_, hx⟩, _⟩ | ⟨_, ⟨⟨hy₁, hy₂⟩, ⟨_, hz₂⟩⟩⟩) | ⟨⟨hx, _⟩, _⟩
  · linarith
  · change (_ ∨ _) ∨ _ at ha
    rcases ha with (⟨⟨_, hy⟩, _⟩ | ⟨_, ⟨hz₁, _⟩⟩) | ⟨⟨hy, _⟩, _⟩ <;> linarith
  · linarith

/-- Both bars stay strictly away from the four equatorial faces of the ambient box. -/
theorem bars_avoid_equatorial_wall :
    barA ∪ barB ⊆ Ioo (-2 : ℝ) 2 ×ˢ (Ioo (-2 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 1) := by
  rintro ⟨x, y, z⟩ (ha | hb)
  · rcases ha with ⟨⟨hx₁, hx₂⟩, ha⟩
    change (_ ∨ _) ∨ _ at ha
    rcases ha with (h | h) | h <;> rcases h with ⟨⟨hy₁, hy₂⟩, ⟨hz₁, hz₂⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩⟩
  · change (_ ∨ _) ∨ _ at hb
    rcases hb with (h | h) | h <;> rcases h with ⟨⟨hx₁, hx₂⟩, ⟨⟨hy₁, hy₂⟩, ⟨hz₁, hz₂⟩⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩⟩

/-- The two end squares of `barA` lie on the bottom face. -/
theorem barA_inter_end_faces :
    barA ∩ {p | p.2.2 = -1 ∨ p.2.2 = 1} =
      Icc (-(1 / 4 : ℝ)) (1 / 4) ×ˢ
        ((Icc (-(3 / 2 : ℝ)) (-1) ∪ Icc 1 (3 / 2)) ×ˢ ({-1} : Set ℝ)) := by
  ext ⟨x, y, z⟩
  constructor
  · rintro ⟨ha, hz | hz⟩ <;> change z = _ at hz <;> subst z
    · rcases ha with ⟨hx, ha⟩
      change (_ ∨ _) ∨ _ at ha
      rcases ha with (⟨hy, _⟩ | ⟨_, ⟨hz, _⟩⟩) | ⟨hy, _⟩
      · exact ⟨hx, Or.inl hy, rfl⟩
      · linarith
      · exact ⟨hx, Or.inr hy, rfl⟩
    · norm_num [barA, mem_prod, mem_union, mem_Icc] at ha
  · intro h
    rcases h with ⟨hx, hy, hz⟩
    change z = -1 at hz
    subst z
    refine ⟨⟨hx, ?_⟩, Or.inl rfl⟩
    change (_ ∨ _) ∨ _
    have hz : (-1 : ℝ) ∈ Icc (-1) (2 / 3) := by norm_num
    rcases hy with hy | hy
    · exact Or.inl (Or.inl ⟨hy, hz⟩)
    · exact Or.inr ⟨hy, hz⟩

/-- The two end squares of `barB` lie on the top face. -/
theorem barB_inter_end_faces :
    barB ∩ {p | p.2.2 = -1 ∨ p.2.2 = 1} =
      (Icc (-(3 / 2 : ℝ)) (-1) ∪ Icc 1 (3 / 2)) ×ˢ
        (Icc (-(1 / 4 : ℝ)) (1 / 4) ×ˢ ({1} : Set ℝ)) := by
  ext ⟨x, y, z⟩
  constructor
  · rintro ⟨hb, hz | hz⟩ <;> change z = _ at hz <;> subst z
    · norm_num [barB, mem_prod, mem_union, mem_Icc] at hb
    · change (_ ∨ _) ∨ _ at hb
      rcases hb with (⟨hx, hy, _⟩ | ⟨_, _, ⟨_, hz⟩⟩) | ⟨hx, hy, _⟩
      · exact ⟨Or.inl hx, hy, rfl⟩
      · linarith
      · exact ⟨Or.inr hx, hy, rfl⟩
  · intro h
    rcases h with ⟨hx, hy, hz⟩
    change z = 1 at hz
    subst z
    refine ⟨?_, Or.inr rfl⟩
    change (_ ∨ _) ∨ _
    have hz : (1 : ℝ) ∈ Icc (-(2 / 3 : ℝ)) 1 := by norm_num
    rcases hx with hx | hx
    · exact Or.inl (Or.inl ⟨hx, hy, hz⟩)
    · exact Or.inr ⟨hx, hy, hz⟩

end PuncturedTorusUBar

private def basisACoordinates (p : attachingRegion) : (BoundaryS1 × BoundaryS1) × ClosedD2 :=
  ((⟨p.1.1.1, p.2⟩,
    ⟨rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 0) torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩),
    ⟨rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 1) torusBaseE0,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩)

private lemma basisACoordinates_eq
    (q : torusPunctured2D) (v : ClosedD2) (p : attachingRegion)
    (h : torusBasisAMap p = (modelPuncturedTorusProductHomeo (q, v)).1) :
    basisACoordinates p = (q.1, v) :=
  torusThickMap_injOn h

/-- At the maximum transverse angle of the A-band, the transverse disc
forces its other coordinate to be zero. The normal slice is a singleton. -/
theorem torusBasisAMap_exists_singleton_normal_slice :
    ∃ (q : torusPunctured2D) (v₀ : ClosedD2), ∀ v : ClosedD2,
      (modelPuncturedTorusProductHomeo (q, v)).1 ∈ range torusBasisAMap ↔ v = v₀ := by
  let e : BoundaryS1 := ⟨torusBaseE0, mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
  let p₀ : attachingRegion := ⟨(boundaryS1ToD2 e, boundaryS1ToD2 e), e.2⟩
  let z₀ : modelPuncturedTorus4D := ⟨torusBasisAMap p₀, torusBasisAMap_mem_model p₀⟩
  let qv := modelPuncturedTorusProductHomeo.symm z₀
  have hz₀ : (modelPuncturedTorusProductHomeo (qv.1, qv.2)).1 = torusBasisAMap p₀ :=
    congrArg Subtype.val (modelPuncturedTorusProductHomeo.apply_symm_apply z₀)
  refine ⟨qv.1, qv.2, fun v => ⟨?_, ?_⟩⟩
  · rintro ⟨p, hp⟩
    have hcoords := basisACoordinates_eq qv.1 v p hp
    have hcoords₀ := basisACoordinates_eq qv.1 qv.2 p₀ hz₀.symm
    have hφ := congrArg (fun a : BoundaryS1 × BoundaryS1 => a.2.1 1)
      ((congrArg Prod.fst hcoords).trans (congrArg Prod.fst hcoords₀).symm)
    change (rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 0) torusAntiE0) 1 =
      (rotAngle2D ((1 / 8 : ℝ) * 1) torusAntiE0) 1 at hφ
    have hsin : Real.sin ((1 / 8 : ℝ) * p.1.2.1 0) = Real.sin (1 / 8) := by
      simpa [rotAngle2D, torusAntiE0] using hφ
    have hx_abs : |p.1.2.1 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans
        (norm_le_one_of_closedD2 p.1.2)
    have hx : p.1.2.1 0 = 1 := by
      obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx_abs
      have harg := Real.strictMonoOn_sin.injOn
        (show (1 / 8 : ℝ) * p.1.2.1 0 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
          ⟨by linarith [Real.one_le_pi_div_two], by linarith [Real.one_le_pi_div_two]⟩)
        (show (1 / 8 : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
          ⟨by linarith [Real.one_le_pi_div_two], by linarith [Real.one_le_pi_div_two]⟩)
        hsin
      linarith
    have hnorm := norm_le_one_of_closedD2 p.1.2
    have hsq : ‖p.1.2.1‖ ^ 2 ≤ (1 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [norm_sq_euc2, hx] at hsq
    have hy : p.1.2.1 1 = 0 := by
      apply sq_eq_zero_iff.mp
      exact le_antisymm (by linarith only [hsq]) (sq_nonneg _)
    have hv : (basisACoordinates p).2 = (basisACoordinates p₀).2 := by
      apply Subtype.ext
      change rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 1) torusBaseE0 =
        rotAngle2D ((1 / 8 : ℝ) * 0) torusBaseE0
      rw [hy]
    exact (congrArg Prod.snd hcoords).symm.trans (hv.trans (congrArg Prod.snd hcoords₀))
  · rintro rfl
    exact ⟨p₀, hz₀.symm⟩

/-- For any way of splitting the normal disc into two coordinates, the A-region
cannot be the inverse image of a side tube crossed with a nontrivial interval
under a map of the form `(q, z, w) ↦ (f (q, z), w)`. -/
theorem torusBasisAMap_no_product_sideTube
    {Z W X : Type*} [Nontrivial W]
    (coord : ClosedD2 ≃ Z × W) (f : torusPunctured2D × Z → X) (sideTube : Set X) :
    ¬ ∀ (q : torusPunctured2D) (v : ClosedD2),
      (modelPuncturedTorusProductHomeo (q, v)).1 ∈ range torusBasisAMap ↔
        f (q, (coord v).1) ∈ sideTube := by
  intro h
  obtain ⟨q, v₀, hslice⟩ := torusBasisAMap_exists_singleton_normal_slice
  obtain ⟨w, hw⟩ := exists_ne (coord v₀).2
  let v := coord.symm ((coord v₀).1, w)
  have hv : coord v = ((coord v₀).1, w) := coord.apply_symm_apply _
  have ht := (h q v₀).mp ((hslice v₀).mpr rfl)
  have hv₀ : v = v₀ := (hslice v).mp ((h q v).mpr (by rwa [hv]))
  exact hw ((congrArg Prod.snd hv).symm.trans (congrArg (Prod.snd ∘ coord) hv₀))

/-- Exact pointwise marking identifies the A-region with the inverse image of
the whole attaching face of the first carved ball. -/
theorem ModelPuncturedTorusSliceDiscModel.mem_range_basisA_iff
    (T : ModelPuncturedTorusSliceDiscModel) (z : modelPuncturedTorus4D) :
    z.1 ∈ range torusBasisAMap ↔
      (T.homeo z).1 ∈ T.carved.ballEmb false '' attachingBoundaryH := by
  constructor
  · rintro ⟨p, hp⟩
    have hz : z = ⟨torusBasisAMap p, torusBasisAMap_mem_model p⟩ := Subtype.ext hp.symm
    exact ⟨p.1, mem_sphere_zero_iff_norm.mp p.2, by rw [hz, T.homeo_basisA]⟩
  · rintro ⟨u, hu, he⟩
    let p : attachingRegion := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
    let zp : modelPuncturedTorus4D := ⟨torusBasisAMap p, torusBasisAMap_mem_model p⟩
    have h : T.homeo zp = T.homeo z := Subtype.ext ((T.homeo_basisA p).trans he)
    exact ⟨p, congrArg Subtype.val (T.homeo.injective h)⟩

/-- Any model with the prescribed pointwise A-marking rules out the proposed
product factorization when its first carved ball has a product attaching face. -/
theorem ModelPuncturedTorusSliceDiscModel.no_product_sideTube
    (T : ModelPuncturedTorusSliceDiscModel)
    {Z W X : Type*} [Nontrivial W]
    (coord : ClosedD2 ≃ Z × W) (f : torusPunctured2D × Z → X) (sideTube : Set X) :
    ¬ ∀ (q : torusPunctured2D) (v : ClosedD2),
      (T.homeo (modelPuncturedTorusProductHomeo (q, v))).1 ∈
          T.carved.ballEmb false '' attachingBoundaryH ↔
        f (q, (coord v).1) ∈ sideTube := by
  intro h
  exact torusBasisAMap_no_product_sideTube coord f sideTube fun q v =>
    (T.mem_range_basisA_iff (modelPuncturedTorusProductHomeo (q, v))).trans (h q v)

#print axioms PuncturedTorusUBar.barA
#print axioms PuncturedTorusUBar.barB
#print axioms PuncturedTorusUBar.isCompact_barA
#print axioms PuncturedTorusUBar.isCompact_barB
#print axioms PuncturedTorusUBar.disjoint_bars
#print axioms PuncturedTorusUBar.bars_avoid_equatorial_wall
#print axioms PuncturedTorusUBar.barA_inter_end_faces
#print axioms PuncturedTorusUBar.barB_inter_end_faces
#print axioms torusBasisAMap_exists_singleton_normal_slice
#print axioms torusBasisAMap_no_product_sideTube
#print axioms ModelPuncturedTorusSliceDiscModel.mem_range_basisA_iff
#print axioms ModelPuncturedTorusSliceDiscModel.no_product_sideTube

end Poincare4DModern.Core
