import B1XMarks

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.B1X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5 H2F
open DifferentialGeometry.Topology A2X

private def segmentMotion {lo hi a₀ : WidthTwo} (h₀ : a₀ ∈ Icc lo hi) :
    C(unitInterval × ↥(Icc lo hi), ↥(Icc lo hi)) where
  toFun q := by
    let t := (q.1 : ℝ)
    let a := (q.2.val : ℝ)
    let b := (1-t)*(a₀ : ℝ) + t*a
    have htl : 0 ≤ t := q.1.property.1
    have htr : 0 ≤ 1-t := sub_nonneg.mpr q.1.property.2
    have h0lo : (lo : ℝ) ≤ (a₀ : ℝ) := h₀.1
    have h0hi : (a₀ : ℝ) ≤ (hi : ℝ) := h₀.2
    have halo : (lo : ℝ) ≤ a := q.2.property.1
    have hahi : a ≤ (hi : ℝ) := q.2.property.2
    have hlo := add_le_add (mul_le_mul_of_nonneg_left h0lo htr)
      (mul_le_mul_of_nonneg_left halo htl)
    have hhi := add_le_add (mul_le_mul_of_nonneg_left h0hi htr)
      (mul_le_mul_of_nonneg_left hahi htl)
    have hbl : (lo : ℝ) ≤ b := by dsimp [b]; nlinarith only [hlo]
    have hbh : b ≤ (hi : ℝ) := by dsimp [b]; nlinarith only [hhi]
    exact ⟨⟨b,lo.property.1.trans hbl,hbh.trans hi.property.2⟩,hbl,hbh⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have h1 : Continuous (fun q : unitInterval × ↥(Icc lo hi) => (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous (fun q : unitInterval × ↥(Icc lo hi) => (q.2.val : ℝ)) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    change Continuous (fun q : unitInterval × ↥(Icc lo hi) =>
      (1-(q.1 : ℝ))*(a₀ : ℝ) + (q.1 : ℝ)*(q.2.val : ℝ))
    fun_prop

private theorem segmentMotion_zero {lo hi a₀ : WidthTwo} (h₀ : a₀ ∈ Icc lo hi)
    (a : Icc lo hi) : (segmentMotion h₀ (0,a)).val = a₀ := by
  apply Subtype.ext
  change (1-(0:ℝ))*(a₀ : ℝ) + 0*(a.val : ℝ) = (a₀ : ℝ)
  ring

private theorem segmentMotion_one {lo hi a₀ : WidthTwo} (h₀ : a₀ ∈ Icc lo hi)
    (a : Icc lo hi) : (segmentMotion h₀ (1,a)).val = a.val := by
  apply Subtype.ext
  change (1-(1:ℝ))*(a₀ : ℝ) + 1*(a.val : ℝ) = (a.val : ℝ)
  ring

private theorem mark_in_slab {P : Type} [TopologicalSpace P] {U : Opens P}
    (K : BoundaryCollar U) (B : Set (P ⊕ U)) {lo hi a₀ : WidthTwo} (h₀ : a₀ ∈ Icc lo hi) :
    K.map '' (B ×ˢ {a₀}) ⊆ K.map '' (B ×ˢ Icc lo hi) :=
  image_mono (Set.prod_mono_right (singleton_subset_iff.mpr h₀))

variable {P : Type} [TopologicalSpace P] {U : Opens P}

/-- Actual deformation on the product part of an enlarged carrier. It
fixes the chosen horizontal slice throughout the homotopy. -/
def slabCornerRetraction (K : BoundaryCollar U) (B : Set (P ⊕ U))
    {lo hi a₀ : WidthTwo} (h₀ : a₀ ∈ Icc lo hi) (Z : RelTriad U)
    (hC : K.map '' (B ×ˢ Icc lo hi) ⊆ Z.carrier) :
    CornerRetractionR2 Z (K.map '' (B ×ˢ {a₀})) ((mark_in_slab K B h₀).trans hC) := by
  let A := K.map '' (B ×ˢ Icc lo hi)
  let F := K.map '' (B ×ˢ {a₀})
  let T := B ×ˢ Icc lo hi
  let D : Set Z.carrier := Subtype.val ⁻¹' A
  let e := K.embedding.homeomorphImage T
  let c : C(D, T) := ⟨fun x => e.symm ⟨x.val.val,x.property⟩,
    e.symm.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
  let v : C(T,F) :=
    ⟨fun q => ⟨K.map (q.val.1,a₀),⟨(q.val.1,a₀),⟨q.property.1,rfl⟩,rfl⟩⟩,
      (K.map.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk continuous_const)).subtype_mk _⟩
  let na : C(unitInterval × D, ↥(Icc lo hi)) :=
    (segmentMotion h₀).comp ⟨fun z => (z.1,⟨(c z.2).val.2,(c z.2).property.2⟩),
      continuous_fst.prodMk
        ((continuous_snd.comp (continuous_subtype_val.comp
          (c.continuous.comp continuous_snd))).subtype_mk _)⟩
  let mv : C(unitInterval × D, Z.carrier) :=
    ⟨fun z => ⟨K.map ((c z.2).val.1,(na z).val),
      hC ⟨((c z.2).val.1,(na z).val),⟨(c z.2).property.1,(na z).property⟩,rfl⟩⟩,
      (K.map.continuous.comp ((continuous_fst.comp (continuous_subtype_val.comp
        (c.continuous.comp continuous_snd))).prodMk
        (continuous_subtype_val.comp na.continuous))).subtype_mk _⟩
  refine {
    region := D
    contains := fun x _ => mark_in_slab K B h₀ x.property
    retract := v.comp c
    fixes := ?_
    deform := { toFun := mv, map_zero_left := ?_, map_one_left := ?_ } }
  · rintro ⟨x,hx⟩
    obtain ⟨⟨m,a⟩,⟨hm,ha⟩,rfl⟩ := hx
    have he : a = a₀ := ha
    subst a
    apply Subtype.ext
    change K.map ((e.symm (e ⟨(m,a₀),hm,h₀⟩)).val.1,a₀) = K.map (m,a₀)
    rw [e.symm_apply_apply]
  · intro x
    apply Subtype.ext
    change K.map ((c x).val.1,(na (0,x)).val) = K.map ((c x).val.1,a₀)
    rw [show (na (0,x)).val = a₀ from segmentMotion_zero h₀ _]
  · intro x
    apply Subtype.ext
    change K.map ((c x).val.1,(na (1,x)).val) = x.val.val
    have he : (na (1,x)).val = (c x).val.2 := segmentMotion_one h₀ _
    rw [he]
    change (e (e.symm ⟨x.val.val,x.property⟩)).val = x.val.val
    rw [e.apply_symm_apply]

variable [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ, Euclidean4) ∞ P]
variable {seed : OriginalRealization U} {O : AnchoredOutput seed} {w : Windows O} {i : ℕ}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

namespace OnActualSlabs

variable (D : FittedPatches w i) (hmf : w.middle i ≤ w.finish i)

theorem slabRegion_in_Yplus :
    (boundaryCollar U).map '' ((D.yAway ∪ D.yToward) ×ˢ Icc collarZero D.depth) ⊆
      (D.Yplus hmf).carrier :=
  subset_union_right

def lower : CornerRetractionR2 (D.Yplus hmf) (D.Yplus hmf).lower (D.Yplus hmf).lower_in :=
  slabCornerRetraction (boundaryCollar U) (D.yAway ∪ D.yToward)
    ⟨le_rfl,D.depth_pos.le⟩ (D.Yplus hmf) (slabRegion_in_Yplus D hmf)

def upper : CornerRetractionR2 (D.Yplus hmf) (D.Yplus hmf).upper (D.Yplus hmf).upper_in :=
  slabCornerRetraction (boundaryCollar U) (D.yAway ∪ D.yToward)
    ⟨D.depth_pos.le,le_rfl⟩ (D.Yplus hmf) (slabRegion_in_Yplus D hmf)

end OnActualSlabs

end Poincare4D.B1X
