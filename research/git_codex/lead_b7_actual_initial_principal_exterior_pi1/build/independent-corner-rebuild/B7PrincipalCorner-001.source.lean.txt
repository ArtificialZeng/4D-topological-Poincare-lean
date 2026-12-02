import B7PrincipalCornerMotion

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology unitInterval Function
open scoped ContinuousMap
namespace Poincare4D.B7InitialPrincipal

open FiniteBranchingPlumbingTower (LevelTree)
open FiniteKinkPorts (Base bandRadius outerRadius outer_band_mem_base)
open GlobalSelfPlumbing (Plane)
open B7PositiveRoot B7PositiveFaceCover
open B7AnnularAccess (cornerFree)
open B7Roof (positiveFace sign rootBlock)
open B7WholeExterior (negativeCorner)
open PlacementContract (negativeFace)
open DifferentialGeometry.Topology

variable {n : ℕ}

variable (s : Fin n → Bool)

private theorem outside_negative_iff (p : OutsideRim n) :
    (outsideToPositive s p).val ∈ negativeFace s ↔ ‖p.1.val‖ = outerRadius n := by
  change FiniteKinkPlumbing.outsideInclusion s (outsideRimIn p) ∈
    range (FiniteCorrectedOuterMark.correctedMark s) ↔ _
  rw [FiniteCorrectedOuterMark.range_correctedMark]
  constructor
  · rintro ⟨q,hq⟩
    have h := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).injective hq
    have he := congrArg (fun x : FiniteKinkPorts.Outside n => ‖x.1.val‖) h
    exact he.symm.trans (mem_sphere_zero_iff_norm.mp q.1.property)
  · intro h
    let q : FiniteKinkPorts.OuterTorus n :=
      (⟨p.1.val,mem_sphere_zero_iff_norm.mpr h⟩,(outsideRimIn p).2)
    exact ⟨q,rfl⟩

private theorem cell_off_negative (p : BoundaryCells n) :
    (cellToPositive s p).val ∉ negativeFace s := by
  intro hx
  change (cellToPositive s p).val ∈ range (FiniteCorrectedOuterMark.correctedMark s) at hx
  rw [FiniteCorrectedOuterMark.range_correctedMark] at hx
  obtain ⟨q,hq⟩ := hx
  have hnormal : ‖q.2.val‖ = GlobalSelfPlumbing.normalRadius := by
    apply (BlockSpineConstruction.positive_outside_iff s (FiniteKinkPorts.outerMark q)).1
    rw [show FiniteKinkPlumbing.outsideInclusion s (FiniteKinkPorts.outerMark q) =
      (cellToPositive s p).val from hq]
    exact (cellToPositive s p).property
  let v : OutsideRim n := ((FiniteKinkPorts.outerMark q).1,⟨q.2.val,mem_sphere_zero_iff_norm.mpr hnormal⟩)
  have hv : cellToPositive s p = outsideToPositive s v := Subtype.ext hq.symm
  obtain ⟨a,_,ha⟩ := (cell_eq_outside_iff s p v).1 hv
  have hvn : ‖v.1.val‖ = outerRadius n := mem_sphere_zero_iff_norm.mp q.1.property
  have hb := clipOutside_attachment (1 : I) a
  have hc := congrArg (fun p : OutsideRim n => ‖p.1.val‖) hb
  change ‖clipFactor 1 (attachOutside a).1 • (attachOutside a).1.val‖ =
    ‖(attachOutside a).1.val‖ at hc
  rw [clip_scaled_norm,ha,hvn] at hc
  have hlt : clipRadius n 1 < outerRadius n := by norm_num [clipRadius]
  rw [min_eq_left hlt.le] at hc
  exact hlt.ne hc

variable (Q : LevelTree)

def cornerMotion : C(I × ↥(positiveFace Q),↥(positiveFace Q)) :=
  ⟨fun p => H Q (cornerPush (sign Q) p.1 ((H Q).symm p.2)),
    (H Q).continuous.comp ((continuous_cornerPush (sign Q)).comp
      (continuous_fst.prodMk ((H Q).symm.continuous.comp continuous_snd)))⟩

theorem cornerMotion_cells (t : I) (x : BoundaryCells (Q.kinkCount 0 (FiniteBranchingPlumbingTower.rootVertex Q))) :
    cornerMotion Q (t,H Q (cell (sign Q) x)) = H Q (cell (sign Q) x) := by
  change H Q (cornerPush (sign Q) t ((H Q).symm (H Q (cell (sign Q) x)))) = _
  rw [Homeomorph.symm_apply_apply,cornerPush_cell]

private theorem not_corner_iff (x : PlacementContract.PositiveBoundary (sign Q)) :
    (positiveBoundaryIntoRoof Q x).val ∉ negativeCorner Q ↔ x.val ∉ negativeFace (sign Q) := by
  constructor
  · intro h hx
    exact h ⟨x.val,⟨x.property,hx⟩,rfl⟩
  · intro h hx
    obtain ⟨y,hy,he⟩ := hx
    exact h ((B7Roof.rootBlock_embedding Q).injective he ▸ hy.2)

private theorem cornerMotion_read (t : I) (x : ↥(positiveFace Q))
    (h : t = 1 ∨ x.val ∉ negativeCorner Q) :
    (cornerMotion Q (t,x)).val ∈ cornerFree Q := by
  refine ⟨(cornerMotion Q (t,x)).property,?_⟩
  obtain ⟨y,rfl⟩ := (H Q).surjective x
  obtain ⟨c,rfl⟩ := Quot.exists_rep y
  cases c with
  | inl c =>
    change (cornerMotion Q (t,H Q (cell (sign Q) c))).val ∉ negativeCorner Q
    rw [cornerMotion_cells]
    exact (not_corner_iff Q _).2 (cell_off_negative (sign Q) c)
  | inr p =>
    change (H Q (cornerPush (sign Q) t ((H Q).symm (H Q (outside (sign Q) p))))).val ∉ negativeCorner Q
    rw [Homeomorph.symm_apply_apply,cornerPush_outside]
    apply (not_corner_iff Q _).2
    change (outsideToPositive (sign Q) (clipOutside t p)).val ∉ _
    rw [outside_negative_iff]
    change ‖clipFactor t p.1 • p.1.val‖ ≠ _
    rw [clip_scaled_norm]
    rcases h with ht | hp
    · subst t
      exact ne_of_lt ((min_le_left _ _).trans_lt (by norm_num [clipRadius]))
    · have hn : ‖p.1.val‖ ≠ outerRadius _ := fun he =>
        ((not_corner_iff Q (outsideToPositive (sign Q) p)).1 hp)
          ((outside_negative_iff (sign Q) p).2 he)
      have hp' : ‖p.1.val‖ < outerRadius _ :=
        lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.property.1) hn
      exact ne_of_lt ((min_le_right _ _).trans_lt hp')

def cornerInclusion : C(↥(cornerFree Q),↥(positiveFace Q)) := ContinuousMap.inclusion sdiff_subset

def cornerReturn : C(↥(positiveFace Q),↥(cornerFree Q)) :=
  ⟨fun x => ⟨(cornerMotion Q (1,x)).val,cornerMotion_read Q 1 x (Or.inl rfl)⟩,
    (continuous_subtype_val.comp ((cornerMotion Q).continuous.comp
      (continuous_const.prodMk continuous_id))).subtype_mk _⟩

theorem cornerMotion_zero (x : ↥(positiveFace Q)) : cornerMotion Q (0,x) = x := by
  change H Q (cornerPush (sign Q) 0 ((H Q).symm x)) = x
  rw [cornerPush_zero,Homeomorph.apply_symm_apply]

def cornerEquiv : ↥(cornerFree Q) ≃ₕ ↥(positiveFace Q) where
  toFun := cornerInclusion Q
  invFun := cornerReturn Q
  left_inv := ⟨(show (ContinuousMap.id _).Homotopy ((cornerReturn Q).comp (cornerInclusion Q)) from {
    toFun := fun p => ⟨(cornerMotion Q (p.1,cornerInclusion Q p.2)).val,
      cornerMotion_read Q p.1 (cornerInclusion Q p.2) (Or.inr p.2.property.2)⟩
    continuous_toFun := (continuous_subtype_val.comp ((cornerMotion Q).continuous.comp
      (continuous_fst.prodMk ((cornerInclusion Q).continuous.comp continuous_snd)))).subtype_mk _
    map_zero_left := fun x => Subtype.ext (congrArg (fun z : ↥(positiveFace Q) => z.val)
      (cornerMotion_zero Q (cornerInclusion Q x)))
    map_one_left := fun _ => rfl }).symm⟩
  right_inv := ⟨(show (ContinuousMap.id _).Homotopy ((cornerInclusion Q).comp (cornerReturn Q)) from {
    toFun := cornerMotion Q
    continuous_toFun := (cornerMotion Q).continuous
    map_zero_left := cornerMotion_zero Q
    map_one_left := fun _ => rfl }).symm⟩

theorem corner_inclusion_pi1_bijective (x : ↥(cornerFree Q)) :
    Function.Bijective (FundamentalGroup.map (cornerInclusion Q) x) :=
  B7Exterior.equiv_pi1 (cornerEquiv Q) x

end Poincare4D.B7InitialPrincipal
