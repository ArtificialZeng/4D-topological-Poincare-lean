import TargetOuterCutPerimeter

/-! Bijectivity of the actual four original outer-cut edges. The L-shaped
ceiling image and its original endpoint equations are already proved. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
open Set Topology
open Poincare4D.UnitSquareBoundaryExtension

theorem perim_floor (s : Bool) (p : boundary) (h : p.val.2=0) :
    outerPerimeterMap s p=(0,p.val.1) :=
  fourEdges_floor normalizedFloor normalizedOuter (normalizedCeiling s) normalizedCentral p h

theorem perim_ceiling (s : Bool) (p : boundary) (h : p.val.2=1) :
    outerPerimeterMap s p=normalizedCeiling s p.val.1 :=
  fourEdges_ceiling normalizedFloor normalizedOuter (normalizedCeiling s) normalizedCentral p h

theorem perim_central (s : Bool) (p : boundary) (h : p.val.1=0) :
    outerPerimeterMap s p=normalizedCentral p.val.2 := by
  apply fourEdges_central normalizedFloor normalizedOuter (normalizedCeiling s) normalizedCentral
  · apply Prod.ext <;> apply Subtype.ext <;> simp [normalizedFloor,normalizedCentral]
  · rw [normalizedCeiling_zero]
    apply Prod.ext <;> apply Subtype.ext <;> simp [centralPoint,normalizedCentral]
  · exact h

theorem perim_outer (s : Bool) (p : boundary) (h : p.val.1=1) :
    outerPerimeterMap s p=(p.val.2,1) := by
  exact fourEdges_outer normalizedFloor normalizedOuter (normalizedCeiling s) normalizedCentral
    rfl (normalizedCeiling_one s) p h

private theorem remaining_side (p : boundary) (h0 : p.val.2 ≠ 0) (h1 : p.val.2 ≠ 1)
    (hu0 : p.val.1 ≠ 0) : p.val.1=1 := by
  rcases p.property with h | h | h | h
  · exact False.elim (hu0 (Subtype.ext h))
  · exact Subtype.ext h
  · exact False.elim (h0 (Subtype.ext h))
  · exact False.elim (h1 (Subtype.ext h))

private theorem ceiling_real_pos (s : Bool) (u : unitInterval) :
    0 < (normalizedCeiling s u).1.val := by
  have h : normalizedCeiling s u ∈ ceilingLShape := (range_normalizedCeiling s) ▸ ⟨u,rfl⟩
  rcases h with h | h
  · rw [h]; norm_num
  · exact centralFraction_between.1.trans_le h.2

private theorem ceiling_height_one_iff (s : Bool) (u : unitInterval) :
    (normalizedCeiling s u).2.val=1 ↔ u=1 := by
  constructor
  · intro hy
    have h : normalizedCeiling s u ∈ ceilingLShape := (range_normalizedCeiling s) ▸ ⟨u,rfl⟩
    have hx : (normalizedCeiling s u).1.val=1 := by
      rcases h with h | h
      · exact h
      · linarith [h.1]
    apply normalizedCeiling_injective s
    rw [normalizedCeiling_one]
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)
  · intro h; rw [h,normalizedCeiling_one]; rfl

private theorem ceiling_lower_iff (s : Bool) (u : unitInterval) :
    ((normalizedCeiling s u).2.val=0 ∧ (normalizedCeiling s u).1.val ≤ centralFraction) ↔ u=0 := by
  constructor
  · rintro ⟨hy,hx⟩
    have h : normalizedCeiling s u ∈ ceilingLShape := (range_normalizedCeiling s) ▸ ⟨u,rfl⟩
    have hx' : (normalizedCeiling s u).1.val=centralFraction := by
      rcases h with h | h
      · linarith [centralFraction_between.2]
      · linarith [h.2]
    apply normalizedCeiling_injective s
    rw [normalizedCeiling_zero]
    exact Prod.ext (Subtype.ext hx') (Subtype.ext hy)
  · intro h; rw [h,normalizedCeiling_zero]; exact ⟨rfl,le_rfl⟩

theorem perim_left_iff (s : Bool) (p : boundary) :
    (outerPerimeterMap s p).1.val=0 ↔ p.val.2=0 := by
  by_cases ht0 : p.val.2=0
  · rw [perim_floor s p ht0]
    simp [ht0]
  · by_cases ht1 : p.val.2=1
    · rw [perim_ceiling s p ht1]
      constructor
      · intro hc; have hp := ceiling_real_pos s p.val.1; linarith
      · exact fun h => False.elim (ht0 h)
    · by_cases hu0 : p.val.1=0
      · rw [perim_central s p hu0]
        change centralFraction*p.val.2.val=0 ↔ p.val.2=0
        constructor
        · intro h
          apply Subtype.ext
          change p.val.2.val=0
          exact (mul_eq_zero.mp h).resolve_left centralFraction_between.1.ne'
        · intro h; rw [h]; simp
      · rw [perim_outer s p (remaining_side p ht0 ht1 hu0)]
        change p.val.2.val=0 ↔ p.val.2=0
        exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

theorem perim_top_iff (s : Bool) (p : boundary) :
    (outerPerimeterMap s p).2.val=1 ↔ p.val.1=1 := by
  by_cases ht0 : p.val.2=0
  · rw [perim_floor s p ht0]
    change p.val.1.val=1 ↔ p.val.1=1
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  · by_cases ht1 : p.val.2=1
    · rw [perim_ceiling s p ht1]
      exact ceiling_height_one_iff s p.val.1
    · by_cases hu0 : p.val.1=0
      · rw [perim_central s p hu0]
        change (0:ℝ)=1 ↔ p.val.1=1
        simp [hu0]
      · have hu1 := remaining_side p ht0 ht1 hu0
        rw [perim_outer s p hu1]
        simp [hu1]

theorem perim_lower_iff (s : Bool) (p : boundary) :
    ((outerPerimeterMap s p).2.val=0 ∧ (outerPerimeterMap s p).1.val ≤ centralFraction) ↔ p.val.1=0 := by
  by_cases ht0 : p.val.2=0
  · rw [perim_floor s p ht0]
    change (p.val.1.val=0 ∧ (0:ℝ) ≤ centralFraction) ↔ p.val.1=0
    constructor
    · intro h; exact Subtype.ext h.1
    · intro h; exact ⟨congrArg Subtype.val h,centralFraction_between.1.le⟩
  · by_cases ht1 : p.val.2=1
    · rw [perim_ceiling s p ht1]
      exact ceiling_lower_iff s p.val.1
    · by_cases hu0 : p.val.1=0
      · rw [perim_central s p hu0]
        change ((0:ℝ)=0 ∧ centralFraction*p.val.2.val ≤ centralFraction) ↔ p.val.1=0
        constructor
        · exact fun _ => hu0
        · intro _; exact ⟨rfl,by nlinarith [p.val.2.property.2,centralFraction_between.1]⟩
      · have hu1 := remaining_side p ht0 ht1 hu0
        rw [perim_outer s p hu1]
        change ((1:ℝ)=0 ∧ p.val.2.val ≤ centralFraction) ↔ p.val.1=0
        simp [hu1]

theorem outerBoundaryMap_injective (s : Bool) : Function.Injective (outerBoundaryMap s) := by
  intro p q h
  have he : outerPerimeterMap s p=outerPerimeterMap s q := congrArg Subtype.val h
  apply Subtype.ext
  by_cases ht0 : p.val.2=0
  · have hq0 : q.val.2=0 := (perim_left_iff s q).mp (he ▸ (perim_left_iff s p).mpr ht0)
    rw [perim_floor s p ht0,perim_floor s q hq0] at he
    exact Prod.ext (congrArg Prod.snd he) (ht0.trans hq0.symm)
  · by_cases hu1 : p.val.1=1
    · have hq1 : q.val.1=1 := (perim_top_iff s q).mp (he ▸ (perim_top_iff s p).mpr hu1)
      rw [perim_outer s p hu1,perim_outer s q hq1] at he
      exact Prod.ext (hu1.trans hq1.symm) (congrArg Prod.fst he)
    · by_cases hu0 : p.val.1=0
      · have hq0 : q.val.1=0 := (perim_lower_iff s q).mp (he ▸ (perim_lower_iff s p).mpr hu0)
        rw [perim_central s p hu0,perim_central s q hq0] at he
        have ht := congrArg (fun z : Square => z.1.val) he
        exact Prod.ext (hu0.trans hq0.symm) (Subtype.ext (by
          change centralFraction*p.val.2.val=centralFraction*q.val.2.val at ht
          nlinarith [centralFraction_between.1]))
      · have ht1 : p.val.2=1 := by
          rcases p.property with h | h | h | h
          · exact False.elim (hu0 (Subtype.ext h))
          · exact False.elim (hu1 (Subtype.ext h))
          · exact False.elim (ht0 (Subtype.ext h))
          · exact Subtype.ext h
        have hqt0 : q.val.2 ≠ 0 := by intro h; apply ht0; exact (perim_left_iff s p).mp (he.symm ▸ (perim_left_iff s q).mpr h)
        have hqu1 : q.val.1 ≠ 1 := by intro h; apply hu1; exact (perim_top_iff s p).mp (he.symm ▸ (perim_top_iff s q).mpr h)
        have hqu0 : q.val.1 ≠ 0 := by intro h; apply hu0; exact (perim_lower_iff s p).mp (he.symm ▸ (perim_lower_iff s q).mpr h)
        have hqt1 : q.val.2=1 := by
          rcases q.property with h | h | h | h
          · exact False.elim (hqu0 (Subtype.ext h))
          · exact False.elim (hqu1 (Subtype.ext h))
          · exact False.elim (hqt0 (Subtype.ext h))
          · exact Subtype.ext h
        rw [perim_ceiling s p ht1,perim_ceiling s q hqt1] at he
        exact Prod.ext (normalizedCeiling_injective s he) (ht1.trans hqt1.symm)

theorem outerBoundaryMap_surjective (s : Bool) : Function.Surjective (outerBoundaryMap s) := by
  intro z
  rcases z.property with hx0 | hx1 | hy0 | hy1
  · let p : boundary := ⟨(z.val.2,0),Or.inr (Or.inr (Or.inl rfl))⟩
    refine ⟨p,Subtype.ext ?_⟩
    change outerPerimeterMap s p=z.val
    rw [perim_floor s p rfl]
    exact Prod.ext (Subtype.ext hx0.symm) rfl
  · have hc : z.val ∈ ceilingLShape := Or.inl hx1
    obtain ⟨u,hu⟩ := (range_normalizedCeiling s).symm ▸ hc
    let p : boundary := ⟨(u,1),Or.inr (Or.inr (Or.inr rfl))⟩
    exact ⟨p,Subtype.ext ((perim_ceiling s p rfl).trans hu)⟩
  · by_cases hx : z.val.1.val ≤ centralFraction
    · let t : unitInterval := ⟨z.val.1.val/centralFraction,by
        constructor
        · exact div_nonneg z.val.1.property.1 centralFraction_between.1.le
        · rw [div_le_one centralFraction_between.1]; exact hx⟩
      let p : boundary := ⟨(0,t),Or.inl rfl⟩
      refine ⟨p,Subtype.ext ?_⟩
      change outerPerimeterMap s p=z.val
      rw [perim_central s p rfl]
      apply Prod.ext
      · apply Subtype.ext
        change centralFraction*(z.val.1.val/centralFraction)=z.val.1.val
        field_simp [centralFraction_between.1.ne']
      · exact Subtype.ext hy0.symm
    · have hc : z.val ∈ ceilingLShape := Or.inr ⟨hy0,(not_le.mp hx).le⟩
      obtain ⟨u,hu⟩ := (range_normalizedCeiling s).symm ▸ hc
      let p : boundary := ⟨(u,1),Or.inr (Or.inr (Or.inr rfl))⟩
      exact ⟨p,Subtype.ext ((perim_ceiling s p rfl).trans hu)⟩
  · let p : boundary := ⟨(1,z.val.1),Or.inr (Or.inl rfl)⟩
    refine ⟨p,Subtype.ext ?_⟩
    change outerPerimeterMap s p=z.val
    rw [perim_outer s p rfl]
    exact Prod.ext rfl (Subtype.ext hy1.symm)

/-- The proved original four-edge boundary homeomorphism, before disk extension. -/
def outerBoundaryHomeomorph (s : Bool) : boundary ≃ₜ boundary := by
  have hx : Continuous (fun p : Square => p.1.val) := continuous_subtype_val.comp continuous_fst
  have hy : Continuous (fun p : Square => p.2.val) := continuous_subtype_val.comp continuous_snd
  have hb : IsClosed boundary := by
    unfold boundary
    simp only [Set.ofPred_or]
    exact (isClosed_eq hx continuous_const).union
      ((isClosed_eq hx continuous_const).union
        ((isClosed_eq hy continuous_const).union (isClosed_eq hy continuous_const)))
  have : CompactSpace boundary := isCompact_iff_compactSpace.mp hb.isCompact
  exact (outerBoundaryMap s).continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (outerBoundaryMap s) ⟨outerBoundaryMap_injective s,outerBoundaryMap_surjective s⟩)

end Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
