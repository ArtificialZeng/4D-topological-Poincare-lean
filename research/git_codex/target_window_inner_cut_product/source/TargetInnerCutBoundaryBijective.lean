import TargetInnerCutPerimeter

/-! The actual U-shaped ceiling, middle floor, and two distinct central edges
form a proved boundary bijection; no boundary certificate is an input. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut
open Set Topology
open Poincare4D.UnitSquareBoundaryExtension

private theorem remaining_side (p : boundary) (h0 : p.val.2 ≠ 0) (h1 : p.val.2 ≠ 1)
    (hu0 : p.val.1 ≠ 0) : p.val.1=1 := by
  rcases p.property with h | h | h | h
  · exact False.elim (hu0 (Subtype.ext h))
  · exact Subtype.ext h
  · exact False.elim (h0 (Subtype.ext h))
  · exact False.elim (h1 (Subtype.ext h))

private theorem ceiling_middle_false (s : Bool) (u : unitInterval)
    (hx : (normalizedInnerCeiling s u).1.val=0)
    (hl : lowerFraction ≤ (normalizedInnerCeiling s u).2.val)
    (hh : (normalizedInnerCeiling s u).2.val ≤ upperFraction) : False := by
  have h : normalizedInnerCeiling s u ∈ uBoundary := (range_normalizedInnerCeiling s) ▸ ⟨u,rfl⟩
  rcases h with h | h | h
  · have hr : (normalizedInnerCeiling s u).1.val=1 := congrArg Subtype.val h; linarith
  · have hr : (normalizedInnerCeiling s u).2.val=0 := congrArg Subtype.val h; linarith [fractions_order.1]
  · have hr : (normalizedInnerCeiling s u).2.val=1 := congrArg Subtype.val h; linarith [fractions_order.2.2]

private theorem ceiling_lower_iff (s : Bool) (u : unitInterval) :
    ((normalizedInnerCeiling s u).1.val=0 ∧ (normalizedInnerCeiling s u).2.val ≤ lowerFraction) ↔ u=0 := by
  constructor
  · rintro ⟨hx,hy⟩
    have h : normalizedInnerCeiling s u ∈ uBoundary := (range_normalizedInnerCeiling s) ▸ ⟨u,rfl⟩
    have hy0 : (normalizedInnerCeiling s u).2.val=0 := by
      rcases h with h | h | h
      · have hr : (normalizedInnerCeiling s u).1.val=1 := congrArg Subtype.val h; linarith
      · exact congrArg Subtype.val h
      · have hr : (normalizedInnerCeiling s u).2.val=1 := congrArg Subtype.val h; linarith [fractions_order.2.1,fractions_order.2.2]
    apply normalizedInnerCeiling_injective s
    rw [normalizedInnerCeiling_zero]
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hy0)
  · intro h; rw [h,normalizedInnerCeiling_zero]; exact ⟨rfl,fractions_order.1.le⟩

private theorem ceiling_upper_iff (s : Bool) (u : unitInterval) :
    ((normalizedInnerCeiling s u).1.val=0 ∧ upperFraction ≤ (normalizedInnerCeiling s u).2.val) ↔ u=1 := by
  constructor
  · rintro ⟨hx,hy⟩
    have h : normalizedInnerCeiling s u ∈ uBoundary := (range_normalizedInnerCeiling s) ▸ ⟨u,rfl⟩
    have hy1 : (normalizedInnerCeiling s u).2.val=1 := by
      rcases h with h | h | h
      · have hr : (normalizedInnerCeiling s u).1.val=1 := congrArg Subtype.val h; linarith
      · have hr : (normalizedInnerCeiling s u).2.val=0 := congrArg Subtype.val h; linarith [fractions_order.1,fractions_order.2.1]
      · exact congrArg Subtype.val h
    apply normalizedInnerCeiling_injective s
    rw [normalizedInnerCeiling_one]
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hy1)
  · intro h; rw [h,normalizedInnerCeiling_one]; exact ⟨rfl,fractions_order.2.2.le⟩

private theorem perim_middle_iff (s : Bool) (p : boundary) :
    ((innerPerimeterMap s p).1.val=0 ∧ lowerFraction ≤ (innerPerimeterMap s p).2.val ∧
      (innerPerimeterMap s p).2.val ≤ upperFraction) ↔ p.val.2=0 := by
  by_cases ht0 : p.val.2=0
  · rw [inner_perim_floor s p ht0]
    exact ⟨fun _ => ht0,fun _ => ⟨rfl,(middleClock_mem p.val.1).1,(middleClock_mem p.val.1).2⟩⟩
  · by_cases ht1 : p.val.2=1
    · rw [inner_perim_ceiling s p ht1]
      exact ⟨fun h => False.elim (ceiling_middle_false s p.val.1 h.1 h.2.1 h.2.2),fun h => False.elim (ht0 h)⟩
    · by_cases hu0 : p.val.1=0
      · rw [inner_perim_lower s p hu0]
        constructor
        · intro h
          apply Subtype.ext
          change p.val.2.val=0
          have hh := h.2.1
          change lowerFraction ≤ lowerFraction*(1-p.val.2.val) at hh
          nlinarith [fractions_order.1,p.val.2.property.1]
        · intro h
          rw [h]
          change (0:ℝ)=0 ∧ lowerFraction ≤ lowerFraction*(1-0) ∧ lowerFraction*(1-0) ≤ upperFraction
          exact ⟨rfl,by linarith,by linarith [fractions_order.2.1]⟩
      · rw [inner_perim_upper s p (remaining_side p ht0 ht1 hu0)]
        constructor
        · intro h
          apply Subtype.ext
          change p.val.2.val=0
          have hh := h.2.2
          change upperFraction+p.val.2.val*(1-upperFraction) ≤ upperFraction at hh
          nlinarith [fractions_order.2.2,p.val.2.property.1]
        · intro h
          rw [h]
          change (0:ℝ)=0 ∧ lowerFraction ≤ upperFraction+0*(1-upperFraction) ∧ upperFraction+0*(1-upperFraction) ≤ upperFraction
          exact ⟨rfl,by linarith [fractions_order.2.1],by linarith⟩

private theorem perim_lower_iff (s : Bool) (p : boundary) :
    ((innerPerimeterMap s p).1.val=0 ∧ (innerPerimeterMap s p).2.val ≤ lowerFraction) ↔ p.val.1=0 := by
  by_cases ht0 : p.val.2=0
  · rw [inner_perim_floor s p ht0]
    constructor
    · intro h
      apply Subtype.ext
      change p.val.1.val=0
      have hh := h.2
      change middleClock p.val.1.val ≤ lowerFraction at hh
      dsimp [middleClock] at hh
      nlinarith [fractions_order.2.1,p.val.1.property.1]
    · intro h
      rw [h]
      change (0:ℝ)=0 ∧ middleClock 0 ≤ lowerFraction
      exact ⟨rfl,by simp [middleClock]⟩
  · by_cases ht1 : p.val.2=1
    · rw [inner_perim_ceiling s p ht1]; exact ceiling_lower_iff s p.val.1
    · by_cases hu0 : p.val.1=0
      · rw [inner_perim_lower s p hu0]
        exact ⟨fun _ => hu0,fun _ => ⟨rfl,by change lowerFraction*(1-p.val.2.val) ≤ lowerFraction; nlinarith [p.val.2.property.1,fractions_order.1]⟩⟩
      · rw [inner_perim_upper s p (remaining_side p ht0 ht1 hu0)]
        constructor
        · intro h
          have hh := h.2
          change upperFraction+p.val.2.val*(1-upperFraction) ≤ lowerFraction at hh
          have hm := mul_nonneg p.val.2.property.1 (sub_pos.mpr fractions_order.2.2).le
          linarith [fractions_order.2.1]
        · intro h; exact False.elim (hu0 h)

private theorem perim_upper_iff (s : Bool) (p : boundary) :
    ((innerPerimeterMap s p).1.val=0 ∧ upperFraction ≤ (innerPerimeterMap s p).2.val) ↔ p.val.1=1 := by
  by_cases ht0 : p.val.2=0
  · rw [inner_perim_floor s p ht0]
    constructor
    · intro h
      apply Subtype.ext
      change p.val.1.val=1
      have hh := h.2
      change upperFraction ≤ middleClock p.val.1.val at hh
      dsimp [middleClock] at hh
      nlinarith [fractions_order.2.1,p.val.1.property.2]
    · intro h
      rw [h]
      change (0:ℝ)=0 ∧ upperFraction ≤ middleClock 1
      exact ⟨rfl,by simp [middleClock]⟩
  · by_cases ht1 : p.val.2=1
    · rw [inner_perim_ceiling s p ht1]; exact ceiling_upper_iff s p.val.1
    · by_cases hu0 : p.val.1=0
      · rw [inner_perim_lower s p hu0]
        constructor
        · intro h
          have hh := h.2
          change upperFraction ≤ lowerFraction*(1-p.val.2.val) at hh
          nlinarith [fractions_order.1,fractions_order.2.1,p.val.2.property.1]
        · intro h; rw [hu0] at h; exact False.elim (by norm_num at h)
      · have hu1 := remaining_side p ht0 ht1 hu0
        rw [inner_perim_upper s p hu1]
        exact ⟨fun _ => hu1,fun _ => ⟨rfl,by change upperFraction ≤ upperFraction+p.val.2.val*(1-upperFraction); nlinarith [p.val.2.property.1,fractions_order.2.2]⟩⟩

theorem innerBoundaryMap_injective (s : Bool) : Function.Injective (innerBoundaryMap s) := by
  intro p q h
  have he : innerPerimeterMap s p=innerPerimeterMap s q := congrArg Subtype.val h
  apply Subtype.ext
  by_cases ht0 : p.val.2=0
  · have hq0 : q.val.2=0 := (perim_middle_iff s q).mp (he ▸ (perim_middle_iff s p).mpr ht0)
    rw [inner_perim_floor s p ht0,inner_perim_floor s q hq0] at he
    have hy := congrArg (fun z : Square => z.2.val) he
    change middleClock p.val.1.val=middleClock q.val.1.val at hy
    dsimp [middleClock] at hy
    exact Prod.ext (Subtype.ext (by nlinarith [fractions_order.2.1])) (ht0.trans hq0.symm)
  · by_cases hu0 : p.val.1=0
    · have hq0 : q.val.1=0 := (perim_lower_iff s q).mp (he ▸ (perim_lower_iff s p).mpr hu0)
      rw [inner_perim_lower s p hu0,inner_perim_lower s q hq0] at he
      have hy := congrArg (fun z : Square => z.2.val) he
      change lowerFraction*(1-p.val.2.val)=lowerFraction*(1-q.val.2.val) at hy
      exact Prod.ext (hu0.trans hq0.symm) (Subtype.ext (by nlinarith [fractions_order.1]))
    · by_cases hu1 : p.val.1=1
      · have hq1 : q.val.1=1 := (perim_upper_iff s q).mp (he ▸ (perim_upper_iff s p).mpr hu1)
        rw [inner_perim_upper s p hu1,inner_perim_upper s q hq1] at he
        have hy := congrArg (fun z : Square => z.2.val) he
        change upperFraction+p.val.2.val*(1-upperFraction)=upperFraction+q.val.2.val*(1-upperFraction) at hy
        exact Prod.ext (hu1.trans hq1.symm) (Subtype.ext (by nlinarith [fractions_order.2.2]))
      · have ht1 : p.val.2=1 := by
          rcases p.property with h | h | h | h
          · exact False.elim (hu0 (Subtype.ext h))
          · exact False.elim (hu1 (Subtype.ext h))
          · exact False.elim (ht0 (Subtype.ext h))
          · exact Subtype.ext h
        have hqt0 : q.val.2 ≠ 0 := by intro h; apply ht0; exact (perim_middle_iff s p).mp (he.symm ▸ (perim_middle_iff s q).mpr h)
        have hqu0 : q.val.1 ≠ 0 := by intro h; apply hu0; exact (perim_lower_iff s p).mp (he.symm ▸ (perim_lower_iff s q).mpr h)
        have hqu1 : q.val.1 ≠ 1 := by intro h; apply hu1; exact (perim_upper_iff s p).mp (he.symm ▸ (perim_upper_iff s q).mpr h)
        have hqt1 : q.val.2=1 := by
          rcases q.property with h | h | h | h
          · exact False.elim (hqu0 (Subtype.ext h))
          · exact False.elim (hqu1 (Subtype.ext h))
          · exact False.elim (hqt0 (Subtype.ext h))
          · exact Subtype.ext h
        rw [inner_perim_ceiling s p ht1,inner_perim_ceiling s q hqt1] at he
        exact Prod.ext (normalizedInnerCeiling_injective s he) (ht1.trans hqt1.symm)

theorem innerBoundaryMap_surjective (s : Bool) : Function.Surjective (innerBoundaryMap s) := by
  intro z
  rcases z.property with hx0 | hx1 | hy0 | hy1
  · by_cases hl : z.val.2.val ≤ lowerFraction
    · let t : unitInterval := ⟨1-z.val.2.val/lowerFraction,by
        have hh := (div_le_one fractions_order.1).mpr hl
        have hg := div_nonneg z.val.2.property.1 fractions_order.1.le
        exact ⟨by linarith,by linarith⟩⟩
      let p : boundary := ⟨(0,t),Or.inl rfl⟩
      refine ⟨p,Subtype.ext ?_⟩
      change innerPerimeterMap s p=z.val
      rw [inner_perim_lower s p rfl]
      apply Prod.ext
      · exact Subtype.ext hx0.symm
      · apply Subtype.ext
        change lowerFraction*(1-(1-z.val.2.val/lowerFraction))=z.val.2.val
        field_simp [fractions_order.1.ne']
        ring
    · by_cases hh : z.val.2.val ≤ upperFraction
      · let u : unitInterval := ⟨(z.val.2.val-lowerFraction)/(upperFraction-lowerFraction),by
          constructor
          · exact div_nonneg (by linarith) (sub_pos.mpr fractions_order.2.1).le
          · rw [div_le_one (sub_pos.mpr fractions_order.2.1)]; linarith⟩
        let p : boundary := ⟨(u,0),Or.inr (Or.inr (Or.inl rfl))⟩
        refine ⟨p,Subtype.ext ?_⟩
        change innerPerimeterMap s p=z.val
        rw [inner_perim_floor s p rfl]
        apply Prod.ext
        · exact Subtype.ext hx0.symm
        · apply Subtype.ext
          change lowerFraction+((z.val.2.val-lowerFraction)/(upperFraction-lowerFraction))*(upperFraction-lowerFraction)=z.val.2.val
          field_simp [(sub_pos.mpr fractions_order.2.1).ne']
          ring
      · let t : unitInterval := ⟨(z.val.2.val-upperFraction)/(1-upperFraction),by
          constructor
          · exact div_nonneg (by linarith) (sub_pos.mpr fractions_order.2.2).le
          · rw [div_le_one (sub_pos.mpr fractions_order.2.2)]; linarith [z.val.2.property.2]⟩
        let p : boundary := ⟨(1,t),Or.inr (Or.inl rfl)⟩
        refine ⟨p,Subtype.ext ?_⟩
        change innerPerimeterMap s p=z.val
        rw [inner_perim_upper s p rfl]
        apply Prod.ext
        · exact Subtype.ext hx0.symm
        · apply Subtype.ext
          change upperFraction+((z.val.2.val-upperFraction)/(1-upperFraction))*(1-upperFraction)=z.val.2.val
          field_simp [(sub_pos.mpr fractions_order.2.2).ne']
          ring
  · have hc : z.val ∈ uBoundary := Or.inl (Subtype.ext hx1)
    obtain ⟨u,hu⟩ := (range_normalizedInnerCeiling s).symm ▸ hc
    let p : boundary := ⟨(u,1),Or.inr (Or.inr (Or.inr rfl))⟩
    exact ⟨p,Subtype.ext ((inner_perim_ceiling s p rfl).trans hu)⟩
  · have hc : z.val ∈ uBoundary := Or.inr (Or.inl (Subtype.ext hy0))
    obtain ⟨u,hu⟩ := (range_normalizedInnerCeiling s).symm ▸ hc
    let p : boundary := ⟨(u,1),Or.inr (Or.inr (Or.inr rfl))⟩
    exact ⟨p,Subtype.ext ((inner_perim_ceiling s p rfl).trans hu)⟩
  · have hc : z.val ∈ uBoundary := Or.inr (Or.inr (Subtype.ext hy1))
    obtain ⟨u,hu⟩ := (range_normalizedInnerCeiling s).symm ▸ hc
    let p : boundary := ⟨(u,1),Or.inr (Or.inr (Or.inr rfl))⟩
    exact ⟨p,Subtype.ext ((inner_perim_ceiling s p rfl).trans hu)⟩

def innerBoundaryHomeomorph (s : Bool) : boundary ≃ₜ boundary := by
  have hx : Continuous (fun p : Square => p.1.val) := continuous_subtype_val.comp continuous_fst
  have hy : Continuous (fun p : Square => p.2.val) := continuous_subtype_val.comp continuous_snd
  have hb : IsClosed boundary := by
    unfold boundary
    simp only [Set.ofPred_or]
    exact (isClosed_eq hx continuous_const).union
      ((isClosed_eq hx continuous_const).union
        ((isClosed_eq hy continuous_const).union (isClosed_eq hy continuous_const)))
  have : CompactSpace boundary := isCompact_iff_compactSpace.mp hb.isCompact
  exact (innerBoundaryMap s).continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (innerBoundaryMap s) ⟨innerBoundaryMap_injective s,innerBoundaryMap_surjective s⟩)

end Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut
