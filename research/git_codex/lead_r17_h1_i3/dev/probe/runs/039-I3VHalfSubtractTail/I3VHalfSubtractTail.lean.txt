import I3VAttack
import I3UGlueTrace
import I3CHalfCocore
import I3UInteriorPi1

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3V

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3U H1I2

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Half-handle subtraction: `π₁`-isomorphism on the tail -/

theorem isClosed_sideSet (s : Side) : IsClosed (sideSet U s) := by
  cases s with
  | bottom => rw [sideSet, ha_range_bottom]; exact isClosed_eq haHeight_smooth.continuous continuous_const
  | top => rw [sideSet, ha_range_top]; exact isClosed_eq haHeight_smooth.continuous continuous_const

/-- Radial projection of `cocoreDom (.half s) 1 = B³ × [0, 1]` from `(0, -1)` onto its curved
boundary `sphere 0 1 ∩ cocoreDom (.half s) 1`. -/
private def halfCocoreProj (q : CD 1) : CD 1 :=
  let d : ℝ := max (2 * ‖q.1‖) (q.2 + 1)
  let sc : ℝ := 2 / d
  (sc • q.1, -1 + sc * (q.2 + 1))

private theorem halfCocoreProj_continuousOn {s : Side} :
    ContinuousOn halfCocoreProj (cocoreDom (.half s) 1) := by
  have hdCont : Continuous (fun q : CD 1 => max (2 * ‖q.1‖) (q.2 + 1)) :=
    (continuous_const.mul (continuous_norm.comp continuous_fst)).max
      (continuous_snd.add continuous_const)
  have hdNe : ∀ q ∈ cocoreDom (.half s) 1, max (2 * ‖q.1‖) (q.2 + 1) ≠ 0 := by
    intro q hq
    have hpos : 0 < q.2 + 1 := by linarith [show (0 : ℝ) ≤ q.2 from hq.2]
    exact (lt_of_lt_of_le hpos (le_max_right _ _)).ne'
  have hsc : ContinuousOn (fun q : CD 1 => (2 : ℝ) / max (2 * ‖q.1‖) (q.2 + 1))
      (cocoreDom (.half s) 1) :=
    continuousOn_const.div hdCont.continuousOn hdNe
  exact (hsc.smul continuous_fst.continuousOn).prodMk
    (continuousOn_const.add (hsc.mul (continuous_snd.continuousOn.add continuousOn_const)))

private theorem halfCocoreProj_mem_bdry {s : Side} {q : CD 1} (hq : q ∈ cocoreDom (.half s) 1) :
    halfCocoreProj q ∈ sphere (0 : CD 1) 1 ∩ cocoreDom (.half s) 1 := by
  have hqNorm : max ‖q.1‖ |q.2| ≤ 1 := by
    simpa [Prod.norm_def, Real.norm_eq_abs] using mem_closedBall_zero_iff.mp hq.1
  have hq1 : ‖q.1‖ ≤ 1 := (le_max_left _ _).trans hqNorm
  have hq2_0 : 0 ≤ q.2 := hq.2
  have hq2_1 : q.2 ≤ 1 := (le_abs_self _).trans ((le_max_right _ _).trans hqNorm)
  let d : ℝ := max (2 * ‖q.1‖) (q.2 + 1)
  have hdPos : 0 < d := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hdLe2 : d ≤ 2 := max_le (by linarith) (by linarith)
  have hscGe1 : 1 ≤ 2 / d := (one_le_div hdPos).mpr hdLe2
  have hscPos : 0 ≤ 2 / d := by positivity
  have hN1 : ‖(2 / d) • q.1‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hscPos]
    have hmul : 2 / d * ‖q.1‖ = (2 * ‖q.1‖) / d := by ring
    rw [hmul, div_le_one hdPos]
    exact le_max_left _ _
  have hY0 : 0 ≤ -1 + 2 / d * (q.2 + 1) := by
    have : 1 * (q.2 + 1) ≤ 2 / d * (q.2 + 1) := mul_le_mul_of_nonneg_right hscGe1 (by linarith)
    linarith
  have hY1 : -1 + 2 / d * (q.2 + 1) ≤ 1 := by
    have hmul : 2 / d * (q.2 + 1) = 2 * ((q.2 + 1) / d) := by ring
    have hdiv : (q.2 + 1) / d ≤ 1 := (div_le_one hdPos).mpr (le_max_right _ _)
    linarith
  have hNorm1 : ‖halfCocoreProj q‖ = 1 := by
    change max ‖(2 / d) • q.1‖ |-1 + 2 / d * (q.2 + 1)| = 1
    rw [abs_of_nonneg hY0]
    rcases max_choice (2 * ‖q.1‖) (q.2 + 1) with hEq | hEq
    · have h1 : ‖(2 / d) • q.1‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hscPos]
        have : 2 / d * ‖q.1‖ = (2 * ‖q.1‖) / d := by ring
        rw [this, ← hEq, div_self hdPos.ne']
      rw [h1, max_eq_left hY1]
    · have h2 : -1 + 2 / d * (q.2 + 1) = 1 := by
        have : 2 / d * (q.2 + 1) = 2 * ((q.2 + 1) / d) := by ring
        rw [this, ← hEq, div_self hdPos.ne']; ring
      rw [h2, max_eq_right hN1]
  exact ⟨mem_sphere_zero_iff_norm.mpr hNorm1, mem_closedBall_zero_iff.mpr hNorm1.le, hY0⟩

private theorem halfCocoreProj_fix {s : Side} {q : CD 1}
    (hq : q ∈ sphere (0 : CD 1) 1 ∩ cocoreDom (.half s) 1) : halfCocoreProj q = q := by
  have hqN : max ‖q.1‖ |q.2| = 1 := by
    simpa [Prod.norm_def, Real.norm_eq_abs] using mem_sphere_zero_iff_norm.mp hq.1
  have hq2_0 : 0 ≤ q.2 := hq.2.2
  rw [abs_of_nonneg hq2_0] at hqN
  have hd : max (2 * ‖q.1‖) (q.2 + 1) = 2 := by
    have h1 : ‖q.1‖ ≤ 1 := (le_max_left _ _).trans hqN.le
    have h2 : q.2 ≤ 1 := (le_max_right _ _).trans hqN.le
    rcases max_choice ‖q.1‖ q.2 with h | h
    · have hEq : ‖q.1‖ = 1 := h.symm.trans hqN
      rw [hEq, max_eq_left (by linarith : q.2 + 1 ≤ 2 * 1)]
      norm_num
    · have hEq : q.2 = 1 := h.symm.trans hqN
      rw [hEq, max_eq_right (by linarith : 2 * ‖q.1‖ ≤ 1 + 1)]
      norm_num
  simp only [halfCocoreProj, hd, div_self (by norm_num : (2 : ℝ) ≠ 0), one_smul, one_mul]
  ext <;> simp

/-- Gluing the radial collapse of a half-handle 1-cocore onto its curved boundary gives a
strong deformation retraction from `Y ∪ C.set` onto `Y`. -/
theorem halfCocore_setRetract {X Y O : Set (W U)} {s : Side}
    (hY : IsClosed Y) (C : CocoreR2 Y (X \ interior Y) O (.half s) 1) :
    I5X.SetRetract (Y ∪ C.set) Y := by
  classical
  let Dom := cocoreDom (.half s) 1
  let K := sphere (0 : CD 1) 1 ∩ Dom
  have hDomComp : IsCompact Dom :=
    (isCompact_closedBall (0 : CD 1) 1).inter_right (isClosed_le continuous_const continuous_snd)
  have hSetComp : IsCompact C.set := hDomComp.image C.continuous
  let _ : CompactSpace Dom := isCompact_iff_compactSpace.mp hDomComp
  let cTo : Dom → C.set := fun q => ⟨C.map q.val, mem_image_of_mem C.map q.property⟩
  have hcBij : Bijective cTo :=
    ⟨fun a b h => Subtype.ext (C.injOn a.property b.property (congrArg Subtype.val h)),
     fun ⟨_, q, hq, rfl⟩ => ⟨⟨q, hq⟩, rfl⟩⟩
  let eC : Dom ≃ₜ C.set := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective cTo hcBij)
    ((C.continuous.comp continuous_subtype_val).subtype_mk _)
  have heC_val (q : Dom) : (eC q).val = C.map q.val := rfl
  have hDY : C.set ∩ Y = C.map '' K := by
    ext w
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hwY⟩
      rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hq.1) with h | h
      · exact ⟨q, ⟨mem_sphere_zero_iff_norm.mpr h, hq⟩, rfl⟩
      · have hi := C.inside ⟨q, ⟨mem_ball_zero_iff.mpr h, hq⟩, rfl⟩
        exact False.elim (hi.2 ⟨subset_closure hwY, hi.1.2⟩)
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq.2, rfl⟩, hY.frontier_subset (C.boundary ⟨q, hq, rfl⟩)⟩
  let hDom (p : unitInterval × Dom) : CD 1 :=
    (1 - p.1.val) • p.2.val + p.1.val • halfCocoreProj p.2.val
  have hDomIn (p : unitInterval × Dom) : hDom p ∈ Dom :=
    halfCocoreDom_convex p.2.property (halfCocoreProj_mem_bdry p.2.property).2
      (sub_nonneg.mpr p.1.property.2) p.1.property.1 (sub_add_cancel 1 p.1.val)
  have hDomCont : Continuous hDom := by
    have hProj : Continuous (fun q : Dom => halfCocoreProj q.val) :=
      continuousOn_iff_continuous_domRestrict.mp halfCocoreProj_continuousOn
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul (hProj.comp continuous_snd))
  let f (p : unitInterval × (Y ∪ C.set : Set (W U))) : W U :=
    if hy : p.2.val ∈ Y then p.2.val else
      C.map (hDom (p.1, eC.symm ⟨p.2.val, p.2.property.resolve_left hy⟩))
  let L : Set (unitInterval × (Y ∪ C.set : Set (W U))) := (fun p => p.2.val) ⁻¹' Y
  let R : Set (unitInterval × (Y ∪ C.set : Set (W U))) := (fun p => p.2.val) ⁻¹' C.set
  have hfL (p) (hp : p ∈ L) : f p = p.2.val := dite_eq_left hp
  have hfR (p) (hp : p ∈ R) : f p = C.map (hDom (p.1, eC.symm ⟨p.2.val, hp⟩)) := by
    dsimp [f]
    split_ifs with hy
    · obtain ⟨q, hqK, hqEq⟩ := (hDY ▸ (show p.2.val ∈ C.set ∩ Y from ⟨hp, hy⟩))
      have heq : eC.symm ⟨p.2.val, hp⟩ = ⟨q, hqK.2⟩ := by
        apply eC.injective
        rw [eC.apply_symm_apply]
        exact Subtype.ext (hqEq.symm.trans (heC_val ⟨q, hqK.2⟩).symm)
      rw [heq]
      dsimp [hDom]
      rw [halfCocoreProj_fix hqK, ← add_smul, sub_add_cancel, one_smul]
      exact hqEq.symm
    · rfl
  have hcL : ContinuousOn f L := (continuous_subtype_val.comp continuous_snd).continuousOn.congr hfL
  have hcR : ContinuousOn f R := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun p : R => C.map (hDom (p.val.1, eC.symm ⟨p.val.2.val, p.property⟩))) :=
      C.continuous.comp (hDomCont.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        (eC.symm.continuous.comp
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _))))
    exact hc.congr (fun p => (hfR p.val p.property).symm)
  have hc : Continuous f := by
    have hh := hcL.union_of_isClosed hcR (hY.preimage (continuous_subtype_val.comp continuous_snd))
      (hSetComp.isClosed.preimage (continuous_subtype_val.comp continuous_snd))
    have hCov : L ∪ R = univ := eq_univ_of_forall fun p => p.2.property
    rwa [hCov, continuousOn_univ] at hh
  have hIn (p) : f p ∈ Y ∪ C.set := by
    by_cases hy : p.2.val ∈ Y
    · exact hfL p hy ▸ Or.inl hy
    · have hp : p ∈ R := p.2.property.resolve_left hy
      rw [hfR p hp]
      exact Or.inr ⟨_, hDomIn _, rfl⟩
  refine ⟨subset_union_left, ⟨fun p => ⟨f p, hIn p⟩, hc.subtype_mk _⟩, ?_, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    change f (0, x) = x.val
    by_cases hy : x.val ∈ Y
    · exact hfL (0, x) hy
    · have hp : ((0, x) : unitInterval × _) ∈ R := x.property.resolve_left hy
      rw [hfR (0, x) hp]
      have h0 : hDom (0, eC.symm ⟨x.val, hp⟩) = (eC.symm ⟨x.val, hp⟩).val := by simp [hDom]
      rw [h0, ← heC_val]
      exact congrArg Subtype.val (eC.apply_symm_apply ⟨x.val, hp⟩)
  · intro x
    change f (1, x) ∈ Y
    by_cases hy : x.val ∈ Y
    · exact hfL (1, x) hy ▸ hy
    · have hp : ((1, x) : unitInterval × _) ∈ R := x.property.resolve_left hy
      rw [hfR (1, x) hp]
      have h1 : hDom (1, eC.symm ⟨x.val, hp⟩) = halfCocoreProj (eC.symm ⟨x.val, hp⟩).val := by
        simp [hDom]
      rw [h1]
      exact hY.frontier_subset (C.boundary ⟨_, halfCocoreProj_mem_bdry (eC.symm ⟨x.val, hp⟩).property, rfl⟩)
  · intro t x hx
    exact Subtype.ext (hfL (t, x) hx)

/-- Every half-handle subtraction induces a `π₁`-isomorphism from the new tail into the old tail. -/
theorem half_subtract_tail_pi1_iso {B X : Set (W U)} {N : NeatFrontier U X}
    (M : HalfExchange B N) (r : M.Result) (hm : M.mode = .subtract) :
    Pi1Iso r.tail X (by simpa only [hm, Nested] using r.nested) := by
  obtain ⟨mode, s, ⟨k, hk1, hk2, p, core, hs, hi, hr, hst, ha, hsd, htr, hft⟩, hk, hp, O, hO, hD, hB, _⟩ := M
  dsimp at hm hk hp
  subst mode k p
  let Z : CocoreR2 r.tail (X \ interior r.tail) O (.half s) 1 := r.cocore 0
  have hYX : r.tail ⊆ X := r.nested
  have hS : I5X.SetRetract X (r.tail ∪ Z.set) :=
    glue_trace_set_retract r.closed (neat_isClosed N) hYX (by
      have hOne : (⋃ i : Fin 1, (r.cocore i).set) = Z.set := by
        ext x; simp only [mem_iUnion, Fin.exists_fin_one]; rfl
      have hr := r.retract_cocore
      rw [hOne] at hr
      exact hr)
  exact I5X.pi1Iso_comp subset_union_left hS.1
    (I5X.pi1Iso_of_setRetract (halfCocore_setRetract r.closed Z))
    (I5X.pi1Iso_of_setRetract hS)

end Poincare4D.H1.Handle.I3V
