import I3VAttack
import I3UGlueTrace
import I3CHalfCocore
import I3UInteriorPi1
import I5XThreeDiskAdjunction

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

/-! ## Half-handle subtraction: `π₁`-isomorphism on the tail and `π₁`-surjection on both side slices -/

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
      rw [hEq]; exact max_eq_left (by linarith)
    · have hEq : q.2 = 1 := h.symm.trans hqN
      rw [hEq]; exact max_eq_right (by linarith)
  simp only [halfCocoreProj, hd, div_self (by norm_num : (2 : ℝ) ≠ 0), one_smul, one_mul]
  ext <;> simp

/-- Gluing the radial collapse of a half-handle 1-cocore onto its curved boundary gives a
strong deformation retraction from `Y ∪ C.set` onto `Y`. -/
theorem halfCocore_setRetract {Y T O : Set (W U)} {s : Side}
    (hY : IsClosed Y) (C : CocoreR2 Y T O (.half s) 1) :
    I5X.SetRetract (Y ∪ C.set) Y := by
  classical
  let Dom := cocoreDom (.half s) 1
  let K := sphere (0 : CD 1) 1 ∩ Dom
  have hDomComp : IsCompact Dom :=
    (isCompact_closedBall (0 : CD 1) 1).inter_right (isClosed_le continuous_const continuous_snd)
  have hSetComp : IsCompact C.set := hDomComp.image C.continuous
  let cTo : Dom → C.set := fun q => ⟨C.map q.val, mem_image_of_mem C.map q.property⟩
  have hcBij : Bijective cTo :=
    ⟨fun a b h => Subtype.ext (C.injOn a.property b.property (congrArg Subtype.val h)),
     fun ⟨_, q, hq, rfl⟩ => ⟨⟨q, hq⟩, rfl⟩⟩
  let eC : Dom ≃ₜ C.set := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective cTo hcBij)
    ((C.continuous.comp continuous_subtype_val).subtype_mk _)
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
        exact Subtype.ext hqEq.symm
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
      rw [h0]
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
  let Z := r.cocore 0
  have hYX : r.tail ⊆ X := r.nested
  have hS : I5X.SetRetract X (r.tail ∪ Z.set) :=
    glue_trace_set_retract r.closed (neat_isClosed N) hYX (by
      have hOne : (⋃ i : Fin 1, (r.cocore i).set) = Z.set := by ext x; simp [Z]
      simpa only [hOne] using r.retract_cocore)
  exact I5X.pi1Iso_comp subset_union_left hS.1
    (I5X.pi1Iso_of_setRetract (halfCocore_setRetract r.closed Z))
    (I5X.pi1Iso_of_setRetract hS)

/-- Restricting a stratified trace retraction to a physical side `sideSet U t`. -/
theorem glue_trace_side_setRetract {A T D : Set (W U)} (t : Side)
    (hA : IsClosed A) (hT : IsClosed T) (hAT : A ⊆ T)
    (h : StratRetract U (T \ interior A) (frontier A ∪ D)) :
    I5X.SetRetract (T ∩ sideSet U t) ((A ∪ D) ∩ sideSet U t) := by
  classical
  obtain ⟨hSub, H, hZero, hStay, hOne, hFix, hBot, hTop⟩ := h
  have hK : (A ∪ D) ∩ sideSet U t ⊆ T ∩ sideSet U t :=
    inter_subset_inter_left _ (union_subset hAT (subset_union_right.trans (hSub.trans sdiff_subset)))
  let Ts := T ∩ sideSet U t
  let f (p : unitInterval × Ts) : W U :=
    if hx : p.2.val ∈ A then p.2.val else H (p.1, ⟨p.2.val, p.2.property.1,
      fun hi => hx (interior_subset hi)⟩)
  let L : Set (unitInterval × Ts) := (fun p => p.2.val) ⁻¹' A
  let R : Set (unitInterval × Ts) := (fun p => p.2.val) ⁻¹' (T \ interior A)
  have hfL (p) (hp : p ∈ L) : f p = p.2.val := dite_eq_left hp
  have hfR (p) (hp : p ∈ R) : f p = H (p.1, ⟨p.2.val, hp⟩) := by
    dsimp [f]
    split_ifs with hx
    · exact (hFix p.1 ⟨p.2.val, hp⟩ (Or.inl ⟨subset_closure hx, hp.2⟩)).symm
    · rfl
  have hcL : ContinuousOn f L := (continuous_subtype_val.comp continuous_snd).continuousOn.congr hfL
  have hcR : ContinuousOn f R := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun p : R => H (p.val.1, ⟨p.val.2.val, p.property⟩)) :=
      H.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _))
    exact hc.congr (fun p => (hfR p.val p.property).symm)
  have hc : Continuous f := by
    have hh := hcL.union_of_isClosed hcR
      (hA.preimage (continuous_subtype_val.comp continuous_snd))
      ((hT.inter isOpen_interior.isClosed_compl).preimage (continuous_subtype_val.comp continuous_snd))
    have hCov : L ∪ R = univ := eq_univ_of_forall fun p => by
      by_cases hx : p.2.val ∈ A
      · exact Or.inl hx
      · exact Or.inr ⟨p.2.property.1, fun hi => hx (interior_subset hi)⟩
    rwa [hCov, continuousOn_univ] at hh
  have hSide (p : unitInterval × Ts) : f p ∈ sideSet U t := by
    by_cases hx : p.2.val ∈ A
    · exact hfL p hx ▸ p.2.property.2
    · have hp : p ∈ R := ⟨p.2.property.1, fun hi => hx (interior_subset hi)⟩
      rw [hfR p hp]
      cases t
      · exact hBot p.1 ⟨p.2.val, hp⟩ p.2.property.2
      · exact hTop p.1 ⟨p.2.val, hp⟩ p.2.property.2
  have hIn (p : unitInterval × Ts) : f p ∈ Ts := by
    refine ⟨?_, hSide p⟩
    by_cases hx : p.2.val ∈ A
    · exact hfL p hx ▸ p.2.property.1
    · have hp : p ∈ R := ⟨p.2.property.1, fun hi => hx (interior_subset hi)⟩
      rw [hfR p hp]
      exact (hStay p.1 ⟨p.2.val, hp⟩).1
  refine ⟨hK, ⟨fun p => ⟨f p, hIn p⟩, hc.subtype_mk _⟩, ?_, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    change f (0, x) = x.val
    by_cases hx : x.val ∈ A
    · exact hfL (0, x) hx
    · exact (hfR (0, x) ⟨x.property.1, fun hi => hx (interior_subset hi)⟩).trans (hZero _)
  · intro x
    refine ⟨?_, hSide (1, x)⟩
    change f (1, x) ∈ A ∪ D
    by_cases hx : x.val ∈ A
    · exact hfL (1, x) hx ▸ Or.inl hx
    · rw [hfR (1, x) ⟨x.property.1, fun hi => hx (interior_subset hi)⟩]
      exact (union_subset_union_left _ hA.frontier_subset) (hOne _)
  · intro u x hx
    apply Subtype.ext
    change f (u, x) = x.val
    by_cases hxA : x.val ∈ A
    · exact hfL (u, x) hxA
    · rw [hfR (u, x) ⟨x.property.1, fun hi => hxA (interior_subset hi)⟩]
      exact hFix _ _ (Or.inr (hx.1.resolve_left hxA))

/-- Every half-handle subtraction induces a `π₁`-surjection on BOTH physical side slices. -/
theorem half_subtract_side_pi1_surj {B X : Set (W U)} {N : NeatFrontier U X}
    (M : HalfExchange B N) (r : M.Result) (hm : M.mode = .subtract) (t : Side) :
    I5X.pi1Surj (r.tail ∩ sideSet U t) (X ∩ sideSet U t)
      (inter_subset_inter_left _ (by simpa only [hm, Nested] using r.nested)) := by
  obtain ⟨mode, s, ⟨k, hk1, hk2, p, core, hs, hi, hr, hst, ha, hsd, htr, hft⟩, hk, hp, O, hO, hD, hB, _⟩ := M
  dsimp at hm hk hp
  subst mode k p
  let Z := r.cocore 0
  have hYX : r.tail ⊆ X := r.nested
  have hS : I5X.SetRetract (X ∩ sideSet U t) ((r.tail ∪ Z.set) ∩ sideSet U t) :=
    glue_trace_side_setRetract t r.closed (neat_isClosed N) hYX (by
      have hOne : (⋃ i : Fin 1, (r.cocore i).set) = Z.set := by ext x; simp [Z]
      simpa only [hOne] using r.retract_cocore)
  by_cases hts : s = t
  · subst hts
    let g : Disk 3 → W U := fun v => Z.map (v, (0 : ℝ))
    have hgCont : Continuous g := Z.continuous.comp (continuous_id.prodMk continuous_const)
    have hgInj : InjOn g (closedBall 0 1) := by
      intro x hx y hy he
      have h1 : (x, (0 : ℝ)) ∈ cocoreDom (.half s) 1 :=
        ⟨by rw [mem_closedBall_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg x)]
            exact mem_closedBall_zero_iff.mp hx, le_rfl⟩
      have h2 : (y, (0 : ℝ)) ∈ cocoreDom (.half s) 1 :=
        ⟨by rw [mem_closedBall_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg y)]
            exact mem_closedBall_zero_iff.mp hy, le_rfl⟩
      exact congrArg Prod.fst (Z.injOn h1 h2 he)
    have hgBound : g '' sphere (0 : Disk 3) 1 ⊆ r.tail ∩ sideSet U s := by
      rintro _ ⟨v, hv, rfl⟩
      have hNorm : ‖(v, (0 : ℝ))‖ = 1 := by
        simp [Prod.norm_def, mem_sphere_zero_iff_norm.mp hv]
      have hDom : (v, (0 : ℝ)) ∈ cocoreDom (.half s) 1 :=
        ⟨mem_closedBall_zero_iff.mpr hNorm.le, le_rfl⟩
      exact ⟨r.closed.frontier_subset (Z.boundary ⟨_, ⟨mem_sphere_zero_iff_norm.mpr hNorm, hDom⟩, rfl⟩),
        Z.in_stratum.1 ⟨_, ⟨hDom, rfl⟩, rfl⟩⟩
    have hgInt : g '' ball (0 : Disk 3) 1 ⊆ (r.tail ∩ sideSet U s)ᶜ := by
      rintro _ ⟨v, hv, rfl⟩ ⟨hvY, _⟩
      have hNorm : ‖(v, (0 : ℝ))‖ < 1 := by
        rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]
        exact mem_ball_zero_iff.mp hv
      have hDom : (v, (0 : ℝ)) ∈ cocoreDom (.half s) 1 :=
        ⟨mem_closedBall_zero_iff.mpr hNorm.le, le_rfl⟩
      have hi := Z.inside ⟨_, ⟨mem_ball_zero_iff.mpr hNorm, hDom⟩, rfl⟩
      exact hi.2 ⟨subset_closure hvY, hi.1.2⟩
    have hEqUnion : (r.tail ∪ Z.set) ∩ sideSet U s = I5X.diskUnion (r.tail ∩ sideSet U s) g := by
      ext w
      constructor
      · rintro ⟨hwY | ⟨q, hq, rfl⟩, hwS⟩
        · exact Or.inl ⟨hwY, hwS⟩
        · have hq0 : q.2 = 0 := (halfCocore_side_read Z hq hwS).2
          have hq1 : q.1 ∈ closedBall (0 : Disk 3) 1 := by
            have := mem_closedBall_zero_iff.mp hq.1
            rw [Prod.norm_def] at this
            exact mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans this)
          exact Or.inr ⟨q.1, hq1, congrArg Z.map (Prod.ext rfl hq0.symm)⟩
      · rintro (⟨hwY, hwS⟩ | ⟨v, hv, rfl⟩)
        · exact ⟨Or.inl hwY, hwS⟩
        · have hDom : (v, (0 : ℝ)) ∈ cocoreDom (.half s) 1 :=
            ⟨by rw [mem_closedBall_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]
                exact mem_closedBall_zero_iff.mp hv, le_rfl⟩
          exact ⟨Or.inr ⟨_, hDom, rfl⟩, Z.in_stratum.1 ⟨_, ⟨hDom, rfl⟩, rfl⟩⟩
    haveI : PathConnectedSpace (sphere (0 : Disk 3) 1) :=
      isPathConnected_iff_pathConnectedSpace.mp (by
        apply isPathConnected_sphere _ _ zero_le_one
        rw [← Module.finrank_eq_rank]
        simp)
    have hAdj := I5X.actualAdjunction_pi1Surj (r.tail ∩ sideSet U s)
      (r.closed.inter (isClosed_sideSet s)) g hgCont hgInj hgBound hgInt
    rw [← hEqUnion] at hAdj
    exact I5X.pi1Surj_comp_iso _ hS.1 hAdj (I5X.pi1Iso_of_setRetract hS)
  · have hEq : (r.tail ∪ Z.set) ∩ sideSet U t = r.tail ∩ sideSet U t := by
      ext w
      constructor
      · rintro ⟨hwY | ⟨q, hq, rfl⟩, hwS⟩
        · exact ⟨hwY, hwS⟩
        · exact False.elim (hts (halfCocore_side_read Z hq hwS).1)
      · rintro ⟨hwY, hwS⟩
        exact ⟨Or.inl hwY, hwS⟩
    rw [hEq] at hS
    exact I5X.pi1Iso_of_setRetract hS |>.1 |> fun h1 =>
      ⟨h1, (I5X.pi1Iso_of_setRetract hS).2.1, fun a => ((I5X.pi1Iso_of_setRetract hS).2.2 a).2⟩

end Poincare4D.H1.Handle.I3V
