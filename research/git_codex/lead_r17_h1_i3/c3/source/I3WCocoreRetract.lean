import I3VHalfPatchLeaf
import I3VHalfSubtractTail

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3W

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3U I3V

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Band preservation and mode-independent half 1-handle cocore collapse -/

/-- If `Y \ O = X \ O` with `closure O ⊆ B` and `frontier X ⊆ B`, then `frontier Y ⊆ B`. -/
theorem frontier_subset_band_of_outside {X Y O B : Set (W U)}
    (hOut : Y \ O = X \ O) (hOB : closure O ⊆ B) (hFX : frontier X ⊆ B) :
    frontier Y ⊆ B := by
  intro x hx
  by_cases hxCl : x ∈ closure O
  · exact hOB hxCl
  · have hAgree : Y ∩ (closure O)ᶜ = X ∩ (closure O)ᶜ := by
      ext z; constructor
      · rintro ⟨hzY, hzC⟩
        have hzO : z ∉ O := fun h => hzC (subset_closure h)
        exact ⟨(hOut ▸ (show z ∈ Y \ O from ⟨hzY, hzO⟩)).1, hzC⟩
      · rintro ⟨hzX, hzC⟩
        have hzO : z ∉ O := fun h => hzC (subset_closure h)
        exact ⟨(hOut.symm ▸ (show z ∈ X \ O from ⟨hzX, hzO⟩)).1, hzC⟩
    have hOpen : IsOpen (closure O)ᶜ := isClosed_closure.isOpen_compl
    have hxClX : x ∈ closure X := mem_closure_of_inter_eq hOpen hAgree hxCl hx.1
    have hxNotIntX : x ∉ interior X := by
      intro hIntX
      have hSub : interior X ∩ (closure O)ᶜ ⊆ Y := fun z hz =>
        (hAgree.symm ▸ (show z ∈ X ∩ (closure O)ᶜ from ⟨interior_subset hz.1, hz.2⟩)).1
      exact hx.2 (interior_maximal hSub (isOpen_interior.inter hOpen) ⟨hIntX, hxCl⟩)
    exact hFX ⟨hxClX, hxNotIntX⟩

/-- For any half exchange `M` (either mode) and any result `r : M.Result`, if
`frontier X ⊆ B` and `closure M.window ⊆ B`, then both `trace M.mode X r.tail ⊆ B`
and `frontier r.tail ⊆ B`. -/
theorem trace_subset_band_of_frontier {B X : Set (W U)} {N : NeatFrontier U X}
    (M : HalfExchange B N) (r : M.Result)
    (hFX : frontier X ⊆ B) (hOB : closure M.window ⊆ B) :
    trace M.mode X r.tail ⊆ B ∧ frontier r.tail ⊆ B := by
  have hFY : frontier r.tail ⊆ B := frontier_subset_band_of_outside r.outside hOB hFX
  refine ⟨?_, hFY⟩
  intro x hx
  by_cases hxCl : x ∈ closure M.window
  · exact hOB hxCl
  · have hAgree : r.tail ∩ (closure M.window)ᶜ = X ∩ (closure M.window)ᶜ := by
      ext z; constructor
      · rintro ⟨hzY, hzC⟩
        exact ⟨(r.outside ▸ (show z ∈ r.tail \ M.window from ⟨hzY, fun h => hzC (subset_closure h)⟩)).1, hzC⟩
      · rintro ⟨hzX, hzC⟩
        exact ⟨(r.outside.symm ▸ (show z ∈ X \ M.window from ⟨hzX, fun h => hzC (subset_closure h)⟩)).1, hzC⟩
    cases hm : M.mode with
    | attach =>
      have hx' : x ∈ r.tail \ interior X := by simpa only [trace, hm] using hx
      have hxX : x ∈ X := (hAgree ▸ (show x ∈ r.tail ∩ (closure M.window)ᶜ from ⟨hx'.1, hxCl⟩)).1
      exact hFX ⟨subset_closure hxX, hx'.2⟩
    | subtract =>
      have hx' : x ∈ X \ interior r.tail := by simpa only [trace, hm] using hx
      have hxY : x ∈ r.tail := (hAgree.symm ▸ (show x ∈ X ∩ (closure M.window)ᶜ from ⟨hx'.1, hxCl⟩)).1
      exact hFY ⟨subset_closure hxY, hx'.2⟩

private def halfCocoreProjW (q : CD 1) : CD 1 :=
  let d : ℝ := max (2 * ‖q.1‖) (q.2 + 1)
  let sc : ℝ := 2 / d
  (sc • q.1, -1 + sc * (q.2 + 1))

private theorem halfCocoreProjW_continuousOn {s : Side} :
    ContinuousOn halfCocoreProjW (cocoreDom (.half s) 1) := by
  have hdCont : Continuous (fun q : CD 1 => max (2 * ‖q.1‖) (q.2 + 1)) :=
    (continuous_const.mul (continuous_norm.comp continuous_fst)).max
      (continuous_snd.add continuous_const)
  have hdNe : ∀ q ∈ cocoreDom (.half s) 1, max (2 * ‖q.1‖) (q.2 + 1) ≠ 0 := fun q hq =>
    (lt_of_lt_of_le (by linarith [show (0 : ℝ) ≤ q.2 from hq.2]) (le_max_right _ _)).ne'
  have hsc : ContinuousOn (fun q : CD 1 => (2 : ℝ) / max (2 * ‖q.1‖) (q.2 + 1))
      (cocoreDom (.half s) 1) :=
    continuousOn_const.div hdCont.continuousOn hdNe
  exact (hsc.smul continuous_fst.continuousOn).prodMk
    (continuousOn_const.add (hsc.mul (continuous_snd.continuousOn.add continuousOn_const)))

private theorem halfCocoreProjW_mem_bdry {s : Side} {q : CD 1} (hq : q ∈ cocoreDom (.half s) 1) :
    halfCocoreProjW q ∈ sphere (0 : CD 1) 1 ∩ cocoreDom (.half s) 1 := by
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
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hscPos,
      show 2 / d * ‖q.1‖ = (2 * ‖q.1‖) / d by ring, div_le_one hdPos]
    exact le_max_left _ _
  have hY0 : 0 ≤ -1 + 2 / d * (q.2 + 1) := by
    have : 1 * (q.2 + 1) ≤ 2 / d * (q.2 + 1) := mul_le_mul_of_nonneg_right hscGe1 (by linarith)
    linarith
  have hY1 : -1 + 2 / d * (q.2 + 1) ≤ 1 := by
    have hdiv : (q.2 + 1) / d ≤ 1 := (div_le_one hdPos).mpr (le_max_right _ _)
    have : 2 / d * (q.2 + 1) = 2 * ((q.2 + 1) / d) := by ring
    linarith
  have hNorm1 : ‖halfCocoreProjW q‖ = 1 := by
    change max ‖(2 / d) • q.1‖ |-1 + 2 / d * (q.2 + 1)| = 1
    rw [abs_of_nonneg hY0]
    rcases max_choice (2 * ‖q.1‖) (q.2 + 1) with hEq | hEq
    · have h1 : ‖(2 / d) • q.1‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hscPos,
          show 2 / d * ‖q.1‖ = (2 * ‖q.1‖) / d by ring, ← hEq, div_self hdPos.ne']
      rw [h1, max_eq_left hY1]
    · have h2 : -1 + 2 / d * (q.2 + 1) = 1 := by
        rw [show 2 / d * (q.2 + 1) = 2 * ((q.2 + 1) / d) by ring, ← hEq, div_self hdPos.ne']; ring
      rw [h2, max_eq_right hN1]
  exact ⟨mem_sphere_zero_iff_norm.mpr hNorm1, mem_closedBall_zero_iff.mpr hNorm1.le, hY0⟩

private theorem halfCocoreProjW_fix {s : Side} {q : CD 1}
    (hq : q ∈ sphere (0 : CD 1) 1 ∩ cocoreDom (.half s) 1) : halfCocoreProjW q = q := by
  have hqN : max ‖q.1‖ |q.2| = 1 := by
    simpa [Prod.norm_def, Real.norm_eq_abs] using mem_sphere_zero_iff_norm.mp hq.1
  rw [abs_of_nonneg hq.2.2] at hqN
  have hd : max (2 * ‖q.1‖) (q.2 + 1) = 2 := by
    have h1 : ‖q.1‖ ≤ 1 := (le_max_left _ _).trans hqN.le
    have h2 : q.2 ≤ 1 := (le_max_right _ _).trans hqN.le
    rcases max_choice ‖q.1‖ q.2 with h | h
    · rw [h.symm.trans hqN, max_eq_left (by linarith : q.2 + 1 ≤ 2 * 1)]; norm_num
    · rw [h.symm.trans hqN, max_eq_right (by linarith : 2 * ‖q.1‖ ≤ 1 + 1)]; norm_num
  simp only [halfCocoreProjW, hd, div_self (by norm_num : (2 : ℝ) ≠ 0), one_smul, one_mul]
  ext <;> simp

private theorem halfCocoreDom_convexW {s : Side} : Convex ℝ (cocoreDom (.half s) 1) := by
  refine (convex_closedBall (0 : CD 1) 1).inter ?_
  intro x hx y hy a b ha hb _
  change (0 : ℝ) ≤ (a • x + b • y).2
  change (0 : ℝ) ≤ x.2 at hx
  change (0 : ℝ) ≤ y.2 at hy
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  nlinarith

/-- Mode-independent radial collapse of a half 1-handle cocore onto its curved boundary
in `frontier Y`: `frontier Y ∪ C.set` strong deformation retracts onto `frontier Y`. -/
theorem halfCocore_frontier_setRetract {Y T O : Set (W U)} {s : Side}
    (C : CocoreR2 Y T O (.half s) 1) :
    I5X.SetRetract (frontier Y ∪ C.set) (frontier Y) := by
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
  have hDF : C.set ∩ frontier Y = C.map '' K := by
    ext w
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hwF⟩
      rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hq.1) with h | h
      · exact ⟨q, ⟨mem_sphere_zero_iff_norm.mpr h, hq⟩, rfl⟩
      · exact False.elim ((C.inside ⟨q, ⟨mem_ball_zero_iff.mpr h, hq⟩, rfl⟩).2 hwF)
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq.2, rfl⟩, C.boundary ⟨q, hq, rfl⟩⟩
  let hDom (p : unitInterval × Dom) : CD 1 :=
    (1 - p.1.val) • p.2.val + p.1.val • halfCocoreProjW p.2.val
  have hDomIn (p : unitInterval × Dom) : hDom p ∈ Dom :=
    halfCocoreDom_convexW p.2.property (halfCocoreProjW_mem_bdry p.2.property).2
      (sub_nonneg.mpr p.1.property.2) p.1.property.1 (sub_add_cancel 1 p.1.val)
  have hDomCont : Continuous hDom := by
    have hProj : Continuous (fun q : Dom => halfCocoreProjW q.val) :=
      continuousOn_iff_continuous_domRestrict.mp halfCocoreProjW_continuousOn
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul (hProj.comp continuous_snd))
  let f (p : unitInterval × (frontier Y ∪ C.set : Set (W U))) : W U :=
    if hy : p.2.val ∈ frontier Y then p.2.val else
      C.map (hDom (p.1, eC.symm ⟨p.2.val, p.2.property.resolve_left hy⟩))
  let L : Set (unitInterval × (frontier Y ∪ C.set : Set (W U))) := (fun p => p.2.val) ⁻¹' frontier Y
  let R : Set (unitInterval × (frontier Y ∪ C.set : Set (W U))) := (fun p => p.2.val) ⁻¹' C.set
  have hfL (p) (hp : p ∈ L) : f p = p.2.val := dite_eq_left hp
  have hfR (p) (hp : p ∈ R) : f p = C.map (hDom (p.1, eC.symm ⟨p.2.val, hp⟩)) := by
    dsimp [f]
    split_ifs with hy
    · obtain ⟨q, hqK, hqEq⟩ := (hDF ▸ (show p.2.val ∈ C.set ∩ frontier Y from ⟨hp, hy⟩))
      have heq : eC.symm ⟨p.2.val, hp⟩ = ⟨q, hqK.2⟩ := by
        apply eC.injective; rw [eC.apply_symm_apply]; exact Subtype.ext hqEq.symm
      rw [heq]; dsimp [hDom]
      rw [halfCocoreProjW_fix hqK, ← add_smul, sub_add_cancel, one_smul]; exact hqEq.symm
    · rfl
  have hcL : ContinuousOn f L := (continuous_subtype_val.comp continuous_snd).continuousOn.congr hfL
  have hcR : ContinuousOn f R := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (C.continuous.comp (hDomCont.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      (eC.symm.continuous.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _))))).congr
      (fun p => (hfR p.val p.property).symm)
  have hc : Continuous f := by
    have hh := hcL.union_of_isClosed hcR
      (isClosed_frontier.preimage (continuous_subtype_val.comp continuous_snd))
      (hSetComp.isClosed.preimage (continuous_subtype_val.comp continuous_snd))
    have hCov : L ∪ R = univ := eq_univ_of_forall fun p => p.2.property
    rwa [hCov, continuousOn_univ] at hh
  have hIn (p) : f p ∈ frontier Y ∪ C.set := by
    by_cases hy : p.2.val ∈ frontier Y
    · exact hfL p hy ▸ Or.inl hy
    · rw [hfR p (p.2.property.resolve_left hy)]; exact Or.inr ⟨_, hDomIn _, rfl⟩
  refine ⟨subset_union_left, ⟨fun p => ⟨f p, hIn p⟩, hc.subtype_mk _⟩, ?_, ?_, ?_⟩
  · intro x; apply Subtype.ext; change f (0, x) = x.val
    by_cases hy : x.val ∈ frontier Y
    · exact hfL (0, x) hy
    · have hp : ((0, x) : unitInterval × _) ∈ R := x.property.resolve_left hy
      rw [hfR (0, x) hp]
      have h0 : hDom (0, eC.symm ⟨x.val, hp⟩) = (eC.symm ⟨x.val, hp⟩).val := by simp [hDom]
      rw [h0]; exact congrArg Subtype.val (eC.apply_symm_apply ⟨x.val, hp⟩)
  · intro x; change f (1, x) ∈ frontier Y
    by_cases hy : x.val ∈ frontier Y
    · exact hfL (1, x) hy ▸ hy
    · have hp : ((1, x) : unitInterval × _) ∈ R := x.property.resolve_left hy
      rw [hfR (1, x) hp]
      have h1 : hDom (1, eC.symm ⟨x.val, hp⟩) = halfCocoreProjW (eC.symm ⟨x.val, hp⟩).val := by simp [hDom]
      rw [h1]
      exact C.boundary ⟨_, halfCocoreProjW_mem_bdry (eC.symm ⟨x.val, hp⟩).property, rfl⟩
  · intro t x hx; exact Subtype.ext (hfL (t, x) hx)

end Poincare4D.H1.Handle.I3W
