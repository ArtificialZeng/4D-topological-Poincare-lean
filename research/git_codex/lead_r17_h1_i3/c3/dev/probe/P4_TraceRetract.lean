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

/-! ## Positive retraction theorems on arbitrary (opaque) `HandleResultR2` -/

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
  · have hOpen : IsOpen (closure M.window)ᶜ := isClosed_closure.isOpen_compl
    have hAgree : r.tail ∩ (closure M.window)ᶜ = X ∩ (closure M.window)ᶜ := by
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

/-- Composition of two strong deformation retractions `C ⊆ B ⊆ A`. -/
theorem setRetract_trans {A B C : Set (W U)}
    (hBC : I5X.SetRetract B C) (hAB : I5X.SetRetract A B) :
    I5X.SetRetract A C := by
  obtain ⟨hBA, H₁, h10, h11, h1fix⟩ := hAB
  obtain ⟨hCB, H₂, h20, h21, h2fix⟩ := hBC
  let half : unitInterval → unitInterval := fun t =>
    ⟨min (2 * t.val) 1, ⟨le_min (by linarith [t.property.1]) zero_le_one, min_le_right _ _⟩⟩
  let second : unitInterval → unitInterval := fun t =>
    ⟨max (2 * t.val - 1) 0, ⟨le_max_right _ _, max_le (by linarith [t.property.2]) zero_le_one⟩⟩
  have hHalfC : Continuous half :=
    Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).min continuous_const) _
  have hSecC : Continuous second :=
    Continuous.subtype_mk (((continuous_const.mul continuous_subtype_val).sub continuous_const).max continuous_const) _
  let g (p : unitInterval × A) : A :=
    if p.1.val ≤ 1 / 2 then H₁ (half p.1, p.2)
    else ⟨(H₂ (second p.1, ⟨(H₁ (1, p.2)).val, h11 p.2⟩)).val,
      hBA (H₂ (second p.1, ⟨(H₁ (1, p.2)).val, h11 p.2⟩)).property⟩
  let L : Set (unitInterval × A) := {p | p.1.val ≤ 1 / 2}
  let R : Set (unitInterval × A) := {p | 1 / 2 ≤ p.1.val}
  have hgL : ContinuousOn g L := by
    refine (H₁.continuous.comp ((hHalfC.comp continuous_fst).prodMk continuous_snd)).continuousOn.congr ?_
    intro p hp; dsimp [g]; exact ite_eq_left hp
  have hgR : ContinuousOn g R := by
    have hc2 : Continuous (fun p : unitInterval × A =>
        (⟨(H₂ (second p.1, ⟨(H₁ (1, p.2)).val, h11 p.2⟩)).val,
          hBA (H₂ (second p.1, ⟨(H₁ (1, p.2)).val, h11 p.2⟩)).property⟩ : A)) :=
      (continuous_subtype_val.comp (H₂.continuous.comp ((hSecC.comp continuous_fst).prodMk
        ((continuous_subtype_val.comp (H₁.continuous.comp (continuous_const.prodMk continuous_snd))).subtype_mk _)))).subtype_mk _
    refine hc2.continuousOn.congr ?_
    intro p hp; dsimp [g]
    split_ifs with hle
    · have hhalf : p.1.val = 1 / 2 := le_antisymm hle hp
      have h1 : half p.1 = 1 := Subtype.ext (by dsimp [half]; rw [hhalf]; norm_num)
      have h2 : second p.1 = 0 := Subtype.ext (by dsimp [second]; rw [hhalf]; norm_num)
      rw [h1, h2, h20]
    · rfl
  have hgC : Continuous g := by
    have hh := hgL.union_of_isClosed hgR
      (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const)
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst))
    have hCov : L ∪ R = univ := eq_univ_of_forall fun p => le_total p.1.val (1 / 2)
    rwa [hCov, continuousOn_univ] at hh
  refine ⟨hCB.trans hBA, ⟨g, hgC⟩, ?_, ?_, ?_⟩
  · intro x; dsimp [g]; rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h0 : half 0 = 0 := Subtype.ext (by simp [half])
    rw [h0]; exact h10 x
  · intro x; dsimp [g]; rw [ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]
    have h1 : second 1 = 1 := Subtype.ext (by dsimp [second]; norm_num)
    rw [h1]; exact h21 ⟨(H₁ (1, x)).val, h11 x⟩
  · intro t x hx; dsimp [g]
    split_ifs with hle
    · exact h1fix (half t) x (hCB hx)
    · apply Subtype.ext
      have hxB : H₁ (1, x) = x := h1fix 1 x (hCB hx)
      have hsub : (⟨(H₁ (1, x)).val, h11 x⟩ : B) = ⟨x.val, hCB hx⟩ :=
        Subtype.ext (congrArg (Subtype.val : A → W U) hxB)
      rw [hsub]
      exact congrArg (Subtype.val : B → W U) (h2fix (second t) ⟨x.val, hCB hx⟩ hx)

/-- POSITIVE WILD-RESULT LEMMA (both modes): for EVERY half 1-handle `M` (`.subtract` OR `.attach`)
and EVERY opaque/arbitrary `r : M.Result`, the fields `cocore` and `retract_cocore` of `HandleResultR2`
ALREADY force a strong deformation retraction of `trace M.mode X r.tail` onto `frontier r.tail`,
fixing `frontier r.tail` pointwise. -/
theorem half_trace_setRetract_to_frontier {B X : Set (W U)} {N : NeatFrontier U X}
    (M : HalfExchange B N) (r : M.Result) :
    I5X.SetRetract (trace M.mode X r.tail) (frontier r.tail) := by
  obtain ⟨mode, s, ⟨k, hk1, hk2, p, core, hs, hi, hr, hst, ha, hsd, htr, hft⟩, hk, hp, O, hO, hD, hB, _⟩ := M
  dsimp at hk hp
  subst k p
  let Z : CocoreR2 r.tail (trace mode X r.tail) O (.half s) 1 := r.cocore 0
  have hOne : (⋃ i : Fin 1, (r.cocore i).set) = Z.set := by
    ext x; simp only [mem_iUnion, Fin.exists_fin_one]; rfl
  obtain ⟨hSub, H, h0, hStay, h1, hFix, _, _⟩ := hOne ▸ r.retract_cocore
  have hAB : I5X.SetRetract (trace mode X r.tail) (frontier r.tail ∪ Z.set) :=
    ⟨hSub, ⟨fun q => ⟨H q, hStay q.1 q.2⟩, H.continuous.subtype_mk _⟩,
      fun x => Subtype.ext (h0 x), fun x => h1 x, fun t x hx => Subtype.ext (hFix t x hx)⟩
  exact setRetract_trans (halfCocore_frontier_setRetract Z) hAB

/-- In `.attach` mode, for EVERY opaque/arbitrary `r : M.Result`, the closed complement
`(interior X)ᶜ` strong deformation retracts onto `(interior r.tail)ᶜ`. -/
theorem half_attach_compl_setRetract {B X : Set (W U)} {N : NeatFrontier U X}
    (M : HalfExchange B N) (r : M.Result) (hm : M.mode = .attach) :
    I5X.SetRetract (interior X)ᶜ (interior r.tail)ᶜ := by
  classical
  have hXY : X ⊆ r.tail := by simpa only [hm, Nested] using r.nested
  have hSub : (interior r.tail)ᶜ ⊆ (interior X)ᶜ := compl_subset_compl.mpr (interior_mono hXY)
  obtain ⟨_, H, h0, h1, hFix⟩ := by
    simpa only [trace, hm] using half_trace_setRetract_to_frontier M r
  let A := (interior r.tail)ᶜ
  let T := r.tail \ interior X
  have hAT : A ∪ T = (interior X)ᶜ := by
    ext x; constructor
    · rintro (h | h); exact hSub h; exact h.2
    · intro hx; by_cases hi : x ∈ interior r.tail
      · exact Or.inr ⟨interior_subset hi, hx⟩
      · exact Or.inl hi
  have hAinterT : A ∩ T = frontier r.tail := by
    ext x; constructor
    · rintro ⟨hA, hT⟩; exact ⟨subset_closure hT.1, hA⟩
    · rintro ⟨hCl, hNotInt⟩
      refine ⟨hNotInt, r.closed.closure_eq ▸ hCl, fun hIntX => hNotInt (interior_mono hXY hIntX)⟩
  let f (p : unitInterval × ((interior X)ᶜ : Set (W U))) : W U :=
    if ha : p.2.val ∈ A then p.2.val else
      (H (p.1, ⟨p.2.val, interior_subset (not_not.mp ha), p.2.property⟩)).val
  let L : Set (unitInterval × ((interior X)ᶜ : Set (W U))) := (fun p => p.2.val) ⁻¹' A
  let R : Set (unitInterval × ((interior X)ᶜ : Set (W U))) := (fun p => p.2.val) ⁻¹' T
  have hfL (p) (hp : p ∈ L) : f p = p.2.val := dite_eq_left hp
  have hfR (p) (hp : p ∈ R) : f p = (H (p.1, ⟨p.2.val, hp⟩)).val := by
    dsimp [f]; split_ifs with ha
    · have hFr : p.2.val ∈ frontier r.tail := hAinterT ▸ ⟨ha, hp⟩
      exact (congrArg Subtype.val (hFix p.1 ⟨p.2.val, hp⟩ hFr)).symm
    · rfl
  have hcL : ContinuousOn f L := (continuous_subtype_val.comp continuous_snd).continuousOn.congr hfL
  have hcR : ContinuousOn f R := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (H.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)))).congr
      (fun p => (hfR p.val p.property).symm)
  have hc : Continuous f := by
    have hh := hcL.union_of_isClosed hcR
      (isOpen_interior.isClosed_compl.preimage (continuous_subtype_val.comp continuous_snd))
      ((r.closed.inter isOpen_interior.isClosed_compl).preimage (continuous_subtype_val.comp continuous_snd))
    have hCov : L ∪ R = univ := eq_univ_of_forall fun p => by
      have hp : p.2.val ∈ A ∪ T := hAT.symm ▸ p.2.property; exact hp
    rwa [hCov, continuousOn_univ] at hh
  have hIn (p) : f p ∈ (interior X)ᶜ := by
    by_cases ha : p.2.val ∈ A
    · exact hfL p ha ▸ hSub ha
    · have hp : p ∈ R := ⟨interior_subset (not_not.mp ha), p.2.property⟩
      rw [hfR p hp]; exact (H (p.1, ⟨p.2.val, hp⟩)).property.2
  refine ⟨hSub, ⟨fun p => ⟨f p, hIn p⟩, hc.subtype_mk _⟩, ?_, ?_, ?_⟩
  · intro x; apply Subtype.ext; change f (0, x) = x.val
    by_cases ha : x.val ∈ A
    · exact hfL (0, x) ha
    · rw [hfR (0, x) ⟨interior_subset (not_not.mp ha), x.property⟩]
      exact congrArg Subtype.val (h0 _)
  · intro x; change f (1, x) ∈ A
    by_cases ha : x.val ∈ A
    · exact hfL (1, x) ha ▸ ha
    · rw [hfR (1, x) ⟨interior_subset (not_not.mp ha), x.property⟩]
      exact (h1 _).2
  · intro t x hx; exact Subtype.ext (hfL (t, x) hx)

end Poincare4D.H1.Handle.I3W
