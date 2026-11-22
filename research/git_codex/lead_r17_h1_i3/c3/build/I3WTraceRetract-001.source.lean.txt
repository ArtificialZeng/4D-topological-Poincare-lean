import I3WCocoreRetract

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

/-! ## Positive trace & complement strong deformation retractions for opaque `HandleResultR2` -/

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
