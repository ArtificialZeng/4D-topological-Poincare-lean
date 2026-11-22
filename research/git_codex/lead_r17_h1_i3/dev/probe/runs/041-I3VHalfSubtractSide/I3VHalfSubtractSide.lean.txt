import I3VHalfSubtractTail
import I5XThreeDiskAdjunction

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3V

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3U

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Half-handle subtraction: `π₁`-surjection on both physical side slices -/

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
  let Z : CocoreR2 r.tail (X \ interior r.tail) O (.half s) 1 := r.cocore 0
  have hYX : r.tail ⊆ X := r.nested
  have hS : I5X.SetRetract (X ∩ sideSet U t) ((r.tail ∪ Z.set) ∩ sideSet U t) :=
    glue_trace_side_setRetract t r.closed (neat_isClosed N) hYX (by
      have hOne : (⋃ i : Fin 1, (r.cocore i).set) = Z.set := by
        ext x; simp only [mem_iUnion, Fin.exists_fin_one]; rfl
      have hr := r.retract_cocore
      rw [hOne] at hr
      exact hr)
  by_cases hts : s = t
  · subst hts
    let g : Disk (4 - 1) → W U := fun v => Z.map (v, (0 : ℝ))
    have hgCont : Continuous g := Z.continuous.comp (continuous_id.prodMk continuous_const)
    have hgInj : InjOn g (closedBall 0 1) := by
      intro x hx y hy he
      have h1 : (x, (0 : ℝ)) ∈ cocoreDom (.half s) 1 :=
        ⟨by rw [mem_closedBall_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg x)]
            exact mem_closedBall_zero_iff.mp hx, (show (0 : ℝ) ≤ 0 from le_rfl)⟩
      have h2 : (y, (0 : ℝ)) ∈ cocoreDom (.half s) 1 :=
        ⟨by rw [mem_closedBall_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg y)]
            exact mem_closedBall_zero_iff.mp hy, (show (0 : ℝ) ≤ 0 from le_rfl)⟩
      exact congrArg Prod.fst (Z.injOn h1 h2 he)
    have hgBound : g '' sphere (0 : Disk (4 - 1)) 1 ⊆ r.tail ∩ sideSet U s := by
      rintro _ ⟨v, hv, rfl⟩
      have hNorm : ‖(v, (0 : ℝ))‖ = 1 := by
        simp [Prod.norm_def, mem_sphere_zero_iff_norm.mp hv]
      have hDom : (v, (0 : ℝ)) ∈ cocoreDom (.half s) 1 :=
        ⟨mem_closedBall_zero_iff.mpr hNorm.le, (show (0 : ℝ) ≤ 0 from le_rfl)⟩
      exact ⟨r.closed.frontier_subset (Z.boundary ⟨_, ⟨mem_sphere_zero_iff_norm.mpr hNorm, hDom⟩, rfl⟩),
        Z.in_stratum.1 ⟨_, ⟨hDom, rfl⟩, rfl⟩⟩
    have hgInt : g '' ball (0 : Disk (4 - 1)) 1 ⊆ (r.tail ∩ sideSet U s)ᶜ := by
      rintro _ ⟨v, hv, rfl⟩ ⟨hvY, _⟩
      have hNorm : ‖(v, (0 : ℝ))‖ < 1 := by
        rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]
        exact mem_ball_zero_iff.mp hv
      have hDom : (v, (0 : ℝ)) ∈ cocoreDom (.half s) 1 :=
        ⟨mem_closedBall_zero_iff.mpr hNorm.le, (show (0 : ℝ) ≤ 0 from le_rfl)⟩
      have hi := Z.inside ⟨_, ⟨mem_ball_zero_iff.mpr hNorm, hDom⟩, rfl⟩
      exact hi.2 ⟨subset_closure hvY, hi.1.2⟩
    have hEqUnion : (r.tail ∪ Z.set) ∩ sideSet U s = I5X.diskUnion (r.tail ∩ sideSet U s) g := by
      ext w
      constructor
      · rintro ⟨hwY | ⟨q, hq, rfl⟩, hwS⟩
        · exact Or.inl ⟨hwY, hwS⟩
        · have hq0 : q.2 = 0 := (halfCocore_side_read Z hq hwS).2
          have hq1 : q.1 ∈ closedBall (0 : Disk (4 - 1)) 1 := by
            have := mem_closedBall_zero_iff.mp hq.1
            rw [Prod.norm_def] at this
            exact mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans this)
          exact Or.inr ⟨q.1, hq1, congrArg Z.map (Prod.ext rfl hq0.symm)⟩
      · rintro (⟨hwY, hwS⟩ | ⟨v, hv, rfl⟩)
        · exact ⟨Or.inl hwY, hwS⟩
        · have hDom : (v, (0 : ℝ)) ∈ cocoreDom (.half s) 1 :=
            ⟨by rw [mem_closedBall_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]
                exact mem_closedBall_zero_iff.mp hv, (show (0 : ℝ) ≤ 0 from le_rfl)⟩
          exact ⟨Or.inr ⟨_, hDom, rfl⟩, Z.in_stratum.1 ⟨_, ⟨hDom, rfl⟩, rfl⟩⟩
    have : PathConnectedSpace (sphere (0 : Disk (4 - 1)) 1) :=
      isPathConnected_iff_pathConnectedSpace.mp (by
        apply isPathConnected_sphere _ _ zero_le_one
        rw [← Module.finrank_eq_rank]
        simp)
    have hAdj := I5X.actualAdjunction_pi1Surj (r.tail ∩ sideSet U s)
      (r.closed.inter (isClosed_sideSet s)) g hgCont hgInj hgBound hgInt
    have hS' : I5X.SetRetract (X ∩ sideSet U s) (I5X.diskUnion (r.tail ∩ sideSet U s) g) :=
      hEqUnion ▸ hS
    exact I5X.pi1Surj_comp_iso subset_union_left hS'.1 hAdj (I5X.pi1Iso_of_setRetract hS')
  · have hEq : (r.tail ∪ Z.set) ∩ sideSet U t = r.tail ∩ sideSet U t := by
      ext w
      constructor
      · rintro ⟨hwY | ⟨q, hq, rfl⟩, hwS⟩
        · exact ⟨hwY, hwS⟩
        · exact False.elim (hts (halfCocore_side_read Z hq hwS).1)
      · rintro ⟨hwY, hwS⟩
        exact ⟨Or.inl hwY, hwS⟩
    have hS' : I5X.SetRetract (X ∩ sideSet U t) (r.tail ∩ sideSet U t) := hEq ▸ hS
    have hIso := I5X.pi1Iso_of_setRetract hS'
    exact ⟨hIso.1, hIso.2.1, fun a => (hIso.2.2 a).2⟩

end Poincare4D.H1.Handle.I3V
