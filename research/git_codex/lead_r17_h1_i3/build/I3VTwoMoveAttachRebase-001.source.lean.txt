import I3VTwoMoveAttachPi1

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open Path.Homotopic.Quotient (mk_trans mk_symm trans_assoc symm_trans trans_symm refl_trans trans_refl)

namespace Poincare4D.H1.Handle.I3V

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3U

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Two-move attach `π₁`-surjection and presentation pushforward -/

/-- When the second attach move cancels the half-handle arc `A`, the inclusion `X ⊆ r'.tail`
is `π₁`-surjective (on `π₀` and on every fundamental group). -/
theorem two_move_attach_pi1_surj {B X : Set (W U)} {N : NeatFrontier U X}
    (M : HalfExchange B N) (r : M.Result) (hm : M.mode = .attach)
    (A : HalfArcAttachment X M.site.disk M.side)
    (M' : InteriorExchange B r.neat) (r' : M'.Result) (hm' : M'.mode = .attach)
    (hArc : ArcHomotopicIntoOld A
      ((by simpa only [hm, Nested] using r.nested : X ⊆ r.tail).trans
        (by simpa only [hm', Nested] using r'.nested))
      (((by simpa only [hm, CoreDone] using r.core_done 0 : M.site.disk ⊆ interior r.tail).trans
        interior_subset).trans (by simpa only [hm', Nested] using r'.nested))) :
    I5X.pi1Surj X r'.tail
      ((by simpa only [hm, Nested] using r.nested : X ⊆ r.tail).trans
        (by simpa only [hm', Nested] using r'.nested)) := by
  have hX : IsClosed X := neat_isClosed N
  have hXr : X ⊆ r.tail := by simpa only [hm, Nested] using r.nested
  have hrr' : r.tail ⊆ r'.tail := by simpa only [hm', Nested] using r'.nested
  have hXr' : X ⊆ r'.tail := hXr.trans hrr'
  have hDr : M.site.disk ⊆ r.tail :=
    (by simpa only [hm, CoreDone] using r.core_done 0 : M.site.disk ⊆ interior r.tail).trans interior_subset
  have hDr' : M.site.disk ⊆ r'.tail := hDr.trans hrr'
  have hD : IsClosed M.site.disk := by
    have hEq : range (Subtype.val ∘ A.chart : unitInterval → W U) = M.site.disk := by
      ext x
      exact ⟨fun ⟨t, ht⟩ => ht ▸ (A.chart t).property,
        fun hx => ⟨A.chart.symm ⟨x, hx⟩, congrArg Subtype.val (A.chart.apply_symm_apply ⟨x, hx⟩)⟩⟩
    rw [← hEq]
    exact (isCompact_range (continuous_subtype_val.comp A.chart.continuous)).isClosed
  have hRet : I5X.SetRetract r.tail (X ∪ M.site.disk) :=
    glue_trace_set_retract hX r.closed hXr (by
      have hOne : (⋃ _ : Fin 1, M.site.disk) = M.site.disk := by ext x; simp
      simpa only [trace, hm, hOne] using r.retract_core)
  have hIsoXD : Pi1Iso (X ∪ M.site.disk) r.tail hRet.1 := I5X.pi1Iso_of_setRetract hRet
  have hSurjR : I5X.pi1Surj r.tail r'.tail hrr' := interior_attach_tail_pi1_surj M' r' hm'
  have hLiftToXD : ∀ {a b : X} (γ : Path (inc X r'.tail hXr' a) (inc X r'.tail hXr' b)),
      ∃ δ : Path a b, γ.Homotopic (δ.map (inc X r'.tail hXr').continuous) := by
    intro a b γ
    let aR : r.tail := inc X r.tail hXr a
    let bR : r.tail := inc X r.tail hXr b
    obtain ⟨dR⟩ := hSurjR.2.1 aR bR ⟨γ⟩
    obtain ⟨γR, hγR⟩ := I5X.lift_path_of_pi1_surj (inc r.tail r'.tail hrr') dR (hSurjR.2.2 aR) γ
    let aXD : (X ∪ M.site.disk : Set (W U)) := ⟨a.val, Or.inl a.property⟩
    let bXD : (X ∪ M.site.disk : Set (W U)) := ⟨b.val, Or.inl b.property⟩
    obtain ⟨dXD⟩ := hIsoXD.2.1 aXD bXD ⟨γR⟩
    obtain ⟨ζ, hζ⟩ := I5X.lift_path_of_pi1_surj (inc (X ∪ M.site.disk) r.tail hRet.1) dXD
      (hIsoXD.2.2 aXD).2 γR
    obtain ⟨δ, hδ⟩ := arc_union_path_lifts hX hD A hXr' hDr' hArc ζ
    refine ⟨δ, hγR.trans ?_⟩
    obtain ⟨H⟩ := hζ
    have hMap : (γR.map (inc r.tail r'.tail hrr').continuous).Homotopic
        (ζ.map (inc (X ∪ M.site.disk) r'.tail (union_subset hXr' hDr')).continuous) :=
      ⟨(H.map (inc r.tail r'.tail hrr')).cast rfl (Path.ext (funext fun _ => rfl))⟩
    exact hMap.trans hδ
  refine ⟨?_, ?_, ?_⟩
  · intro y
    obtain ⟨yR, ⟨p1⟩⟩ := hSurjR.1 y
    obtain ⟨yXD, ⟨p2⟩⟩ := hIsoXD.1 yR
    rcases yXD.property with h1 | h2
    · refine ⟨⟨yXD.val, h1⟩, ⟨(p2.map (inc r.tail r'.tail hrr').continuous).trans p1⟩⟩
    · let u := A.chart.symm ⟨yXD.val, h2⟩
      let seg (t : unitInterval) : unitInterval :=
        ⟨t.val * u.val, ⟨mul_nonneg t.property.1 u.property.1,
          by nlinarith [t.property.1, t.property.2, u.property.1, u.property.2]⟩⟩
      have hSeg0 : seg 0 = 0 := Subtype.ext (by simp [seg])
      have hSeg1 : seg 1 = u := Subtype.ext (by simp [seg])
      let slidePath : Path (inc X r'.tail hXr' A.left) (inc r.tail r'.tail hrr' (inc _ _ hRet.1 yXD)) :=
        ⟨⟨fun t => ⟨(A.chart (seg t)).val, hDr' (A.chart (seg t)).property⟩,
          (continuous_subtype_val.comp (A.chart.continuous.comp
            (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _))).subtype_mk _⟩,
          Subtype.ext (by change (A.chart (seg 0)).val = A.left.val; rw [hSeg0]; rfl),
          Subtype.ext (by
            change (A.chart (seg 1)).val = yXD.val
            rw [hSeg1]
            exact congrArg Subtype.val (A.chart.apply_symm_apply ⟨yXD.val, h2⟩))⟩
      exact ⟨A.left, ⟨slidePath.trans ((p2.map (inc r.tail r'.tail hrr').continuous).trans p1)⟩⟩
  · intro a b ⟨γ⟩
    obtain ⟨δ, _⟩ := hLiftToXD γ
    exact ⟨δ⟩
  · intro a g
    obtain ⟨γ, hγ⟩ := Quotient.exists_rep g.toPath
    obtain ⟨δ, hδ⟩ := hLiftToXD γ
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ), ?_⟩
    apply CategoryTheory.End.ext
    change (Path.Homotopic.Quotient.mk δ).map (inc X r'.tail hXr') = g.toPath
    rw [← Path.Homotopic.Quotient.mk_map, ← hγ]
    exact (Path.Homotopic.Quotient.eq.mpr hδ).symm

/-- Every point on either physical face of `r'.tail` is joined within that physical face
to a point on the same physical face of `X`. -/
theorem two_move_attach_side_joined {B X : Set (W U)} {N : NeatFrontier U X}
    (M : HalfExchange B N) (r : M.Result) (hm : M.mode = .attach)
    (A : HalfArcAttachment X M.site.disk M.side)
    (M' : InteriorExchange B r.neat) (r' : M'.Result) (hm' : M'.mode = .attach)
    (hPhys : closure M'.window ⊆ interiorStratum U) (s : Side) (p : SidePart s r'.tail) :
    ∃ p₀ : SidePart s X,
      Joined (intoSide s ((by simpa only [hm, Nested] using r.nested : X ⊆ r.tail).trans
        (by simpa only [hm', Nested] using r'.nested)) p₀) p := by
  have hXr : X ⊆ r.tail := by simpa only [hm, Nested] using r.nested
  have hrr' : r.tail ⊆ r'.tail := by simpa only [hm', Nested] using r'.nested
  have hDr : M.site.disk ⊆ r.tail :=
    (by simpa only [hm, CoreDone] using r.core_done 0 : M.site.disk ⊆ interior r.tail).trans interior_subset
  have hSame : SameSideSlices r.tail r'.tail :=
    same_side_slices_of_interior_support r'.outside (subset_closure.trans hPhys)
  let pR : SidePart s r.tail := sideBack hSame s p
  have hRetS : I5X.SetRetract (r.tail ∩ sideSet U s) ((X ∪ M.site.disk) ∩ sideSet U s) :=
    glue_trace_side_setRetract s (neat_isClosed N) r.closed hXr (by
      have hOne : (⋃ _ : Fin 1, M.site.disk) = M.site.disk := by ext x; simp
      simpa only [trace, hm, hOne] using r.retract_core)
  obtain ⟨q, ⟨γR⟩⟩ := (I5X.pi1Iso_of_setRetract hRetS).1 pR
  let jS : C(SidePart s r.tail, SidePart s r'.tail) := intoSide s hrr'
  have hEnd : jS pR = p := Subtype.ext rfl
  rcases q.property.1 with hqX | hqD
  · refine ⟨⟨q.val, hqX, q.property.2⟩, ⟨(γR.map jS.continuous).cast rfl hEnd.symm⟩⟩
  · have hEqS : M.side = s := by
      by_contra hne
      exact Set.disjoint_left.mp (I3A.sideSet_disjoint_of_ne hne) (A.side hqD) q.property.2
    have hSideA : M.site.disk ⊆ sideSet U s := hEqS ▸ A.side
    let u := A.chart.symm ⟨q.val, hqD⟩
    let seg (t : unitInterval) : unitInterval :=
      ⟨t.val * u.val, ⟨mul_nonneg t.property.1 u.property.1,
        by nlinarith [t.property.1, t.property.2, u.property.1, u.property.2]⟩⟩
    have hSeg0 : seg 0 = 0 := Subtype.ext (by simp [seg])
    have hSeg1 : seg 1 = u := Subtype.ext (by simp [seg])
    let p₀ : SidePart s X := ⟨A.left.val, A.left.property, hSideA (A.chart 0).property⟩
    let slideS : Path (intoSide s hXr p₀) (inc _ _ hRetS.1 q) :=
      ⟨⟨fun t => ⟨(A.chart (seg t)).val,
          hDr (A.chart (seg t)).property, hSideA (A.chart (seg t)).property⟩,
        (continuous_subtype_val.comp (A.chart.continuous.comp
          (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _))).subtype_mk _⟩,
        Subtype.ext (by change (A.chart (seg 0)).val = A.left.val; rw [hSeg0]; rfl),
        Subtype.ext (by
          change (A.chart (seg 1)).val = q.val
          rw [hSeg1]; exact congrArg Subtype.val (A.chart.apply_symm_apply ⟨q.val, hqD⟩))⟩
    exact ⟨p₀, ⟨((slideS.trans γR).map jS.continuous).cast rfl hEnd.symm⟩⟩

private theorem homotopic_cancel_ends {Z : Type*} [TopologicalSpace Z] {a b c d : Z}
    (u : Path a b) (v : Path b c) (w : Path d c) :
    ((u.symm.trans ((u.trans v).trans w.symm)).trans w).Homotopic v := by
  apply Path.Homotopic.Quotient.eq.mp
  simp only [mk_trans, mk_symm]
  rw [← trans_assoc (Path.Homotopic.Quotient.mk u).symm,
    ← trans_assoc (Path.Homotopic.Quotient.mk u).symm, symm_trans, refl_trans,
    trans_assoc, symm_trans, trans_refl]

/-- Push forward a presentation from `A` to `T` whenever `A ⊆ T` is `π₁`-surjective and every
point of each physical face of `T` can be joined within that face to `A`. -/
def pushPresentationOfSideJoined {A T : Set (W U)} (h : A ⊆ T)
    (hπ : I5X.pi1Surj A T h)
    (hSideJ : ∀ s (p : SidePart s T), ∃ p₀ : SidePart s A, Joined (intoSide s h p₀) p)
    (D : Presentation A) : Presentation T where
  count := D.count
  mark i := mapMark h (D.mark i)
  spans := by
    intro s p q γ
    obtain ⟨p₀, ⟨σp⟩⟩ := hSideJ s p
    obtain ⟨q₀, ⟨σq⟩⟩ := hSideJ s q
    let σpT := σp.map (intoTail s T).continuous
    let σqT := σq.map (intoTail s T).continuous
    let γ' : Path (inc A T h (intoTail s A p₀)) (inc A T h (intoTail s A q₀)) :=
      (σpT.trans γ).trans σqT.symm
    obtain ⟨d⟩ := hπ.2.1 (intoTail s A p₀) (intoTail s A q₀) ⟨γ'⟩
    obtain ⟨δ, hδ⟩ := I5X.lift_path_of_pi1_surj (inc A T h) d (hπ.2.2 (intoTail s A p₀)) γ'
    have hWord := relative_word_maps h (D.spans s p₀ q₀ δ)
    have hFull : RelativeWord (fun i => mapMark h (D.mark i)) s
        ((σpT.symm.trans (δ.map (inc A T h).continuous)).trans σqT) :=
      .concat (.concat (.reverse (.ofSide σp)) hWord) (.ofSide σq)
    have hHom : ((σpT.symm.trans (δ.map (inc A T h).continuous)).trans σqT).Homotopic γ :=
      (((Path.Homotopic.refl _).hcomp hδ.symm).hcomp (Path.Homotopic.refl _)).trans
        (homotopic_cancel_ends σpT γ σqT)
    exact .hom hFull hHom

/-- Two-move attach presentation pushforward: if the interior attach move `M'` cancels the
half-handle attach arc `A`, the original presentation of `X` pushes directly to `r'.tail`. -/
def two_move_attach_push_presentation {B X : Set (W U)} {N : NeatFrontier U X}
    (M : HalfExchange B N) (r : M.Result) (hm : M.mode = .attach)
    (A : HalfArcAttachment X M.site.disk M.side)
    (M' : InteriorExchange B r.neat) (r' : M'.Result) (hm' : M'.mode = .attach)
    (hPhys : closure M'.window ⊆ interiorStratum U)
    (hArc : ArcHomotopicIntoOld A
      ((by simpa only [hm, Nested] using r.nested : X ⊆ r.tail).trans
        (by simpa only [hm', Nested] using r'.nested))
      (((by simpa only [hm, CoreDone] using r.core_done 0 : M.site.disk ⊆ interior r.tail).trans
        interior_subset).trans (by simpa only [hm', Nested] using r'.nested)))
    (D : Presentation X) : Presentation r'.tail :=
  pushPresentationOfSideJoined
    ((by simpa only [hm, Nested] using r.nested : X ⊆ r.tail).trans
      (by simpa only [hm', Nested] using r'.nested))
    (two_move_attach_pi1_surj M r hm A M' r' hm' hArc)
    (two_move_attach_side_joined M r hm A M' r' hm' hPhys)
    D

end Poincare4D.H1.Handle.I3V
