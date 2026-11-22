import I3CClosedDisks
import DifferentialGeometry.Topology.Homotopy.SquareBoundary

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open DifferentialGeometry.Topology

namespace ClosedTwoCell

variable {Z : Type*} [TopologicalSpace Z] [T1Space Z] {X : Set Z} {ι : Type*} [Finite ι]

private theorem continuous_of_finite_closed_cover {A B J : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [Finite J] {K : J → Set A} {f : A → B}
    (hc : ∀ i, IsClosed (K i)) (hcov : ⋃ i, K i = univ)
    (hf : ∀ i, ContinuousOn f (K i)) : Continuous f := by
  apply continuous_iff_isClosed.mpr
  intro a ha
  have he : f ⁻¹' a = ⋃ i, K i ∩ f ⁻¹' a := by
    ext w
    simp only [mem_iUnion, mem_inter_iff, mem_preimage]
    exact ⟨fun hw => by
      have : w ∈ ⋃ i, K i := hcov.symm ▸ mem_univ _
      obtain ⟨i, hi⟩ := mem_iUnion.mp this
      exact ⟨i, hi, hw⟩,
      fun ⟨_, _, hw⟩ => hw⟩
  rw [he]
  apply isClosed_iUnion_of_finite
  intro i
  have hF := (continuousOn_iff_continuous_domRestrict.mp (hf i)).isClosed_preimage a ha
  have hClosed := (hc i).isClosedMap_subtype_val _ hF
  have hEq : (Subtype.val : K i → A) '' ((K i).restrict f ⁻¹' a) =
      K i ∩ f ⁻¹' a := by
    ext w
    exact ⟨fun ⟨v, hv, he⟩ => he ▸ ⟨v.property, hv⟩,
      fun ⟨hw, hfw⟩ => ⟨⟨w,hw⟩, hfw, rfl⟩⟩
  exact hEq ▸ hClosed

private def expand (t : unitInterval) (z : ClosedTwoDisk) : ClosedTwoDisk :=
  ⟨AffineMap.lineMap z.val (‖z.val‖⁻¹ • z.val) t.val,
    (convex_closedBall _ _).lineMap_mem z.property (by
      change ‖‖z.val‖⁻¹ • z.val - 0‖ ≤ 1
      by_cases hz : z.val = 0
      · simp [hz]
      · have hn : 0 < ‖z.val‖ := norm_pos_iff.mpr hz
        simp [norm_smul, abs_of_pos (inv_pos.mpr hn), hn.ne']) t.property⟩

private theorem expand_zero (z : ClosedTwoDisk) : expand 0 z = z := by
  apply Subtype.ext
  simp [expand]

private theorem expand_fixed (t : unitInterval) (z : ClosedTwoDisk) (h : ‖z.val‖ = 1) :
    expand t z = z := by
  apply Subtype.ext
  simp [expand, h]

private theorem expand_one_norm (z : ClosedTwoDisk) (hz : z.val ≠ 0) :
    ‖(expand 1 z).val‖ = 1 := by
  have hn := norm_pos_iff.mpr hz
  simp [expand, norm_smul, abs_of_pos (inv_pos.mpr hn), hn.ne']

private theorem continuous_expand :
    Continuous (fun p : unitInterval × {z : ClosedTwoDisk | z.val ≠ 0} => expand p.1 p.2.val) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : unitInterval × {z : ClosedTwoDisk | z.val ≠ 0} =>
    AffineMap.lineMap p.2.val.val (‖p.2.val.val‖⁻¹ • p.2.val.val) p.1.val)
  simp only [AffineMap.lineMap_apply_module]
  have hz : Continuous (fun p : unitInterval × {z : ClosedTwoDisk | z.val ≠ 0} => p.2.val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  have ht : Continuous (fun p : unitInterval × {z : ClosedTwoDisk | z.val ≠ 0} => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub ht).smul hz).add
    (ht.smul ((hz.norm.inv₀ (fun p => norm_ne_zero_iff.mpr p.2.property)).smul hz))

private theorem outside_center (D : ι → ClosedTwoCell X) (x : outer D) (i : ι) :
    x.val.val ≠ (D i).center :=
  fun h => x.property (mem_iUnion.mpr ⟨i,h⟩)

private def coordinate (D : ι → ClosedTwoCell X) (i : ι)
    (x : outer D) (hx : x.val.val ∈ (D i).disk) : {z : ClosedTwoDisk | z.val ≠ 0} :=
  ⟨(D i).chart.symm ⟨x.val.val,hx⟩, by
    intro hz
    have he : (D i).chart.symm ⟨x.val.val,hx⟩ = ⟨0,by simp⟩ := Subtype.ext hz
    have hval : ((D i).chart ((D i).chart.symm ⟨x.val.val,hx⟩)).val = (D i).center :=
      congrArg (fun z => ((D i).chart z).val) he
    rw [(D i).chart.apply_symm_apply] at hval
    exact outside_center D x i hval⟩

private theorem coordinate_read (D : ι → ClosedTwoCell X) (i : ι)
    (x : outer D) (hx : x.val.val ∈ (D i).disk) :
    ((D i).chart (coordinate D i x hx).val).val = x.val.val := by
  exact congrArg Subtype.val ((D i).chart.apply_symm_apply ⟨x.val.val, hx⟩)

theorem outer_retracts_to_old (D : ι → ClosedTwoCell X) (hX : IsClosed X)
    (hD : Pairwise (fun i j => Disjoint (D i).disk (D j).disk)) :
    ∃ (r : C(outer D, X)) (F : C(unitInterval × outer D, carrier D)),
      (∀ x, F (0,x) = x.val) ∧
      (∀ x, F (1,x) = ContinuousMap.inclusion (show X ⊆ carrier D from subset_union_left) (r x)) ∧
      (∀ t x, x.val.val ∈ X → F (t,x) = x.val) := by
  classical
  have hIdx (x : outer D) (hx : x.val.val ∉ X) : ∃ i, x.val.val ∈ (D i).disk :=
    mem_iUnion.mp (x.val.property.resolve_left hx)
  let F (p : unitInterval × outer D) : Z :=
    if hx : p.2.val.val ∈ X then p.2.val.val else
      let i := Classical.choose (hIdx p.2 hx)
      ((D i).chart (expand p.1 (coordinate D i p.2 (Classical.choose_spec (hIdx p.2 hx))).val)).val
  have hOld (p : unitInterval × outer D) (hx : p.2.val.val ∈ X) : F p = p.2.val.val := by
    simp [F, hx]
  have hDisk (p : unitInterval × outer D) (i : ι) (hx : p.2.val.val ∈ (D i).disk) :
      F p = ((D i).chart (expand p.1 (coordinate D i p.2 hx).val)).val := by
    dsimp [F]
    split_ifs with hOld'
    · rw [expand_fixed]
      · exact (coordinate_read D i p.2 hx).symm
      · apply ((D i).attaches _).mp
        rwa [coordinate_read]
    · let j := Classical.choose (hIdx p.2 hOld')
      have hj : p.2.val.val ∈ (D j).disk := Classical.choose_spec (hIdx p.2 hOld')
      have he : j = i := by
        by_contra hn
        exact Set.disjoint_left.mp (hD hn) hj hx
      subst i
      rfl
  let K : Option ι → Set (unitInterval × outer D) :=
    fun j => (fun p => p.2.val.val) ⁻¹' j.elim X (fun i => (D i).disk)
  have hVal : Continuous (fun p : unitInterval × outer D => p.2.val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  have hK (j : Option ι) : IsClosed (K j) := by
    cases j
    · exact hX.preimage hVal
    · exact (D _).closed.preimage hVal
  have hCov : ⋃ j, K j = univ := by
    apply eq_univ_of_forall
    intro p
    rcases p.2.val.property with hx | hd
    · exact mem_iUnion.mpr ⟨none,hx⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hd
      exact mem_iUnion.mpr ⟨some i,hi⟩
  have hCont : Continuous F := by
    apply continuous_of_finite_closed_cover hK hCov
    intro j
    cases j with
    | none => exact hVal.continuousOn.congr hOld
    | some i =>
      rw [continuousOn_iff_continuous_domRestrict]
      let d (p : K (some i)) : (D i).disk := ⟨p.val.2.val.val,p.property⟩
      have hd : Continuous d := (hVal.comp continuous_subtype_val).subtype_mk _
      have hc : Continuous (fun p : K (some i) => coordinate D i p.val.2 p.property) :=
        ((D i).chart.symm.continuous.comp hd).subtype_mk _
      have hm := continuous_subtype_val.comp ((D i).chart.continuous.comp
        (continuous_expand.comp ((continuous_fst.comp continuous_subtype_val).prodMk hc)))
      exact hm.congr (fun p => (hDisk p.val i p.property).symm)
  have hMem (p : unitInterval × outer D) : F p ∈ carrier D := by
    by_cases hx : p.2.val.val ∈ X
    · exact (hOld _ hx).symm ▸ Or.inl hx
    · obtain ⟨i, hi⟩ := hIdx p.2 hx
      rw [hDisk _ i hi]
      exact Or.inr (mem_iUnion.mpr ⟨i, ((D i).chart _).property⟩)
  have hEnd (x : outer D) : F (1,x) ∈ X := by
    by_cases hx : x.val.val ∈ X
    · exact (hOld _ hx).symm ▸ hx
    · obtain ⟨i, hi⟩ := hIdx x hx
      rw [hDisk _ i hi]
      apply ((D i).attaches _).mpr
      exact expand_one_norm _ (coordinate D i x hi).property
  refine ⟨⟨fun x => ⟨F (1,x), hEnd x⟩,
    (hCont.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,
    ⟨fun p => ⟨F p,hMem p⟩, hCont.subtype_mk _⟩,
    ?_, fun _ => rfl, fun t x hx => Subtype.ext (hOld (t,x) hx)⟩
  intro x
  apply Subtype.ext
  change F (0,x) = x.val.val
  by_cases hx : x.val.val ∈ X
  · exact hOld _ hx
  · obtain ⟨i, hi⟩ := hIdx x hx
    rw [hDisk _ i hi, expand_zero]
    exact coordinate_read D i x hi

/-- The closed two-cell union receives every relative-endpoint path class from
the old space. Disconnected old spaces and empty batches are included. -/
theorem old_path_surjective (D : ι → ClosedTwoCell X) (hX : IsClosed X)
    (hD : Pairwise (fun i j => Disjoint (D i).disk (D j).disk))
    (a b : X) (γ : Path (ContinuousMap.inclusion (show X ⊆ carrier D from subset_union_left) a) (ContinuousMap.inclusion (show X ⊆ carrier D from subset_union_left) b)) :
    ∃ δ : Path a b, γ.Homotopic (δ.map (ContinuousMap.inclusion (show X ⊆ carrier D from subset_union_left)).continuous) := by
  let e := ContinuousMap.inclusion (show X ⊆ carrier D from subset_union_left)
  have ha (x : X) : e x ∈ outer D := by
    intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact (D i).center_not_mem (show (D i).center ∈ X from hi ▸ x.property)
  let a' : outer D := ⟨e a, ha a⟩
  let b' : outer D := ⟨e b, ha b⟩
  obtain ⟨q, hq⟩ := pathLift_star_open_cover (isOpen_outer D) (isOpen_inner D hX hD)
    (cover_outer_inner D) (pairwise_inner D hD) (simplyConnected_inner D)
    (overlap_pathConnected D hD) a' b' γ
  obtain ⟨r, F, h0, h1, hfix⟩ := outer_retracts_to_old D hX hD
  have hr (x : X) : r ⟨e x, ha x⟩ = x := by
    apply Subtype.ext
    exact congrArg (fun z : carrier D => z.val)
      ((h1 ⟨e x, ha x⟩).symm.trans (hfix 1 ⟨e x, ha x⟩ x.property))
  let δ : Path a b := (q.map r.continuous).cast (hr a).symm (hr b).symm
  let H : C(unitInterval × unitInterval, carrier D) :=
    F.comp ⟨fun p => (p.1, q p.2), continuous_fst.prodMk (q.continuous.comp continuous_snd)⟩
  have hS := square_boundary_homotopic (q.map continuous_subtype_val) (δ.map e.continuous)
    (Path.refl (e a)) (Path.refl (e b)) H
    (fun _ => h0 _) (fun _ => h1 _) (by intro t; change F (t, q 0) = e a; rw [q.source]; exact hfix t _ a.property)
    (by intro t; change F (t, q 1) = e b; rw [q.target]; exact hfix t _ b.property)
  exact ⟨δ, hq.trans ((Path.Homotopic.trans_refl _).symm.trans
    (hS.trans (Path.Homotopic.refl_trans _)))⟩

end ClosedTwoCell
end Poincare4D.H1.Handle.I3C
