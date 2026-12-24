import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Proper.TailInversion

noncomputable section

/-! Actual cross-space maps for proper recognition. Every tail formula uses
native inversion in the original chart; no homeomorphism of the puncture is
assumed. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ProperRecognition
open Set Metric Topology DifferentialGeometry.Topology
open ProperCoreExtension
open scoped ContinuousMap
universe u v

/-- Finite closed-cover pasting, immediately consumed by the puncture maps
and the Euclidean homotopy below. -/
theorem exists_paste_closed {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (A B : Set X) (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = univ)
    (f : C(A, Y)) (g : C(B, Y))
    (hmeet : ∀ x (ha : x ∈ A) (hb : x ∈ B), f ⟨x, ha⟩ = g ⟨x, hb⟩) :
    ∃ F : C(X, Y), (∀ x : A, F x = f x) ∧ (∀ x : B, F x = g x) := by
  let S : Bool → Set X := fun b => if b then A else B
  let maps : ∀ b, C(S b, Y) := fun b => by cases b; exact g; exact f
  have hc (i j : Bool) (x : X) (hi : x ∈ S i) (hj : x ∈ S j) :
      maps i ⟨x, hi⟩ = maps j ⟨x, hj⟩ := by
    cases i <;> cases j
    · rfl
    · exact (hmeet x hj hi).symm
    · exact hmeet x hi hj
    · rfl
  have hcov : ⋃ b, S b = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    have hx : x ∈ A ∪ B := hcover.symm ▸ mem_univ x
    rcases hx with ha | hb
    · exact ⟨true, ha⟩
    · exact ⟨false, hb⟩
  have hs (b : Bool) : IsClosed (S b) := by cases b; exact hB; exact hA
  let F := ContinuousMap.liftClosedCover S maps hc hcov hs (locallyFinite_of_finite _)
  refine ⟨F, ?_, ?_⟩
  · intro x
    exact ContinuousMap.liftClosedCover_coe (i := true) (S := S) (φ := maps)
      (hφ := hc) (hcov := hcov) (hclosed := hs) (hfinite := locallyFinite_of_finite _) x
  · intro x
    exact ContinuousMap.liftClosedCover_coe (i := false) (S := S) (φ := maps)
      (hφ := hc) (hcov := hcov) (hclosed := hs) (hfinite := locallyFinite_of_finite _) x

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace Euclidean4 M]

abbrev PunctureCore (d : Disk 4 → M) : Set (Puncture d) :=
  Subtype.val ⁻¹' (Core d : Set M)

omit [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M] in
theorem core_union_tail (d : Disk 4 → M) : PunctureCore d ∪ Tail d = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases hc : x.val ∈ Core d
  · exact Or.inl hc
  · exact Or.inr (image_subset_range _ _ (not_not.mp hc))

/-- The actual puncture map equals f on the actual core and inversion of
the inverse-chart coordinate on the entire punctured chart disk. -/
theorem exists_puncture_to_euclidean (d : Disk 4 → M) (hd : isChartDisk d)
    (f : C(Core d, Disk 4))
    (hf : ∀ b, f (PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding b) =
      sphereInDisk b) :
    ∃ F : C(Puncture d, Euclidean4),
      (∀ x : Core d, F (coreInPuncture d x) = (f x : Euclidean4)) ∧
      (∀ x : Tail d, F x.val = (tailEquiv d hd x : Euclidean4)) := by
  let fc : C(PunctureCore d, Euclidean4) :=
    ⟨fun x => (f ⟨x.val.val, x.property⟩ : Euclidean4), by fun_prop⟩
  let ft : C(Tail d, Euclidean4) :=
    ⟨fun x => (tailEquiv d hd x : Euclidean4),
      continuous_subtype_val.comp (tailEquiv d hd).continuous⟩
  have hmeet (x : Puncture d) (hc : x ∈ PunctureCore d) (ht : x ∈ Tail d) :
      fc ⟨x, hc⟩ = ft ⟨x, ht⟩ := by
    let v := tailCoord d hd ⟨x, ht⟩
    have hn : ‖(v : Euclidean4)‖ = 1 := by
      apply le_antisymm (mem_closedBall_zero_iff.mp v.property)
      exact le_of_not_gt (fun hv => hc ⟨v, mem_diskInterior.mpr hv,
        chart_tailCoord d hd ⟨x, ht⟩⟩)
    let b : sphere (0 : Euclidean4) 1 := ⟨v, mem_sphere_zero_iff_norm.mpr hn⟩
    have hj : PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding b =
        (⟨x.val, hc⟩ : Core d) := by
      apply Subtype.ext
      exact chart_tailCoord d hd ⟨x, ht⟩
    have he : f ⟨x.val, hc⟩ = sphereInDisk b := by rw [← hj]; exact hf b
    change (f ⟨x.val, hc⟩ : Euclidean4) = inv4 (v : Euclidean4)
    rw [he]
    exact (inv4_sphere b).symm
  obtain ⟨F, hc, ht⟩ := exists_paste_closed (PunctureCore d) (Tail d)
    (hd.isOpen_image_diskInterior.isClosed_compl.preimage continuous_subtype_val)
    (isClosed_tail d hd) (core_union_tail d) fc ft hmeet
  exact ⟨F, fun x => hc ⟨coreInPuncture d x, x.property⟩, ht⟩

/-- The reverse map equals g inside the unit ball and the inverse chart-tail
homeomorphism on the full closed exterior. -/
theorem exists_euclidean_to_puncture (d : Disk 4 → M) (hd : isChartDisk d)
    (g : C(Disk 4, Core d))
    (hg : ∀ b, g (sphereInDisk b) =
      PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding b) :
    ∃ G : C(Euclidean4, Puncture d),
      (∀ x : Disk 4, G (x : Euclidean4) = coreInPuncture d (g x)) ∧
      (∀ x : Exterior, G x.val = ((tailEquiv d hd).symm x).val) := by
  let gc : C(Disk 4, Puncture d) := (coreInPuncture d).comp g
  let gt : C(Exterior, Puncture d) :=
    ⟨fun x => ((tailEquiv d hd).symm x).val,
      continuous_subtype_val.comp (tailEquiv d hd).symm.continuous⟩
  have hmeet (x : Euclidean4) (hc : x ∈ closedBall (0 : Euclidean4) 1)
      (ht : x ∈ Exterior) : gc ⟨x, hc⟩ = gt ⟨x, ht⟩ := by
    have hn : ‖x‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hc) ht
    let b : sphere (0 : Euclidean4) 1 := ⟨x, mem_sphere_zero_iff_norm.mpr hn⟩
    have hg' := hg b
    apply Subtype.ext
    change (g ⟨x, hc⟩).val = d (exteriorDisk ⟨x, ht⟩)
    have he : (⟨x, hc⟩ : Disk 4) = sphereInDisk b := rfl
    rw [he, hg']
    apply congrArg d
    apply Subtype.ext
    exact (inv4_sphere b).symm
  have hcover : closedBall (0 : Euclidean4) 1 ∪ Exterior = univ := by
    apply eq_univ_of_forall
    intro x
    rcases le_total ‖x‖ 1 with hx | hx
    · exact Or.inl (mem_closedBall_zero_iff.mpr hx)
    · exact Or.inr hx
  exact exists_paste_closed (closedBall (0 : Euclidean4) 1) Exterior
    isClosed_closedBall isClosed_exterior hcover gc gt hmeet

/-- Properness of the forward map is derived from the actual compact core
and the genuine closed-tail homeomorphism. -/
theorem proper_puncture_to_euclidean (h : M ≃ₕ Sphere4)
    (d : Disk 4 → M) (hd : isChartDisk d) (F : C(Puncture d, Euclidean4))
    (ht : ∀ x : Tail d, F x.val = (tailEquiv d hd x : Euclidean4)) :
    IsProperMap F := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨F.continuous, ?_⟩
  intro K hK
  let A := (tailEquiv d hd) ⁻¹' (Subtype.val ⁻¹' K : Set Exterior)
  have hA : IsCompact A := (tailEquiv d hd).isProperMap.isCompact_preimage
    (isClosed_exterior.isProperMap_subtypeVal.isCompact_preimage hK)
  apply ((isCompact_core_in_puncture h d hd).union
    (hA.image continuous_subtype_val)).of_isClosed_subset (hK.isClosed.preimage F.continuous)
  intro x hx
  by_cases hc : x.val ∈ Core d
  · exact Or.inl hc
  · have hxT : x ∈ Tail d := image_subset_range _ _ (not_not.mp hc)
    refine Or.inr ⟨⟨x, hxT⟩, ?_, rfl⟩
    change (tailEquiv d hd ⟨x, hxT⟩ : Euclidean4) ∈ K
    rw [← ht]
    exact hx

/-- Properness of the reverse map uses the compact Euclidean unit ball and
the inverse closed-tail homeomorphism, with the original puncture topology. -/
theorem proper_euclidean_to_puncture (d : Disk 4 → M) (hd : isChartDisk d)
    (G : C(Euclidean4, Puncture d))
    (ht : ∀ x : Exterior, G x.val = ((tailEquiv d hd).symm x).val) :
    IsProperMap G := by
  let : ChartedSpace Euclidean4 (Puncture d) :=
    TopologicalSpace.Opens.instChartedSpace
      (s := ⟨{d (diskCenter 4)}ᶜ, isOpen_compl_singleton⟩)
  let : LocallyCompactSpace (Puncture d) := ChartedSpace.locallyCompactSpace Euclidean4 (Puncture d)
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨G.continuous, ?_⟩
  intro K hK
  let A := (tailEquiv d hd).symm ⁻¹' (Subtype.val ⁻¹' K : Set (Tail d))
  have hA : IsCompact A := (tailEquiv d hd).symm.isProperMap.isCompact_preimage
    ((isClosed_tail d hd).isProperMap_subtypeVal.isCompact_preimage hK)
  apply (isCompact_closedBall (0 : Euclidean4) 1 |>.union
    (hA.image continuous_subtype_val)).of_isClosed_subset (hK.isClosed.preimage G.continuous)
  intro x hx
  by_cases hc : x ∈ closedBall (0 : Euclidean4) 1
  · exact Or.inl hc
  · have hxT : x ∈ Exterior := le_of_lt (lt_of_not_ge (fun hn => hc (mem_closedBall_zero_iff.mpr hn)))
    refine Or.inr ⟨⟨x, hxT⟩, ?_, rfl⟩
    change ((tailEquiv d hd).symm ⟨x, hxT⟩).val ∈ K
    rw [← ht]
    exact hx

/-- Direct coordinate formula on every nonzero point of the actual chart
disk, including its boundary. -/
theorem forward_chart_formula (d : Disk 4 → M) (hd : isChartDisk d)
    (F : C(Puncture d, Euclidean4))
    (ht : ∀ x : Tail d, F x.val = (tailEquiv d hd x : Euclidean4))
    (v : Disk 4) (hv : (v : Euclidean4) ≠ 0) :
    F (chartTailPoint d hd v hv).val = (‖(v : Euclidean4)‖⁻¹) ^ 2 • (v : Euclidean4) :=
  (ht _).trans ((tailEquiv_chartTailPoint d hd v hv).trans (inv4_formula v))

/-- The exterior formula lands at exactly the inverted disk coordinate in
the original chart, with no choice of an abstract collar coordinate. -/
theorem reverse_exterior_chart_formula (d : Disk 4 → M) (hd : isChartDisk d)
    (G : C(Euclidean4, Puncture d))
    (ht : ∀ x : Exterior, G x.val = ((tailEquiv d hd).symm x).val)
    (x : Exterior) : (G x.val).val = d (exteriorDisk x) :=
  congrArg Subtype.val (ht x)

end Poincare4D.ProperRecognition
