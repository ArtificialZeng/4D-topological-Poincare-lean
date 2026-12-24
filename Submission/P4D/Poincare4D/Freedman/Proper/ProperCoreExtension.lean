import Submission.P4D.Port436
import Submission.P4D.Poincare4D.PunctureContractibility
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

noncomputable section

/-!
TARGET (still open here): for the actual Hausdorff topological four-manifold
M and h : M ≃ₕ Sphere4, construct a proper homotopy equivalence
(M \ {p}) ≃ₚ Euclidean4, with both inverse homotopies proper as maps on I × X.

This checkpoint constructs the actual puncture extension of a boundary-fixed
homotopy of its chart-disk exterior and proves uniform properness. It does
not assume or conclude Euclidean recognition. The missing relative core
maps and inverse homotopy remain explicit obligations.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ProperCoreExtension

open Set Metric Topology DifferentialGeometry.Topology
open scoped ContinuousMap

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace Euclidean4 M]

abbrev Puncture (d : Disk 4 → M) := ({d (diskCenter 4)}ᶜ : Set M)
abbrev Core (d : Disk 4 → M) := PunctureRadialCore.Core d

/-- The actual exterior includes continuously into the actual puncture. -/
def coreInPuncture (d : Disk 4 → M) : C(Core d, Puncture d) :=
  ⟨fun x => ⟨x, fun hx => x.property
    ⟨diskCenter 4, diskCenter_mem_diskInterior, hx.symm⟩⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- Compactness is derived from the original homotopy-sphere hypothesis. -/
theorem isCompact_core (h : M ≃ₕ Sphere4) (d : Disk 4 → M)
    (hd : isChartDisk d) : IsCompact (Core d : Set M) := by
  let : CompactSpace M := compactSpace_of_homotopyEquiv_sphere4 h
  exact hd.isOpen_image_diskInterior.isClosed_compl.isCompact

/-- The subset supporting all the new homotopies is compact in the puncture,
not merely in its one-point compactification. -/
theorem isCompact_core_in_puncture (h : M ≃ₕ Sphere4) (d : Disk 4 → M)
    (hd : isChartDisk d) :
    IsCompact (Subtype.val ⁻¹' (Core d : Set M) : Set (Puncture d)) := by
  apply _root_.Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    (isCompact_core h d hd)
  intro x hx
  exact ⟨coreInPuncture d ⟨x, hx⟩, rfl⟩

/-- The actual core has both properties required for the proposed compact
core route. No boundary-relative equivalence is inferred from them. -/
theorem compact_contractible_core (h : M ≃ₕ Sphere4) (d : Disk 4 → M)
    (hd : isChartDisk d) :
    IsCompact (Core d : Set M) ∧ ContractibleSpace (Core d) :=
  ⟨isCompact_core h d hd,
    contractibleSpace_compl_chartDisk_of_homotopyEquiv_sphere4 h d hd⟩

private theorem boundary_overlap (d : Disk 4 → M) (hd : isChartDisk d)
    (x : M) (hc : x ∈ Core d) (ha : x ∈ range d) :
    ∃ b : sphere (0 : Euclidean4) 1,
      PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding b =
        (⟨x, hc⟩ : Core d) := by
  obtain ⟨v, rfl⟩ := ha
  have hn : ‖(v : Euclidean4)‖ = 1 := by
    apply le_antisymm (mem_closedBall_zero_iff.mp v.property)
    exact le_of_not_gt (fun hv => hc ⟨v, mem_diskInterior.mpr hv, rfl⟩)
  refine ⟨⟨v, mem_sphere_zero_iff_norm.mpr hn⟩, ?_⟩
  apply Subtype.ext
  exact congrArg d (Subtype.ext rfl)

/-- Paste a family on the actual core to the identity on the entire
punctured chart disk. The compatibility assumption concerns exactly its
actual boundary sphere. -/
theorem exists_extension_family (d : Disk 4 → M) (hd : isChartDisk d)
    (H : C(unitInterval × Core d, Core d))
    (hb : ∀ t b, H (t, PunctureCoreRetraction.diskSphereInOutside d
      hd.isClosedEmbedding b) =
        PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding b) :
    ∃ F : C(unitInterval × Puncture d, Puncture d),
      (∀ t (x : Core d), F (t, coreInPuncture d x) = coreInPuncture d (H (t, x))) ∧
      (∀ t (x : Puncture d), x.val ∈ range d → F (t, x) = x) := by
  let S : Bool → Set (unitInterval × Puncture d) := fun b =>
    if b then {z | z.2.val ∈ Core d} else {z | z.2.val ∈ range d}
  let maps : ∀ b, C(S b, Puncture d) := fun b => by
    cases b
    · exact ⟨fun z => z.val.2, continuous_snd.comp continuous_subtype_val⟩
    · exact (coreInPuncture d).comp (H.comp
        ⟨fun z => (z.val.1, ⟨z.val.2.val, z.property⟩), by fun_prop⟩)
  have hmeet (z : unitInterval × Puncture d) (hc : z.2.val ∈ Core d)
      (ha : z.2.val ∈ range d) :
      coreInPuncture d (H (z.1, ⟨z.2.val, hc⟩)) = z.2 := by
    obtain ⟨b, he⟩ := boundary_overlap d hd z.2.val hc ha
    have hh := hb z.1 b
    rw [he] at hh
    exact (congrArg (coreInPuncture d) hh).trans (Subtype.ext rfl)
  have hcompat (i j : Bool) (z : unitInterval × Puncture d)
      (hi : z ∈ S i) (hj : z ∈ S j) : maps i ⟨z, hi⟩ = maps j ⟨z, hj⟩ := by
    cases i <;> cases j
    · rfl
    · exact (hmeet z hj hi).symm
    · exact hmeet z hi hj
    · rfl
  have hcover : ⋃ i, S i = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hc : z.2.val ∈ Core d
    · exact mem_iUnion.mpr ⟨true, hc⟩
    · have hx : z.2.val ∈ d '' diskInterior 4 := not_not.mp hc
      exact mem_iUnion.mpr ⟨false, image_subset_range _ _ hx⟩
  have hclosed (i : Bool) : IsClosed (S i) := by
    cases i
    · exact hd.isClosedEmbedding.isClosed_range.preimage (by fun_prop)
    · exact hd.isOpen_image_diskInterior.isClosed_compl.preimage (by fun_prop)
  let F := ContinuousMap.liftClosedCover S maps hcompat hcover hclosed
    (locallyFinite_of_finite _)
  refine ⟨F, ?_, ?_⟩
  · intro t x
    exact ContinuousMap.liftClosedCover_coe (S := S) (φ := maps)
      (hφ := hcompat) (hcov := hcover) (hclosed := hclosed)
      (hfinite := locallyFinite_of_finite _) (i := true)
      ⟨(t, coreInPuncture d x), x.property⟩
  · intro t x hx
    exact ContinuousMap.liftClosedCover_coe (S := S) (φ := maps)
      (hφ := hcompat) (hcov := hcover) (hclosed := hclosed)
      (hfinite := locallyFinite_of_finite _) (i := false) ⟨(t, x), hx⟩

/-- Uniform compact avoidance is explicit: the single compact L works for
every t, including both endpoints of the closed interval. -/
theorem uniform_avoidance_extension (h : M ≃ₕ Sphere4) (d : Disk 4 → M)
    (hd : isChartDisk d) (F : C(unitInterval × Puncture d, Puncture d))
    (hF : ∀ t (x : Puncture d), x.val ∈ range d → F (t, x) = x)
    (K : Set (Puncture d)) (hK : IsCompact K) :
    ∃ L : Set (Puncture d), IsCompact L ∧ K ⊆ L ∧
      ∀ t x, x ∉ L → F (t, x) ∉ K := by
  let C : Set (Puncture d) := Subtype.val ⁻¹' (Core d : Set M)
  refine ⟨K ∪ C, hK.union (isCompact_core_in_puncture h d hd),
    subset_union_left, ?_⟩
  intro t x hx
  have hc : x.val ∉ Core d := fun hc => hx (Or.inr hc)
  have ha : x.val ∈ range d := image_subset_range _ _ (not_not.mp hc)
  rw [hF t x ha]
  exact fun hk => hx (Or.inl hk)

/-- This is properness of the whole map I × P → P, not just properness of
its time slices. The closed preimage lies in I × (K ∪ C), a compact set. -/
theorem isProperMap_extension (h : M ≃ₕ Sphere4) (d : Disk 4 → M)
    (hd : isChartDisk d) (F : C(unitInterval × Puncture d, Puncture d))
    (hF : ∀ t (x : Puncture d), x.val ∈ range d → F (t, x) = x) :
    IsProperMap F := by
  let : ChartedSpace Euclidean4 (Puncture d) :=
    TopologicalSpace.Opens.instChartedSpace
      (s := ⟨{d (diskCenter 4)}ᶜ, isOpen_compl_singleton⟩)
  let : LocallyCompactSpace (Puncture d) := ChartedSpace.locallyCompactSpace Euclidean4 (Puncture d)
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨F.continuous, ?_⟩
  intro K hK
  obtain ⟨L, hL, _, havoid⟩ := uniform_avoidance_extension h d hd F hF K hK
  apply (isCompact_univ.prod hL).of_isClosed_subset (hK.isClosed.preimage F.continuous)
  intro z hz
  exact ⟨mem_univ _, not_not.mp (fun hzL => havoid z.1 z.2 hzL hz)⟩

/-- A boundary-fixed homotopy on the actual compact core has an actual
proper extension over the original puncture, with exact core/collar formulas.
The relative core homotopy is input to this lemma, not asserted to exist. -/
theorem exists_proper_extension_family (h : M ≃ₕ Sphere4) (d : Disk 4 → M)
    (hd : isChartDisk d) (H : C(unitInterval × Core d, Core d))
    (hb : ∀ t b, H (t, PunctureCoreRetraction.diskSphereInOutside d
      hd.isClosedEmbedding b) =
        PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding b) :
    ∃ F : C(unitInterval × Puncture d, Puncture d), IsProperMap F ∧
      (∀ t (x : Core d), F (t, coreInPuncture d x) = coreInPuncture d (H (t, x))) ∧
      (∀ t (x : Puncture d), x.val ∈ range d → F (t, x) = x) := by
  obtain ⟨F, hc, ha⟩ := exists_extension_family d hd H hb
  exact ⟨F, isProperMap_extension h d hd F ha, hc, ha⟩

/-- Consume a genuine boundary-relative core homotopy by constructing its
proper homotopy on the original puncture. Endpoint values and the collar
formula are part of the proved conclusion. -/
theorem exists_proper_extension_homotopy (h : M ≃ₕ Sphere4)
    (d : Disk 4 → M) (hd : isChartDisk d) (f₀ f₁ : C(Core d, Core d))
    (H : f₀.HomotopyRel f₁
      (range (PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding)))
    (hf₀ : ∀ b, f₀ (PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding b) =
      PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding b) :
    ∃ (F₀ F₁ : C(Puncture d, Puncture d)) (F : F₀.Homotopy F₁),
      IsProperMap F ∧
      (∀ x : Core d, F₀ (coreInPuncture d x) = coreInPuncture d (f₀ x)) ∧
      (∀ x : Core d, F₁ (coreInPuncture d x) = coreInPuncture d (f₁ x)) ∧
      (∀ t (x : Puncture d), x.val ∈ range d → F (t, x) = x) := by
  have hb : ∀ t b, H (t, PunctureCoreRetraction.diskSphereInOutside d
      hd.isClosedEmbedding b) =
        PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding b := by
    intro t b
    exact (H.eq_fst t (mem_range_self b)).trans (hf₀ b)
  obtain ⟨E, hp, hc, ha⟩ := exists_proper_extension_family h d hd H.toContinuousMap hb
  let F₀ : C(Puncture d, Puncture d) :=
    ⟨fun x => E (0, x), E.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let F₁ : C(Puncture d, Puncture d) :=
    ⟨fun x => E (1, x), E.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let F : F₀.Homotopy F₁ :=
    { toContinuousMap := E, map_zero_left := fun _ => rfl, map_one_left := fun _ => rfl }
  refine ⟨F₀, F₁, F, hp, ?_, ?_, ha⟩
  · intro x
    exact (hc 0 x).trans (congrArg (coreInPuncture d) (H.apply_zero x))
  · intro x
    exact (hc 1 x).trans (congrArg (coreInPuncture d) (H.apply_one x))

end Poincare4D.ProperCoreExtension
