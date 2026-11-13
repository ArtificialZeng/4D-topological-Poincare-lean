import PlacementGeometry
import ReembeddingCoreConsistency
import Poincare4D.FiniteKinkRetraction

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.BlockSpineConstruction
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius)
open PlacementContract

abbrev ZeroBase := FiniteKinkPorts.Base 0
abbrev NormalDisk := closedBall (0 : Plane) normalRadius

 theorem zero_base (z : Plane) : z ∈ FiniteKinkPorts.outsideBase 0 ↔ ‖z‖ ≤ 4 := by
  simp [FiniteKinkPorts.outsideBase, FiniteKinkPorts.Label,
    FiniteKinkPorts.outerRadius]

 theorem outside_surjective_zero (s : Fin 0 → Bool) :
    Function.Surjective (FiniteKinkPlumbing.outsideInclusion s) := by
  intro x
  induction x using Quot.ind with
  | mk x =>
    cases x with
    | inl x => exact Fin.elim0 x.1
    | inr x => exact ⟨x, rfl⟩

 def outsideHomeomorphZero (s : Fin 0 → Bool) :
    FiniteKinkPorts.Outside 0 ≃ₜ Block s :=
  (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).toHomeomorphOfSurjective
    (outside_surjective_zero s)

 theorem negative_outside_zero (s : Fin 0 → Bool) (p : FiniteKinkPorts.Outside 0) :
    FiniteKinkPlumbing.outsideInclusion s p ∈ negativeFace s ↔ ‖(p.1 : Plane)‖ = FiniteKinkPorts.outerRadius 0 := by
  change _ ∈ range (FiniteCorrectedOuterMark.correctedMark s) ↔ _
  rw [FiniteCorrectedOuterMark.range_correctedMark]
  constructor
  · rintro ⟨a, ha⟩
    have h := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).injective ha
    have hb := congrArg (fun q : FiniteKinkPorts.Outside 0 => (q.1 : Plane)) h
    change (a.1 : Plane) = (p.1 : Plane) at hb
    rw [← hb]
    exact mem_sphere_zero_iff_norm.mp a.1.2
  · intro hp
    exact ⟨(⟨(p.1 : Plane), mem_sphere_zero_iff_norm.mpr hp⟩, p.2), rfl⟩

 def normalRimZero (s : Fin 0 → Bool) : Set (Block s) :=
  FiniteKinkPlumbing.outsideInclusion s '' {p | ‖(p.2 : Plane)‖ = normalRadius}

 theorem normalRimZero_closed (s : Fin 0 → Bool) : IsClosed (normalRimZero s) :=
  (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).isClosedMap _
    (isClosed_eq (continuous_subtype_val.comp continuous_snd).norm continuous_const)

 theorem boundary_diff_subset_rim_zero (s : Fin 0 → Bool) :
    FiniteKinkBoundary.boundarySet s \ negativeFace s ⊆ normalRimZero s := by
  intro x hx
  obtain ⟨p, rfl⟩ := outside_surjective_zero s x
  have hb := (FiniteKinkBoundary.outsideInclusion_mem_iff s p).mp hx.1
  rcases (FiniteKinkBoundary.outsideBoundary_iff p).mp hb with hb | hn
  · exact (hx.2 ((negative_outside_zero s p).mpr hb)).elim
  · exact ⟨p, hn, rfl⟩

 theorem rim_subset_positive_zero (s : Fin 0 → Bool) :
    normalRimZero s ⊆ positiveFace s := by
  rintro _ ⟨p, hp, rfl⟩
  let f : I → Block s := fun t => FiniteKinkPlumbing.outsideInclusion s
    (⟨(t : ℝ) • (p.1 : Plane), (zero_base _).mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans ((zero_base _).mp p.1.2))⟩, p.2)
  have hf : Continuous f := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).continuous.comp
    (((continuous_subtype_val.smul continuous_const).subtype_mk _).prodMk continuous_const)
  have ht : (1 : I) ∈ closure (Iio (1 : I)) := by
    rw [closure_Iio' (show (Iio (1 : I)).Nonempty from ⟨0, by norm_num⟩)]
    exact (show (1 : I) ≤ 1 from le_rfl)
  have hm : f 1 ∈ closure (f '' Iio (1 : I)) :=
    (image_closure_subset_closure_image hf) ⟨1, ht, rfl⟩
  have hsub : f '' Iio (1 : I) ⊆ FiniteKinkBoundary.boundarySet s \ negativeFace s := by
    rintro _ ⟨t, ht, rfl⟩
    constructor
    · apply (FiniteKinkBoundary.outsideInclusion_mem_iff s _).mpr
      exact (FiniteKinkBoundary.outsideBoundary_iff _).mpr (Or.inr hp)
    · rw [negative_outside_zero]
      have htn : (t : ℝ) < 1 := ht
      have hnorm : ‖(t : ℝ) • (p.1 : Plane)‖ < 4 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
        have hb := (zero_base _).mp p.1.2
        nlinarith [norm_nonneg (p.1 : Plane), t.2.1]
      simpa [FiniteKinkPorts.outerRadius] using ne_of_lt hnorm
  have hend : f 1 = FiniteKinkPlumbing.outsideInclusion s p := by
    apply congrArg (FiniteKinkPlumbing.outsideInclusion s)
    apply Prod.ext
    · exact Subtype.ext (one_smul ℝ _)
    · rfl
  rw [← hend]
  exact closure_mono hsub hm

 theorem positive_eq_rim_zero (s : Fin 0 → Bool) : positiveFace s = normalRimZero s :=
  subset_antisymm (closure_minimal (boundary_diff_subset_rim_zero s) (normalRimZero_closed s))
    (rim_subset_positive_zero s)

 theorem positive_outside_zero (s : Fin 0 → Bool) (p : FiniteKinkPorts.Outside 0) :
    FiniteKinkPlumbing.outsideInclusion s p ∈ positiveFace s ↔ ‖(p.2 : Plane)‖ = normalRadius := by
  rw [positive_eq_rim_zero]
  exact (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).injective.mem_set_image

 theorem corner_eq_zero (s : Fin 0 → Bool) :
    positiveFace s ∩ negativeFace s =
      FiniteCorrectedOuterMark.correctedMark s '' FiniteCorrectedOuterMark.torusBoundary 0 := by
  rw [FiniteCorrectedOuterMark.correctedMark_boundary_image]
  ext x
  obtain ⟨p, rfl⟩ := outside_surjective_zero s x
  rw [mem_inter_iff, positive_outside_zero, negative_outside_zero]
  constructor
  · rintro ⟨hn, hb⟩
    exact ⟨(⟨(p.1 : Plane), mem_sphere_zero_iff_norm.mpr hb⟩, p.2), hn, rfl⟩
  · rintro ⟨a, ha, he⟩
    have h := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).injective he
    cases h
    exact ⟨ha, mem_sphere_zero_iff_norm.mp a.1.2⟩

end Poincare4D.BlockSpineConstruction
