import ReferenceSmoothLoopApproximation
import FourDimensionalEmbeddedLoopSupplier
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold ContDiff

namespace Poincare4D.ContinuousLoopToEmbeddedLoop

private def targetRelation {X : Type*} (A V : Set X) : Set (X × X) :=
  (V ×ˢ V) ∪ (Aᶜ ×ˢ univ)

private theorem targetRelation_isOpen {X : Type*} [TopologicalSpace X]
    {A V : Set X} (hA : IsClosed A) (hV : IsOpen V) :
    IsOpen (targetRelation A V) :=
  (hV.prod hV).union (hA.isOpen_compl.prod isOpen_univ)

private theorem targetRelation_diag {X : Type*} {A V : Set X} (hAV : A ⊆ V) (x : X) :
    (x, x) ∈ targetRelation A V := by
  by_cases hx : x ∈ A
  · exact Or.inl ⟨hAV hx, hAV hx⟩
  · exact Or.inr ⟨hx, mem_univ _⟩

private theorem targetRelation_next {X : Type*} {A V : Set X} {x y : X}
    (hx : x ∈ A) (hxy : (x, y) ∈ targetRelation A V) : y ∈ V := by
  rcases hxy with hxy | hxy
  · exact hxy.2
  · exact False.elim (hxy.1 hx)

variable {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (I4 : ModelWithCorners ℝ (Fin 4 → ℝ) H)
  [IsManifold I4 ∞ M] [T2Space M] [I4.Boundaryless]

omit [T2Space M] in
/-- From an actual path alone, construct a continuous periodic loop traversing
the original path forward and backward. It meets the endpoints at 0 and 1/2. -/
theorem exists_continuous_periodic_loop {D : Set M} {p q : M} (hjoin : JoinedIn D p q) :
    ∃ f : ℝ → M, Continuous f ∧ Periodic f 1 ∧ f 0 = p ∧
      f (1 / 2 : ℝ) = q ∧ ∀ t, f t ∈ D := by
  obtain ⟨α, hα⟩ := hjoin
  let w : ℝ → unitInterval := fun t =>
    ⟨(1 - Real.cos (2 * Real.pi * t)) / 2, by
      constructor
      · linarith [Real.cos_le_one (2 * Real.pi * t)]
      · linarith [Real.neg_one_le_cos (2 * Real.pi * t)]⟩
  have hw : Continuous w := by
    apply Continuous.subtype_mk
    fun_prop
  have hwper : Periodic w 1 := by
    intro t
    apply Subtype.ext
    change (1 - Real.cos (2 * Real.pi * (t + 1))) / 2 =
      (1 - Real.cos (2 * Real.pi * t)) / 2
    rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  have hw0 : w 0 = 0 := by apply Subtype.ext; simp [w]
  have hwhalf : w (1 / 2 : ℝ) = 1 := by
    apply Subtype.ext
    change (1 - Real.cos (2 * Real.pi * (1 / 2))) / 2 = 1
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
    norm_num
  refine ⟨fun t => α (w t), α.continuous.comp hw, ?_, ?_, ?_, fun t => hα (w t)⟩
  · intro t
    change α (w (t + 1)) = α (w t)
    rw [hwper t]
  · change α (w 0) = p
    rw [hw0, α.source]
  · change α (w (1 / 2)) = q
    rw [hwhalf, α.target]

/-- Free smooth approximation preserves an open target and prescribed open
endpoint neighborhoods. Every input is continuous/path data, with no given
smooth or regular curve. -/
theorem exists_smooth_periodic_loop_in_open
    {f : ℝ → M} (hf : Continuous f) (hp : Periodic f 1)
    {D A B : Set M} (hD : IsOpen D) (hA : IsOpen A) (hB : IsOpen B)
    (hfD : ∀ t, f t ∈ D) (hfA : f 0 ∈ A) (hfB : f (1 / 2 : ℝ) ∈ B) :
    ∃ g : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I4 ∞ g ∧ Periodic g 1 ∧
      (∀ t, g t ∈ D) ∧ g 0 ∈ A ∧ g (1 / 2 : ℝ) ∈ B := by
  let O := (targetRelation (range f) D ∩ targetRelation {f 0} A) ∩
    targetRelation {f (1 / 2 : ℝ)} B
  have hrange : IsClosed (range f) := (hp.compact_of_continuous one_ne_zero hf).isClosed
  have hO : IsOpen O :=
    ((targetRelation_isOpen hrange hD).inter
      (targetRelation_isOpen isClosed_singleton hA)).inter
      (targetRelation_isOpen isClosed_singleton hB)
  have hd : ∀ x, (x, x) ∈ O := by
    intro x
    exact ⟨⟨targetRelation_diag (A := range f) (V := D)
      (by rintro _ ⟨t, rfl⟩; exact hfD t) x,
      targetRelation_diag (singleton_subset_iff.mpr hfA) x⟩,
      targetRelation_diag (singleton_subset_iff.mpr hfB) x⟩
  obtain ⟨g, hg, hgp, _, hnear⟩ :=
    DifferentialGeometry.Topology.IndexOnePartner.exists_smooth_loop_approx
      (I := I4) hf hp (U := ∅) (P := ∅) isOpen_empty (by simp)
      (contMDiffOn_empty) isClosed_empty (by simp) (empty_subset _) hO hd
  exact ⟨g, hg, hgp, fun t => targetRelation_next (A := range f) (V := D) ⟨t, rfl⟩ (hnear t).1.1,
    targetRelation_next (mem_singleton _) (hnear 0).1.2,
    targetRelation_next (mem_singleton _) (hnear (1 / 2)).2⟩

/-- The actual n=5 regular-level engine now makes that smooth loop immersed
and injective modulo integers, retaining the open target and endpoint
neighborhoods. The already-proved engine is consumed unchanged. -/
theorem exists_embedded_periodic_loop_in_open
    {f : ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ) I4 ∞ f) (hp : Periodic f 1)
    {D A B : Set M} (hD : IsOpen D) (hA : IsOpen A) (hB : IsOpen B)
    (hfD : ∀ t, f t ∈ D) (hfA : f 0 ∈ A) (hfB : f (1 / 2 : ℝ) ∈ B) :
    ∃ g : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I4 ∞ g ∧ Periodic g 1 ∧
      (∀ t, g t ∈ D) ∧ g 0 ∈ A ∧ g (1 / 2 : ℝ) ∈ B ∧
      (∀ t, mfderiv 𝓘(ℝ, ℝ) I4 g t (1 : ℝ) ≠ 0) ∧
      (∀ t s, g t = g s → ∃ k : ℤ, s = t + k) := by
  let O := (targetRelation (range f) D ∩ targetRelation {f 0} A) ∩
    targetRelation {f (1 / 2 : ℝ)} B
  have hrange : IsClosed (range f) :=
    (hp.compact_of_continuous one_ne_zero hf.continuous).isClosed
  have hO : IsOpen O :=
    ((targetRelation_isOpen hrange hD).inter
      (targetRelation_isOpen isClosed_singleton hA)).inter
      (targetRelation_isOpen isClosed_singleton hB)
  have hd : ∀ x, (x, x) ∈ O := by
    intro x
    exact ⟨⟨targetRelation_diag (A := range f) (V := D)
      (by rintro _ ⟨t, rfl⟩; exact hfD t) x,
      targetRelation_diag (singleton_subset_iff.mpr hfA) x⟩,
      targetRelation_diag (singleton_subset_iff.mpr hfB) x⟩
  obtain ⟨g, hg, hgp, _, hnear, himm, hinj⟩ :=
    FourDimensionalEmbeddedLoopSupplier.exists_relative_embedded_periodic_loop I4 hf hp
      (U := ∅) (P := ∅) isOpen_empty (by simp) isClosed_empty (by simp)
      (empty_subset _) (by simp) (by simp) hO hd
  exact ⟨g, hg, hgp, fun t => targetRelation_next (A := range f) (V := D) ⟨t, rfl⟩ (hnear t).1.1,
    targetRelation_next (mem_singleton _) (hnear 0).1.2,
    targetRelation_next (mem_singleton _) (hnear (1 / 2)).2, himm, hinj⟩

/-- A real path in D supplies the smooth embedded periodic loop with the two
endpoint samples in any prescribed open endpoint neighborhoods. -/
theorem exists_embedded_periodic_loop_near_path
    {D A B : Set M} {p q : M} (hD : IsOpen D) (hjoin : JoinedIn D p q)
    (hA : IsOpen A) (hB : IsOpen B) (hpA : p ∈ A) (hqB : q ∈ B) :
    ∃ g : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I4 ∞ g ∧ Periodic g 1 ∧
      (∀ t, g t ∈ D) ∧ g 0 ∈ A ∧ g (1 / 2 : ℝ) ∈ B ∧
      (∀ t, mfderiv 𝓘(ℝ, ℝ) I4 g t (1 : ℝ) ≠ 0) ∧
      (∀ t s, g t = g s → ∃ k : ℤ, s = t + k) := by
  obtain ⟨f, hf, hfp, hf0, hfhalf, hfD⟩ := exists_continuous_periodic_loop hjoin
  obtain ⟨g, hg, hgp, hgD, hgA, hgB⟩ := exists_smooth_periodic_loop_in_open I4
    hf hfp hD hA hB hfD (hf0.symm ▸ hpA) (hfhalf.symm ▸ hqB)
  exact exists_embedded_periodic_loop_in_open I4 hg hgp hD hA hB hgD hgA hgB

end Poincare4D.ContinuousLoopToEmbeddedLoop
