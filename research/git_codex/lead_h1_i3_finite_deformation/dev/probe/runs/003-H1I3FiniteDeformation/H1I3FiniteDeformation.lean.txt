import H1HandleTargetR2

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

/-- Restrict a relative deformation to a path whose endpoints lie in the fixed set. -/
private theorem path_homotopy_of_relative_deformation
    {X : Type*} [TopologicalSpace X] {S : Set X} {f : C(X, X)} {p q : X}
    (D : (ContinuousMap.id X).HomotopyRel f S) (γ : Path p q)
    (hp : p ∈ S) (hq : q ∈ S) (hf : ∀ x, f x ∈ S) :
    ∃ δ : Path p q, ∃ Δ : γ.Homotopy δ,
      (∀ t, δ t ∈ S) ∧ (∀ z, Δ z = D (z.1, γ z.2)) := by
  let δ : Path p q := {
    toFun := fun t => D (1, γ t)
    continuous_toFun := D.continuous.comp (continuous_const.prodMk γ.continuous)
    source' := by
      rw [γ.source]
      exact D.eq_fst 1 hp
    target' := by
      rw [γ.target]
      exact D.eq_fst 1 hq }
  let Δ : γ.Homotopy δ := {
    toFun := fun z => D (z.1, γ z.2)
    continuous_toFun := D.continuous.comp
      (continuous_fst.prodMk (γ.continuous.comp continuous_snd))
    map_zero_left := fun t => D.apply_zero (γ t)
    map_one_left := fun _ => rfl
    prop' := by
      intro u t ht
      change D (u, γ t) = γ t
      have hmem : γ t ∈ S := by
        rcases (show t = 0 ∨ t = 1 from ht) with rfl | rfl
        · simpa only [γ.source] using hp
        · simpa only [γ.target] using hq
      exact D.eq_fst u hmem }
  refine ⟨δ, Δ, ?_, fun _ => rfl⟩
  intro t
  change D (1, γ t) ∈ S
  rw [D.apply_one]
  exact hf (γ t)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- The original side deformations of finitely many paths lie in one open level band.
This supplies the controlled continuous squares for Freedman 1982, §10, p. 441. -/
theorem finite_original_side_homotopies_in_band
    (R : OriginalRealization U) (m h : ℕ) {ι : Type*} [Finite ι]
    (s : ι → Side) (p q : ι → W U) (γ : ∀ i, Path (p i) (q i))
    (hp : ∀ i, p i ∈ sideSet U (s i)) (hq : ∀ i, q i ∈ sideSet U (s i))
    (hγ : ∀ i t, R.inputs.level (m + 1) < R.function (γ i t)) :
    ∃ b : ℕ, h ≤ b ∧
      ∃ δ : ∀ i, Path (p i) (q i), ∃ Δ : ∀ i, (γ i).Homotopy (δ i),
        (∀ i t, δ i t ∈ sideSet U (s i)) ∧
        (∀ i z, Δ i z ∈ H1.band R m b) ∧
        (∀ i z, Δ i z = match s i with
          | .bottom => R.bottom_deformation (z.1, γ i z.2)
          | .top => R.top_deformation (z.1, γ i z.2)) := by
  classical
  have hfamily (i : ι) :
      ∃ δ : Path (p i) (q i), ∃ Δ : (γ i).Homotopy δ,
        (∀ t, δ t ∈ sideSet U (s i)) ∧
        (∀ z, Δ z = match s i with
          | .bottom => R.bottom_deformation (z.1, γ i z.2)
          | .top => R.top_deformation (z.1, γ i z.2)) := by
    have hp_i := hp i
    have hq_i := hq i
    generalize s i = side at hp_i hq_i ⊢
    cases side
    · exact path_homotopy_of_relative_deformation R.bottom_deformation (γ i) hp_i hq_i
        (fun x => ⟨R.bottom_retraction x, rfl⟩)
    · exact path_homotopy_of_relative_deformation R.top_deformation (γ i) hp_i hq_i
        (fun x => ⟨R.top_retraction x, rfl⟩)
  choose δ Δ hδ hΔ using hfamily
  have hcompact : IsCompact (⋃ i, range (Δ i)) :=
    isCompact_iUnion (fun i => isCompact_range (Δ i).continuous)
  obtain ⟨k, hk⟩ := R.exhaustion.exists_superset_of_isCompact hcompact
  refine ⟨max h (k + 1), le_max_left _ _, δ, Δ, hδ, ?_, hΔ⟩
  intro i z
  have hsource : γ i z.2 ∉ R.exhaustion (m + 1) := by
    rw [R.exhaustion_eq]
    exact not_le.mpr (hγ i z.2)
  have hout : Δ i z ∉ R.exhaustion m := by
    rw [hΔ i z]
    cases s i with
    | bottom => exact (R.control m).1 z.1 _ hsource
    | top => exact (R.control m).2.1 z.1 _ hsource
  rw [R.exhaustion_eq] at hout
  have hin := hk (mem_iUnion.mpr ⟨i, ⟨z, rfl⟩⟩)
  rw [R.exhaustion_eq] at hin
  have hle : R.function (Δ i z) ≤ R.inputs.level k := hin
  have hkb : k < max h (k + 1) :=
    (Nat.lt_succ_self k).trans_le (le_max_right _ _)
  exact ⟨not_le.mp hout, hle.trans_lt (level_strictMono R hkb)⟩

end Poincare4D.H1.Handle
