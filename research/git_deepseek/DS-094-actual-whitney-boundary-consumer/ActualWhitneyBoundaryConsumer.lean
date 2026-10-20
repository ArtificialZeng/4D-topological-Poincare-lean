import FiniteTransverseParallelSlices
import WhitneyBoundaryArcs

/-!
# Actual parallel Whitney-boundary arcs from DS-092 finite intersections

This is the DS-094 consumer of the author-compiled DS-093 embedded
finite-avoidance path theorem and the DS-092 finite parallel transversality
producer.  For one actual common small normal value `a`, every original
embedded sphere map `f i`, and any two distinct actual parameter meetings
`p q`, it produces injective paths on the two actual `CellBoundary 3` sources
whose ambient images meet exactly in the two corresponding endpoint pairs.

The theorem takes only the original manifold/family data.  It does not take a
normal value, a finite intersection list, desired paths, or a Whitney-boundary
certificate.  It proves no sign pairing, Whitney disk, framing extension, local
flatness, Whitney move, handle cancellation, or Poincare conclusion.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.WhitneyBoundaryArcs
open Poincare4D.NormalTubeParallelTransversality
open Poincare4D.TransverseSphereIntersections
open Poincare4D.OriginalSmoothSphereTubes
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts

attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]

/-- Actual two-sphere Whitney-boundary arcs for a finite original sphere
family in one old normal tube.

The normal value `a` and both finiteness statements are produced by DS-092
from the original data; they are not inputs.  The paths are produced by DS-093
on the untouched `CellBoundary 3` sources, with the finite forbidden sets
identified from the actual parameter-meeting set of DS-092.  The two
source-coordinate inequalities for distinct meetings are derived from the
actual closed embeddings of the original maps and of the parallel slice. -/
theorem exists_actual_parallel_whitney_boundary_arcs
    {r : ℝ} (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ O)
    {iota : Type} [Fintype iota]
    (f : iota → CellBoundary 3 → X)
    (hf : ∀ i, ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (f i))
    [T2Space X]
    (hEmb : ∀ i, IsClosedEmbedding (f i))
    (hr : 0 < r) (Cf : ∀ i, ContinuousNormalFrame (f i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : NormalBall r, ‖a.val‖ < ε ∧
      (∀ i u v (h : normalSlice O T a u = f i v),
        MeetTransverseAt (normalSlice O T a) (f i) u v h) ∧
      (∀ i, {q : CellBoundary 3 × CellBoundary 3 |
        normalSlice O T a q.1 = f i q.2}.Finite) ∧
      (∀ i, (range (normalSlice O T a) ∩ range (f i)).Finite) ∧
      (∀ i (p q : CellBoundary 3 × CellBoundary 3),
        normalSlice O T a p.1 = f i p.2 →
        normalSlice O T a q.1 = f i q.2 →
        p ≠ q →
        ∃ γ : Path p.1 q.1, Function.Injective γ ∧
          ∃ δ : Path p.2 q.2, Function.Injective δ ∧
            (∀ s t, normalSlice O T a (γ s) = f i (δ t) ↔
              ((s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)))) := by
  classical
  obtain ⟨a, ha, htrans, hfinParam, hfinPoint⟩ :=
    exists_small_common_finite_transverse_parallel_slice
      (r := r) (ε := ε) O T f hf hr Cf hε
  refine ⟨a, ha, htrans, hfinParam, hfinPoint, ?_⟩
  intro i p q hp hq hpq
  -- Both coordinates of two distinct actual meetings are distinct.  The first
  -- uses the closed embedding of the original map, the second the closed
  -- embedding of the parallel slice.
  have hp1 : p.1 ≠ q.1 := by
    intro h1
    apply hpq
    have hfEq : f i p.2 = f i q.2 := by
      calc f i p.2 = normalSlice O T a p.1 := hp.symm
        _ = normalSlice O T a q.1 := by rw [h1]
        _ = f i q.2 := hq
    have h2 : p.2 = q.2 := (hEmb i).isEmbedding.injective hfEq
    exact Prod.ext h1 h2
  have hp2 : p.2 ≠ q.2 := by
    intro h2
    apply hpq
    have hsEq : normalSlice O T a p.1 = normalSlice O T a q.1 := by
      calc normalSlice O T a p.1 = f i p.2 := hp
        _ = f i q.2 := by rw [h2]
        _ = normalSlice O T a q.1 := hq.symm
    have h1 : p.1 = q.1 :=
      (normalSlice_closedEmbedding O T a).isEmbedding.injective hsEq
    exact Prod.ext h1 h2
  -- The literal actual parameter-meeting set of DS-092, its first and second
  -- source projections, and the forbidden sets excluding the two endpoints.
  let S : Set (CellBoundary 3 × CellBoundary 3) :=
    {x | normalSlice O T a x.1 = f i x.2}
  have hS : S.Finite := hfinParam i
  let Sfin : Finset (CellBoundary 3 × CellBoundary 3) := hS.toFinset
  let A : Finset (CellBoundary 3) := Sfin.image (fun x => x.1)
  let B : Finset (CellBoundary 3) := Sfin.image (fun x => x.2)
  let Fγ : Finset (CellBoundary 3) := (A.erase p.1).erase q.1
  let Fδ : Finset (CellBoundary 3) := (B.erase p.2).erase q.2
  have hpA : p.1 ∈ A := by
    exact Finset.mem_image.mpr
      ⟨p, (Set.Finite.mem_toFinset hS).mpr hp, rfl⟩
  have hpB : p.2 ∈ B := by
    exact Finset.mem_image.mpr
      ⟨p, (Set.Finite.mem_toFinset hS).mpr hp, rfl⟩
  have hpFγ : p.1 ∉ Fγ := by simp [Fγ]
  have hqFγ : q.1 ∉ Fγ := by simp [Fγ]
  have hpFδ : p.2 ∉ Fδ := by simp [Fδ]
  have hqFδ : q.2 ∉ Fδ := by simp [Fδ]
  obtain ⟨γ, hγinj, hγavoid⟩ :=
    exists_injective_path_avoiding_finset Fγ p.1 q.1 hp1 hpFγ hqFγ
  obtain ⟨δ, hδinj, hδavoid⟩ :=
    exists_injective_path_avoiding_finset Fδ p.2 q.2 hp2 hpFδ hqFδ
  refine ⟨γ, hγinj, δ, hδinj, ?_⟩
  -- A point of `A` outside the forbidden set is one of the two selected
  -- first coordinates; analogously for `B` and the second coordinates.
  have hAkey : ∀ {u : CellBoundary 3}, u ∈ A → u ∉ Fγ →
      u = p.1 ∨ u = q.1 := by
    intro u hu hnot
    by_contra hcon
    have hne : u ≠ p.1 ∧ u ≠ q.1 := not_or.mp hcon
    exact hnot (Finset.mem_erase.mpr
      ⟨hne.2, Finset.mem_erase.mpr ⟨hne.1, hu⟩⟩)
  have hBkey : ∀ {v : CellBoundary 3}, v ∈ B → v ∉ Fδ →
      v = p.2 ∨ v = q.2 := by
    intro v hv hnot
    by_contra hcon
    have hne : v ≠ p.2 ∧ v ≠ q.2 := not_or.mp hcon
    exact hnot (Finset.mem_erase.mpr
      ⟨hne.2, Finset.mem_erase.mpr ⟨hne.1, hv⟩⟩)
  intro s t
  constructor
  · intro hst
    have hpairS : (γ s, δ t) ∈ S := hst
    have hpairSfin : (γ s, δ t) ∈ Sfin :=
      (Set.Finite.mem_toFinset hS).mpr hpairS
    have hγA : γ s ∈ A :=
      Finset.mem_image.mpr ⟨(γ s, δ t), hpairSfin, rfl⟩
    have hδB : δ t ∈ B :=
      Finset.mem_image.mpr ⟨(γ s, δ t), hpairSfin, rfl⟩
    have hγnot : γ s ∉ Fγ := by simpa using hγavoid s
    have hδnot : δ t ∉ Fδ := by simpa using hδavoid t
    have hγpq : γ s = p.1 ∨ γ s = q.1 := hAkey hγA hγnot
    have hδpq : δ t = p.2 ∨ δ t = q.2 := hBkey hδB hδnot
    have hs : s = 0 ∨ s = 1 := by
      rcases hγpq with h | h
      · left
        apply hγinj
        rw [h, γ.source]
      · right
        apply hγinj
        rw [h, γ.target]
    have ht : t = 0 ∨ t = 1 := by
      rcases hδpq with h | h
      · left
        apply hδinj
        rw [h, δ.source]
      · right
        apply hδinj
        rw [h, δ.target]
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · exact Or.inl ⟨hs, ht⟩
    · exfalso
      -- A first-coordinate endpoint can only be paired with its own second
      -- coordinate, because the original sphere map is injective.
      have hEq : normalSlice O T a p.1 = f i q.2 := by
        simpa [hs, ht, γ.source, δ.target] using hst
      have hfEq : f i p.2 = f i q.2 := by
        rw [← hp, hEq]
      exact hp2 ((hEmb i).isEmbedding.injective hfEq)
    · exfalso
      -- The other cross pair is excluded by injectivity of the actual slice.
      have hEq : normalSlice O T a q.1 = f i p.2 := by
        simpa [hs, ht, γ.target, δ.source] using hst
      have hsEq : normalSlice O T a q.1 = normalSlice O T a p.1 :=
        hEq.trans hp.symm
      exact hp1 ((normalSlice_closedEmbedding O T a).isEmbedding.injective hsEq).symm
    · exact Or.inr ⟨hs, ht⟩
  · intro h
    rcases h with h | h
    · rcases h with ⟨hs, ht⟩
      have hEq : normalSlice O T a (γ s) = f i (δ t) := by
        rw [hs, ht, γ.source, δ.source, hp]
      exact hEq
    · rcases h with ⟨hs, ht⟩
      have hEq : normalSlice O T a (γ s) = f i (δ t) := by
        rw [hs, ht, γ.target, δ.target, hq]
      exact hEq

end Poincare4D.WhitneyBoundaryArcs
