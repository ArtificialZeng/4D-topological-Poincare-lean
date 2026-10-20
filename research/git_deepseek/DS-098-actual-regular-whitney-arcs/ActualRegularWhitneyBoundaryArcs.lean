import ActualWhitneyBoundaryConsumer
import RegularSphereArcs

/-!
# Actual regular smooth Whitney-boundary source arcs

This strengthens the actual original DS-094 geometric assembly.  For one
actual common small normal value `a` and every original embedded sphere map
`f i`, it keeps DS-094's finite actual parameter-meeting set and point
intersection, and for any two distinct actual meetings `p q` it produces the
two source curves on the actual `CellBoundary 3`.

Unlike DS-094's `Path` output, the two curves are globally defined on `ℝ`,
globally `C^∞` after the actual subtype inclusion into `EuclideanSpace ℝ (Fin 3)`,
have everywhere nonzero derivative, are injective, avoid the literal finite
projections of the actual meeting set outside the two selected endpoints, and
satisfy the same endpoint-only crossing law on `unitInterval`.

The curves are the two outputs of the already compiled Codex regular sphere
arc producer applied to DS-094's literal finite forbidden sets.  The proof
adapts DS-094's endpoint-only crossing argument: injectivity of the globally
defined curves upgrades the real-parameter equality to equality in
`unitInterval` by subtype extensionality.

This is a source-arc result only.  It proves no corner rounding, smooth loop,
nullhomotopy, locally flat or framed Whitney disk, Whitney move, orientation
sign, cancellation, DET, or Poincare conclusion.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularWhitneyBoundaryArcs
open Poincare4D.NormalTubeParallelTransversality
open Poincare4D.TransverseSphereIntersections
open Poincare4D.OriginalSmoothSphereTubes
open Poincare4D.RegularSphereArcsTakeover
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts

attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]

/-- Actual regular smooth two-sphere Whitney-boundary source arcs for a finite
original sphere family in one old normal tube.

The normal value `a` and both finiteness statements are produced internally by
the actual DS-092 finite parallel transversality producer from the original
data; they are not inputs.  The forbidden sets are the literal first and second
source projections of the actual finite parameter-meeting set with the selected
meeting's two coordinates removed.  The Codex regular sphere producer supplies
the two globally smooth, regular, injective curves; the crossing law is proved
from those curves and the actual closed embeddings of the original maps. -/
theorem exists_actual_regular_parallel_whitney_boundary_arcs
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
        ∃ Γ Δ : ℝ → CellBoundary 3,
          Γ 0 = p.1 ∧ Γ 1 = q.1 ∧ Δ 0 = p.2 ∧ Δ 1 = q.2 ∧
          Function.Injective Γ ∧ Function.Injective Δ ∧
          ContDiff ℝ ∞ (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) ∧
          ContDiff ℝ ∞ (fun t => (Δ t : EuclideanSpace ℝ (Fin 3))) ∧
          (∀ t : ℝ, deriv (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) t ≠ 0) ∧
          (∀ t : ℝ, deriv (fun t => (Δ t : EuclideanSpace ℝ (Fin 3))) t ≠ 0) ∧
          (∀ s t : unitInterval,
            normalSlice O T a (Γ (s : ℝ)) = f i (Δ (t : ℝ)) ↔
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
  -- The two literal forbidden sets, each avoiding its own selected endpoints.
  obtain ⟨Γ, hΓ0, hΓ1, hΓinj, hΓsmooth, hΓreg, hΓavoid⟩ :=
    exists_regular_smooth_sphere_arc_avoiding_finset Fγ p.1 q.1 hp1 hpFγ hqFγ
  obtain ⟨Δ, hΔ0, hΔ1, hΔinj, hΔsmooth, hΔreg, hΔavoid⟩ :=
    exists_regular_smooth_sphere_arc_avoiding_finset Fδ p.2 q.2 hp2 hpFδ hqFδ
  refine ⟨Γ, Δ, hΓ0, hΓ1, hΔ0, hΔ1, hΓinj, hΔinj, hΓsmooth,
    hΔsmooth, hΓreg, hΔreg, ?_⟩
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
    have hpairS : (Γ (s : ℝ), Δ (t : ℝ)) ∈ S := hst
    have hpairSfin : (Γ (s : ℝ), Δ (t : ℝ)) ∈ Sfin :=
      (Set.Finite.mem_toFinset hS).mpr hpairS
    have hγA : Γ (s : ℝ) ∈ A :=
      Finset.mem_image.mpr ⟨(Γ (s : ℝ), Δ (t : ℝ)), hpairSfin, rfl⟩
    have hδB : Δ (t : ℝ) ∈ B :=
      Finset.mem_image.mpr ⟨(Γ (s : ℝ), Δ (t : ℝ)), hpairSfin, rfl⟩
    have hγnot : Γ (s : ℝ) ∉ Fγ := hΓavoid (s : ℝ) s.property
    have hδnot : Δ (t : ℝ) ∉ Fδ := hΔavoid (t : ℝ) t.property
    have hγpq : Γ (s : ℝ) = p.1 ∨ Γ (s : ℝ) = q.1 := hAkey hγA hγnot
    have hδpq : Δ (t : ℝ) = p.2 ∨ Δ (t : ℝ) = q.2 := hBkey hδB hδnot
    -- Injectivity of the globally defined curves upgrades the real-parameter
    -- endpoint equality to equality of the unit-interval parameters.
    have hs : s = 0 ∨ s = 1 := by
      rcases hγpq with h | h
      · left
        apply Subtype.ext
        have hreal : (s : ℝ) = 0 := hΓinj (by rw [h, hΓ0])
        simpa using hreal
      · right
        apply Subtype.ext
        have hreal : (s : ℝ) = 1 := hΓinj (by rw [h, hΓ1])
        simpa using hreal
    have ht : t = 0 ∨ t = 1 := by
      rcases hδpq with h | h
      · left
        apply Subtype.ext
        have hreal : (t : ℝ) = 0 := hΔinj (by rw [h, hΔ0])
        simpa using hreal
      · right
        apply Subtype.ext
        have hreal : (t : ℝ) = 1 := hΔinj (by rw [h, hΔ1])
        simpa using hreal
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · exact Or.inl ⟨hs, ht⟩
    · exfalso
      -- A first-coordinate endpoint can only be paired with its own second
      -- coordinate, because the original sphere map is injective.
      have hEq : normalSlice O T a p.1 = f i q.2 := by
        simpa [hs, ht, hΓ0, hΔ1] using hst
      have hfEq : f i p.2 = f i q.2 := by
        rw [← hp, hEq]
      exact hp2 ((hEmb i).isEmbedding.injective hfEq)
    · exfalso
      -- The other cross pair is excluded by injectivity of the actual slice.
      have hEq : normalSlice O T a q.1 = f i p.2 := by
        simpa [hs, ht, hΓ1, hΔ0] using hst
      have hsEq : normalSlice O T a q.1 = normalSlice O T a p.1 :=
        hEq.trans hp.symm
      exact hp1 ((normalSlice_closedEmbedding O T a).isEmbedding.injective hsEq).symm
    · exact Or.inr ⟨hs, ht⟩
  · intro h
    rcases h with h | h
    · rcases h with ⟨hs, ht⟩
      have hEq : normalSlice O T a (Γ (s : ℝ)) = f i (Δ (t : ℝ)) := by
        simpa [hs, ht, hΓ0, hΔ0] using hp
      exact hEq
    · rcases h with ⟨hs, ht⟩
      have hEq : normalSlice O T a (Γ (s : ℝ)) = f i (Δ (t : ℝ)) := by
        simpa [hs, ht, hΓ1, hΔ1] using hq
      exact hEq

end Poincare4D.ActualRegularWhitneyBoundaryArcs
