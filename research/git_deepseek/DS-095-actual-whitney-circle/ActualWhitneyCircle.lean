import ActualWhitneyBoundaryConsumer
import DifferentialGeometry.Topology.LoopSpace.InjectiveLoop

/-!
# Actual embedded Whitney-boundary circles from two endpoint-only arcs

This file proves the generic two-arc embedded-circle lemma stated in the
DS-095 brief and then applies it to the actual DS-094 data.  The circle is the
existing quotient circle `loopCircle`; its loop map is produced by the already
compiled `pathToCircle` API, and its injectivity is the already proved
`pathToCircle_trans_injective`.  No quotient-circle infrastructure is rebuilt
and no injectivity case split is repeated here.

The actual consumer takes exactly the original DS-094 manifold/family data,
internally chooses the same small normal value, retains every actual
transversality and finiteness conclusion, and for each pair of distinct actual
meetings returns the DS-094 source arcs together with an embedded loop in the
same ambient `X` whose first and second halves are the two actual arcs.

This is a topological embedded boundary circle only.  It proves no opposite
sign pairing, smoothness, local flatness, nullhomotopy in a working space,
Whitney disk, framing extension, Whitney move, handle cancellation, or the
Poincare theorem.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
open DifferentialGeometry.Topology

namespace Poincare4D.WhitneyBoundaryCircle

/-- The first half of the quotient circle, parameterized by the original unit
interval parameter. -/
def firstHalf (s : unitInterval) : loopCircle :=
  ((s.val / 2 : ℝ) : loopCircle)

/-- The second half of the quotient circle, parameterized in the reverse
direction so that `secondHalf 0 = 1` and `secondHalf 1 = 1 / 2`. -/
def secondHalf (s : unitInterval) : loopCircle :=
  ((1 - s.val / 2 : ℝ) : loopCircle)

/-- Two injective arcs with common endpoints whose ambient images meet exactly
at those endpoints produce a closed embedded loop on the actual quotient
circle, with the prescribed two-half parameter laws and exact union range. -/
theorem exists_embedded_circle_of_two_arcs
    {X : Type} [TopologicalSpace X] [T2Space X] {x y : X}
    (γ δ : Path x y) (hγ : Function.Injective γ) (hδ : Function.Injective δ)
    (hcross : ∀ s t, γ s = δ t ↔
      (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) :
    ∃ e : C(loopCircle, X), IsClosedEmbedding e ∧
      (∀ s, e (firstHalf s) = γ s) ∧
      (∀ s, e (secondHalf s) = δ s) ∧
      Set.range e = Set.range γ ∪ Set.range δ := by
  classical
  -- The reversed second arc is injective.
  have hδsymm : Function.Injective δ.symm := by
    intro s t hst
    change δ (unitInterval.symm s) = δ (unitInterval.symm t) at hst
    exact unitInterval.symm_bijective.injective (hδ hst)
  -- The endpoint-only crossing law gives the range-intersection hypothesis of
  -- the already proved quotient injectivity theorem.
  have hrangeSub : Set.range γ ∩ Set.range δ.symm ⊆ ({x, y} : Set X) := by
    intro z hz
    rcases hz with ⟨hzγ, hzδ⟩
    rcases hzγ with ⟨s, rfl⟩
    rcases hzδ with ⟨t, ht⟩
    have hEq : γ s = δ (unitInterval.symm t) := by
      change γ s = δ.symm t
      exact ht.symm
    rcases (hcross s (unitInterval.symm t)).mp hEq with ⟨hs, _⟩ | ⟨hs, _⟩
    · simp [hs, γ.source]
    · simp [hs, γ.target]
  -- The existing quotient injectivity theorem, applied to `γ` and `δ.symm`.
  have hinj : Function.Injective (pathToCircle (γ.trans δ.symm)) :=
    pathToCircle_trans_injective hγ hδsymm hrangeSub
  let e : C(loopCircle, X) := pathToCircle (γ.trans δ.symm)
  have heinj : Function.Injective e := by
    change Function.Injective (pathToCircle (γ.trans δ.symm))
    exact hinj
  have heclosed : IsClosedEmbedding e :=
    IsClosedEmbedding.of_continuous_injective_isClosedMap e.continuous heinj
      e.continuous.isClosedMap
  -- Exact first-half parameter law.
  have hfirst : ∀ s, e (firstHalf s) = γ s := by
    intro s
    let t : unitInterval := ⟨s.val / 2, by
      constructor <;> nlinarith [s.property.1, s.property.2]⟩
    have ht : (t : ℝ) = s.val / 2 := rfl
    have hle : (t : ℝ) ≤ 1 / 2 := by
      rw [ht]
      linarith [s.property.2]
    change pathToCircle (γ.trans δ.symm) (firstHalf s) = γ s
    rw [show firstHalf s = (t.val : loopCircle) from rfl]
    rw [pathToCircle_coe, Path.trans_apply]
    rw [dif_pos hle]
    congr 1
    ext
    simp [t]
    ring
  -- Exact second-half parameter law.  At the common seam the first branch of
  -- `Path.trans` is used, and the equality is the common endpoint `y`.
  have hsecond : ∀ s, e (secondHalf s) = δ s := by
    intro s
    let u : unitInterval := ⟨1 - s.val / 2, by
      constructor <;> nlinarith [s.property.1, s.property.2]⟩
    have hu : (u : ℝ) = 1 - s.val / 2 := rfl
    by_cases hs1 : s.val = 1
    · have hsu : s = 1 := Subtype.ext hs1
      subst s
      have hu_half : (u : ℝ) = 1 / 2 := by
        rw [hu]
        norm_num
      change pathToCircle (γ.trans δ.symm) (secondHalf 1) = δ 1
      rw [show secondHalf 1 = (u.val : loopCircle) from rfl]
      rw [pathToCircle_coe, Path.trans_apply]
      rw [dif_pos (by rw [hu_half])]
      trans γ 1
      · congr 1
        ext
        change 2 * (u : ℝ) = (1 : ℝ)
        linarith [hu_half]
      · rw [γ.target, δ.target]
    · have hslt : s.val < 1 := lt_of_le_of_ne s.property.2 hs1
      have hgt : 1 / 2 < (u : ℝ) := by
        rw [hu]
        linarith
      have hnot : ¬ (u : ℝ) ≤ 1 / 2 := by linarith
      change pathToCircle (γ.trans δ.symm) (secondHalf s) = δ s
      rw [show secondHalf s = (u.val : loopCircle) from rfl]
      rw [pathToCircle_coe, Path.trans_apply]
      rw [dif_neg hnot]
      change δ (unitInterval.symm ⟨2 * (u : ℝ) - 1, by
        constructor <;> nlinarith [u.property.1, u.property.2]⟩) = δ s
      congr 1
      ext
      simp [unitInterval.symm, u]
      ring
  -- Exact union range, using the existing quotient-representative surjectivity
  -- and `Path.trans_range`.
  have hrange : Set.range e = Set.range γ ∪ Set.range δ := by
    ext z
    constructor
    · rintro ⟨θ, rfl⟩
      obtain ⟨t, rfl⟩ := unitInterval_to_loopCircle_surjective θ
      have hmem : (γ.trans δ.symm) t ∈ Set.range (γ.trans δ.symm) := ⟨t, rfl⟩
      rw [Path.trans_range, Path.symm_range] at hmem
      simpa [e, pathToCircle_coe] using hmem
    · intro hz
      rcases hz with hz | hz
      · obtain ⟨t, rfl⟩ := hz
        exact ⟨firstHalf t, hfirst t⟩
      · obtain ⟨t, rfl⟩ := hz
        exact ⟨secondHalf t, hsecond t⟩
  exact ⟨e, heclosed, hfirst, hsecond, hrange⟩

end Poincare4D.WhitneyBoundaryCircle

namespace Poincare4D.WhitneyBoundaryCircle

open Poincare4D.WhitneyBoundaryArcs
open Poincare4D.NormalTubeParallelTransversality
open Poincare4D.TransverseSphereIntersections
open Poincare4D.OriginalSmoothSphereTubes
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts

attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]

/-- Actual embedded Whitney-boundary circles for a finite original sphere
family in one old normal tube.

The theorem has exactly the original DS-094 inputs.  It invokes DS-094 to
choose the same small common normal value `a` and retains all actual
transversality and finiteness conclusions.  For every `i` and every pair of
distinct actual meetings `p q`, it returns DS-094's source arcs `γ δ` and an
embedded loop on the actual quotient circle whose two halves are the actual
ambient arcs `normalSlice O T a ∘ γ` and `f i ∘ δ`. -/
theorem exists_actual_parallel_whitney_boundary_circles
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
            ∃ e : C(loopCircle, X), IsClosedEmbedding e ∧
              (∀ s, e (firstHalf s) = normalSlice O T a (γ s)) ∧
              (∀ s, e (secondHalf s) = f i (δ s)) ∧
              Set.range e = Set.range (normalSlice O T a ∘ γ) ∪
                Set.range (f i ∘ δ)) := by
  classical
  obtain ⟨a, ha, htrans, hfinParam, hfinPoint, hpaths⟩ :=
    exists_actual_parallel_whitney_boundary_arcs
      (r := r) (ε := ε) O T f hf hEmb hr Cf hε
  refine ⟨a, ha, htrans, hfinParam, hfinPoint, ?_⟩
  intro i p q hp hq hpq
  obtain ⟨γ, hγinj, δ, hδinj, hcross⟩ := hpaths i p q hp hq hpq
  -- The actual ambient arcs share the two ambient endpoints, using the actual
  -- meeting equalities `hp` and `hq`.
  let γ' : Path (normalSlice O T a p.1) (normalSlice O T a q.1) :=
    γ.map (normalSlice_closedEmbedding O T a).continuous
  let δ' : Path (f i p.2) (f i q.2) :=
    δ.map (hEmb i).continuous
  let δ'' : Path (normalSlice O T a p.1) (normalSlice O T a q.1) :=
    δ'.cast hp hq
  have hγ'inj : Function.Injective γ' :=
    (normalSlice_closedEmbedding O T a).isEmbedding.injective.comp hγinj
  have hδ'inj : Function.Injective δ' :=
    (hEmb i).isEmbedding.injective.comp hδinj
  have hδ''inj : Function.Injective δ'' := by
    change Function.Injective δ'
    exact hδ'inj
  have hcross' : ∀ s t, γ' s = δ'' t ↔
      (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
    intro s t
    change normalSlice O T a (γ s) = f i (δ t) ↔
      (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)
    exact hcross s t
  obtain ⟨e, he, hfirst, hsecond, hrange⟩ :=
    exists_embedded_circle_of_two_arcs γ' δ'' hγ'inj hδ''inj hcross'
  refine ⟨γ, hγinj, δ, hδinj, e, he, ?_, ?_, ?_⟩
  · intro s
    change e (firstHalf s) = γ' s
    exact hfirst s
  · intro s
    change e (secondHalf s) = δ'' s
    exact hsecond s
  · rw [hrange]
    change Set.range γ' ∪ Set.range δ'' =
      Set.range (fun s => normalSlice O T a (γ s)) ∪
        Set.range (fun s => f i (δ s))
    rfl

end Poincare4D.WhitneyBoundaryCircle
