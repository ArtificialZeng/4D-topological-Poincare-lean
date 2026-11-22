import B2SOriginalMorseReversal

noncomputable section
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {Z : RelTriad U} {D : BoundaryData Z}

private theorem reflectedHeight_twice {X : Type} (f : X → ℝ) :
    reflectedHeight (reflectedHeight f) = f := by
  funext x
  change 1 - (1 - f x) = f x
  ring

/-- Return to the literal original collar. The second reflection already has the
correct carrier, chart and model equation. Its twice-reflected boundary data
have the original base, fixed set and reference field pointwise. -/
def unreversedMorseState (T : MorseState (reversedBoundaryData D)) : MorseState D :=
  let R := reversedMorseState T
  have hBase : (reversedBoundaryData (reversedBoundaryData D)).base = D.base :=
    reflectedHeight_twice D.base
  have hRef (x : W U) : (reversedBoundaryData (reversedBoundaryData D)).Vref x = D.Vref x :=
    neg_neg (D.Vref x)
  { f := R.f
    smooth := R.smooth
    fixed := hBase ▸ R.fixed
    range := R.range
    critical := R.critical
    nondegenerate := R.nondegenerate
    critical_interior := R.critical_interior
    support := by
      obtain ⟨K,hK,hf⟩ := R.support
      exact ⟨K,hK,hBase ▸ hf⟩
    V := R.V
    V_smooth := R.V_smooth
    V_fixed := fun x hx => (R.V_fixed x hx).trans (hRef x)
    negative := R.negative
    chart := R.chart
    model := R.model
    joint_support := by
      obtain ⟨K,hK,hf,hV⟩ := R.joint_support
      exact ⟨K,hK,hBase ▸ hf,fun x hx => (hV x hx).trans (hRef x)⟩ }

theorem crit_unreversedMorseState (T : MorseState (reversedBoundaryData D)) :
    Crit (unreversedMorseState T) = Crit T :=
  crit_reversedMorseState T

theorem index_unreversedMorseState (T : MorseState (reversedBoundaryData D))
    (x : W U) (hx : x ∈ Crit T) :
    Index (unreversedMorseState T) x = 5 - Index T x :=
  index_reversedMorseState T x hx

theorem unreversedMorseState_reversed_f (S : MorseState D) :
    (unreversedMorseState (reversedMorseState S)).f = S.f :=
  reflectedHeight_twice S.f

theorem unreversedMorseState_reversed_V (S : MorseState D) (x : W U) :
    (unreversedMorseState (reversedMorseState S)).V x = S.V x :=
  neg_neg (S.V x)

/-- This is the same compact witness on both sides, even for an arbitrary
output state of a pipeline on the reversed collar. -/
theorem changeWitness_unreversedMorseState_iff (S : MorseState D)
    (T : MorseState (reversedBoundaryData D)) (K : Set (W U)) :
    (InteriorSupport (reversedTriad Z) (reversedBoundaryData D) K ∧
      EqOn T.f (reversedMorseState S).f Kᶜ ∧
      ∀ x, x ∉ K → T.V x = (reversedMorseState S).V x) ↔
    (InteriorSupport Z D K ∧ EqOn (unreversedMorseState T).f S.f Kᶜ ∧
      ∀ x, x ∉ K → (unreversedMorseState T).V x = S.V x) := by
  change (InteriorSupport Z D K ∧ EqOn T.f (reflectedHeight S.f) Kᶜ ∧
    ∀ x, x ∉ K → T.V x = -S.V x) ↔
    (InteriorSupport Z D K ∧ EqOn (reflectedHeight T.f) S.f Kᶜ ∧
      ∀ x, x ∉ K → -T.V x = S.V x)
  have hh : EqOn T.f (reflectedHeight S.f) Kᶜ ↔ EqOn (reflectedHeight T.f) S.f Kᶜ := by
    have h := (eqOn_reflectedHeight_iff
      (f := T.f) (g := reflectedHeight S.f) (K := Kᶜ)).symm
    rwa [reflectedHeight_twice] at h
  simp only [hh, neg_eq_iff_eq_neg]

theorem changes_unreversedMorseState_iff (S : MorseState D)
    (T : MorseState (reversedBoundaryData D)) :
    Changes (reversedMorseState S) T ↔ Changes S (unreversedMorseState T) :=
  exists_congr (changeWitness_unreversedMorseState_iff S T)

theorem jointSupportWitness_unreversedMorseState_iff
    (T : MorseState (reversedBoundaryData D)) (K : Set (W U)) :
    (InteriorSupport (reversedTriad Z) (reversedBoundaryData D) K ∧
      EqOn T.f (reversedBoundaryData D).base Kᶜ ∧
      ∀ x, x ∉ K → T.V x = (reversedBoundaryData D).Vref x) ↔
    (InteriorSupport Z D K ∧ EqOn (unreversedMorseState T).f D.base Kᶜ ∧
      ∀ x, x ∉ K → (unreversedMorseState T).V x = D.Vref x) := by
  change (InteriorSupport Z D K ∧ EqOn T.f (reflectedHeight D.base) Kᶜ ∧
    ∀ x, x ∉ K → T.V x = -D.Vref x) ↔
    (InteriorSupport Z D K ∧ EqOn (reflectedHeight T.f) D.base Kᶜ ∧
      ∀ x, x ∉ K → -T.V x = D.Vref x)
  have hh : EqOn T.f (reflectedHeight D.base) Kᶜ ↔ EqOn (reflectedHeight T.f) D.base Kᶜ := by
    have h := (eqOn_reflectedHeight_iff
      (f := T.f) (g := reflectedHeight D.base) (K := Kᶜ)).symm
    rwa [reflectedHeight_twice] at h
  simp only [hh,neg_eq_iff_eq_neg]

private theorem reversedCoordinateIndex_twice {k : ℕ} (hk : k ≤ 5) (i : Fin 5) :
    reversedCoordinateIndex k (reversedCoordinateIndex (5-k) i) = i := by
  apply Fin.ext
  change ((i + ⟨(5-k) % 5, Nat.mod_lt _ (by decide)⟩) +
    ⟨k % 5, Nat.mod_lt _ (by decide)⟩).val = i.val
  rw [Fin.val_add, Fin.val_add]
  change ((i.val + (5-k) % 5) % 5 + k % 5) % 5 = i.val
  have hi := i.isLt
  omega

private theorem reversedCoordinates_twice {k : ℕ} (hk : k ≤ 5) (y : Fin 5 → ℝ) :
    reversedCoordinates k (reversedCoordinates (5-k) y) = y := by
  funext i
  obtain ⟨j,rfl⟩ := (reversedCoordinateIndex k).surjective i
  obtain ⟨i,rfl⟩ := (reversedCoordinateIndex (5-k)).surjective j
  rw [reversedCoordinates_apply_at,reversedCoordinates_apply_at,reversedCoordinateIndex_twice hk]

private theorem morseNormalChart_heq_of_data
    {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (Fin 5 → ℝ) H} {f g : M → ℝ} {p : M}
    {A : MorseNormalChart I f p} {B : MorseNormalChart I g p}
    (hf : f = g) (hk : A.k = B.k) (hχ : A.χ = B.χ)
    (hR : A.R = B.R) (hR' : A.R' = B.R') (hr₀ : A.r₀ = B.r₀) :
    HEq A B := by
  subst g
  apply heq_of_eq
  cases A
  cases B
  exact (MorseNormalChart.mk.injEq ..).mpr ⟨hk,hχ,hR,hR',hr₀⟩

private theorem reflectedChart_twice
    {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (Fin 5 → ℝ) H} {f : M → ℝ} {p : M}
    (d : MorseNormalChart I f p)
    (h₁ : morseIndex I (reflectedHeight f) p = 5-d.k)
    (h₂ : morseIndex I (reflectedHeight (reflectedHeight f)) p = 5-(5-d.k)) :
    HEq (reflectedMorseNormalChart (reflectedMorseNormalChart d h₁) h₂) d := by
  apply morseNormalChart_heq_of_data (reflectedHeight_twice f) _ _ rfl rfl rfl
  · change 5-(5-d.k) = d.k
    have hk := d.hk
    omega
  · let e := (reversedCoordinates d.k).toHomeomorph
    let e' := (reversedCoordinates (5-d.k)).toHomeomorph
    change e'.transOpenPartialHomeomorph (e.transOpenPartialHomeomorph d.χ) = d.χ
    have h : e'.trans e = Homeomorph.refl (Fin 5 → ℝ) :=
      Homeomorph.ext (reversedCoordinates_twice d.hk)
    rw [← Homeomorph.trans_transOpenPartialHomeomorph,h,
      Homeomorph.transOpenPartialHomeomorph_eq_trans]
    exact OpenPartialHomeomorph.refl_trans _

private theorem morseState_eq_of_data {A B : MorseState D}
    (hf : A.f = B.f) (hV : A.V = B.V)
    (hχ : ∀ x hx hcA hcB, HEq (A.chart x hx hcA) (B.chart x hx hcB)) : A = B := by
  cases A
  cases B
  simp only [MorseState.mk.injEq]
  refine ⟨hf,hV,?_⟩
  cases hf
  apply heq_of_eq
  funext x hx hc
  exact eq_of_heq (hχ x hx hc hc)

/-- Returning the literal initial reflected state recovers the original state,
including the chart. The two rotations cancel on all coordinates. -/
theorem unreversedMorseState_reversed (S : MorseState D) :
    unreversedMorseState (reversedMorseState S) = S := by
  apply morseState_eq_of_data (unreversedMorseState_reversed_f S)
    (funext (unreversedMorseState_reversed_V S))
  intro x hx hcA hcB
  exact reflectedChart_twice (S.chart x hx hcB) _ _

end Poincare4D.B2S
