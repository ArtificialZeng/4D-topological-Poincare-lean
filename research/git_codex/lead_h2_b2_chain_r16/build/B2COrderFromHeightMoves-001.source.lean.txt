import B2CCriticalHeightSplit
import B2CNativeWindowOrderR2

noncomputable section
set_option autoImplicit false
open Set Function TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P} {Z : RelTriad U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {D : BoundaryData Z}

/-- The height-level adapter for one adjacent inversion. Clearance concerns
its actual compact change support and can hold on a chunk with marked side. -/
structure B2CRelativeAdjacentHeightMove (S : MorseState D) (p q : W U)
    extends B2CPhysicalHeightUpdate S where
  index : ∀ x ∈ Crit S, morseIndex nativeModel f x = Index S x
  injective : InjOn f (Crit S)
  swapped : f q < f p
  other_comparisons : ∀ x ∈ Crit S, ∀ y ∈ Crit S, (x,y) ≠ (p,q) → (x,y) ≠ (q,p) →
    (f x < f y ↔ S.f x < S.f y)

/-- The remaining geometric ordering statement has only the new height and
its compact support as outputs. -/
def B2CRelativeAdjacentHeightSupply (D : BoundaryData Z) : Prop :=
  ∀ (S : MorseState D), InjOn S.f (Crit S) →
    ∀ p q, (p,q) ∈ B2CInversions S →
      (∀ x ∈ Crit S, S.f x ∉ Ioo (S.f p) (S.f q)) →
      Nonempty (B2CRelativeAdjacentHeightMove S p q)

/-- The full frozen B2S2 follows from the compactly supported height-level
adapter. Tie separation, normalized field reconstruction, and sorting are
already supplied on the same admissible data. -/
theorem b2s2_of_relative_height_supply [SigmaCompactSpace (W U)] (D : BoundaryData Z)
    (hA : AdmissibleInput Z D) (supply : B2CRelativeAdjacentHeightSupply D) : B2S2 D := by
  apply b2s2_of_split_and_adjacent D
  · intro S
    exact split_critical_heights_interior hA S (fun _ hx => state_critical_native_interior S hx)
  · intro S hinj p q hinv hadj
    obtain ⟨M⟩ := supply S hinj p q hinv hadj
    obtain ⟨T,hST,he⟩ := rebuild_physical_height_state hA M.toB2CPhysicalHeightUpdate
      (fun _ hx => state_critical_native_interior S hx)
    have hc : Crit T = Crit S := by
      ext x
      change (x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel T.f x) ↔
        (x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel S.f x)
      rw [he, M.crit]
    refine ⟨T,hST,hc,?_,?_,?_,?_⟩
    · intro x hx
      change morseIndex nativeModel T.f x = Index S x
      rw [he]
      exact M.index x (hc ▸ hx)
    · rw [he,hc]
      exact M.injective
    · rw [he]; exact M.swapped
    · rw [he]; exact M.other_comparisons

omit [T2Space P] in
/-- A product side meets every nonempty height band in `(0,1)`.
The full-strip clearance diagnostic therefore cannot serve sided chunks. -/
theorem no_full_strip_window_with_side (hSide : Z.edge.Nonempty)
    (S : MorseState D) (p q : W U) : IsEmpty (B2CNativeOrderWindow S p q) := by
  refine ⟨fun A => ?_⟩
  obtain ⟨z,hz⟩ := hSide
  have hab : A.a < A.b := A.hp.1.trans A.hp.2
  let t : unitInterval := ⟨(A.a + A.b) / 2,
    ⟨by linarith [A.a_nonneg], by linarith [A.b_le_one]⟩⟩
  let x : Z.side := Z.side_chart.symm (⟨z,hz⟩,t)
  have hface : x.val ∈ Z.boundary := by
    rw [Z.boundary_eq]
    exact Or.inl (Or.inr x.property)
  have hN := D.faces_in hface
  have ht : (Z.side_chart x).2 = t :=
    congrArg Prod.snd (Z.side_chart.apply_symm_apply (⟨z,hz⟩,t))
  have hf : S.f x.val = (t : ℝ) := by
    rw [S.fixed hN, D.side x, ht]
  have hx : S.f x.val ∈ Ioo A.a A.b := by
    rw [hf]
    change A.a < (A.a+A.b)/2 ∧ (A.a+A.b)/2 < A.b
    constructor <;> linarith
  exact (A.room hx).2 (subset_closure hN)

end Poincare4D.B2S
