import I4XBufferReduction
import I4XFrontierFlow

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {Z : Type} [TopologicalSpace Z]

/-- A deformation whose endpoints land in the smaller set and which preserves
both sets throughout gives an equivalence for the inclusion. -/
theorem homotopyEquiv_inclusion_of_push {A B : Set Z} (hAB : A ⊆ B)
    (H : C(unitInterval × Z, Z)) (h0 : ∀ x, H (0, x) = x)
    (hA : ∀ t, MapsTo (fun x => H (t, x)) A A)
    (hB : ∀ t, MapsTo (fun x => H (t, x)) B B)
    (h1 : MapsTo (fun x => H (1, x)) B A) :
    isHomotopyEquivInclusion A B := by
  let r : C(B, A) :=
    ⟨fun x => ⟨H (1, x), h1 x.property⟩,
      (H.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  let i := inc A B hAB
  refine ⟨⟨i, r, ?_, ?_⟩, fun _ => rfl⟩
  · refine ContinuousMap.Homotopic.symm ⟨?_⟩
    exact
      { toFun := fun x => ⟨H (x.1, x.2), hA x.1 x.2.property⟩
        continuous_toFun := (H.continuous.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
        map_zero_left := fun x => Subtype.ext (h0 x)
        map_one_left := fun _ => rfl }
  · refine ContinuousMap.Homotopic.symm ⟨?_⟩
    exact
      { toFun := fun x => ⟨H (x.1, x.2), hB x.1 x.2.property⟩
        continuous_toFun := (H.continuous.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
        map_zero_left := fun x => Subtype.ext (h0 x)
        map_one_left := fun _ => rfl }

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem collarBuffer_of_frontierPush (n : ℕ) {X : Set (W U)} (hX : IsClosed X)
    (hpush : FrontierPush X) : CollarBuffer n X := by
  obtain ⟨D, H, hDc, hDX, hroom, h0, htail, houter, hside, hD, hend⟩ := hpush
  refine ⟨D, hDc, hDX, hroom, ?_⟩
  let V := sideSet U (minusSide n)
  let K := compactSide X
  let B := V ∪ (K ∪ D)
  let A := frontier X ∪ (X ∩ V)
  have hthinB : ambientBase n X ⊆ B :=
    union_subset (fun _ hx => Or.inl hx) (fun _ hx => Or.inr (Or.inl hx))
  have hA : A ⊆ X ∩ B := by
    rintro x (hx | ⟨hX', hV⟩)
    · exact ⟨hX.frontier_subset hx, Or.inr (Or.inl hx.2)⟩
    · exact ⟨hX', Or.inl hV⟩
  have htthin (t : unitInterval) :
      MapsTo (fun x => H (t, x)) (ambientBase n X) (ambientBase n X) := by
    rintro x (hx | hx)
    · exact Or.inl (hside t _ hx)
    · exact Or.inr (houter t hx ▸ hx)
  have htB (t : unitInterval) : MapsTo (fun x => H (t, x)) B B := by
    rintro x (hx | hx | hx)
    · exact Or.inl (hside t _ hx)
    · exact Or.inr (Or.inl (houter t hx ▸ hx))
    · exact Or.inr (Or.inr (hD t hx))
  have hthin1 : MapsTo (fun x => H (1, x)) B (ambientBase n X) := by
    rintro x (hx | hx | hx)
    · exact Or.inl (hside 1 _ hx)
    · exact Or.inr (houter 1 hx ▸ hx)
    · exact Or.inr (hend hx).2
  have htA (t : unitInterval) : MapsTo (fun x => H (t, x)) A A := by
    rintro x (hx | hx)
    · have hf := houter t (show x ∈ K from hx.2)
      exact Or.inl (hf ▸ hx)
    · exact Or.inr ⟨htail t hx.1, hside t _ hx.2⟩
  have htXB (t : unitInterval) : MapsTo (fun x => H (t, x)) (X ∩ B) (X ∩ B) :=
    fun _ hx => ⟨htail t hx.1, htB t hx.2⟩
  have hA1 : MapsTo (fun x => H (1, x)) (X ∩ B) A := by
    rintro x ⟨hxt, hx | hx | hx⟩
    · exact Or.inr ⟨htail 1 hxt, hside 1 _ hx⟩
    · have hf := houter 1 hx
      apply Or.inl
      rw [hf, hX.frontier_eq]
      exact ⟨hxt, hx⟩
    · exact Or.inl (hend hx)
  exact ⟨homotopyEquiv_inclusion_of_push hA H h0 htA htXB hA1,
    homotopyEquiv_inclusion_of_push hthinB H h0 htthin htB hthin1⟩

theorem collarBufferLeaf_holds (R : OriginalRealization U) : CollarBufferLeaf R := by
  intro d m n h X N tin
  exact collarBuffer_of_frontierPush n tin.closed (frontierPush_of_tail R X N h tin.deep)

/-- I4a's actual tail/minus-side excision comparison, with the full collar buffer. -/
theorem collarExcisionLeaf_holds (R : OriginalRealization U) : CollarExcisionLeaf R :=
  collarExcisionLeaf_of_buffer R (collarBufferLeaf_holds R)

end Poincare4D.H1.Handle.I4X
