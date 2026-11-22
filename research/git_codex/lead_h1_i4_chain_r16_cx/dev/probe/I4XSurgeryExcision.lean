import I4XCollar

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The new frontier buffer also computes the relative pair in any containing old tail. -/
theorem ambientExcision_of_nested_push (n : ℕ) {X Y : Set (W U)}
    (hYX : Y ⊆ X) (hY : IsClosed Y) (hp : FrontierPush Y) :
    Bijective (integralRelativeHomologyMap 2 (singularSubspaceInclusion X)
      (show MapsTo (singularSubspaceInclusion X)
        (Subtype.val ⁻¹' ambientBase n Y) (ambientBase n Y) from fun _ hx => hx)) := by
  obtain ⟨D, H, _, _, hroom, h0, hy, hK, hs, hd, he⟩ := hp
  let K := compactSide Y
  let A := ambientBase n Y
  let B := sideSet U (minusSide n) ∪ (K ∪ D)
  have hA : A ⊆ B :=
    union_subset (fun _ hx => Or.inl hx) (fun _ hx => Or.inr (Or.inl hx))
  have hx (t : unitInterval) : MapsTo (fun x => H (t, x)) X X := by
    intro x hxx
    by_cases hyx : x ∈ Y
    · exact hYX (hy t hyx)
    · have hf : H (t, x) = x := hK t (fun hi => hyx (interior_subset hi))
      change H (t, x) ∈ X
      rwa [hf]
  have htA (t : unitInterval) : MapsTo (fun x => H (t, x)) A A := by
    rintro x (hV | hKx)
    · exact Or.inl (hs t _ hV)
    · exact Or.inr (hK t hKx ▸ hKx)
  have htB (t : unitInterval) : MapsTo (fun x => H (t, x)) B B := by
    rintro x (hV | hKx | hDx)
    · exact Or.inl (hs t _ hV)
    · exact Or.inr (Or.inl (hK t hKx ▸ hKx))
    · exact Or.inr (Or.inr (hd t hDx))
  have h1 : MapsTo (fun x => H (1, x)) B A := by
    rintro x (hV | hKx | hDx)
    · exact Or.inl (hs 1 _ hV)
    · exact Or.inr (hK 1 hKx ▸ hKx)
    · exact Or.inr (he hDx).2
  have htarget := homotopyEquiv_inclusion_of_push hA H h0 htA htB h1
  have hsrc := homotopyEquiv_inclusion_of_push
    (show X ∩ A ⊆ X ∩ B from inter_subset_inter_right _ hA) H h0
    (fun t _ hw => ⟨hx t hw.1, htA t hw.2⟩)
    (fun t _ hw => ⟨hx t hw.1, htB t hw.2⟩)
    (fun _ hw => ⟨hx 1 hw.1, h1 hw.2⟩)
  have hrestrict := homotopyEquiv_restrict_to_host (X := X)
    (show X ∩ A ⊆ X from inter_subset_left)
    (show X ∩ B ⊆ X from inter_subset_left) hsrc
  have hpre (E : Set (W U)) : (Subtype.val ⁻¹' (X ∩ E) : Set X) = Subtype.val ⁻¹' E := by
    ext x
    exact and_iff_right x.property
  rw [hpre A, hpre B] at hrestrict
  have hcover : interior X ∪ interior B = univ := by
    apply eq_univ_iff_forall.mpr
    intro w
    by_cases hwi : w ∈ interior Y
    · exact Or.inl (interior_mono hYX hwi)
    right
    by_cases hwy : w ∈ Y
    · apply interior_mono subset_union_right
      exact hroom (hY.frontier_eq.symm ▸ ⟨hwy, hwi⟩)
    · apply interior_maximal _ hY.isOpen_compl hwy
      exact fun _ hw => Or.inr (Or.inl (fun hi => hw (interior_subset hi)))
  exact excision_of_buffer 2 X A B hcover hrestrict htarget

theorem traceBase_eq_preimage {R : OriginalRealization U} {m n b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} {B : Batch R m n b X N} (res : BatchResult B) :
    traceBase res = (Subtype.val ⁻¹' ambientBase n res.tail : Set X) := by
  ext x
  change ((x.val ∈ frontier X ∨ x.val ∈ X ∩ sideSet U (minusSide n)) ∨
    (x.val ∈ X ∧ x.val ∉ interior res.tail)) ↔
    x.val ∈ sideSet U (minusSide n) ∨ x.val ∉ interior res.tail
  constructor
  · rintro ((hF | hv) | htr)
    · exact Or.inr (fun hi => hF.2 (interior_mono res.nested hi))
    · exact Or.inl hv.2
    · exact Or.inr htr.2
  · rintro (hv | htr)
    · exact Or.inl (Or.inr ⟨x.property, hv⟩)
    · exact Or.inr ⟨x.property, htr⟩

theorem surgeryExcision_of_push {R : OriginalRealization U} {m n b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} {B : Batch R m n b X N} (res : BatchResult B)
    (hp : FrontierPush res.tail) :
    Bijective (integralRelativeHomologyMap 2 (inc res.tail X res.nested)
      (result_maps_traceBase res)) := by
  let j := singularSubspaceInclusion X
  let g := inc res.tail X res.nested
  let hf : MapsTo j (traceBase res) (ambientBase n res.tail) := by
    rw [traceBase_eq_preimage res]
    exact fun _ hx => hx
  have hIso : Bijective (integralRelativeHomologyMap 2 j hf) := by
    have transfer (A : Set X) (hA : A = (Subtype.val ⁻¹' ambientBase n res.tail : Set X))
        (hM : MapsTo j A (ambientBase n res.tail)) :
        Bijective (integralRelativeHomologyMap 2 j hM) := by
      subst A
      exact ambientExcision_of_nested_push n res.nested res.closed hp
    exact transfer _ (traceBase_eq_preimage res) _
  have hc := integralRelativeHomologyMap_comp 2 g j (result_maps_traceBase res) hf
  have hcmp :
      integralRelativeHomologyMap 2 (singularSubspaceInclusion res.tail)
        (minusBoundary_maps n res.tail) =
      (integralRelativeHomologyMap 2 j hf).comp
        (integralRelativeHomologyMap 2 g (result_maps_traceBase res)) := by
    exact hc
  have hY := collarExcision_of_buffer n res.closed (collarBuffer_of_frontierPush n res.closed hp)
  rw [hcmp] at hY
  exact (Bijective.of_comp_iff' hIso _).mp hY

theorem result_contains_upper_tail {R : OriginalRealization U} {m n b h : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} {B : Batch R m n b X N} (res : BatchResult B)
    (hhb : h ≤ b) (hdeep : originalTail R h ⊆ X) : originalTail R b ⊆ res.tail := by
  intro x hx
  have hxX : x ∈ X := hdeep ((level_strictMono R).monotone hhb |>.trans hx)
  have hxO : x ∉ B.support := fun ho => (not_lt_of_ge hx) (B.support_in_band ho).2
  have hr : x ∈ res.tail \ B.support := by
    rw [res.outside]
    exact ⟨hxX, hxO⟩
  exact hr.1

/-- This form is sufficient for the band-bounded improving batch. -/
def ControlledSurgeryExcisionLeaf (R : OriginalRealization U) : Prop :=
  ∀ {m n b h : ℕ} {X : Set (W U)} {N : NeatFrontier U X} {B : Batch R m n b X N}
    (res : BatchResult B), h ≤ b → originalTail R h ⊆ X →
    Bijective (integralRelativeHomologyMap 2 (inc res.tail X res.nested)
      (result_maps_traceBase res))

theorem controlledSurgeryExcisionLeaf_holds (R : OriginalRealization U) :
    ControlledSurgeryExcisionLeaf R := by
  intro m n b h X N B res hhb hdeep
  exact surgeryExcision_of_push res (frontierPush_of_tail R res.tail res.neat b
    (result_contains_upper_tail res hhb hdeep))

end Poincare4D.H1.Handle.I4X
