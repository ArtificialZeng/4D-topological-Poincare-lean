import I3CContourLocalCharts

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C

abbrev contourComponentsOfSet {E : Type} [TopologicalSpace E] (Z : Set E) :=
  {J : Set E // ∃ p ∈ Z, J = connectedComponentIn Z p}

private theorem components_do_not_cross_clopen {E : Type} [TopologicalSpace E]
    {Z J : Set E} (hO : IsOpen ((Subtype.val : Z → E) ⁻¹' J))
    (hC : IsClosed ((Subtype.val : Z → E) ⁻¹' J)) {p : E} (hp : p ∈ Z) :
    connectedComponentIn Z p ⊆ J ∨ connectedComponentIn Z p ⊆ Jᶜ := by
  classical
  let p' : Z := ⟨p,hp⟩
  let J' := (Subtype.val : Z → E) ⁻¹' J
  have hConn := (isPreconnected_connectedComponent (x := p')).subset_or_subset
    hO hC.isOpen_compl (disjoint_compl_right : Disjoint J' J'ᶜ)
    (fun _ _ => em _)
  rw [connectedComponentIn_eq_image hp]
  rcases hConn with h | h
  · left
    rintro x ⟨q,hq,he⟩
    rw [← he]
    exact h hq
  · right
    rintro x ⟨q,hq,he⟩
    rw [← he]
    exact h hq

/-- Erasing a nonempty relatively clopen part of a finite component
space removes at least one component and does not split any of the others. -/
private theorem card_components_sdiff_lt {E : Type} [TopologicalSpace E]
    {Z J : Set E} [Finite (contourComponentsOfSet Z)] (hJ : J.Nonempty) (hJZ : J ⊆ Z)
    (hO : IsOpen ((Subtype.val : Z → E) ⁻¹' J))
    (hC : IsClosed ((Subtype.val : Z → E) ⁻¹' J)) :
    Nat.card (contourComponentsOfSet (Z \ J)) < Nat.card (contourComponentsOfSet Z) := by
  classical
  have he (p : E) (hp : p ∈ Z \ J) :
      connectedComponentIn (Z \ J) p = connectedComponentIn Z p := by
    apply le_antisymm (connectedComponentIn_mono p Set.sdiff_subset)
    have hJ' := (components_do_not_cross_clopen hO hC hp.1).resolve_left
      (fun h => hp.2 (h (mem_connectedComponentIn hp.1)))
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hp.1)
      (fun _ hx => ⟨connectedComponentIn_subset _ _ hx,hJ' hx⟩)
  let inc (C : contourComponentsOfSet (Z \ J)) : contourComponentsOfSet Z :=
    ⟨C.val,by
      obtain ⟨p,hp,h⟩ := C.property
      exact ⟨p,hp.1,h.trans (he p hp)⟩⟩
  have hInc : Injective inc := by
    intro C D h
    apply Subtype.ext
    exact congrArg (fun S : contourComponentsOfSet Z => S.val) h
  let _ : Finite (contourComponentsOfSet (Z \ J)) := Finite.of_injective inc hInc
  obtain ⟨q,hq⟩ := hJ
  let K : contourComponentsOfSet Z := ⟨_,q,hJZ hq,rfl⟩
  have hK : K.val ⊆ J := (components_do_not_cross_clopen hO hC (hJZ hq)).resolve_right
    (fun h => h (mem_connectedComponentIn (hJZ hq)) hq)
  have hn : ¬ Surjective inc := by
    intro h
    obtain ⟨C,hCK⟩ := h K
    obtain ⟨p,hp,hC⟩ := C.property
    have heq : C.val = K.val := congrArg Subtype.val hCK
    have hpC : p ∈ C.val := hC.symm ▸ mem_connectedComponentIn hp
    exact hp.2 (hK (heq ▸ hpC))
  let _ : Fintype (contourComponentsOfSet (Z \ J)) := Fintype.ofFinite _
  let _ : Fintype (contourComponentsOfSet Z) := Fintype.ofFinite _
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_lt_of_injective_not_surjective inc hInc hn

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- The actual circle selected by an interior cut is a relatively clopen
part of the old level. The count on the same read decreases when it is erased. -/
theorem interior_cut_erasure_has_strictly_fewer_components {X : Set (W U)}
    {N : NeatFrontier U X} {f : Disk 2 → W U}
    [Finite (contourComponents N f)] (C : InteriorCutCircle N f) :
    Nat.card (contourComponentsOfSet (diskFrontierPreimage N f \
      {z | z ∈ C.window ∧ N.ρ (f z) = N.c})) < Nat.card (contourComponents N f) := by
  let Z := diskFrontierPreimage N f
  let J := {z | z ∈ C.window ∧ N.ρ (f z) = N.c}
  have hJ : J ⊆ Z := fun _ hz => ⟨ball_subset_closedBall (C.window_in_disk hz.1),hz.2⟩
  have he : (Subtype.val : Z → Disk 2) ⁻¹' J = Subtype.val ⁻¹' C.window := by
    ext x
    exact ⟨And.left,fun hx => ⟨hx,x.property.2⟩⟩
  have hO : IsOpen ((Subtype.val : Z → Disk 2) ⁻¹' J) :=
    he.symm ▸ C.open_window.preimage continuous_subtype_val
  have hC : IsClosed ((Subtype.val : Z → Disk 2) ⁻¹' J) :=
    C.compact_level.isClosed.preimage continuous_subtype_val
  let _ : Finite (contourComponentsOfSet Z) := inferInstanceAs (Finite (contourComponents N f))
  exact card_components_sdiff_lt C.connected_level.nonempty hJ hO hC

end Poincare4D.H1.Handle.I3C
