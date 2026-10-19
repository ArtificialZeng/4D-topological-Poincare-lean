import Poincare4D.FiberRectangles
import Poincare4D.FlatCellBasis

/-!
Selection of an actual flat cell with the fiber-rectangle control required by
the local replacement, and actual inverse-image homeomorphisms over regular
base cells. Neither statement supplies the missing global cell geometry.
-/

noncomputable section

namespace Poincare4D

open Set Metric Topology

/-- Flat neighborhoods may be restricted to smaller obstacles. -/
theorem HasFlatCellNeighborhoods.mono
    {Z : Type*} [TopologicalSpace Z] {A C : Set Z}
    (hA : HasFlatCellNeighborhoods A) (hCA : C ⊆ A) :
    HasFlatCellNeighborhoods C := by
  intro p hp U hU hpU
  obtain ⟨φ, hφ, hpφ, hφU, hboundary⟩ := hA p (hCA hp) U hU hpU
  exact ⟨φ, hφ, hpφ, hφU, hboundary.mono_left hCA⟩

/-- At a regular target-base value the flat cell is chosen sufficiently small
that its entire inverse-image rectangle lies in `N`, avoids a closed protected
set, and lies in the prescribed open region. -/
theorem exists_flat_cell_fiber_rectangle
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactSpace X] [CompactSpace Y] [T2Space Z]
    {r : X → Z} {s : Y → Z} (hr : Continuous r) (hs : Continuous s)
    {R N : Relation X Y} (hbase : ∀ p ∈ R, r p.1 = s p.2)
    (hleft : ∀ x, ∃ y, (x, y) ∈ R) (hN : IsOpen N) (hRN : R ⊆ N)
    {A F W : Set Z} (hflat : HasFlatCellNeighborhoods A)
    (hF : IsClosed F) (hW : IsOpen W) {a : Z}
    (haA : a ∈ A) (haF : a ∉ F) (haW : a ∈ W)
    (hareg : a ∉ SingularValues s) :
    ∃ φ : EuclideanSpace ℝ (Fin 4) → Z,
      IsOpenEmbedding φ ∧ a ∈ φ '' ball 0 1 ∧
      φ '' closedBall 0 1 ⊆ W \ F ∧
      Disjoint A (φ '' sphere 0 1) ∧
      (r ⁻¹' (φ '' closedBall 0 1)) ×ˢ
        (s ⁻¹' (φ '' closedBall 0 1)) ⊆ N := by
  obtain ⟨V, hV, haV, hrect⟩ :=
    exists_open_fiber_rectangle_of_not_mem_singularValues hr hs hbase hleft hN hRN hareg
  obtain ⟨φ, hφ, haφ, hφU, hboundary⟩ :=
    hflat a haA (V ∩ (W \ F)) (hV.inter (hW.sdiff hF)) ⟨haV, haW, haF⟩
  refine ⟨φ, hφ, haφ, fun z hz => (hφU hz).2, hboundary, ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  exact hrect ⟨(hφU hx).1, (hφU hy).1⟩

/-- Staying off the *closure* of the singular target values ensures the whole
selected cell is regular, rather than just its center. This stronger hypothesis
is the one supplied by separated singular parts in the replacement argument. -/
theorem exists_flat_regular_cell_fiber_rectangle
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactSpace X] [CompactSpace Y] [T2Space Z]
    {r : X → Z} {s : Y → Z} (hr : Continuous r) (hs : Continuous s)
    {R N : Relation X Y} (hbase : ∀ p ∈ R, r p.1 = s p.2)
    (hleft : ∀ x, ∃ y, (x, y) ∈ R) (hN : IsOpen N) (hRN : R ⊆ N)
    {A F W : Set Z} (hflat : HasFlatCellNeighborhoods A)
    (hF : IsClosed F) (hW : IsOpen W) {a : Z}
    (haA : a ∈ A) (haF : a ∉ F) (haW : a ∈ W)
    (hareg : a ∉ closure (SingularValues s)) :
    ∃ φ : EuclideanSpace ℝ (Fin 4) → Z,
      IsOpenEmbedding φ ∧ a ∈ φ '' ball 0 1 ∧
      φ '' closedBall 0 1 ⊆ W \ F ∧
      Disjoint A (φ '' sphere 0 1) ∧
      Disjoint (φ '' closedBall 0 1) (SingularValues s) ∧
      (r ⁻¹' (φ '' closedBall 0 1)) ×ˢ
        (s ⁻¹' (φ '' closedBall 0 1)) ⊆ N := by
  obtain ⟨φ, hφ, haφ, hφU, hboundary, hrect⟩ :=
    exists_flat_cell_fiber_rectangle hr hs hbase hleft hN hRN hflat
      (hF.union isClosed_closure) hW haA
      (fun h => h.elim haF hareg) haW (fun h => hareg (subset_closure h))
  refine ⟨φ, hφ, haφ, ?_, hboundary, ?_, hrect⟩
  · intro z hz
    exact ⟨(hφU hz).1, fun h => (hφU hz).2 (Or.inl h)⟩
  · exact disjoint_left.mpr fun z hz hsing => (hφU hz).2 (Or.inr (subset_closure hsing))

/-- A continuous surjection restricts to an actual homeomorphism over a closed
set disjoint from its singular values. Compactness proves inverse continuity. -/
theorem exists_homeomorph_preimage_of_regular_closed_set
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace Y] [T2Space Z] {s : Y → Z}
    (hs : Continuous s) (hsurj : Function.Surjective s)
    {B : Set Z} (hB : IsClosed B) (hregular : Disjoint B (SingularValues s)) :
    ∃ e : {y : Y // s y ∈ B} ≃ₜ B, ∀ y, (e y).1 = s y.1 := by
  let : CompactSpace {y : Y // s y ∈ B} :=
    isCompact_iff_compactSpace.mp (hB.preimage hs).isCompact
  let f : {y : Y // s y ∈ B} → B := fun y => ⟨s y.1, y.2⟩
  have hf : Continuous f :=
    (hs.comp continuous_subtype_val).subtype_mk (fun y => y.2)
  have hinj : Function.Injective f := by
    intro y y' heq
    apply Subtype.ext
    by_contra hne
    have hsy : s y.1 = s y'.1 := congrArg Subtype.val heq
    exact disjoint_left.mp hregular y.2 ⟨y.1, y'.1, hne, rfl, hsy.symm⟩
  have hsurjf : Function.Surjective f := by
    intro z
    obtain ⟨y, hy⟩ := hsurj z.1
    refine ⟨⟨y, hy ▸ z.2⟩, ?_⟩
    exact Subtype.ext hy
  exact ⟨(Equiv.ofBijective f ⟨hinj, hsurjf⟩).toHomeomorphOfContinuousClosed
    hf hf.isClosedMap, fun y => rfl⟩

/-- A prescribed homeomorphism of two closed regular base sets lifts to their
actual inverse images. This constructs the boundary lift used before applying
the closed-cell Alexander extension. -/
theorem exists_homeomorph_between_regular_preimages
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactSpace X] [CompactSpace Y] [T2Space Z]
    {r : X → Z} {s : Y → Z} (hr : Continuous r) (hs : Continuous s)
    (hrsurj : Function.Surjective r) (hssurj : Function.Surjective s)
    {C D : Set Z} (hC : IsClosed C) (hD : IsClosed D)
    (hCr : Disjoint C (SingularValues r)) (hDs : Disjoint D (SingularValues s))
    (e : C ≃ₜ D) :
    ∃ g : {x : X // r x ∈ C} ≃ₜ {y : Y // s y ∈ D},
      (∀ x, s (g x).1 = (e ⟨r x.1, x.2⟩).1) ∧
      (∀ y, r (g.symm y).1 = (e.symm ⟨s y.1, y.2⟩).1) := by
  obtain ⟨er, her⟩ :=
    exists_homeomorph_preimage_of_regular_closed_set hr hrsurj hC hCr
  obtain ⟨es, hes⟩ :=
    exists_homeomorph_preimage_of_regular_closed_set hs hssurj hD hDs
  refine ⟨(er.trans e).trans es.symm, ?_, ?_⟩
  · intro x
    change s (es.symm (e (er x))).1 = (e ⟨r x.1, x.2⟩).1
    have hx : er x = ⟨r x.1, x.2⟩ := Subtype.ext (her x)
    have h := hes (es.symm (e (er x)))
    simpa only [Homeomorph.apply_symm_apply, hx] using h.symm
  · intro y
    change r (er.symm (e.symm (es y))).1 = (e.symm ⟨s y.1, y.2⟩).1
    have hy : es y = ⟨s y.1, y.2⟩ := Subtype.ext (hes y)
    have h := her (er.symm (e.symm (es y)))
    simpa only [Homeomorph.apply_symm_apply, hy] using h.symm

end Poincare4D
