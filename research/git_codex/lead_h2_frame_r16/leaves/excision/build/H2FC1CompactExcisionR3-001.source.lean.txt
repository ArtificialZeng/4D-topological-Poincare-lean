import H2FC1TailExcisionR3
import I4XCompactSide

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open H1.Handle (minusSide sideSet)
open H1.Handle.I4X
open DifferentialGeometry.Topology

private theorem subspace_inter_preimage_eq {Y : Type} (K V : Set Y) :
    (Subtype.val ⁻¹' V : Set K) = Subtype.val ⁻¹' (K ∩ V) := by
  ext x
  exact ⟨fun h => ⟨x.property,h⟩,fun h => h.2⟩

private theorem pair_inclusion_bijective_of_intersection_equiv {Y : Type} [TopologicalSpace Y]
    (k : ℕ) {K Q V : Set Y} (hKQ : K ⊆ Q)
    (hbody : isHomotopyEquivInclusion K Q)
    (hboundary : isHomotopyEquivInclusion (K ∩ V) (Q ∩ V)) :
    Bijective (integralRelativeHomologyMap k (inc K Q hKQ)
      (show MapsTo (inc K Q hKQ) (Subtype.val ⁻¹' V) (Subtype.val ⁻¹' V) from fun _ h => h)) := by
  let j := inc K Q hKQ
  let hj : MapsTo j (Subtype.val ⁻¹' V) (Subtype.val ⁻¹' V) := fun _ h => h
  apply integralRelativeHomologyMap_bijective_of_absolute_and_subspace j hj
  · obtain ⟨e,he⟩ := hbody
    have eq : e.toFun = j := ContinuousMap.ext (fun x => Subtype.ext (he x))
    intro d
    rw [← eq]
    exact (integralSingularHomologyHomotopyEquiv d e).bijective
  · obtain ⟨e,he⟩ := hboundary
    let eK := (Homeomorph.setCongr (subspace_inter_preimage_eq K V)).trans
      (homeomorphPreimageVal (show K ∩ V ⊆ K from inter_subset_left))
    let eQ := (Homeomorph.setCongr (subspace_inter_preimage_eq Q V)).trans
      (homeomorphPreimageVal (show Q ∩ V ⊆ Q from inter_subset_left))
    let eqv := eK.toHomotopyEquiv.trans (e.trans eQ.symm.toHomotopyEquiv)
    have eq : eqv.toFun = singularPairRestriction j hj := by
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      apply Subtype.ext
      exact he (eK x)
    intro d
    rw [← eq]
    exact (integralSingularHomologyHomotopyEquiv d eqv).bijective

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}

/-- Excise the external part of the physical face by thickening the compact
side *inside the face*. The accepted inward frontier push retracts this
thickening, fixes the compact side, and preserves the face throughout. -/
theorem c1_compact_excision_of_frontier_push_R3 (k n : ℕ) {X : Set (W U)}
    (hX : IsClosed X) (hpush : FrontierPush X) :
    Bijective (integralRelativeHomologyMap k
      (inc (compactSide X) (ambientBase n X) subset_union_right) (compactSide_maps n X)) := by
  obtain ⟨D,H,_,_,hroom,h0,_,hfix,hside,hD,hend⟩ := hpush
  let Y := ambientBase n X
  let V0 := sideSet U (minusSide n)
  let K0 := compactSide X
  let V : Set Y := Subtype.val ⁻¹' V0
  let K : Set Y := Subtype.val ⁻¹' K0
  let Q : Set Y := Subtype.val ⁻¹' (K0 ∪ D)
  have hKQ : K ⊆ Q := fun _ hx => Or.inl hx
  have hstay (t : unitInterval) (y : Y) : H (t,y.val) ∈ Y := by
    rcases y.property with hy | hy
    · exact Or.inl (hside t (minusSide n) hy)
    · apply Or.inr
      rw [show H (t,y.val) = y.val from hfix t hy]
      exact hy
  let h : C(unitInterval × Y,Y) :=
    ⟨fun q => ⟨H (q.1,q.2.val),hstay q.1 q.2⟩,
      (H.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  have hStart (y : Y) : h (0,y) = y := Subtype.ext (h0 y.val)
  have hK (t : unitInterval) : MapsTo (fun y => h (t,y)) K K := by
    intro y hy
    change H (t,y.val) ∈ K0
    rw [show H (t,y.val) = y.val from hfix t hy]
    exact hy
  have hV (t : unitInterval) : MapsTo (fun y => h (t,y)) V V := fun _ hy =>
    hside t (minusSide n) hy
  have hQ (t : unitInterval) : MapsTo (fun y => h (t,y)) Q Q := by
    rintro y (hy | hy)
    · exact Or.inl (hK t hy)
    · exact Or.inr (hD t hy)
  have hQ1 : MapsTo (fun y => h (1,y)) Q K := by
    rintro y (hy | hy)
    · exact hK 1 hy
    · exact (hend hy).2
  have hb := homotopyEquiv_inclusion_of_push hKQ h hStart hK hQ hQ1
  have hs := homotopyEquiv_inclusion_of_push
    (show K ∩ V ⊆ Q ∩ V from fun _ hx => ⟨hKQ hx.1,hx.2⟩) h hStart
    (fun t _ hx => ⟨hK t hx.1,hV t hx.2⟩)
    (fun t _ hx => ⟨hQ t hx.1,hV t hx.2⟩)
    (fun _ hx => ⟨hQ1 hx.1,hV 1 hx.2⟩)
  have hcover : interior Q ∪ interior V = univ := by
    apply eq_univ_iff_forall.mpr
    intro y
    by_cases hy : y ∈ K
    · left
      apply interior_maximal
        (show Subtype.val ⁻¹' interior (K0 ∪ D) ⊆ Q from preimage_mono interior_subset)
        (isOpen_interior.preimage continuous_subtype_val)
      change y.val ∈ interior (K0 ∪ D)
      by_cases hy' : y.val ∈ X
      · exact hroom (hX.frontier_eq.symm ▸ ⟨hy',hy⟩)
      · exact interior_maximal
          (show Xᶜ ⊆ K0 ∪ D from fun _ hx => Or.inl (fun ht => hx (interior_subset ht)))
          hX.isOpen_compl hy'
    · right
      exact interior_maximal (show Kᶜ ⊆ V from fun x hx => x.property.resolve_right hx)
        (isOpen_interior.isClosed_compl.preimage continuous_subtype_val).isOpen_compl hy
  have hcomp := (canonical_excision k V Q hcover).comp
    (pair_inclusion_bijective_of_intersection_equiv k hKQ hb hs)
  let f := inc K Q hKQ
  let hf : MapsTo f (Subtype.val ⁻¹' V) (Subtype.val ⁻¹' V) := fun _ h => h
  let g := singularSubspaceInclusion Q
  let hg : MapsTo g (Subtype.val ⁻¹' V) V := fun _ h => h
  have hcompact :
      Bijective (integralRelativeHomologyMap k (singularSubspaceInclusion K)
        (show MapsTo (singularSubspaceInclusion K) (Subtype.val ⁻¹' V) V from fun _ h => h)) := by
    have eq : integralRelativeHomologyMap k (singularSubspaceInclusion K) (fun _ h => h) =
        (integralRelativeHomologyMap k g hg).comp (integralRelativeHomologyMap k f hf) :=
      integralRelativeHomologyMap_comp k f g hf hg
    exact Eq.mpr (congrArg (fun f : integralRelativeHomology k (Subtype.val ⁻¹' V : Set K) →ₗ[ℤ]
      integralRelativeHomology k V => Bijective f) eq) hcomp
  let e := (homeomorphPreimageVal (show K0 ⊆ Y from subset_union_right)).symm
  let A := {x : K0 | x.val ∈ V0}
  let B : Set K := Subtype.val ⁻¹' V
  have he : MapsTo e A B := fun _ hx => hx
  have he' : MapsTo e.symm B A := fun _ hx => hx
  let l : C(K0,K) := ⟨e,e.continuous⟩
  have hl : Bijective (integralRelativeHomologyMap k l he) :=
    (integralRelativeHomologyHomeomorphIso k e A B he he').toLinearEquiv.bijective
  have hkl : MapsTo (singularSubspaceInclusion K) B V := fun _ hx => hx
  have eq : integralRelativeHomologyMap k (inc K0 Y subset_union_right) (compactSide_maps n X) =
      (integralRelativeHomologyMap k (singularSubspaceInclusion K) hkl).comp
        (integralRelativeHomologyMap k l he) :=
    integralRelativeHomologyMap_comp k l (singularSubspaceInclusion K) he hkl
  rw [eq]
  exact hcompact.comp hl

theorem c1_compact_excision_R3 (O : AnchoredOutput seed) (k n : ℕ) (hn : 0 < n) :
    Bijective (integralRelativeHomologyMap k
      (inc (compactSide (O.ends.raw.tail n)) (ambientBase n (O.ends.raw.tail n)) subset_union_right)
      (compactSide_maps n (O.ends.raw.tail n))) :=
  c1_compact_excision_of_frontier_push_R3 k n (O.ends.raw.closed n)
    (frontierPush_of_compact _ (O.neat n hn) (O.ends.raw.frontier_compact n))

end Poincare4D.H2F
