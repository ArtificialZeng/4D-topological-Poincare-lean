import I4XCollar
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeHomeomorphism

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {Z : Type} [TopologicalSpace Z]

private theorem inclusion_of_carrier_retract {A B : Set Z} (hAB : A ⊆ B)
    (H : C(unitInterval × B, Z)) (h0 : ∀ x : B, H (0, x) = x.val)
    (hB : ∀ t (x : B), H (t, x) ∈ B) (h1 : ∀ x : B, H (1, x) ∈ A)
    (hfix : ∀ t (x : B), x.val ∈ A → H (t, x) = x.val) :
    isHomotopyEquivInclusion A B := by
  let r : C(B, A) :=
    ⟨fun x => ⟨H (1, x), h1 x⟩,
      (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let i := inc A B hAB
  refine ⟨⟨i, r, ?_, ?_⟩, fun _ => rfl⟩
  · have e : r.comp i = ContinuousMap.id A := by
      apply ContinuousMap.ext
      intro x
      exact Subtype.ext (hfix 1 (i x) x.property)
    rw [e]
  · refine ContinuousMap.Homotopic.symm ⟨?_⟩
    exact
      { toFun := fun p => ⟨H p, hB p.1 p.2⟩
        continuous_toFun := H.continuous.subtype_mk _
        map_zero_left := fun x => Subtype.ext (h0 x)
        map_one_left := fun _ => rfl }

private theorem union_inclusion_of_side_retract {D V : Set Z}
    (hD : IsClosed D) (hV : IsClosed V)
    (H : C(unitInterval × D, Z)) (h0 : ∀ x : D, H (0, x) = x.val)
    (hstay : ∀ t (x : D), H (t, x) ∈ D) (h1 : ∀ x : D, H (1, x) ∈ V)
    (hfix : ∀ t (x : D), x.val ∈ V → H (t, x) = x.val) :
    isHomotopyEquivInclusion V (V ∪ D) := by
  classical
  let B := V ∪ D
  let E : Set (unitInterval × B) := {p | p.2.val ∈ D}
  let F : Set (unitInterval × B) := {p | p.2.val ∈ V}
  let e : C(E, D) :=
    ⟨fun p => ⟨p.val.2.val, p.property⟩,
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
  let g (p : unitInterval × B) :=
    if hp : p ∈ E then H (p.1, e ⟨p, hp⟩) else p.2.val
  have hgD (p : E) : g p = H (p.val.1, e p) := dite_eq_left p.property
  have hgV (p : unitInterval × B) (hp : p ∈ F) : g p = p.2.val := by
    by_cases he : p ∈ E
    · rw [hgD ⟨p, he⟩]
      exact hfix p.1 (e ⟨p, he⟩) hp
    · exact dite_eq_right he
  have hEF : E ∪ F = univ := by
    apply eq_univ_iff_forall.mpr
    intro p
    exact p.2.property.elim Or.inr Or.inl
  have hc : Continuous g := by
    apply continuousOn_univ.mp
    rw [← hEF]
    apply ContinuousOn.union_of_isClosed _ _
      (hD.preimage (continuous_subtype_val.comp continuous_snd))
      (hV.preimage (continuous_subtype_val.comp continuous_snd))
    · rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun p : E => g p)
      simp only [hgD]
      exact H.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk e.continuous)
    · exact (continuous_subtype_val.comp continuous_snd).continuousOn.congr hgV
  apply inclusion_of_carrier_retract (A := V) (B := B) subset_union_left (⟨g, hc⟩)
  · intro x
    change g (0, x) = x.val
    by_cases he : (0, x) ∈ E
    · rw [hgD ⟨(0, x), he⟩]
      exact h0 (e ⟨(0, x), he⟩)
    · exact dite_eq_right he
  · intro t x
    change g (t, x) ∈ B
    by_cases he : (t, x) ∈ E
    · rw [hgD ⟨(t, x), he⟩]
      exact Or.inr (hstay t (e ⟨(t, x), he⟩))
    · dsimp only [g]
      rw [dite_eq_right he]
      exact x.property
  · intro x
    change g (1, x) ∈ V
    by_cases he : (1, x) ∈ E
    · rw [hgD ⟨(1, x), he⟩]
      exact h1 (e ⟨(1, x), he⟩)
    · have hv : (1, x) ∈ F := x.property.resolve_right he
      rw [hgV _ hv]
      exact hv
  · intro t x hx
    exact hgV (t, x) hx

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- A collar deformation inside the actual compact side, including its seam
with the chosen side. All sets are the literal subsets of the ambient base. -/
def CompactSideBuffer (n : ℕ) (X : Set (W U)) : Prop :=
  let B := ambientBase n X
  let V : Set B := Subtype.val ⁻¹' sideSet U (minusSide n)
  let K : Set B := Subtype.val ⁻¹' compactSide X
  ∃ D : Set B, IsClosed D ∧ D ⊆ K ∧ V ∩ K ⊆ D ∧
    V ∩ K ⊆ interior (V ∪ D) ∧
    ∃ H : C(unitInterval × D, B),
      (∀ x : D, H (0, x) = x.val) ∧
      (∀ t (x : D), H (t, x) ∈ D) ∧
      (∀ x : D, H (1, x) ∈ V) ∧
      (∀ t (x : D), x.val ∈ V → H (t, x) = x.val)

def CompactSideBufferLeaf (R : OriginalRealization U) : Prop :=
  ∀ (d m n h : ℕ) (X : Set (W U)) (_ : NeatFrontier U X), TailInput R d m n h X →
    CompactSideBuffer n X

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem sideSet_isClosed (s : Side) : IsClosed (sideSet U s) := by
  have hc : Continuous (haHeight U) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  cases s with
  | bottom =>
    change IsClosed (range (bottom (U : Set P)))
    rw [ha_range_bottom]
    exact isClosed_eq hc continuous_const
  | top =>
    change IsClosed (range (top (U : Set P)))
    rw [ha_range_top]
    exact isClosed_eq hc continuous_const

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem compactSide_excision_of_buffer (n : ℕ) (X : Set (W U))
    (h : CompactSideBuffer n X) :
    Bijective (integralRelativeHomologyMap 1
      (inc (compactSide X) (ambientBase n X) subset_union_right) (compactSide_maps n X)) := by
  obtain ⟨D, hD, hDK, hVD, hroom, H, h0, hstay, h1, hfix⟩ := h
  let B := ambientBase n X
  let V : Set B := Subtype.val ⁻¹' sideSet U (minusSide n)
  let K : Set B := Subtype.val ⁻¹' compactSide X
  have hV : IsClosed V := (sideSet_isClosed (minusSide n)).preimage continuous_subtype_val
  have hK : IsClosed K := isOpen_interior.isClosed_compl.preimage continuous_subtype_val
  have htarget := union_inclusion_of_side_retract hD hV H h0 hstay h1 hfix
  have hsmall : isHomotopyEquivInclusion (V ∩ K) D :=
    inclusion_of_carrier_retract hVD H h0 hstay (fun x => ⟨h1 x, hDK (hstay 1 x)⟩)
      (fun t x hx => hfix t x hx.1)
  have hsource := homotopyEquiv_restrict_to_host (X := K)
    (show V ∩ K ⊆ K from inter_subset_right) hDK hsmall
  have hsmallPre : (Subtype.val ⁻¹' (V ∩ K) : Set K) = Subtype.val ⁻¹' V := by
    ext x
    exact and_iff_left x.property
  have hlargePre : (Subtype.val ⁻¹' D : Set K) = Subtype.val ⁻¹' (V ∪ D) := by
    ext x
    exact ⟨Or.inr, fun hx => hx.elim (fun hv => hVD ⟨hv, x.property⟩) id⟩
  rw [hsmallPre, hlargePre] at hsource
  have hcover : interior K ∪ interior (V ∪ D) = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    by_cases hxV : x ∈ V
    · apply Or.inr
      by_cases hxK : x ∈ K
      · exact hroom ⟨hxV, hxK⟩
      · exact interior_maximal
          (show Kᶜ ⊆ V ∪ D from fun y hy => Or.inl (y.property.resolve_right hy))
          hK.isOpen_compl hxK
    · apply Or.inl
      exact interior_maximal
        (show Vᶜ ⊆ K from fun y hy => y.property.resolve_left hy) hV.isOpen_compl hxV
  have hcomp := excision_of_buffer 1 K V (V ∪ D) hcover hsource htarget
  let e := (homeomorphPreimageVal (show compactSide X ⊆ B from subset_union_right)).symm
  let A := {x : compactSide X | x.val ∈ sideSet U (minusSide n)}
  let S : Set K := Subtype.val ⁻¹' V
  have he : MapsTo e A S := fun _ hx => hx
  have he' : MapsTo e.symm S A := fun _ hx => hx
  let j : C(compactSide X, K) := ⟨e, e.continuous⟩
  have hj : Bijective (integralRelativeHomologyMap 1 j he) :=
    (integralRelativeHomologyHomeomorphIso 1 e A S he he').toLinearEquiv.bijective
  let hjk : MapsTo (singularSubspaceInclusion K) S V := fun _ hx => hx
  have hm := integralRelativeHomologyMap_comp 1 j (singularSubspaceInclusion K) he hjk
  have eq : integralRelativeHomologyMap 1 (inc (compactSide X) B subset_union_right)
        (compactSide_maps n X) = (integralRelativeHomologyMap 1
          (singularSubspaceInclusion K) hjk).comp (integralRelativeHomologyMap 1 j he) := hm
  rw [eq]
  exact hcomp.comp hj

theorem compactSideExcisionLeaf_of_buffer (R : OriginalRealization U)
    (h : CompactSideBufferLeaf R) : CompactSideExcisionLeaf R := by
  intro d m n k X N input
  exact compactSide_excision_of_buffer n X (h d m n k X N input)

end Poincare4D.H1.Handle.I4X
