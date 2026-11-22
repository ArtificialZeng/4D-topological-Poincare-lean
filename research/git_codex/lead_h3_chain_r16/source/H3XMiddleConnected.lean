import H3XStatementsR5Final
import H3XSurgeryWord

/-! The actual bare middle and the complement of its full augmented ascender trace. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X
open OriginalCountableMorseDecomposition Section10Skeleton H2F H2R5 H2R5PortBridge H3

private theorem no_preconnected_separation {X : Type*} [TopologicalSpace X]
    {D Upos Uneg : Set X} (hc : IsPreconnected D)
    (hpos : IsOpen Upos) (hneg : IsOpen Uneg) (hdisj : Disjoint Upos Uneg)
    (hcover : D ⊆ Upos ∪ Uneg)
    (hp : (D ∩ Upos).Nonempty) (hn : (D ∩ Uneg).Nonempty) : False := by
  obtain ⟨x, -, hx, hy⟩ := hc Upos Uneg hpos hneg hcover hp hn
  exact Set.disjoint_left.mp hdisj hx hy

theorem no_sphere_crosses_wall_with_finite_hits {Y : Type*} [TopologicalSpace Y]
    (Upos Uneg : Set Y) (hpos : IsOpen Upos) (hneg : IsOpen Uneg)
    (hdisj : Disjoint Upos Uneg) (f : C(Sphere2,Y))
    (hconn : IsPreconnected ((f ⁻¹' (Upos ∪ Uneg)ᶜ)ᶜ : Set Sphere2))
    (hp : ∃ x, f x ∈ Upos) (hn : ∃ x, f x ∈ Uneg) : False := by
  have hcover : (f ⁻¹' (Upos ∪ Uneg)ᶜ)ᶜ = f ⁻¹' (Upos ∪ Uneg) := by
    rw [preimage_compl, compl_compl]
  have hd : Disjoint (f ⁻¹' Upos) (f ⁻¹' Uneg) :=
    Set.disjoint_left.mpr (fun _ h₁ h₂ => Set.disjoint_left.mp hdisj h₁ h₂)
  obtain ⟨x,hx⟩ := hp
  obtain ⟨y,hy⟩ := hn
  apply no_preconnected_separation hconn (hpos.preimage f.continuous)
    (hneg.preimage f.continuous) hd
  · rw [hcover, preimage_union]
  · exact ⟨x, hcover.symm ▸ Or.inl hx, hx⟩
  · exact ⟨y, hcover.symm ▸ Or.inr hy, hy⟩

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U} {labels : Diagram106Labels}
  {I : AnchoredH3Input seed labels} {T : RawMiddle I.read.blueprint.core}

/-- D2 transfers path-connectedness of the exact carved X carrier to its lower face. -/
theorem h2LowerConnected_of_Xcarrier
    (h : ∀ i, PathConnectedSpace ((I.read.frame.layout.X i).carrier : Set (W U))) :
    H2LowerConnectedLeaf I := by
  intro i
  change PathConnectedSpace ((I.read.frame.layout.X i).lower : Set (W U))
  letI := h i
  have d2 := (I.read.checked.d2 i).1
  obtain ⟨y⟩ := (inferInstance : Nonempty ((I.read.frame.layout.X i).carrier : Set (W U)))
  obtain ⟨x, _⟩ := d2.1 y
  exact ⟨⟨x⟩, fun p q => d2.2.1 p q (PathConnectedSpace.joined _ _)⟩

/-- Extract the actual regular-level surgery word of this H2 presentation. -/
def H2MiddleSurgeryLeaf (I : AnchoredH3Input seed labels) : Prop :=
  ∀ i, Relation.ReflTransGen CircleSurgeryRel
    (I.read.frame.layout.X i).lower (BareMiddleR5 I i)

theorem middle_connected_of_H2_surgery (lo : H2LowerConnectedLeaf I)
    (surgery : H2MiddleSurgeryLeaf I) (i : ℕ) : PathConnectedSpace (BareMiddleR5 I i) := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  exact circle_surgery_word_connected (surgery i) (isPathConnected_iff_pathConnectedSpace.mpr (lo i))

/-- H2 R2.1 exports the characteristic middle by the time-one collar push.
This exact map transports connectedness supplied on the characteristic face. -/
def H2CharacteristicMiddleConnectedLeaf (I : AnchoredH3Input seed labels) : Prop :=
  ∀ i, IsPathConnected
    (I.read.blueprint.Xexport i).canonical.triad.filtration.middleFaces.upper

theorem middle_connected_of_H2_characteristic (hc : H2CharacteristicMiddleConnectedLeaf I)
    (i : ℕ) : PathConnectedSpace (BareMiddleR5 I i) := by
  let E := I.read.blueprint.Xexport i
  change PathConnectedSpace ((I.read.blueprint.raw.Xhandles i).middle : Set (W U))
  rw [E.middle_eq]
  apply isPathConnected_iff_pathConnectedSpace.mp
  unfold CollarSlabEquivalence.middleLevel
  exact ((hc i).image E.canonical.triad.filtration.threeLayer.inclusion.continuous).image
    (E.equivalence.push.continuous.comp (continuous_const.prodMk continuous_id))

theorem selectedBareComplement_connected (M : CanonicalMiddleR5 I T) (i : ℕ) :
    PathConnectedSpace ((bareAscendingR5 I T i)ᶜ : Set (BareMiddleR5 I i)) :=
  M.bare_ascending_complement_connected i

theorem selectedBareAscending_not_separating (M : CanonicalMiddleR5 I T) (i : ℕ)
    (Upos Uneg : Set (BareMiddleR5 I i))
    (hpos : IsOpen Upos) (hneg : IsOpen Uneg) (hdisj : Disjoint Upos Uneg)
    (hcover : (bareAscendingR5 I T i)ᶜ ⊆ Upos ∪ Uneg)
    (hp : ((bareAscendingR5 I T i)ᶜ ∩ Upos).Nonempty)
    (hn : ((bareAscendingR5 I T i)ᶜ ∩ Uneg).Nonempty) : False := by
  have hc : IsPathConnected ((bareAscendingR5 I T i)ᶜ : Set (BareMiddleR5 I i)) :=
    isPathConnected_iff_pathConnectedSpace.mpr (selectedBareComplement_connected M i)
  exact no_preconnected_separation hc.isConnected.isPreconnected hpos hneg hdisj hcover hp hn

#print axioms no_sphere_crosses_wall_with_finite_hits
#print axioms h2LowerConnected_of_Xcarrier
#print axioms middle_connected_of_H2_surgery
#print axioms middle_connected_of_H2_characteristic
#print axioms selectedBareComplement_connected
#print axioms selectedBareAscending_not_separating
end Poincare4D.H3X
