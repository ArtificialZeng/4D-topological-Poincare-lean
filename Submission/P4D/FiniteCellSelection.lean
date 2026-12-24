import Submission.P4D.Port436
import Submission.P4D.DifferentialGeometry.Topology.PiecewiseLinear.StarSubdivision
import Submission.P4D.DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodCells

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


open Set
open DifferentialGeometry.Topology.PiecewiseLinear

namespace EdwardsKirbyCellSelection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def stars (K : Geometry.SimplicialComplex ℝ E) (s : Finset E) : Set E :=
  ⋃ v ∈ s, closedStar K v

def cell (K : Geometry.SimplicialComplex ℝ E) (s : Finset E) : Set E :=
  (derivedNeighborhoodCell K s).space

theorem stars_mono (K : Geometry.SimplicialComplex ℝ E) {s t : Finset E}
    (hst : s ⊆ t) : stars K s ⊆ stars K t := by
  intro x hx
  obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨v, hst hv, hxv⟩

theorem convexHull_subset_stars (K : Geometry.SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) : convexHull ℝ (s : Set E) ⊆ stars K s := by
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  intro x hx
  exact mem_iUnion₂.mpr ⟨v, hv,
    mem_iUnion₂.mpr ⟨s, ⟨hs, subset_convexHull ℝ _ hv⟩, hx⟩⟩

theorem cell_subset_stars (K : Geometry.SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) : cell K s ⊆ stars K s := by
  classical
  rw [cell, derivedNeighborhoodCell_space_eq_closedStar K hs]
  exact (closedStar_subset_of_isSubdivision (secondDerived_isSubdivision K) _).trans
    (closedStar_subset_biUnion_of_mem_convexHull K hs
      (s.centroid_mem_convexHull (K.nonempty_of_mem_faces hs)))

/-- The actual downward closure of selected faces, inside the same geometric complex. -/
def generated (K : Geometry.SimplicialComplex ℝ E) (P : Finset E → Prop) :
    Geometry.SimplicialComplex ℝ E where
  faces := {s | s ∈ K.faces ∧ ∃ t ∈ K.faces, P t ∧ s ⊆ t}
  isRelLowerSet_faces := by
    rintro s ⟨hs, t, ht, hP, hst⟩
    exact ⟨K.nonempty_of_mem_faces hs, fun u hus hu =>
      ⟨K.down_closed hs hus hu, t, ht, hP, hus.trans hst⟩⟩
  indep hs := K.indep hs.1
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1

theorem generated_faces_subset (K : Geometry.SimplicialComplex ℝ E)
    (P : Finset E → Prop) : (generated K P).faces ⊆ K.faces := fun _ hs => hs.1

theorem mem_generated_self (K : Geometry.SimplicialComplex ℝ E)
    {P : Finset E → Prop} {s : Finset E} (hs : s ∈ K.faces) (hP : P s) :
    s ∈ (generated K P).faces := ⟨hs, s, hs, hP, Finset.Subset.refl s⟩

theorem space_subset_cells (K L : Geometry.SimplicialComplex ℝ E)
    (hL : L.faces ⊆ K.faces) : L.space ⊆ ⋃ s ∈ L.faces, cell K s := by
  classical
  change L.space ⊆ ⋃ s ∈ L.faces, (derivedNeighborhoodCell K s).space
  rw [iUnion_derivedNeighborhoodCell_space K L hL]
  intro x hx
  have hxK : x ∈ (secondDerived K).space :=
    (secondDerived_isSubdivision K).space_eq.symm ▸ space_mono_of_faces_subset hL hx
  obtain ⟨u, hu, hxu⟩ := (secondDerived K).mem_space_iff.mp hxK
  exact closedStar_subset_derivedNeighborhood hL hx
    (mem_iUnion₂.mpr ⟨u, ⟨hu, hxu⟩, hxu⟩)

/-- A finite star subdivision selects the actual cells covering `C`. The initial
subcomplex consists of the downward closure of cells meeting `D`; all its cells
already lie in `V`. Every remaining whole cell is disjoint from `D`. -/
theorem exists_protected_cell_selection [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {C U D V : Set E} (hC : IsCompact C) (hU : IsOpen U) (hD : IsClosed D)
    (hV : IsOpen V) (hCU : C ⊆ U ∩ interior K.space) (hDV : D ⊆ V) :
    ∃ R S L : Geometry.SimplicialComplex ℝ E,
      IsSubdivision R K ∧ R.faces.Finite ∧ S.faces ⊆ R.faces ∧ L.faces ⊆ S.faces ∧
      C ⊆ ⋃ s ∈ S.faces, cell R s ∧
      (∀ s ∈ S.faces, stars R s ⊆ U ∩ interior K.space) ∧
      (∀ s ∈ L.faces, stars R s ⊆ V) ∧
      (∀ s ∈ S.faces, s ∉ L.faces → Disjoint (cell R s) D) := by
  classical
  let A : Bool → Set E := fun b => if b then U ∩ interior K.space else Cᶜ
  let B : Bool → Set E := fun b => if b then V else Dᶜ
  let O : Bool × Bool → Set E := fun b => A b.1 ∩ B b.2
  have hA : ∀ b, IsOpen (A b) := by
    intro b
    cases b
    · exact hC.isClosed.isOpen_compl
    · exact hU.inter isOpen_interior
  have hB : ∀ b, IsOpen (B b) := by
    intro b
    cases b
    · exact hD.isOpen_compl
    · exact hV
  have hO : ∀ b, IsOpen (((↑) : K.space → E) ⁻¹' O b) :=
    fun b => ((hA b.1).inter (hB b.2)).preimage continuous_subtype_val
  have hcover : K.space ⊆ ⋃ b, O b := by
    intro x _
    have ha : ∃ a, x ∈ A a := by
      by_cases hx : x ∈ C
      · exact ⟨true, hCU hx⟩
      · exact ⟨false, hx⟩
    have hb : ∃ b, x ∈ B b := by
      by_cases hx : x ∈ D
      · exact ⟨true, hDV hx⟩
      · exact ⟨false, hx⟩
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    exact mem_iUnion.mpr ⟨(a, b), ha, hb⟩
  obtain ⟨R, hRK, hRf, hstars⟩ :=
    exists_isSubdivision_closedStars_subset_cover K O hO hcover
  let S := generated R (fun s => (convexHull ℝ (s : Set E) ∩ C).Nonempty)
  let L := generated R (fun s => s ∈ S.faces ∧ (cell R s ∩ D).Nonempty)
  have hSR : S.faces ⊆ R.faces := generated_faces_subset R _
  have hLS : L.faces ⊆ S.faces := by
    rintro s ⟨hs, t, _, ⟨htS, _⟩, hst⟩
    exact S.down_closed htS hst (R.nonempty_of_mem_faces hs)
  have hCS : C ⊆ S.space := by
    intro x hx
    have hxR : x ∈ R.space := hRK.space_eq.symm ▸ interior_subset (hCU hx).2
    obtain ⟨s, hs, hxs⟩ := R.mem_space_iff.mp hxR
    exact S.convexHull_subset_space (mem_generated_self R hs ⟨x, hxs, hx⟩) hxs
  have hSU : ∀ s ∈ S.faces, stars R s ⊆ U ∩ interior K.space := by
    rintro s ⟨_, t, ht, ⟨x, hxt, hxC⟩, hst⟩
    obtain ⟨⟨a, b⟩, ho⟩ := hstars t ht
    have hta : stars R t ⊆ A a := fun y hy => (ho hy).1
    have hxA := hta (convexHull_subset_stars R ht hxt)
    cases a with
    | false => exact (hxA hxC).elim
    | true => exact (stars_mono R hst).trans hta
  have hLV : ∀ s ∈ L.faces, stars R s ⊆ V := by
    rintro s ⟨_, t, ht, ⟨_, x, hxt, hxD⟩, hst⟩
    obtain ⟨⟨a, b⟩, ho⟩ := hstars t ht
    have htb : stars R t ⊆ B b := fun y hy => (ho hy).2
    have hxB := htb (cell_subset_stars R ht hxt)
    cases b with
    | false => exact (hxB hxD).elim
    | true => exact (stars_mono R hst).trans htb
  refine ⟨R, S, L, hRK, hRf, hSR, hLS,
    hCS.trans (space_subset_cells R S hSR), hSU, hLV, ?_⟩
  intro s hs hnot
  apply Set.disjoint_left.mpr
  intro x hxs hxD
  exact hnot (mem_generated_self R (hSR hs) ⟨hs, x, hxs, hxD⟩)

end EdwardsKirbyCellSelection
