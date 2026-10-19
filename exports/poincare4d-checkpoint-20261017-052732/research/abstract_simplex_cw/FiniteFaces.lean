import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import DifferentialGeometry.Topology.Simplex.Coordinates

/-! Actual finite faces of a possibly infinite abstract simplicial complex,
in the native weak topology of Mathlib's finitely supported standard simplex.
No product topology on the infinite simplex, CW data, or weak-topology
conclusion is an input. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.AbstractSimplexCW

open Set Topology Function Convexity

universe u

variable {ι : Type u}

abbrev Carrier (K : PreAbstractSimplicialComplex ι) :=
  {x : StdSimplex ℝ ι // x.weights.support ∈ K}

instance instT2StdSimplex : T2Space (StdSimplex ℝ ι) :=
  T2Space.of_injective_continuous
    (f := fun x : StdSimplex ℝ ι => (x.weights : ι → ℝ))
    (fun x y h => StdSimplex.ext (Finsupp.ext (congrFun h)))
    (continuous_pi fun i => StdSimplex.continuous_weights_apply i)

def faceMap (s : Finset ι) : StdSimplex ℝ s → StdSimplex ℝ ι :=
  StdSimplex.map (Subtype.val : s → ι)

theorem continuous_faceMap (s : Finset ι) : Continuous (faceMap s) :=
  StdSimplex.continuous_map ℝ Subtype.val

theorem injective_faceMap (s : Finset ι) : Injective (faceMap s) := by
  intro x y h
  exact StdSimplex.ext (Finsupp.mapDomain_injective Subtype.val_injective
    (congrArg StdSimplex.weights h))

theorem faceMap_weights (s : Finset ι) (x : StdSimplex ℝ s) (v : s) :
    (faceMap s x).weights v.val = x.weights v :=
  Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ v

theorem support_faceMap (s : Finset ι) (x : StdSimplex ℝ s) :
    (faceMap s x).weights.support = x.weights.support.image Subtype.val := by
  classical
  exact Finsupp.support_mapDomain_of_nonneg x.nonneg Subtype.val

theorem support_faceMap_subset (s : Finset ι) (x : StdSimplex ℝ s) :
    (faceMap s x).weights.support ⊆ s := by
  classical
  rw [support_faceMap]
  exact Finset.image_subset_iff.mpr (fun v _ => v.property)

theorem range_faceMap (s : Finset ι) :
    range (faceMap s) = {x : StdSimplex ℝ ι | x.weights.support ⊆ s} := by
  ext x
  rw [StdSimplex.mem_range_map_iff]
  simp only [Subtype.range_coe, Finset.mem_coe, mem_setOf_eq]
  constructor
  · intro h v hv
    by_contra hvs
    exact (Finsupp.mem_support_iff.mp hv) (h v hvs)
  · intro h v hv
    exact Finsupp.notMem_support_iff.mp (fun hvs => hv (h hvs))

theorem isClosedEmbedding_faceMap (s : Finset ι) : IsClosedEmbedding (faceMap s) :=
  (continuous_faceMap s).isClosedEmbedding (injective_faceMap s)

def closedFace (K : PreAbstractSimplicialComplex ι) (s : Finset ι) : Set (Carrier K) :=
  {x | x.val.weights.support ⊆ s}

def openFace (K : PreAbstractSimplicialComplex ι) (s : Finset ι) : Set (Carrier K) :=
  {x | x.val.weights.support = s}

def faceInclusion (K : PreAbstractSimplicialComplex ι) (s : Finset ι) (hs : s ∈ K) :
    StdSimplex ℝ s → Carrier K :=
  fun x => ⟨faceMap s x, (K.isRelLowerSet_faces hs).2 (support_faceMap_subset s x)
    (faceMap s x).support_weights_nonempty⟩

theorem faceInclusion_val (K : PreAbstractSimplicialComplex ι) (s : Finset ι)
    (hs : s ∈ K) (x : StdSimplex ℝ s) :
    (faceInclusion K s hs x).val = faceMap s x := rfl

theorem continuous_faceInclusion (K : PreAbstractSimplicialComplex ι) (s : Finset ι)
    (hs : s ∈ K) : Continuous (faceInclusion K s hs) :=
  (continuous_faceMap s).subtype_mk _

theorem isClosedEmbedding_faceInclusion (K : PreAbstractSimplicialComplex ι) (s : Finset ι)
    (hs : s ∈ K) : IsClosedEmbedding (faceInclusion K s hs) :=
  IsClosedEmbedding.of_comp IsEmbedding.subtypeVal (isClosedEmbedding_faceMap s)

theorem range_faceInclusion (K : PreAbstractSimplicialComplex ι) (s : Finset ι)
    (hs : s ∈ K) : range (faceInclusion K s hs) = closedFace K s := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact support_faceMap_subset s y
  · intro hx
    obtain ⟨y, hy⟩ := Set.ext_iff.mp (range_faceMap s) x.val |>.mpr hx
    exact ⟨y, Subtype.ext hy⟩

def faceHomeomorph (K : PreAbstractSimplicialComplex ι) (s : Finset ι) (hs : s ∈ K) :
    StdSimplex ℝ s ≃ₜ closedFace K s :=
  (isClosedEmbedding_faceInclusion K s hs).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_faceInclusion K s hs))

def coordinateFaceHomeomorph (K : PreAbstractSimplicialComplex ι)
    (s : Finset ι) (hs : s ∈ K) :
    StdSimplex.coordinateSet ℝ s ≃ₜ closedFace K s :=
  (StdSimplex.coordinateHomeomorph ℝ s).symm.trans (faceHomeomorph K s hs)

theorem isClosed_closedFace (K : PreAbstractSimplicialComplex ι) (s : Finset ι)
    (hs : s ∈ K) : IsClosed (closedFace K s) := by
  rw [← range_faceInclusion K s hs]
  exact (isClosedEmbedding_faceInclusion K s hs).isClosed_range

theorem isCompact_closedFace (K : PreAbstractSimplicialComplex ι) (s : Finset ι)
    (hs : s ∈ K) : IsCompact (closedFace K s) := by
  rw [← range_faceInclusion K s hs]
  exact isCompact_range (continuous_faceInclusion K s hs)

theorem faceInclusion_mem_openFace_iff (K : PreAbstractSimplicialComplex ι)
    (s : Finset ι) (hs : s ∈ K) (x : StdSimplex ℝ s) :
    faceInclusion K s hs x ∈ openFace K s ↔ ∀ v : s, 0 < x.weights v := by
  classical
  constructor
  · intro h v
    have hv : v.val ∈ (faceMap s x).weights.support := h.symm ▸ v.property
    have hn : x.weights v ≠ 0 := by
      simpa only [faceMap_weights] using Finsupp.mem_support_iff.mp hv
    exact lt_of_le_of_ne (x.weights_nonneg v) hn.symm
  · intro h
    apply Finset.Subset.antisymm (support_faceMap_subset s x)
    intro v hv
    rw [Finsupp.mem_support_iff, faceMap_weights s x ⟨v, hv⟩]
    exact ne_of_gt (h ⟨v, hv⟩)

theorem faceInclusion_not_mem_openFace_iff (K : PreAbstractSimplicialComplex ι)
    (s : Finset ι) (hs : s ∈ K) (x : StdSimplex ℝ s) :
    faceInclusion K s hs x ∉ openFace K s ↔ ∃ v : s, x.weights v = 0 := by
  rw [faceInclusion_mem_openFace_iff]
  push_neg
  exact exists_congr (fun v => le_antisymm_iff.trans
    ⟨fun h => h.1, fun h => ⟨h, x.weights_nonneg v⟩⟩)

theorem openFace_subset_closedFace (K : PreAbstractSimplicialComplex ι) (s : Finset ι) :
    openFace K s ⊆ closedFace K s := fun _ h => h.le

theorem pairwise_disjoint_openFace (K : PreAbstractSimplicialComplex ι) :
    Pairwise (fun s t : Finset ι => Disjoint (openFace K s) (openFace K t)) := by
  intro s t hst
  rw [Set.disjoint_left]
  intro x hx hy
  exact hst (hx.symm.trans hy)

theorem iUnion_openFace (K : PreAbstractSimplicialComplex ι) :
    (⋃ s : Finset ι, ⋃ (_ : s ∈ K), openFace K s) = univ := by
  apply eq_univ_of_forall
  intro x
  exact mem_iUnion.mpr ⟨x.val.weights.support, mem_iUnion.mpr ⟨x.property, rfl⟩⟩

theorem boundary_mem_proper_face (K : PreAbstractSimplicialComplex ι) (s : Finset ι)
    (hs : s ∈ K) (x : Carrier K) (hx : x ∈ closedFace K s \ openFace K s) :
    ∃ t : Finset ι, t ∈ K ∧ t ⊂ s ∧ x ∈ closedFace K t := by
  exact ⟨x.val.weights.support, x.property,
    Finset.ssubset_iff_subset_ne.mpr ⟨hx.1, hx.2⟩, Finset.Subset.refl _⟩

theorem boundary_subset_finite_subfaces (K : PreAbstractSimplicialComplex ι)
    (s : Finset ι) (hs : s ∈ K) :
    closedFace K s \ openFace K s ⊆
      ⋃ t ∈ s.powerset.erase s, closedFace K t := by
  classical
  intro x hx
  obtain ⟨t, _, hts, hxt⟩ := boundary_mem_proper_face K s hs x hx
  exact mem_iUnion.mpr ⟨t, mem_iUnion.mpr
    ⟨Finset.mem_erase.mpr ⟨hts.ne, Finset.mem_powerset.mpr hts.le⟩, hxt⟩⟩

end Poincare4D.AbstractSimplexCW
