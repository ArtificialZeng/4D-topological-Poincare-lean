import Submission.P4D.Port436
import Submission.P4D.BufferedManifoldSelection
import Submission.P4D.InitialCarrierRepresentatives
import Submission.P4D.FiniteOrderedRepresentatives

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Original finite manifold selection and actual representative extension.
The old carrier is D throughout the final contract, even though the finite
induction starts on the larger initial L-carrier inside a produced common
representative neighborhood. -/
noncomputable section
set_option autoImplicit false
open Set Topology Poincare4D Classical
open scoped Simplicial ContinuousMap
open DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyCellSelection
open LashofOrderedManifoldCells LashofFormalSpatialGerms
open LashofPointRelativeRepresentatives LashofInitialCarrierRepresentatives
open LashofRegularGermSSet (Parameter)

namespace LashofBufferedFiniteManifoldComparison

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [TopologicalSpace.MetrizableSpace M] [ChartedSpace Euclidean4 M]

/-- Starting with the original data on D, select actual buffered cells and
extend the actual representatives over exactly the low-index prefix. The
entire old interval homotopy is retained on a common neighborhood of D.
The full selected complex may also have five-vertex faces; they are not
asserted to belong to the low-index prefix. -/
theorem exists_buffered_low_index_representatives
    (c : OpenPartialHomeomorph Euclidean4 M) (D K : Set M)
    (B C U : Set Euclidean4) (hD : IsClosed D)
    (hB : IsCompact B) (hBS : B ⊆ c.source)
    (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) (hUB : U ⊆ B)
    (hDK : D ⊆ K) (hBK : c '' B ⊆ K)
    (fOld : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Euclidean4 D)
    (φ : FormalRepresentative (E := Euclidean4) (Parameter ⦋0⦌) M Euclidean4 K)
    (hOld : FormalRepresentative (E := Euclidean4) unitInterval M Euclidean4 D)
    (h₀ : germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval))) =
      germ (regularDifferentialRepresentative (E := Euclidean4) fOld))
    (h₁ : germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval))) =
      germ (restrictRepresentative hDK φ)) :
    ∃ R S L : Geometry.SimplicialComplex ℝ Euclidean4,
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 4 R ∧
      S.faces ⊆ R.faces ∧ L.faces ⊆ S.faces ∧
      C ⊆ ⋃ s ∈ S.faces, cell R s ∧
      (∀ s ∈ S.faces, cell R s ⊆ c.source ∩ B ∧
        s ∉ (boundaryComplex 4 R).faces ∧ 1 ≤ s.card ∧ s.card ≤ 5) ∧
      (∀ s ∈ S.faces, s ∉ L.faces → Disjoint (c '' cell R s) D) ∧
      ∃ (n : ℕ) (order : Fin n ≃ ↥(S.faces \ L.faces)),
        Monotone (fun i => (order i).val.card) ∧
        ∃ m : ℕ, m ≤ n ∧
          (∀ i : Fin n, i.val < m ↔ (order i).val.card ≤ 4) ∧
          previousFaces S L order m = L.faces ∪
            {t | t ∈ S.faces ∧ t ∉ L.faces ∧ t.card ≤ 4} ∧
          ∃ hAK : manifoldCarrier R S L order c D m ⊆ K,
            IntervalRepresentativeComparison fOld (restrictRepresentative hAK φ) hOld := by
  obtain ⟨V,hDV,hVf,hVφ,hVH,hinitial⟩ :=
    exists_initial_carrier_neighborhood hDK fOld φ hOld h₀ h₁
  obtain ⟨R,S,L,hRfinite,hR,hSR,hLS,hcover,hselected,hLV,hdisjoint,_himage,
      n,order,he⟩ :=
    DS055BufferedManifoldSelection.exists_buffered_manifold_cell_selection
      c D V B C U hD V.isOpen hDV hB hBS hC hU hCU hUB
  let : Finite R.faces := hRfinite.to_subtype
  have hCell : ∀ t ∈ S.faces, cell R t ⊆ c.source := by
    intro t ht x hx
    exact ((hselected t ht).1 hx).1
  have hBoundary : ∀ i : Fin n,
      (order i).val ∉ (@boundaryComplex Euclidean4 _ _
        (Classical.decEq Euclidean4) 4 R).faces := by
    intro i
    have hbc : @boundaryComplex Euclidean4 _ _ (Classical.decEq Euclidean4) 4 R =
        @boundaryComplex Euclidean4 _ _
          (fun a b => WithLp.instDecidableEq 2 (Fin 4 → ℝ) a b) 4 R :=
      congrArg (fun e : DecidableEq Euclidean4 => @boundaryComplex Euclidean4 _ _ e 4 R)
        (funext fun a => funext fun b => Subsingleton.elim (α := Decidable (a = b)) _ _)
    rw [hbc]
    exact (hselected _ (order i).property.1).2.1
  have hDisj : ∀ i : Fin n, Disjoint (c '' cell R (order i).val) D :=
    fun i => hdisjoint _ (order i).property.1 (order i).property.2
  obtain ⟨m,hm,hiff,hfaces,hcomparison⟩ :=
    LashofFiniteOrderedCellComparison.exists_original_low_index_representatives
      R S L order c D hSR hLS he hR hBoundary hCell hD hDisj
  have hAK : manifoldCarrier R S L order c D m ⊆ K := by
    rintro x (hxD | ⟨y,hy,rfl⟩)
    · exact hDK hxD
    · obtain ⟨t,ht,hyt⟩ := mem_iUnion₂.mp hy
      exact hBK ⟨y,((hselected t (previousFaces_subset S L order hLS m ht)).1 hyt).2,rfl⟩
  have hDA : D ⊆ manifoldCarrier R S L order c D 0 :=
    original_subset_manifoldCarrier R S L order c D 0
  have hAV : manifoldCarrier R S L order c D 0 ⊆ V := by
    rw [manifoldCarrier_zero]
    exact union_subset hDV hLV
  obtain ⟨hA₀,hA₁,_hfA,_hφA,_hHA⟩ := hinitial _ hDA hAV
  let fA := regularOnCarrier fOld (hAV.trans hVf)
  let HA := formalOnCarrier hOld (hAV.trans hVH)
  let φm := restrictRepresentative hAK φ
  have hEnd : germ (HA.reparam
      (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval))) =
      germ (restrictRepresentative
        (manifoldCarrier_mono R S L order c D (Nat.zero_le m)) φm) := by
    exact hA₁
  obtain ⟨f,H,hH₀,hH₁,W,hAW,hWf,hWfA,hWH,hWHA,T,hT,hsection,heval,hmap⟩ :=
    hcomparison fA φm HA hA₀ hEnd
  refine ⟨R,S,L,hRfinite,hR,hSR,hLS,hcover,hselected,hdisjoint,n,order,he,
    m,hm,hiff,hfaces,hAK,f,H,hH₀,hH₁,?_⟩
  exact ⟨W,hDA.trans hAW,hWf,hWfA,hWH,hWHA,T,hT,hsection,heval,hmap⟩

#print axioms exists_buffered_low_index_representatives
end LashofBufferedFiniteManifoldComparison
