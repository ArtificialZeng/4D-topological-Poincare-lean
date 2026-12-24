import Submission.P4D.Port436
import Submission.P4D.FiniteShellAdjoining
import Submission.P4D.OriginalPerforatedCarrier

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The actual selected manifold carrier: all geometric trace inputs of the
finite shell induction are discharged by the original order and low cut. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open scoped Simplicial ContinuousMap
open DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyCellSelection EdwardsKirbyDerivedHandlePair LashofOrderedManifoldCells
open LashofFormalSpatialGerms LashofPointRelativeRepresentatives
open LashofRegularGermSSet (Parameter)
open DS057OriginalPerforatedCarrier (TopFaces)
namespace LashofFiniteOriginalShellAssembly

variable {M Q : Type} [TopologicalSpace M] [TopologicalSpace Q] [T2Space M]
  [TopologicalSpace.MetrizableSpace M]
  [ChartedSpace Euclidean4 M] [ChartedSpace Euclidean4 Q]

/-- All selected original top cells are adjoined with their actual closed
shells. The same chosen charts remain available to the original-hole family
and exact perforated-coverage consumers. No trace or comparison is assumed. -/
theorem exists_original_selected_shell_representatives
    (R S L : Geometry.SimplicialComplex ℝ Euclidean4) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 4 R)
    (hSR : S.faces ⊆ R.faces) (hLS : L.faces ⊆ S.faces)
    {n : ℕ} (order : Fin n ≃ ↥(S.faces \ L.faces))
    (he : Monotone fun j => (order j).val.card)
    (m : ℕ) (hm : m ≤ n)
    (hcut : ∀ i : Fin n, i.val < m ↔ (order i).val.card ≤ 4)
    (χ : OpenPartialHomeomorph Euclidean4 M) (D K : Set M) (hD : IsClosed D)
    (hCell : ∀ t ∈ S.faces, cell R t ⊆ χ.source)
    (hBoundary : ∀ s ∈ S.faces, s ∉ (@boundaryComplex Euclidean4 _ _
      (Classical.decEq Euclidean4) 4 R).faces)
    (hDisj : ∀ i : Fin n, Disjoint (χ '' cell R (order i).val) D)
    (hFinalK : manifoldCarrier R S L order χ D n ⊆ K)
    (fBase : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Q
      (manifoldCarrier R S L order χ D m))
    (φ : FormalRepresentative (E := Euclidean4) (Parameter ⦋0⦌) M Q K)
    (hBase : FormalRepresentative (E := Euclidean4) unitInterval M Q
      (manifoldCarrier R S L order χ D m))
    (h₀ : germ (hBase.reparam (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval))) =
      germ (regularDifferentialRepresentative (E := Euclidean4) fBase))
    (h₁ : germ (hBase.reparam (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval))) =
      germ (restrictRepresentative
        ((manifoldCarrier_mono R S L order χ D hm).trans hFinalK) φ)) :
    ∃ c : TopFaces S L → OpenPartialHomeomorph Euclidean4 Euclidean4,
      (∀ s, TopChartData R s.val (c s)) ∧
      IsClosed (manifoldCarrier R S L order χ D m ∪
        ⋃ s : TopFaces S L, actualShell χ R s.val (c s)) ∧
      ∃ hBK : manifoldCarrier R S L order χ D m ∪
          ⋃ s : TopFaces S L, actualShell χ R s.val (c s) ⊆ K,
        IntervalRepresentativeComparison fBase (restrictRepresentative hBK φ) hBase := by
  classical
  have hTfin : (TopFaces S L).Finite := (Set.toFinite R.faces).subset
    (fun _ h => hSR h.1)
  let : Finite (TopFaces S L) := hTfin.to_subtype
  let : Fintype (TopFaces S L) := Fintype.ofFinite _
  have hAK := (manifoldCarrier_mono R S L order χ D hm).trans hFinalK
  have hCellK : ∀ s : TopFaces S L, χ '' cell R s.val ⊆ K := by
    intro s
    apply Subset.trans _ hFinalK
    rw [manifoldCarrier_last R S L order χ D hLS]
    intro x hx
    rcases hx with ⟨y,hy,rfl⟩
    exact Or.inr ⟨y,mem_iUnion₂.mpr ⟨s.val,s.property.1,hy⟩,rfl⟩
  obtain ⟨c,hc,hclosed,hBK,hcomp⟩ := exists_finite_shell_adjoining χ R hR
    (fun s : TopFaces S L => s.val) Subtype.val_injective
    (fun s => hSR s.property.1) (fun s => hBoundary _ s.property.1)
    (fun s => s.property.2.2) (manifoldCarrier R S L order χ D m) K
    (isClosed_manifoldCarrier R S L order χ D hSR hLS hCell hD m) hAK
    (fun s => hCell _ s.property.1)
    (DS057OriginalPerforatedCarrier.carrier_inter_top_cell R S L hSR hLS order he
      m hcut χ D hCell hDisj) hCellK fBase φ hBase h₀ h₁ Finset.univ
  have hc' : ∀ s, TopChartData R s.val (c s) := fun s => hc s (Finset.mem_univ s)
  have heq : finiteShellCarrier χ R (fun s : TopFaces S L => s.val)
      (manifoldCarrier R S L order χ D m) Finset.univ c =
      manifoldCarrier R S L order χ D m ∪
        ⋃ s : TopFaces S L, actualShell χ R s.val (c s) := by
    simp [finiteShellCarrier]
  refine ⟨c,hc',?_,?_⟩
  · simpa only [heq] using hclosed
  · have hh : ∃ h : finiteShellCarrier χ R (fun s : TopFaces S L => s.val)
        (manifoldCarrier R S L order χ D m) Finset.univ c ⊆ K,
        IntervalRepresentativeComparison fBase (restrictRepresentative h φ) hBase := ⟨hBK,hcomp⟩
    rw [heq] at hh
    exact hh

#print axioms exists_original_selected_shell_representatives
end LashofFiniteOriginalShellAssembly
