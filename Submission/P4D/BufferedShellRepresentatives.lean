import Submission.P4D.Port436
import Submission.P4D.RepresentativeComposition
import Submission.P4D.BufferedFiniteManifoldComparison

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! From the original D representatives to all selected actual closed shells.
The produced data expose the exact sets, charts and finite order for the
same-hole geometric consumers. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open scoped Simplicial ContinuousMap
open DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyCellSelection EdwardsKirbyDerivedHandlePair LashofOrderedManifoldCells
open LashofFormalSpatialGerms LashofPointRelativeRepresentatives
open LashofRegularGermSSet (Parameter)
open LashofFiniteOriginalShellAssembly
open DS057OriginalPerforatedCarrier (TopFaces)
namespace LashofActualPerforatedCompactExtension

variable {M : Type} [TopologicalSpace M]

/-- Actual output data, never a required existence certificate. All cells,
charts, order and shells are those selected and constructed in the proof. -/
structure BufferedShellData (χ : OpenPartialHomeomorph Euclidean4 M)
    (D K : Set M) (B C : Set Euclidean4) where
  R : Geometry.SimplicialComplex ℝ Euclidean4
  S : Geometry.SimplicialComplex ℝ Euclidean4
  L : Geometry.SimplicialComplex ℝ Euclidean4
  finiteR : R.faces.Finite
  manifoldR : IsCombinatorialManifoldWithBoundary 4 R
  subSR : S.faces ⊆ R.faces
  subLS : L.faces ⊆ S.faces
  covers : C ⊆ ⋃ s ∈ S.faces, cell R s
  selected : ∀ s ∈ S.faces, cell R s ⊆ χ.source ∩ B ∧
    s ∉ (@boundaryComplex Euclidean4 _ _ (Classical.decEq Euclidean4) 4 R).faces ∧
    1 ≤ s.card ∧ s.card ≤ 5
  avoids : ∀ s ∈ S.faces, s ∉ L.faces → Disjoint (χ '' cell R s) D
  n : ℕ
  order : Fin n ≃ ↥(S.faces \ L.faces)
  sorted : Monotone fun i => (order i).val.card
  m : ℕ
  cut_le : m ≤ n
  cut : ∀ i : Fin n, i.val < m ↔ (order i).val.card ≤ 4
  charts : TopFaces S L → OpenPartialHomeomorph Euclidean4 Euclidean4
  chartData : ∀ s, TopChartData R s.val (charts s)
  closed : IsClosed (manifoldCarrier R S L order χ D m ∪
    ⋃ s : TopFaces S L, actualShell χ R s.val (charts s))
  inside : manifoldCarrier R S L order χ D m ∪
    ⋃ s : TopFaces S L, actualShell χ R s.val (charts s) ⊆ K

def BufferedShellData.carrier {χ : OpenPartialHomeomorph Euclidean4 M}
    {D K : Set M} {B C : Set Euclidean4} (g : BufferedShellData χ D K B C) : Set M :=
  manifoldCarrier g.R g.S g.L g.order χ D g.m ∪
    ⋃ s : TopFaces g.S g.L, actualShell χ g.R s.val (g.charts s)

variable [T2Space M] [TopologicalSpace.MetrizableSpace M] [ChartedSpace Euclidean4 M]

/-- Actual original-D-to-all-shells representative extension. Both finite
stages are proved consumers; the entire original hOld is retained. -/
theorem exists_buffered_shell_representatives
    (χ : OpenPartialHomeomorph Euclidean4 M) (D K : Set M)
    (B C U : Set Euclidean4) (hD : IsClosed D)
    (hB : IsCompact B) (hBS : B ⊆ χ.source)
    (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) (hUB : U ⊆ B)
    (hDK : D ⊆ K) (hBK : χ '' B ⊆ K)
    (fOld : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Euclidean4 D)
    (φ : FormalRepresentative (E := Euclidean4) (Parameter ⦋0⦌) M Euclidean4 K)
    (hOld : FormalRepresentative (E := Euclidean4) unitInterval M Euclidean4 D)
    (h₀ : germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval))) =
      germ (regularDifferentialRepresentative (E := Euclidean4) fOld))
    (h₁ : germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval))) =
      germ (restrictRepresentative hDK φ)) :
    ∃ g : BufferedShellData χ D K B C,
      IntervalRepresentativeComparison fOld (restrictRepresentative g.inside φ) hOld := by
  obtain ⟨R,S,L,hRfinite,hR,hSR,hLS,hcover,hselected,hdisjoint,n,order,he,
      m,hm,hcut,_hprev,hAK,fMid,HMid,hM₀,hM₁,hOldMid⟩ :=
    LashofBufferedFiniteManifoldComparison.exists_buffered_low_index_representatives
      χ D K B C U hD hB hBS hC hU hCU hUB hDK hBK fOld φ hOld h₀ h₁
  let : Finite R.faces := hRfinite.to_subtype
  have hCell : ∀ t ∈ S.faces, cell R t ⊆ χ.source :=
    fun t ht => (hselected t ht).1.trans inter_subset_left
  have hBoundary : ∀ s ∈ S.faces, s ∉ (@boundaryComplex Euclidean4 _ _
      (Classical.decEq Euclidean4) 4 R).faces := by
    intro s hs
    have heq : @boundaryComplex Euclidean4 _ _ (Classical.decEq Euclidean4) 4 R =
        @boundaryComplex Euclidean4 _ _
          (fun a b => WithLp.instDecidableEq 2 (Fin 4 → ℝ) a b) 4 R :=
      congrArg (fun d : DecidableEq Euclidean4 => @boundaryComplex Euclidean4 _ _ d 4 R)
        (funext fun a => funext fun b => Subsingleton.elim (α := Decidable (a = b)) _ _)
    rw [heq]
    exact (hselected s hs).2.1
  have hDisj : ∀ i : Fin n, Disjoint (χ '' cell R (order i).val) D :=
    fun i => hdisjoint _ (order i).property.1 (order i).property.2
  have hFinalK : manifoldCarrier R S L order χ D n ⊆ K := by
    rw [manifoldCarrier_last R S L order χ D hLS]
    apply union_subset hDK
    rintro x ⟨y,hy,rfl⟩
    obtain ⟨s,hs,hys⟩ := mem_iUnion₂.mp hy
    exact hBK ⟨y,((hselected s hs).1 hys).2,rfl⟩
  have hMid₀ := (germ_eq_iff _ _).mpr hM₀
  have hMid₁ := (germ_eq_iff _ _).mpr hM₁
  obtain ⟨c,hc,hClosed,hInside,f,H,hH₀,hH₁,hMidNew⟩ :=
    exists_original_selected_shell_representatives R S L hR hSR hLS order he m hm
      hcut χ D K hD hCell hBoundary hDisj hFinalK fMid φ HMid hMid₀ hMid₁
  let g : BufferedShellData χ D K B C :=
    ⟨R,S,L,hRfinite,hR,hSR,hLS,hcover,
      (fun s hs => ⟨(hselected s hs).1,hBoundary s hs,(hselected s hs).2.2⟩),
      hdisjoint,n,order,he,m,hm,hcut,c,hc,hClosed,hInside⟩
  refine ⟨g,f,H,hH₀,hH₁,?_⟩
  exact wholeOldRepresentativeAgreement_trans
    (original_subset_manifoldCarrier R S L order χ D m) subset_union_left
    fOld hOld fMid HMid f H hOldMid hMidNew

#print axioms exists_buffered_shell_representatives
end LashofActualPerforatedCompactExtension
