import Submission.P4D.Port436
import Submission.P4D.ChartShellTransport
import Submission.P4D.ActualShellComparison

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Adjoin one actual top-cell shell to the original closed manifold carrier.
The local shell theorem is supplied by the actual DS026/27 producer chain;
source-chart transport and closed-overlap gluing preserve the whole old path. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open scoped Simplicial ContinuousMap
open DifferentialGeometry.Topology.PiecewiseLinear EdwardsKirbyDerivedHandlePair
open LashofFormalSpatialGerms
open LashofRegularGermSSet (Parameter)
open LashofPointRelativeRepresentatives
namespace LashofOriginalShellAdjoining

variable {M Q : Type} [TopologicalSpace M] [TopologicalSpace Q] [T2Space M]
  [TopologicalSpace.MetrizableSpace M]
  [ChartedSpace Euclidean4 M] [ChartedSpace Euclidean4 Q]

/-- Original whole-cell formal input gives actual regular and whole-I formal
representatives on A union the closed shell of one actual charted top cell.
No shell comparison, output germ, overlap agreement or isotopy is an input. -/
theorem exists_original_chart_shell_adjoining
    (e : OpenPartialHomeomorph Euclidean4 M)
    (R : Geometry.SimplicialComplex ℝ Euclidean4) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 4 R)
    (s : Finset Euclidean4) (hs : s ∈ R.faces)
    (hsB : s ∉ (@boundaryComplex Euclidean4 _ _ (Classical.decEq Euclidean4) 4 R).faces)
    (hcard : s.card = 5)
    (A K : Set M) (hA : IsClosed A)
    (hSource : (derivedNeighborhoodCell R s).space ⊆ e.source)
    (hInter : A ∩ e '' (derivedNeighborhoodCell R s).space = e '' lowerTrace R s)
    (hAK : A ⊆ K) (hCellK : e '' (derivedNeighborhoodCell R s).space ⊆ K)
    (ρ : ℝ) (hρ : 0 < ρ) (hρhalf : ρ < 1/2)
    (fOld : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Q A)
    (φ : FormalRepresentative (E := Euclidean4) (Parameter ⦋0⦌) M Q K)
    (hOld : FormalRepresentative (E := Euclidean4) unitInterval M Q A)
    (h₀ : germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval))) =
      germ (regularDifferentialRepresentative (E := Euclidean4) fOld))
    (h₁ : germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval))) =
      germ (restrictRepresentative hAK φ)) :
    ∃ c : OpenPartialHomeomorph Euclidean4 Euclidean4,
      c.source = univ ∧
      c '' closedBall 0 1 = (derivedNeighborhoodCell R s).space ∧
      c '' sphere 0 1 = lowerTrace R s ∧
      c '' closedBall 0 (2*ρ) ⊆ interior (derivedNeighborhoodCell R s).space ∧
      IsClosed (e '' ((derivedNeighborhoodCell R s).space \ c '' ball 0 ρ)) ∧
      A ∩ e '' ((derivedNeighborhoodCell R s).space \ c '' ball 0 ρ) = e '' lowerTrace R s ∧
      ∃ hUnionK : A ∪ e '' ((derivedNeighborhoodCell R s).space \ c '' ball 0 ρ) ⊆ K,
        IntervalRepresentativeComparison fOld (restrictRepresentative hUnionK φ) hOld := by
  have hTraceCell : lowerTrace R s ⊆ (derivedNeighborhoodCell R s).space := fun _ hx => hx.1
  have hTraceSource : lowerTrace R s ⊆ e.source := hTraceCell.trans hSource
  have hTraceA : e '' lowerTrace R s ⊆ A := by
    intro x hx
    exact (hInter.symm ▸ hx).1
  have hTA : MapsTo e (lowerTrace R s) A := fun _ hx => hTraceA (mem_image_of_mem e hx)
  have hCK : MapsTo e (derivedNeighborhoodCell R s).space K :=
    fun _ hx => hCellK (mem_image_of_mem e hx)
  let fT := LashofRegularSourceChart.pullbackRepresentative e hTraceSource hTA fOld
  let φC := LashofFormalSourceChart.pullbackRepresentativeTo e hSource hCK φ
  let HT := LashofFormalSourceChart.pullbackRepresentativeTo e hTraceSource hTA hOld
  obtain ⟨hT₀,hT₁⟩ := pullback_original_old_endpoints e hTraceCell hSource hAK
    hTA hCK fOld φ hOld h₀ h₁
  obtain ⟨c,hc,hCell,hTrace,hSmall,hShellClosed,hTS,f,H,hf,hH₀,hH₁,hH⟩ :=
    LashofOriginalShellComparison.exists_topcell_comparison_whole_cell_formal_input
      (by simp [Euclidean4]) R hR s hs hsB hcard ρ hρ hρhalf fT φC HT hT₀ hT₁
  let S : Set Euclidean4 := (derivedNeighborhoodCell R s).space \ c '' ball 0 ρ
  have hSC : S ⊆ (derivedNeighborhoodCell R s).space := sdiff_subset
  have hScompact : IsCompact S := by
    apply IsCompact.of_isClosed_subset _ hShellClosed hSC
    rw [← hCell]
    exact (isCompact_closedBall (0 : Euclidean4) 1).image (c.isOpenEmbedding hc).continuous
  have hYclosed : IsClosed (e '' S) :=
    (hScompact.image_of_continuousOn (e.continuousOn.mono (hSC.trans hSource))).isClosed
  have hIntersection : A ∩ e '' S = e '' lowerTrace R s := by
    apply Subset.antisymm
    · intro x hx
      apply hInter ▸ (show x ∈ A ∩ e '' (derivedNeighborhoodCell R s).space from
        ⟨hx.1,(image_mono hSC) hx.2⟩)
    · intro x hx
      exact ⟨hTraceA hx,(image_mono hTS) hx⟩
  have hYK : e '' S ⊆ K := (image_mono hSC).trans hCellK
  obtain ⟨F,G,hFTrace,hG₀,hG₁,hGTrace⟩ :=
    transport_actual_shell_germs e hTS hSC hSource hTA hCK
      (LashofRegularGerms.germ fOld) (germ φ) (germ hOld) f H hf hH₀ hH₁ hH
  have hOverlap : A ∩ e '' S ⊆ e '' lowerTrace R s := hIntersection.subset
  have hfXY : LashofLocalGermRestriction.restrict inter_subset_left
      (LashofRegularGerms.germ fOld) =
      LashofLocalGermRestriction.restrict inter_subset_right F := by
    have hh := congrArg (LashofLocalGermRestriction.restrict hOverlap) hFTrace.symm
    refine hh.trans ?_
    induction F using Quotient.inductionOn with
    | h r => rfl
  have hHXY : LashofFormalSpatialGerms.restrict inter_subset_left (germ hOld) =
      LashofFormalSpatialGerms.restrict inter_subset_right G := by
    have hh := congrArg (LashofFormalSpatialGerms.restrict hOverlap) hGTrace.symm
    refine hh.trans ?_
    induction G using Quotient.inductionOn with
    | h r => rfl
  refine ⟨c,hc,hCell,hTrace,hSmall,hYclosed,hIntersection,union_subset hAK hYK,?_⟩
  exact exists_closed_union_interval_representatives hA hYclosed hAK hYK
    fOld φ hOld F G h₀ h₁ hG₀ hG₁ hfXY hHXY

#print axioms exists_original_chart_shell_adjoining
end LashofOriginalShellAdjoining
