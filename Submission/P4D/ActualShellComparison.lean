import Submission.P4D.Port436
import Submission.P4D.ShellFormalComparison
import Submission.P4D.OriginalChartShell

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The original punctured top-cell point comparison. The formal input is
explicitly defined near the whole actual cell, as in the finite S2 consumer.
DeepSeek supplies the actual shell isotopy; the old whole path is kept strictly. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Classical
open scoped Simplicial ContinuousMap
open DifferentialGeometry.Topology.PiecewiseLinear EdwardsKirbyDerivedHandlePair
open LashofFormalSpatialGerms LashofRegularGermSSet
namespace LashofOriginalShellComparison

variable {E Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace Q] [ChartedSpace E Q]

/-- Original whole-cell-formal-input top-cell comparison, retaining the same
chart and the whole original interval path on the actual outer trace. The
closed shell includes its radius-ρ inner boundary. No sphere differential,
whole-four-ball comparison, desired regular lift or isotopy is an input. -/
theorem exists_topcell_comparison_whole_cell_formal_input
    (h4 : Module.finrank ℝ E = 4)
    (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 4 R)
    (s : Finset E) (hs : s ∈ R.faces)
    (hsB : s ∉ (boundaryComplex 4 R).faces) (hcard : s.card = 5)
    (ρ : ℝ) (hρ : 0 < ρ) (hρhalf : ρ < 1/2)
    (fOld : LashofRegularGerms.Representative (Parameter ⦋0⦌) E Q (lowerTrace R s))
    (Φ : FormalRepresentative (E := E) (Parameter ⦋0⦌) E Q
      (derivedNeighborhoodCell R s).space)
    (hOld : FormalRepresentative (E := E) unitInterval E Q (lowerTrace R s))
    (h₀ : germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval))) =
      germ (regularDifferentialRepresentative (E := E) fOld))
    (h₁ : germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval))) =
      germ (restrictRepresentative (fun _ hx => (by exact hx.1)) Φ)) :
    ∃ c : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) E,
      c.source = univ ∧
      c '' closedBall 0 1 = (derivedNeighborhoodCell R s).space ∧
      c '' sphere 0 1 = lowerTrace R s ∧
      c '' closedBall 0 (2*ρ) ⊆ interior (derivedNeighborhoodCell R s).space ∧
      IsClosed ((derivedNeighborhoodCell R s).space \ c '' ball 0 ρ) ∧
      ∃ hAS : lowerTrace R s ⊆ ((derivedNeighborhoodCell R s).space \ c '' ball 0 ρ),
      ∃ (f : LashofRegularGerms.Germ (Parameter ⦋0⦌) E Q
          ((derivedNeighborhoodCell R s).space \ c '' ball 0 ρ))
        (H : FormalGerm (E := E) unitInterval E Q
          ((derivedNeighborhoodCell R s).space \ c '' ball 0 ρ)),
        LashofLocalGermRestriction.restrict hAS f = LashofRegularGerms.germ fOld ∧
        reparam H (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval)) =
          regularDifferential (E := E) f ∧
        reparam H (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval)) =
          restrict sdiff_subset (germ Φ) ∧ restrict hAS H = germ hOld := by
  obtain ⟨V,hAV,hfV,hhV,hΦV,hh₀,hh₁⟩ :=
    exists_old_agreement_neighborhood (fun _ hx => (by exact hx.1)) fOld Φ hOld h₀ h₁
  obtain ⟨c,hcsrc,hcball,hcsphere,_hcsmall,Ht,hcont,_hcontinv,hzero,hcell,hshell,
      ⟨K,hK,hKC,hfix⟩,⟨O,hAO,hfixO⟩⟩ :=
    DS026.topCellShellIsotopy E h4 R hR s hs hsB hcard V hAV
      (ρ/2) (half_pos hρ) (by linarith)
  have hcopen : IsOpenEmbedding (c : EuclideanSpace ℝ (Fin 4) → E) := c.isOpenEmbedding hcsrc
  have hCclosed : IsClosed (derivedNeighborhoodCell R s).space := by
    rw [← hcball]
    exact ((isCompact_closedBall _ _).image hcopen.continuous).isClosed
  have hAclosed : IsClosed (lowerTrace R s) := by
    rw [← hcsphere]
    exact ((isCompact_sphere _ _).image hcopen.continuous).isClosed
  have hSclosed : IsClosed ((derivedNeighborhoodCell R s).space \ c '' ball 0 ρ) :=
    hCclosed.sdiff (hcopen.isOpenMap _ isOpen_ball)
  have hAS : lowerTrace R s ⊆ ((derivedNeighborhoodCell R s).space \ c '' ball 0 ρ) := by
    rw [← hcball,← hcsphere]
    rintro x ⟨y,hy,rfl⟩
    refine ⟨mem_image_of_mem c (sphere_subset_closedBall hy),?_⟩
    rintro ⟨z,hz,he⟩
    have hzy : z = y := hcopen.injective he
    subst z
    have hyn : ‖y‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hy
    have hzn : ‖y‖ < ρ := mem_ball_zero_iff.mp hz
    linarith
  have hSV : MapsTo (Ht 1) ((derivedNeighborhoodCell R s).space \ c '' ball 0 ρ) V := by
    intro x hx
    apply hshell
    refine ⟨x,⟨hx.1,?_⟩,rfl⟩
    rintro ⟨y,hy,he⟩
    apply hx.2
    refine ⟨y,?_,he⟩
    exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt (by linarith))
  obtain ⟨f,H,hf,hH₀,hH₁,hH⟩ := exists_comparison_of_whole_cell_isotopy hAS
    sdiff_subset hAclosed V hAV (regularCarrier fOld hfV) Φ hΦV
    (formalCarrier hOld hhV) hh₀ hh₁ Ht hcont hzero hcell
    (fun x hx => interior_subset (hKC hx)) hfix hSV O hAO hfixO
  refine ⟨c,hcsrc,hcball,hcsphere,?_,hSclosed,hAS,f,H,hf,hH₀,hH₁,hH⟩
  rw [← hcball]
  exact LashofOriginalPuncturedTopcell.chart_closedBall_subset_interior c hcsrc (by linarith)

#print axioms exists_topcell_comparison_whole_cell_formal_input
end LashofOriginalShellComparison
