import Submission.P4D.Port436
import Submission.P4D.RelativeAgree
import Submission.P4D.Contract

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Function Metric
open Classical
open LashofFormalSpatialGerms
open PunctureSmoothing PunctureSmoothing.Microbundle
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyDerivedHandlePair
open LashofTopCellShellIsotopyContract

namespace DS027

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [TopologicalSpace P]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]

/-- **DS-027 final assembly**: from the original DS026 inputs and a formal datum on the actual
derived cell, select the actual DS026 chart and isotopy and return them together with the
pulled-back formal representative, the time-zero agreement, the whole-trace relative agreement,
and the original endpoint shell inclusion. -/
theorem ds027_final
    (h4 : Module.finrank ℝ E = 4)
    (R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 4 R)
    (s : Finset E) (hs : s ∈ R.faces) (hsB : s ∉ (boundaryComplex 4 R).faces)
    (hcard : s.card = 5)
    (V : TopologicalSpace.Opens E) (htrace : lowerTrace R s ⊆ V)
    (ρ : ℝ) (hρ : 0 < ρ) (hρhalf : ρ < 1 / 2)
    (F : FormalRepresentative (E := E) P E Q ((derivedNeighborhoodCell R s).space)) :
    ∃ (c : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) E) (Ht : unitInterval → E ≃ₜ E)
      (K : Set E) (O : TopologicalSpace.Opens E), c.source = univ ∧
      c '' closedBall 0 1 = (derivedNeighborhoodCell R s).space ∧
      c '' sphere 0 1 = lowerTrace R s ∧
      c '' closedBall 0 (2 * ρ) ⊆ interior (derivedNeighborhoodCell R s).space ∧
      Continuous (fun z : unitInterval × E => Ht z.1 z.2) ∧
      Continuous (fun z : unitInterval × E => (Ht z.1).symm z.2) ∧
      Ht 0 = Homeomorph.refl E ∧
      (∀ t, Ht t '' (derivedNeighborhoodCell R s).space =
        (derivedNeighborhoodCell R s).space) ∧
      Ht 1 '' ((derivedNeighborhoodCell R s).space \ c '' closedBall 0 ρ) ⊆ V ∧
      IsCompact K ∧ K ⊆ interior (derivedNeighborhoodCell R s).space ∧
      (∀ t x, x ∉ K → Ht t x = x) ∧
      lowerTrace R s ⊆ O ∧ (∀ t x, x ∈ O → Ht t x = x) ∧
      ∃ (hAX : lowerTrace R s ⊆ (derivedNeighborhoodCell R s).space)
        (G : FormalRepresentative (E := E) (P × unitInterval) E Q
          ((derivedNeighborhoodCell R s).space)),
        G.domain = F.domain ∧
        UniformlyAgree (G.reparam (atZero (P := P))) F ∧
        UniformlyAgree (restrictRepresentative hAX G)
          ((restrictRepresentative hAX F).reparam (forgetTime (P := P))) := by
  -- call the actual DS026 original-input theorem
  obtain ⟨c, hcsrc, hcball, hcsphere, hc2ρ, Ht, hcont, hcontinv, h0, hcell, hshell,
    ⟨K, hK, hKsub, hfix⟩, ⟨O, htraceO, hfixO⟩⟩ :=
    DS026.topCellShellIsotopy E h4 R hR s hs hsB hcard V htrace ρ hρ hρhalf
  refine ⟨c, Ht, K, O, hcsrc, hcball, hcsphere, hc2ρ, hcont, hcontinv, h0, hcell, hshell,
    hK, hKsub, hfix, htraceO, hfixO, ?_⟩
  -- the trace lies in the cell
  have hAX : lowerTrace R s ⊆ (derivedNeighborhoodCell R s).space := by
    rw [← hcsphere, ← hcball]
    exact image_mono sphere_subset_closedBall
  have hCU : (derivedNeighborhoodCell R s).space ⊆ F.domain := F.contains
  have hKC : K ⊆ (derivedNeighborhoodCell R s).space := fun x hx => interior_subset (hKsub hx)
  exact ⟨hAX, Gdef (M := E) (C := (derivedNeighborhoodCell R s).space)
    (X := (derivedNeighborhoodCell R s).space) (F := F) hCU hKC hcont hcell hfix, rfl,
    UniformlyAgree.symm (Gdef_reparam_zero_agree (F := F) (M := E)
      (C := (derivedNeighborhoodCell R s).space) (X := (derivedNeighborhoodCell R s).space)
      hCU hKC hcont h0 hcell hfix),
    Gdef_relative_agree (F := F) (M := E) (C := (derivedNeighborhoodCell R s).space)
      (X := (derivedNeighborhoodCell R s).space) (A := lowerTrace R s)
      hCU hKC hcont hcell hfix hAX htraceO hfixO⟩

end DS027
