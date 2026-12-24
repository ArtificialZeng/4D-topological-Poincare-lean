import Submission.P4D.Port436
import Submission.P4D.ExtendedHoleLedger

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! One actual annular stage, including representatives and their complete
original time interval. DS059 chooses exactly one finite batch. DS058 is used
again only to retrieve its coverage proof for the identical deterministic
remainder; none of its newly existential buffer sets is used or reselected. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open scoped Simplicial ContinuousMap
open LashofFormalSpatialGerms LashofPointRelativeRepresentatives
open LashofRegularGermSSet (Parameter)
open LashofActualPerforatedCompactExtension LashofOriginalBatchRecurrenceData
namespace LashofAnnularRepresentativeStageStep

/-- Extend the finite original hole ledger by a genuine generated annular batch.
The old charts are literally retained on `Sum.inl`, the new charts are the
original full-cell charts on `Sum.inr`, and their new radii are one quarter.
The endpoint germ equalities make the resulting actual representatives directly
usable in a subsequent step. No existence of recursive stages is assumed. -/
theorem exists_annular_representative_stage_step
    {M : Type} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace.MetrizableSpace M] [ChartedSpace Euclidean4 M]
    {ι : Type} [Finite ι] (K : CompactExhaustion M) (n : ℕ)
    (old : ι → OpenPartialHomeomorph Euclidean4 M) (ρ : ι → ℝ)
    (χ : OpenPartialHomeomorph Euclidean4 M) (C₀ : Set Euclidean4) (D : Set M)
    (hD : IsClosed D)
    (hsrc : ∀ i, closedBall 0 1 ⊆ (old i).source)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i < 1/2)
    (hsep : Pairwise fun i j => Disjoint (old i '' closedBall 0 (2 * ρ i))
      (old j '' closedBall 0 (2 * ρ j)))
    (hC₀ : IsCompact C₀) (hC₀χ : C₀ ⊆ χ.source)
    (hC₀K : χ '' C₀ ⊆ interior (K (n+3)))
    (hcore : K (n+1) \ (⋃ i, old i '' ball 0 (ρ i)) ⊆ D)
    (hshell : ∀ i, old i '' (closedBall 0 1 \ ball 0 (ρ i)) ⊆ D)
    (fOld : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Euclidean4 D)
    (φ : FormalRepresentative (E := Euclidean4) (Parameter ⦋0⦌) M Euclidean4 univ)
    (hOld : FormalRepresentative (E := Euclidean4) unitInterval M Euclidean4 D)
    (h₀ : germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval))) =
      germ (regularDifferentialRepresentative (E := Euclidean4) fOld))
    (h₁ : germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval))) =
      germ (restrictRepresentative (subset_univ D) φ)) :
    let O : Set M := ⋃ i, old i '' ball 0 ((1 + 2 * ρ i)/2)
    let C : Set Euclidean4 := C₀ \ χ ⁻¹' (interior (K (n+1)) ∪ O)
    ∃ U B : Set Euclidean4,
      IsCompact C ∧ IsOpen U ∧ IsCompact B ∧ C ⊆ U ∧ U ⊆ B ∧ B ⊆ χ.source ∧
      χ '' B ⊆ interior (K (n+3)) \ (K n ∪ ⋃ i, old i '' closedBall 0 (2 * ρ i)) ∧
      ∃ (g : BufferedShellData χ D univ B C) (d : OriginalHoleFamily g)
        (f : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Euclidean4 g.carrier)
        (H : FormalRepresentative (E := Euclidean4) unitInterval M Euclidean4 g.carrier),
        StageGeometry K n old ρ C₀ g ∧
        ExactPerforatedGeometry g d ∧
        UniformlyAgree
          (H.reparam (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval)))
          (regularDifferentialRepresentative (E := Euclidean4) f) ∧
        UniformlyAgree
          (H.reparam (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval)))
          (restrictRepresentative (subset_univ g.carrier) φ) ∧
        germ (H.reparam (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval))) =
          germ (regularDifferentialRepresentative (E := Euclidean4) f) ∧
        germ (H.reparam (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval))) =
          germ (restrictRepresentative (subset_univ g.carrier) φ) ∧
        WholeOldRepresentativeAgreement fOld hOld f H := by
  dsimp only
  let C : Set Euclidean4 := C₀ \ χ ⁻¹' (interior (K (n+1)) ∪
    ⋃ i, old i '' ball 0 ((1 + 2 * ρ i)/2))
  have hdiscard : (χ '' C₀) \ (⋃ i, old i '' ball 0 (ρ i)) ⊆ D ∪ χ '' C := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hcov⟩ :=
      DS058OriginalAnnularBuffer.exists_original_annular_buffer
        K n old ρ χ C₀ D hsrc hρ hC₀ hC₀χ hC₀K hcore hshell
    exact hcov
  obtain ⟨U, B, hC, hU, hB, hCU, hUB, hBS, hplace,
      g, d, hgeom, hcmp, _hclosedCoverage, hplace2, hcross⟩ :=
    DS059CrossBatchHoles.generated_annular_batch_spec
      K n old ρ χ C₀ D hD hsrc hρ hC₀ hC₀χ hC₀K hcore hshell fOld φ hOld h₀ h₁
  obtain ⟨f, H, hzero, hone, hagree⟩ := hcmp
  refine ⟨U, B, hC, hU, hB, hCU, hUB, hBS, hplace, g, d, f, H,
    stage_geometry K n old ρ C₀ g d hsrc hρ hsep hcore hshell hdiscard hplace2 hcross,
    hgeom, hzero, hone, ?_, ?_, hagree⟩
  · exact (germ_eq_iff _ _).mpr hzero
  · exact (germ_eq_iff _ _).mpr hone

end LashofAnnularRepresentativeStageStep
