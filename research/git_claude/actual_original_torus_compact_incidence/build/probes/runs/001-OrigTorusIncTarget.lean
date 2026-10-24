import OriginalDiskIncidenceTarget

/-! # CL-RESUME-ORIGINAL-TORUS-COMPACT-INCIDENCE: frozen raw target

Freedman 1982, Lemma 4.2, p. 388: the ORIGINAL marked torus meets the original C3 exactly once. This target supplies the
compact and open controls that the controlled-smoothing consumers need. It concerns the WHOLE marked torus and both
signs, and it holds for ANY global complex-source `F` whose literal original gluing values are `truncC3Map`, so it
applies to root's global extension. No incidence, compactness or avoidance conclusion is supplied.

- `c = ieMarkedChart T v hT j`;
- `K = OriginalExpandedDisk T w`, the complex closed ball;
- `z0` is the complex value of `originalDiskGluing T w (originalHit T w)`;
- `E = c '' {p | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1}`.

To prove:
1. `IsCompact E`, `IsClosed E` and `z0 ∈ K`.
2. For every `F : ℂ → ieSet T v` with `∀ x, F (originalDiskGluing T w x) = truncC3Map T w x`:
   - `∀ z ∈ K, F z ∈ E ↔ z = z0`;
   - the FULL `OriginalSingleTorusIncidence` of `F` restricted to the SAME `OriginalExpandedDisk`, at the SAME
     `originalHit`, with the original `crossingAngles` (parameter uniqueness);
   - for every open `V ∋ z0`: `IsCompact (K \ V)`, `IsOpen Eᶜ` and `MapsTo F (K \ V) Eᶜ`.

NOT claimed: Whitney/DET, the full algebraic dual, the theorem. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalTorusCompactIncidence
open Set Metric Function Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualTruncatedThirdCoreIncidence (truncC3Map)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualPhaseLiftCompression ActualThirdCoreTrack
open ActualOriginalC3TransverseAssembly (OriginalExpandedDisk originalDiskGluing originalHit)

/-- The WHOLE marked torus in the marked chart's model: both norms equal to one. -/
def unitTorus : Set (ℂ × ℂ) := {p | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1}

/-- **The frozen raw target.** -/
def torusCompactIncidenceTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    IsCompact ((ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2).toPartialEquiv '' unitTorus) ∧
    IsClosed ((ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2).toPartialEquiv '' unitTorus) ∧
    ((originalDiskGluing T w (originalHit T w) : ℂ) ∈ (OriginalExpandedDisk T w : Set ℂ)) ∧
    ∀ F : ℂ → ieSet T (T.children 1 w).1,
      (∀ x, F (originalDiskGluing T w x : ℂ) = truncC3Map T w x) →
      (∀ z ∈ (OriginalExpandedDisk T w : Set ℂ),
        F z ∈ (ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2).toPartialEquiv '' unitTorus ↔
          z = (originalDiskGluing T w (originalHit T w) : ℂ)) ∧
      OriginalSingleTorusIncidence (ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2)
        (crossingAngles (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)).1
        (-(crossingAngles (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)).2)
        (fun y : OriginalExpandedDisk T w => F (y : ℂ)) (originalDiskGluing T w (originalHit T w)) ∧
      ∀ V : Set ℂ, IsOpen V → (originalDiskGluing T w (originalHit T w) : ℂ) ∈ V →
        IsCompact ((OriginalExpandedDisk T w : Set ℂ) \ V) ∧
        IsOpen ((ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2).toPartialEquiv '' unitTorus)ᶜ ∧
        MapsTo F ((OriginalExpandedDisk T w : Set ℂ) \ V)
          ((ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2).toPartialEquiv '' unitTorus)ᶜ

/-- The frozen literal raw consumer. -/
theorem torusCompactIncidenceExactRaw (h : torusCompactIncidenceTarget) : torusCompactIncidenceTarget := h

end Poincare4D.ActualOriginalTorusCompactIncidence
#print axioms Poincare4D.ActualOriginalTorusCompactIncidence.torusCompactIncidenceExactRaw
