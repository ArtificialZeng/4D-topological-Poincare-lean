import RoundingContainmentMain
import OriginalDiskSourceMain

/-! # CL-RESUME-C3-TERMINAL-NEGATIVE-BOUNDARY: frozen target

The setting is the SAME original native `ieFamily T (parent w)`, for arbitrary `T`, `w` with parent kink sign `true`.
The ACTUAL truncated original boundary is the literal `truncC3Map` on the terminal time `t₁ = 1/4` of the ORIGINAL
track, at the ORIGINAL negative `radialSource`. It is no replacement map.

1. **Readout.** For EVERY `r ∈ Ioo (31/256) (33/256)`:
   - the point `negativePhysical (t₁, r) + readoutShift T w` lies in the source of root's ONE chart `readoutIndex`
     (proved, with no membership premise);
   - the boundary is `fMap` of that chart there;
   - the ACTUAL inverse of the SAME chart `lChartDiffeo` reads it back.
2. **One-sided derivatives at `r = 1/8`** of the physical curve `r ↦ negativePhysical (t₁, r)`:
   - on `Iic (1/8)`: `(3/32, 3/32)`;
   - on `Ici (1/8)`: `(0, -(5/4) i)`.
   Hence it is NOT `DifferentiableAt`. And the ORIGINAL native boundary curve `terminalBoundary T w : ℝ → ieSet` is NOT
   `MDifferentiableAt 𝓘(ℝ, ℝ) JFour` at `1/8`.
3. **Gluing.**
   - The baseline `f` exists: root's `originalDiskSourceTarget_holds`, continuous, with the full gluing identity.
   - For ANY `f` with the original full gluing identity, `f (originalDiskGluing (terminalSource r)) = terminalBoundary r`.
     So the composite along that boundary source is again NOT `MDifferentiableAt` at `1/8`.
   - Consequently a future replacement with a smooth boundary there cannot satisfy the full original gluing identity.

NOT claimed: that the original theorem is false, or that global smoothing is impossible. Nothing is said about any
controlled boundary replacement, general smoothing, Whitney or DET. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3TerminalNegativeBoundary
open Set Metric Topology unitInterval
open scoped Manifold
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualThirdCoreTrack (radialSource)
open ActualTruncatedThirdCoreIncidence (TruncatedC3Source truncC3Map t₁)
open ThreeStageSmoothAtlas (lChartedSpace lIsManifold lChartDiffeo)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily fSrc fMap)
open ManifoldRelativeImmersion (JFour)
open ActualC3NegativeNativeReadout (negativePhysical readoutIndex readoutShift)
open ActualOriginalC3TransverseAssembly (OriginalExpandedDisk originalDiskGluing)

theorem t₁_mem : t₁ ∈ I := ⟨by norm_num [t₁], by norm_num [t₁]⟩

/-- The terminal source point of the ORIGINAL truncated track, at the ORIGINAL negative radial source. -/
def terminalSource (T : LevelTree) (w : Vertex T 2) (r : ℝ) : TruncatedC3Source T w t₁ :=
  Sum.inr ⟨(⟨t₁, t₁_mem⟩, radialSource (T.kinkCount 2 w) true r), le_rfl⟩

/-- The ACTUAL truncated original boundary: the literal `truncC3Map` there. -/
def terminalBoundary (T : LevelTree) (w : Vertex T 2) (r : ℝ) : ieSet T (T.children 1 w).1 :=
  truncC3Map T w (terminalSource T w r)

/-- **The frozen target.** -/
def terminalNegativeBoundaryTarget : Prop :=
  -- 1. exact native readout and the actual chart inverse
  (∀ (T : LevelTree) (w : Vertex T 2) (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    ∀ r ∈ Ioo (31/256 : ℝ) (33/256),
      ∃ h : negativePhysical (t₁, r) + readoutShift T w ∈ fSrc T (T.children 1 w).1 (readoutIndex T w hk),
        terminalBoundary T w r = fMap T (T.children 1 w).1 (readoutIndex T w hk) ⟨negativePhysical (t₁, r) + readoutShift T w, h⟩ ∧
        (lChartDiffeo (ieFamily T (T.children 1 w).1) (readoutIndex T w hk)).toPartialEquiv.symm (terminalBoundary T w r) =
          negativePhysical (t₁, r) + readoutShift T w) ∧
  -- 2. one-sided derivatives of the physical curve, and non-differentiability
  HasDerivWithinAt (fun r : ℝ => negativePhysical (t₁, r)) ((3/32 : ℂ), (3/32 : ℂ)) (Iic (1/8)) (1/8) ∧
  HasDerivWithinAt (fun r : ℝ => negativePhysical (t₁, r)) ((0 : ℂ), -(5/4 : ℂ) * Complex.I) (Ici (1/8)) (1/8) ∧
  ¬ DifferentiableAt ℝ (fun r : ℝ => negativePhysical (t₁, r)) (1/8) ∧
  (∀ (T : LevelTree) (w : Vertex T 2), T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true →
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    ¬ MDifferentiableAt 𝓘(ℝ, ℝ) JFour (terminalBoundary T w) (1/8)) ∧
  -- 3. the original gluing identity forces this boundary
  (∀ (T : LevelTree) (w : Vertex T 2),
    (∃ f : OriginalExpandedDisk T w → ieSet T (T.children 1 w).1,
      Continuous f ∧ ∀ x, f (originalDiskGluing T w x) = truncC3Map T w x) ∧
    ∀ f : OriginalExpandedDisk T w → ieSet T (T.children 1 w).1,
      (∀ x, f (originalDiskGluing T w x) = truncC3Map T w x) →
      (∀ r : ℝ, f (originalDiskGluing T w (terminalSource T w r)) = terminalBoundary T w r) ∧
      (T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true →
        letI := lChartedSpace (ieFamily T (T.children 1 w).1)
        ¬ MDifferentiableAt 𝓘(ℝ, ℝ) JFour (fun r : ℝ => f (originalDiskGluing T w (terminalSource T w r))) (1/8)))

/-- The frozen literal raw consumer. -/
theorem terminalNegativeBoundaryExactRaw (h : terminalNegativeBoundaryTarget) : terminalNegativeBoundaryTarget := h

end Poincare4D.ActualC3TerminalNegativeBoundary
#print axioms Poincare4D.ActualC3TerminalNegativeBoundary.terminalNegativeBoundaryExactRaw
