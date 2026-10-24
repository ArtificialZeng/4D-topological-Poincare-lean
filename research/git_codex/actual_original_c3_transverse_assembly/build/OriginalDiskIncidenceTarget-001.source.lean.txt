import OriginalDiskSourceMain

/-! Real consumer: the ORIGINAL torus has one parameterized intersection with
an actual closed-disk source for the glued original C3. The original map on both
pieces is retained pointwise, not replaced by a convenient smooth disk. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalC3TransverseAssembly
open Set Metric Function Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualTruncatedThirdCoreIncidence (TruncatedC3Source truncC3Map t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualPhaseLiftCompression ActualThirdCoreTrack

def originalDiskIncidenceTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    let negative := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
    ∃ f : OriginalExpandedDisk T w → ieSet T (T.children 1 w).1,
      Continuous f ∧
      (∀ x, f (originalDiskGluing T w x) = truncC3Map T w x) ∧
      range f = range (truncC3Map T w) ∧
      OriginalSingleTorusIncidence (ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2)
        (crossingAngles negative).1 (-(crossingAngles negative).2) f
        (originalDiskGluing T w (originalHit T w))

end Poincare4D.ActualOriginalC3TransverseAssembly
#print Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskIncidenceTarget
