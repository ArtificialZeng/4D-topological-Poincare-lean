import IncomingAtlas
import ImmersedCapTarget

/-! Actual expanded incoming footprint; no old-saSet nullity is asserted. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualIncomingNativeCutNextSpec
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- The pure original marked cut must contract within the already constructed
ieSet inside the original complement. No supplied null-homotopy or SC premise. -/
def actualIncomingMarkedCutNullityTarget : Prop :=
  ∀ (T : LevelTree), CoreCassonTarget.NoTerminalVertices T →
    ∀ (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (β : Circle),
      ∃ H : C(I × Circle, ieSet T v),
        (∀ z, fVal T v (H (0,z)) = TorusNeighborhood.innerTorPoint T v j (z,β)) ∧
        ∀ z, H (1,z) = H (1,1)

/-- Exact existing native cap input on the SAME concrete new atlas and the
SAME marked chart. This does not retype a filling into a smaller footprint. -/
def actualIncomingNativeCutNullityTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ j : Fin (T.kinkCount 1 v),
      ∃ hsrc : NativeImmersedCap.annulus (TorusNeighborhood.collarWidth / 2) ⊆
          (ieMarkedChart T v hT j).source,
        ∀ β : Circle,
          (NativeImmersedCap.cutLoop (⊤ : TopologicalSpace.Opens (ieSet T v))
            (ieMarkedChart T v hT j) (by norm_num [TorusNeighborhood.collarWidth])
            hsrc (fun _ _ => Set.mem_univ _) β).Nullhomotopic

#print axioms actualIncomingMarkedCutNullityTarget
#print axioms actualIncomingNativeCutNullityTarget
end Poincare4D.ActualIncomingNativeCutNextSpec
