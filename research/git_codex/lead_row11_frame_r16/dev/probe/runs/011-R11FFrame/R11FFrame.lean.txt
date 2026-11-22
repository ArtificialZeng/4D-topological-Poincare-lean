import R11FLeaves

namespace Poincare4D.R11F

open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open OriginalCountableMorseDecomposition
open Section10Skeleton
open Poincare4D.H2R5 (BlueprintR21)
open Poincare4D.H3 Poincare4D.H456

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {Q : JointExportR4 B} (Pk : PackageR4 B Q) (Ho : H4OutputR4 Pk)

/-- Row 11 and its H5 assembly, for one actual choice of H3/H4 data.
The extension is indexed by the chosen marked disks; the belts are indexed
by those same extended motions. -/
theorem h5TargetAtR4_of_leaves (d : SelectedDisks Pk Ho)
    (m : CompatibleExtensions Pk Ho d) (h : finalBeltsLeaf Pk Ho m.b.side m.x.side) :
    H5TargetAtR4 Pk.toR3 Ho := by
  obtain ⟨L, hEmb, hLevel, hPairs⟩ := h
  exact h5_assemblyR4 m.b.side m.x.side L hEmb hLevel hPairs

end Poincare4D.R11F
