import TriadRegularizationTargetR2
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D Poincare4D.CompactTriadInterface Poincare4D.CompactTriadInterfaceR2
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {Z : CompactTriad U}
  {D : RelativeFiltration Z} {H : HandleHomology D}
-- EXPECTED FAILURE: boundary is a derived method, not a structure field.
def rejectedEraseR2 (S : CanonicalSphereRecordR2 D H) : CanonicalSphereRecordR2 D H :=
  {S with boundary := 0}
