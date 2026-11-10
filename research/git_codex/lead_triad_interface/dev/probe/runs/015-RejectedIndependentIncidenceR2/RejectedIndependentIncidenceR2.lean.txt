import TriadRegularizationTargetR2
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D Poincare4D.CompactTriadInterface Poincare4D.CompactTriadInterfaceR2
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {Z : CompactTriad U}
  {D : RelativeFiltration Z} {H : HandleHomology D}
-- EXPECTED FAILURE: an independently chosen map cannot prove the canonical equation.
def rejectedCoefficientR2 (S : CanonicalSphereRecordR2 D H)
    (q : (Fin D.three → ℤ) →ₗ[ℤ] (Fin D.two → ℤ)) : CanonicalCoefficientExportR2 S where
  map := q
  canonical := rfl
