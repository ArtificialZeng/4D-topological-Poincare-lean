import Poincare4D.Freedman.Casson.FiniteCancellation.FinitePairFromSphere
import Poincare4D.Freedman.Casson.FiniteCancellation.ActualTorusStandardization

/-! Actual finite one-kink filling as a standard compact two-handle pair.
The entire original corrected retained torus is retained, including its rim. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonFiniteStandardPair
open Set Metric Topology
open CassonStandardHandle

/-- A sign-only theorem about the SAME original finite filling. No ball,
spanning disk, framing comparison or ambient homeomorphism is an input. -/
theorem exists_actual_finite_standard_pair (sign:Fin 1→Bool) :
    ∃H:FiniteSingleCancellation.Filled sign≃ₜ(Disk×Disk),
      H '' range (correctedInclusion sign)=range standardAttaching := by
  obtain ⟨B,hB⟩:=CassonTorusPair.exists_actual_torus_standardization sign
    canonicalRadius_pos canonicalRadius_lt_one
  exact finite_pair_of_sphere_standardization sign B (fun p=>by
    simpa only [standardTorusParameters,CassonTorusPair.standardNormal] using hB p)

end Poincare4D.CassonFiniteStandardPair
