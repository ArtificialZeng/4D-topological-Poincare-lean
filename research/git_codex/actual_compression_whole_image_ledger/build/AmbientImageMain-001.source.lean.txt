import AnnulusNeighborhood
import ControlledImageMain

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualCompressionWholeImage
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- Compactness of the ORIGINAL torus selects the collar radius, then exactly
one controlled sphere is constructed. No identification of separate witnesses. -/
theorem ambientWholeImageTarget_holds : ambientWholeImageTarget := by
  intro T hT v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j β δ hδ hδπ U hU hTU
  obtain ⟨ρ,hρ,_hsrc,himage⟩:=original_annulus_in_ambient_neighborhood T hT v j U hU hTU
  obtain ⟨d,ε,a,b,θ,ell,hε,hεR,_hερ,ha,hab,hbh,hd,hs,hsi,hln,hun,hledger,hpair,hout⟩:=
    controlledWholeImageTarget_holds T hT v j β δ ρ hδ hδπ hρ
  refine ⟨d,ε,a,b,θ,ell,hε,hεR,ha,hab,hbh,hd,hs,hsi,hln,hun,?_,hpair,?_⟩
  · intro p
    rcases hledger p with hc|⟨z,hz,_hzsrc,he⟩
    · exact Or.inl hc
    · exact Or.inr (himage ⟨z,hz,he.symm⟩)
  · intro p hp
    exact hout p (fun hz=>hp (himage hz))

theorem ambient_exact_consumer : ambientWholeImageTarget :=
  ambientExactRaw ambientWholeImageTarget_holds

end Poincare4D.ActualCompressionWholeImage
#print axioms Poincare4D.ActualCompressionWholeImage.ambientWholeImageTarget_holds
