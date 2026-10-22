import IncomingNativeCutTarget
import LongitudeIncomingNullity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualIncomingNativeCutNextSpec
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSameSeamMeridianNextSpec ActualPureMarkedCutNextSpec ActualIncomingLongitudeRange

/-- Literal inclusion of the ACTUAL explicit incoming footprint in the proven
native atlas. No contraction is coerced to the smaller old seam footprint. -/
def footprintIntoAtlas (T : LevelTree) (v : Vertex T 1) :
    C(explicitIncomingFootprint T v,ieSet T v) :=
  ⟨fun x=>⟨x.val,footprint_sub T v x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- Actual C4 hole contraction, now inside the concrete native atlas, with its
same original quotient value. The stronger old-saSet result remains unchanged. -/
theorem original_hole_nullity_in_ie (T : LevelTree)
    (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1)
    (a : FiniteKinkPorts.Label (T.kinkCount 1 v)) :
    ∃ H : C(I×loopCircle,ieSet T v),
      (∀ θ,fVal T v (H (0,θ))=(holeLoop T v a θ).val) ∧
      ∀ θ,H (1,θ)=H (1,0) := by
  obtain ⟨H,h0,h1⟩ := originalHoleNullityInSeamTarget_holds T hT v a
  let F : C(saSet T v,ieSet T v) :=
    ⟨fun x=>⟨x.val,Or.inl x.property⟩,continuous_subtype_val.subtype_mk _⟩
  exact ⟨F.comp H,h0,fun θ=>congrArg F (h1 θ)⟩

/-- The actual new corrected-parallel contraction lands in ieSet through the
proved footprint inclusion. No successful nullity or simply-connected premise. -/
theorem original_corrected_parallel_nullity_in_ie (T : LevelTree)
    (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1) (θ₀ : loopCircle) :
    ∃ H : C(I×loopCircle,ieSet T v),
      (∀ θ,fVal T v (H (0,θ))=(correctedParallelLoop T v θ₀ θ).val) ∧
      ∀ θ,H (1,θ)=H (1,0) := by
  obtain ⟨H,h0,h1⟩ := originalCorrectedParallelIncomingNullityTarget_holds T hT v θ₀
  exact ⟨(footprintIntoAtlas T v).comp H,h0,
    fun θ=>congrArg (footprintIntoAtlas T v) (h1 θ)⟩

/-- Genuine original parent longitude contraction in the SAME native footprint,
for precisely the original strict finite SDR times. -/
theorem original_longitude_nullity_in_ie (T : LevelTree)
    (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1) (s : I)
    (hs0 : 0<(s:ℝ)) (hs1 : (s:ℝ)<1) :
    ∃ H : C(I×loopCircle,ieSet T v),
      (∀ θ,fVal T v (H (0,θ))=longitudeAt T v s θ) ∧
      ∀ θ,H (1,θ)=H (1,0) := by
  obtain ⟨H,h0,h1⟩ := originalLongitudeIncomingNullityTarget_holds T hT v s hs0 hs1
  exact ⟨(footprintIntoAtlas T v).comp H,h0,
    fun θ=>congrArg (footprintIntoAtlas T v) (h1 θ)⟩

#print axioms footprintIntoAtlas
#print axioms original_hole_nullity_in_ie
#print axioms original_corrected_parallel_nullity_in_ie
#print axioms original_longitude_nullity_in_ie
end Poincare4D.ActualIncomingNativeCutNextSpec
