import ExplicitIncomingAtlasTarget

/-! Original range-controlled producers independent of the ongoing incoming
atlas. No parent meridian contraction or desired filling is a premise. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualPureMarkedCutNextSpec
open Set Metric Topology unitInterval Function
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Plane)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteKinkPorts (Label)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion)
open ThreeStageMeridian ThreeStageSmoothAtlas
open ActualCassonMarkedNullityNextSpec ActualSameSeamMeridianNextSpec

/-- Literal value in the SAME original quotient. The footprint was frozen by
the incoming-atlas contract before this task; it is not an existential filling range. -/
def incomingVal (T : LevelTree) (v : Vertex T 1)
    (x : explicitIncomingFootprint T v) : BlockUnion T := x.val.val

/-- First true geometric leaf. Every ORIGINAL field-pushoff hole loop contracts
inside the already proved saSet. Construct a strict-interior radius interpolation
ending on the original inner torus, then consume its signed child-line contraction. -/
def originalHoleNullityInSeamTarget : Prop :=
  ∀ (T : LevelTree), CoreCassonTarget.NoTerminalVertices T →
    ∀ (v : Vertex T 1) (a : Label (T.kinkCount 1 v)),
      ∃ H : C(I × loopCircle, saSet T v),
        (∀ θ, saVal T v (H (0, θ)) = (holeLoop T v a θ).val) ∧
        ∀ θ, H (1, θ) = H (1, 0)

/-- Rebuild the actual corrected parallel filling in the EXPLICIT finite
incoming footprint, using original outer field-pushoff and seam, and the hole
fillings from the preceding geometric leaf. No opaque old filling is retyped. -/
def originalCorrectedParallelIncomingNullityTarget : Prop :=
  ∀ (T : LevelTree), CoreCassonTarget.NoTerminalVertices T →
    ∀ (v : Vertex T 1) (θ₀ : loopCircle),
      ∃ H : C(I × loopCircle, explicitIncomingFootprint T v),
        (∀ θ, incomingVal T v (H (0, θ)) = (correctedParallelLoop T v θ₀ θ).val) ∧
        ∀ θ, H (1, θ) = H (1, 0)

/-- Actual descended parent longitude, at every original positive finite SDR
time s<1, contracts in the same explicitly covered footprint. This is an input
to the later original parent commutator argument, not parent-meridian nullity. -/
def originalLongitudeIncomingNullityTarget : Prop :=
  ∀ (T : LevelTree), CoreCassonTarget.NoTerminalVertices T →
    ∀ (v : Vertex T 1) (s : I), 0 < (s:ℝ) → (s:ℝ) < 1 →
      ∃ H : C(I × loopCircle, explicitIncomingFootprint T v),
        (∀ θ, incomingVal T v (H (0, θ)) = longitudeAt T v s θ) ∧
        ∀ θ, H (1, θ) = H (1, 0)

#print axioms originalHoleNullityInSeamTarget
#print axioms originalCorrectedParallelIncomingNullityTarget
#print axioms originalLongitudeIncomingNullityTarget
#check @interiorChildLineNullity_holds
#check @ActualSeamAtlasNullityDispatch.pushOffInterior_holds
#check @longitudeAt_zero
#check @longitudeAt_mem
#check @ThreeStageMeridian.track_props
end Poincare4D.ActualPureMarkedCutNextSpec
