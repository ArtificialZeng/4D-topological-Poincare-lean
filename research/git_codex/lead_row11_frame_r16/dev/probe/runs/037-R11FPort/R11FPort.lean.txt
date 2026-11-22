import R11FFrameR2

noncomputable section

namespace Poincare4D.R11F.R2

open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open OriginalCountableMorseDecomposition
open Section10Skeleton H2R5Port H2R5PortBridge
open Poincare4D.H2R5 (BlueprintR21)
open Poincare4D.H3 Poincare4D.H45 Poincare4D.H456

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {Q : JointExportR4 B} {Pk : PackageR4 B Q} {Ho : H4OutputR4 Pk}
  (I : H5Output Pk Ho)

def H5Output.motion : PrescribedMotionR3 Ho.H where
  Bformula := fun i j => motionOf (I.b.Bmove i) (Ho.H.Bchosen i j).returned.chart
  Xformula := I.x.formula
  Bstart := fun i _ _ => (I.b.Bmove i).initial _
  Xstart := I.x.start

variable
  (hs : ∀ i, (I.b.Bmove i).support ⊆ ⋃ j, (Ho.H.Bchosen i j).tube.box.target)
  (hb : ∀ i t x, x ∈ Section10SkeletonR2.boundaryCarrierR2 (Pk.toR3.T.Nsmooth i 7) →
    (I.b.Bmove i).map t x = x)
  (hl : ∀ i t, (I.b.Bmove i).map t '' (Pk.toR3.T.N i 7) = Pk.toR3.T.N i 7)

/-- The old complex port reads the same actions and needs no sheet fixation.
The extra whole-motion conditions remain parameters of the old interface. -/
def H5Output.toPortComplex :
    WhitneyActionR3 (Pk.toR3.N.toLegacy Pk.toR3.X) Ho.H I.motion where
  Bmove := I.b.Bmove
  Xmove := I.x.Xmove
  Bsupport := hs
  Xsupport := I.x.support
  local_supports := I.x.local_supports
  Bboundary := hb
  Xboundary := I.x.boundary
  Blevel := hl
  Xlevel := I.x.level
  Bcoordinate_action := fun _ _ _ _ => rfl
  Xcoordinate_action := I.x.action
  offB := I.b.offB
  delta := by
    intro i k a
    rcases a with a | (a | a) <;> exact I.x.delta i k _

include hs hb hl in
theorem H5Output.portH5 (D : RemainingGeometryR3 R)
    (hw : D.whitney_formula O.ends B.core (Pk.toR3.T.withPostPass Pk.toR3.X)
      Pk.toR3.J.toLegacy Ho.H I.motion) :
    H5TargetR3 R D (Pk.toR3.N.toLegacy Pk.toR3.X) Ho.H :=
  ⟨I.motion,hw,⟨I.toPortComplex hs hb hl⟩⟩

theorem H5Output.port_removed_zero :
    (I.toPortComplex hs hb hl).removed 0 = ∅ :=
  H3.RevH3R4Initial.port_removed_empty Q.cellular (I.toPortComplex hs hb hl)

end Poincare4D.R11F.R2
