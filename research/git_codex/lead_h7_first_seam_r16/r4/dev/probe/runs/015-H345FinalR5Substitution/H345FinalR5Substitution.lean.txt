import H345SelectedR4
import H3XFinalR5Port

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContDiff Manifold
namespace Poincare4D.H345.R4

open OriginalCountableMorseDecomposition Section10Skeleton H2R5PortBridge H2F H3X

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U} {labels : Diagram106Labels}
  (I : AnchoredH3Input seed labels) (T : RawMiddle I.read.blueprint.core)

def finalPhaseTypes : H3LeafTypes I T where
  Middle := CanonicalMiddleR5 I T
  middleRead := CanonicalMiddleR5.toMiddleAtR5
  Pass := CanonicalPassR5 I T
  passRead := fun _ => CanonicalPassR5.toPassAtR5
  Towers := fun a p => ULift.{1} (CanonicalTowersR5 I T a p)
  towersRead := fun a p d => ⟨d.down.X, requestFamilyOfR5 I T a p d.down,
    h3dCertOfR5 I T a p d.down⟩

example (p : CanonicalPackageR5 I T) :
    (SelectedPhases.toAccepted I T (K := finalPhaseTypes I T)
      ⟨p.middle, p.ident, p.pass, ⟨p.towers⟩⟩) = p.toAccepted I T := rfl

end Poincare4D.H345.R4
