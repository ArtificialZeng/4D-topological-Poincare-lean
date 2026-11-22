import H3XStatementsR5

/-! The revised package can feed the already built R2 H4 and H5 consumer types.
Actual producers of these fields remain separate. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X

open OriginalCountableMorseDecomposition Section10Skeleton H2F H2R5 H2R5PortBridge H345

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U} {labels : Diagram106Labels}

structure MasterPortOnR5 (I : AnchoredH3Input seed labels) (T : RawMiddle I.read.blueprint.core) where
  h3 : PackageAtR5 I T
  casson : CassonExtensionAtR5 I T h3
  h4 : R2.H4Read (h3.toR3 I T)
  h5 : R2.H5Read (h3.toR3 I T) h4

def MasterPortOnR5.live {I : AnchoredH3Input seed labels} {T : RawMiddle I.read.blueprint.core}
    (p : MasterPortOnR5 I T) : R2.Action (p.h3.toR3 I T) p.h4 :=
  ⟨p.h5, p.casson, I.cellular⟩

#print axioms MasterPortOnR5.live
end Poincare4D.H3X
