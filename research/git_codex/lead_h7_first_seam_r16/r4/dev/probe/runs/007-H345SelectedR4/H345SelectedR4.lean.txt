import H3XStatementsR5

/-! H2 export checks and the selected H3 phases on one anchored layout.
The data types of the three phases can be refined independently. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContDiff Manifold
namespace Poincare4D.H345.R4

open OriginalCountableMorseDecomposition Section10Skeleton
open H1.Handle.H1F H2F H2R5 H2R5PortBridge H3 H3X

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U} {labels : Diagram106Labels} {O : AnchoredOutput seed}

structure ExportChecks {C : H2Read O labels} (J : R3.ExportDraft C.blueprint) : Prop where
  middle : MiddleLeaf C.blueprint
  support : R3.SupportLeaf J
  orbits : R3.OrbitsLeaf J

def exportInput (C : H2Read O labels) (J : R3.ExportDraft C.blueprint)
    (h : ExportChecks (C := C) J) : AnchoredH3Input seed labels :=
  ⟨O, C, J, h.middle, h.support, h.orbits⟩

variable (I : AnchoredH3Input seed labels) (T : RawMiddle I.read.blueprint.core)

structure H3LeafTypes where
  Middle : Type 1
  middleRead : Middle → MiddleAtR5 I T
  Pass : Middle → Type 1
  passRead : ∀ a, Pass a → PassAtR5 I T (middleRead a)
  Towers : ∀ a, Pass a → Type 1
  towersRead : ∀ a p, Towers a p → TowersAtR5 I T (middleRead a) (passRead a p)

def acceptedH3LeafTypes : H3LeafTypes I T where
  Middle := MiddleAtR5 I T
  middleRead := id
  Pass := PassAtR5 I T
  passRead := fun _ => id
  Towers := fun a p => ULift.{1} (TowersAtR5 I T a p)
  towersRead := fun _ _ d => d.down

structure SelectedPhases (K : H3LeafTypes I T) where
  middle : K.Middle
  ident : IdentOnR5 I T (K.middleRead middle)
  pass : K.Pass middle
  towers : K.Towers middle pass

def SelectedPhases.toAccepted {K : H3LeafTypes I T} (p : SelectedPhases I T K) :
    PackageAtR5 I T :=
  ⟨K.middleRead p.middle, p.ident, K.passRead p.middle p.pass, K.towersRead p.middle p.pass p.towers⟩

theorem selectedNonsingularity {K : H3LeafTypes I T} (p : SelectedPhases I T K) :
    AugmentedNonsingular T :=
  nonsingular_of_ident_on I T (K.middleRead p.middle) p.ident

def H3Family (seed : OriginalRealization U) (labels : Diagram106Labels) :=
  ∀ (I : AnchoredH3Input seed labels) (T : RawMiddle I.read.blueprint.core), H3LeafTypes I T

end Poincare4D.H345.R4
