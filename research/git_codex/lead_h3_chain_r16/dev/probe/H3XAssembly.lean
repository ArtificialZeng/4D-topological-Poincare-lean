import H3XPostPass
import H3XTowerLeaves

/-! One anchored witness throughout. The outstanding geometric inputs are named
and are retained by type until the matched H4/H5 consumers are supplied. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X

open OriginalCountableMorseDecomposition Section10Skeleton
open H1 H1.Handle.H1F H2F H2R5 H2R5PortBridge H3

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1Output R} {B : BlueprintR21 O}
  {T : RawMiddle B.core} {N : PassNormalization T} {C : PostPassConfiguration N}

/-- C3 selects one complete re-export. C4 is the geometry of those very sheets. -/
structure SelectedPass (a : H3aCertificateR3 T) (f : PassBasis T) where
  presentation : PresentationFamily f
  geometry : PostPassGeometry a (normalizePresentation f presentation)

def SelectedPass.normalization {a : H3aCertificateR3 T} {f : PassBasis T}
    (P₀ : SelectedPass a f) : PassNormalization T :=
  normalizePresentation f P₀.presentation

def SelectedPass.configuration {a : H3aCertificateR3 T} {f : PassBasis T}
    (P₀ : SelectedPass a f) : PostPassConfiguration P₀.normalization :=
  P₀.geometry.configuration

/-- D2–D7. All geometric fields are attached to the selected pass. -/
structure TowerPhase (F : FlowExportR3 B) (a : H3aCertificateR3 T)
    (N : PassNormalization T) (C : PostPassConfiguration N) where
  excess : ExcessTowerFamily N C
  Xframe : XFrames excess
  Bframe : BFrames T
  levels : RequestLevelLeaves F T (postPassTowers excess Xframe)
  plus : PlusCollarLeaves F a (requests_of_levels Bframe levels)
  minus : MinusCollarLeaves F a (postPassTowers excess Xframe)
  clearance : XClearanceLeaves a (postPassTowers excess Xframe)

variable {seed : OriginalRealization U} {labels : Diagram106Labels}
  (I : AnchoredH3Input seed labels) (T₀ : RawMiddle I.read.blueprint.core)
  (a : H3aCertificateR3 T₀)

def middleProducer_of_named (middle : MiddleProvenanceLeaves I.draft.flow a) :
    MiddleAtR5 I T₀ :=
  ⟨a, middleProvenance_of_named I.draft.flow a middle⟩

def BRequestLevelR5 : Prop :=
  ∀ i (_j : Fin (T₀.Bconstructed i).count),
    (∀ x y : T₀.BthreadLevel i, I.draft.flow.flow.height x.val = I.draft.flow.flow.height y.val) ∧
    ∀ x y : T₀.N i 7, I.draft.flow.flow.height x.val = I.draft.flow.flow.height y.val

def XRequestLevelR5 (N : PassNormalization T₀) (C : PostPassConfiguration N) : Prop :=
  ∀ i (e : IntersectionEvent N i), Excess C e →
    ∀ x y : T₀.M2 i, I.draft.flow.flow.height x.val = I.draft.flow.flow.height y.val

def requestLevels_on_selected {N₀ : PassNormalization T₀} {C₀ : PostPassConfiguration N₀}
    (X : PostPassTowers N₀ C₀)
    (hB : BRequestLevelR5 I T₀) (hX : XRequestLevelR5 I T₀ N₀ C₀)
    (paramsB : ∀ i (_j : Fin (T₀.Bconstructed i).count), RequestParameters (U := U))
    (paramsX : ∀ i (_j : Fin (X.XT i).count), RequestParameters (U := U)) :
    RequestLevelLeaves I.draft.flow T₀ X where
  Blevel := hB
  Xlevel i j :=
    let e := X.coverage i (j,false)
    hX i e.val e.property
  Bparams := paramsB
  Xparams := paramsX

def package_of_named_leaves
    (m : MiddleAtR5 I T₀)
    (ident : IdentOnR5 I T₀ m)
    (pass : SelectedPass m.a (passBasis_of_nonsingular (nonsingular_of_ident_on I T₀ m ident)))
    (d : TowerPhase I.draft.flow m.a pass.normalization pass.configuration) :
    PackageAtR5 I T₀ where
  middle := m
  ident := ident
  pass := {
    N := pass.normalization
    C := pass.configuration
    c := passCertificate I.draft.flow m.a _ pass.presentation pass.geometry
    provenance := g0pass_of_geometry I.draft.flow m.a _ pass.presentation pass.geometry }
  towers := {
    X := postPassTowers d.excess d.Xframe
    J := requests_of_levels d.Bframe d.levels
    d := h3d_of_named_leaves I.draft.flow m.a d.excess d.Xframe d.Bframe
      d.levels d.plus d.minus d.clearance }

#print axioms middleProducer_of_named
#print axioms requestLevels_on_selected
#print axioms package_of_named_leaves
end Poincare4D.H3X
