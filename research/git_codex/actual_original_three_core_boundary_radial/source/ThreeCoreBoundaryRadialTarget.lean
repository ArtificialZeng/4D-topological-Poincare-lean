import OriginalCellularReadNormalizationMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualOriginalThreeCoreBoundaryRadial

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ProperMorseHandleCharts ProperMorseHandleAttachment OriginalSmoothSphereTubes
open ActualOriginalHandleBoundary
attribute [local instance] CappedBoundary.cappedChartedSpace
  TopologicalSpace.Opens.instChartedSpace

/-- The existing canonical boundary parameter with the SAME underlying vector.
This alias introduces no rotation, reflection, or selected sphere map. -/
def source3BoundaryParam : C(CoreSphere,CoreDisk) :=
  ⟨fun z => (coreBoundarySphere z).val,
    continuous_subtype_val.comp coreBoundarySphere.continuous⟩

/-- Canonical equality transport of the SAME original handle index. -/
def threeHandleIndexHomeomorph (k : ℕ) (h : k=3) :
    StandardHandle 3 2 ≃ₜ StandardHandle k (5-k) := by
  subst k
  exact Homeomorph.refl _

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c ε : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

def threeCellParameters (F : JointFamily U g f₀ f₁ u v N)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3) :
    StandardHandle 3 2 ≃ₜ cellSpace F c (.inl p) := by
  change StandardHandle 3 2 ≃ₜ StandardHandle (F.interior.k p.val) (5-F.interior.k p.val)
  exact threeHandleIndexHomeomorph (F.interior.k p.val) h₃

/-- Actual boundary comparison INSIDE the literal common-cut lower. All
source angles, time radii, original physical points, values and ends are tracked. -/
def threeCoreBoundaryRadialProperty [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N) (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3) : Prop :=
  let D₃ := indexThreeChart (F.interior.D p.val) h₃
  let α := Real.sqrt (T.δ / handleHeight D₃)
  let r : unitInterval → ℝ := fun s => (1-(s:ℝ))*α+(s:ℝ)
  0<α ∧ α<1 ∧
  ∃ cutBoundary oldBoundary : C(CoreSphere,T.lowerSet),
    (∀z, (cutBoundary z).val=T.cellMap (.inl p)
      (threeCellParameters F p h₃ (source3BoundaryParam z,closedCellCenter 2))) ∧
    (∀z, (oldBoundary z).val=(actualAttaching D₃ z).val) ∧
    (∀z, g (cutBoundary z).val=c-T.δ) ∧
    (∀z, g (oldBoundary z).val=c-handleHeight D₃) ∧
    ∃ γ : C(unitInterval × CoreSphere,CoreDisk),
      (∀s z, (γ (s,z)).val=r s • z.val) ∧
      (∀s, α≤r s ∧ r s≤1 ∧ 0<r s) ∧
      (∀z, (γ (0,z)).val=α • z.val) ∧
      (∀z, γ (1,z)=source3BoundaryParam z) ∧
      ∃ H : cutBoundary.Homotopy oldBoundary,
        (∀s z, (H (s,z)).val=handleCore D₃ (γ (s,z))) ∧
        (∀s z, g (H (s,z)).val=c-handleHeight D₃*(r s)^2) ∧
        (∀z, H (0,z)=cutBoundary z) ∧
        (∀z, H (1,z)=oldBoundary z) ∧
        ∀s z, (H (s,z)).val∉range (bottom (U : Set P)) ∧
          (H (s,z)).val∉range (top (U : Set P))

/-- Exact fixed-T raw: no desired homotopy, radial formula or lower membership
is a premise. The same original F chart is only reindexed by the actual h₃. -/
def threeCoreBoundaryRadialTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (f₀ : P → ℝ) (f₁ : U → ℝ) (u v c ε : ℝ)
    (N : Set (CappedCylinder (U : Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (T : CutFamily F c ε)
    (_hg : Continuous g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3),
    threeCoreBoundaryRadialProperty F T p h₃

/-- The original consumer internally constructs the actual common-cut family
and all its boundary comparisons, without a successful geometric input. -/
def originalThreeCoreBoundaryRadialTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (f₀ : P → ℝ) (f₁ : U → ℝ) (u v c ε : ℝ)
    (N : Set (CappedCylinder (U : Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (_hε : 0<ε) (_hg : Continuous g),
    ∃ T : CutFamily F c ε,
      ∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₃ : F.interior.k p.val=3,
        threeCoreBoundaryRadialProperty F T p h₃

#print axioms source3BoundaryParam
#print axioms threeHandleIndexHomeomorph
#print axioms threeCellParameters
#print axioms threeCoreBoundaryRadialProperty
#print axioms threeCoreBoundaryRadialTarget
#print axioms originalThreeCoreBoundaryRadialTarget

end Poincare4D.ActualOriginalThreeCoreBoundaryRadial
