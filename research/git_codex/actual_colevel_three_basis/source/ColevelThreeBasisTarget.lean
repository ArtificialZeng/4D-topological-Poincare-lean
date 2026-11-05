import ColevelTwoBasisMain
import SourceDiskClass

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualColevelThreeBasis
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut
open ActualJointRoundingContract ActualOriginalCommonDeepPair
open ActualAllStrataLocalTwoPair ActualOriginalHandleBoundary
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c ρ : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- ALL actual degree-three indices, including both physical boundary strata. -/
abbrev AllThree (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :=
  {j : Index F c // cellDegree F c j=3}

/-- The original equality cast of the negative disk dimension only. -/
def closedCellThreeIndexHomeomorph (k : ℕ) (h : k=3) : CoreDisk ≃ₜ ClosedCell k := by
  subst k
  exact Homeomorph.refl _

theorem closedCellThreeIndexHomeomorph_norm (k : ℕ) (h : k=3) (q : CoreDisk) :
    ‖(closedCellThreeIndexHomeomorph k h q).val‖=‖q.val‖ := by
  subst k
  rfl

/-- SAME original cell: (q,0) for interior, ((q,0),0) for bottom AND top.
The positive vector and physical inward coordinate are literally zero. -/
def allCellCore3 (F : JointFamily U g f₀ f₁ u v N) (c : ℝ)
    (j : Index F c) (hj : cellDegree F c j=3) : C(CoreDisk,cellSpace F c j) := by
  rcases j with p | (p | p)
  · change F.interior.k p.val=3 at hj
    let e := closedCellThreeIndexHomeomorph (F.interior.k p.val) hj
    exact ⟨fun q => (e q,⟨0,by simp⟩),e.continuous.prodMk continuous_const⟩
  · change F.bottom.k p.val=3 at hj
    let e := closedCellThreeIndexHomeomorph (F.bottom.k p.val) hj
    exact ⟨fun q => ((e q,⟨0,by simp⟩),0),
      (e.continuous.prodMk continuous_const).prodMk continuous_const⟩
  · change F.top.k p.val=3 at hj
    let e := closedCellThreeIndexHomeomorph (F.top.k p.val) hj
    exact ⟨fun q => ((e q,⟨0,by simp⟩),0),
      (e.continuous.prodMk continuous_const).prodMk continuous_const⟩

theorem allCellCore3_maps (F : JointFamily U g f₀ f₁ u v N) (c : ℝ)
    (j : Index F c) (hj : cellDegree F c j=3) :
    MapsTo (allCellCore3 F c j hj) coreBoundary
      (ActualColevelCellPairExcision.cellFace F c j) := by
  intro q hq
  rcases j with p | (p | p)
  all_goals
    change ‖(closedCellThreeIndexHomeomorph _ hj q).val‖=1
    rw [closedCellThreeIndexHomeomorph_norm]
    exact hq

/-- Literally SAME a after original cellCopy after the canonical original core. -/
def allUpperCore3 (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) (j : AllThree F c) :
    C(CoreDisk,upperCarrier F A) :=
  (⟨a,a.continuous⟩ : C(A.cut.adjunction,upperCarrier F A)).comp
    ((ActualColevelCellPairExcision.cellIntoAdjunction A.cut j.val).comp
      (allCellCore3 F c j.val j.property))

theorem allUpperCore3_maps (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) (j : AllThree F c) :
    MapsTo (allUpperCore3 F A a j) coreBoundary (transportedLowerCut F A a) := by
  intro q hq
  refine ⟨A.cut.cellCopy ⟨j.val,allCellCore3 F c j.val j.property q⟩,?_,rfl⟩
  exact ActualColevelCellPairExcision.cellIntoAdjunction_maps A.cut j.val
    (allCellCore3_maps F c j.val j.property hq)

/-- Literal Finsupp combination of the actual original upper-core pair maps
applied to the EXISTING fixed source disk fundamental class. -/
def colevelThreeBasisMap (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) :
    (AllThree F c→₀ℤ) →ₗ[ℤ] integralRelativeHomology 3 (transportedLowerCut F A a) :=
  Finsupp.linearCombination ℤ (fun j : AllThree F c =>
    integralRelativeHomologyMap 3 (allUpperCore3 F A a j) (allUpperCore3_maps F A a j)
      coreFundamentalClass)

/-- Actual ALL-strata degree-three colevel basis on SAME F/A/a, including empty
and mixed-degree families. No successful n3 excision, generator, basis or matrix
is assumed. The source class was already constructed by SourceDiskClass. -/
def colevelThreeBasisTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P) → ℝ) (f₀ : P → ℝ) (f₁ : U → ℝ)
    (u v c ρ : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A) (_hg : Continuous g),
    Function.Bijective (colevelThreeBasisMap F A a)

#print axioms allCellCore3
#print axioms allCellCore3_maps
#print axioms allUpperCore3_maps
#print axioms colevelThreeBasisMap
#print axioms colevelThreeBasisTarget
end Poincare4D.ActualColevelThreeBasis
