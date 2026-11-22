import H2FFrameR2
import H3AssemblyR4

/-! The named H2 export checks on one blueprint and one flow. The comparison
leaf records the actual frozen chain equation. It leaves geometric
normalization of the characteristic chains with the owner. -/
noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators
namespace Poincare4D.H345

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5 H3

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R}

def MiddleLeaf (B : BlueprintR21 O) : Prop := middleLevelRegularTarget B

def InitLeaf (B : BlueprintR21 O) : Prop := (B.core.raw.Bhandles 0).three = 0

def FlowLeaf (B : BlueprintR21 O) : Prop := Nonempty (FlowExportR3 B)

structure JointDraft (B : BlueprintR21 O) where
  flow : FlowExportR3 B
  cellular : CellularExportR3 B.core
  samples : Handle B.core → Handle B.core → Finset (W U)
  sign : Handle B.core → Handle B.core → W U → ℤ
  globalD : (Handle B.core →₀ ℤ) →ₗ[ℤ] (Handle B.core →₀ ℤ)
  compare3 : (Handle B.core →₀ ℤ) →ₗ[ℤ] (relativeComplexR4 U).X 3
  compare2 : (Handle B.core →₀ ℤ) →ₗ[ℤ] (relativeComplexR4 U).X 2

variable {B : BlueprintR21 O}

def SupportLeaf (J : JointDraft B) : Prop :=
  IncidenceSupportR4 (fun i => range (rowHandleR4 (Bc := B.core) i))
    (fun i => range (colHandleR4 (Bc := B.core) i)) (fun i => i % 2 = 1) J.cellular.inc

def PairsLeaf (J : JointDraft B) : Prop := ∀ i, Nonempty (PairCompatibilityR4 J.cellular i)

structure OrbitsLeaf (J : JointDraft B) : Prop where
  connecting : ∀ σ τ p, p ∈ J.samples σ τ → ConnectingR4 B J.flow σ τ p
  complete : ∀ σ τ p, ConnectingR4 B J.flow σ τ p →
    ∃ q ∈ J.samples σ τ, ∃ t : ℝ, J.flow.flow.map t q = p
  uniqueOrbit : ∀ σ τ p, p ∈ J.samples σ τ → ∀ q, q ∈ J.samples σ τ →
    (∃ t : ℝ, J.flow.flow.map t p = q) → p = q
  orientation_unit : ∀ σ τ p, p ∈ J.samples σ τ → J.sign σ τ p = 1 ∨ J.sign σ τ p = -1
  incidence : ∀ σ τ, J.cellular.inc σ τ = ∑ p ∈ J.samples σ τ, J.sign σ τ p

def IdentLeaf (J : JointDraft B) : Prop := J.cellular.Identified J.flow.flow

structure CompareLeaf (J : JointDraft B) : Prop where
  globalD_eq : ∀ b τ, J.globalD b τ = tailBoundaryR4 J.cellular 1 b τ
  compare_d : ∀ b, (relativeComplexR4 U).d 3 2 (J.compare3 b) = J.compare2 (J.globalD b)

structure JointGeometricChecks (J : JointDraft B) : Prop where
  middle : MiddleLeaf B
  support : SupportLeaf J
  orbits : OrbitsLeaf J
  identified : IdentLeaf J
  compare : CompareLeaf J

structure JointChecks (J : JointDraft B) : Prop extends JointGeometricChecks J where
  initial : InitLeaf B
  pairs : PairsLeaf J

def JointLeaf (B : BlueprintR21 O) : Prop := ∃ J : JointDraft B, JointChecks J

/-- The checked export retains the literal flow, incidence and sample representatives. -/
def jointOfChecks (J : JointDraft B) (h : JointChecks J) : JointExportR4 B where
  flowExport := J.flow
  cellular := ⟨J.cellular, h.initial, h.support, fun i => (h.pairs i).some⟩
  orbitSamples := J.samples
  connecting := h.orbits.connecting
  complete := h.orbits.complete
  uniqueOrbit := h.orbits.uniqueOrbit
  orientation := J.sign
  orientation_unit := h.orbits.orientation_unit
  incidence := h.orbits.incidence
  globalD := J.globalD
  globalD_eq := h.compare.globalD_eq
  compare3 := J.compare3
  compare2 := J.compare2
  compare_d := h.compare.compare_d
  identified := h.identified

theorem joint_of_leaves (h : JointLeaf B) : Nonempty (JointExportR4 B) := by
  obtain ⟨J, checks⟩ := h
  exact ⟨jointOfChecks J checks⟩

/-- Faithful split of the geometric parts of the H3 statement at the
selected export. The algebraic H3b step is already a theorem. -/
structure H3PhaseLeaves (Q : JointExportR4 B) : Prop where
  a : H3aTargetR4 B Q
  c : H3cTargetR4 B Q
  d : H3dTargetR4 B Q

theorem h3_of_phaseLeaves (Q : JointExportR4 B) (h : H3PhaseLeaves Q) : H3TargetAtR4 B Q :=
  h3_assemblyR4 Q h.a h.c h.d

end Poincare4D.H345
