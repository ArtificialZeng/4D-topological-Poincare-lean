import H345Leaves

/-! The exact input supplied to H3 remains the selected flow and identified
cellular export. There is no comparison equation or normalization field. -/
noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators
namespace Poincare4D.H345.R3

open Section10Skeleton OriginalCountableMorseDecomposition H2R5 H2F H3
open H1.Handle.H1F

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R}

structure ExportDraft (B : BlueprintR21 O) where
  flow : FlowExportR3 B
  cellular : CellularExportR3 B.core
  samples : Handle B.core → Handle B.core → Finset (W U)
  sign : Handle B.core → Handle B.core → W U → ℤ

variable {B : BlueprintR21 O}

def SupportLeaf (J : ExportDraft B) : Prop :=
  IncidenceSupportR4 (fun i => range (rowHandleR4 (Bc := B.core) i))
    (fun i => range (colHandleR4 (Bc := B.core) i)) (fun i => i % 2 = 1) J.cellular.inc

def PairsLeaf (J : ExportDraft B) : Prop := ∀ i, Nonempty (PairCompatibilityR4 J.cellular i)

structure OrbitsLeaf (J : ExportDraft B) : Prop where
  connecting : ∀ σ τ p, p ∈ J.samples σ τ → ConnectingR4 B J.flow σ τ p
  complete : ∀ σ τ p, ConnectingR4 B J.flow σ τ p →
    ∃ q ∈ J.samples σ τ, ∃ t : ℝ, J.flow.flow.map t q = p
  uniqueOrbit : ∀ σ τ p, p ∈ J.samples σ τ → ∀ q, q ∈ J.samples σ τ →
    (∃ t : ℝ, J.flow.flow.map t p = q) → p = q
  orientation_unit : ∀ σ τ p, p ∈ J.samples σ τ → J.sign σ τ p = 1 ∨ J.sign σ τ p = -1
  incidence : ∀ σ τ, J.cellular.inc σ τ = ∑ p ∈ J.samples σ τ, J.sign σ τ p

def IdentLeaf (J : ExportDraft B) : Prop := J.cellular.Identified J.flow.flow


structure ExportChecks (J : ExportDraft B) : Prop where
  middle : MiddleLeaf B
  support : SupportLeaf J
  orbits : OrbitsLeaf J
  identified : IdentLeaf J

variable {seed : OriginalRealization U} {Oa : AnchoredOutput seed} {labels : Diagram106Labels}

def checkedCellular (C : H2Read Oa labels) (J : ExportDraft C.blueprint)
    (h : ExportChecks J) : CellularExportR4 C.blueprint.core :=
  ⟨J.cellular, initLeaf_of_h2_checks C.frame C.checked, h.support,
    fun i => pairCompatibility_of_support J.cellular h.support i⟩

theorem h3b_of_export (C : H2Read Oa labels) (J : ExportDraft C.blueprint)
    (h : ExportChecks J) : H3bTargetR3 C.blueprint J.flow :=
  fun _ a hG => nonsingular_of_cellular h.identified (excisionR4 (checkedCellular C J h)) a hG

theorem h3_of_export (C : H2Read Oa labels) (J : ExportDraft C.blueprint)
    (h : ExportChecks J) (ha : H3aTargetR3 C.blueprint J.flow)
    (hc : H3cTargetR3 C.blueprint J.flow) (hd : H3dTargetR3 C.blueprint J.flow) :
    H3TargetAtR3 C.blueprint J.flow :=
  h3_assemblyR3 J.flow ha (h3b_of_export C J h) hc hd

end Poincare4D.H345.R3
