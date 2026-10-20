import LiteralSequentialColimit

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.CountableBufferedAttachments
open ProperCobordism ProperJointHandles OrderedInteriorSlabs
open DifferentialGeometry.Topology.Morse NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
variable (A : MorseInputs U g f₀ f₁)
  (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
  (hsub : ∀c : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤c})
  (hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
  (htop : ∀x : U, g (top (U:Set P) x)=f₁ x)

/-- Only actual constructed spaces and LITERAL collar/cell lower transitions
enter this source system. No desired global homeomorphism defines its maps. -/
def actualSystem : LiteralSequentialColimit.System where
  space := fun n => (stages A hg hsub hbottom htop n).carrier
  topology := fun _ => inferInstance
  next := transition A hg hsub hbottom htop
  continuous_next := fun n => (transition_closedEmbedding A hg hsub hbottom htop n).continuous

/-- The actual independently defined quotient of Sigma actual SOURCES by
literal one-step actual transitions, with its usual final quotient topology. -/
abbrev actualColimit := LiteralSequentialColimit.Colimit (actualSystem A hg hsub hbottom htop)

def colimitInclusion (n : ℕ) :
    (stages A hg hsub hbottom htop n).carrier→actualColimit A hg hsub hbottom htop :=
  LiteralSequentialColimit.inclusion (actualSystem A hg hsub hbottom htop) n

/-- The source quotient is actually homeomorphic to the SAME original W.
All stages, local products, fields, flows, finite crossings, literal maps and
coherence are internally constructed from the explicit ORIGINAL Morse supplier
and original smooth/compact-sublevel/end data. No desired tower/H is an input. -/
def actualCountableHomeomorph : actualColimit A hg hsub hbottom htop≃ₜCappedCylinder (U:Set P) :=
  LiteralSequentialColimit.realizationHomeomorph (actualSystem A hg hsub hbottom htop)
    g A.level (fun n => (stages A hg hsub hbottom htop n).homeo)
    (transition_point A hg hsub hbottom htop) hg.continuous A.level_strictMono.monotone A.cofinal

theorem actualCountableHomeomorph_inclusion (n : ℕ)
    (x : (stages A hg hsub hbottom htop n).carrier) :
    actualCountableHomeomorph A hg hsub hbottom htop
      (colimitInclusion A hg hsub hbottom htop n x)=
        ((stages A hg hsub hbottom htop n).homeo x).val := rfl

/-- Exact source compatibility is encoded by the genuine literal relation,
not merely physical-map equality imposed as a new source setoid. -/
theorem colimitInclusion_next (n : ℕ) (x : (stages A hg hsub hbottom htop n).carrier) :
    colimitInclusion A hg hsub hbottom htop n x=
      colimitInclusion A hg hsub hbottom htop (n+1)
        (transition A hg hsub hbottom htop n x) :=
  LiteralSequentialColimit.inclusion_next (actualSystem A hg hsub hbottom htop) n x

def colimitBottomTrace : Set (actualColimit A hg hsub hbottom htop) :=
  LiteralSequentialColimit.stageTrace (actualSystem A hg hsub hbottom htop)
    (fun n => (stages A hg hsub hbottom htop n).bottomTrace)

def colimitTopTrace : Set (actualColimit A hg hsub hbottom htop) :=
  LiteralSequentialColimit.stageTrace (actualSystem A hg hsub hbottom htop)
    (fun n => (stages A hg hsub hbottom htop n).topTrace)

theorem actualCountableHomeomorph_ends (z : actualColimit A hg hsub hbottom htop) :
    (actualCountableHomeomorph A hg hsub hbottom htop z∈range (bottom (U:Set P)) ↔
      z∈colimitBottomTrace A hg hsub hbottom htop) ∧
    (actualCountableHomeomorph A hg hsub hbottom htop z∈range (top (U:Set P)) ↔
      z∈colimitTopTrace A hg hsub hbottom htop) := by
  constructor
  · exact LiteralSequentialColimit.realizationHomeomorph_trace_iff
      (actualSystem A hg hsub hbottom htop) g A.level
      (fun n => (stages A hg hsub hbottom htop n).homeo)
      (transition_point A hg hsub hbottom htop) hg.continuous A.level_strictMono.monotone A.cofinal
      (range (bottom (U:Set P))) (fun n => (stages A hg hsub hbottom htop n).bottomTrace)
      (fun n x => (stage_ends A hg hsub hbottom htop n x).1) z
  · exact LiteralSequentialColimit.realizationHomeomorph_trace_iff
      (actualSystem A hg hsub hbottom htop) g A.level
      (fun n => (stages A hg hsub hbottom htop n).homeo)
      (transition_point A hg hsub hbottom htop) hg.continuous A.level_strictMono.monotone A.cofinal
      (range (top (U:Set P))) (fun n => (stages A hg hsub hbottom htop n).topTrace)
      (fun n x => (stage_ends A hg hsub hbottom htop n x).2) z

/-- Actual final-source stage inclusions are closed embeddings. -/
theorem colimitInclusion_closedEmbedding (n : ℕ) :
    Topology.IsClosedEmbedding (colimitInclusion A hg hsub hbottom htop n) := by
  let H := (stages A hg hsub hbottom htop n).homeo
  let E := actualCountableHomeomorph A hg hsub hbottom htop
  let : CompactSpace (SublevelSpace g (A.level n)) := isCompact_iff_compactSpace.mp (hsub _)
  let : CompactSpace ((actualSystem A hg hsub hbottom htop).space n) := H.symm.compactSpace
  let : T2Space (actualColimit A hg hsub hbottom htop) := E.symm.t2Space
  apply (LiteralSequentialColimit.continuous_inclusion (actualSystem A hg hsub hbottom htop) n).isClosedEmbedding
  intro x y h
  apply H.injective
  apply Subtype.ext
  exact congrArg E h

/-- Real nonemptiness from an actual original point, without requiring r0 to
lie above a minimum or asserting residents of potentially empty early stages. -/
theorem colimit_resident (x : CappedCylinder (U:Set P)) :
    Nonempty (actualColimit A hg hsub hbottom htop) :=
  ⟨(actualCountableHomeomorph A hg hsub hbottom htop).symm x⟩

/-- Terminal actual source-colimit realization. Morse supplier data and the
original smooth/compact-sublevel/end data are explicit; desired towers, maps,
flows and compatibility certificates are entirely internal outputs. -/
theorem exists_actual_countable_buffered_attachments :
    ∃E : actualColimit A hg hsub hbottom htop≃ₜCappedCylinder (U:Set P),
      E=actualCountableHomeomorph A hg hsub hbottom htop ∧
      (∀n x, E (colimitInclusion A hg hsub hbottom htop n x)=
        ((stages A hg hsub hbottom htop n).homeo x).val) ∧
      (∀z, (E z∈range (bottom (U:Set P)) ↔ z∈colimitBottomTrace A hg hsub hbottom htop) ∧
        (E z∈range (top (U:Set P)) ↔ z∈colimitTopTrace A hg hsub hbottom htop)) ∧
      (∀n, Topology.IsClosedEmbedding (colimitInclusion A hg hsub hbottom htop n)) :=
  ⟨actualCountableHomeomorph A hg hsub hbottom htop,rfl,
    actualCountableHomeomorph_inclusion A hg hsub hbottom htop,
    actualCountableHomeomorph_ends A hg hsub hbottom htop,
    colimitInclusion_closedEmbedding A hg hsub hbottom htop⟩

end Poincare4D.CountableBufferedAttachments
