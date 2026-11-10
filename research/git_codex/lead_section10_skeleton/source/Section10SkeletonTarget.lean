import Section10Geometry

/-!
Conditional skeleton ONLY. The original theorem is INCOMPLETE.
H1--H6 are DESIGN-OPEN schemas relative to an explicitly supplied interpretation
`D : MissingDefinitions R`. There is NO assertion that such an interpretation
is correct, or that any node holds. Choices are dependent inputs, never replaced
by a fresh W, Morse function, level or tower at the next stage.
H4 is an additional deep input to H5, not a consequence of H3.
-/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.Section10Skeleton
open ProperCobordism OriginalCountableMorseDecomposition Consumers
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- H1, pp.440--442: all five improvements, retaining this realization. DESIGN-OPEN. -/
def H1Target (R : OriginalRealization U) (D : MissingDefinitions R) : Prop :=
  ∃ E : ImprovedEnds R, D.end_exchanges E

/-- H2, pp.443--447: Spec0--5 for the chosen improved ends. DESIGN-OPEN. -/
def H2Target (R : OriginalRealization U) (D : MissingDefinitions R)
    (E : ImprovedEnds R) : Prop :=
  ∃ B : Blueprint R E, D.relative_morse E B ∧ D.blueprint_specs E B

/-- H3, pp.448--450: BOTH B and X tower constructions on this blueprint. DESIGN-OPEN. -/
def H3Target (R : OriginalRealization U) (D : MissingDefinitions R)
    {E : ImprovedEnds R} (B : Blueprint R E) : Prop :=
  ∃ T : MiddleTowers B, D.whitney_towers E B T

/-- H4, p.450: flat framed handles through these towers, returned to their original
levels. This is an independent standardness/reembedding input. DESIGN-OPEN. -/
def H4Target (R : OriginalRealization U) (D : MissingDefinitions R)
    {E : ImprovedEnds R} {B : Blueprint R E} (T : MiddleTowers B) : Prop :=
  ∃ h : Threaded T, D.flat_framed_return E B T h

/-- H5, pp.450--451: deferred ambient topological Whitney isotopies with their actual
geometric action. No claim of a smooth isotopy after threading. DESIGN-OPEN. -/
def H5Target (R : OriginalRealization U) (D : MissingDefinitions R)
    {E : ImprovedEnds R} {B : Blueprint R E} (T : MiddleTowers B) : Prop :=
  ∃ I : GrandIsotopy T, D.whitney_action E B T I

/-- H6, p.451: exchanged, marked, side-compatible compact chunk products.
A full map to P×I is not included among the inputs. DESIGN-OPEN. -/
def H6Target (R : OriginalRealization U) (D : MissingDefinitions R)
    {E : ImprovedEnds R} (B : Blueprint R E) : Prop :=
  ∃ C : CancelledChunks B, D.exchanged_chunk_geometry E B C

/-- H7, p.451: OUTPUT of following the marked product lines: the exact compact
block charts required by the existing terminal. Their existence is OPEN. -/
def H7Target (_R : OriginalRealization U) : Prop :=
  Nonempty (CompactBlockStage.CompactBlockCharts (W U) (P × unitInterval))

/-- H8, p.451: the same-W unmarked product, consumed by the proved terminal.
Its existence is OPEN; the implication H7→H8 already exists. -/
def H8Target (_R : OriginalRealization U) : Prop := Nonempty (W U ≃ₜ (P × unitInterval))

/-- The H7 producer under the EXISTING terminal's exact quantifiers. In particular
U is required only when it carries this OriginalRealization; no arbitrary-U solver. -/
def OwnH7Target : Prop := TopChainTerminal.OwnRealizationBlockCharts

/-- The H8 producer under those same quantifiers. -/
def OwnH8Target : Prop := TopChainTerminal.OwnRealizationProduct

universe u
/-- H9 names the unchanged original conclusion, not an assertion or a new axiom. -/
def H9Target : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M],
    (M ≃ₕ Sphere4) → Nonempty (M ≃ₜ Sphere4)

end Poincare4D.Section10Skeleton
