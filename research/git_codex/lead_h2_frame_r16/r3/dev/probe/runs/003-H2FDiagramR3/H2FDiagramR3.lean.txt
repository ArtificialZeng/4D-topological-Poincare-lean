import H2FDiagramR2

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5

/-- The exceptional S³ slot and the three away slots carry no inherited
Spec 5 sequence. -/
def InheritsSpec5R3 (labels : Diagram106Labels) (s : Fin 6) : Prop :=
  s ≠ 2 ∧ s ∉ range labels.away

/-- Exactly the two lists emptied in the hunt, at each slot that actually
inherits the Spec 5 structure. No transcription of the printed labels is assumed. -/
def LabelsAdmissible (labels : Diagram106Labels) : Prop :=
  ∀ i s, InheritsSpec5R3 labels s →
    labels.inheritedSourceBar i s ≠ [] ∧ labels.inheritedTargetBar i s ≠ []

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U} {O : AnchoredOutput seed} {w : Windows O}
  {L : Layout w} {S : SlabLayout L} {labels : Diagram106Labels}

/-- The per-index mark equation, including index zero. A labelled (nonempty
bar) footprint has a resident. An omitted bar can be represented by an empty
footprint. This separate predicate also admits a local collar-model test. -/
def E2FootprintAtR3 (K : BoundaryCollar U) (labels : Diagram106Labels)
    (region : List labels.Vertex → Set (W U)) (i : ℕ)
    (slab : Fin 6 → RelTriad U) (cut : ∀ s, CarvedSlab K (slab s)) : Prop :=
  ∀ s, (K.map '' ((cut s).base ×ˢ {⟨0, by norm_num⟩}) = region (labels.footprintBar i s)) ∧
    (labels.footprintBar i s ≠ [] → (region (labels.footprintBar i s)).Nonempty)

/-- The actual marked diagram for all chunks. Keep the same three literal
Spec 5 chains. Inheritance is supplied only on its two non-away slots. -/
structure LegacySlabsR3 (S : SlabLayout L) (labels : Diagram106Labels) where
  slabs : ℕ → Fin 6 → RelTriad U
  carved : ∀ i s, CarvedSlab S.collar (slabs i s)
  region : List labels.Vertex → Set (W U)
  seven : ∀ f i, SevenDeath (labels.endpoint labels.sourceBar region f i)
    (labels.endpoint labels.targetBar region f i)
  awayLow : ℕ → Fin 3 → ℕ
  awayHigh : ℕ → Fin 3 → ℕ
  awayBottom : ℕ → Fin 3 → Bool
  inherited : ∀ i s, InheritsSpec5R3 labels s →
    SevenDeath (region (labels.inheritedSourceBar i s)) (region (labels.inheritedTargetBar i s))

def LegacySlabsR3.source (D : LegacySlabsR3 S labels) : Fin 3 → ℕ → Set (W U) :=
  labels.endpoint labels.sourceBar D.region

def LegacySlabsR3.target (D : LegacySlabsR3 S labels) : Fin 3 → ℕ → Set (W U) :=
  labels.endpoint labels.targetBar D.region

def LegacySlabsR3.footprint (D : LegacySlabsR3 S labels) (i : ℕ) (s : Fin 6) :
    Set (W U) :=
  S.collar.map '' ((D.carved i s).base ×ˢ {⟨0, by norm_num⟩})

/-- R3 still reads the closed predecessor difference for positive-index S³.
All footprint, away and applicable inheritance equations read i = 0. -/
def E2IncidenceR3 (D : LegacySlabsR3 S labels) : Prop :=
  (∃ f i, labels.active f i = true) ∧
  (∀ f i, labels.active f i = true → (D.source f i).Nonempty) ∧
  (∀ i, E2FootprintAtR3 S.collar labels D.region i (D.slabs i) (D.carved i)) ∧
  (∀ i,
    let C := D.carved (i+1) 2
    (C.lo : ℝ) = 0 ∧ (C.hi : ℝ) = 1 ∧
    S.collar.map '' (C.base ×ˢ {C.lo}) = closure ((L.B (i+1)).lower \ (L.Z i).upper)) ∧
  (∀ i k,
    let C := D.carved i (labels.away k)
    let bdy := if D.awayBottom i k then bottomFace U else topFace U
    D.awayLow i k < D.awayHigh i k ∧
    (C.lo : ℝ) = (labels.awayInterval i k).lo ∧
    (C.hi : ℝ) = (labels.awayInterval i k).hi ∧
    D.footprint i (labels.away k) =
      closure ((tail w (D.awayLow i k) ∩ bdy) \ tail w (D.awayHigh i k))) ∧
  (∀ i s (hs : InheritsSpec5R3 labels s),
    let key := labels.inheritedKey i s
    labels.active key.1 key.2 = true ∧
    (D.inherited i s hs).stage 7 ⊆ D.footprint i s ∧
    (D.region (labels.inheritedSourceBar i s)).Nonempty ∧
    ∀ k, (D.inherited i s hs).stage k ⊆ (D.seven key.1 key.2).stage k)

end Poincare4D.H2F
