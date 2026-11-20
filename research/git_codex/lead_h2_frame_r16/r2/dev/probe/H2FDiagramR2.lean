import H2FData

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- The three choices of collar interval in F:3730–3731. -/
inductive Diagram106Interval
  | lower
  | upper
  | both

def Diagram106Interval.lo : Diagram106Interval → ℝ
  | .lower => 0
  | .upper => 1
  | .both => 0

def Diagram106Interval.hi : Diagram106Interval → ℝ
  | .lower => 1
  | .upper => 2
  | .both => 2

/-- Q6. The information that has to be read from printed page 444.
A bar is an ordered list of actual vertex labels; the list is later
interpreted as a compact four-dimensional region, including between vertices.
Slot 2 of the six slabs is S³ (F:3727). No vertex labels are assigned here. -/
structure Diagram106Labels where
  Vertex : Type
  active : Fin 3 → ℕ → Bool
  sourceBar : Fin 3 → ℕ → List Vertex
  targetBar : Fin 3 → ℕ → List Vertex
  footprintBar : ℕ → Fin 6 → List Vertex
  away : Fin 3 ↪ Fin 6
  away_ne_third : ∀ k, away k ≠ 2
  awayInterval : ℕ → Fin 3 → Diagram106Interval
  inheritedKey : ℕ → Fin 6 → Fin 3 × ℕ
  inheritedSourceBar : ℕ → Fin 6 → List Vertex
  inheritedTargetBar : ℕ → Fin 6 → List Vertex

section Diagram
variable {seed : OriginalRealization U} {O : AnchoredOutput seed} {w : Windows O}
  {L : Layout w} {S : SlabLayout L} {labels : Diagram106Labels}

def Diagram106Labels.endpoint (labels : Diagram106Labels) (bars : Fin 3 → ℕ → List labels.Vertex)
    (region : List labels.Vertex → Set (W U)) (f : Fin 3) (i : ℕ) : Set (W U) :=
  if labels.active f i then region (bars f i) else ∅

/-- A realization of the parameterized bars and slabs in the one fixed collar.
The printed incidence identifies bars with adjacent (possibly successor)
pieces, so the earlier same-chunk boundary restriction is removed. -/
structure LegacySlabsR2 (S : SlabLayout L) (labels : Diagram106Labels) where
  slabs : ℕ → Fin 6 → RelTriad U
  carved : ∀ i s, CarvedSlab S.collar (slabs i s)
  region : List labels.Vertex → Set (W U)
  seven : ∀ f i, SevenDeath (labels.endpoint labels.sourceBar region f i)
    (labels.endpoint labels.targetBar region f i)
  /-- Outer and inner improved tail cuts for each away slab. -/
  awayLow : ℕ → Fin 3 → ℕ
  awayHigh : ℕ → Fin 3 → ℕ
  awayBottom : ℕ → Fin 3 → Bool
  /-- Literal seven-fold inclusions on the regions inherited by the slabs
  other than S³; the target and the ambient Spec 5 sequence are charted below. -/
  inherited : ∀ i s, s ≠ 2 →
    SevenDeath (region (labels.inheritedSourceBar (i+1) s))
      (region (labels.inheritedTargetBar (i+1) s))

def LegacySlabsR2.source (D : LegacySlabsR2 S labels) : Fin 3 → ℕ → Set (W U) :=
  labels.endpoint labels.sourceBar D.region

def LegacySlabsR2.target (D : LegacySlabsR2 S labels) : Fin 3 → ℕ → Set (W U) :=
  labels.endpoint labels.targetBar D.region

/-- Physical footprint: the collar base at ambient parameter zero. -/
def LegacySlabsR2.footprint (D : LegacySlabsR2 S labels) (i : ℕ) (s : Fin 6) :
    Set (W U) :=
  S.collar.map '' ((D.carved i s).base ×ˢ {⟨0, by norm_num⟩})

/-- Q6. H2 PROOF_DAG:67,91; Freedman 3623–3632,3727–3739.
The base face of S³ is the closed difference, with the stated unit
interval. Away slabs are over closed differences of actual improved
end-neighbourhoods. Other slabs inherit the seven-fold zero maps from
Spec 5 on the regions determined by the layout labels. -/
def E2IncidenceR2 (D : LegacySlabsR2 S labels) : Prop :=
  (∃ f i, labels.active f i = true) ∧
  (∀ f i, labels.active f i = true → (D.source f i).Nonempty) ∧
  (∀ i s, D.footprint (i+1) s = D.region (labels.footprintBar (i+1) s)) ∧
  (∀ i,
    let C := D.carved (i+1) 2
    (C.lo : ℝ) = 0 ∧ (C.hi : ℝ) = 1 ∧
    S.collar.map '' (C.base ×ˢ {C.lo}) = closure ((L.B (i+1)).lower \ (L.Z i).upper)) ∧
  (∀ i k,
    let C := D.carved (i+1) (labels.away k)
    let bdy := if D.awayBottom (i+1) k then bottomFace U else topFace U
    D.awayLow (i+1) k < D.awayHigh (i+1) k ∧
    (C.lo : ℝ) = (labels.awayInterval (i+1) k).lo ∧
    (C.hi : ℝ) = (labels.awayInterval (i+1) k).hi ∧
    D.footprint (i+1) (labels.away k) =
      closure ((tail w (D.awayLow (i+1) k) ∩ bdy) \ tail w (D.awayHigh (i+1) k))) ∧
  (∀ i s (hs : s ≠ 2),
    let key := labels.inheritedKey (i+1) s
    labels.active key.1 key.2 = true ∧
    (D.inherited i s hs).stage 7 ⊆ D.footprint (i+1) s ∧
    ∀ k, (D.inherited i s hs).stage k ⊆ (D.seven key.1 key.2).stage k)

end Diagram
end Poincare4D.H2F
