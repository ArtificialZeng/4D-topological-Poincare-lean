import H3CornerChartRaw

noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair

namespace Poincare4D.H3.OriginalCorner

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
  {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
  {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}

def descHalf (s : unitInterval) : unitInterval :=
  ⟨s.val / 2, by constructor <;> linarith [s.property.1, s.property.2]⟩

def ascHalf (s : unitInterval) : unitInterval :=
  ⟨(s.val + 1) / 2, by constructor <;> linarith [s.property.1, s.property.2]⟩

abbrev cornerValue {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
    {B : BSystem T i} (first second : SheetHit B.d B.a k j) (r : Bool) : T.N i 7 :=
  B.d k (if r then second.x else first.x)

/-- Only genuine smoothness in the specified original level chart and
complementarity of the literal sheet derivatives are required. -/
abbrev ActualGerms (C : BPairCertificate B first second χd χa ud vd ua va) (r : Bool) :=
  letI := (T.Nsmooth i 7).charts
  SheetGerms (B.d k ∘ χd.e.symm) (B.a j ∘ χa.e.symm)
    (C.descending.curve (outward r 0)) (C.ascending.curve (outward (!r) 0))
    (cornerValue first second r)

abbrev ActualModel (C : BPairCertificate B first second χd χa ud vd ua va) (r : Bool)
    (G : ActualGerms C r) :=
  letI := (T.Nsmooth i 7).charts
  CornerChart G.chart (B.d k ∘ nativeRead χd C.descending.curve r)
    (B.a j ∘ nativeRead χa C.ascending.curve (!r)) (cornerValue first second r)

/-- The chart realizes the actual two arcs pointwise and reads the same physical circle.
The two event equations identify the chosen corner as the actual recorded sheet hit. -/
structure ActualCorner (C : BPairCertificate B first second χd χa ud vd ua va) (r : Bool)
    (G : ActualGerms C r) where
  descSource : SourceGerm C.descending r
  ascSource : SourceGerm C.ascending (!r)
  model : ActualModel C r G
  event : C.pair.event r = ⟨k, j, if r then second else first⟩
  d_read : letI := (T.Nsmooth i 7).charts
    ∀ s : unitInterval, s.val < model.radius →
    model.chart ((s.val : ℂ), 0) =
      physicalCircle C.pair ((((descHalf (outwardParam r s)) : unitInterval) : ℝ) : loopCircle)
  a_read : letI := (T.Nsmooth i 7).charts
    ∀ t : unitInterval, t.val < model.radius →
    model.chart (0, (t.val : ℂ)) =
      physicalCircle C.pair ((((ascHalf (outwardParam (!r) t)) : unitInterval) : ℝ) : loopCircle)

def actualCornerTarget : Prop :=
  ∀ (C : BPairCertificate B first second χd χa ud vd ua va)
    (G₀ : ActualGerms C false) (G₁ : ActualGerms C true),
    Nonempty (ActualCorner C false G₀ × ActualCorner C true G₁)

end Poincare4D.H3.OriginalCorner
