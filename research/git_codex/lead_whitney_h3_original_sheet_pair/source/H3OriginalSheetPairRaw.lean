import H3Target
import ARCFinal
import NativeSpherePunctureCore
import DifferentialGeometry.Topology.LoopSpace.InjectiveLoop

/-! Exact contracts for a selected pair in the original H3 B-system. -/

noncomputable section

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle pathToCircle)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.Section10Skeleton (W Sphere2)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.ManifoldRelativeImmersion (IPlane)
open Poincare4D.ActualFixedSheetTransverseStep (SphereModel)

namespace Poincare4D.H3.OriginalSheetPair

/-- A native stereographic chart of the Section 10 source sphere. -/
structure NativeChart where
  pole : Sphere2
  e : PartialDiffeomorph SphereModel IPlane Sphere2 ℂ ∞
  source_eq : e.source = {pole}ᶜ
  target_eq : e.target = univ
  inverse_smooth : ContMDiff IPlane SphereModel ∞ e.symm
  inverse_regular : ∀ z : ℂ, Injective (mfderiv IPlane SphereModel e.symm z)

/-- Both rays are velocities for the orientation from `p` to `q`.
The germ at `p` is straight in the native chart. At `q` the terminal velocity
is a positive multiple of the prescribed ray. -/
structure ChartArc (χ : NativeChart) (p q : Sphere2) (u v : ℂ) where
  curve : ℝ → ℂ
  arc : C(unitInterval, Sphere2)
  param : ∀ t : unitInterval, arc t = χ.e.symm (curve t.val)
  coordinates : ∀ t : ℝ, χ.e (χ.e.symm (curve t)) = curve t
  start : arc 0 = p
  finish : arc 1 = q
  embedded : IsEmbedding arc
  native_smooth : ContMDiff 𝓘(ℝ, ℝ) SphereModel ∞ (χ.e.symm ∘ curve)
  native_regular : ∀ t ∈ Icc (0 : ℝ) 1,
    Injective (mfderiv 𝓘(ℝ, ℝ) SphereModel (χ.e.symm ∘ curve) t)
  initial_ray : ∃ b c : ℝ, 0 < b ∧ b ≤ 1 ∧ 0 < c ∧
    (∀ t ∈ Icc (0 : ℝ) b, curve t = χ.e p + (c * t) • u) ∧ deriv curve 0 = c • u
  terminal_ray : ∃ c : ℝ, 0 < c ∧ deriv curve 1 = c • v

def chartArcTarget : Prop :=
  ∀ (χ : NativeChart) (p q : Sphere2), p ∈ χ.e.source → q ∈ χ.e.source → p ≠ q →
    ∀ (F : Set Sphere2), F.Finite → ∀ (u v : ℂ), u ≠ 0 → v ≠ 0 →
      ∃ A : ChartArc χ p q u v,
        ∀ t : unitInterval, 0 < t.val → t.val < 1 → A.arc t ∉ F

section Circle

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {S : Set (W U)} {κ ι : Type} {d : κ → C(Sphere2, S)} {a : ι → C(Sphere2, S)}
  {σ : SignedSheets d a}

def descendingPath (p : SheetPair σ) : Path (d p.k p.first.x) (d p.k p.second.x) where
  toContinuousMap := (d p.k).comp p.dArc
  source' := congrArg (d p.k) p.d_start
  target' := congrArg (d p.k) p.d_end

def ascendingPath (p : SheetPair σ) : Path (d p.k p.second.x) (d p.k p.first.x) where
  toContinuousMap := (a p.j).comp p.aArc
  source' := (congrArg (a p.j) p.a_start).trans p.second.equal.symm
  target' := (congrArg (a p.j) p.a_end).trans p.first.equal.symm

def physicalLoop (p : SheetPair σ) : Path (d p.k p.first.x) (d p.k p.first.x) :=
  (descendingPath p).trans (ascendingPath p)

def physicalCircle (p : SheetPair σ) : C(loopCircle, S) :=
  pathToCircle (physicalLoop p)

/-- The physical loop in the literal level, with the two readouts of SheetAttachment. -/
structure CircleCertificate (p : SheetPair σ) : Prop where
  embedded : IsClosedEmbedding (physicalCircle p)
  interval_read : ∀ t : unitInterval,
    physicalCircle p ((t : ℝ) : loopCircle) = physicalLoop p t
  d_half : ∀ t : unitInterval,
    physicalLoop p ⟨t.val / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩ =
      d p.k (p.dArc t)
  a_half : ∀ t : unitInterval,
    physicalLoop p ⟨(t.val + 1) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩ =
      a p.j (p.aArc t)
  once : ∀ s t : unitInterval, physicalLoop p s = physicalLoop p t ↔
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)

variable {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ}

/-- Exact hits and maps are tracked with the dependent event equality. -/
structure BPairCertificate (B : BSystem T i)
    {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
    (first second : SheetHit B.d B.a k j) (χd χa : NativeChart) (ud vd ua va : ℂ) where
  d_distinct : first.x ≠ second.x
  a_distinct : first.y ≠ second.y
  physical_distinct : B.d k first.x ≠ B.d k second.x
  descending : ChartArc χd first.x second.x ud vd
  ascending : ChartArc χa second.y first.y ua va
  pair : SheetPair B.signs
  first_eq : pair.event false = ⟨k, j, first⟩
  second_eq : pair.event true = ⟨k, j, second⟩
  dArc_eq : pair.dArc = descending.arc
  aArc_eq : pair.aArc = ascending.arc
  circle : CircleCertificate pair

/-- Two selected, distinct hits with literal opposite labels on the same original
descending sphere and ascending sphere. The chosen charts work for every nonzero
pair of endpoint velocities. -/
def bSystemSheetPairTarget : Prop :=
  ∀ (T : RawMiddle Bc) (i : ℕ) (B : BSystem T i)
    (k : Fin (Bc.raw.Bhandles i).three) (j : Fin (Bc.raw.Bhandles i).two)
    (first second : SheetHit B.d B.a k j),
    first ≠ second → B.signs.sign k j first = -B.signs.sign k j second →
    ∃ χd χa : NativeChart,
      first.x ∈ χd.e.source ∧ second.x ∈ χd.e.source ∧
      second.y ∈ χa.e.source ∧ first.y ∈ χa.e.source ∧
      ∀ ud vd ua va : ℂ, ud ≠ 0 → vd ≠ 0 → ua ≠ 0 → va ≠ 0 →
        Nonempty (BPairCertificate B first second χd χa ud vd ua va)

end Circle
end Poincare4D.H3.OriginalSheetPair
