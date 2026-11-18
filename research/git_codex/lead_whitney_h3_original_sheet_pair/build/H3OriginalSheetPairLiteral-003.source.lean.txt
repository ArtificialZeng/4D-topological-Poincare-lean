import H3OriginalSheetPair

noncomputable section
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)

namespace Poincare4D.H3.OriginalSheetPair

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E}

/-- Consumer on the original H3 types. The two half readouts have exactly the types
of the corresponding fields of `SheetAttachment` for the displayed loop. -/
theorem originalSheetPair_literal
    (T : RawMiddle Bc) (i : ℕ) (B : BSystem T i)
    (k : Fin (Bc.raw.Bhandles i).three) (j : Fin (Bc.raw.Bhandles i).two)
    (first second : SheetHit B.d B.a k j)
    (hopp : B.signs.sign k j first = -B.signs.sign k j second) :
    Finite (Fin (Bc.raw.Bhandles i).three) ∧ Finite (Fin (Bc.raw.Bhandles i).two) ∧
    first.x ≠ second.x ∧ first.y ≠ second.y ∧ B.d k first.x ≠ B.d k second.x ∧
    ∃ χd χa : NativeChart,
      first.x ∈ χd.e.source ∧ second.x ∈ χd.e.source ∧
      second.y ∈ χa.e.source ∧ first.y ∈ χa.e.source ∧
      ∀ ud vd ua va : ℂ, ud ≠ 0 → vd ≠ 0 → ua ≠ 0 → va ≠ 0 →
        ∃ (D : ChartArc χd first.x second.x ud vd) (A : ChartArc χa second.y first.y ua va)
          (pair : SheetPair B.signs),
          pair.event false = ⟨k, j, first⟩ ∧ pair.event true = ⟨k, j, second⟩ ∧
          pair.dArc = D.arc ∧ pair.aArc = A.arc ∧
          IsClosedEmbedding (physicalCircle pair) ∧
          (∀ t : unitInterval,
            physicalCircle pair ((t : ℝ) : loopCircle) = physicalLoop pair t) ∧
          (∀ t : unitInterval,
            physicalLoop pair ⟨t.val / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩ =
              B.d pair.k (pair.dArc t)) ∧
          (∀ t : unitInterval,
            physicalLoop pair
                ⟨(t.val + 1) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩ =
              B.a pair.j (pair.aArc t)) ∧
          (∀ s t : unitInterval, physicalLoop pair s = physicalLoop pair t ↔
            s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) := by
  have hne : first ≠ second := by
    intro heq
    subst second
    rcases B.signs.sign_unit k j first with hsign | hsign <;> omega
  obtain ⟨hFinD, hFinA⟩ := original_indices_finite (Bc := Bc) (i := i)
  obtain ⟨χd, χa, hdf, hds, has, haf, h⟩ :=
    bSystemSheetPair_holds T i B k j first second hne hopp
  obtain ⟨hxd, hya, hphysical⟩ := original_hit_distinct B k j first second hne
  refine ⟨hFinD, hFinA, hxd, hya, hphysical, χd, χa, hdf, hds, has, haf, ?_⟩
  intro ud vd ua va hud hvd hua hva
  obtain ⟨cert⟩ := h ud vd ua va hud hvd hua hva
  exact ⟨cert.descending, cert.ascending, cert.pair, cert.first_eq, cert.second_eq,
    cert.dArc_eq, cert.aArc_eq, cert.circle.embedded, cert.circle.interval_read,
    cert.circle.d_half, cert.circle.a_half, cert.circle.once⟩

end Poincare4D.H3.OriginalSheetPair
