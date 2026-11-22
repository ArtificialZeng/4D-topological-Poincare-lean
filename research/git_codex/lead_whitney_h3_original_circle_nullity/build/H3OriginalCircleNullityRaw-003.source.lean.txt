import H3OriginalSheetPairRaw

open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.Section10Skeleton (W inc)

namespace Poincare4D.H3.OriginalSheetPair

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ}

theorem levelTwoInFinal (T : RawMiddle Bc) (i : ℕ) : T.N i 2 ⊆ T.N i 7 :=
  (T.Nnested i 2).trans ((T.Nnested i 3).trans
    ((T.Nnested i 4).trans ((T.Nnested i 5).trans (T.Nnested i 6))))

/-- Based nullity in the original N2, with the literal physical image in N7. -/
def originalCircleNullityTarget (B : BSystem T i) (p : SheetPair B.signs) : Prop :=
  ∃ (x : T.N i 1) (q : Path x x),
    x.val = (B.d p.k p.first.x).val ∧
    (∀ t, (q t).val = (physicalLoop p t).val) ∧
    let f : C(T.N i 1, T.N i 2) := inc _ _ (T.Nnested i 1)
    let g : C(T.N i 2, T.N i 7) := inc _ _ (levelTwoInFinal T i)
    (q.map f.continuous).Homotopic (Path.refl (f x)) ∧
    (∀ t, g (f (q t)) = physicalLoop p t) ∧
    (physicalLoop p).Homotopic (Path.refl (B.d p.k p.first.x)) ∧
    (physicalCircle p).Nullhomotopic

end Poincare4D.H3.OriginalSheetPair
