import Section10ActionR3
import H2R5Reindex
/-! RevH2 spot-check: the generated port `H2R5PortPhases`/`H2R5PortAction` at `coreOfR3 B`
is field-for-field the original `Section10PhasesR3`/`Section10ActionR3` at `B`. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace RevH2
open Poincare4D Poincare4D.H2R5 Section10Skeleton OriginalCountableMorseDecomposition
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {R : OriginalRealization U}
  {E : Section10SkeletonR2.ImprovedEndsR2 R}

def toPort {B : Section10SkeletonR3.BlueprintR3 E} (T : Section10SkeletonR3.RawMiddleR3 B) :
    H2R5Port.RawMiddleR3 (coreOfR3 B) :=
  ⟨T.N, T.Nfirst, T.Nsmooth, T.Nnested, T.Ndeath, T.Bmiddle_in, T.M1, T.M8, T.M2, T.M1smooth,
   T.M8smooth, T.M2smooth, T.firstIn, T.firstDeath, T.remaining, T.remaining_first,
   T.remaining_last, T.remaining_in, T.remaining_death, T.K, T.Xsystem,
   T.unverifiedCoefficients, T.Bconstructed, T.BthreadLevel, T.Bthread, T.XT⟩

def ofPort {B : Section10SkeletonR3.BlueprintR3 E} (T : H2R5Port.RawMiddleR3 (coreOfR3 B)) :
    Section10SkeletonR3.RawMiddleR3 B :=
  ⟨T.N, T.Nfirst, T.Nsmooth, T.Nnested, T.Ndeath, T.Bmiddle_in, T.M1, T.M8, T.M2, T.M1smooth,
   T.M8smooth, T.M2smooth, T.firstIn, T.firstDeath, T.remaining, T.remaining_first,
   T.remaining_last, T.remaining_in, T.remaining_death, T.K, T.Xsystem,
   T.unverifiedCoefficients, T.Bconstructed, T.BthreadLevel, T.Bthread, T.XT⟩

theorem ofPort_toPort {B : Section10SkeletonR3.BlueprintR3 E}
    (T : Section10SkeletonR3.RawMiddleR3 B) : ofPort (toPort T) = T := rfl
theorem toPort_ofPort {B : Section10SkeletonR3.BlueprintR3 E}
    (T : H2R5Port.RawMiddleR3 (coreOfR3 B)) : toPort (ofPort T) = T := rfl

theorem nonsingular_iff {B : Section10SkeletonR3.BlueprintR3 E}
    (T : Section10SkeletonR3.RawMiddleR3 B) :
    Section10SkeletonR3.AugmentedNonsingularTargetR3 T ↔
      H2R5Port.AugmentedNonsingularTargetR3 (toPort T) := Iff.rfl

theorem Bdescending_eq {B : Section10SkeletonR3.BlueprintR3 E}
    (T : Section10SkeletonR3.RawMiddleR3 B) (i : ℕ) (k : Fin (B.raw.Bhandles i).three) :
    T.Bdescending i k = (toPort T).Bdescending i k := rfl
theorem Bascending_eq {B : Section10SkeletonR3.BlueprintR3 E}
    (T : Section10SkeletonR3.RawMiddleR3 B) (i : ℕ) (j : Fin (B.raw.Bhandles i).two) :
    T.Bascending i j = (toPort T).Bascending i j := rfl
theorem trace_eq (B : Section10SkeletonR3.BlueprintR3 E) :
    (coreOfR3 B).BhandleTrace = B.BhandleTrace := rfl

end RevH2
