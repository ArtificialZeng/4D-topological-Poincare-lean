import R11FExitReadR3

noncomputable section

namespace Poincare4D.R11F.R3

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5Port H2R5PortBridge H3 H45 H456

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {C : CanonicalReturns seed}

def upperObstacles (C : CanonicalReturns seed) (i : ℕ) : Set (W U) :=
  ⋃ j, (C.h3.toR3.T.withPostPass C.h3.toR3.X).Bascending (i+1) j

/-- The same `offB` equation clears the actual minus starting point
from every original ascending carrier of its B chunk. -/
theorem canonical_minusSource_clear (b : CanonicalBAction C)
    (i : ℕ) (c : (canonicalR3World C).M i) (s : Sphere2) :
    minusSource (canonicalR3World C) b i c s ∉ upperObstacles C i := by
  intro h
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  let d := (C.h3.toR3.a.ksrc (i+1)).minusIndex c
  let p := (canonicalR3World C).rawD i c s
  have hp : p ∈ (C.h3.toR3.T.withPostPass C.h3.toR3.X).Bdescending (i+1) d :=
    ⟨_,mem_range_self s,rfl⟩
  exact Set.disjoint_left.mp (b.offB (i+1) d j) ⟨p,hp,rfl⟩ hj

/-- The remaining local comparisons at the moved plus points. A common
cut is read inside each chosen signed window. -/
structure CanonicalPlusExitPatches (b : CanonicalBAction C) where
  cutHeight : ∀ i, (canonicalR3World C).P i → ℝ
  patch : ∀ i c s, ExitPatch (canonicalR3World C) (plusSource (canonicalR3World C) b i c)
    (lowerObstacles C.h3.toR3 i) (C.h3.toR3.T.M2 i) (H3.dir i) (cutHeight i c) s
  initial_neg : ∀ i c s,
    H3.dir i * (C.joint.flowExport.flow.height (C.joint.flowExport.flow.map 0
      (plusSource (canonicalR3World C) b i c s)) - cutHeight i c) < 0

structure CanonicalMinusExitPatches (b : CanonicalBAction C) where
  cutHeight : ∀ i, (canonicalR3World C).M i → ℝ
  patch : ∀ i c s, ExitPatch (canonicalR3World C) (minusSource (canonicalR3World C) b i c)
    (upperObstacles C i) (C.h3.toR3.T.M2 i) (H3.dir i) (cutHeight i c) s

private theorem startRegular_of_actual_patch {b : CanonicalBAction C}
    (P : CanonicalPlusExitPatches b) (i : ℕ) (c : (canonicalR3World C).P i) (s : Sphere2) :
    plusSource (canonicalR3World C) b i c s ∉ criticalSet C.blueprint := by
  intro hc
  let A := P.patch i c s
  let x : A.carrier := ⟨s,interior_subset A.near⟩
  let w := plusSource (canonicalR3World C) b i c s
  have hfix (t : unitInterval) : A.band.trace (t,x) = w :=
    (A.band.trace_eq t x).trans
      (C.joint.flowExport.critical_fixed w hc _ (A.band.in_domain t x))
  have hread (t : unitInterval) : A.band.score (t,x) =
      H3.dir i * ((canonicalR3World C).height w - P.cutHeight i c) := by
    rw [A.score_read,hfix]
  have hdiff := ((A.band.bracket x).resolve_left (plusSource_clear (canonicalR3World C) b i c s)).2.2
    (show (0 : unitInterval) < 1 from zero_lt_one)
  exact (ne_of_lt hdiff) ((hread 0).trans (hread 1).symm)

def canonicalPlusComparison_of_exitPatches {b : CanonicalBAction C}
    (P : CanonicalPlusExitPatches b) : CanonicalPlusComparison b := fun i c =>
  let clear := plusSource_clear (canonicalR3World C) b i c
  let patches := P.patch i c
  { duration := gluedExitClock clear patches
    direction := gluedExitClock_pos clear patches (P.initial_neg i c)
    segment := (gluedExitTransport clear patches).segment
    startRegular := startRegular_of_actual_patch P i c
    levelHeight := P.cutHeight i c
    heightContinuous := gluedExit_height_continuous clear patches
    zero_read := gluedExit_trace_zero_read clear patches
    ends := fun s _ => ⟨(P.initial_neg i c s).le,(gluedExitClock_cut clear patches s).ge⟩ }

def canonicalMinusTransport_of_exitPatches {b : CanonicalBAction C}
    (P : CanonicalMinusExitPatches b) : CanonicalMinusTransport b where
  belt i c := gluedExitBelt (canonical_minusSource_clear b i c) (P.patch i c)
  flow i c := gluedExitTransport (canonical_minusSource_clear b i c) (P.patch i c)
  level i c := gluedExitBelt_level (canonical_minusSource_clear b i c) (P.patch i c)

end Poincare4D.R11F.R3
