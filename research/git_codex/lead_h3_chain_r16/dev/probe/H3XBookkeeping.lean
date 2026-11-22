import H3XMiddleLeaves

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H3X

open OriginalCountableMorseDecomposition Section10Skeleton
open H2R5 H2R5PortBridge H3

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {T : RawMiddle B.core} {N : PassNormalization T} {C : PostPassConfiguration N}

/-- D1, F:3846–3850. The actual labels in M1, once supplied by the based paths,
die under the literal inclusion into M8. -/
theorem group_ring_after_first_death {ι : Type} [Fintype ι] (i : ℕ) (x : T.M1 i)
    (labels : ι → FundamentalGroup (T.M1 i) x) (w : ι → ℤ) :
    let m := FundamentalGroup.map (inc (T.M1 i) (T.M8 i) (T.firstIn i)) x
    (∑ j, MonoidAlgebra.single (m (labels j)) (w j)) =
      MonoidAlgebra.single (1 : FundamentalGroup (T.M8 i) ((inc _ _ (T.firstIn i)) x))
        (∑ j, w j) := by
  dsimp
  simp_rw [T.firstDeath i x]
  exact (map_sum (MonoidAlgebra.singleAddHom
    (1 : FundamentalGroup (T.M8 i) ((inc _ _ (T.firstIn i)) x))) w Finset.univ).symm

/-- D1. The integral entry in the actual post-pass configuration is delta. -/
theorem configuration_count_delta (C : PostPassConfiguration N) (i : ℕ)
    (k : Fin (B.core.raw.Xhandles i).three) (α : AIndex T i) :
    letI := C.finite i k α
    (∑ p : SheetIntersection N i k α, C.sign i k α p) =
      if k = (N.matching i).symm α then 1 else 0 := by
  classical
  let v : Fin (B.core.raw.Xhandles i).three → ℤ := fun l => if l = k then 1 else 0
  have h := C.coefficient_comparison i v α
  rw [N.delta] at h
  simp only [v, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  simpa [eq_comm] using h.symm

/-- D6, F:3880. Use the actual target frame as the source at every X tower. The
tower, pairing, coverage and attachment fields are literally the old fields. -/
def stationaryTowers (X : PostPassTowers N C) : PostPassTowers N C :=
  { X with sourceFrame := X.targetFrame, source_tower := X.target_tower }

theorem stationary_frames (X : PostPassTowers N C) (i : ℕ) (j : Fin (X.XT i).count) :
    (stationaryTowers X).sourceFrame i j = (stationaryTowers X).targetFrame i j := rfl

/-- D6, F:3880. The two heights in the same level agree at any actual point. -/
theorem heights_equal_at_shared_point {S : Set (W U)} (m : RelativeMorseData R S S) (x : S) :
    m.sourceHeight = m.targetHeight :=
  (m.source_level x).symm.trans (m.target_level x)

#print axioms group_ring_after_first_death
#print axioms configuration_count_delta
#print axioms stationary_frames
#print axioms heights_equal_at_shared_point
end Poincare4D.H3X
