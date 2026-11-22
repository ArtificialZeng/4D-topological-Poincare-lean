import H2FNativeCellR3

noncomputable section
set_option autoImplicit false
open Set Metric Filter TopologicalSpace Topology Function
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

namespace Poincare4D.H2F

open ProperCobordism Section10Skeleton NativeComparisonTransport B2S

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] [T2Space P] {U : Opens P}
  {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}

/-- The actual scalar and uniqueness requirements of `NativeCutR2`. -/
private structure CriticalWindow (S : MorseState D) (p : Crit S) where
  below : ℝ
  above : ℝ
  levels : 0 < below ∧ below < S.f p ∧ S.f p < above ∧ above < 1
  onlyCritical : ∀ q ∈ Crit S, S.f q ∈ Icc below above → q = p.val

private theorem criticalWindow_of_injOn (p : Crit S) (hp : S.f p ∈ Ioo (0 : ℝ) 1)
    (distinct : InjOn S.f (Crit S)) : Nonempty (CriticalWindow S p) := by
  let other := S.f '' (Crit S \ {p.val})
  have hclosed : IsClosed other := ((S.critical.subset sdiff_subset).image S.f).isClosed
  have hpNot : S.f p ∉ other := by
    rintro ⟨q,hq,heq⟩
    exact hq.2 (distinct hq.1 p.property heq)
  obtain ⟨r,hr,hrBall⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_Ioo.sdiff hclosed).mem_nhds ⟨hp,hpNot⟩)
  let lo := S.f p - r / 2
  let hi := S.f p + r / 2
  have hband {t : ℝ} (ht : t ∈ Icc lo hi) : t ∈ Ioo (0 : ℝ) 1 \ other := by
    apply hrBall
    rw [mem_ball,Real.dist_eq,abs_lt]
    change S.f p - r / 2 ≤ t ∧ t ≤ S.f p + r / 2 at ht
    constructor <;> linarith [ht.1,ht.2]
  have hLoHi : lo ≤ hi := by dsimp [lo,hi]; linarith
  have hLo := (hband (show lo ∈ Icc lo hi from ⟨le_rfl,hLoHi⟩)).1.1
  have hHi := (hband (show hi ∈ Icc lo hi from ⟨hLoHi,le_rfl⟩)).1.2
  refine ⟨⟨lo,hi,⟨hLo,by dsimp [lo]; linarith,by dsimp [hi]; linarith,hHi⟩,?_⟩⟩
  intro q hq hqHeight
  by_contra hne
  exact (hband hqHeight).2 ⟨q,⟨hq,hne⟩,rfl⟩

/-- NON-VACUOUS scalar cut data for all four actual critical points of the
ordered native benchmark. A cut has two distinct interior regular values
and isolates its unique critical value on a closed band. -/
theorem ordered_native_windows_R3 :
    ∃ (T : MorseState productBoundaryR2) (p r s q : Crit T),
      Crit T = {p.val,r.val,s.val,q.val} ∧
      Index T p = 2 ∧ Index T r = 2 ∧ Index T s = 3 ∧ Index T q = 3 ∧
      T.f p < T.f r ∧ T.f r < T.f s ∧ T.f s < T.f q ∧
      Allowed T {2,3} ∧ Ordered T ∧
      ∀ c : Crit T, ∃ a b : ℝ,
        (0 < a ∧ a < T.f c ∧ T.f c < b ∧ b < 1) ∧
        (∀ z ∈ Crit T, T.f z ∈ Icc a b → z = c.val) := by
  obtain ⟨T,p,r,s,q,hcrit,hp,hr,hs,hq,hpr,hrs,hsq,hallowed,hordered,hmin,hmax⟩ :=
    ordered_native_state_with_intermediate_critical_R3
  have hcases {x : W productCapR2} (hx : x ∈ Crit T) :
      x = p.val ∨ x = r.val ∨ x = s.val ∨ x = q.val := by
    rwa [hcrit,mem_insert_iff,mem_insert_iff,mem_insert_iff,mem_singleton_iff] at hx
  have distinct : InjOn T.f (Crit T) := by
    intro x hx y hy he
    rcases hcases hx with rfl | rfl | rfl | rfl <;>
      rcases hcases hy with rfl | rfl | rfl | rfl <;>
      first | rfl | change _ = _ at he; exfalso; linarith
  refine ⟨T,p,r,s,q,hcrit,hp,hr,hs,hq,hpr,hrs,hsq,hallowed,hordered,?_⟩
  intro c
  have interiorHeight : T.f c ∈ Ioo (0 : ℝ) 1 := by
    rcases c with ⟨x,hx⟩
    change T.f x ∈ Ioo (0 : ℝ) 1
    rcases hcases hx with rfl | rfl | rfl | rfl <;>
      constructor <;> linarith
  obtain ⟨J⟩ := criticalWindow_of_injOn c interiorHeight distinct
  exact ⟨J.below,J.above,J.levels,J.onlyCritical⟩

/-- The side of the actual product used in the native tests is empty. -/
theorem native_product_side_empty_R3 : productTriadR2.side = ∅ := rfl

end Poincare4D.H2F
