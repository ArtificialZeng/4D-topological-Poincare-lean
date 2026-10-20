import OriginalChartedNeatTubeFamily
import ActualEnlargedTailConnectivity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualEnlargedTailFrontier
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalDisjointEndTubes
  ActualOriginalTransverseEndTubes ActualRetainedTubePieces ActualOriginalNeatTube
  OriginalFiniteNeatTubeFamily OriginalChartedNeatTubeFamily ActualEnlargedTailConnectivity
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] [T2Space M]
variable {f : M → ℝ} {a : ℝ} {n : ℕ} {D S : Set M}
  {p q : Fin n → M} {γ : Fin n → ℝ → M} {V : Fin n → Set M}
  {T : ∀ i, RegularArcTube D (p i) (q i)}
  {B : TransverseTubeFamily f a D p q γ V T} {C : RetainedTubeFamily B S}
-- Q:ChartedFiniteNeatTubeFamily C; real enlargedTail Q.family is DS134 definition.

/-- CP1: the literal open parameter cylinder `0 < t < 1`, `‖v‖ < radius` of
the actual charted neat tube, mapped by the SAME partial ambient chart, is an
open subset of the real enlarged physical tail.  The whole closed parameter
domain is used for `Q.chart_map` and `Q.source`; no interior inclusion is
assumed. -/
theorem actual_tube_inner_mem_interior
    (Q : ChartedFiniteNeatTubeFamily C)
    (x : Σ i : Fin n, Fin (C.pieces i).count) (t : ℝ) (v : Fin 3 → ℝ)
    (ht0 : 0 < t) (ht1 : t < 1) (hv : ‖v‖ < (Q.family.tubes x).radius) :
    Q.charts x (t, v) ∈ interior (enlargedTail Q.family) := by
  let N := Q.family.tubes x
  let A := Q.charts x
  let U : Set ArcParameters := {w | 0 < w.1 ∧ w.1 < 1 ∧ ‖w.2‖ < N.radius}
  have hU : U = {w : ArcParameters | 0 < w.1} ∩ {w | w.1 < 1} ∩
      {w | ‖w.2‖ < N.radius} := by
    ext w
    simp [U, and_assoc]
  have hUopen : IsOpen U := by
    rw [hU]
    exact ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have hUsource : U ⊆ A.source := by
    intro w hw
    obtain ⟨hw0, hw1, hwr⟩ := hw
    let z : ClosedArcTubeDomain N.radius :=
      (⟨w.1, ⟨le_of_lt hw0, le_of_lt hw1⟩⟩,
       ⟨w.2, by
         rw [Metric.mem_closedBall, dist_zero_right]
         exact le_of_lt hwr⟩)
    have h := Q.source x z
    simpa [A, N, z] using h
  have hImageOpen : IsOpen (A.toOpenPartialHomeomorph '' U) :=
    A.toOpenPartialHomeomorph.isOpen_image_of_subset_source hUopen hUsource
  have hImageSub : A.toOpenPartialHomeomorph '' U ⊆ enlargedTail Q.family := by
    rintro y ⟨w, hw, rfl⟩
    obtain ⟨hw0, hw1, hwr⟩ := hw
    let z : ClosedArcTubeDomain N.radius :=
      (⟨w.1, ⟨le_of_lt hw0, le_of_lt hw1⟩⟩,
       ⟨w.2, by
         rw [Metric.mem_closedBall, dist_zero_right]
         exact le_of_lt hwr⟩)
    have hmap : N.map z = A w := by
      have h := Q.chart_map x z
      simpa [A, N, z] using h
    have hy : A w ∈ ⋃ y : Σ i : Fin n, Fin (C.pieces i).count,
        range (Q.family.tubes y).map :=
      Set.mem_iUnion.mpr ⟨x, ⟨z, hmap⟩⟩
    change A w ∈ S ∪ ⋃ y : Σ i : Fin n, Fin (C.pieces i).count,
      range (Q.family.tubes y).map
    exact Or.inr hy
  have hmem : A (t, v) ∈ A.toOpenPartialHomeomorph '' U :=
    ⟨(t, v), ⟨ht0, ht1, hv⟩, rfl⟩
  have hmem' : Q.charts x (t, v) ∈ A.toOpenPartialHomeomorph '' U := by
    simpa [A] using hmem
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (hImageOpen.mem_nhds hmem') hImageSub)

/-- CP2: the literal lateral sphere `0 < t < 1`, `‖v‖ = radius` of the actual
charted neat tube lies on the topological frontier of the real enlarged tail.
The outward normal points `(t, (1+u) smul v)` are outside the tail: the closed
own normal disk misses `S`, disjointness of the whole closed tube ranges
removes the other tubes, and injectivity of the SAME partial ambient chart
rules out the own tube beyond its closed radius.  No metric on `M` is used. -/
theorem actual_tube_lateral_mem_frontier
    (Q : ChartedFiniteNeatTubeFamily C) (hS : IsClosed S)
    (x : Σ i : Fin n, Fin (C.pieces i).count) (t : ℝ) (v : Fin 3 → ℝ)
    (ht0 : 0 < t) (ht1 : t < 1) (hv : ‖v‖ = (Q.family.tubes x).radius) :
    Q.charts x (t, v) ∈ frontier (enlargedTail Q.family) := by
  let N := Q.family.tubes x
  let A := Q.charts x
  let e := A.toOpenPartialHomeomorph
  let p := A (t, v)
  let z0 : ClosedArcTubeDomain N.radius :=
    (⟨t, ⟨le_of_lt ht0, le_of_lt ht1⟩⟩,
     ⟨v, by rw [Metric.mem_closedBall, dist_zero_right, hv]⟩)
  have hsrc0 : (t, v) ∈ A.source := by
    have h := Q.source x z0
    simpa [A, N, z0] using h
  have hmap0 : N.map z0 = p := by
    have h := Q.chart_map x z0
    simpa [A, N, z0, p] using h
  have hp_range : p ∈ range N.map := ⟨z0, hmap0⟩
  have hp_tail : p ∈ enlargedTail Q.family := by
    change p ∈ S ∪ ⋃ y : Σ i : Fin n, Fin (C.pieces i).count,
      range (Q.family.tubes y).map
    exact Or.inr (Set.mem_iUnion.mpr ⟨x, hp_range⟩)
  -- All the remaining pieces of the tail are closed and miss the own closed
  -- normal disk at this internal time.
  let Other : Set M := ⋃ y : {y : Σ i : Fin n, Fin (C.pieces i).count // y ≠ x},
    range (Q.family.tubes y.1).map
  let B : Set M := S ∪ Other
  have hOtherClosed : IsClosed Other := by
    change IsClosed (⋃ y : {y : Σ i : Fin n, Fin (C.pieces i).count // y ≠ x},
      range (Q.family.tubes y.1).map)
    exact isClosed_iUnion_of_finite
      (fun y => (Q.family.tubes y.1).embedding.isClosed_range)
  have hBclosed : IsClosed B := by
    change IsClosed (S ∪ Other)
    exact hS.union hOtherClosed
  have hpS : p ∉ S := by
    rw [← hmap0]
    exact N.interior_outside z0 ht0 ht1
  have hpOther : p ∉ Other := by
    intro hpO
    change p ∈ ⋃ y : {y : Σ i : Fin n, Fin (C.pieces i).count // y ≠ x},
      range (Q.family.tubes y.1).map at hpO
    rw [Set.mem_iUnion] at hpO
    obtain ⟨y, hy⟩ := hpO
    exact (Set.disjoint_left.mp (Q.family.disjoint (Ne.symm y.2))) hp_range hy
  have hpB : p ∉ B := by
    intro hp
    change p ∈ S ∪ Other at hp
    rw [Set.mem_union] at hp
    rcases hp with hpS' | hpO'
    · exact hpS hpS'
    · exact hpOther hpO'
  have hBopen : IsOpen Bᶜ := hBclosed.isOpen_compl
  have hpBc : p ∈ Bᶜ := hpB
  -- The actual outward normal path in the SAME chart.
  let φ : ℝ → ArcParameters := fun u => (t, (1 + u) • v)
  let qfun : ℝ → M := fun u => A (φ u)
  have hφ0 : φ 0 = (t, v) := by
    simp [φ]
  have hφcont : ContinuousAt φ 0 := by
    have h : ContinuousAt (fun u : ℝ => (t, (1 + u) • v)) 0 := by fun_prop
    simpa [φ] using h
  have hAcont : ContinuousAt A (t, v) :=
    (A.contMDiffOn_toFun.continuousOn).continuousAt
      (A.open_source.mem_nhds hsrc0)
  have hqcont : ContinuousAt qfun 0 := by
    have hAcont' : ContinuousAt A (φ 0) := by simpa [hφ0] using hAcont
    simpa [qfun, Function.comp_def] using hAcont'.comp hφcont
  have hqtend : Filter.Tendsto qfun (𝓝[>] (0:ℝ)) (𝓝 p) := by
    have h : Filter.Tendsto qfun (𝓝[>] (0:ℝ)) (𝓝 (qfun 0)) :=
      hqcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa [qfun, p, hφ0] using h
  have hsrc_ev : ∀ᶠ u in 𝓝[>] (0:ℝ), φ u ∈ A.source := by
    have hmem : A.source ∈ 𝓝 (φ 0) := by
      simpa [hφ0] using A.open_source.mem_nhds hsrc0
    have h : Filter.Tendsto φ (𝓝[>] (0:ℝ)) (𝓝 (φ 0)) :=
      hφcont.tendsto.mono_left nhdsWithin_le_nhds
    exact h.eventually hmem
  have hB_ev : ∀ᶠ u in 𝓝[>] (0:ℝ), qfun u ∈ Bᶜ := by
    have hmem : Bᶜ ∈ 𝓝 p := hBopen.mem_nhds hpBc
    exact hqtend.eventually hmem
  have hu_ev : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := by
    have h : (Set.Ioi (0:ℝ)) ∈ 𝓝[>] (0:ℝ) := self_mem_nhdsWithin
    exact h
  have hnorm (u : ℝ) (hu : 0 < u) :
      ‖(1 + u) • v‖ = (1 + u) * N.radius := by
    have h1u : (0:ℝ) < 1 + u := by linarith
    calc
      ‖(1 + u) • v‖ = ‖(1 + u : ℝ)‖ * ‖v‖ := norm_smul (1 + u) v
      _ = (1 + u) * ‖v‖ := by rw [Real.norm_eq_abs, abs_of_pos h1u]
      _ = (1 + u) * N.radius := by rw [hv]
  -- Every sufficiently small outward point is outside the enlarged tail.
  have hout_ev : ∀ᶠ u in 𝓝[>] (0:ℝ), qfun u ∉ enlargedTail Q.family := by
    filter_upwards [hsrc_ev, hB_ev, hu_ev] with u hsrc_u hB_u hu
    have hB_u' : qfun u ∉ B := hB_u
    have hB_u'' : qfun u ∉ S ∪ Other := hB_u'
    intro htail
    have htail' : qfun u ∈ S ∪ ⋃ y : Σ i : Fin n, Fin (C.pieces i).count,
        range (Q.family.tubes y).map := htail
    rw [Set.mem_union] at htail'
    rcases htail' with hSq | hUn
    · exact hB_u'' (Or.inl hSq)
    · rw [Set.mem_iUnion] at hUn
      obtain ⟨y, hy⟩ := hUn
      by_cases hyx : y = x
      · rw [hyx] at hy
        change qfun u ∈ range N.map at hy
        rw [Set.mem_range] at hy
        obtain ⟨z, hz⟩ := hy
        have hzsrc : ((z.1 : ℝ), (z.2 : Fin 3 → ℝ)) ∈ A.source := by
          have h := Q.source x z
          simpa [A, N] using h
        have hcm : N.map z = A ((z.1 : ℝ), (z.2 : Fin 3 → ℝ)) := by
          simpa [A, N] using Q.chart_map x z
        have hfun : A ((z.1 : ℝ), (z.2 : Fin 3 → ℝ)) = A (φ u) := by
          rw [← hcm]
          simpa [qfun] using hz
        have heq : ((z.1 : ℝ), (z.2 : Fin 3 → ℝ)) = φ u :=
          e.injOn hzsrc hsrc_u hfun
        have hz2 : (z.2 : Fin 3 → ℝ) = (1 + u) • v := by
          have h := congrArg (fun w : ArcParameters => w.2) heq
          simpa [φ] using h
        have hzle : ‖(z.2 : Fin 3 → ℝ)‖ ≤ N.radius := by
          have h : dist (z.2 : Fin 3 → ℝ) 0 ≤ N.radius := z.2.property
          simpa [dist_zero_right] using h
        have hgt : N.radius < ‖(1 + u) • v‖ := by
          rw [hnorm u hu]
          nlinarith [N.radius_pos]
        rw [hz2] at hzle
        linarith
      · exact hB_u'' (Or.inr (Set.mem_iUnion.mpr ⟨⟨y, hyx⟩, hy⟩))
  have hp_closure_compl : p ∈ closure ((enlargedTail Q.family)ᶜ) :=
    mem_closure_of_tendsto hqtend hout_ev
  have hp_frontier : p ∈ frontier (enlargedTail Q.family) := by
    rw [frontier_eq_closure_inter_closure]
    exact ⟨subset_closure hp_tail, hp_closure_compl⟩
  exact hp_frontier

end Poincare4D.ActualEnlargedTailFrontier
