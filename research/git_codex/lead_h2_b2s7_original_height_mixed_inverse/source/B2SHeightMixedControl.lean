import B2SHeightMixedInverse
import B2SHeightMixedOrbit

noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical RealInnerProductSpace

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap UpperTransverse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
  {X : OneCrossing C} (B : OriginalCommonRegularTube X)

/-- Near an admitted orbit point, compare the literal perpendicular
reads with the same-height orbit point using the actual inverse chart. -/
theorem exists_heightMixed_neighborhood {x : W U} (hx : x ∈ B.domain) (hγ : x ∈ range X.gamma)
    (hspan : transportedKernelSpan B x) :
    ∃ (I : HeightMixedLocalInverse B x) (O : Set (W U)) (K : ℝ),
      IsOpen O ∧ x ∈ O ∧ O ⊆ I.chart.source ∧ 0 < K ∧
        (∀ y ∈ O, commonCenter B (S.f y) ∈ O) ∧
        (∀ y ∈ O, PerpControlled B K y ∧
          ((heightMixed B y).2 = 0 ↔ y ∈ range X.gamma)) := by
  obtain ⟨I⟩ := exists_heightMixedLocalInverse B hx hγ hspan
  let e := I.chart.toOpenPartialHomeomorph
  let z := e x
  have hz : z ∈ e.target := e.map_source I.mem_source
  have he : e.symm z = x := e.left_inv I.mem_source
  let g := fun a : HeightMixedSpace C => (commonLowerPerp B (e.symm a), commonUpperPerp B (e.symm a))
  have hi := I.chart.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds hz)
  have hg : ContDiffAt ℝ ∞ g z := by
    have h := (commonPerps_smooth B).contMDiffAt (B.open_tube.mem_nhds (he.symm ▸ hx))
    exact (h.comp z hi).contDiffAt
  obtain ⟨k,T,hT,hLip⟩ := (hg.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
  obtain ⟨N,hNT,hN,hzN⟩ := _root_.mem_nhds_iff.mp hT
  let O₀ := e.source ∩ (e : W U → HeightMixedSpace C) ⁻¹' N
  let F := commonCenter B ∘ S.f
  let O := O₀ ∩ F ⁻¹' O₀
  have hO₀ : IsOpen O₀ := e.isOpen_inter_preimage hN
  have hF : Continuous F := (commonCenter_continuous B).comp S.smooth.continuous
  have hO : IsOpen O := hO₀.inter (hO₀.preimage hF)
  have hx₀ : x ∈ O₀ := ⟨I.mem_source,hzN⟩
  have hxO : x ∈ O := ⟨hx₀, by
    change F x ∈ O₀
    have hFx : F x = x := commonCenter_eq_of_orbit B hx hγ
    rwa [hFx]⟩
  have hcenter (y : W U) (hy : y ∈ O) : F y ∈ O := by
    have hFy₀ : F y ∈ O₀ := hy.2
    have hyB : y ∈ B.domain := I.source_in_tube hy.1.1
    have ht : S.f (F y) = S.f y := commonCenter_height B (Ioo_subset_Icc_self (B.height_mem hyB))
    exact ⟨hFy₀, by
      change commonCenter B (S.f (F y)) ∈ O₀
      rw [ht]
      exact hFy₀⟩
  refine ⟨I,O,(k : ℝ) + 1,hO,hxO,fun _ hy => hy.1.1,by positivity,hcenter,?_⟩
  intro y hy
  let y₀ := F y
  have hy₀ := hcenter y hy
  have hyB := I.source_in_tube hy.1.1
  have hγ₀ : y₀ ∈ range X.gamma := commonCenter_on_orbit B _
  have hmark := heightMixed_on_center B (B.height_mem hyB)
  have hperp := (heightMixed_and_perps_on_orbit B (I.source_in_tube hy₀.1.1) hγ₀).2
  have h₁ : e y = heightMixed B y := I.reads hy.1.1
  have h₂ : e y₀ = (S.f y,0,0) := (I.reads hy₀.1.1).trans hmark
  have hd : dist (e y) (e y₀) = ‖(heightMixed B y).2‖ := by
    rw [h₁,h₂]
    change dist (S.f y,(heightMixed B y).2) (S.f y,0) = ‖(heightMixed B y).2‖
    rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)]
  have hbound := hLip.dist_le_mul (e y) (hNT hy.1.2) (e y₀) (hNT hy₀.1.2)
  have hg' (a : W U) (ha : a ∈ e.source) :
      g (e a) = (commonLowerPerp B a,commonUpperPerp B a) := by simp only [g,e.left_inv ha]
  rw [hg' _ hy.1.1, hg' _ hy₀.1.1, hperp.1, hperp.2, hd] at hbound
  have hn : ‖(commonLowerPerp B y,commonUpperPerp B y)‖ ≤ (k : ℝ) * ‖(heightMixed B y).2‖ :=
    by
      change dist (commonLowerPerp B y,commonUpperPerp B y) 0 ≤
        (k : ℝ) * ‖(heightMixed B y).2‖ at hbound
      rwa [dist_zero_right] at hbound
  have hk : (k : ℝ) * ‖(heightMixed B y).2‖ ≤ ((k : ℝ) + 1) * ‖(heightMixed B y).2‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  refine ⟨⟨(norm_fst_le _).trans (hn.trans hk), (norm_snd_le _).trans (hn.trans hk)⟩,?_⟩
  constructor
  · intro h0
    have hE : e y = e y₀ := by
      rw [h₁,h₂]
      exact Prod.ext rfl h0
    rwa [e.injOn hy.1.1 hy₀.1.1 hE]
  · intro h
    exact congrArg Prod.snd (heightMixed_and_perps_on_orbit B hyB h).1

end Poincare4D.B2S
