import B2SOriginalMarkedNonlocal

noncomputable section
set_option autoImplicit false

open Set Metric Filter Function Topology TopologicalSpace Manifold
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap

attribute [local instance] finrank_real_complex_fact'
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {p : W U}
  {Q : OriginalOldFlowbox S p} {R a b ε : ℝ}
  {B : NativeBirthHeight S Q.chart a (S.f p) b}
  {F : NativeBirthField B (Q.chart '' ball (0:E5) (R/4))}
  (G : BornDeeperIncomingFlow (ε := ε) F)

omit [T2Space P] in
/-- The accepted chart really supplies an admitted compact strip past the
previous inner slice, with lateral invariance proved in its own coordinates. -/
theorem exists_originalMarkedLocalStrip (H : BornDeeperOutlet G) (hR : B.δ = R) :
    ∃ C : OriginalOldStrip F (S.f p-3*R/4) (S.f p-3*R/8),
      C.K = Q.chart '' bornOldBox (-3*R/4) (-3*R/8) (R/2) ∧ OriginalMarkedStripAdmission G C := by
  have hr : 0 < R := hR ▸ B.δ_pos
  let Y := bornOldBox (-3*R/4) (-3*R/8) (R/2)
  have hball (y : E5) (hy : y ∈ Y) : y ∈ ball (0:E5) R := by
    rw [mem_ball,dist_zero_right,pi_norm_lt_iff hr]
    intro j
    rw [Real.norm_eq_abs]
    by_cases hj : j = 0
    · subst j
      exact abs_lt.mpr ⟨by linarith [hy.2.1],by linarith [hy.2.2]⟩
    · exact (hy.1 j hj).trans_lt (by linarith)
  have hsource (y : E5) (hy : y ∈ Y) : y ∈ Q.chart.source :=
    B.ball_source (by rw [hR]; exact hball y hy)
  have hK : IsCompact (Q.chart '' Y) := (bornOldBox_compact _ _ _).image_of_continuousOn
    (Q.chart.contMDiffOn_toFun.continuousOn.mono hsource)
  have hclear : Q.chart '' Y ⊆ nonlocalOldRegion F := by
    rintro x ⟨y,hy,rfl⟩
    have hs : Q.chart y ∈ bornDeeperStrip Q R :=
      ⟨y,⟨hball y hy,by change y 0 < -R/4; linarith [hy.2.2]⟩,rfl⟩
    have hh := bornDeeperStrip_safe (F := F) hR hs
    have hyB : y ∈ ball (0:E5) B.δ := by rw [hR]; exact hball y hy
    exact ⟨hh.2.1,hh.2.2.1.1,
      fun hc => (disjoint_left.mp B.ball_regular (mem_image_of_mem _ hyB)) hc,hh.2.2.2.2.2⟩
  have hband (x : W U) (hx : x ∈ Q.chart '' Y) : S.f x ∈ Icc (S.f p-3*R/4) (S.f p-3*R/8) := by
    obtain ⟨y,hy,rfl⟩ := hx
    rw [Q.height y (hsource y hy)]
    exact ⟨by linarith [hy.2.1],by linarith [hy.2.2]⟩
  let C : OriginalOldStrip F (S.f p-3*R/4) (S.f p-3*R/8) :=
    ⟨Q.chart '' Y,hK,hclear,hband,by
      rintro _ ⟨y,hy,rfl⟩ hh
      right
      refine ⟨p,Q,y,hsource y hy,rfl,?_⟩
      have hlow : -3*R/4 < y 0 := by
        have h := hh.1
        rw [Q.height y (hsource y hy)] at h
        linarith
      have ht : (0:ℝ) < y 0 - (-3*R/4) := sub_pos.mpr hlow
      filter_upwards [Iio_mem_nhds ht] with t ht ht0
      refine ⟨_,?_,rfl⟩
      change (∀ j : Fin 5, j ≠ 0 → |(y-t • axis 1) j| ≤ R/2) ∧
        -3*R/4 ≤ (y-t • axis 1) 0 ∧ (y-t • axis 1) 0 ≤ -3*R/8
      refine ⟨fun j hj => ?_,?_⟩
      · simpa [axis,hj] using hy.1 j hj
      · have ht' : t < y 0-(-3*R/4) := ht
        simp only [Pi.sub_apply,Pi.smul_apply,axis,ite_true,smul_eq_mul,mul_one]
        exact ⟨by linarith,by linarith [hy.2.2]⟩⟩
  refine ⟨C,rfl,⟨by linarith,by linarith,?_⟩⟩
  intro t ht z
  refine ⟨bornDeeperCoord G (t,z),?_,rfl⟩
  refine ⟨fun j hj => ?_,?_⟩
  · rw [bornDeeperCoord_lateral G t z hj]
    exact (H.face z).1.1 j hj
  · rw [bornDeeperCoord_axis G H t z]
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩

end Poincare4D.B2S
