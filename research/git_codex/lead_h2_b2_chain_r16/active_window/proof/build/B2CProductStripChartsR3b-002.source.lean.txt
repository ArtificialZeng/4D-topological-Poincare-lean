import B2CProductBirthBoxR3b
import B2CCompactWindowBackgroundR3

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Topology
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open scoped Classical in
def b2cPairFinsetR3b {P : Type} [TopologicalSpace P] {U : Opens P} (p q : W U) :
    Finset (W U) := {p,q}

@[simp] theorem mem_b2cPairFinsetR3b {P : Type} [TopologicalSpace P] {U : Opens P}
    {x p q : W U} : x ∈ b2cPairFinsetR3b (P := P) (U := U) p q ↔ x = p ∨ x = q := by
  classical simp [b2cPairFinsetR3b]

namespace B2CProductBornStateR3b
variable (B : B2CProductBornStateR3b)

theorem born_points_in_band {y : E5} (hy : y ∈ B.box) :
    B.T.val.f (B.e y) ∈ Ioo productBirthOuterA productBirthOuterB := by
  rw [B.height]
  exact B.birth.new_band y (B.core_in (B.box_in_core hy))

theorem p_in_band : B.T.val.f B.p ∈ Ioo productBirthOuterA productBirthOuterB :=
  B.born_points_in_band (B.openBox_sub (B.center_in
    ⟨by linarith [B.r_pos],le_rfl⟩))

theorem q_in_band : B.T.val.f B.q ∈ Ioo productBirthOuterA productBirthOuterB :=
  B.born_points_in_band (B.openBox_sub (B.center_in
    ⟨le_rfl,by linarith [B.r_pos]⟩))

theorem critical_p : B.p ∈ Crit B.T.val := by rw [B.critical]; simp
theorem critical_q : B.q ∈ Crit B.T.val := by rw [B.critical]; simp

theorem distinct_pq : B.p ≠ B.q := B.birth.distinct

theorem pq_height : B.T.val.f B.p < B.T.val.f B.q := by
  rw [B.p_height,B.q_height]
  have hr := pow_pos B.r_pos 3
  change 1/2 - 2 * B.r^3 < 1/2 + 2 * B.r^3
  linarith

def critPair : Finset ProductNativeR3b := b2cPairFinsetR3b (P := Sphere4) (U := productCapR2) B.p B.q

theorem critical_pair_at (x : ProductNativeR3b) :
    x ∈ B.critPair ↔ B.T.val.f x ∈ Ioo productBirthOuterA productBirthOuterB ∧
      IsCriticalPointAt nativeModel B.T.val.f x := by
  classical
  have hc : IsCriticalPointAt nativeModel B.T.val.f x ↔ x = B.p ∨ x = B.q := by
    have h : (IsCriticalPointAt nativeModel B.T.val.f x) ↔ x ∈ Crit B.T.val :=
      ⟨(fun hx => ⟨mem_univ x,hx⟩), fun hx => hx.2⟩
    rw [h,B.critical]
    rfl
  rw [hc]
  simp only [critPair,mem_b2cPairFinsetR3b]
  exact ⟨fun h => ⟨h.elim (fun e => e.symm ▸ B.p_in_band)
    (fun e => e.symm ▸ B.q_in_band),h⟩,fun h => h.2⟩

end B2CProductBornStateR3b

structure B2CAlignedBirthChartR3b (B : B2CProductBornStateR3b) (upper : Bool) where
  d : MorseNormalChart fiveModel B.T.val.f (B.e (axis (birthCenterR3b B.r upper)))
  n : PartialDiffeomorph 𝓘(ℝ,E5) 𝓘(ℝ,E5) E5 E5 ∞
  read : d.χ = (n.symm.trans B.e5).toOpenPartialHomeomorph
  source_in : n.source ⊆ B.patch upper
  coord : (n : E5 → E5) = birthNormalCoordR3b B.r upper
  axial_in : ∀ y ∈ n.source, |y 0 - birthCenterR3b B.r upper| < B.r
  index : d.k = birthMorseIndexR3b upper
  radius : 8*d.r₀ < d.R
  patch_in : d.χ '' ball 0 d.R' ⊆ B.e '' B.patch upper

theorem exists_aligned_birth_chartR3b (B : B2CProductBornStateR3b) (upper : Bool) :
    Nonempty (B2CAlignedBirthChartR3b B upper) := by
  obtain ⟨d,n,hχ,hsrc,hn,hax,hk,hrad,hpatch⟩ := B.exists_box_chart upper
  exact ⟨⟨d,n,hχ,hsrc,hn,hax,hk,hrad,hpatch⟩⟩

namespace B2CProductBornStateR3b

variable (B : B2CProductBornStateR3b)
variable (P : B2CAlignedBirthChartR3b B false) (Q : B2CAlignedBirthChartR3b B true)

open Classical in
def alignedCharts (p : ProductNativeR3b) (hp : p ∈ B.critPair) :
    MorseNormalChart fiveModel B.T.val.f p :=
  if he : p = B.p then he.symm ▸ P.d
  else
    have hEq : p = B.q := by
      have h : p = B.p ∨ p = B.q := by simpa [critPair] using hp
      exact h.resolve_left he
    hEq.symm ▸ Q.d

theorem alignedCharts_p (hp : B.p ∈ B.critPair) : B.alignedCharts P Q B.p hp = P.d := by
  classical simp [alignedCharts] <;> rfl

theorem alignedCharts_q (hq : B.q ∈ B.critPair) : B.alignedCharts P Q B.q hq = Q.d := by
  classical simp [alignedCharts,B.distinct_pq.symm] <;> rfl

theorem critical_room_separation :
    Disjoint (B.e '' B.patch false) (B.e '' B.patch true) := by
  apply disjoint_left.mpr
  rintro _ ⟨y,hy,rfl⟩ ⟨z,hz,he⟩
  have eq := B.e.toOpenPartialHomeomorph.injOn (B.box_source (B.openBox_sub hz.1))
    (B.box_source (B.openBox_sub hy.1)) he
  exact disjoint_left.mp B.patch_disjoint hy (eq ▸ hz)

theorem box_patch_in_strip (upper : Bool) :
    B.e '' B.patch upper ⊆ B.T.val.f ⁻¹' Ioo productBirthOuterA productBirthOuterB := by
  rintro _ ⟨y,hy,rfl⟩
  exact B.born_points_in_band (B.openBox_sub hy.1)

/-- The normalized-strip constructor can use the selected charts, rather
than choosing Morse charts whose axes need not agree with the birth. -/
theorem chart_backgroundR3b :
    ∃ G : NativeChartBackground productCapR2 B.T.val.f productBirthOuterA productBirthOuterB,
      ∃ he : G.crit = B.critPair, ∀ p hp, G.chart p hp = B.alignedCharts P Q p (he ▸ hp) := by
  classical
  let : CompactSpace ProductNativeR3b := ⟨productTriadR2.compact⟩
  let chart := B.alignedCharts P Q
  have cases (x : ProductNativeR3b) (hx : x ∈ B.critPair) : x = B.p ∨ x = B.q := by
    simpa [critPair] using hx
  have hp0 : ∀ hp, chart B.p hp = P.d := B.alignedCharts_p P Q
  have hq0 : ∀ hq, chart B.q hq = Q.d := B.alignedCharts_q P Q
  have hrad (p : ProductNativeR3b) (hp : p ∈ B.critPair) :
      8*(chart p hp).r₀ < (chart p hp).R := by
    rcases cases p hp with rfl | rfl
    · rw [hp0]; exact P.radius
    · rw [hq0]; exact Q.radius
  have hdj (p) (hp : p ∈ B.critPair) (q) (hq : q ∈ B.critPair) (hne : p ≠ q) :
      Disjoint ((chart p hp).χ '' ball 0 (chart p hp).R')
        ((chart q hq).χ '' ball 0 (chart q hq).R') := by
    rcases cases p hp with rfl | rfl <;> rcases cases q hq with rfl | rfl
    · exact (hne rfl).elim
    · rw [hp0,hq0]
      exact B.critical_room_separation.mono P.patch_in Q.patch_in
    · rw [hq0,hp0]
      exact (B.critical_room_separation.mono P.patch_in Q.patch_in).symm
    · exact (hne rfl).elim
  have hstrip (p) (hp : p ∈ B.critPair) :
      (chart p hp).χ '' ball 0 (chart p hp).R' ⊆
        B.T.val.f ⁻¹' Ioo productBirthOuterA productBirthOuterB := by
    rcases cases p hp with rfl | rfl
    · rw [hp0]
      exact P.patch_in.trans (B.box_patch_in_strip false)
    · rw [hq0]
      exact Q.patch_in.trans (B.box_patch_in_strip true)
  let K := B.T.val.f ⁻¹' Icc productBirthOuterA productBirthOuterB \ normalSmallBalls chart
  have hK : IsCompact K := by
    apply (isClosed_Icc.preimage B.T.val.smooth.continuous).isCompact.diff
    apply isOpen_iUnion
    intro q
    apply (chart q.1 q.2).isOpen_image_of_lt
    linarith [(chart q.1 q.2).hr₀R,(chart q.1 q.2).hRR',(chart q.1 q.2).hr₀]
  have hNoCrit (x : ProductNativeR3b) (hx : x ∈ K) :
      ¬ IsCriticalPointAt nativeModel B.T.val.f x := by
    intro hc
    have hx' : x ∈ Crit B.T.val := ⟨mem_univ _,hc⟩
    rw [B.critical] at hx'
    have hxC : x ∈ B.critPair := by simpa [critPair] using hx'
    apply hx.2
    apply mem_iUnion.mpr
    refine ⟨⟨x,hxC⟩,0,?_,(chart x hxC).hχ0⟩
    simpa only [mem_ofPred_eq,morseNorm_zero] using (chart x hxC).hr₀
  obtain ⟨F⟩ := b2c_native_regular_background_of_clear_window B.T.val.smooth K hK hNoCrit
    (fun _ hx => B.band_nativeInterior hx.1)
  exact ⟨⟨B.critPair,B.critical_pair_at,chart,hrad,hdj,hstrip,
    (fun p hp _ hx => B.band_nativeInterior (Ioo_subset_Icc_self (hstrip p hp hx))),hK,F⟩,
    rfl,fun _ _ => rfl⟩

end B2CProductBornStateR3b
end Poincare4D.B2S
