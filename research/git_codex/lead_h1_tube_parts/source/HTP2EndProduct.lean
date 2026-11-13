import HTP2CenterCoordinates
import HA3Flow
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap Classical
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Product data at one physical end, retaining explicit inverses and the physical strata. -/
structure HTP2EndProduct (B : Type) [TopologicalSpace B] [ChartedSpace Euclidean4 B]
    (U : Opens P) (s : Side) where
  A : Set (W U)
  open_A : IsOpen A
  pi : W U → B
  height : W U → ℝ
  embed : B × ℝ → W U
  pi_smooth : ContMDiffOn nativeModel 𝓘(ℝ,Euclidean4) ∞ pi A
  height_smooth : ContMDiff nativeModel 𝓘(ℝ) ∞ height
  embed_smooth : ContMDiffOn (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ)) nativeModel ∞ embed
    (univ ×ˢ Ico 0 (1/2))
  embed_continuous : Continuous embed
  embed_props : ∀ b t, 0 ≤ t → t < 1/2 →
    pi (embed (b,t)) = b ∧ height (embed (b,t)) = t ∧ embed (b,t) ∈ A
  inverse_props : ∀ w ∈ A, 0 ≤ height w ∧ height w < 1/2 ∧ embed (pi w,height w) = w
  side : ∀ w ∈ A, height w = 0 → w ∈ sideSet U s
  off_side : ∀ w ∈ A, 0 < height w → w ∈ interiorStratum U

/-- The bottom product, supplied by the actual capped product inclusion. -/
def htp2_bottom_product : HTP2EndProduct P U .bottom where
  A := {w | haHeight U w < 1/2}
  open_A := isOpen_Iio.preimage haHeight_smooth.continuous
  pi := haPi U
  height := haHeight U
  embed := haIb U
  pi_smooth := haPi_smooth.contMDiffOn
  height_smooth := haHeight_smooth
  embed_smooth := haIb_smooth
  embed_continuous := haIb_continuous
  embed_props b t ht0 ht1 := by
    refine ⟨rfl,haHeight_haIb _ ht0 ht1.le,?_⟩
    change haHeight U (haIb U (b,t)) < 1/2
    rwa [haHeight_haIb _ ht0 ht1.le]
  inverse_props w hw := by
    refine ⟨w.val.2.2.1,hw,?_⟩
    refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
    change max 0 (min (1/2) (haHeight U w)) = haHeight U w
    rw [min_eq_right hw.le]
    exact max_eq_right (show 0 ≤ haHeight U w from w.val.2.2.1)
  side w _ hw := by
    change w ∈ range (bottom (U : Set P))
    rw [ha_range_bottom]
    exact hw
  off_side w hw ht := by
    apply ha_mem_interiorStratum
    · exact ne_of_gt ht
    · have h : haHeight U w < 1 := lt_trans hw (by norm_num)
      exact ne_of_lt h
end Poincare4D.H1.Handle
