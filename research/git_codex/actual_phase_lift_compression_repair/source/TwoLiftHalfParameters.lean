import TwoLiftHalfPath
import TwoLiftAngularBridge

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPhaseLiftCompression
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionWholeImage CompressionSphere

/-- Actual lower angular lift of the fixed source sphere. -/
def lowerParameters (θ ell : ℝ→ℝ) (p : CellBoundary 3) : ℝ × ℂ :=
  (θ (sh p),ell (sh p) • sxy p)
/-- Actual upper angular lift, pulled back along the literal cap reflection. -/
def upperParameters (θ ell : ℝ→ℝ) (p : CellBoundary 3) : ℝ × ℂ :=
  (θ (sh (capReflect p))-2*Real.pi,ell (sh (capReflect p)) • sxy (capReflect p))

theorem lowerParameters_continuous (θ ell : ℝ→ℝ) (hθ : Continuous θ) (hell : Continuous ell) :
    Continuous (lowerParameters θ ell) :=
  (hθ.comp continuous_sh).prodMk ((hell.comp continuous_sh).smul continuous_sxy)

theorem upperParameters_continuous (θ ell : ℝ→ℝ) (hθ : Continuous θ) (hell : Continuous ell) :
    Continuous (upperParameters θ ell) :=
  ((hθ.comp (continuous_sh.comp continuous_reflect)).sub continuous_const).prodMk
    ((hell.comp (continuous_sh.comp continuous_reflect)).smul (continuous_sxy.comp continuous_reflect))

@[simp] theorem reflect_sxy (p : CellBoundary 3) : sxy (capReflect p)=sxy p := rfl

theorem half_parameters_start (θ ell : ℝ→ℝ) {b δ : ℝ} (hb : b<1/2)
    (hlo : ∀ h,h≤-b → θ h=δ) (hup : ∀ h,b≤h → θ h=2*Real.pi-δ)
    (hell : ∀ h,b≤|h| → ell h=2/Real.sqrt 3)
    (q : CellBoundary 3) (hq : sh q≤-1/2) :
    lowerParameters θ ell q=(δ,capCoord q) ∧
      upperParameters θ ell q=(-δ,capCoord q) := by
  have hl : sh q≤-b := by linarith
  have hr : b≤ -sh q := by linarith
  have habs : b≤|sh q| := by rw [abs_of_neg (by linarith)];exact hr
  constructor
  · simp only [lowerParameters,hlo _ hl,hell _ habs,capCoord]
  · simp only [upperParameters,reflect_height,reflect_sxy,hup _ hr,hell (-sh q) (by simpa only [abs_neg] using habs),capCoord]
    congr 1
    ring

theorem half_parameters_equator (θ ell : ℝ→ℝ) {a : ℝ} (ha : 0≤a)
    (hell : ∀ h,|h|≤a → ell h=(Real.sqrt (1-h^2))⁻¹) :
    lowerParameters θ ell sourceEquator=(θ 0,(1:ℂ)) ∧
      upperParameters θ ell sourceEquator=(θ 0-2*Real.pi,(1:ℂ)) := by
  have h0 : ell 0=1 := by simpa using hell 0 (by simpa using ha)
  simp only [lowerParameters,upperParameters,reflect_sourceEquator,sourceEquator_height,
    sourceEquator_horizontal,h0,one_smul,and_self]

theorem actual_lower_lift_value {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (d : ℂ→X)
    (ε : ℝ) (β : Circle) (θ ell : ℝ→ℝ) (p : CellBoundary 3) (hp : sh p≤0) :
    twoLiftCompressionMap c d ε β θ ell p=jointCap c d ε β (lowerParameters θ ell p) := by
  simp only [twoLiftCompressionMap,hp,↓reduceIte,roundedCompressionMap,lowerParameters]

theorem actual_upper_lift_value {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (d : ℂ→X)
    {ε b : ℝ} (hε : 0<ε) (hb : 0<b) (β : Circle) (θ ell : ℝ→ℝ)
    (hm : ∀ p : CellBoundary 3,|sh p|≤b → |‖ell (sh p) • sxy p‖-1|<ε/4)
    (p : CellBoundary 3) (hp : sh p≤0) :
    twoLiftCompressionMap c d ε β θ ell (capReflect p)=
      jointCap c d ε β (upperParameters θ ell p) := by
  have hlt : -b<sh (capReflect p) := by rw [reflect_height];linarith
  exact (two_lift_upper_germ c d hε β θ ell hm (capReflect p) hlt).eq_of_nhds
end Poincare4D.ActualPhaseLiftCompression
