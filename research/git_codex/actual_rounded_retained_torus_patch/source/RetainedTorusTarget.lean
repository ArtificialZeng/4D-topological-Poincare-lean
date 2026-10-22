import RoundedCompressionMain
import ActualCompression

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRoundedRetainedTorus
open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

abbrev circleModel := 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
abbrev sphereModel := 𝓘(ℝ,E2)
def heightWindow (a:ℝ) : Opens ℝ := ⟨Ioo (-a) a,isOpen_Ioo⟩
def sphereBand (a:ℝ) : Opens (CellBoundary 3) :=
  ⟨{p | |CompressionSphere.sh p|<a},isOpen_lt CompressionSphere.continuous_sh.abs continuous_const⟩

/-- The actual old cylinder point formula, now retained as a reusable function. -/
def cylinderVector (u:Circle) (h:ℝ) : E3 :=
  !₂[Real.sqrt (1-h^2)*(u:ℂ).re,Real.sqrt (1-h^2)*(u:ℂ).im,h]

theorem cylinderVector_norm (u:Circle) {h:ℝ} (hh:|h|<1) : ‖cylinderVector u h‖=1 := by
  have hp:0<1-h^2:=by have hs:=sq_abs h;have ha:=abs_nonneg h;nlinarith
  have hr:(Real.sqrt (1-h^2))^2=1-h^2:=Real.sq_sqrt hp.le
  have hu:(u:ℂ).re^2+(u:ℂ).im^2=1:=by
    have he:=Circle.normSq_coe u
    rw [Complex.normSq_apply] at he
    simpa only [pow_two] using he
  have hn:‖cylinderVector u h‖^2=1 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    simp only [cylinderVector,Real.norm_eq_abs,sq_abs]
    simp
    nlinarith
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hn

def cylinderPoint (a:ℝ) (ha:a<1) (q:Circle × heightWindow a) : CellBoundary 3 :=
  ⟨cylinderVector q.1 q.2.val,cylinderVector_norm q.1 (by
    have hx:=q.2.property
    change -a<q.2.val ∧ q.2.val<a at hx
    rw [abs_lt];constructor <;> linarith)⟩

/-- Actual native cylinder geometry, not continuous surjectivity only. -/
def nativeRetainedCylinderTarget : Prop :=
  ∀ (a:ℝ) (ha:0<a) (ha':a<1/2),
    let P:=cylinderPoint a (by linarith)
    ContMDiff (circleModel.prod 𝓘(ℝ,ℝ)) sphereModel ∞ P ∧
    Topology.IsEmbedding P ∧
    (∀ q,CompressionSphere.sh (P q)=q.2.val ∧ CompressionSphere.cylDir (P q)=q.1) ∧
    (∀ q,Injective (mfderiv (circleModel.prod 𝓘(ℝ,ℝ)) sphereModel P q))

/-- Genuine original sphere consumer. The SAME produced sphere and source
parameters retain every trimmed original torus point, uniquely in its central
cylinder. No hit, dual, smooth sphere or clock success is assumed. -/
def originalRetainedTorusTarget : Prop :=
  ∀ (T:LevelTree) (hT:CoreCassonTarget.NoTerminalVertices T) (v:Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j:Fin (T.kinkCount 1 v)) (β:Circle) (δ:ℝ),0<δ → δ<Real.pi →
      ∃ (d:ℂ→ieSet T v) (ε a b:ℝ) (θ ell:ℝ→ℝ),
        0<ε ∧ 0<a ∧ a<b ∧ b<1/2 ∧ ContDiff ℝ ∞ θ ∧
        (∀ h,|h|<b → 0<deriv θ h) ∧
        (∀ h,|h|<b → IsLocalDiffeomorphAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ θ h) ∧
        ContMDiff sphereModel JFour ∞ (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) ∧
        (∀ p:CellBoundary 3,Injective (mfderiv sphereModel JFour
          (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p)) ∧
        (∀ (u:Circle) (t:ℝ),2*δ<t → t<2*Real.pi-2*δ →
          ∃! p:CellBoundary 3,|CompressionSphere.sh p|<a ∧
            CompressionSphere.cylDir p=u ∧ θ (CompressionSphere.sh p)=t ∧
            roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p=
              (ieMarkedChart T v hT j).toPartialEquiv ((u:ℂ),(β:ℂ)*phase t))
end Poincare4D.ActualRoundedRetainedTorus
