import WholeCollarTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.WholeWhitneyCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open NormalTubeParallelTransversality

def thinInterval (δ : ℝ) : Opens ℝ := ⟨Ioo (-δ) δ,isOpen_Ioo⟩
abbrev ribbonModel := 𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (a : NormalBall r) (γ : ℝ→CellBoundary 3)

/-- OUTPUT: one genuinely uniform whole real-edge ribbon in the ACTUAL full
tube; its transverse normal coordinate and old sheet point are explicit. -/
structure UniformTubeRibbon (δ : ℝ) (n : E2) where
  map : (thinInterval δ × ℝ)→O
  smooth : ContMDiff ribbonModel (𝓡∂ 4) ∞ map
  ambient_rank : ∀ z, Injective (mfderiv ribbonModel (𝓡∂ 4) (fun w=>(map w).val) z)
  normal : ∀ z, (T.symm (map z)).1.val=a.val+(z.1.val) • n
  sheet : ∀ z, (T.symm (map z)).2=γ z.2
  edge : ∀ (hδ : 0<δ) t,
    (map (⟨0,by constructor <;> linarith⟩,t)).val=normalSlice O T a (γ t)

/-- Genuine predecessor leaf, frozen separately from the OPEN whole-collar
target. No ribbon, normal-vector field or successful derivative is a raw input.
The all-real regular curve is exactly the stronger C4 network interface. -/
def uniformTubeRibbonTarget : Prop :=
  ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ →
  (∀ t, Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t)) →
  ∃ (δ : ℝ) (n : E2), 0<δ ∧ ‖n‖=1 ∧ Nonempty (UniformTubeRibbon O T a γ δ n)

end Poincare4D.WholeWhitneyCollar
