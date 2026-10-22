import NormalTubeRibbon
import LiftedSheetNetwork

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.WholeWhitneyCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open NormalTubeParallelTransversality CleanSphereArcs
open SmoothDisjointSphereArcs SmoothSignedWhitneyBoundaries

/-- Actual atlas transport through an equality of source sets. This does
not silently identify the metric sphere with the norm-sphere subtype. -/
theorem equal_set_curve_transfer {Y E H : Type} [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {S T : Set Y} (h : S=T)
    [ChartedSpace H T] (γ : ℝ→T)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ)
    (hreg : ∀ t, Injective (mfderiv 𝓘(ℝ,ℝ) I γ t)) :
    let _ := equalSetChartedSpace (H:=H) h
    ContMDiff 𝓘(ℝ,ℝ) I ∞ ((Homeomorph.setCongr h).symm ∘ γ) ∧
      ∀ t, Injective (mfderiv 𝓘(ℝ,ℝ) I ((Homeomorph.setCongr h).symm ∘ γ) t) := by
  subst T
  exact ⟨hγ,hreg⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {Idx : Type} {f : C(CleanSphereArcs.SphereTwo,X)} {e : Idx⊕Idx→X}

/-- C4's retained ambient regularity and factorization force regularity of
the SAME retained source curve, rather than calling a second arc producer. -/
theorem retained_source_regular (N : LiftedSheetNetwork (J:=𝓡∂ 4) Idx f e)
    (hf : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ f) (i : Idx) (t : ℝ) :
    Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡 2) (N.source i) t) := by
  have hi := N.network.regular i t
  rw [N.factor i,mfderiv_comp t (hf.mdifferentiableAt (by simp))
    ((N.source_smooth i).mdifferentiableAt (by simp))] at hi
  intro v w hvw
  exact hi (congrArg (mfderiv (𝓡 2) (𝓡∂ 4) f (N.source i t)) hvw)

/-- Original full tube + C4's ACTUAL lifted network give a whole uniform
ribbon along exactly its retained extension. The normal/base equations of
UniformTubeRibbon remain available, with no successful ribbon raw input. -/
theorem retained_C4_extension_tube_ribbon
    {r : ℝ} (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O) (a : NormalBall r)
    (N : LiftedSheetNetwork (J:=𝓡∂ 4) Idx f e)
    (hf : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ f)
    (hactual : ∀ u : CleanSphereArcs.SphereTwo, f u=normalSlice O T a (cellBoundary3Sphere.symm u)) (i : Idx) :
    let γ := cellBoundary3Sphere.symm ∘ N.source i
    ∃ (δ : ℝ) (n : E2), 0<δ ∧ ‖n‖=1 ∧
      ∃ R : UniformTubeRibbon O T a γ δ n,
        ∀ (hδ : 0<δ) t, (R.map (⟨0,by constructor <;> linarith⟩,t)).val=N.network.extension i t := by
  let γ := cellBoundary3Sphere.symm ∘ N.source i
  have hg := equal_set_curve_transfer 𝓘(ℝ,E2) cellBoundary3_set_eq_sphere
    (N.source i) (N.source_smooth i) (retained_source_regular N hf i)
  obtain ⟨δ,n,hδ,hn,⟨R⟩⟩ := uniformTubeRibbonTarget_holds O T a γ hg.1 hg.2
  refine ⟨δ,n,hδ,hn,R,?_⟩
  intro hδ' t
  rw [R.edge hδ']
  change normalSlice O T a (cellBoundary3Sphere.symm (N.source i t))=N.network.extension i t
  rw [←hactual,N.factor]
  rfl

/-- The already proved C4 producer is actually called on the original sheet
and endpoints. Its chosen source/ambient curves are then retained unchanged. -/
theorem exists_C4_network_with_actual_tube_ribbons [Fintype Idx]
    {r : ℝ} (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O) (a : NormalBall r)
    (hf : Injective f) (hfs : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ f)
    (hfr : ∀ x, Injective (mfderiv (𝓡 2) (𝓡∂ 4) f x))
    (he : Injective e) (hx : ∀ z, e z∈range f)
    (hactual : ∀ u : CleanSphereArcs.SphereTwo, f u=normalSlice O T a (cellBoundary3Sphere.symm u)) :
    ∃ N : LiftedSheetNetwork (J:=𝓡∂ 4) Idx f e,
      ∀ i, let γ := cellBoundary3Sphere.symm ∘ N.source i
        ∃ (δ : ℝ) (n : E2), 0<δ ∧ ‖n‖=1 ∧
          ∃ R : UniformTubeRibbon O T a γ δ n,
            ∀ (hδ : 0<δ) t, (R.map (⟨0,by constructor <;> linarith⟩,t)).val=N.network.extension i t := by
  obtain ⟨N⟩ := exists_lifted_sheet_network f hf hfs hfr e he hx
  exact ⟨N,retained_C4_extension_tube_ribbon O T a N hfs hactual⟩

end Poincare4D.WholeWhitneyCollar
