import CleanSphereSheetArcs
import ActualWhitneyCircleConsumer
import ActualDETSphereConsumer

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped unitInterval Manifold ContDiff

namespace Poincare4D.CleanSphereArcs
universe u
open ActualWhitneyCircle DifferentialGeometry.Topology

/-- The known original sphere parametrization, retaining all actual vectors. -/
def cellSphereHomeomorph : CellBoundary 3 ≃ₜ SphereTwo :=
  ActualDETLevelComponent.actualSphereTwoHomeomorph

theorem range_comp_homeomorph {X Y V : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace V] (f : C(X,V)) (e : Y ≃ₜ X) :
    range (f.comp (e : C(Y,X))) = range f := by
  ext z
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨e a,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨e.symm a,congrArg f (e.apply_symm_apply a)⟩

def CellSheetArcConclusion {V : Type u} [TopologicalSpace V]
    (f g : C(CellBoundary 3,V)) (x y : V) (A : CleanArcPair V) : Prop :=
  A.left 0 = x ∧ A.left 1 = y ∧ A.right 0 = x ∧ A.right 1 = y ∧
  (∀ t, A.left t ∈ range f) ∧ (∀ t, A.right t ∈ range g) ∧
  (∀ t, t ≠ 0 → t ≠ 1 → A.left t ∉ range f ∩ range g) ∧
  (∀ t, t ≠ 0 → t ≠ 1 → A.right t ∉ range f ∩ range g)

/-- Apply the genuine S² raw theorem to the ORIGINAL CellBoundary 3 source
maps through their known homeomorphism; both entire actual ranges are equal. -/
theorem clean_cell_sphere_sheet_arcs {V : Type u} [TopologicalSpace V] [T2Space V]
    (f g : C(CellBoundary 3,V)) (hf : Injective f) (hg : Injective g)
    (hfinite : (range f ∩ range g).Finite) (x y : V)
    (hx : x ∈ range f ∩ range g) (hy : y ∈ range f ∩ range g) (hxy : x ≠ y) :
    ∃ A : CleanArcPair V, CellSheetArcConclusion f g x y A := by
  let e := cellSphereHomeomorph
  let F : C(SphereTwo,V) := f.comp (e.symm : C(SphereTwo,CellBoundary 3))
  let G : C(SphereTwo,V) := g.comp (e.symm : C(SphereTwo,CellBoundary 3))
  have hF : range F = range f := range_comp_homeomorph f e.symm
  have hG : range G = range g := range_comp_homeomorph g e.symm
  have hfinite' : (range F ∩ range G).Finite := by rw [hF,hG]; exact hfinite
  have hx' : x ∈ range F ∩ range G := by rwa [hF,hG]
  have hy' : y ∈ range F ∩ range G := by rwa [hF,hG]
  obtain ⟨A,hA⟩ := cleanSphereSheetArcsTarget_holds V F G
    (hf.comp e.symm.injective) (hg.comp e.symm.injective) hfinite' x y hx' hy' hxy
  refine ⟨A,?_⟩
  simpa only [CellSheetArcConclusion,SphereSheetArcConclusion,hF,hG] using hA

section Native
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open ActualDETLevelComponent DifferentialGeometry.Topology.Morse
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] [SecondCountableTopology P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Consume the newly produced arcs in LEAD014's actual same-W component
core. The former CleanArcPair input is eliminated. Only actual finite sphere
intersection data, original regularity and named component SC remain. -/
theorem native_clean_sphere_whitney_core
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (c : ℝ)
    (hrI : ∀ w : FullLevel U g c, nativeModel.IsInteriorPoint w.val →
      ¬IsCriticalPointAt nativeModel g w.val)
    (hrB : ∀ p : P, g (bottom (U : Set P) p) = c →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun z : P => g (bottom (U : Set P) z)) p)
    (hrT : ∀ p : U, g (top (U : Set P) p) = c →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun z : U => g (top (U : Set P) z)) p)
    (f h : C(CellBoundary 3,FullLevel U g c)) (hf : Injective f) (hh : Injective h)
    (hfinite : (range f ∩ range h).Finite) (x y : FullLevel U g c)
    (hx : x ∈ range f ∩ range h) (hy : y ∈ range f ∩ range h) (hxy : x ≠ y)
    (hSC : ActualWorkingComponentSC U g c x) :
    ∃ A : CleanArcPair (FullLevel U g c), CellSheetArcConclusion f h x y A ∧
      ComponentEnvironment U g c x ∧
      ∃ k : C(Circle,LevelComponent U g c x), IsClosedEmbedding k ∧
        (∀ z, (k z).val = circleMap A z) ∧
        ∃ D : C(ClosedDisk,LevelComponent U g c x),
          ∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩ = k z := by
  obtain ⟨A,hA⟩ := clean_cell_sphere_sheet_arcs f h hf hh hfinite x y hx hy hxy
  have hzero : A.left 0 = x := hA.1
  subst x
  refine ⟨A,hA,?_⟩
  exact actual_component_whitney_circle_core U g hg c hrI hrB hrT A hSC
end Native

end Poincare4D.CleanSphereArcs
