import SmoothComponentLift

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.SmoothComponentLift
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open ActualRegularMiddleLevelSmooth ActualDETLevelComponent
open DifferentialGeometry.Topology.Morse

section Native
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
  (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (c : ℝ)
  (hrI : ∀ w : FullLevel U g c, nativeModel.IsInteriorPoint w.val →
    ¬IsCriticalPointAt nativeModel g w.val)
  (hrB : ∀ p : P, g (bottom (U : Set P) p)=c →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P => g (bottom (U : Set P) x)) p)
  (hrT : ∀ p : U, g (top (U : Set P) p)=c →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U => g (top (U : Set P) x)) p)
  {F G X : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] (J : ModelWithCorners ℝ F G)
  [TopologicalSpace X] [ChartedSpace G X]
  (v₀ : FullLevel U g c) (f : X → LevelComponent U g c v₀)

/-- The specified component atlas has the actual smooth manifold structure. -/
theorem actualComponent_isManifold :
    let _ := actualComponentChartedSpace U g hg c hrI hrB hrT v₀
    IsManifold (𝓡∂ 4) ∞ (LevelComponent U g c v₀) := by
  let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g c) :=
    actualFullLevel_isManifold U g hg c hrI hrB hrT
  let O : Opens (FullLevel U g c) :=
    componentOpens v₀ (actual_level_component_isOpen U g hg c hrI hrB hrT v₀)
  change IsManifold (𝓡∂ 4) ∞ O
  infer_instance

/-- A genuine smooth factor criterion into the SAME original component,
combining the proved full-level factor with the canonical Opens criterion. -/
theorem actualComponent_contMDiff_iff :
    let _ := actualComponentChartedSpace U g hg c hrI hrB hrT v₀
    ContMDiff J (𝓡∂ 4) ∞ f ↔
      ContMDiff J nativeModel ∞ (fun x => (f x).val.val) := by
  let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
  let _ := actualComponentChartedSpace U g hg c hrI hrB hrT v₀
  exact (component_contMDiff_iff (𝓡∂ 4) J v₀
    (actual_level_component_isOpen U g hg c hrI hrB hrT v₀) f).trans
    (actualFullLevel_contMDiff_iff U g hg c hrI hrB hrT (J := J) (f := Subtype.val ∘ f) le_rfl)

/-- Component smoothness retains the original full-level derivative exactly. -/
theorem actualComponent_mfderiv_eq
    (hf : ContMDiff J nativeModel ∞ (fun x => (f x).val.val)) (x : X) :
    let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
    let _ := actualComponentChartedSpace U g hg c hrI hrB hrT v₀
    mfderiv J (𝓡∂ 4) f x = mfderiv J (𝓡∂ 4) (Subtype.val ∘ f) x := by
  let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
  let _ := actualComponentChartedSpace U g hg c hrI hrB hrT v₀
  exact mfderiv_component_eq (𝓡∂ 4) J v₀
    (actual_level_component_isOpen U g hg c hrI hrB hrT v₀) f
    ((actualFullLevel_contMDiff_iff U g hg c hrI hrB hrT (J := J) (f := Subtype.val ∘ f) le_rfl).mpr hf) x

/-- The ambient derivative is the original inclusion derivative composed
with the actual component derivative. The formula is on the original W. -/
theorem actualComponent_ambient_mfderiv
    (hf : ContMDiff J nativeModel ∞ (fun x => (f x).val.val)) (x : X) :
    let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
    let _ := actualComponentChartedSpace U g hg c hrI hrB hrT v₀
    mfderiv J nativeModel (fun x => (f x).val.val) x =
      (mfderiv (𝓡∂ 4) nativeModel
        (Subtype.val : FullLevel U g c → CappedCylinder (U : Set P)) (f x).val).comp
        (mfderiv J (𝓡∂ 4) f x) := by
  let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
  let _ := actualComponentChartedSpace U g hg c hrI hrB hrT v₀
  have hlev : ContMDiff J (𝓡∂ 4) ∞ (Subtype.val ∘ f) :=
    (actualFullLevel_contMDiff_iff U g hg c hrI hrB hrT (J := J) (f := Subtype.val ∘ f) le_rfl).mpr hf
  have hc := mfderiv_comp (I := J) (I' := 𝓡∂ 4) (I'' := nativeModel) x
    (((actualFullLevel_native_inclusion_smooth U g hg c hrI hrB hrT) (f x).val).mdifferentiableAt
      (by decide : (∞ : WithTop ℕ∞) ≠ 0))
    ((hlev x).mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0))
  rw [← actualComponent_mfderiv_eq U g hg c hrI hrB hrT J v₀ f hf x] at hc
  exact hc

/-- A supplied injective differential of the ORIGINAL ambient sheet/tube
remains injective in the component, by the exact chain formula. -/
theorem actualComponent_injective_mfderiv
    (hf : ContMDiff J nativeModel ∞ (fun x => (f x).val.val)) (x : X)
    (hi : Function.Injective (mfderiv J nativeModel (fun x => (f x).val.val) x)) :
    let _ := actualComponentChartedSpace U g hg c hrI hrB hrT v₀
    Function.Injective (mfderiv J (𝓡∂ 4) f x) := by
  let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
  let _ := actualComponentChartedSpace U g hg c hrI hrB hrT v₀
  change Function.Injective (mfderiv J (𝓡∂ 4) f x)
  have he := actualComponent_ambient_mfderiv U g hg c hrI hrB hrT J v₀ f hf x
  intro u v huv
  apply hi
  rw [he]
  exact congrArg (mfderiv (𝓡∂ 4) nativeModel
    (Subtype.val : FullLevel U g c → CappedCylinder (U : Set P)) (f x).val) huv

variable [PreconnectedSpace X]

/-- Literal lift of any actual whole original-W sheet or normal-tube map.
Connectedness supplies component membership; only the original level equation is needed. -/
def actualAmbientComponentLift (a : C(X,CappedCylinder (U : Set P)))
    (hlevel : ∀ x, g (a x)=c) (x₀ : X) :
    C(X,LevelComponent U g c (⟨a x₀,hlevel x₀⟩ : FullLevel U g c)) :=
  componentLift ⟨fun x => (⟨a x,hlevel x⟩ : FullLevel U g c),a.continuous.subtype_mk _⟩ x₀

omit [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
  in
@[simp] theorem actualAmbientComponentLift_ambient
    (a : C(X,CappedCylinder (U : Set P))) (hlevel : ∀ x, g (a x)=c) (x₀ x : X) :
    (actualAmbientComponentLift U g c a hlevel x₀ x).val.val = a x := rfl

/-- Practical smooth lift of the SAME original sheet/whole normal tube,
with no assumed smooth factor or separate component atlas input. -/
theorem actualAmbientComponentLift_smooth
    (a : C(X,CappedCylinder (U : Set P))) (hlevel : ∀ x, g (a x)=c) (x₀ : X)
    (ha : ContMDiff J nativeModel ∞ a) :
    let _ := actualComponentChartedSpace U g hg c hrI hrB hrT ⟨a x₀,hlevel x₀⟩
    ContMDiff J (𝓡∂ 4) ∞ (actualAmbientComponentLift U g c a hlevel x₀) := by
  exact (actualComponent_contMDiff_iff U g hg c hrI hrB hrT J _ _).mpr ha

omit [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
  in
/-- A whole closed embedded original map keeps its exact closed embedding. -/
theorem actualAmbientComponentLift_isClosedEmbedding
    (a : C(X,CappedCylinder (U : Set P))) (hlevel : ∀ x, g (a x)=c) (x₀ : X)
    (ha : IsClosedEmbedding a) :
    IsClosedEmbedding (actualAmbientComponentLift U g c a hlevel x₀) := by
  apply Topology.IsClosedEmbedding.of_comp (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal)
  exact ha

/-- All actual ambient tangent vectors are retained by the canonical component factor. -/
theorem actualAmbientComponentLift_injective_mfderiv
    (a : C(X,CappedCylinder (U : Set P))) (hlevel : ∀ x, g (a x)=c) (x₀ : X)
    (ha : ContMDiff J nativeModel ∞ a) (x : X)
    (hi : Function.Injective (mfderiv J nativeModel a x)) :
    let _ := actualComponentChartedSpace U g hg c hrI hrB hrT ⟨a x₀,hlevel x₀⟩
    Function.Injective (mfderiv J (𝓡∂ 4) (actualAmbientComponentLift U g c a hlevel x₀) x) :=
  actualComponent_injective_mfderiv U g hg c hrI hrB hrT J _ _ ha x hi
end Native

/-- Exact original-data target, under precisely the frozen canonical atlas. -/
theorem actualSmoothComponentFactorTarget_holds : actualSmoothComponentFactorTarget := by
  intro P _ _ _ _ _ U g
  dsimp only
  intro hg c hrI hrB hrT F G X _ _ _ J _ _ v₀ f
  exact actualComponent_contMDiff_iff U g hg c hrI hrB hrT J v₀ f

end Poincare4D.SmoothComponentLift
