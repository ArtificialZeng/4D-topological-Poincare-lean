import SheetCrossingTarget
import SheetCrossingConsumer
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeSheetCrossing
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
open ActualNativeTwistFitting ActualOriginalDiskIsolation ActualTwistInsertionDispatch
open ActualGlobalBoundaryTwistInsertion ActualImmersionSelfPairs ActualFiniteTripleExclusion
open CleanSphereArcs ActualWhitneyCircle SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries SignedWhitneyFillings
open ActualSheetCrossingTransversalitySpec ActualNativeTwistRoomFull
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set ActualBoundaryTwistStrip.Plane}
  {B : ProtectedGenericDisk W.collar F N}




theorem range_compl_ker (L : ActualBoundaryTwistStrip.Plane →ₗ[ℝ] ActualBoundaryTwistStrip.Four)
    (N : ActualBoundaryTwistStrip.Four →ₗ[ℝ] ActualBoundaryTwistStrip.Plane)
    (h : Bijective (N.comp L)) : IsCompl L.range N.ker := by
  constructor
  · rw [disjoint_iff_inf_le]
    rintro x ⟨⟨v,rfl⟩,hx⟩
    have hv : v=0 := h.1 (by simpa using hx)
    simp [hv]
  · rw [codisjoint_iff_le_sup]
    intro x _
    obtain ⟨v,hv⟩ := h.2 (N x)
    exact Submodule.mem_sup.mpr ⟨L v,⟨v,rfl⟩,x-L v,by simp [LinearMap.mem_ker,map_sub,←hv],by abel⟩

theorem sheetInsert_range : sheetInsertDerivative.range=normalProjection.ker := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    simp [normalProjection,sheetInsertDerivative]
  · intro hx
    have h : x 2=0 ∧ x 3=0 := by simpa [normalProjection] using hx
    refine ⟨(x 0,x 1),?_⟩
    ext i; fin_cases i <;> simp [sheetInsertDerivative,h.1,h.2]

theorem scaled_normal_derivative (sg : Bool) (τ ε : ℝ) (q : ActualBoundaryTwistStrip.Plane) :
    normalProjection.comp (fderiv ℝ (affine τ ε ∘ patch sg) q)=
      ε • fderiv ℝ (actualSheetReading sg) q := by
  have hr : fderiv ℝ (actualSheetReading sg) q=
      normalProjection.comp (fderiv ℝ (patch sg) q) :=
    (normalProjection.hasFDerivAt.comp q ((ActualNativeTwistFitting.patch_smooth sg).differentiable (by simp) q).hasFDerivAt).fderiv
  rw [fderiv_comp q ((affine_smooth τ ε).differentiable (by simp) (patch sg q))
    ((ActualNativeTwistFitting.patch_smooth sg).differentiable (by simp) q),
    (affine_hasFDerivAt τ ε (patch sg q)).fderiv,hr]
  apply ContinuousLinearMap.ext
  intro v
  change normalProjection (ε • (fderiv ℝ (patch sg) q v))=ε • normalProjection (fderiv ℝ (patch sg) q v)
  exact map_smul normalProjection ε _

theorem scaled_model_complement (sg : Bool) (τ ε : ℝ) (he : 0<ε)
    (ht : flatTime τ=1/4) (hp : 0<deriv flatTime τ) :
    IsCompl (fderiv ℝ (affine τ ε ∘ patch sg) (τ,1/2)).range sheetInsertDerivative.range := by
  rw [sheetInsert_range]
  apply range_compl_ker
  have hb := (existingModelCrossingTarget_holds sg τ ht hp).2
  have hc := scaled_normal_derivative sg τ ε (τ,1/2)
  change Bijective (normalProjection.comp (fderiv ℝ (affine τ ε ∘ patch sg) (τ,1/2)))
  rw [hc]
  constructor
  · intro u v huv
    apply hb.1
    exact (smul_right_injective _ he.ne') huv
  · intro y
    obtain ⟨v,hv⟩ := hb.2 (ε⁻¹ • y)
    refine ⟨v,?_⟩
    change ε • fderiv ℝ (actualSheetReading sg) (τ,1/2) v=y
    rw [hv,smul_smul, mul_inv_cancel₀ he.ne',one_smul]

theorem isCompl_pushforward {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (L : ActualBoundaryTwistStrip.Four →ₗ[ℝ] Z) (hL : Bijective L)
    (M I : ActualBoundaryTwistStrip.Plane →ₗ[ℝ] ActualBoundaryTwistStrip.Four)
    (hc : IsCompl M.range I.range) : IsCompl (L.comp M).range (L.comp I).range := by
  constructor
  · rw [disjoint_iff_inf_le]
    rintro z ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    have hxy : M x=I y := hL.1 (hx.trans hy.symm)
    have hd := hc.disjoint
    rw [disjoint_iff_inf_le] at hd
    have hz : M x=0 := hd ⟨⟨x,rfl⟩,⟨y,hxy.symm⟩⟩
    change z=0
    rw [←hx]
    change L (M x)=0
    rw [hz,map_zero]
  · rw [codisjoint_iff_le_sup]
    intro z _
    obtain ⟨v,rfl⟩ := hL.2 z
    have hd := hc.codisjoint
    rw [codisjoint_iff_le_sup] at hd
    obtain ⟨u,hu,w,hw,huw⟩ := Submodule.mem_sup.mp (hd (show v∈(⊤ : Submodule ℝ ActualBoundaryTwistStrip.Four) from trivial))
    obtain ⟨x,hx⟩ := hu
    obtain ⟨y,hy⟩ := hw
    exact Submodule.mem_sup.mpr ⟨L u,⟨x,by simp [LinearMap.comp_apply,hx]⟩,
      L w,⟨y,by simp [LinearMap.comp_apply,hy]⟩,by rw [←map_add,huw]⟩
end Poincare4D.ActualNativeSheetCrossing
