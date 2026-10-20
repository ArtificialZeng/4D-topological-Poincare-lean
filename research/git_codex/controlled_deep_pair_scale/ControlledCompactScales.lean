import NativeGlobalRelative

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ControlledDeepPairScale
open DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open CommonEndCutProducer AllStrataCommonCut HCCommonEndCutContract ActualJointRoundingContract
open ActualCompactCollarScaleContract ActualBoundedEndPair ActualNativeJointEndPair

/-- Decreasing only the lower collar depth preserves all original support inequalities. -/
def clipDepth {ε r R₂ σ : ℝ} (S : CollarScaleData ε r R₂ σ)
    (b : ℝ) (hb : 0<b) : CollarScaleData ε r R₂ σ where
  L := S.L
  depth := min S.depth b
  L_pos := S.L_pos
  radius_lt := S.radius_lt
  source_lt := S.source_lt
  depth_pos := lt_min S.depth_pos hb
  support_lt := lt_of_le_of_lt (by linarith [min_le_left S.depth b]) S.support_lt

theorem clipDepth_le {ε r R₂ σ : ℝ} (S : CollarScaleData ε r R₂ σ)
    (b : ℝ) (hb : 0<b) : (clipDepth S b hb).depth≤b := min_le_right _ _

theorem clipDepth_original_le {ε r R₂ σ : ℝ} (S : CollarScaleData ε r R₂ σ)
    (b : ℝ) (hb : 0<b) : (clipDepth S b hb).depth≤S.depth := min_le_left _ _

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
variable {F : JointFamily U g f₀ f₁ u v N} {c η : ℝ} (A : JointRoundings F c η)

/-- Same original charts, radii and common cut; only the auxiliary lower
collar depth is clipped. The old selected scales and old pair maps are unchanged. -/
def controlledCompactCollarScales : JointCompactCollarScales A where
  interior p := clipDepth ((selectedScales A).interior p) A.b A.positive
  bottom p := clipDepth ((selectedScales A).bottom p) A.b A.positive
  top p := clipDepth ((selectedScales A).top p) A.b A.positive
  interior_base p := lt_of_le_of_lt (by dsimp [clipDepth]; linarith [min_le_left ((selectedScales A).interior p).depth A.b]) ((selectedScales A).interior_base p)
  bottom_base p := lt_of_le_of_lt (by dsimp [clipDepth]; linarith [min_le_left ((selectedScales A).bottom p).depth A.b]) ((selectedScales A).bottom_base p)
  top_base p := lt_of_le_of_lt (by dsimp [clipDepth]; linarith [min_le_left ((selectedScales A).top p).depth A.b]) ((selectedScales A).top_base p)
  bottom_physical p := lt_of_le_of_lt (by dsimp [clipDepth]; linarith [min_le_left ((selectedScales A).bottom p).depth A.b]) ((selectedScales A).bottom_physical p)
  top_physical p := lt_of_le_of_lt (by dsimp [clipDepth]; linarith [min_le_left ((selectedScales A).top p).depth A.b]) ((selectedScales A).top_physical p)

theorem interior_depth_le (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    ((controlledCompactCollarScales A).interior p).depth≤A.b := min_le_right _ _
theorem bottom_depth_le (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) :
    ((controlledCompactCollarScales A).bottom p).depth≤A.b := min_le_right _ _
theorem top_depth_le (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) :
    ((controlledCompactCollarScales A).top p).depth≤A.b := min_le_right _ _

theorem bottom_energy (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) :
    (A.qB p).r^2+(A.qB p).δ=3*A.b/10 := by
  rw [(A.ratiosB p).2.1,(A.ratiosB p).2.2.1]
  nlinarith [Real.sq_sqrt A.positive.le]
theorem top_energy (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) :
    (A.qT p).r^2+(A.qT p).δ=3*A.b/10 := by
  rw [(A.ratiosT p).2.1,(A.ratiosT p).2.2.1]
  nlinarith [Real.sq_sqrt A.positive.le]

/-- This is an actual producer for every existing joint rounding, including
empty strata: there is no additional scale-feasibility premise. -/
theorem controlled_scales_exist : Nonempty (JointCompactCollarScales A) :=
  ⟨controlledCompactCollarScales A⟩
end Poincare4D.ControlledDeepPairScale
