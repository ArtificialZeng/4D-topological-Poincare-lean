import EndCorrectionAffine

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualJointParameterDerivative
open DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualThreeStratumJointPatch ActualJointGlobalRegularFamily
open ActualInteriorMorseCorrection ActualCappedLocalCorrection FiniteJointCorrectionPatch

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}

/-- Exact scaling of EVERY original stratum correction. The interior case
consumes DS074's actual defect formula; both end cases retain their spatial
zero-extension tests and original physical end coordinates. -/
theorem correction_scale (A : JointRoundings F c η) (i : Index F c)
    (x : CappedCylinder (U : Set P)) (s : ℝ) :
    correction A i (x,s) = (1-s)*correction A i (x,0) := by
  rcases i with p | (p | p)
  · change interiorCorrection (D:=A.DI p) (q:=A.qI p) (x,s) =
      (1-s)*interiorCorrection (D:=A.DI p) (q:=A.qI p) (x,0)
    rw [interiorCorrection_eq,interiorCorrection_eq]
    ring
  · exact bottomCorrection_scale U F.bottom p.val _ _ _ _ _ s x
  · exact topCorrection_scale U F.top p.val _ _ _ _ _ s x

/-- The literal finite sum is affine between its actual initial value and
the ORIGINAL g, with no restriction s∈[0,1]. -/
theorem jointFunction_affine_baseline (A : JointRoundings F c η)
    (x : CappedCylinder (U : Set P)) (s : ℝ) :
    jointFunction A (x,s) = (1-s)*jointFunction A (x,0)+s*g x := by
  let := indexFintype F c
  have hs : (∑ i : Index F c, correction A i (x,s)) =
      (1-s)*(∑ i : Index F c, correction A i (x,0)) := by
    calc
      _ = ∑ i : Index F c, (1-s)*correction A i (x,0) :=
        Finset.sum_congr rfl (fun i _ => correction_scale A i x s)
      _ = _ := (Finset.mul_sum _ _ _).symm
  change g x + ∑ i : Index F c, correction A i (x,s) =
    (1-s)*(g x + ∑ i : Index F c, correction A i (x,0))+s*g x
  rw [hs]
  ring

/-- Exact actual normalized H affinity between its two actual endpoint
functions, for ALL real parameters. No replacement H is introduced. -/
theorem normalizedFamily_affine (A : JointRoundings F c η)
    (x : CappedCylinder (U : Set P)) (s : ℝ) :
    normalizedFamily A (x,s) =
      (1-s)*normalizedFamily A (x,0)+s*normalizedFamily A (x,1) := by
  unfold normalizedFamily
  rw [jointFunction_affine_baseline A x s,jointFunction_one]
  ring

/-- Actual H is explicitly affine with its original finite-correction slope. -/
theorem normalizedFamily_affine_slope (A : JointRoundings F c η)
    (x : CappedCylinder (U : Set P)) (s : ℝ) :
    normalizedFamily A (x,s) = normalizedFamily A (x,0)+
      s*(g x-jointFunction A (x,0)-A.b/2) := by
  rw [normalizedFamily_affine,normalizedFamily_one]
  unfold normalizedFamily
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The actual parameter derivative, at every real parameter, is the exact
original baseline-minus-initial-patch coefficient. No native smoothness of g
is needed for this one-dimensional, fixed-spatial-point assertion. -/
theorem normalizedFamily_hasDerivAt_parameter (A : JointRoundings F c η)
    (x : CappedCylinder (U : Set P)) (s : ℝ) :
    HasDerivAt (fun t : ℝ => normalizedFamily A (x,t))
      (g x-jointFunction A (x,0)-A.b/2) s := by
  have heq : (fun t : ℝ => normalizedFamily A (x,t)) =
      fun t : ℝ => normalizedFamily A (x,0)+t*(g x-jointFunction A (x,0)-A.b/2) :=
    funext (normalizedFamily_affine_slope A x)
  rw [heq]
  simpa only [id_eq,one_mul] using
    ((hasDerivAt_id s).mul_const (g x-jointFunction A (x,0)-A.b/2)).const_add
      (normalizedFamily A (x,0))

/-- Literal original baseline formula outside the original finite kernel
union; this is the exact relative/deep fixed-set consumer. -/
theorem normalizedFamily_off_allKernels (A : JointRoundings F c η)
    (x : CappedCylinder (U : Set P)) (hx : x ∉ allKernels A) (s : ℝ) :
    normalizedFamily A (x,s) = g x-c+(A.b/4)*(1-2*s) := by
  unfold normalizedFamily
  rw [jointFunction_off_allKernels A x hx]

theorem normalizedFamily_parameter_slope_off_allKernels (A : JointRoundings F c η)
    (x : CappedCylinder (U : Set P)) (hx : x ∉ allKernels A) :
    g x-jointFunction A (x,0)-A.b/2 = -A.b/2 := by
  rw [jointFunction_off_allKernels A x hx]
  ring

end Poincare4D.ActualJointParameterDerivative
