import LowerPositiveBlend

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualWholeWhitneyBoundarySection
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}

variable {W : OpenWholeCollar O T Q S a b E}
  {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}

/-- Exact SAME beta at every literal source frontier point, retaining the
original open protected germ. -/
theorem beta_frontier_value (B : ProtectedGenericDisk W.collar F N)
    {p : WholeWhitneyCollar.Plane} (hp : p ∈ frontier lens) :
    B.beta (planeCoordinates.symm p) = W.collar.map p :=
  B.eq_open (B.frontier_K hp)

/-- Literal complex derivative quotient range, using the real continuous
linear source equivalence and the proved protected OPEN equality. -/
theorem beta_frontier_range (B : ProtectedGenericDisk W.collar F N)
    {p : WholeWhitneyCollar.Plane} (hp : p ∈ frontier lens) :
    (mfderiv IPlane JFour B.beta (planeCoordinates.symm p)).range =
      (mfderiv planeModel JFour W.collar.map p).range :=
  (same_beta_native_range B hp).trans
    (map_tangent_cast (B.native_plane _ (B.frontier_K hp)).1.symm _)

/-- Quotient relations transfer by the actual equality of image subspaces;
no successful quotient identification is an input. -/
theorem quotient_smul_of_range_eq (D D' : WholeWhitneyCollar.Plane →L[ℝ] VFour)
    (hR : D.range = D'.range) (v w : VFour) (c : ℝ)
    (h : D.range.mkQ v = c • D.range.mkQ w) :
    D'.range.mkQ v = c • D'.range.mkQ w := by
  have hz : D.range.mkQ (v-c•w) = 0 := by rw [map_sub,map_smul,h,sub_self]
  have hm : v-c•w ∈ D'.range := hR ▸ (Submodule.Quotient.mk_eq_zero _).mp hz
  have hz' := (Submodule.Quotient.mk_eq_zero D'.range).mpr hm
  change D'.range.mkQ (v-c•w) = 0 at hz'
  rw [map_sub,map_smul] at hz'
  exact sub_eq_zero.mp hz'

/-- The two source tangent spaces may have DIFFERENT models (complex and
real pair); only their literal image subspaces in the native target agree. -/
theorem quotient_nonzero_transfer {L L' : Submodule ℝ VFour} (hR : L=L')
    (v : VFour) (h : (Submodule.Quotient.mk v : VFour ⧸ L') ≠ 0) :
    (Submodule.Quotient.mk v : VFour ⧸ L) ≠ 0 := by
  intro hz
  apply h
  apply (Submodule.Quotient.mk_eq_zero L').mpr
  exact hR ▸ (Submodule.Quotient.mk_eq_zero L).mp hz

/-- Actual beta has the SAME canonical nonzero lower normal class on every
open lower arc point, rather than merely on a trimmed middle interval. -/
theorem beta_canonical_lower_ne_zero (B : ProtectedGenericDisk W.collar F N)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (Submodule.Quotient.mk
      (tangentSpaceCast JFour (normalSlice O T a (γL t))
        (B.beta (planeCoordinates.symm (WholeWhitneyCollar.diam t)))
        (lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) t)) :
      DiskNormalQuotient B.beta (planeCoordinates.symm (WholeWhitneyCollar.diam t))) ≠ 0 := by
  have hp := (lowerFrontier ⟨t,ht.1.le,ht.2.le⟩).property
  have hr := beta_frontier_range B hp
  change (Submodule.Quotient.mk
    (lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) t) :
      VFour ⧸ (mfderiv IPlane JFour B.beta (planeCoordinates.symm (WholeWhitneyCollar.diam t))).range) ≠ 0
  exact quotient_nonzero_transfer hr _ (canonical_lower_class_ne_zero W t ht)

/-- Both ACTUAL lower corner homotopies now live in the final beta's literal
native derivative quotient. The lower two use one common signed canonical
field. The original upper quarter-turn field remains unchanged. -/
theorem beta_four_corner_blends (B : ProtectedGenericDisk W.collar F N)
    (h : EndpointCompatibility E) :
    ∃ ε : ℝ, (ε=1 ∨ ε= -1) ∧
      (∀ (t : ℝ) (ht : t ∈ Ioo 0 (endpointRoom E)) (u : ℝ) (_hu : u ∈ Icc (0:ℝ) 1),
        let z := ⟨(t,0),zero_lower_corner_axis_mem O T Q S a b A E.edges.F
          (show t ∈ Ioo (-E.edges.F.width) E.edges.F.width by
            constructor <;> linarith [(zero_time ht).1.1,(zero_time ht).2,E.edges.F.width_pos])⟩
        (Submodule.Quotient.mk ((1-u) •
          (tangentSpaceCast JFour (E.edges.F.C₀.map z.val)
            (B.beta (planeCoordinates.symm (WholeWhitneyCollar.diam t)))
            (actualNormalVector O T Q S a b E.edges.F.C₀.chart
              A.arcs.leftExtension A.arcs.rightExtension E.edges.F.C₀.map E.edges.F.C₀.patch z 1)) +
          u • (ε • tangentSpaceCast JFour (normalSlice O T a (γL t))
            (B.beta (planeCoordinates.symm (WholeWhitneyCollar.diam t)))
            (lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) t))) :
          DiskNormalQuotient B.beta (planeCoordinates.symm (WholeWhitneyCollar.diam t))) ≠ 0) ∧
      (∀ (t : ℝ) (ht : t ∈ Ioo (1-endpointRoom E) 1) (u : ℝ) (_hu : u ∈ Icc (0:ℝ) 1),
        let z := ⟨(1-t,0),one_lower_corner_axis_mem E.edges.F
          (show 1-t ∈ Ioo (-E.edges.F.width) E.edges.F.width by
            constructor <;> linarith [(one_time ht).1.2,(one_time ht).2,E.edges.F.width_pos])⟩
        (Submodule.Quotient.mk ((1-u) •
          (tangentSpaceCast JFour (E.edges.F.C₁.map z.val)
            (B.beta (planeCoordinates.symm (WholeWhitneyCollar.diam t)))
            (actualNormalVector O T Q S a b E.edges.F.C₁.chart
              (fun q => A.arcs.leftExtension (1-q)) (fun q => A.arcs.rightExtension (1-q))
                E.edges.F.C₁.map E.edges.F.C₁.patch z 1)) +
          u • (ε • tangentSpaceCast JFour (normalSlice O T a (γL t))
            (B.beta (planeCoordinates.symm (WholeWhitneyCollar.diam t)))
            (lowerNativeLift O T a γL (CanonicalSphereArcNormal.canonicalNativeNormal γL) t))) :
          DiskNormalQuotient B.beta (planeCoordinates.symm (WholeWhitneyCollar.diam t))) ≠ 0) := by
  obtain ⟨ε,hε,h0,h1⟩ := actual_two_lower_positive_blends W h
  refine ⟨ε,hε,?_,?_⟩
  · intro t ht u hu
    dsimp only
    have hp := (lowerFrontier ⟨t,(zero_time ht).1.1.le,(zero_time ht).1.2.le⟩).property
    apply quotient_nonzero_transfer (beta_frontier_range B hp)
    have hh := h0 t ht u hu
    change (Submodule.Quotient.mk _ : VFour ⧸ _ ) ≠ 0
    convert hh using 1 <;> rfl
  · intro t ht u hu
    dsimp only
    have hp := (lowerFrontier ⟨t,(one_time ht).1.1.le,(one_time ht).1.2.le⟩).property
    apply quotient_nonzero_transfer (beta_frontier_range B hp)
    have hh := h1 t ht u hu
    change (Submodule.Quotient.mk _ : VFour ⧸ _ ) ≠ 0
    convert hh using 1 <;> rfl

end Poincare4D.ActualWholeWhitneyBoundarySection
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.beta_canonical_lower_ne_zero
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.beta_four_corner_blends
