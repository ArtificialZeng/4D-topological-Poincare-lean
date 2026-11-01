import UnitCapBottomTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeBottomCoordinates
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitPolarTwistPatch
open ActualUnitCapPrescribedSection ActualDoublePointNormalForm
abbrev Four := ActualUnitPolarTwistPatch.Four
abbrev Plane := ActualUnitCapIntegerInsertion.Plane
abbrev Native := EuclideanSpace ℝ (Fin 4)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

def chartPoint (L : UnitCapIntegerInsertionData E m caller) (q : Plane) : Four :=
  centeredScale L.P.epsilon (ActualIntegerFrequencyTwistPatch.multiPatch m q)

/-- The ACTUAL full derivative equivalence of SAME E.chart at this actual
physical scaled model point. No normal/free-frame choice is made. -/
def chartJet (L : UnitCapIntegerInsertionData E m caller) (q : Plane) (hq : q∈L.V) :
    Four ≃L[ℝ] Native :=
  (show E.chart.toOpenPartialHomeomorph.MDifferentiable ActualUnitPolarTwistPatch.sourceModel JFour from
    ⟨E.chart.mdifferentiableOn (by simp),E.chart.symm.mdifferentiableOn (by simp)⟩).mfderiv
      ((L.P.fit q (L.V_physical hq)).2)

lemma chartJet_actual (L : UnitCapIntegerInsertionData E m caller) (q : Plane) (hq : q∈L.V) (v : Four) :
    chartJet L q hq v=mfderiv ActualUnitPolarTwistPatch.sourceModel JFour E.chart (chartPoint L q) v := rfl

lemma chartJet_inverse (L : UnitCapIntegerInsertionData E m caller) (q : Plane) (hq : q∈L.V) (v : Native) :
    (chartJet L q hq).symm v=mfderiv JFour ActualUnitPolarTwistPatch.sourceModel E.chart.symm
      (E.chart (chartPoint L q)) v := rfl

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma transport_symm_native {x y : X} (h : x=y) (v : TangentSpace JFour y) :
    (show Native from (tangentTransport h).symm v)=(show Native from v) := by
  subst y
  rfl

def actualA (L : UnitCapIntegerInsertionData E m caller) (u : Arc) :
    Four ≃L[ℝ] TangentSpace JFour (L.capNew (bottomSource L u)) :=
  (chartJet L ((u : ℝ),0) (L.rectangle_in (bottom_rectangle u))).trans
    (tangentTransport (bottomBaseEq L u))

lemma actualA_actual (L : UnitCapIntegerInsertionData E m caller) (u : Arc) (v : Four) :
    actualA L u v=tangentTransport (bottomBaseEq L u)
      (mfderiv ActualUnitPolarTwistPatch.sourceModel JFour E.chart (bottomPoint L u) v) := rfl

lemma actualA_native (L : UnitCapIntegerInsertionData E m caller) (u : Arc) (v : Four) :
    (show Native from actualA L u v)=chartJet L ((u : ℝ),0) (L.rectangle_in (bottom_rectangle u)) v := by
  exact transport_apply (bottomBaseEq L u) _

lemma actualA_inverse_native (L : UnitCapIntegerInsertionData E m caller) (u : Arc)
    (v : TangentSpace JFour (L.capNew (bottomSource L u))) :
    (actualA L u).symm v=(chartJet L ((u : ℝ),0) (L.rectangle_in (bottom_rectangle u))).symm v := by
  change (chartJet L ((u : ℝ),0) (L.rectangle_in (bottom_rectangle u))).symm
    ((tangentTransport (bottomBaseEq L u)).symm v)=_
  exact congrArg (chartJet L ((u : ℝ),0) (L.rectangle_in (bottom_rectangle u))).symm
    (transport_symm_native (bottomBaseEq L u) v)

lemma actualA_inverse_actual (L : UnitCapIntegerInsertionData E m caller) (u : Arc)
    (v : TangentSpace JFour (L.capNew (bottomSource L u))) :
    (actualA L u).symm v=mfderiv JFour ActualUnitPolarTwistPatch.sourceModel E.chart.symm
      (L.capNew (bottomSource L u)) v := by
  calc
    _ = (chartJet L ((u : ℝ),0) (L.rectangle_in (bottom_rectangle u))).symm v := actualA_inverse_native L u v
    _ = mfderiv JFour ActualUnitPolarTwistPatch.sourceModel E.chart.symm (E.chart (bottomPoint L u)) v := rfl
    _ = _ := congrArg (fun x : X =>
      (show Native →L[ℝ] Four from mfderiv JFour ActualUnitPolarTwistPatch.sourceModel E.chart.symm x) v)
      (bottomBaseEq L u)

lemma bottom_source_chart (L : UnitCapIntegerInsertionData E m caller) (u : Arc) :
    L.sourceChart ((u : ℝ),0)=bottomSource L u := L.source_formula _

lemma bottomSource_continuous (L : UnitCapIntegerInsertionData E m caller) : Continuous (bottomSource L) := by
  have hq : Continuous (fun u : Arc=>((u : ℝ),(0 : ℝ))) := continuous_subtype_val.prodMk continuous_const
  have hS : Continuous (fun u : Arc=>L.sourceChart ((u : ℝ),0)) :=
    L.sourceChart.contMDiffOn.continuousOn.comp_continuous hq
      (fun u=>L.V_source (L.rectangle_in (bottom_rectangle u)))
  exact hS.congr (bottom_source_chart L)

lemma bottomDisk_continuous (L : UnitCapIntegerInsertionData E m caller) : Continuous (bottomDisk L) :=
  (bottomSource_continuous L).subtype_mk _
end Poincare4D.ActualUnitCapNativeBottomCoordinates
#print axioms Poincare4D.ActualUnitCapNativeBottomCoordinates.actualA_inverse_actual
