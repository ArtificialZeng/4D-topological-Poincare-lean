import TransverseSphereTarget
import SphereFiniteAvoidance
import Mathlib.Topology.Algebra.Module.Equiv.Prod

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.TransverseSphereFiniteness
universe u
open CleanSphereArcs

abbrev Euclidean2 := EuclideanSpace ℝ (Fin 2)

/-- The preferred genuine sphere chart, with its model coordinates changed
linearly to the Plane used by the first checkpoint. -/
def smoothSphereChart (a : SphereTwo) : OpenPartialHomeomorph SphereTwo Plane :=
  (chartAt Euclidean2 a).trans euclideanPlaneEquiv.toHomeomorph.toOpenPartialHomeomorph

/-- Smoothness upgrades the actual preferred-chart derivative to a STRICT
derivative. The tangent coordinate casts are precisely those in HasMFDerivAt. -/
theorem strict_written_sheet {H : Type*} [TopologicalSpace H]
    (J : ModelWithCorners ℝ Euclidean4 H) {V : Type u} [TopologicalSpace V] [ChartedSpace H V]
    (f : C(SphereTwo,V)) (hf : ContMDiff (𝓡 2) J ∞ f) (a : SphereTwo) :
    HasStrictFDerivAt (writtenInExtChartAt (𝓡 2) J a f)
      ((tangentSpaceCastModel J (f a)) ∘L
        mfderiv (𝓡 2) J f a ∘L (tangentSpaceCastModel (𝓡 2) a).symm)
      (extChartAt (𝓡 2) a a) := by
  have hC : ContDiffAt ℝ ∞ (writtenInExtChartAt (𝓡 2) J a f)
      (extChartAt (𝓡 2) a a) := by
    simpa only [writtenInExtChartAt,mfld_simps,contDiffWithinAt_univ]
      using (contMDiffAt_iff.mp (hf a)).2
  have hD : HasFDerivAt (writtenInExtChartAt (𝓡 2) J a f)
      ((tangentSpaceCastModel J (f a)) ∘L
        mfderiv (𝓡 2) J f a ∘L (tangentSpaceCastModel (𝓡 2) a).symm)
      (extChartAt (𝓡 2) a a) := by
    simpa only [mfld_simps,hasFDerivWithinAt_univ]
      using ((hf a).mdifferentiableAt (by simp)).hasMFDerivAt.2
  exact hC.hasStrictFDerivAt' hD (by simp)

/-- Coordinate transport appearing in the definition of the manifold derivative
in the preferred chart, followed by the fixed linear Plane coordinates. -/
def planeTangentCoords (a : SphereTwo) : Plane ≃L[ℝ] TangentSpace (𝓡 2) a :=
  euclideanPlaneEquiv.symm.trans (tangentSpaceCastModel (𝓡 2) a).symm

theorem strict_chart_sheet {H : Type*} [TopologicalSpace H]
    (J : ModelWithCorners ℝ Euclidean4 H) {V : Type u} [TopologicalSpace V] [ChartedSpace H V]
    (f : C(SphereTwo,V)) (hf : ContMDiff (𝓡 2) J ∞ f) (a : SphereTwo) :
    HasStrictFDerivAt (chartSheet f (smoothSphereChart a) (extChartAt J (f a)))
      ((tangentSpaceCastModel J (f a)) ∘L
        mfderiv (𝓡 2) J f a ∘L (planeTangentCoords a))
      (smoothSphereChart a a) := by
  have hw : euclideanPlaneEquiv.symm (smoothSphereChart a a) = extChartAt (𝓡 2) a a := by
    simp [smoothSphereChart]
  have hW := strict_written_sheet J f hf a
  rw [← hw] at hW
  exact hW.comp (smoothSphereChart a a) euclideanPlaneEquiv.symm.hasStrictFDerivAt

set_option backward.isDefEq.respectTransparency false in
/-- The actual original common-tangent-space condition produces the strict
derivative required by the chart predicate. Only source/target coordinate
changes occur; the ambient V and both full point maps remain literal. -/
theorem manifold_tangent_transverse_extended_chart {H : Type*} [TopologicalSpace H]
    (J : ModelWithCorners ℝ Euclidean4 H) {V : Type u} [TopologicalSpace V]
    [ChartedSpace H V] (f g : C(SphereTwo,V))
    (hf : ContMDiff (𝓡 2) J ∞ f)
    (hg : ContMDiff (𝓡 2) J ∞ g)
    (ht : ManifoldTangentTransverse J f g) : ExtendedChartTransverse J f g := by
  intro a b hab
  obtain ⟨L,hL⟩ := ht a b hab
  let A := smoothSphereChart a
  let B := smoothSphereChart b
  let C := tangentSpaceCastModel J (f a)
  let K := ((planeTangentCoords a).prodCongr (planeTangentCoords b)).trans (L.trans C)
  have ha : a ∈ A.source := by simp [A,smoothSphereChart,mem_chart_source]
  have hb : b ∈ B.source := by simp [B,smoothSphereChart,mem_chart_source]
  refine ⟨A,B,ha,hb,K,?_⟩
  have hfa := (strict_chart_sheet J f hf a).comp (A a,B b)
    (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (A a,B b)))
  have hgb := (strict_chart_sheet J g hg b).comp (A a,B b)
    (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := (A a,B b)))
  have hdiff := hfa.sub hgb
  have hderiv :
      (((tangentSpaceCastModel J (f a)) ∘L
          mfderiv (𝓡 2) J f a ∘L (planeTangentCoords a)).comp
            (ContinuousLinearMap.fst ℝ Plane Plane) -
       ((tangentSpaceCastModel J (g b)) ∘L
          mfderiv (𝓡 2) J g b ∘L (planeTangentCoords b)).comp
            (ContinuousLinearMap.snd ℝ Plane Plane)) = (K : (Plane × Plane) →L[ℝ] Euclidean4) := by
    apply ContinuousLinearMap.ext
    intro v
    change C (mfderiv (𝓡 2) J f a (planeTangentCoords a v.1)) -
      (tangentSpaceCastModel J (g b))
        (mfderiv (𝓡 2) J g b (planeTangentCoords b v.2)) =
      C (L (planeTangentCoords a v.1,planeTangentCoords b v.2))
    rw [hL]
    simp [C,tangentSpaceCastModel,TangentSpace]
  rw [hderiv] at hdiff
  convert hdiff using 1
  funext q
  simp only [sheetDifference,chartSheet,A,B,hab]
  rfl

/-- Specialization to ordinary Euclidean target charts. -/
theorem tangent_transverse_chart {V : Type u} [TopologicalSpace V]
    [ChartedSpace Euclidean4 V] (f g : C(SphereTwo,V))
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ,Euclidean4) ∞ f)
    (hg : ContMDiff (𝓡 2) 𝓘(ℝ,Euclidean4) ∞ g)
    (ht : TangentTransverse f g) : ChartTransverse f g := by
  have he := manifold_tangent_transverse_extended_chart 𝓘(ℝ,Euclidean4) f g hf hg ht
  intro a b hab
  obtain ⟨A,B,ha,hb,L,hL⟩ := he a b hab
  exact ⟨A,B,chartAt Euclidean4 (f a),ha,hb,mem_chart_source Euclidean4 (f a),L,hL⟩

end Poincare4D.TransverseSphereFiniteness
