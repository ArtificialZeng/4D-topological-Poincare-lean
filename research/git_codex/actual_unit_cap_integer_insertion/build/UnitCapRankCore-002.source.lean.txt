import UnitCapPasteCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapIntegerInsertion
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom
open ActualIntegerFrequencyTwistPatch ActualIntegerGlobalInsertionSpec ActualIntegerGlobalInsertion
open ActualGlobalBoundaryTwistInsertion ClosedBoundaryTwistPatch
open ActualUnitSourcePolarCoordinates ActualUnitPolarTwistPatch

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}

omit [T2Space X] [IsManifold JFour ∞ X]

/-- Genuine native derivative injection on EVERY source in the old unit disk:
inside the open patch, the actual physical derivative is composed with the
actual inverse-chart derivative equivalence; outside, use unchanged germs. -/
lemma paste_disk_rank (E : PolarRoom cap c theta0 beta a U) {m : ℤ} {bound eta : ℝ}
    (P : UnitPolarTwistData E m bound)
    (S : PartialDiffeomorph planeModel IPlane Plane ℂ ∞) {V : Set Plane}
    (himm : ∀ z∈closedBall (0 : ℂ) 1,Injective (mfderiv IPlane JFour cap z))
    (heta : 0<eta) (hV : IsOpen V) (hVS : V⊆S.source) (hKV : sourceSupport eta⊆V)
    (hVP : V⊆P.V) (hbase : ∀ q∈V,physicalBaseline E P.epsilon q=cap (S q))
    (hdisk : ∀ q∈V,S q∈closedBall (0 : ℂ) 1 ↔ 0≤q.2) :
    ∀ z∈closedBall (0 : ℂ) 1,Injective (mfderiv IPlane JFour
      (pastedCap E P.epsilon eta m S V) z) := by
  intro z hz
  by_cases hi : z∈S '' V
  · obtain ⟨q,hq,rfl⟩ := hi
    have hv := (hdisk q hq).mp hz
    have hp : -eta/2<q.2 := by linarith
    rw [(paste_plateau_germ E m S heta hV hVS q hq hp).mfderiv_eq]
    have ht : S q∈S.target := S.map_source (hVS hq)
    have hqi : S.symm (S q)=q := S.left_inv (hVS hq)
    have hpatch := ((P.patch_smooth q (hVP hq)).contMDiffAt
      (P.open_V.mem_nhds (hVP hq))).mdifferentiableAt (by simp)
    have hpatch0 : MDifferentiableAt planeModel JFour (physicalPatch E P.epsilon m)
        (S.symm (S q)) := hqi.symm ▸ hpatch
    have hRankAt : Injective (mfderiv planeModel JFour (physicalPatch E P.epsilon m)
        (S.symm (S q))) := hqi.symm ▸ P.patch_rank q (hVP hq)
    change Injective (mfderiv IPlane JFour ((physicalPatch E P.epsilon m) ∘ S.symm) (S q))
    rw [mfderiv_comp _ hpatch0 (S.symm.mdifferentiableAt (by simp) ht)]
    have hLocal : IsLocalDiffeomorphAt IPlane planeModel ∞ S.symm (S q) :=
      ⟨S.symm,ht,Set.eqOn_refl _ _⟩
    exact hRankAt.comp (hLocal.mfderivToContinuousLinearEquiv (by simp)).injective
  · have hk : z∉S '' sourceSupport eta := by
      rintro ⟨q,hq,rfl⟩
      exact hi (mem_image_of_mem S (hKV hq))
    rw [(paste_outside_germ E m S heta hVS hKV hbase z hk).mfderiv_eq]
    exact himm z hz

lemma paste_attaching_circle (E : PolarRoom cap c theta0 beta a U) {epsilon eta : ℝ} (m : ℤ)
    (S : PartialDiffeomorph planeModel IPlane Plane ℂ ∞) {V : Set Plane}
    (hVS : V⊆S.source)
    (hbase : ∀ q∈V,physicalBaseline E epsilon q=cap (S q))
    (hboundary : ∀ q∈V,S q∈sphere (0 : ℂ) 1 ↔ q.2=0) :
    ∀ z∈sphere (0 : ℂ) 1,pastedCap E epsilon eta m S V z=cap z := by
  intro z hz
  by_cases hi : z∈S '' V
  · obtain ⟨q,hq,rfl⟩ := hi
    have hv := (hboundary q hq).mp hz
    have hcut : multiCut eta m q=straightBaseline q := by
      have he : q=(q.1,0) := Prod.ext rfl hv
      rw [he,multi_cut_bottom]
    rw [paste_on_source E epsilon eta m S hVS hq,hcut]
    exact hbase q hq
  · simp only [pastedCap,ite_eq_right hi]

lemma paste_entire_rectangle (E : PolarRoom cap c theta0 beta a U) {epsilon eta : ℝ} (m : ℤ)
    (S : PartialDiffeomorph planeModel IPlane Plane ℂ ∞) {V : Set Plane}
    (heta : 0<eta) (hVS : V⊆S.source) (hrect : rectangle⊆V)
    (hformula : ∀ q,S q=unitSource theta0 epsilon q) :
    ∀ q∈rectangle,pastedCap E epsilon eta m S V (unitSource theta0 epsilon q)=
      physicalPatch E epsilon m q := by
  intro q hq
  rw [←hformula q,paste_on_source E epsilon eta m S hVS (hrect hq),
    multi_cut_positive heta m q hq.2.1]
  rfl
end Poincare4D.ActualUnitCapIntegerInsertion
#print axioms Poincare4D.ActualUnitCapIntegerInsertion.paste_disk_rank
#print axioms Poincare4D.ActualUnitCapIntegerInsertion.paste_attaching_circle
