import UnitCapDomainCore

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

/-- Literal open-image paste through the actual scaled source inverse. -/
def pastedCap (E : PolarRoom cap c theta0 beta a U) (epsilon eta : ℝ) (m : ℤ)
    (S : PartialDiffeomorph planeModel IPlane Plane ℂ ∞) (V : Set Plane) (z : ℂ) : X :=
  if z∈S '' V then E.chart (centeredScale epsilon (multiCut eta m (S.symm z))) else cap z

lemma paste_on_source (E : PolarRoom cap c theta0 beta a U) (epsilon eta : ℝ) (m : ℤ)
    (S : PartialDiffeomorph planeModel IPlane Plane ℂ ∞) {V : Set Plane}
    (hVS : V⊆S.source) {q : Plane} (hq : q∈V) :
    pastedCap E epsilon eta m S V (S q)=E.chart (centeredScale epsilon (multiCut eta m q)) := by
  rw [pastedCap,ite_eq_left (mem_image_of_mem S hq)]
  exact congrArg (fun p : Plane=>E.chart (centeredScale epsilon (multiCut eta m p)))
    (S.left_inv (hVS hq))

lemma source_image_open (S : PartialDiffeomorph planeModel IPlane Plane ℂ ∞)
    {V : Set Plane} (hV : IsOpen V) (hVS : V⊆S.source) : IsOpen (S '' V) :=
  S.toOpenPartialHomeomorph.isOpen_image_of_subset_source hV hVS

lemma footprint_compact_actual (S : PartialDiffeomorph planeModel IPlane Plane ℂ ∞)
    {V : Set Plane} (hVS : V⊆S.source) {eta : ℝ} (hKV : sourceSupport eta⊆V) :
    IsCompact (S '' sourceSupport eta) := by
  have hK : IsCompact (sourceSupport eta) := isCompact_Icc.prod isCompact_Icc
  exact hK.image_of_continuousOn (S.contMDiffOn.continuousOn.mono (hKV.trans hVS))

lemma paste_old (E : PolarRoom cap c theta0 beta a U) {epsilon eta : ℝ} (m : ℤ)
    (S : PartialDiffeomorph planeModel IPlane Plane ℂ ∞) {V : Set Plane}
    (heta : 0<eta) (hVS : V⊆S.source)
    (hbase : ∀ q∈V,physicalBaseline E epsilon q=cap (S q))
    (z : ℂ) (hz : z∉S '' sourceSupport eta) :
    pastedCap E epsilon eta m S V z=cap z := by
  by_cases hi : z∈S '' V
  · obtain ⟨q,hq,rfl⟩ := hi
    have hqoff : q∉sourceSupport eta := fun hk=>hz (mem_image_of_mem S hk)
    rw [paste_on_source E epsilon eta m S hVS hq,multi_cut_off_support heta m q hqoff]
    exact hbase q hq
  · simp only [pastedCap,ite_eq_right hi]

lemma paste_outside_germ (E : PolarRoom cap c theta0 beta a U) {epsilon eta : ℝ} (m : ℤ)
    (S : PartialDiffeomorph planeModel IPlane Plane ℂ ∞) {V : Set Plane}
    (heta : 0<eta) (hVS : V⊆S.source) (hKV : sourceSupport eta⊆V)
    (hbase : ∀ q∈V,physicalBaseline E epsilon q=cap (S q))
    (z : ℂ) (hz : z∉S '' sourceSupport eta) :
    pastedCap E epsilon eta m S V=ᶠ[𝓝 z] cap := by
  have hK := (footprint_compact_actual S hVS hKV).isClosed
  filter_upwards [hK.isOpen_compl.mem_nhds hz] with w hw
  exact paste_old E m S heta hVS hbase w hw

lemma paste_smooth (E : PolarRoom cap c theta0 beta a U) {epsilon eta : ℝ} (m : ℤ)
    (S : PartialDiffeomorph planeModel IPlane Plane ℂ ∞) {V : Set Plane}
    (hc : ContMDiff IPlane JFour ∞ cap) (heta : 0<eta)
    (hV : IsOpen V) (hVS : V⊆S.source) (hKV : sourceSupport eta⊆V)
    (hbase : ∀ q∈V,physicalBaseline E epsilon q=cap (S q))
    (hfit : ∀ q∈V,centeredScale epsilon (multiCut eta m q)∈E.chart.source) :
    ContMDiff IPlane JFour ∞ (pastedCap E epsilon eta m S V) := by
  intro z
  by_cases hi : z∈S '' V
  · obtain ⟨q,hq,rfl⟩ := hi
    have hs : S q∈S.target := S.map_source (hVS hq)
    have hinv := (S.symm.contMDiffOn _ hs).contMDiffAt (S.open_target.mem_nhds hs)
    have hc0 : ContMDiff planeModel ActualNativeTwistRoom.sourceModel ∞
        (centeredScale epsilon ∘ multiCut eta m) :=
      ((scale_smooth epsilon).comp (multi_cut_smooth eta m)).contMDiff
    have hp : S.symm (S q)=q := S.left_inv (hVS hq)
    have hfit0 : centeredScale epsilon (multiCut eta m (S.symm (S q)))∈E.chart.source := by
      rw [hp]
      exact hfit q hq
    have hout := (E.chart.contMDiffOn _ hfit0).contMDiffAt
      (E.chart.open_source.mem_nhds hfit0)
    have hinner := hc0.contMDiffAt.comp (S q) hinv
    apply (hout.comp (S q) hinner).congr_of_eventuallyEq
    filter_upwards [(source_image_open S hV hVS).mem_nhds (mem_image_of_mem S hq)] with w hw
    exact ite_eq_left hw
  · have hk : z∉S '' sourceSupport eta := by
      rintro ⟨q,hq,rfl⟩
      exact hi (mem_image_of_mem S (hKV hq))
    exact (hc z).congr_of_eventuallyEq (paste_outside_germ E m S heta hVS hKV hbase z hk)

lemma paste_plateau_germ (E : PolarRoom cap c theta0 beta a U) {epsilon eta : ℝ} (m : ℤ)
    (S : PartialDiffeomorph planeModel IPlane Plane ℂ ∞) {V : Set Plane}
    (heta : 0<eta) (hV : IsOpen V) (hVS : V⊆S.source)
    (q : Plane) (hq : q∈V) (hp : -eta/2<q.2) :
    pastedCap E epsilon eta m S V=ᶠ[𝓝 (S q)]
      (fun z=>physicalPatch E epsilon m (S.symm z)) := by
  let W : Set Plane := V ∩ {p | -eta/2<p.2}
  have hW : IsOpen W := hV.inter (isOpen_lt continuous_const continuous_snd)
  have hWS : W⊆S.source := fun _ h=>hVS h.1
  filter_upwards [(source_image_open S hW hWS).mem_nhds
    (mem_image_of_mem S (show q∈W from ⟨hq,hp⟩))] with z hz
  obtain ⟨p,hp0,rfl⟩ := hz
  rw [paste_on_source E epsilon eta m S hVS hp0.1]
  rw [multi_cut_plateau heta m p hp0.2.le]
  exact congrArg (physicalPatch E epsilon m) (S.left_inv (hWS hp0)).symm

lemma paste_changed_in_U (E : PolarRoom cap c theta0 beta a U) {epsilon eta : ℝ} (m : ℤ)
    (S : PartialDiffeomorph planeModel IPlane Plane ℂ ∞) {V : Set Plane}
    (hVS : V⊆S.source)
    (hfit : ∀ q∈V,centeredScale epsilon (multiCut eta m q)∈E.chart.source)
    (z : ℂ) (hz : pastedCap E epsilon eta m S V z≠cap z) :
    pastedCap E epsilon eta m S V z∈U := by
  by_cases hi : z∈S '' V
  · obtain ⟨q,hq,rfl⟩ := hi
    rw [paste_on_source E epsilon eta m S hVS hq]
    exact E.source_values _ (hfit q hq)
  · exact False.elim (hz (by simp only [pastedCap,ite_eq_right hi]))
end Poincare4D.ActualUnitCapIntegerInsertion
#print axioms Poincare4D.ActualUnitCapIntegerInsertion.paste_smooth
#print axioms Poincare4D.ActualUnitCapIntegerInsertion.paste_plateau_germ
