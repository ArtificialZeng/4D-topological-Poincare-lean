import SmoothNativeQuotient

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Bundle Topology TopologicalSpace Filter
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSmoothNormalQuotientBundle
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualNormalQuotientBundle
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable (Ω : Opens ℂ)
local instance : ChartedSpace ℂ (Ω : Set ℂ) := openRoomChartedSpace Ω

/-- Actual native representatives, linear in a on the chart patch. Outside the
patch only a zero junk value is used; no global normal frame is asserted. -/
def localNormalVector {d : ℂ → X} {x : ℂ} (C : ImmersionChart d x)
    (p : ↥(Ω : Set ℂ) × ℂ) : TangentSpace JFour (d p.1) :=
  if hz : (p.1 : ℂ)-x ∈ ball 0 C.radius then patchSplitting C p.1 hz (0,p.2) else 0

def localNormalLift {d : ℂ → X} {x : ℂ} (C : ImmersionChart d x)
    (p : ↥(Ω : Set ℂ) × ℂ) : TangentBundle JFour X := ⟨d p.1,localNormalVector Ω C p⟩

/-- Joint smoothness in the ORIGINAL source point and the normal coordinate,
proved in the actual tangent bundle using the inverse-chart tangent map. -/
theorem localNormalLift_contMDiffOn {d : ℂ → X} {x : ℂ}
    (hd : ContMDiff IPlane JFour ∞ d) (C : ImmersionChart d x) :
    ContMDiffOn (IPlane.prod IPlane) JFour.tangent ∞ (localNormalLift Ω C)
      (normalPatch C (Ω : Set ℂ) ×ˢ univ) := by
  intro p hp
  have hdΩ : ContMDiff IPlane JFour ∞ (fun z : (Ω : Set ℂ) => d z) :=
    hd.comp contMDiff_subtype_val
  have hc := C.chart.contMDiffOn.contMDiffAt
    (C.chart.open_source.mem_nhds (patch_source C hp.1))
  have hcz : ContMDiffAt IPlane ICoord ∞
      (fun z : (Ω : Set ℂ) => C.chart (d z)) p.1 :=
    hc.comp_of_eq hdΩ.contMDiffAt rfl
  have hfst : ContMDiffAt (IPlane.prod IPlane) IPlane ∞
      (Prod.fst : ↥(Ω : Set ℂ) × ℂ → (Ω : Set ℂ)) p := contMDiffAt_fst
  have hbase : ContMDiffAt (IPlane.prod IPlane) ICoord ∞
      (fun q : ↥(Ω : Set ℂ) × ℂ => C.chart (d q.1)) p :=
    hcz.comp_of_eq hfst rfl
  have hvert : ContMDiffAt (IPlane.prod IPlane) ICoord ∞
      (fun q : ↥(Ω : Set ℂ) × ℂ => ((0 : ℂ),q.2)) p :=
    (ContinuousLinearMap.inr ℝ ℂ ℂ).contMDiff.contMDiffAt.comp p contMDiffAt_snd
  let σ : ↥(Ω : Set ℂ) × ℂ → TangentBundle ICoord Ambient :=
    fun q => ⟨C.chart (d q.1),(0,q.2)⟩
  have hσ : ContMDiffAt (IPlane.prod IPlane) ICoord.tangent ∞ σ p := by
    apply Bundle.contMDiffAt_totalSpace.mpr
    refine ⟨hbase,?_⟩
    convert! hvert using 1
    funext q
    simp only [trivializationAt_model_space_apply]
    rfl
  have hci := C.chart.symm.contMDiffOn.contMDiffAt
    (C.chart.open_target.mem_nhds (C.chart.map_source (patch_source C hp.1)))
  have hmap : ContMDiffAt (IPlane.prod IPlane) JFour.tangent ∞
      (fun q => tangentMap ICoord JFour C.chart.symm (σ q)) p :=
    (hci.contMDiffAt_tangentMap (by simp)).comp_of_eq hσ rfl
  apply (hmap.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [((normalPatch_open C (Ω : Set ℂ)).prod isOpen_univ).mem_nhds hp] with q hq
  have hq' : (q.1 : ℂ)-x ∈ ball 0 C.radius := hq.1
  change (⟨d q.1,if h : (q.1 : ℂ)-x ∈ ball 0 C.radius then
    patchSplitting C q.1 h (0,q.2) else 0⟩ : TangentBundle JFour X)=_
  rw [dite_eq_left hq']
  apply TotalSpace.ext (C.chart.left_inv (patch_source C hq')).symm
  rfl

/-- These smooth native vectors are exactly inverse normal coordinates in the
LITERAL tangent quotient, rather than an unrelated pointwise basis. -/
theorem localNormalLift_quotient_coordinates {d : ℂ → X} {x : ℂ}
    (hd : ContMDiff IPlane JFour ∞ d) (C : ImmersionChart d x)
    (p : ↥(Ω : Set ℂ) × ℂ) (hp : p ∈ normalPatch C (Ω : Set ℂ) ×ˢ univ) :
    normalTrivialization hd C (Ω : Set ℂ)
      ⟨p.1,Submodule.Quotient.mk (localNormalVector Ω C p)⟩ = p := by
  have hp' : (p.1 : ℂ)-x ∈ ball 0 C.radius := hp.1
  change (p.1,if h : (p.1 : ℂ)-x ∈ ball 0 C.radius then
    patchCoordinates hd C p.1 h (Submodule.Quotient.mk
      (if h' : (p.1 : ℂ)-x ∈ ball 0 C.radius then patchSplitting C p.1 h' (0,p.2) else 0))
    else 0)=p
  rw [dite_eq_left hp',dite_eq_left hp']
  let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour d p.1
  let E : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) := patchSplitting C p.1 hp'
  have hE : ∀ a : ℂ, E (a,0)=A a := patchSplitting_tangent hd C p.1 hp'
  change (p.1,quotientCoordinates A E hE (Submodule.Quotient.mk (E (0,p.2))))=p
  have heq := (quotientCoordinates_mk A E hE (E (0,p.2))).trans (E.symm_apply_apply (0,p.2) |> congrArg Prod.snd)
  exact Prod.ext rfl heq

end Poincare4D.ActualSmoothNormalQuotientBundle
#print axioms Poincare4D.ActualSmoothNormalQuotientBundle.localNormalLift_contMDiffOn
#print axioms Poincare4D.ActualSmoothNormalQuotientBundle.localNormalLift_quotient_coordinates
