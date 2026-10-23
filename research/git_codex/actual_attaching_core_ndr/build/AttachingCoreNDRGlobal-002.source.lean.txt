import AttachingCoreNDRChart

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualAttachingCoreNDR
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing ActualStageSpineRelativeCollapse
variable {B : Type*} [TopologicalSpace B] {R : ℝ}
variable (hR : 0 < R) (δ ρ : ℝ) (hδ : 0 < δ) (hδρ : δ < ρ) (hρR : ρ < R)
variable (e : C(TubeCoordinates R,B)) (he : IsOpenEmbedding e)

def globalMotion (p : I × B) : B := by
  classical
  exact if p.2 ∈ range e then e (coordinateMotion R δ ρ (p.1,chartInverse hR e he p.2)) else p.2

def globalDistance (b : B) : I := by
  classical
  exact if b ∈ range e then distanceMap δ hδ ((chartInverse hR e he b).2 : Plane) else 1

theorem globalMotion_chart (t : I) (p : TubeCoordinates R) :
    globalMotion hR δ ρ e he (t,e p) = e (coordinateMotion R δ ρ (t,p)) := by
  simp only [globalMotion,show e p ∈ range e from ⟨p,rfl⟩,ite_true,chartInverse_left]

theorem globalDistance_chart (p : TubeCoordinates R) :
    globalDistance hR δ hδ e he (e p) = distanceMap δ hδ (p.2 : Plane) := by
  simp only [globalDistance,show e p ∈ range e from ⟨p,rfl⟩,ite_true,chartInverse_left]

include hδρ in
theorem globalMotion_far (t : I) (b : B) (hb : b ∉ compactTube ρ hρR e) :
    globalMotion hR δ ρ e he (t,b) = b := by
  classical
  by_cases hu : b ∈ range e
  · obtain ⟨p,rfl⟩ := hu
    have hnorm : ρ ≤ ‖(p.2 : Plane)‖ := (not_le.mp
      (mt (chart_mem_compactTube_iff ρ hρR e he p).mpr hb)).le
    rw [globalMotion_chart,coordinateMotion_far R δ ρ hδρ _ _ hnorm]
  · simp [globalMotion,hu]

include hδρ in
theorem globalDistance_far (b : B) (hb : b ∉ compactTube ρ hρR e) :
    globalDistance hR δ hδ e he b = 1 := by
  classical
  by_cases hu : b ∈ range e
  · obtain ⟨p,rfl⟩ := hu
    have hnorm : δ ≤ ‖(p.2 : Plane)‖ := hδρ.le.trans
      (not_le.mp (mt (chart_mem_compactTube_iff ρ hρR e he p).mpr hb)).le
    rw [globalDistance_chart,distanceMap_one δ hδ _ hnorm]
  · simp [globalDistance,hu]

theorem continuousOn_globalMotion :
    ContinuousOn (globalMotion hR δ ρ e he) (Prod.snd ⁻¹' range e) := by
  have hi : ContinuousOn (fun p : I × B => chartInverse hR e he p.2)
      (Prod.snd ⁻¹' range e) :=
    (continuousOn_chartInverse hR e he).comp continuous_snd.continuousOn (fun _ hp => hp)
  have hc := e.continuous.comp_continuousOn
    ((coordinateMotion R δ ρ).continuous.comp_continuousOn
      (continuous_fst.continuousOn.prodMk hi))
  apply hc.congr
  intro p hp
  simp only [globalMotion,show p.2 ∈ range e from hp,ite_true]
  rfl

theorem continuousOn_globalDistance :
    ContinuousOn (globalDistance hR δ hδ e he) (range e) := by
  have hi := continuous_subtype_val.comp_continuousOn (continuousOn_chartInverse hR e he).snd
  have hc := (distanceMap δ hδ).continuous.comp_continuousOn hi
  apply hc.congr
  intro b hb
  simp only [globalDistance,hb,ite_true]
  rfl

variable [T2Space B]

include hδρ hρR in
theorem continuous_globalMotion : Continuous (globalMotion hR δ ρ e he) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hu : p.2 ∈ range e
  · exact (continuousOn_globalMotion hR δ ρ e he).continuousAt
      ((he.isOpen_range.preimage continuous_snd).mem_nhds hu)
  · have hp : p.2 ∈ (compactTube ρ hρR e)ᶜ := fun h => hu (compactTube_subset ρ hρR e h)
    have hc : ContinuousOn (globalMotion hR δ ρ e he) (Prod.snd ⁻¹' (compactTube ρ hρR e)ᶜ) :=
      continuous_snd.continuousOn.congr (fun q hq => globalMotion_far hR δ ρ hδρ hρR e he q.1 q.2 hq)
    exact hc.continuousAt
      (((isCompact_compactTube ρ hρR e).isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hp)

include hδρ hρR in
theorem continuous_globalDistance : Continuous (globalDistance hR δ hδ e he) := by
  rw [continuous_iff_continuousAt]
  intro b
  by_cases hu : b ∈ range e
  · exact (continuousOn_globalDistance hR δ hδ e he).continuousAt (he.isOpen_range.mem_nhds hu)
  · have hb : b ∈ (compactTube ρ hρR e)ᶜ := fun h => hu (compactTube_subset ρ hρR e h)
    have hc : ContinuousOn (globalDistance hR δ hδ e he) (compactTube ρ hρR e)ᶜ :=
      continuous_const.continuousOn.congr (fun q hq => globalDistance_far hR δ ρ hδ hδρ hρR e he q hq)
    exact hc.continuousAt ((isCompact_compactTube ρ hρR e).isClosed.isOpen_compl.mem_nhds hb)

end Poincare4D.ActualAttachingCoreNDR
