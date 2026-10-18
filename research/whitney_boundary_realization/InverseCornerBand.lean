import OpenBandGluing
import WholeStationaryChartClean

/-! Transport the complete native stationary band back through the actual
radial source chart. Both endpoint germs equal the same physical corner map
on a full four-dimensional neighborhood, retaining every normal parameter. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Poincare4D.WhitneyBoundaryRealization
open Set Filter Metric Topology Function CleanArcRealization
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

def inverseBoundary
    (E : PartialDiffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) Plane Plane ∞) (p : FourSpace) : FourSpace :=
  (E.symm p.1,p.2)

theorem contDiffAt_inverseBoundary
    (E : PartialDiffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) Plane Plane ∞)
    {p : FourSpace} (hp : p.1∈E.target) : ContDiffAt ℝ ∞ (inverseBoundary E) p :=
  (((E.symm.contMDiffOn.contDiffOn.contDiffAt (E.open_target.mem_nhds hp)).comp p contDiffAt_fst).prodMk
    contDiffAt_snd)

theorem inverseBoundary_axis
    (E : PartialDiffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) Plane Plane ∞)
    (hE : (E : Plane → Plane)=UpperArc.radial)
    {e : ℝ} (he : e=-1 ∨ e=1) (hs : (e : Plane)∈E.source) :
    inverseBoundary E (axis e)=axis e := by
  have hEe : E (e : Plane)=(e : Plane) := by
    rw [hE,UpperArc.radial_real]
    rcases he with rfl|rfl <;> simp
  have hinv : E.symm (e : Plane)=(e : Plane) := by
    calc
      E.symm (e : Plane)=E.symm (E (e : Plane)) := congrArg E.symm hEe.symm
      _=(e : Plane) := E.left_inv hs
  exact Prod.ext hinv rfl

/-- The inverse source chart gives full physical corner equality, not just
agreement on the stationary boundary arc or its first derivatives. -/
theorem inverse_nativeCornerMap
    (E : PartialDiffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) Plane Plane ∞)
    (hE : (E : Plane → Plane)=UpperArc.radial)
    (δ χ S : Plane → FourSpace) (p : FourSpace) (hp : p.1∈E.target) :
    nativeCornerMap δ χ S (inverseBoundary E p)=circularCornerMap (inverseCircleRead E) δ χ S p := by
  have he : UpperArc.radial (E.symm p.1)=p.1 := by
    rw [← hE]
    exact E.right_inv hp
  have hm := circularCornerMap_native E hE δ χ S (inverseBoundary E p) (E.map_target hp)
  simpa only [inverseBoundary,he,Prod.eta] using hm.symm

theorem inverse_band_corner_germ
    (E : PartialDiffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) Plane Plane ∞)
    (hE : (E : Plane → Plane)=UpperArc.radial)
    (δ χ S : Plane → FourSpace) (F : FourSpace → FourSpace)
    {e : ℝ} (he : e=-1 ∨ e=1) (hs : (e : Plane)∈E.source)
    (hgerm : F=ᶠ[𝓝 (axis e)] nativeCornerMap δ χ S) :
    F ∘ inverseBoundary E=ᶠ[𝓝 (axis e)] circularCornerMap (inverseCircleRead E) δ χ S := by
  have hEe : E (e : Plane)=(e : Plane) := by
    rw [hE,UpperArc.radial_real]
    rcases he with rfl|rfl <;> simp
  have ht : (e : Plane)∈E.target := hEe ▸ E.map_source hs
  have hc : ContinuousAt (inverseBoundary E) (axis e) := (contDiffAt_inverseBoundary E ht).continuousAt
  have hc' : Tendsto (inverseBoundary E) (𝓝 (axis e)) (𝓝 (axis e)) := by
    change Tendsto (inverseBoundary E) (𝓝 (axis e)) (𝓝 (inverseBoundary E (axis e))) at hc
    rw [inverseBoundary_axis E hE he hs] at hc
    exact hc
  have hcomp := hgerm.comp_tendsto hc'
  have hn : Prod.fst ⁻¹' E.target∈𝓝 (axis e) :=
    (E.open_target.preimage continuous_fst).mem_nhds ht
  filter_upwards [hcomp,hn] with p hp hpt
  exact hp.trans (inverse_nativeCornerMap E hE δ χ S p hpt)

/-- Both actual endpoint neighborhoods agree after transport; this is the
input consumed by the exact open-band gluing, rather than an assumed global
overlap equation. -/
theorem physical_band_corner_germ
    (E : PartialDiffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) Plane Plane ∞)
    (hE : (E : Plane → Plane)=UpperArc.radial)
    (δ χ S : Plane → FourSpace) (Fm Fs : FourSpace → FourSpace)
    {e : ℝ} (he : e=-1 ∨ e=1) (hs : (e : Plane)∈E.source)
    (hm : Fm=ᶠ[𝓝 (axis e)] circularCornerMap (inverseCircleRead E) δ χ S)
    (hp : Fs=ᶠ[𝓝 (axis e)] nativeCornerMap δ χ S) :
    Fm=ᶠ[𝓝 (axis e)] Fs ∘ inverseBoundary E :=
  hm.trans (inverse_band_corner_germ E hE δ χ S Fs he hs hp).symm

end Poincare4D.WhitneyBoundaryRealization
