import ManifoldDiskPosition
import OrdinaryEndpointSource
import DifferentialGeometry.Topology.Manifold.InteriorChart

/-! Actual start data at a selected interior point of an immersed surface.
The whole source model may have boundary. The endpoint parametrization is
only required, and only proved, smooth on the actual open chart target. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.ManifoldArcRealization.FiniteFamilyDiskClearing
open Set Filter Metric Topology
open Poincare4D.CleanArcRealization Poincare4D.CoreReembedding
open scoped ContDiff Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H' M : Type*} [TopologicalSpace H'] [TopologicalSpace M] [ChartedSpace H' M]
variable {J : ModelWithCorners ℝ E H'}
variable {H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
variable {I : ModelWithCorners ℝ ℂ H}

def tangentPlane (f:N→M) (x:N) : Submodule ℝ E :=
  LinearMap.range (mfderiv I J f x).toLinearMap

/-- The actual target tangent plane is unchanged by actual source coordinates. -/
theorem parametrization_tangentPlane
    (a:PartialDiffeomorph I 𝓘(ℝ,ℂ) N ℂ ∞) (x:N)
    (hxa:x∈a.source) (hax:a x=0)
    (f:N→M) (hf:ContMDiff I J ∞ f) (F:ℂ→M)
    (hformula:∀y∈a.source,f y=F (a y)) :
    LinearMap.range (mfderiv 𝓘(ℝ,ℂ) J F 0).toLinearMap=tangentPlane (I:=I) (J:=J) f x := by
  have hat:(0:ℂ)∈a.target := hax ▸ a.map_source hxa
  have hai:a.symm (0:ℂ)=x := by
    have hh := a.left_inv hxa
    rw [hax] at hh
    exact hh
  let G:ℂ→M := fun z => f (a.symm z)
  have hnear:F=ᶠ[𝓝 (0:ℂ)] G := by
    filter_upwards [a.open_target.mem_nhds hat] with z hz
    have hh := hformula (a.symm z) (a.map_target hz)
    exact (hh.trans (congrArg F (a.right_inv hz))).symm
  have hlocal := a.symm.isLocalDiffeomorphAt _ _ _ hat
  have hsurj:Function.Surjective (mfderiv 𝓘(ℝ,ℂ) I a.symm (0:ℂ)) :=
    (hlocal.mfderivToContinuousLinearEquiv (by simp)).surjective
  apply SetLike.coe_injective
  change Set.range (mfderiv 𝓘(ℝ,ℂ) J F 0)=Set.range (mfderiv I J f x)
  have heq := hnear.mfderiv_eq (I:=𝓘(ℝ,ℂ)) (I':=J)
  change mfderiv 𝓘(ℝ,ℂ) J F 0=mfderiv 𝓘(ℝ,ℂ) J G 0 at heq
  rw [heq]
  have hc := mfderiv_comp (0:ℂ)
    (hf.mdifferentiable (by simp) (a.symm 0)) (hlocal.mdifferentiableAt (by simp))
  change mfderiv 𝓘(ℝ,ℂ) J G 0=_ at hc
  rw [hc]
  have hh := hsurj.range_comp (mfderiv I J f (a.symm 0))
  exact hh.trans (congrArg (fun y:N => Set.range (mfderiv I J f y)) hai)

/-- No boundaryless-source hypothesis: only the selected point is interior.
Every chart and endpoint germ is built from the original immersion. -/
theorem exists_start_data_of_interior [IsManifold I ∞ N]
    (f:N→M) (hf:ContMDiff I J ∞ f)
    (himm:∀y,IsDiffImmersionAt I J f y)
    (δ:ℂ→M) (p:ℂ) (x:N) (hx:I.IsInteriorPoint x) (hxp:f x=δ p)
    (hunique:∀y,f y=δ p → y=x)
    (htrans:Disjoint (LinearMap.range (mfderiv 𝓘(ℝ,ℂ) J δ p).toLinearMap)
      (tangentPlane (I:=I) (J:=J) f x))
    (U:Set N) (hU:IsOpen U) (hxU:x∈U) :
    ∃ a:StartData (I:=I) (J:=J) f δ p,a.chart.source⊆U ∧ a.chart.symm 0=x := by
  let a₀ := DifferentialGeometry.Manifold.interiorChart I ∞ x
  have hx₀:x∈a₀.source :=
    (DifferentialGeometry.Manifold.mem_interiorChart_source_iff I ∞ x).mpr hx
  let c := ActualArcDiskClearing.restrictSourceOpen (OrdinaryEndpointSource.centered a₀ x) U hU
  have hxc:x∈c.source := ⟨hx₀,hxU⟩
  have hcx:c x=0 := OrdinaryEndpointSource.centered_self a₀ x
  have hc0:(0:ℂ)∈c.target := hcx ▸ c.map_source hxc
  have hci:c.symm (0:ℂ)=x := by
    have hh := c.left_inv hxc
    rw [hcx] at hh
    exact hh
  let F:ℂ→M := fun z => f (c.symm z)
  have hF:ContMDiffOn 𝓘(ℝ,ℂ) J ∞ F c.target :=
    hf.comp_contMDiffOn c.symm.contMDiffOn
  have hformula:∀y∈c.source,f y=F (c y) := by
    intro y hy
    exact (congrArg f (c.left_inv hy)).symm
  have hFi:IsDiffImmersionAt 𝓘(ℝ,ℂ) J F 0 :=
    (himm x).comp_isLocalDiffeomorphAt_left hci
      (c.symm.isLocalDiffeomorphAt _ _ _ hc0) (by simp)
  have ht:Disjoint (LinearMap.range (mfderiv 𝓘(ℝ,ℂ) J δ p).toLinearMap)
      (LinearMap.range (mfderiv 𝓘(ℝ,ℂ) J F 0).toLinearMap) := by
    rw [parametrization_tangentPlane c x hxc hcx f hf F hformula]
    exact htrans
  exact ⟨{ chart := c
           zero_mem := hc0
           param := F
           smoothSet := c.target
           isOpen_smoothSet := c.open_target
           zero_mem_smoothSet := hc0
           smooth := hF
           center := (congrArg f hci).trans hxp
           formula := hformula
           regular := hFi.mfderiv_injective
           transverse := ht
           unique := fun y hy => (hunique y hy).trans hci.symm },
    (fun y hy => hy.2),hci⟩

end Poincare4D.ManifoldArcRealization.FiniteFamilyDiskClearing
