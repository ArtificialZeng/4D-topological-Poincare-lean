import PrescribedBandField

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.PrescribedBandMain
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap RegularLevelSmoothTransport VariableRateSpeedTargets PrescribedBandTargets PrescribedBandField
open NativeFlow NativeBoundaryFlow NativeRegularSlabProduct
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- Complete the actual constructed field, retaining the identical V and
using its EXPORTED pointwise slab rate and global bounds. -/
theorem complete_of_slab (D₀ : OriginalMorseData U g f₀ f₁)
    {lo hi : ℝ} (A : SlabField g lo hi) :
    ∃B : SmoothRegularFlow U g lo hi,B.field=A.V := by
  have hc := exists_capped_complete_solution_family U A.V A.smooth A.tangent A.compact
  obtain ⟨F,hzero,hcurve,hadd,hsm,hends,hstationary⟩ :=
    exists_smooth_native_complete_family U A.V A.compact hc
  refine ⟨{
    field:=A.V,field_smooth:=A.smooth,compact_support:=A.compact,
    flow:=F,zero:=hzero,integral:=hcurve,add:=hadd,smooth:=hsm,
    ends:=fun x t=>⟨(hends x t).1,(hends x t).2.1⟩,stationary:=hstationary,value:=?_},rfl⟩
  intro x t hx ht
  have hh := native_integralCurve_slab_rate g D₀.smooth A.V A.rate A.bounds (hcurve x) t
    (by simpa only [hzero] using hx) (by simpa only [hzero] using ht)
  simpa only [hzero] using hh.1

theorem actualPrescribedRegularBandTarget_holds :
    actualPrescribedRegularBandTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀ lo hi hlo R a b y0 y1 hy0 hy1 X0 X1 O0 O1 h
  obtain ⟨A⟩ := actualPrescribedBandFieldTarget_holds D₀ lo hi hlo R y0 y1 X0 X1 O0 O1 h
  obtain ⟨F,hF⟩ := complete_of_slab D₀ A.new
  let B : SmoothTransportFamily U g D₀.smooth lo hi R := transportFamilyOfFlow F
  let c : ℝ := (lo+hi)/2
  have hc : c∈Ioo lo hi := ⟨by dsimp [c];linarith,by dsimp [c];linarith⟩
  have ha : a∈Icc lo hi := by
    have hh := h.band0 y0 h.contains0
    rw [hy0] at hh
    exact ⟨hh.1.le,hh.2.le⟩
  have hb : b∈Icc lo hi := by
    have hh := h.band1 y1 h.contains1
    rw [hy1] at hh
    exact ⟨hh.1.le,hh.2.le⟩
  let x0 := B.dynamics.flow y0 (a-c)
  let x1 := B.dynamics.flow y1 (b-c)
  have hf : B.dynamics.field=A.new.V := hF
  have hback0 : B.dynamics.flow x0 (c-a)=y0 := by
    dsimp [x0]
    rw [←B.dynamics.add,show (c-a)+(a-c)=0 by ring,B.dynamics.zero]
  have hback1 : B.dynamics.flow x1 (c-b)=y1 := by
    dsimp [x1]
    rw [←B.dynamics.add,show (c-b)+(b-c)=0 by ring,B.dynamics.zero]
  refine ⟨A,B,c,x0,x1,hf,hc,rfl,rfl,?_,?_,hback0,hback1,?_⟩
  · change g (B.dynamics.flow y0 (a-c))=c
    rw [B.dynamics.value y0 (a-c) (by rw [hy0];exact ha)
      (by rw [hy0,show a-(a-c)=c by ring];exact ⟨hc.1.le,hc.2.le⟩),hy0]
    ring
  · change g (B.dynamics.flow y1 (b-c))=c
    rw [B.dynamics.value y1 (b-c) (by rw [hy1];exact hb)
      (by rw [hy1,show b-(b-c)=c by ring];exact ⟨hc.1.le,hc.2.le⟩),hy1]
    ring
  · refine ⟨h.smooth0,h.smooth1,A.open0,A.open1,
      h.disjoint.mono A.subset0 A.subset1,?_,?_,
      fun x hx=>h.positive0 x (A.subset0 hx),fun x hx=>h.positive1 x (A.subset1 hx),?_,?_⟩
    · rw [hback0]
      exact A.contains0
    · rw [hback1]
      exact A.contains1
    · intro x hx
      rw [hf,A.normalized0 x hx,smul_smul,mul_inv_cancel₀ (ne_of_gt (h.positive0 x (A.subset0 hx))),one_smul]
    · intro x hx
      rw [hf,A.normalized1 x hx,smul_smul,mul_inv_cancel₀ (ne_of_gt (h.positive1 x (A.subset1 hx))),one_smul]

#print axioms complete_of_slab
#print axioms actualPrescribedRegularBandTarget_holds
end Poincare4D.PrescribedBandMain
