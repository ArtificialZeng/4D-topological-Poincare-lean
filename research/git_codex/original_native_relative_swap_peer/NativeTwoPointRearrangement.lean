import ActualNativeTrajectoryCutoff
import DifferentialGeometry.Topology.Morse.Rearrangement.Rearrange
import NativeShiftMorseData

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}
  {f₀:P→ℝ} {f₁:U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
open ActualNativeCriticalValueShift CountableMorseSupplier

omit [T2Space P] in
/-- A true large monotone height change has the SAME old native critical
and Hessian germs: near the upper point it is an actual constant height
translation. No Boundaryless/affine-Hessian theorem is used on W. -/
theorem native_two_point_rearrangement_shape
    (D₀:OriginalMorseData U g f₀ f₁)
    {D:GradientLikeStrip fiveModel g a b crit}
    (hcrit:∀x,x∈crit↔g x∈Ioo a b∧IsCriticalPointAt nativeModel g x)
    {p q:CappedCylinder (U:Set P)}
    (hpair:∀x∈crit,x=p∨x=q)
    {μ:CappedCylinder (U:Set P)→ℝ}
    (hμ:ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ μ (g ⁻¹' Ioo a b))
    (hμ01:∀x,μ x∈Icc 0 1)
    (hμV:∀x∈g ⁻¹' Ioo a b,(mfderiv fiveModel 𝓘(ℝ,ℝ) μ x) (D.V x)=0)
    (hμp:∀ᶠ x in 𝓝 p,μ x=0) (hμq:∀ᶠ x in 𝓝 q,μ x=1)
    {ρ:ℝ→ℝ} (hρ:ContDiff ℝ ∞ ρ) (hρ':∀t,0<deriv ρ t)
    {a₃ b₃ Δ:ℝ} (hρid:∀t,t∉Ioo a₃ b₃→ρ t=t) (h₃:a<a₃∧b₃<b)
    (hρq:∀ᶠ t in 𝓝 (g q),ρ t=t+Δ) :
    ∀x,LocalShiftShape (I:=nativeModel) g (Rearrange.rearranged g μ ρ) Δ x := by
  have hg5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g := by
    have heq : g ∘ (modelChange U).symm=g := rfl
    simpa only [heq] using D₀.smooth.comp (modelChange U).symm.contMDiff
  intro x
  by_cases hx:g x∈Ioo a b
  · by_cases hxc:x∈crit
    · rcases hpair x hxc with rfl|rfl
      · left
        filter_upwards [hμp] with y hy
        simp only [Rearrange.rearranged_apply,hy,zero_mul,add_zero]
      · right;left
        filter_upwards [hμq,D₀.smooth.continuous.continuousAt.tendsto.eventually hρq] with y hmy hry
        simp only [Rearrange.rearranged_apply,hmy,one_mul,hry]
        ring
    · right;right
      refine ⟨fun hc=>hxc ((hcrit x).mpr ⟨hx,hc⟩),?_⟩
      have hμx : MDifferentiableAt fiveModel 𝓘(ℝ,ℝ) μ x :=
        (hμ.contMDiffAt ((isOpen_Ioo.preimage hg5.continuous).mem_nhds hx)).mdifferentiableAt (by simp)
      have hn5 := Rearrange.not_isCriticalPointAt_rearranged hg5 hμx hρ (hμ01 x) (hρ' (g x))
        (hμV x hx) (D.neg x (Ioo_subset_Icc_self hx) hxc)
      intro hc
      apply hn5
      exact (isCriticalPointAt_transContinuousLinearEquiv_iff nativeModel fiveCoordinates
        (Rearrange.rearranged g μ ρ) x).mpr hc
  · left
    exact Rearrange.rearranged_eventuallyEq_of_notMem D₀.smooth.continuous hρid h₃ hx

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- Relative large rearrangement is genuinely compactly supported in
native interior: at every original physical-boundary point it is locally
unchanged. The moving inner height interval is strictly inside the strip. -/
theorem native_rearrangement_compact_interior_support
    (D₀:OriginalMorseData U g f₀ f₁)
    {μ:CappedCylinder (U:Set P)→ℝ}
    (hμb:∀x∈nativeModel.boundary (CappedCylinder (U:Set P)),g x∈Ioo a b→
      ∀ᶠ y in 𝓝 x,μ y=0)
    {ρ:ℝ→ℝ} {a₃ b₃:ℝ} (hρid:∀t,t∉Ioo a₃ b₃→ρ t=t)
    (h₃:a<a₃∧b₃<b) :
    let K:=tsupport (fun x=>Rearrange.rearranged g μ ρ x-g x)
    IsCompact K ∧ K⊆g ⁻¹' Icc a₃ b₃ ∧
      (∀x∈K,nativeModel.IsInteriorPoint x) ∧
      EqOn (Rearrange.rearranged g μ ρ) g Kᶜ := by
  let K:=tsupport (fun x=>Rearrange.rearranged g μ ρ x-g x)
  have hKsub : K⊆g ⁻¹' Icc a₃ b₃ := by
    apply closure_minimal ?_ (isClosed_Icc.preimage D₀.smooth.continuous)
    intro x hx
    by_contra hgx
    have hn : g x∉Ioo a₃ b₃ := fun hy=>hgx (Ioo_subset_Icc_self hy)
    exact hx (sub_eq_zero.mpr (Rearrange.rearranged_eq_of_notMem hρid hn))
  have hK : IsCompact K :=
    (D₀.proper.isCompact_preimage isCompact_Icc).of_isClosed_subset (isClosed_tsupport _) hKsub
  have hnotB (x:CappedCylinder (U:Set P)) (hx:x∈nativeModel.boundary _) : x∉K := by
    rw [notMem_tsupport_iff_eventuallyEq]
    by_cases hxg:g x∈Ioo a b
    · filter_upwards [hμb x hx hxg] with y hy
      simp only [Rearrange.rearranged_apply,hy,zero_mul,add_zero,sub_self,Pi.zero_apply]
    · filter_upwards [Rearrange.rearranged_eventuallyEq_of_notMem
        D₀.smooth.continuous hρid h₃ hxg] with y hy
      exact sub_eq_zero.mpr hy
  refine ⟨hK,hKsub,fun x hx=>?_,fun x hx=>?_⟩
  · exact (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mpr (fun hb=>hnotB x hb hx)
  · exact sub_eq_zero.mp (image_eq_zero_of_notMem_tsupport (f:=fun x=>Rearrange.rearranged g μ ρ x-g x) hx)

end Poincare4D.NativeRelativeCriticalSwap
