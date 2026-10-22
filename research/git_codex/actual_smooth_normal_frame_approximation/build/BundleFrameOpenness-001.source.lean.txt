import NativeFrameOnCompact

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSmoothNormalFrameApproximation

/-- Linear independence of finitely many continuous sections is an OPEN
condition in a genuine vector bundle. The proof uses local trivializations;
it does not impose a continuous norm or global fixed-fibre identification. -/
theorem isOpen_linearIndependent_sections
    {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : B → Type*} [∀ x, AddCommGroup (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    {ι : Type*} [Finite ι] (s : ι → ∀ x, V x)
    (hs : ∀ i, Continuous (fun x => (⟨x,s i x⟩ : TotalSpace F V))) :
    IsOpen {x | LinearIndependent ℝ (fun i => s i x)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let e := trivializationAt F V x
  have he : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
  have hc : ContinuousAt (fun y => fun i => (e ⟨y,s i y⟩).2) x := by
    apply continuousAt_pi.mpr
    intro i
    exact ((e.continuousOn.continuousAt (e.open_source.mem_nhds (e.mem_source.mpr he))).comp
      (hs i).continuousAt).snd
  have hli : LinearIndependent ℝ (fun i => (e ⟨x,s i x⟩).2) :=
    hx.map' (e.linearEquivAt ℝ x he).toLinearMap
      (LinearMap.ker_eq_bot.mpr (e.linearEquivAt ℝ x he).injective)
  have hn : ∀ᶠ y in 𝓝 x, LinearIndependent ℝ (fun i => (e ⟨y,s i y⟩).2) :=
    hc.eventually (isOpen_setOfPred_linearIndependent.mem_nhds hli)
  filter_upwards [e.open_baseSet.mem_nhds he,hn] with y hy hly
  exact ((e.linearEquivAt ℝ y hy).toLinearMap.linearIndependent_iff
    (LinearMap.ker_eq_bot.mpr (e.linearEquivAt ℝ y hy).injective)).mp hly

end Poincare4D.ActualSmoothNormalFrameApproximation
