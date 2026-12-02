import B2SOriginalOldFlowbox

noncomputable section
set_option autoImplicit false

open Set Metric Filter Function Topology TopologicalSpace Manifold
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap

attribute [local instance] finrank_real_complex_fact'
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E5)
local notation "IS" => 𝓘(ℝ,Fin 4 → ℝ)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {p : W U}

def originalOldSliceInclusion : (Fin 4 → ℝ) →L[ℝ] E5 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => Fin.cons (n := 4) (α := fun _ => ℝ) (0:ℝ) u
      map_add' := by
        intro u v
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_smul' := by
        intro c u
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp }

private theorem originalOldSliceInclusion_zero (u : Fin 4 → ℝ) :
    originalOldSliceInclusion u 0 = 0 := rfl

private theorem originalOldSliceInclusion_succ (u : Fin 4 → ℝ) (j : Fin 4) :
    originalOldSliceInclusion u j.succ = u j := rfl

omit [T2Space P] in
theorem OriginalOldFlowbox.height_differential (Q : OriginalOldFlowbox S p)
    {y : E5} (hy : y ∈ Q.chart.source) (v : E5) :
    mfderiv nativeModel IR S.f (Q.chart y) (mfderiv IE nativeModel Q.chart y v) = v 0 := by
  let e := Q.chart
  have he := (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hf := (S.smooth (e y)).mdifferentiableAt (by simp)
  have hEg : (S.f ∘ e) =ᶠ[𝓝 y] (fun z : E5 => S.f p + z 0) :=
    Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hy) Q.height
  have hD : HasFDerivAt (fun z : E5 => S.f p + z 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) 0) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) 0).hasFDerivAt.const_add _
  have h := (mfderiv_comp y hf he).symm.trans
    (hEg.mfderiv_eq.trans hD.hasMFDerivAt.mfderiv)
  exact DFunLike.congr_fun h v

omit [T2Space P] in
/-- The physical central slice has the full tangent space of the old
level. The actual old normalized field is transverse since its height
derivative is minus one. -/
theorem OriginalOldFlowbox.slice_rank (Q : OriginalOldFlowbox S p)
    {u : Fin 4 → ℝ} (hu : originalOldSliceInclusion u ∈ Q.chart.source) :
    let σ : (Fin 4 → ℝ) → W U := Q.chart ∘ originalOldSliceInclusion
    S.f (σ u) = S.f p ∧ Injective (mfderiv IS nativeModel σ u) ∧
      range (mfderiv IS nativeModel σ u) =
        {v | mfderiv nativeModel IR S.f (σ u) v = 0} := by
  let e := Q.chart
  let y := originalOldSliceInclusion u
  let σ : (Fin 4 → ℝ) → W U := e ∘ originalOldSliceInclusion
  have he := (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hu)).mdifferentiableAt (by simp)
  have hL := (e.isLocalDiffeomorphAt IE nativeModel ∞ hu).isInvertible_mfderiv (by simp)
  have hi := originalOldSliceInclusion.hasFDerivAt (x := u) |>.hasMFDerivAt
  have hD : mfderiv IS nativeModel σ u =
      (mfderiv IE nativeModel e y).comp originalOldSliceInclusion := by
    rw [show σ = e ∘ originalOldSliceInclusion from rfl, mfderiv_comp u he hi.mdifferentiableAt, hi.mfderiv]
    rfl
  refine ⟨?_,?_,?_⟩
  · exact (Q.height y hu).trans (by change S.f p + originalOldSliceInclusion u 0 = _; rw [originalOldSliceInclusion_zero,add_zero])
  · rw [hD]
    apply hL.injective.comp
    intro s t h
    funext j
    have hh : originalOldSliceInclusion s j.succ = originalOldSliceInclusion t j.succ :=
      congrArg (fun v : E5 => v j.succ) h
    exact (originalOldSliceInclusion_succ s j).symm.trans (hh.trans (originalOldSliceInclusion_succ t j))
  · rw [hD]
    ext v
    constructor
    · rintro ⟨w,rfl⟩
      exact (Q.height_differential hu (originalOldSliceInclusion w)).trans
        (originalOldSliceInclusion_zero w)
    · intro hv
      obtain ⟨w,hw⟩ := hL.surjective v
      have hw0 : w 0 = 0 := by
        rw [← Q.height_differential hu w,hw]
        exact hv
      refine ⟨fun j => w j.succ,?_⟩
      have heq : originalOldSliceInclusion (fun j => w j.succ) = w := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [originalOldSliceInclusion_zero,hw0]
        · exact originalOldSliceInclusion_succ _ j
      change mfderiv IE nativeModel e y (originalOldSliceInclusion (fun j => w j.succ)) = v
      rw [heq]
      exact hw

end Poincare4D.B2S
