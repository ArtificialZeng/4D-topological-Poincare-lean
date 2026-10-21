import NativeFullCancelConstsTarget

/-!
# CL-NATIVE-FULL-CANCEL-CONSTS: the actual full native cancellation constants

Root dispatch `cfa8fceba`; source specification `0bce83784`. This is the native counterpart of reference
`stable435/.../Cancellation/Setup/CancelField.lean:1073-1089` (`CancelConsts`) and `2726-2759` (`exists_cancelConsts`),
on the SAME actual `D`/`F`/`g`/`hp`/`hq` and raw `CancelAxisTube.AxisData B`. Neither hdB nor hcone is an input.
Both are produced here from the actual suppliers:
- my whole oriented p-ball hdB, `CancelHdB.native_cancel_hdB` (`2c67983b`);
- root's actual strict normalized cone, `CancelNormalizedCone.exists_nativeCancelConeConsts`.

**Route.**
1. From the raw `B` fields, `ρA² ≤ 2γ ≤ ρB²`. So `B.heights` gives `c₁ = g p + γ ∈ Ioo a b`, and `B.lo_bound`
   gives `B.lo < c₁`. `B.levels` gives `c₁ < c₂`, and the target's two raw bounds give `c₂ ∈ Ioo a b` and
   `c₂ < B.hi`.
2. The actual hdB yields `δ₀`. Set `δ' = min (δ₀/2) (√ε/2)`, so that `0 < δ' < δ₀` and `δ'² < ε`.
3. The actual normalized cone at `δ'` yields `δ`, `τ`, `2δ < δ'`, `4δ² < ε`, `τ² ≤ 1/4` and the strict
   normalized hcone.
4. The hdB field restricts to `δ'`. `B.qUq` is literally the target's `negativeCoordinate`, and `B.axis` is literally
   `transitionAxis B.y₀`.

The Hausdorff premise is the target's explicit `[_instT2 : T2Space P]`. No new raw premise is added.

Not done here: the canonical `B` constructor (`native_cancel_buffer_cone`), the full cancellation field, the nonzero
theorem, the flow, and the cancellation. Not claimed: Whitney/DET, a product, Poincaré.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.FullCancelConsts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets NativeLevelTransitionTargets NativeCancelHdBTargets
open NativeFullCancelConstsTargets CancelAxisTube
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- **The actual full native cancellation constants** (native counterpart of reference `exists_cancelConsts`). It
proves EXACTLY root's `NativeFullCancelConstsTargets.nativeFullCancelConstsTarget`, with the target's explicit
Hausdorff binder. -/
theorem nativeFullCancelConstsTarget_holds [T2Space P] :
    nativeFullCancelConstsTarget (P := P) (U := U) (g := g) (a := a) (b := b) := by
  unfold nativeFullCancelConstsTarget
  intro p q D F hg hp hq B σ ε hσ hσu hε h2γ h3ε hlo hreg hc₂ab hc₂hi
  -- 1. the raw p-annulus levels: c₁ = g p + γ is in the strip and above B.lo
  have hρA := B.rhoA_pos
  have hsq : Real.sqrt (2 * B.γ) ^ 2 = 2 * B.γ := Real.sq_sqrt (by linarith [B.hγ])
  have hA2 : B.ρA ^ 2 ≤ 2 * B.γ := by
    have := pow_le_pow_left₀ hρA.le B.base_bounds.1 2
    rwa [hsq] at this
  have hB2 : 2 * B.γ ≤ B.ρB ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) B.base_bounds.2 2
    rwa [hsq] at this
  have hc₁mem : g p + B.γ ∈ Icc (g p + B.ρA ^ 2 / 2) (g p + B.ρB ^ 2 / 2) := ⟨by linarith, by linarith⟩
  have hc₁ab : g p + B.γ ∈ Ioo a b := B.heights hc₁mem
  have hloc₁ : B.lo < g p + B.γ := by linarith [B.lo_bound]
  have hord : B.lo < g p + B.γ ∧ g p + B.γ < g q - B.ν ∧ g q - B.ν < B.hi := ⟨hloc₁, B.levels, hc₂hi⟩
  -- 2. the actual whole oriented p-ball hdB
  obtain ⟨δ₀, hδ₀, hdB⟩ := CancelHdB.native_cancel_hdB F hp hq hg B.hkp B.hkq hε B.hν B.hγ h2γ h3ε hlo rfl rfl
    hord hc₁ab hc₂ab hreg B.u_mem B.u_pure B.u_sq B.y_mem B.y_sq B.entry (σ := σ) hσu
  -- 3. the width δ'
  have hsε : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  set δ' : ℝ := min (δ₀ / 2) (Real.sqrt ε / 2) with hδ'def
  have hδ'pos : 0 < δ' := lt_min (by positivity) (by positivity)
  have hδ'δ₀ : δ' < δ₀ := (min_le_left _ _).trans_lt (by linarith)
  have hδ'ε : δ' ^ 2 < ε := by
    have h1 : δ' ≤ Real.sqrt ε / 2 := min_le_right _ _
    have h2 := pow_le_pow_left₀ hδ'pos.le h1 2
    have hs := Real.sq_sqrt hε.le
    nlinarith
  -- 4. the actual strict normalized cone at δ'
  obtain ⟨K⟩ := CancelNormalizedCone.exists_nativeCancelConeConsts B hg hσ hσu hδ'pos hε
  -- 5. assemble
  exact ⟨{ δ := K.δ
           δ' := δ'
           τ := K.τ
           hδ := K.hδ
           hδ' := hδ'pos
           hτ := K.hτ
           hδδ' := K.hδδPrime
           hδ'ε := hδ'ε
           hτ1 := K.hτ1
           hδsq := K.hδsq
           hdB := fun y hy hx hζ0 hζδ => hdB y hy hx.1 hx.2 hζ0 (hζδ.trans hδ'δ₀)
           hcone := K.hcone }⟩

end Poincare4D.NativeRelativeCriticalSwap.FullCancelConsts
