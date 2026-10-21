import NativeGoodCancelConstsTarget
import NativeGoodWidthNumeric
import NativeOtherArmSupportEscape
import NativeCancelZetaLowerBound
import NativeSheetNeighborhood
import NativeSheetDefectSign

/-!
# CL-NATIVE-GOOD-CANCEL-CONSTS-FINAL: the exact native Good producer

Proves the UNCHANGED frozen original-data target
`Poincare4D.NativeRelativeCriticalSwap.GoodCancelConsts.nativeGoodCancelConstsTarget`:
on the literal raw `D/F/g/W`, `hg`, `hε`, the good pair, the chart and gap bounds and the SAME
supplied canonical cone `C`, there are actual full constants `K` with ALL fourteen reference
`NativeGood` fields.

Every radius and family is an actual output of an existing compiled producer, consumed here:

* `hHσ`: DS192 `nativeSheetNeighborhoodTarget_proof` gives `r₁`;
* `hLσ`: DS195 `nativeSheetDefectSignTarget_proof` (`4b4d75c81`) gives `rL`;
* whole-carrier ceiling: Claude `nativeOtherArmSupportEscapeTarget_holds` (`ad9519939`) gives `rC`;
* `δ'' = min (min r₁ rL) (√ε/2)`;
* width: Claude numeric phase `nativeGoodWidthNumericTarget_holds` (`6f69c38cb`, DS194 inside) gives `K₁`
  with `K₁.δ' < δ''`, `K₁.δ' ≤ rC`, `8K₁.δ'² ≤ ε`, `K₁.δ'² ≤ ε/16` and the G6 bound;
* `mζ` for `⟨C,K₁⟩`: Claude `nativeCancelZetaLowerBoundTarget_proof` (`e54dcbfbc`);
* `(ρ₁, T₂, harm₁)` for `K₁`: the whole-carrier escape family above;
* final `K`: `exists_final_shrink` (`6f69c38cb`; Codex `FullConstsDeltaShrink.shrink` inside), with the
  same `δ'`/`τ` and unrestricted `hζmin`, `hδq`, whole-carrier `harm` and `hδarm`.

No sign, capture, compactness, ζmin, escape or Good certificate is a premise. Not proved here:
new-field escape, the modified Morse height, cancellation, DET, a product, Freedman.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.GoodCancelConsts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifoldFinal : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- **CL-NATIVE-GOOD-CANCEL-CONSTS-FINAL.** The exact native Good producer: actual full constants
on the SAME canonical cone with all fourteen reference Good fields, from the original raw data. -/
theorem nativeGoodCancelConstsTarget_holds [T2Space P] :
    nativeGoodCancelConstsTarget (P := P) (U := U) (g := g) (a := a) (b := b) := by
  unfold nativeGoodCancelConstsTarget
  intro p q D F hg hp hq ε hε hgood hchart hlt C
  -- 1. actual raw radii: hHσ (DS192), hLσ (DS195) and the whole-carrier ceiling
  obtain ⟨r₁, hr₁, hH⟩ := NativeSheetNeighborhoodTargets.nativeSheetNeighborhoodTarget_proof
    (P := P) (U := U) (g := g) (a := a) (b := b) D F hg hp hq hε hchart hlt C
  obtain ⟨rL, hrL, hL⟩ := NativeSheetDefectSignTargets.nativeSheetDefectSignTarget_proof
    (P := P) (U := U) (g := g) (a := a) (b := b) D F hg hp hq hε hchart hlt C
  obtain ⟨rC, hrC, hesc⟩ := OtherArmSupportEscape.nativeOtherArmSupportEscapeTarget_holds
    (P := P) (U := U) (g := g) (a := a) (b := b) D F hp hq hg hε hgood hchart hlt C
  -- 2. the reference δ''
  set δ'' : ℝ := min (min r₁ rL) (Real.sqrt ε/2) with hδ''def
  have hδ''0 : 0<δ'' := lt_min (lt_min hr₁ hrL) (div_pos (Real.sqrt_pos.2 hε) (by norm_num))
  have hδ''r₁ : δ''≤r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ''rL : δ''≤rL := (min_le_left _ _).trans (min_le_right _ _)
  have hδ''s : δ''≤Real.sqrt ε/2 := min_le_right _ _
  have hδ''ε : δ''^2<ε := by
    have hs := Real.sq_sqrt hε.le
    have := mul_le_mul hδ''s hδ''s hδ''0.le (div_nonneg (Real.sqrt_nonneg ε) (by norm_num))
    nlinarith
  -- 3. actual width selection below δ'' and the carrier ceiling
  obtain ⟨K₁, hK₁δ'', hK₁r, hK₁8, hK₁16, hK₁G6⟩ :=
    GoodWidthNumeric.nativeGoodWidthNumericTarget_holds (P := P) (U := U) (g := g) (a := a) (b := b)
      D F hg hp hq hε hchart hlt C δ'' rC hδ''0 hrC
  -- 4. actual mζ and whole-carrier escape family for K₁
  obtain ⟨m, hm, hζ₁⟩ := CancelZetaLowerBound.nativeCancelZetaLowerBoundTarget_proof
    (P := P) (U := U) (g := g) (a := a) (b := b) D F hp hq hg hε hchart hlt ⟨C, K₁⟩
  obtain ⟨ρ₁, T₂, hρ₁, hT₂, -, -, harm₁⟩ := hesc K₁ hK₁r
  -- 5. final δ shrink with the same δ′ and τ
  obtain ⟨K, hKδ', -, -, hζmin, hδq, harm, hδarm⟩ :=
    GoodWidthNumeric.exists_final_shrink C hg hε hchart hlt K₁ hK₁16 hK₁G6 hm hζ₁ hρ₁ harm₁
  -- 6. all fourteen fields
  refine ⟨K, ⟨{
    δ'' := δ''
    hδ'δ'' := by rw [hKδ']; exact hK₁δ''
    hδ''ε := hδ''ε
    hHσ := fun v hv => hH v (hv.trans_le hδ''r₁)
    hLσ := fun v hv0 hv => hL v hv0 (hv.trans_le hδ''rL)
    hδ'8 := by rw [hKδ']; exact hK₁8
    hζmin := hζmin
    hδq := hδq
    ρ₁ := ρ₁
    T₂ := T₂
    hρ₁ := hρ₁
    hT₂ := hT₂
    harm := harm
    hδarm := hδarm }⟩⟩

#print axioms nativeGoodCancelConstsTarget_holds

end Poincare4D.NativeRelativeCriticalSwap.GoodCancelConsts
