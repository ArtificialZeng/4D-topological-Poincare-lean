import NativePOuterMiddleTarget

/-!
# DS201: actual pointwise outer-`p`-sphere to the SAME middle lower face

The outer sphere `morseNorm 5 y = C.data.ρB` lies on the upper boundary of the
actual axis annulus, so the existing `PAxialAnnulusGeometry.annulus_geometry`
puts its chart point in the genuine SAME middle oriented tube with the actual
`ζ` bound.  `LevelTransition.index_zero_level` computes the height, the literal
`ρB` formula and `C.gamma_eq` identify it with `k.middle.lo₂`, and the raw
DS184 buffer bounds give `lo₂ ≤ hi₁` together with the wider closed carrier
height slab.  DS191's carrier characterization then gives the original closed
carrier.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativePOuterMiddleTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- The actual raw pointwise outer-face bridge.  No G/Phi/rhoS, tube, height or
carrier certificate is an input. -/
theorem nativePOuterMiddleTarget_proof [T2Space P] :
    nativePOuterMiddleTarget (P := P) (U := U) (g := g) (a := a) (b := b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K k y hy hB
  -- Actual raw DS184 buffer bounds (the literal ε₁, ε₂, η).
  have buf := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
  dsimp only at buf
  -- The actual middle parameters are the canonical ones on the SAME cone/consts.
  let Cf : CanonicalFullCancelConsts D F hp hq ε := ⟨C, K⟩
  have hmid : k.middle = Cf.middleParameters hg hε hchart hlt := rfl
  have hvals := CanonicalFullCancelConsts.middleParameters_values Cf hg hε hchart hlt
  dsimp only at hvals
  obtain ⟨-, heta, hc1, hc2, -, hδ', -, -⟩ := hvals
  have hc1k : k.middle.c₁ = g p + C.data.γ := by rw [hmid]; exact hc1
  have hc2k : k.middle.c₂ = g q - C.data.ν := by rw [hmid]; exact hc2
  have hetak : k.middle.η = bufferEta D hp hq ε := by rw [hmid]; exact heta
  have hδ'k : k.middle.δ' = K.δ' := by rw [hmid]; simpa [Cf] using hδ'
  -- The outer sphere is the upper boundary of the actual closed annulus.
  have hyA : C.data.ρA ≤ morseNorm 5 y := by
    rw [hy]; exact C.data.base_bounds.1.trans C.data.base_bounds.2
  have hyB : morseNorm 5 y ≤ C.data.ρB := le_of_eq hy
  obtain ⟨-, hT, hζ⟩ := PAxialAnnulusGeometry.annulus_geometry hg hε hchart hlt C K hyA hyB hB
  -- Literal height: g(χ y) = g p + N(y)^2/2 = g p + γ + η/4 = lo₂.
  have hR : morseNorm 5 y ≤ (D.chart p hp).R := by
    rw [hy]
    exact (le_of_lt C.data.right).trans (D.hrm p hp).2
  have hlevel : g ((D.chart p hp).χ y) = g p + morseNorm 5 y ^ 2 / 2 :=
    LevelTransition.index_zero_level (D := D) hp (hkp := C.data.hkp) hR
  have hlowpos : 0 < lowerEps D hp ε := by
    unfold lowerEps; positivity
  have hetapos : 0 < bufferEta D hp hq ε := by
    simpa only [bufferEta, lowerEps, upperEps] using buf.eta_pos
  have heta_left : bufferEta D hp hq ε < lowerEps D hp ε - (D.chart p hp).r₀ ^ 2 / 2 := by
    simpa only [bufferEta, lowerEps, upperEps] using buf.eta_left
  have hN2 : morseNorm 5 y ^ 2 = 2 * C.data.γ + bufferEta D hp hq ε / 2 := by
    rw [hy, C.rhoB_eq]
    dsimp only [CancelBufferCone.rhoB]
    have harg : 0 ≤ 2 * lowerEps D hp ε + bufferEta D hp hq ε / 2 := by linarith
    rw [Real.sq_sqrt harg, C.gamma_eq]
  have hheight : g ((D.chart p hp).χ y) = k.middle.lo₂ := by
    rw [hlevel, hN2]
    dsimp only [NativeMiddleField.Parameters.lo₂]
    rw [hc1k, hetak]
    ring
  -- The raw scalar gap gives lo₂ ≤ hi₁.
  have hsum : lowerEps D hp ε + upperEps D hq ε + bufferEta D hp hq ε / 2 < 2 * ε := by
    have ha : lowerEps D hp ε = ((D.chart p hp).r₀ ^ 2 / 2 + ε) / 2 := rfl
    have hb : upperEps D hq ε = ((D.chart q hq).r₀ ^ 2 / 2 + ε) / 2 := rfl
    rw [ha] at heta_left ⊢
    rw [hb] at ⊢
    nlinarith [heta_left, hchart p hp, hchart q hq]
  have hlo_hi : k.middle.lo₂ ≤ k.middle.hi₁ := by
    have hlo : k.middle.lo₂ = g p + C.data.γ + bufferEta D hp hq ε / 4 := by
      dsimp only [NativeMiddleField.Parameters.lo₂]
      rw [hc1k, hetak]
    have hhi : k.middle.hi₁ = g q - C.data.ν - bufferEta D hp hq ε / 4 := by
      dsimp only [NativeMiddleField.Parameters.hi₁]
      rw [hc2k, hetak]
    rw [hlo, hhi, C.gamma_eq, C.nu_eq]
    linarith [hsum, hlt]
  -- The wider closed carrier height slab.
  have hlow : k.middle.c₁ - k.middle.η / 2 ≤ g ((D.chart p hp).χ y) := by
    rw [hheight]
    dsimp only [NativeMiddleField.Parameters.lo₂]
    linarith [k.middle.hη]
  have hhigh : g ((D.chart p hp).χ y) ≤ k.middle.c₂ + k.middle.η / 2 := by
    rw [hheight]
    dsimp only [NativeMiddleField.Parameters.lo₂]
    linarith [k.middle.hc, k.middle.hη]
  have hζle : ‖k.middle.ζ ((D.chart p hp).χ y)‖ ≤ k.middle.δ' := by
    rw [hδ'k]
    exact hζ.le
  -- The EXISTING DS191 closed-carrier characterization on the actual tube.
  have hcarrier : (D.chart p hp).χ y ∈ k.middle.carrier :=
    (NativeMiddleCarrierCharacterization.mem_carrier_iff_of_mem_orientedTube
      (D := D) (F := F) (q := q) hq k.middle hg ((D.chart p hp).χ y) hT).2
      ⟨⟨hlow, hhigh⟩, hζle⟩
  refine ⟨hheight, ?_⟩
  refine ⟨hcarrier, ?_⟩
  rw [Set.mem_preimage]
  exact ⟨hheight.ge, by rw [hheight]; exact hlo_hi⟩

end Poincare4D.NativeRelativeCriticalSwap.NativePOuterMiddleTargets
