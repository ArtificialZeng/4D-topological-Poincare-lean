import B2SCommonRegularCutoff
noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap LowerModel

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

variable {X : OneCrossing C}

omit [T2Space P] in
private theorem common_rate_along_flow (C : NativePair S) {x : W U} {g : W U → ℝ}
    (hg : MDifferentiableAt fiveModel 𝓘(ℝ,ℝ) g x) :
    HasDerivAt (fun t => g (C.flow.flow t x)) (dfV fiveModel g C.strip.V x) 0 := by
  let γ := fun t => C.flow.flow t x
  have hg' : MDifferentiableAt fiveModel 𝓘(ℝ,ℝ) g (γ 0) := by
    change MDifferentiableAt fiveModel 𝓘(ℝ,ℝ) g (C.flow.flow 0 x)
    rwa [C.flow.flow_zero]
  have h := (hasMFDerivAt_iff_hasFDerivAt.mp (hg'.hasMFDerivAt.comp 0 (C.flow.integral x 0)))
  have hd : HasDerivAt (fun t => g (γ t)) (dfV fiveModel g C.strip.V (γ 0)) 0 := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply h.congr_fderiv
    apply ContinuousLinearMap.ext
    intro r
    change ℝ at r
    change (mfderiv fiveModel 𝓘(ℝ,ℝ) g (γ 0))
      ((r : ℝ) • C.strip.V (γ 0)) = r • dfV fiveModel g C.strip.V (γ 0)
    rw [map_smul]
    rfl
  have hzero : γ 0 = x := C.flow.flow_zero x
  rwa [hzero] at hd

namespace OriginalCommonBlendCutoffs

variable {B : OriginalCommonRegularTube X} (A : OriginalCommonBlendCutoffs B)

def blend (g h : W U → ℝ) (x : W U) : ℝ := A.weightP x * g x + A.weightQ x * h x

omit [T2Space P] in
theorem switch_zero {s : ℝ} (hs : s ≤ A.lo) : commonHeightWeight A.lo A.hi s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hs) (sub_nonneg.mpr A.order.2.2.1.le))

omit [T2Space P] in
theorem switch_one {s : ℝ} (hs : A.hi ≤ s) : commonHeightWeight A.lo A.hi s = 1 :=
  Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ (sub_pos.mpr A.order.2.2.1)).mpr (by linarith))

omit [T2Space P] in
theorem switch_deriv_nonneg (s : ℝ) : 0 ≤ deriv (commonHeightWeight A.lo A.hi) s := by
  have hm : Monotone (commonHeightWeight A.lo A.hi) :=
    Real.smoothTransition.monotone.comp
      (fun _ _ hab => div_le_div_of_nonneg_right (sub_le_sub_right hab _)
        (sub_nonneg.mpr A.order.2.2.1.le))
  exact ((commonHeightWeight_smooth A.lo A.hi).differentiable (by simp) s).hasDerivAt.nonneg_of_monotone hm

omit [T2Space P] in
/-- The unit-speed phase fixes the sign and the exact term involving the
difference between the two branch values. -/
theorem blend_rate {x : W U} (hx : x ∈ A.O) {g h : W U → ℝ}
    (hg : MDifferentiableAt fiveModel 𝓘(ℝ,ℝ) g x)
    (hh : MDifferentiableAt fiveModel 𝓘(ℝ,ℝ) h x) :
    dfV fiveModel (A.blend g h) C.strip.V x =
      (1 - commonHeightWeight A.lo A.hi (S.f x)) * dfV fiveModel g C.strip.V x +
        commonHeightWeight A.lo A.hi (S.f x) * dfV fiveModel h C.strip.V x +
        deriv (commonHeightWeight A.lo A.hi) (S.f x) * (g x - h x) := by
  let k := commonHeightWeight A.lo A.hi
  let F := fun y => (1 - k (S.f y)) * g y + k (S.f y) * h y
  have hk := commonHeightWeight_smooth A.lo A.hi
  have hf := original_height_smooth_five S
  have hkM : MDifferentiableAt fiveModel 𝓘(ℝ,ℝ) (k ∘ S.f) x :=
    (hk.comp_contMDiff hf).contMDiffAt.mdifferentiableAt (by simp)
  have hF : MDifferentiableAt fiveModel 𝓘(ℝ,ℝ) F x :=
    ((mdifferentiableAt_const.sub hkM).mul hg).add (hkM.mul hh)
  have hfTime := common_rate_along_flow C (x := x) (hf.contMDiffAt.mdifferentiableAt (by simp))
  rw [B.unit_rate (A.O_in_domain hx)] at hfTime
  have hgTime := common_rate_along_flow C hg
  have hhTime := common_rate_along_flow C hh
  have hd : HasDerivAt (fun t => k (S.f (C.flow.flow t x))) (deriv k (S.f x) * (-1)) 0 := by
    have h₁ := (hk.differentiable (by simp) (S.f x)).hasDerivAt
    exact h₁.comp_of_eq 0 hfTime (by rw [C.flow.flow_zero])
  have hcalc := ((hd.const_sub 1).mul hgTime).add (hd.mul hhTime)
  have hrate := (common_rate_along_flow C hF).unique hcalc
  rw [C.flow.flow_zero] at hrate
  have hev : A.blend g h =ᶠ[𝓝 x] F := by
    filter_upwards [A.open_O.mem_nhds hx] with y hy
    have hone : A.χ y = 1 := A.χ_one hy
    simp only [blend, weightP, weightQ, hone, one_mul, F, k]
  unfold dfV at ⊢
  rw [hev.mfderiv_eq (I := fiveModel) (I' := 𝓘(ℝ,ℝ)),hev.eq_of_nhds]
  change dfV fiveModel F C.strip.V x =
    (1 - k (S.f x)) * dfV fiveModel g C.strip.V x +
      k (S.f x) * dfV fiveModel h C.strip.V x + deriv k (S.f x) * (g x - h x)
  rw [hrate]
  ring

omit [T2Space P] in
/-- A value comparison and the positive weighted branch rates suffice
for positive flow derivative on the verified plateau neighborhood. -/
theorem blend_rate_pos_of_comparison {x : W U} (hx : x ∈ A.O) {g h : W U → ℝ}
    (hg : MDifferentiableAt fiveModel 𝓘(ℝ,ℝ) g x)
    (hh : MDifferentiableAt fiveModel 𝓘(ℝ,ℝ) h x)
    (hcompare : h x ≤ g x)
    (hweighted : 0 < (1 - commonHeightWeight A.lo A.hi (S.f x)) * dfV fiveModel g C.strip.V x +
      commonHeightWeight A.lo A.hi (S.f x) * dfV fiveModel h C.strip.V x) :
    0 < dfV fiveModel (A.blend g h) C.strip.V x := by
  rw [A.blend_rate hx hg hh]
  exact add_pos_of_pos_of_nonneg hweighted
    (mul_nonneg (A.switch_deriv_nonneg _) (sub_nonneg.mpr hcompare))

end OriginalCommonBlendCutoffs

theorem exists_originalCommonRegularBand (X : OneCrossing C)
    (hclear : closure (range X.gamma) ⊆ originalCancellationRoom D) :
    ∃ B : OriginalCommonRegularTube X, Nonempty (OriginalCommonBlendCutoffs B) := by
  obtain ⟨B⟩ := exists_originalCommonRegularTube X hclear
  exact ⟨B,exists_originalCommonBlendCutoffs B⟩

end Poincare4D.B2S
