import BoundaryKernelCoordinates

/-! Boundary restriction regularity of the SAME actual joint patch. This is
strictly more than ambient regularity and supplies the boundary-flow consumer.
Only own-end-kernel points are handled; no off-support theorem is presumed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualJointBoundaryRegularity

open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open CommonEndCutProducer HCCommonEndCutContract
open ActualThreeStratumJointPatch ActualCappedLocalCorrection ActualCappedCorrectionRegularity
open ActualEndRoundingPatch CappedEndRounding

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}

/-- A proved boundary profile transfers through a genuine constant-shift germ.
This local helper needs no global smoothness or unavailable source-only import. -/
theorem noncritical_of_eventuallyEq_add_const
    {X : Type} [TopologicalSpace X] [ChartedSpace Euclidean4 X]
    {a b : X → ℝ} {x : X} {r : ℝ}
    (ha : ¬ IsCriticalPointAt 𝓘(ℝ, Euclidean4) a x)
    (h : b =ᶠ[𝓝 x] fun z => a z + r) :
    ¬ IsCriticalPointAt 𝓘(ℝ, Euclidean4) b x := by
  have hmd : MDifferentiableAt 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) a x := by
    by_contra hn
    exact ha (mfderiv_zero_of_not_mdifferentiableAt hn)
  have hadd : (show Euclidean4 →L[ℝ] ℝ from
      mfderiv 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) (fun z => a z + r) x) =
      (show Euclidean4 →L[ℝ] ℝ from mfderiv 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) a x) := by
    change (show Euclidean4 →L[ℝ] ℝ from
      mfderiv 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) (a + fun _ => r) x) = _
    erw [mfderiv_add hmd mdifferentiableAt_const, mfderiv_const, add_zero]
  have hd : (show Euclidean4 →L[ℝ] ℝ from mfderiv 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) b x) =
      (show Euclidean4 →L[ℝ] ℝ from mfderiv 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) a x) :=
    h.mfderiv_eq.trans hadd
  intro hb
  apply ha
  exact hd.symm.trans hb

/-- On an original bottom kernel the BOTTOM RESTRICTION has nonzero E4
differential in the common moving band, not merely a nonzero ambient normal. -/
theorem jointFunction_bottom_noncritical_on_own_kernel (A : JointRoundings F c η)
    (p : BottomAt (f₀ := f₀) (u := u) (v := v) c) (x : P)
    (hx : bottom (U : Set P) x ∈ kernel A (.inr (.inl p)))
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hband : |jointFunction A (bottom (U : Set P) x, s) - c +
      (A.b / 4) * (1 - 2 * s)| ≤ 2 * (A.b / 200)) :
    ¬ IsCriticalPointAt 𝓘(ℝ, Euclidean4)
      (fun z : P => jointFunction A (bottom (U : Set P) z, s)) x := by
  have hpos : 0 ≤ (A.qB p).R₁ := (A.qB p).R₀_nonneg.trans (A.qB p).R₀_R₁.le
  obtain ⟨y, hy, hyx⟩ := bottom_kernel_end_coordinates U (F.bottom.D p.val)
    (F.bottom.e p.val) (A.qB p).R₁ hpos x hx
  have hyr2 := hy.trans_lt (A.qB p).R₁_R₂
  have hyR : morseNorm 4 y < (F.bottom.D p.val).R :=
    hyr2.trans_le ((A.qB p).R₂_le.trans (A.sameB p).2.2.2)
  have hyS : morseNorm 4 y < (F.bottom.D p.val).smoothRadius := by
    rw [← (A.sameB p).2.2.1]
    exact hyr2.trans_le (A.qB p).R₂_smooth
  have hrad := (A.qB p).R₁_R₂.trans (A.boundB p).1
  have htime : (A.qB p).R₁ ^ 2 < (F.bottom.e p.val : ℝ) := by
    nlinarith [(A.qB p).R₁_R₂, (A.boundB p).2.1]
  have hcore := bottomKernel_subset_core U (F.bottom.D p.val) (F.bottom.e p.val)
    (A.qB p).R₁ hpos hrad htime hx
  have hold := kernel_subset_oldMap A (.inr (.inl p)) hx
  let profile : P → ℝ := fun z => bottomEndFamily U (F.bottom.D p.val)
    (A.qB p).ε (A.qB p).r (A.qB p).δ (A.qB p).R₀ (A.qB p).R₁ s (bottom (U : Set P) z)
  have hj := ((bottom (U : Set P)).continuous.tendsto x).eventually
    (jointFunction_eventually_selected_on_oldMap A (.inr (.inl p)) (bottom (U : Set P) x) hold)
  have hc := ((bottom (U : Set P)).continuous.tendsto x).eventually
    (bottom_corrected_eventually_uniform U F.bottom p.val
    (A.qB p).ε (A.qB p).r (A.qB p).δ (A.qB p).R₀ (A.qB p).R₁
    (bottom (U : Set P) x) hcore)
  have heq : (fun z : P => jointFunction A (bottom (U : Set P) z, s)) =ᶠ[𝓝 x]
      (fun z => profile z + (f₀ p.val.val - (A.qB p).ε * (1 - 2 * s))) := by
    filter_upwards [hj, hc] with z hz hcz
    rw [hz s]
    change g (bottom (U : Set P) z) + bottomCorrection U F.bottom p.val
      (A.qB p).ε (A.qB p).r (A.qB p).δ (A.qB p).R₀ (A.qB p).R₁ (bottom (U : Set P) z, s) = _
    rw [hcz s]
    dsimp [profile]
    ring
  obtain ⟨heps, _, _, _, htau⟩ := A.ratiosB p
  have hshift : (A.qB p).ε * (1 - 2 * s) = (A.b / 4) * (1 - 2 * s) := by rw [heps]
  have hval : jointFunction A (bottom (U : Set P) x, s) - c +
      (A.b / 4) * (1 - 2 * s) = profile x := by
    have hpoint : jointFunction A (bottom (U : Set P) x, s) =
        profile x + (f₀ p.val.val - (A.qB p).ε * (1 - 2 * s)) := heq.self_of_nhds
    rw [hpoint]
    linarith [p.property]
  have hstrip : |bottomEndFamily U (F.bottom.D p.val) (A.qB p).ε (A.qB p).r
      (A.qB p).δ (A.qB p).R₀ (A.qB p).R₁ s
      (bottom (U : Set P) ((F.bottom.D p.val).χ y))| ≤ 2 * (A.qB p).τ := by
    rw [hval] at hband
    simpa only [hyx, htau] using hband
  have hreg := bottom_native_boundary_regular U (F.bottom.D p.val)
    (A.qB p).ε (A.qB p).r (A.qB p).δ (A.qB p).R₀ (A.qB p).R₁ (A.qB p).τ s
    (A.qB p).ε_pos (A.qB p).δ_pos (A.qB p).δ_lt (A.qB p).R₀_R₁ (A.qB p).R₀_nonneg
    (A.qB p).big (A.qB p).transition (A.qB p).thin hs y (lt_min hyR hyS) hstrip
  have hregx : ¬ IsCriticalPointAt 𝓘(ℝ, Euclidean4) profile x := by
    simpa only [hyx] using hreg
  exact noncritical_of_eventuallyEq_add_const hregx heq

/-- On an original top kernel the TOP RESTRICTION has nonzero E4 differential
in the common moving band, on the actual top U and the unchanged joint map. -/
theorem jointFunction_top_noncritical_on_own_kernel (A : JointRoundings F c η)
    (p : TopAt (f₁ := f₁) (u := u) (v := v) c) (x : U)
    (hx : top (U : Set P) x ∈ kernel A (.inr (.inr p)))
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hband : |jointFunction A (top (U : Set P) x, s) - c +
      (A.b / 4) * (1 - 2 * s)| ≤ 2 * (A.b / 200)) :
    ¬ IsCriticalPointAt 𝓘(ℝ, Euclidean4)
      (fun z : U => jointFunction A (top (U : Set P) z, s)) x := by
  have hpos : 0 ≤ (A.qT p).R₁ := (A.qT p).R₀_nonneg.trans (A.qT p).R₀_R₁.le
  obtain ⟨y, hy, hyx⟩ := top_kernel_end_coordinates U (F.top.D p.val)
    (F.top.e p.val) (A.qT p).R₁ hpos x hx
  have hyr2 := hy.trans_lt (A.qT p).R₁_R₂
  have hyR : morseNorm 4 y < (F.top.D p.val).R :=
    hyr2.trans_le ((A.qT p).R₂_le.trans (A.sameT p).2.2.2)
  have hyS : morseNorm 4 y < (F.top.D p.val).smoothRadius := by
    rw [← (A.sameT p).2.2.1]
    exact hyr2.trans_le (A.qT p).R₂_smooth
  have hrad := (A.qT p).R₁_R₂.trans (A.boundT p).1
  have htime : (A.qT p).R₁ ^ 2 < (F.top.e p.val : ℝ) := by
    nlinarith [(A.qT p).R₁_R₂, (A.boundT p).2.1]
  have hcore := topKernel_subset_core U (F.top.D p.val) (F.top.e p.val)
    (A.qT p).R₁ hpos hrad htime hx
  have hold := kernel_subset_oldMap A (.inr (.inr p)) hx
  let profile : U → ℝ := fun z => topEndFamily U (F.top.D p.val)
    (A.qT p).ε (A.qT p).r (A.qT p).δ (A.qT p).R₀ (A.qT p).R₁ s (top (U : Set P) z)
  have hj := ((top (U : Set P)).continuous.tendsto x).eventually
    (jointFunction_eventually_selected_on_oldMap A (.inr (.inr p)) (top (U : Set P) x) hold)
  have hc := ((top (U : Set P)).continuous.tendsto x).eventually
    (top_corrected_eventually_uniform U F.top p.val
    (A.qT p).ε (A.qT p).r (A.qT p).δ (A.qT p).R₀ (A.qT p).R₁
    (top (U : Set P) x) hcore)
  have heq : (fun z : U => jointFunction A (top (U : Set P) z, s)) =ᶠ[𝓝 x]
      (fun z => profile z + (f₁ p.val.val - (A.qT p).ε * (1 - 2 * s))) := by
    filter_upwards [hj, hc] with z hz hcz
    rw [hz s]
    change g (top (U : Set P) z) + topCorrection U F.top p.val
      (A.qT p).ε (A.qT p).r (A.qT p).δ (A.qT p).R₀ (A.qT p).R₁ (top (U : Set P) z, s) = _
    rw [hcz s]
    dsimp [profile]
    ring
  obtain ⟨heps, _, _, _, htau⟩ := A.ratiosT p
  have hshift : (A.qT p).ε * (1 - 2 * s) = (A.b / 4) * (1 - 2 * s) := by rw [heps]
  have hval : jointFunction A (top (U : Set P) x, s) - c +
      (A.b / 4) * (1 - 2 * s) = profile x := by
    have hpoint : jointFunction A (top (U : Set P) x, s) =
        profile x + (f₁ p.val.val - (A.qT p).ε * (1 - 2 * s)) := heq.self_of_nhds
    rw [hpoint]
    linarith [p.property]
  have hstrip : |topEndFamily U (F.top.D p.val) (A.qT p).ε (A.qT p).r
      (A.qT p).δ (A.qT p).R₀ (A.qT p).R₁ s
      (top (U : Set P) ((F.top.D p.val).χ y))| ≤ 2 * (A.qT p).τ := by
    rw [hval] at hband
    simpa only [hyx, htau] using hband
  have hreg := top_native_boundary_regular U (F.top.D p.val)
    (A.qT p).ε (A.qT p).r (A.qT p).δ (A.qT p).R₀ (A.qT p).R₁ (A.qT p).τ s
    (A.qT p).ε_pos (A.qT p).δ_pos (A.qT p).δ_lt (A.qT p).R₀_R₁ (A.qT p).R₀_nonneg
    (A.qT p).big (A.qT p).transition (A.qT p).thin hs y (lt_min hyR hyS) hstrip
  have hregx : ¬ IsCriticalPointAt 𝓘(ℝ, Euclidean4) profile x := by
    simpa only [hyx] using hreg
  exact noncritical_of_eventuallyEq_add_const hregx heq

end Poincare4D.ActualJointBoundaryRegularity

#print axioms Poincare4D.ActualJointBoundaryRegularity.jointFunction_bottom_noncritical_on_own_kernel
#print axioms Poincare4D.ActualJointBoundaryRegularity.jointFunction_top_noncritical_on_own_kernel
