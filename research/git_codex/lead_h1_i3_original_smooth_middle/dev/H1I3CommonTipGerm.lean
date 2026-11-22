import H1I3NativeTipBox
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3SmoothMiddle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Positive signed time is the lower half at the first tip. -/
def tipSigned (first : Bool) (t : ℝ) : ℝ := if first then t else -t

@[simp] theorem tipSigned_zero (first : Bool) : tipSigned first 0 = 0 := by
  cases first <;> simp [tipSigned]

@[simp] theorem tipSigned_neg (first : Bool) (t : ℝ) :
    tipSigned first (-t) = -tipSigned first t := by
  cases first <;> simp [tipSigned]

@[simp] theorem tipSigned_twice (first : Bool) (t : ℝ) :
    tipSigned first (tipSigned first t) = t := by
  cases first <;> simp [tipSigned]

@[simp] theorem abs_tipSigned (first : Bool) (t : ℝ) : |tipSigned first t| = |t| := by
  cases first <;> simp [tipSigned]

theorem tipSigned_smooth (first : Bool) : ContDiff ℝ ∞ (tipSigned first) := by
  cases first
  · exact contDiff_id.neg
  · exact contDiff_id

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
variable {s : Side} {p : W U} {G : Set (W U)}

/-- Both reads are restrictions of this one signed auxiliary germ. -/
def tipCoord (C : NativeTipBox U s p G) (v : Euclidean4) (first : Bool) (t : ℝ) :
    Euclidean4 × ℝ :=
  (C.center + t • v,(C.depth/2)*Real.smoothTransition (tipSigned first t))

def tipGerm (C : NativeTipBox U s p G) (v : Euclidean4) (first : Bool) (t : ℝ) : W U :=
  C.write (tipCoord C v first t)

theorem exists_tip_tangent (C : NativeTipBox U s p G) :
    ∃ v : Euclidean4, ‖v‖ = C.radius/2 := by
  obtain ⟨u,hu⟩ := exists_ne (0:Euclidean4)
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  refine ⟨(C.radius/2/‖u‖) • u,?_⟩
  rw [norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (half_pos C.radius_pos).le hpos.le),div_mul_cancel₀ _ hpos.ne']

theorem tipCoord_mem_inner (C : NativeTipBox U s p G) {v : Euclidean4} (hv : ‖v‖ = C.radius/2)
    (first : Bool) {t : ℝ} (ht : |t| < 2) :
    tipCoord C v first t ∈ ball C.center C.radius ×ˢ Ico 0 C.depth := by
  refine ⟨?_,?_⟩
  · rw [mem_ball,dist_eq_norm]
    change ‖C.center+t • v-C.center‖ < C.radius
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,hv]
    have h := mul_lt_mul_of_pos_right ht (half_pos C.radius_pos)
    linarith
  · change 0 ≤ (C.depth/2)*Real.smoothTransition (tipSigned first t) ∧
      (C.depth/2)*Real.smoothTransition (tipSigned first t) < C.depth
    constructor
    · exact mul_nonneg (half_pos C.depth_pos).le (Real.smoothTransition.nonneg _)
    · exact (mul_le_of_le_one_right (half_pos C.depth_pos).le
        (Real.smoothTransition.le_one _)).trans_lt (half_lt_self C.depth_pos)

theorem tipCoord_mem (C : NativeTipBox U s p G) {v : Euclidean4} (hv : ‖v‖ = C.radius/2)
    (first : Bool) {t : ℝ} (ht : |t| < 2) :
    tipCoord C v first t ∈ closedBall C.center C.radius ×ˢ Icc 0 C.depth := by
  have h := tipCoord_mem_inner C hv first ht
  exact ⟨ball_subset_closedBall h.1,h.2.1,h.2.2.le⟩

@[simp] theorem tipGerm_zero (C : NativeTipBox U s p G) (v : Euclidean4) (first : Bool) :
    tipGerm C v first 0 = p := by
  have h : tipCoord C v first 0 = (C.center,0) := by simp [tipCoord]
  exact (congrArg C.write h).trans C.write_tip

theorem tipGerm_smooth (C : NativeTipBox U s p G) {v : Euclidean4} (hv : ‖v‖ = C.radius/2)
    (first : Bool) : ContMDiffOn 𝓘(ℝ) nativeModel ∞ (tipGerm C v first) (Ioo (-2) 2) := by
  have hb : ContDiff ℝ ∞ (fun t : ℝ => C.center + t • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hd : ContDiff ℝ ∞
      (fun t => (C.depth/2)*Real.smoothTransition (tipSigned first t)) :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp (tipSigned_smooth first))
  exact C.smooth_write.comp (hb.contMDiff.prodMk hd.contMDiff).contMDiffOn
    (fun t ht => tipCoord_mem C hv first (abs_lt.mpr ht))

theorem tipGerm_depth (C : NativeTipBox U s p G) {v : Euclidean4} (hv : ‖v‖ = C.radius/2)
    (first : Bool) {t : ℝ} (ht : |t| < 2) :
    sideDepth U s (tipGerm C v first t) =
      (C.depth/2)*Real.smoothTransition (tipSigned first t) := by
  exact ((C.read_depth _).symm.trans
    (congrArg Prod.snd (C.read_write _ (tipCoord_mem C hv first ht))))

theorem tipGerm_regular (C : NativeTipBox U s p G) {v : Euclidean4} (hv : ‖v‖ = C.radius/2)
    (first : Bool) {t : ℝ} (ht : t ∈ Ioo (-2) 2) :
    mfderiv 𝓘(ℝ) nativeModel (tipGerm C v first) t 1 ≠ 0 := by
  let g := tipGerm C v first
  let f : W U → Euclidean4 := fun w => (C.read w).1
  have hs : ContMDiffAt 𝓘(ℝ) nativeModel ∞ g t :=
    (tipGerm_smooth C hv first).contMDiffAt (isOpen_Ioo.mem_nhds ht)
  have htR : g t ∈ C.region := C.map_inner (tipCoord_mem_inner C hv first (abs_lt.mpr ht))
  have hf : ContMDiffAt nativeModel 𝓘(ℝ,Euclidean4) ∞ f (g t) :=
    C.smooth_base.contMDiffAt (C.open_region.mem_nhds htR)
  have hEq : (f ∘ g) =ᶠ[𝓝 t] (fun a : ℝ => C.center+a • v) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with a ha
    exact congrArg Prod.fst (C.read_write _ (tipCoord_mem C hv first (abs_lt.mpr ha)))
  have hAff : HasFDerivAt (fun a : ℝ => C.center+a • v)
      (ContinuousLinearMap.toSpanSingleton ℝ v) t :=
    (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt.const_add C.center
  have hDer := hAff.congr_of_eventuallyEq hEq
  have hchain := mfderiv_comp t (hf.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  have hMF : mfderiv 𝓘(ℝ) 𝓘(ℝ,Euclidean4) (f ∘ g) t =
      ContinuousLinearMap.toSpanSingleton ℝ v := hDer.hasMFDerivAt.mfderiv
  rw [hMF] at hchain
  intro hn
  have h := congrArg (fun A : ℝ →L[ℝ] Euclidean4 => A 1) hchain
  change (1:ℝ) • v = mfderiv nativeModel 𝓘(ℝ,Euclidean4) f (g t)
    (mfderiv 𝓘(ℝ) nativeModel g t 1) at h
  have hvne : v ≠ 0 := by
    intro hz
    rw [hz,norm_zero] at hv
    linarith [C.radius_pos]
  change mfderiv 𝓘(ℝ) nativeModel g t 1 = 0 at hn
  rw [hn,map_zero] at h
  change (1:ℝ) • v = (0:Euclidean4) at h
  rw [one_smul] at h
  exact hvne h

theorem tipGerm_injective (C : NativeTipBox U s p G) {v : Euclidean4} (hv : ‖v‖ = C.radius/2)
    (first : Bool) : InjOn (tipGerm C v first) (Ioo (-2) 2) := by
  intro a ha b hb e
  have ea := C.read_write _ (tipCoord_mem C hv first (abs_lt.mpr ha))
  have eb := C.read_write _ (tipCoord_mem C hv first (abs_lt.mpr hb))
  have he := congrArg Prod.fst (ea.symm.trans ((congrArg C.read e).trans eb))
  change C.center + a • v = C.center + b • v at he
  have hn : v ≠ 0 := by
    intro hz
    rw [hz,norm_zero] at hv
    linarith [C.radius_pos]
  exact smul_left_injective ℝ hn (add_left_cancel he)

end Poincare4D.H1.Handle.I3SmoothMiddle
