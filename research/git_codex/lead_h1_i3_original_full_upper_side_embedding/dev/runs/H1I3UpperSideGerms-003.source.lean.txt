import H1I3UpperSideNative

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3UpperSide
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}

def sideLine {G : Set (W U)} (C : NativeTipBox U s p G) (v : Euclidean4) (x : ℝ) : W U :=
  C.write (C.center + x • v,0)

theorem sideLine_coord_inner {G : Set (W U)} (C : NativeTipBox U s p G) {v : Euclidean4}
    (hv : ‖v‖ = C.radius/2) {x : ℝ} (hx : x ∈ Ioo (-2) 2) :
    (C.center+x • v,(0:ℝ)) ∈ ball C.center C.radius ×ˢ Ico 0 C.depth :=
  ⟨(tipCoord_mem_inner C hv true (abs_lt.mpr hx)).1,le_rfl,C.depth_pos⟩

theorem sideLine_coord {G : Set (W U)} (C : NativeTipBox U s p G) {v : Euclidean4}
    (hv : ‖v‖ = C.radius/2) {x : ℝ} (hx : x ∈ Ioo (-2) 2) :
    (C.center+x • v,(0:ℝ)) ∈ closedBall C.center C.radius ×ˢ Icc 0 C.depth :=
  ⟨ball_subset_closedBall (sideLine_coord_inner C hv hx).1,le_rfl,C.depth_pos.le⟩

theorem sideLine_mem {G : Set (W U)} (C : NativeTipBox U s p G) {v : Euclidean4}
    (hv : ‖v‖ = C.radius/2) {x : ℝ} (hx : x ∈ Ioo (-2) 2) :
    sideLine C v x ∈ sideSet U s ∩ G := by
  have h := C.read_write _ (sideLine_coord C hv hx)
  refine ⟨(sideDepth_zero_iff s _).mp ((C.read_depth _).symm.trans (congrArg Prod.snd h)),?_⟩
  exact C.map_write (sideLine_coord C hv hx)

theorem sideLine_smooth {G : Set (W U)} (C : NativeTipBox U s p G) {v : Euclidean4}
    (hv : ‖v‖ = C.radius/2) :
    ContMDiffOn 𝓘(ℝ) nativeModel ∞ (sideLine C v) (Ioo (-2) 2) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => C.center+t • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hs : ContMDiff 𝓘(ℝ) (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ)) ∞
      (fun t : ℝ => (C.center+t • v,(0:ℝ))) := h.contMDiff.prodMk contMDiff_const
  exact C.smooth_write.comp hs.contMDiffOn (fun _ hx => sideLine_coord C hv hx)

theorem sideLine_regular {G : Set (W U)} (C : NativeTipBox U s p G) {v : Euclidean4}
    (hv : ‖v‖ = C.radius/2) {x : ℝ} (hx : x ∈ Ioo (-2) 2) :
    mfderiv 𝓘(ℝ) nativeModel (sideLine C v) x 1 ≠ 0 := by
  let g := sideLine C v
  let f : W U → Euclidean4 := fun w => (C.read w).1
  have hsm := (sideLine_smooth C hv).contMDiffAt (isOpen_Ioo.mem_nhds hx)
  have hf : ContMDiffAt nativeModel 𝓘(ℝ,Euclidean4) ∞ f (g x) :=
    C.smooth_base.contMDiffAt (C.open_region.mem_nhds (C.map_inner (sideLine_coord_inner C hv hx)))
  have he : (f ∘ g) =ᶠ[𝓝 x] (fun a : ℝ => C.center+a • v) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with a ha
    exact congrArg Prod.fst (C.read_write _ (sideLine_coord C hv ha))
  have hAff : HasFDerivAt (fun a : ℝ => C.center+a • v)
      (ContinuousLinearMap.toSpanSingleton ℝ v) x :=
    (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt.const_add C.center
  have hDer := hAff.congr_of_eventuallyEq he
  have hc := mfderiv_comp x (hf.mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp))
  have hm : mfderiv 𝓘(ℝ) 𝓘(ℝ,Euclidean4) (f ∘ g) x = ContinuousLinearMap.toSpanSingleton ℝ v :=
    hDer.hasMFDerivAt.mfderiv
  rw [hm] at hc
  intro hz
  have h := congrArg (fun A : ℝ →L[ℝ] Euclidean4 => A 1) hc
  change (1:ℝ) • v = mfderiv nativeModel 𝓘(ℝ,Euclidean4) f (g x)
    (mfderiv 𝓘(ℝ) nativeModel g x 1) at h
  rw [one_smul,hz,map_zero] at h
  have hzv : v = (0:Euclidean4) := h
  rw [hzv,norm_zero] at hv
  linarith [C.radius_pos]

theorem sideLine_inj {G : Set (W U)} (C : NativeTipBox U s p G) {v : Euclidean4}
    (hv : ‖v‖ = C.radius/2) : InjOn (sideLine C v) (Ioo (-2) 2) := by
  intro x hx y hy e
  have h := congrArg Prod.fst ((C.read_write _ (sideLine_coord C hv hx)).symm.trans
    ((congrArg C.read e).trans (C.read_write _ (sideLine_coord C hv hy))))
  change C.center+x • v = C.center+y • v at h
  have hv' : v ≠ 0 := by intro hz; rw [hz,norm_zero] at hv; linarith [C.radius_pos]
  exact (smul_left_injective ℝ hv') (add_left_cancel h)

theorem tipGerm_eq_sideLine {G : Set (W U)} (C : NativeTipBox U s p G) (v : Euclidean4)
    (first : Bool) (x : ℝ) (hx : tipSigned first x ≤ 0) :
    tipGerm C v first x = sideLine C v x := by
  simp only [tipGerm,tipCoord,sideLine,Real.smoothTransition.zero_of_nonpos hx,mul_zero]

variable {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q} (T : PreparedTipPair R m b N s L A)

def upperLeft (t : ℝ) : W U := sideLine T.leftBox T.leftTangent (-(t/(2*T.ε)))
def upperRight (t : ℝ) : W U := sideLine T.rightBox T.rightTangent ((1-t)/(2*T.ε))

theorem upperLeft_eq (t : I) (ht : (t:ℝ) ≤ T.ε) : T.upper t = upperLeft T t := by
  rw [T.left_upper t ht]
  change tipGerm T.leftBox T.leftTangent true (-(t.val/(2*T.ε))) = _
  have ht₀ : 0 ≤ (t:ℝ) := t.property.1
  exact tipGerm_eq_sideLine _ _ _ _ (neg_nonpos.mpr (div_nonneg ht₀ (mul_nonneg (by norm_num) T.ε_pos.le)))

theorem upperRight_eq (t : I) (ht : 1-T.ε ≤ (t:ℝ)) : T.upper t = upperRight T t := by
  have htime : (unitInterval.symm t : ℝ) ≤ T.ε := by rw [reverse_time_depth]; linarith
  have h := T.right_upper (unitInterval.symm t) htime
  simp only [Path.symm_apply,Function.comp_apply,unitInterval.symm_symm,
    insertedTipTime,tipSigned,ite_true,ite_false,Bool.false_eq_true,neg_neg,reverse_time_depth] at h
  rw [h]
  exact tipGerm_eq_sideLine _ _ _ _
    (neg_nonpos.mpr (div_nonneg (sub_nonneg.mpr t.property.2) (mul_nonneg (by norm_num) T.ε_pos.le)))

def upperExt (t : ℝ) : W U :=
  if t < 0 then upperLeft T t else if 1 < t then upperRight T t else T.upper.extend t

theorem upperExt_sample (t : I) : upperExt T t = T.upper t := by
  rw [upperExt,ite_eq_right (not_lt_of_ge t.property.1),ite_eq_right (not_lt_of_ge t.property.2),
    Path.extend_apply T.upper t.property]

def leftRealWindow : Set ℝ := Ioo (-T.ε/4) (7*T.ε/8)
def rightRealWindow : Set ℝ := Ioo (1-7*T.ε/8) (1+T.ε/4)

theorem upperExt_left {t : ℝ} (ht : t ∈ leftRealWindow T) :
    upperExt T t = upperLeft T t := by
  by_cases h₀ : t < 0
  · simp [upperExt,h₀]
  have h₁ : t ≤ 1 := by linarith [ht.2,T.ε_small]
  let u : I := ⟨t,⟨le_of_not_gt h₀,h₁⟩⟩
  exact (upperExt_sample T u).trans (upperLeft_eq T u (by linarith [ht.2,T.ε_pos]))

theorem upperExt_right {t : ℝ} (ht : t ∈ rightRealWindow T) :
    upperExt T t = upperRight T t := by
  have h₀ : 0 ≤ t := by linarith [ht.1,T.ε_small]
  by_cases h₁ : 1 < t
  · simp [upperExt,not_lt_of_ge h₀,h₁]
  let u : I := ⟨t,⟨h₀,le_of_not_gt h₁⟩⟩
  exact (upperExt_sample T u).trans (upperRight_eq T u (by linarith [ht.1,T.ε_pos]))

theorem leftArgument_mem {t : ℝ} (ht : t ∈ leftRealWindow T) :
    -(t/(2*T.ε)) ∈ Ioo (-2) 2 := by
  have he : 0 < 2*T.ε := mul_pos (by norm_num) T.ε_pos
  have h₀ := (lt_div_iff₀ he).mpr (show -2*(2*T.ε) < t by linarith [ht.1,T.ε_pos])
  have h₁ := (div_lt_iff₀ he).mpr (show t < 2*(2*T.ε) by linarith [ht.2,T.ε_pos])
  exact ⟨by linarith,by linarith⟩

theorem rightArgument_mem {t : ℝ} (ht : t ∈ rightRealWindow T) :
    (1-t)/(2*T.ε) ∈ Ioo (-2) 2 := by
  have he : 0 < 2*T.ε := mul_pos (by norm_num) T.ε_pos
  exact ⟨(lt_div_iff₀ he).mpr (by linarith [ht.2,T.ε_pos]),
    (div_lt_iff₀ he).mpr (by linarith [ht.1,T.ε_pos])⟩

theorem upperExt_left_germ {t : ℝ} (ht : t ∈ leftRealWindow T) :
    ContMDiffAt 𝓘(ℝ) nativeModel ∞ (upperExt T) t ∧
      mfderiv 𝓘(ℝ) nativeModel (upperExt T) t 1 ≠ 0 := by
  let d := -(1/(2*T.ε))
  have hd : d ≠ 0 := neg_ne_zero.mpr (one_div_pos.mpr (mul_pos (by norm_num) T.ε_pos)).ne'
  have hEq (y : ℝ) : -(y/(2*T.ε)) = 0+d*y := by dsimp [d]; ring
  have hx : 0+d*t ∈ Ioo (-2) 2 := hEq t ▸ leftArgument_mem T ht
  refine regular_affine_germ hd
    ((sideLine_smooth T.leftBox T.left_norm).contMDiffAt (isOpen_Ioo.mem_nhds hx))
    (sideLine_regular T.leftBox T.left_norm hx) ?_
  filter_upwards [(isOpen_Ioo : IsOpen (leftRealWindow T)).mem_nhds ht] with y hy
  rw [upperExt_left T hy,upperLeft,hEq]

theorem upperExt_right_germ {t : ℝ} (ht : t ∈ rightRealWindow T) :
    ContMDiffAt 𝓘(ℝ) nativeModel ∞ (upperExt T) t ∧
      mfderiv 𝓘(ℝ) nativeModel (upperExt T) t 1 ≠ 0 := by
  let c := 1/(2*T.ε)
  have hd : -c ≠ 0 := neg_ne_zero.mpr (one_div_pos.mpr (mul_pos (by norm_num) T.ε_pos)).ne'
  have hEq (y : ℝ) : (1-y)/(2*T.ε) = c+(-c)*y := by dsimp [c]; ring
  have hx : c+(-c)*t ∈ Ioo (-2) 2 := hEq t ▸ rightArgument_mem T ht
  refine regular_affine_germ hd
    ((sideLine_smooth T.rightBox T.right_norm).contMDiffAt (isOpen_Ioo.mem_nhds hx))
    (sideLine_regular T.rightBox T.right_norm hx) ?_
  filter_upwards [(isOpen_Ioo : IsOpen (rightRealWindow T)).mem_nhds ht] with y hy
  rw [upperExt_right T hy,upperRight,hEq]

end Poincare4D.H1.Handle.I3UpperSide
