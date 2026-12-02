import B2SOriginalAscentKernel
import B2SReferenceTransverseAscent
import B2SOriginalMixedActualSpan

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap UpperTransverse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
  {X : OneCrossing C} {B : OriginalCommonRegularTube X} {A : OriginalCommonBlendCutoffs B}

namespace OriginalCommonCalibratedPatch

variable (R : OriginalCommonCalibratedPatch A)

abbrev ascentCenter (B : OriginalCommonRegularTube X) (s : ℝ) : W U :=
  commonRegularMove C B.cp s (X.gamma B.lower.sectionData.τ)

theorem ascentCenter_mem {s : ℝ} (hs : s ∈ Icc A.lo A.hi) :
    ascentCenter B s ∈ R.room :=
  R.shorter_center_in_room (mem_image_of_mem _ hs)

omit [T2Space P] in
theorem ascentCenter_height {s : ℝ} (hs : s ∈ Icc A.lo A.hi) :
    S.f (ascentCenter B s) = s := by
  exact B.move_height _ ⟨B.orbit_in_V,B.lower.sectionData.section_height⟩ _
    ⟨(A.order.1.trans A.order.2.1).le.trans hs.1,
      hs.2.trans (A.order.2.2.2.1.trans A.order.2.2.2.2).le⟩

/-- At a point of the common room this is the actual reflected mixed
velocity on the old level, with ascent of both calibrated potentials. -/
def OldLevelAscent (B : OriginalCommonRegularTube X) (x : W U) (η μ : ℝ) : Prop :=
  ∃ v ∈ oldHeightKernel S x,
    mixedDifferential B x v = (lowerMixedRead B x, -upperMixedRead B x) ∧
    (0 : ℝ) < (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ) (B.pBranch η μ) x v) ∧
    (0 : ℝ) < (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ) (B.qBranch η μ) x v)

def CommonOldLevelAscent (R : OriginalCommonCalibratedPatch A) : Prop :=
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∃ r μ₀ : ℝ, 0 < r ∧ 0 < μ₀ ∧
    ∀ μ ∈ Ioc 0 μ₀, ∀ x ∈ R.room, S.f x ∈ Icc A.lo A.hi →
      ‖B.pRead x - B.pRead (ascentCenter B (S.f x))‖ ≤ r →
      x ∉ range X.gamma → OldLevelAscent B x η μ

set_option backward.isDefEq.respectTransparency false in
/-- The reflected ascent proof carried through the actual extended lower
chart. Joint injectivity is only used on the compact center segment. -/
theorem common_oldLevel_ascent_of_mixed_injective
    (hjoint : ∀ s ∈ Icc A.lo A.hi,
      InjOn (mixedDifferential B (ascentCenter B s)) (oldHeightKernel S (ascentCenter B s))) :
    CommonOldLevelAscent R := by
  let e := B.lower.chart
  let L := Fin 5 → ℝ
  let W₀ : Set L := e.target ∩ e.symm ⁻¹' R.room
  have hWo : IsOpen W₀ := e.continuousOn_symm.isOpen_inter_preimage e.open_target R.open_room
  have hrSrc {x : W U} (hx : x ∈ R.room) : x ∈ e.source := B.lower.chart_source.symm ▸ hx.1.1.1
  have heW {x : W U} (hx : x ∈ R.room) : e x ∈ W₀ :=
    ⟨e.map_source (hrSrc hx), by change e.symm (e x) ∈ R.room; rwa [e.left_inv (hrSrc hx)]⟩
  let N : L → ℝ := S.f ∘ e.symm
  let a : L → LowerMixed C := lowerMixedRead B ∘ e.symm
  let b : L → UpperMixed C := upperMixedRead B ∘ e.symm
  let g : L → EuclideanSpace ℝ (Fin (5 - (lowerChart C).k)) := B.pPerpRead ∘ e.symm
  let h : L → EuclideanSpace ℝ (Fin (upperNativeChart C).k) := B.qPerpRead ∘ e.symm
  let u : L → ℝ := B.pAxial ∘ e.symm
  let v : L → ℝ := B.qCalibrated ∘ e.symm
  let σ : ℝ → L := e ∘ ascentCenter B
  have hσW : ∀ s ∈ Icc A.lo A.hi, σ s ∈ W₀ := fun _ hs => heW (R.ascentCenter_mem hs)
  have hσc : ContinuousOn σ (Icc A.lo A.hi) := by
    have hc : Continuous (ascentCenter B) := (originalFlow_joint_continuous C).comp
      ((continuous_const.sub continuous_id).prodMk continuous_const)
    exact e.continuousOn.comp hc.continuousOn (fun _ hs => hrSrc (R.ascentCenter_mem hs))
  have hInv : ContMDiffOn 𝓘(ℝ,L) fiveModel ∞ e.symm W₀ :=
    B.lower.inverse_smooth.mono inter_subset_left
  have hSm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : W U → E}
      (hr : ContMDiffOn fiveModel 𝓘(ℝ,E) ∞ r R.room) :
      ContDiffOn ℝ 2 (r ∘ e.symm) W₀ :=
    (hr.comp hInv (fun _ hy => hy.2)).contDiffOn.of_le (by decide)
  have hN₀ : ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ S.f R.room :=
    (original_height_smooth_five S).contMDiffOn
  have hA₀ := B.transverse_reads_smooth.1.mono (show R.room ⊆ B.domain from inter_subset_left)
  have hB₀ := B.transverse_reads_smooth.2.1.mono (show R.room ⊆ B.domain from inter_subset_left)
  have hG₀ := B.transverse_reads_smooth.2.2.1.mono (show R.room ⊆ B.domain from inter_subset_left)
  have hH₀ := B.transverse_reads_smooth.2.2.2.mono (show R.room ⊆ B.domain from inter_subset_left)
  let lift (y : L) (w : L) : TangentSpace fiveModel (e.symm y) :=
    mfderiv 𝓘(ℝ,L) fiveModel e.symm y w
  have transfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : W U → E}
      (hr : ContMDiffOn fiveModel 𝓘(ℝ,E) ∞ r R.room)
      {y : L} (hy : y ∈ W₀) (w : L) :
      fderiv ℝ (r ∘ e.symm) y w = mfderiv fiveModel 𝓘(ℝ,E) r (e.symm y) (lift y w) := by
    have hi := (hInv.contMDiffAt (hWo.mem_nhds hy)).mdifferentiableAt (by simp)
    have hf := (hr.contMDiffAt (R.open_room.mem_nhds hy.2)).mdifferentiableAt (by simp)
    have hc := (hf.hasMFDerivAt.comp y hi.hasMFDerivAt).mfderiv
    rw [mfderiv_eq_fderiv] at hc
    exact DFunLike.congr_fun hc w
  have lift_zero {y : L} (hy : y ∈ W₀) {w : L} (hw : lift y w = 0) : w = 0 := by
    have hi := (hInv.contMDiffAt (hWo.mem_nhds hy)).mdifferentiableAt (by simp)
    have hf := (B.lower.smooth.contMDiffAt (e.open_source.mem_nhds (e.map_target hy.1))).mdifferentiableAt
      (by simp)
    have hEq : e ∘ e.symm =ᶠ[𝓝 y] id :=
      Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hy.1) (fun _ hz => e.right_inv hz)
    have hc := ((hf.hasMFDerivAt.comp y hi.hasMFDerivAt).congr_of_eventuallyEq_abuse hEq.symm).mfderiv
    rw [mfderiv_id] at hc
    have h' : w = mfderiv fiveModel 𝓘(ℝ,L) e (e.symm y) (lift y w) := DFunLike.congr_fun hc w
    rwa [hw,map_zero] at h'
  have hcInv {s : ℝ} (hs : s ∈ Icc A.lo A.hi) : e.symm (σ s) = ascentCenter B s :=
    e.left_inv (hrSrc (R.ascentCenter_mem hs))
  have hσzero : ∀ s ∈ Icc A.lo A.hi,
      N (σ s) = s ∧ a (σ s) = 0 ∧ b (σ s) = 0 ∧ g (σ s) = 0 ∧ h (σ s) = 0 := by
    intro s hs
    have hx := R.ascentCenter_mem hs
    have hγ := B.center_mem_orbit s
    have hp := B.p_zero_on_crossing hx.1 hγ
    have hq := B.q_zero_on_crossing hx.1 hγ
    exact ⟨by simpa only [N, Function.comp_apply, hcInv hs] using (ascentCenter_height (B := B) hs),
      by change lowerMixedRead B (e.symm (σ s)) = 0; rw [hcInv hs]; exact hp.1,
      by change upperMixedRead B (e.symm (σ s)) = 0; rw [hcInv hs]; exact hq.2,
      by change B.pPerpRead (e.symm (σ s)) = 0; rw [hcInv hs]; exact hp.2,
      by change B.qPerpRead (e.symm (σ s)) = 0; rw [hcInv hs]; exact hq.1⟩
  have hΦ : ∀ s ∈ Icc A.lo A.hi, ∀ w : L, fderiv ℝ N (σ s) w = 0 →
      fderiv ℝ a (σ s) w = 0 → fderiv ℝ b (σ s) w = 0 → w = 0 := by
    intro s hs w hn ha hb
    let x := e.symm (σ s)
    let z := lift (σ s) w
    have hz : z ∈ oldHeightKernel S x := (transfer hN₀ (hσW s hs) w).symm.trans hn
    have ha' : (mixedDifferential B x z).1 = 0 := (transfer hA₀ (hσW s hs) w).symm.trans ha
    have hb' : (mixedDifferential B x z).2 = 0 := (transfer hB₀ (hσW s hs) w).symm.trans hb
    have hj : InjOn (mixedDifferential B x) (oldHeightKernel S x) := by
      change InjOn (mixedDifferential B (e.symm (σ s))) (oldHeightKernel S (e.symm (σ s)))
      rw [hcInv hs]
      exact hjoint s hs
    exact lift_zero (hσW s hs) (hj hz (Submodule.zero_mem _) ((Prod.ext ha' hb').trans (map_zero _).symm))
  have hk (s : ℝ) (hs : s ∈ Icc A.lo A.hi) (w : L) (hn : fderiv ℝ N (σ s) w = 0) :=
    R.native_orbit_kernel (hσW s hs).2
      (show e.symm (σ s) ∈ range X.gamma by rw [hcInv hs]; exact B.center_mem_orbit s) (lift (σ s) w)
      (show lift (σ s) w ∈ oldHeightKernel S (e.symm (σ s)) from (transfer hN₀ (hσW s hs) w).symm.trans hn)
  have hgi : ∀ s ∈ Icc A.lo A.hi, ∀ w : L, fderiv ℝ N (σ s) w = 0 →
      fderiv ℝ a (σ s) w = 0 → fderiv ℝ g (σ s) w = 0 → w = 0 := by
    intro s hs w hn ha hg
    exact lift_zero (hσW s hs) ((hk s hs w hn).2.2.1
      ((transfer hA₀ (hσW s hs) w).symm.trans ha) ((transfer hG₀ (hσW s hs) w).symm.trans hg))
  have hhi : ∀ s ∈ Icc A.lo A.hi, ∀ w : L, fderiv ℝ N (σ s) w = 0 →
      fderiv ℝ b (σ s) w = 0 → fderiv ℝ h (σ s) w = 0 → w = 0 := by
    intro s hs w hn hb hh
    exact lift_zero (hσW s hs) ((hk s hs w hn).2.2.2
      ((transfer hB₀ (hσW s hs) w).symm.trans hb) ((transfer hH₀ (hσW s hs) w).symm.trans hh))
  have hAx : ∀ s ∈ Icc A.lo A.hi, ∀ w : L, fderiv ℝ N (σ s) w = 0 →
      fderiv ℝ u (σ s) w = 0 ∧ fderiv ℝ v (σ s) w = 0 := by
    intro s hs w hn
    exact ⟨(transfer R.ascent_axial_smooth.1 (hσW s hs) w).trans (hk s hs w hn).1,
      (transfer R.ascent_axial_smooth.2 (hσW s hs) w).trans (hk s hs w hn).2.1⟩
  have hdim : Module.finrank ℝ L = 1 + Module.finrank ℝ (LowerMixed C) + Module.finrank ℝ (UpperMixed C) := by
    have hd := OriginalCommonRegularTube.mixed_target_finrank C
    rw [Module.finrank_prod] at hd
    change Module.finrank ℝ (Fin 5 → ℝ) = _
    simp only [Module.finrank_fin_fun]
    omega
  obtain ⟨η₀,hη₀,hasc⟩ := CrossField.exists_reflection_ascent hWo hσc hσW hdim
    (hSm hN₀) (hSm hA₀) (hSm hB₀) (hSm hG₀) (hSm hH₀) (hSm R.ascent_axial_smooth.1)
    (hSm R.ascent_axial_smooth.2) hσzero hΦ hgi hhi hAx
  obtain ⟨r',M,hr',_,hTb⟩ := CrossField.exists_transverse_bound hWo hσc hσW
    (hSm hN₀) (hSm hA₀) (hSm hB₀) (fun s hs => ⟨(hσzero s hs).1,(hσzero s hs).2.1,(hσzero s hs).2.2.1⟩) hΦ
  refine ⟨η₀,hη₀,?_⟩
  intro η hη
  obtain ⟨r,μ₀,hr,hμ₀,hasc'⟩ := hasc η hη
  refine ⟨min r r',μ₀,lt_min hr hr',hμ₀,?_⟩
  intro μ hμ x hx hs hxnear hxoff
  let y := e x
  have hy := heW hx
  have hyInv : e.symm y = x := e.left_inv (hrSrc hx)
  have hs' : N y ∈ Icc A.lo A.hi := by change S.f (e.symm y) ∈ _; rwa [hyInv]
  have hdnear : ‖y - σ (N y)‖ ≤ min r r' := by
    have hb₁ := (B.reads_eq_charts hx.1).1
    have hb₂ := (B.reads_eq_charts (R.ascentCenter_mem hs).1).1
    change ‖e x - e (ascentCenter B (S.f (e.symm y)))‖ ≤ _
    rwa [hyInv,← hb₁,← hb₂]
  have hmixed : a y ≠ 0 ∨ b y ≠ 0 := by
    by_contra! hab
    obtain ⟨_,hd⟩ := hTb y hs' (hdnear.trans (min_le_right _ _))
    change ‖y - σ (N y)‖ ≤ M * (‖a y‖ + ‖b y‖) at hd
    simp only [hab.1,hab.2,norm_zero,add_zero,mul_zero] at hd
    have hyEq : y = σ (N y) := sub_eq_zero.mp (norm_le_zero_iff.mp hd)
    have hcent : x = ascentCenter B (S.f x) := by
      have hc := congrArg e.symm hyEq
      change e.symm y = e.symm (σ (N y)) at hc
      rw [hcInv hs',hyInv] at hc
      simpa only [N,Function.comp_apply,hyInv] using hc
    exact hxoff (by rw [hcent]; exact B.center_mem_orbit (S.f x))
  obtain ⟨w,hw,ha,hb,hp,hq⟩ := hasc' μ hμ y hs' (hdnear.trans (min_le_left _ _)) hmixed
  have hPsm : ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ (B.pBranch η μ) R.room := by
    have hg := (contDiff_norm_sq ℝ).contMDiff.comp_contMDiffOn hG₀
    have ha := (contDiff_norm_sq ℝ).contMDiff.comp_contMDiffOn hA₀
    exact (ha.sub (contMDiffOn_const.mul hg)).add (contMDiffOn_const.mul R.ascent_axial_smooth.1)
  have hQsm : ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ (B.qBranch η μ) R.room :=
    (qProfilePotential_smooth B.upper η μ).mono (fun _ hz => (R.admitted hz).2.2.1)
  have hp' : (0 : ℝ) < (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ) (B.pBranch η μ) (e.symm y) (lift y w)) :=
    (transfer hPsm hy w) ▸ hp
  have hq' : (0 : ℝ) < (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ) (B.qBranch η μ) (e.symm y) (lift y w)) :=
    (transfer hQsm hy w) ▸ hq
  have hheight : lift y w ∈ oldHeightKernel S (e.symm y) := (transfer hN₀ hy w).symm.trans hw
  have hblocks : mixedDifferential B (e.symm y) (lift y w) =
      (lowerMixedRead B (e.symm y), -upperMixedRead B (e.symm y)) :=
    Prod.ext ((transfer hA₀ hy w).symm.trans ha) ((transfer hB₀ hy w).symm.trans hb)
  have hres : OldLevelAscent B (e.symm y) η μ := ⟨lift y w,hheight,hblocks,hp',hq'⟩
  rwa [hyInv] at hres

/-- Consumer of the exact original transported kernel-span statement. -/
theorem common_oldLevel_ascent_of_transported_kernel_span
    (hspan : ∀ s ∈ Icc A.lo A.hi, ∀ w ∈ oldHeightKernel S (ascentCenter B s),
      ∃ l ∈ oldHeightKernel S (ascentCenter B s), ∃ r ∈ oldHeightKernel S (ascentCenter B s),
        (transportedMixedDifferential B (ascentCenter B s) l).1 = 0 ∧
        (transportedMixedDifferential B (ascentCenter B s) r).2 = 0 ∧ l + r = w) :
    CommonOldLevelAscent R :=
  R.common_oldLevel_ascent_of_mixed_injective (fun s hs =>
    B.mixed_injective_of_transported_kernel_span (R.ascentCenter_mem hs).1 (B.center_mem_orbit s) (hspan s hs))

/-- The original crossing supplies the mixed transversality on the same
center and old-height kernel via the accepted native plaque proof. -/
theorem common_oldLevel_ascent : CommonOldLevelAscent R :=
  R.common_oldLevel_ascent_of_mixed_injective (fun s hs =>
    B.actual_mixed_injective_on_heightKernel (R.ascentCenter_mem hs).1 (B.center_mem_orbit s))

end OriginalCommonCalibratedPatch
end Poincare4D.B2S
