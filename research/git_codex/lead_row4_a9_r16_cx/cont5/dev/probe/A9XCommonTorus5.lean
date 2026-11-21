import A9XTorusImmersion3
import A9XNativeCompatible3
import A9XNegativeBoundary4

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option linter.style.haveILetI false
open Set Topology
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

theorem normalize_to_compatible_smooth {Q : LevelTree} (S : SmoothStage Q 2)
    (C : OrientedCharts FourSpace (Handle Q)) (hc : RootChartsCompatible S C)
    (a : PortIndex Q 1) (x : strictStrip) (hx : strictNative a x ∈ C.regular) :
    ContDiffAt ℝ ∞ (C.chart (strictNative a x) ∘ strictNativeChart a) x.val := by
  letI := S.charts
  letI := S.manifold
  let y := strictStageRead a x
  let c := fun w : Stage Q 2 => C.chart y.val w.val
  let f := nativeStageCoord a
  obtain ⟨φ,hsrc,hφ⟩ := S.block_charts 1 one_le_two a.1 (some (rightPort a))
  have hmem (z : strictStrip) : f z.val ∈ φ.source := by
    rw [hsrc]
    exact nativeStageCoord_mem a z
  have hstage (z : strictStrip) : φ (f z.val) = strictStageRead a z := by
    rw [strictStageRead_blockChart]
    exact hφ (f z.val) (hsrc ▸ hmem z)
  have he : C.chart (strictNative a x) ∘ strictNativeChart a =ᶠ[𝓝 x.val] c ∘ φ ∘ f := by
    apply Filter.eventuallyEq_of_mem (strictStrip_open.mem_nhds x.property)
    intro w hw
    change C.chart y.val (strictNativeChart a w) = C.chart y.val (φ (f w)).val
    rw [strictNativeChart_apply a ⟨w,hw⟩,hstage ⟨w,hw⟩]
    rfl
  have hf : ContMDiffAt 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ f x.val :=
    contMDiffAt_iff_contDiffAt.mpr
      (((nativeStageLinear a).contDiff.add contDiff_const).contDiffAt)
  have hΦ := (φ.isLocalDiffeomorphAt 𝓘(ℝ,FourSpace) (𝓡∂ 4) ∞ (hmem x)).contMDiffAt
  have hcd : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,FourSpace) ∞ c (φ (f x.val)) :=
    hstage x ▸ (hc y hx).1
  exact contMDiffAt_iff_contDiffAt.mp
    ((hcd.comp x.val (hΦ.comp x.val hf)).congr_of_eventuallyEq he)

theorem inwardTorus_off_boundary {Q : LevelTree} (S : SmoothStage Q 2)
    (a : PortIndex Q 1) (r : ℝ) (hr : 0 < r ∧ r < 1) (p : S1 × S1) :
    (A9A.inwardTorus Q r hr a p).val ∉ physicalBoundary Q 2 := by
  let y := (A9A.inwardTorus Q r hr a p).val
  have hy : y.val ∈ (strictNativeChart a).target :=
    Row34R3.inwardTorus_in_nativeChart Q a r hr p
  let w : strictStrip := ⟨(strictNativeChart a).symm y.val,
    (strictNativeChart_source a) ▸ (strictNativeChart a).map_target hy⟩
  have he : strictStageRead a w = y := by
    apply Subtype.ext
    exact (strictNativeChart_apply a w).symm.trans ((strictNativeChart a).right_inv hy)
  change y ∉ physicalBoundary Q 2
  rw [← he]
  exact strictStageRead_off_physicalBoundary S a w

section CommonAtlas

variable {Q : LevelTree} (S : SmoothStage Q 2) (C : OrientedCharts FourSpace (Handle Q))
  (hc : RootChartsCompatible S C)
  (hcover : ∀ x : Stage Q 2, x ∉ physicalBoundary Q 2 → x.val ∈ C.regular)
  (a : PortIndex Q 1) (r : ℝ) (hr : 0 < r ∧ r < 1)

include S hc hcover in
private theorem commonTorusSheet_regular (p : S1 × S1) :
    let A := complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C
    let f := A9A.inwardTorus Q r hr a
    let z := (inwardTorusSource.chart p) p
    let read := sheetCoordinates A inwardTorusSource f p (f p)
    ContDiffAt ℝ ∞ read z ∧ Function.Injective (fderiv ℝ read z) := by
  let A₀ := complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 (nativePortAtlas a)
  let A := complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C
  let f := A9A.inwardTorus Q r hr a
  let z := (inwardTorusSource.chart p) p
  let N := sheetCoordinates A₀ inwardTorusSource f p (f p)
  let y := (f p).val
  have hy : y.val ∈ (strictNativeChart a).target :=
    Row34R3.inwardTorus_in_nativeChart Q a r hr p
  let w : strictStrip := ⟨(strictNativeChart a).symm y.val,
    (strictNativeChart_source a) ▸ (strictNativeChart a).map_target hy⟩
  have hw : strictNative a w = y.val :=
    (strictNativeChart_apply a w).symm.trans ((strictNativeChart a).right_inv hy)
  have hY : strictNative a w ∈ C.regular := by
    rw [hw]
    exact hcover y (inwardTorus_off_boundary S a r hr p)
  let g := C.chart y.val ∘ strictNativeChart a
  have hnorm : ContDiffAt ℝ ∞ g w.val := by
    simpa only [hw] using normalize_to_compatible_smooth S C hc a w hY
  have hbij : Function.Bijective (fderiv ℝ g w.val) := by
    simpa only [hw] using (normalize_to_compatible_rank S C hc a w hY).2
  have hp : p ∈ inwardTorusSource.regular := mem_univ p
  have hn := (actualInwardTorusImmersion Q a a r hr).smooth p hp
  have hni := (actualInwardTorusImmersion Q a a r hr).rank_two p hp
  have hC₀ := nativePortAtlas_chart a hy
  have hNz : N z = w.val := by
    have hps := (inwardTorusSource.chart p).left_inv (inwardTorusSource.mem_source p hp)
    change (nativePortAtlas a).chart y.val ((f ((inwardTorusSource.chart p).symm z)).val.val) = _
    rw [show (inwardTorusSource.chart p).symm z = p from hps]
    rw [hC₀]
  have he : sheetCoordinates A inwardTorusSource f p (f p) = g ∘ N := by
    funext u
    let q := (inwardTorusSource.chart p).symm u
    have hq := Row34R3.inwardTorus_in_nativeChart Q a r hr q
    have hNu : N u = (strictNativeChart a).symm (f q).val.val := by
      change (nativePortAtlas a).chart y.val (f q).val.val = _
      rw [hC₀]
    change C.chart y.val (f q).val.val = C.chart y.val (strictNativeChart a (N u))
    rw [hNu,(strictNativeChart a).right_inv hq]
  change ContDiffAt ℝ ∞ (sheetCoordinates A inwardTorusSource f p (f p)) z ∧ _
  rw [he]
  change ContDiffAt ℝ ∞ (g ∘ N) z ∧ Function.Injective (fderiv ℝ (g ∘ N) z)
  have hd : ContDiffAt ℝ ∞ g (N z) := hNz.symm ▸ hnorm
  refine ⟨hd.comp z hn,?_⟩
  rw [fderiv_comp z (hd.differentiableAt (by simp)) (hn.differentiableAt (by simp)),hNz]
  exact hbij.1.comp hni

include S hc hcover in
def compatibleInwardTorusImmersion :
    ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C)
      (A9A.inwardTorus Q r hr a) where
  source := inwardTorusSource
  image_regular p _ := hcover _ (inwardTorus_off_boundary S a r hr p)
  smooth p _ := (commonTorusSheet_regular S C hc hcover a r hr p).1
  rank_two p _ := (commonTorusSheet_regular S C hc hcover a r hr p).2

theorem compatibleInwardTorusImmersion_regular :
    (compatibleInwardTorusImmersion S C hc hcover a r hr).source.regular = univ := rfl

end CommonAtlas
end Poincare4D.A9X
