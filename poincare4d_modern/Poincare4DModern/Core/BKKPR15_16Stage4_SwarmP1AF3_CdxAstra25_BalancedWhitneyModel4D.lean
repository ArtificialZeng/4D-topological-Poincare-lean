import Poincare4DModern.DiffTop.SurfaceImmersions4D

/-! A relative immersion with two opposite, isolated double points. Its
second ambient coordinate separates the two local modifications. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Filter Metric Poincare4DModern.DiffTop
open scoped Topology ContDiff

private def center (s : Bool) := vec2 0 (if s then 4 else -4)

private def sheet (s : Bool) (p : Euc 2) :=
  flatPlane (center s) + kinkMap s (p - center s)

/-- The two translates of the positive and negative local model share a
flat strip on which their smooth maps and all derivatives agree. -/
def cdxAstra25_balancedWhitneyModel (p : Euc 2) : Euc 4 :=
  if 0 ≤ p 1 then sheet true p else sheet false p

private theorem sheet_flat {s : Bool} {p : Euc 2} (h : kinkGamma ((p - center s) 1) = 0) :
    sheet s p = flatPlane p := by
  change kinkGamma (p 1 - center s 1) = 0 at h
  apply vec4_ext <;> simp [sheet,kinkMap,flatPlane,h]

private theorem overlap {p : Euc 2} (h : -1 < p 1 ∧ p 1 < 1) :
    sheet true p = sheet false p := by
  have hh (s : Bool) : sheet s p = flatPlane p := by
    apply sheet_flat
    apply kinkGamma_eq_zero_of_sq_ge
    cases s <;> simp [center] <;> nlinarith [h.1,h.2,sq_nonneg (p 1)]
  rw [hh true,hh false]

private theorem model_germ (p : Euc 2) (s : Bool)
    (hs : if s then -1 < p 1 else p 1 < 1) :
    cdxAstra25_balancedWhitneyModel =ᶠ[𝓝 p] sheet s := by
  have hc := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  cases s
  · filter_upwards [(isOpen_lt hc continuous_const).mem_nhds hs] with q hq
    change (if 0 ≤ q 1 then sheet true q else sheet false q) = _
    split_ifs with h
    · exact overlap ⟨by linarith,hq⟩
    · rfl
  · filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hs] with q hq
    change (if 0 ≤ q 1 then sheet true q else sheet false q) = _
    split_ifs with h
    · rfl
    · exact (overlap ⟨hq,by linarith⟩).symm

private theorem sheet_fd (s : Bool) (p : Euc 2) :
    fderiv ℝ (sheet s) p = fderiv ℝ (kinkMap s) (p - center s) := by
  have h := ((kinkMap_contDiff s).differentiable (by simp) (p - center s)).hasFDerivAt
  unfold sheet
  simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using
    ((h.comp p ((hasFDerivAt_id p).sub_const (center s))).const_add (flatPlane (center s))).fderiv

private theorem coord_one (p : Euc 2) : cdxAstra25_balancedWhitneyModel p 1 = p 1 := by
  unfold cdxAstra25_balancedWhitneyModel
  split_ifs <;> simp [sheet,flatPlane,kinkMap]

theorem cdxAstra25_balancedWhitney_regular :
    ContDiff ℝ ∞ cdxAstra25_balancedWhitneyModel ∧
    ∀ p, Function.Injective (fderiv ℝ cdxAstra25_balancedWhitneyModel p) := by
  have hg (p : Euc 2) : ∃ s, cdxAstra25_balancedWhitneyModel =ᶠ[𝓝 p] sheet s := by
    by_cases h : 0 ≤ p 1
    · exact ⟨true,model_germ p true (by change -1 < p 1; linarith)⟩
    · exact ⟨false,model_germ p false (by change p 1 < 1; linarith)⟩
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro p
    obtain ⟨s,hs⟩ := hg p
    exact (contDiff_const.add ((kinkMap_contDiff s).comp (contDiff_id.sub contDiff_const))).contDiffAt.congr_of_eventuallyEq hs
  · intro p
    obtain ⟨s,hs⟩ := hg p
    rw [hs.fderiv_eq,sheet_fd]
    exact kinkMap_immersion _ _

theorem cdxAstra25_balancedWhitney_flat {p : Euc 2} (hp : 7 ≤ ‖p‖) :
    cdxAstra25_balancedWhitneyModel p = flatPlane p := by
  have hh (s : Bool) : sheet s p = flatPlane p := by
    have hc : ‖center s‖ = 4 := by
      have hsq := norm_sq_vec2 (center s)
      cases s <;> norm_num [center] at hsq ⊢ <;> nlinarith [norm_nonneg (center false),norm_nonneg (center true),norm_nonneg (vec2 0 4),norm_nonneg (vec2 0 (-4))]
    have hn : 3 ≤ ‖p - center s‖ := by linarith [norm_le_norm_sub_add p (center s)]
    rw [sheet,kinkMap_eq_flatPlane_outside s (by simpa [mem_ball_zero_iff] using hn.not_gt)]
    apply vec4_ext <;> simp [flatPlane]
  unfold cdxAstra25_balancedWhitneyModel
  split_ifs <;> exact hh _

/-- Positions of the two sheets above either crossing in the parameter plane. -/
def cdxAstra25_kinkPreimage (s side : Bool) : Euc 2 :=
  (if side then kinkPosPt else kinkNegPt) + center s

private theorem marked_germ (s side : Bool) :
    cdxAstra25_balancedWhitneyModel =ᶠ[𝓝 (cdxAstra25_kinkPreimage s side)] sheet s := by
  apply model_germ
  cases s <;> cases side <;> norm_num [cdxAstra25_kinkPreimage,center,kinkPosPt,kinkNegPt]

theorem cdxAstra25_balancedWhitney_crossings (s : Bool) :
    let a := cdxAstra25_kinkPreimage s true
    let b := cdxAstra25_kinkPreimage s false
    a ≠ b ∧ cdxAstra25_balancedWhitneyModel a = cdxAstra25_balancedWhitneyModel b ∧
      transverseSign rfl cdxAstra25_balancedWhitneyModel cdxAstra25_balancedWhitneyModel a b =
        (if s then 1 else -1) := by
  intro a b
  have ha := marked_germ s true
  have hb := marked_germ s false
  refine ⟨fun h => kinkPosPt_ne_negPt (add_right_cancel h),?_,?_⟩
  · rw [ha.eq_of_nhds,hb.eq_of_nhds]
    simp [sheet,cdxAstra25_kinkPreimage,kinkMap_pos_eq_neg]
  · unfold transverseSign transverseDiffMap
    rw [ha.fderiv_eq,hb.fderiv_eq,sheet_fd,sheet_fd]
    simp only [cdxAstra25_kinkPreimage,ite_true,ite_false,Bool.false_eq_true,add_sub_cancel_right]
    exact kinkMap_transverseSign s

theorem cdxAstra25_balancedWhitney_only_crossings {p q : Euc 2} (hne : p ≠ q)
    (he : cdxAstra25_balancedWhitneyModel p = cdxAstra25_balancedWhitneyModel q) :
    ∃ s side : Bool, p = cdxAstra25_kinkPreimage s side ∧ q = cdxAstra25_kinkPreimage s (!side) := by
  have h1 : p 1 = q 1 := (coord_one p).symm.trans ((congrArg (fun z : Euc 4 => z 1) he).trans (coord_one q))
  have hs (s : Bool) (h : sheet s p = sheet s q) :
      ∃ i side : Bool, p = cdxAstra25_kinkPreimage i side ∧ q = cdxAstra25_kinkPreimage i (!side) := by
    rcases kinkMap_double_points s (add_left_cancel h) with h | ⟨hp,hq⟩ | ⟨hp,hq⟩
    · exact (hne (sub_left_inj.mp h)).elim
    · exact ⟨s,true,sub_eq_iff_eq_add.mp hp,sub_eq_iff_eq_add.mp hq⟩
    · exact ⟨s,false,sub_eq_iff_eq_add.mp hp,sub_eq_iff_eq_add.mp hq⟩
  by_cases h : 0 ≤ p 1
  · exact hs true (by simpa [cdxAstra25_balancedWhitneyModel,h,← h1] using he)
  · exact hs false (by simpa [cdxAstra25_balancedWhitneyModel,h,← h1] using he)

theorem cdxAstra25_balancedWhitney_distinct_heights :
    cdxAstra25_balancedWhitneyModel (cdxAstra25_kinkPreimage true true) 1 ≠
    cdxAstra25_balancedWhitneyModel (cdxAstra25_kinkPreimage false true) 1 := by
  rw [coord_one,coord_one]; norm_num [cdxAstra25_kinkPreimage,center,kinkPosPt]

theorem cdxAstra25_balancedWhitney_preimage_norm (s side : Bool) :
    ‖cdxAstra25_kinkPreimage s side‖ < 7 := by
  have h := norm_sq_vec2 (cdxAstra25_kinkPreimage s side)
  cases s <;> cases side <;> norm_num [cdxAstra25_kinkPreimage,center,kinkPosPt,kinkNegPt] at h ⊢ <;> nlinarith

#print axioms cdxAstra25_balancedWhitney_distinct_heights
#print axioms cdxAstra25_balancedWhitney_preimage_norm
#print axioms cdxAstra25_balancedWhitney_regular
#print axioms cdxAstra25_balancedWhitney_flat
#print axioms cdxAstra25_balancedWhitney_crossings
#print axioms cdxAstra25_balancedWhitney_only_crossings
end Poincare4DModern.Core
