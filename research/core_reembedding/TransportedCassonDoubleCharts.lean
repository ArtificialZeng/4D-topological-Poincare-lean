import TransportedMarkedCasson
import DifferentialNormalComplement

/-! Actual new double-point charts for the whole transported Casson move.
The analytic crossing condition is derived from the constructed family, not
supplied as an independent transverse-frame hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.TransportedCassonDoubleCharts
open Set Filter Metric Topology KinkyPlumbing
open scoped ContDiff Manifold
open TransportedMarkedCasson ConnectedFinger

 theorem family_fiber_at_crossing {y : ℝ}
    (hy : y = MarkedFinger.root ∨ y = -MarkedFinger.root) (z : ℂ) :
    family 1 z = family 1 (positiveSource y) ↔
      z = positiveSource y ∨ z = negativeSource y := by
  rw [family_final_fibers]
  constructor
  · rintro (he|he)
    · exact Or.inl he
    · rcases he.2.2 with hp|hn
      · exact Or.inl (Complex.ext (by simpa using hp.1) (by simpa using he.1))
      · exact Or.inr (Complex.ext (by simpa using hn.1) (by simpa using he.1))
  · rintro (rfl|rfl)
    · exact Or.inl rfl
    · right
      simpa using hy

 theorem family_crossing_bijective {y : ℝ}
    (hy : y = MarkedFinger.root ∨ y = -MarkedFinger.root) :
    Function.Bijective ((fderiv ℝ (family 1) (positiveSource y)).coprod
      (fderiv ℝ (family 1) (negativeSource y))) := by
  have hy0 : y ≠ 0 := by
    rcases hy with rfl|rfl
    · exact ne_of_gt MarkedFinger.root_pos
    · exact neg_ne_zero.mpr (ne_of_gt MarkedFinger.root_pos)
  have hyl : |y| < 1/64 := by
    rcases hy with rfl|rfl <;> simpa [abs_of_pos MarkedFinger.root_pos] using MarkedFinger.root_lt
  let n := ConnectedFingerStart.neighborhood RelativeConnectedFinger.a_pos
  have hfamily : family 1 = n.symm ∘ MarkedFinger.map MarkedFinger.maximum := by
    funext z
    simp [family,time,MarkedFingerBounds.normalized,n,Real.smoothTransition.one_of_one_le (by norm_num : (1:ℝ) ≤ 1)]
  have hd (z : ℂ) : fderiv ℝ (family 1) z =
      (fderiv ℝ n.symm (MarkedFinger.map MarkedFinger.maximum z)).comp
        (fderiv ℝ (MarkedFinger.map MarkedFinger.maximum) z) := by
    rw [hfamily]
    exact fderiv_comp z
      ((ConnectedFingerStart.contDiff_straightening RelativeConnectedFinger.a_pos).differentiable (by simp) _)
      ((MarkedFinger.contDiff_map _).differentiable (by simp) _)
  have he : MarkedFinger.map MarkedFinger.maximum (negativeSource y) =
      MarkedFinger.map MarkedFinger.maximum (positiveSource y) := by
    apply (MarkedFinger.final_fibers _ _).mpr
    right
    simpa using hy
  have hframe : Function.Bijective (MarkedFinger.crossingFrame MarkedFinger.maximum y) := by
    have hu : IsUnit (MarkedFinger.crossingFrame MarkedFinger.maximum y).toLinearMap.det :=
      isUnit_iff_ne_zero.mpr (by rw [MarkedFinger.det_crossingFrame _ _ hyl]; exact mul_ne_zero (by norm_num) hy0)
    convert (LinearMap.equivOfIsUnitDet hu).bijective using 1
    funext p
    exact (LinearMap.equivOfIsUnitDet_apply hu p).symm
  have hn := ConnectedFingerStart.injective_fderiv_straightening RelativeConnectedFinger.a_pos
    (MarkedFinger.map MarkedFinger.maximum (positiveSource y))
  have hb := (LinearEquiv.ofInjectiveEndo
    (fderiv ℝ n.symm (MarkedFinger.map MarkedFinger.maximum (positiveSource y))).toLinearMap hn).bijective
  have hc : (fderiv ℝ (family 1) (positiveSource y)).coprod
      (fderiv ℝ (family 1) (negativeSource y)) =
      (fderiv ℝ n.symm (MarkedFinger.map MarkedFinger.maximum (positiveSource y))).comp
        (MarkedFinger.crossingFrame MarkedFinger.maximum y) := by
    rw [hd,hd,he]
    apply ContinuousLinearMap.ext
    intro p
    simp only [ContinuousLinearMap.coprod_apply,ContinuousLinearMap.comp_apply,
      MarkedFinger.crossingFrame,map_add]
  rw [hc]
  exact hb.comp hframe


/-- Whole new-double chart of the actual changed surface. All analytic and
fiber hypotheses of the inverse-function chart are proved from the constructed
Casson family and the clean original whole-preimage condition. -/
theorem new_double_differential_data {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    (a : OpenPartialHomeomorph N ℂ) (c : OpenPartialHomeomorph M Ambient)
    (f : N → M) (g : C(N,M))
    (hclean : f ⁻¹' c.source ⊆ a.source)
    (htrace : ∀ x ∈ a.source, family 1 (a x) ∈ c.target)
    (hlocal : ∀ x ∈ a.source, g x = c.symm (family 1 (a x)))
    (houtside : ∀ x, x ∉ a.source → g x = f x)
    {y : ℝ} (hy : y = MarkedFinger.root ∨ y = -MarkedFinger.root)
    (hp : positiveSource y ∈ a.target) (hn : negativeSource y ∈ a.target) :
    Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement.DoubleDifferentialData
      g (g (a.symm (positiveSource y))) := by
  let p := positiveSource y
  let n := negativeSource y
  let v := family 1 p
  let ap := (Homeomorph.addLeft p).toOpenPartialHomeomorph.trans a.symm
  let an := (Homeomorph.addLeft n).toOpenPartialHomeomorph.trans a.symm
  let cv := (Homeomorph.addLeft v).toOpenPartialHomeomorph.trans c.symm
  have hap : (0 : ℂ) ∈ ap.source := by
    change (0 : ℂ) ∈ univ ∧ p + 0 ∈ a.target
    exact ⟨mem_univ _,by simpa only [add_zero] using hp⟩
  have han : (0 : ℂ) ∈ an.source := by
    change (0 : ℂ) ∈ univ ∧ n + 0 ∈ a.target
    exact ⟨mem_univ _,by simpa only [add_zero] using hn⟩
  have ht (z : ℂ) (hz : z ∈ a.target) : family 1 z ∈ c.target := by
    simpa only [a.right_inv hz] using htrace (a.symm z) (a.map_target hz)
  have hcv : (0 : Ambient) ∈ cv.source := by
    change (0 : Ambient) ∈ univ ∧ v + 0 ∈ c.target
    exact ⟨mem_univ _,by simpa only [add_zero] using ht p hp⟩
  have hcv0 : cv 0 = c.symm v := by change c.symm (v + 0) = _; rw [add_zero]
  have hap0 : ap 0 = a.symm p := by change a.symm (p + 0) = _; rw [add_zero]
  have han0 : an 0 = a.symm n := by change a.symm (n + 0) = _; rw [add_zero]
  have hgp : g (a.symm p) = c.symm v := by
    rw [hlocal _ (a.map_target hp),a.right_inv hp]
  have hpn : family 1 n = family 1 p :=
    (family_fiber_at_crossing hy n).mpr (Or.inr rfl)
  have hgn : g (a.symm n) = c.symm v := by
    rw [hlocal _ (a.map_target hn),a.right_inv hn,hpn]
  have hfiber : ∀ x, g x = cv 0 → x = ap 0 ∨ x = an 0 := by
    intro x he
    rw [hcv0] at he
    have hx : x ∈ a.source := by
      by_contra hx
      apply hx
      apply hclean
      change f x ∈ c.source
      rw [← houtside x hx,he]
      exact c.map_target (ht p hp)
    rw [hlocal x hx] at he
    have he' := c.symm.injOn (htrace x hx) (ht p hp) he
    rcases (family_fiber_at_crossing hy (a x)).mp he' with he'|he'
    · left
      rw [hap0]
      exact (a.left_inv hx).symm.trans (congrArg a.symm he')
    · right
      rw [han0]
      exact (a.left_inv hx).symm.trans (congrArg a.symm he')
  have hs : ContDiff ℝ ∞ (family 1) :=
    family_smooth.comp (contDiff_const.prodMk contDiff_id)
  have hcoords (z : ℂ) (hz : z ∈ a.target) :
      Poincare4D.CoreNormalImmersionAtlas.WholeDoubleChart.branchCoordinates g
        ((Homeomorph.addLeft z).toOpenPartialHomeomorph.trans a.symm) cv =ᶠ[𝓝 0]
      (fun u : ℂ => family 1 (z + u) - v) := by
    have ho : IsOpen {u : ℂ | z + u ∈ a.target} :=
      a.open_target.preimage (continuous_const.add continuous_id)
    filter_upwards [ho.mem_nhds (by simpa only [mem_ofPred_eq,add_zero] using hz)] with u hu
    change -v + c (g (a.symm (z + u))) = family 1 (z + u) - v
    rw [hlocal _ (a.map_target hu),a.right_inv hu,c.right_inv (ht _ hu)]
    abel
  have hscoords (z : ℂ) : ContDiff ℝ 1 (fun u : ℂ => family 1 (z+u)-v) :=
    ((hs.comp (contDiff_const.add contDiff_id)).sub contDiff_const).of_le (by simp)
  have hdcoords (z : ℂ) : fderiv ℝ (fun u : ℂ => family 1 (z+u)-v) 0 =
      fderiv ℝ (family 1) z := by
    have hd := ((hs.differentiable (by simp) (z + id 0)).hasFDerivAt.comp (0 : ℂ)
      ((hasFDerivAt_id (0 : ℂ)).const_add z)).sub_const v
    simpa only [id_eq,add_zero,ContinuousLinearMap.comp_id,Function.comp_def] using hd.fderiv
  have hpderiv : fderiv ℝ
      (Poincare4D.CoreNormalImmersionAtlas.WholeDoubleChart.branchCoordinates g ap cv) 0 =
      fderiv ℝ (family 1) p := (hcoords p hp).fderiv_eq.trans (hdcoords p)
  have hnderiv : fderiv ℝ
      (Poincare4D.CoreNormalImmersionAtlas.WholeDoubleChart.branchCoordinates g an cv) 0 =
      fderiv ℝ (family 1) n := (hcoords n hn).fderiv_eq.trans (hdcoords n)
  refine ⟨ap,an,cv,hap,han,hcv,?_,?_,?_,?_,
    (hscoords p).contDiffAt.congr_of_eventuallyEq (hcoords p hp),
    (hscoords n).contDiffAt.congr_of_eventuallyEq (hcoords n hn),?_⟩
  · rw [hap0]
  · rw [han0,hgn,hgp]
  · exact hcv0.trans hgp.symm
  · intro x hx
    exact hfiber x (hx.trans (hgp.trans hcv0.symm))
  · rw [hpderiv,hnderiv]
    exact family_crossing_bijective hy

/-- The actual created crossings have whole-image normal coordinates. This
is a consumer of the differential data proved above, rather than an assumed
normal form for the moved surface. -/
theorem exists_whole_new_double_chart {N M : Type*}
    [TopologicalSpace N] [TopologicalSpace M]
    (a : OpenPartialHomeomorph N ℂ) (c : OpenPartialHomeomorph M Ambient)
    (f : N → M) (g : C(N,M)) (hgclosed : IsClosedMap g)
    (hclean : f ⁻¹' c.source ⊆ a.source)
    (htrace : ∀ x ∈ a.source, family 1 (a x) ∈ c.target)
    (hlocal : ∀ x ∈ a.source, g x = c.symm (family 1 (a x)))
    (houtside : ∀ x, x ∉ a.source → g x = f x)
    {y : ℝ} (hy : y = MarkedFinger.root ∨ y = -MarkedFinger.root)
    (hp : positiveSource y ∈ a.target) (hn : negativeSource y ∈ a.target) :
    ∃ d : OpenPartialHomeomorph Ambient M,
      (0 : Ambient) ∈ d.source ∧ d 0 = g (a.symm (positiveSource y)) ∧
      ∀ q ∈ d.source, d q ∈ range g ↔ q.1 = 0 ∨ q.2 = 0 := by
  obtain ⟨ap,an,cv,hap,han,hcv,hgp,hgn,hcenter,hfiber,hF,hG,htrans⟩ :=
    new_double_differential_data a c f g hclean htrace hlocal houtside hy hp hn
  obtain ⟨d,hd0,hdcenter,_,hdrange⟩ :=
    Poincare4D.CoreNormalImmersionAtlas.WholeDoubleChart.exists_whole_double_chart
      g hgclosed ap an cv hap han hcv (hgp.trans hcenter.symm) (hgn.trans hcenter.symm)
      (fun x hx => hfiber x (hx.trans hcenter)) hF hG htrans
  exact ⟨d,hd0,hdcenter.trans hcenter,hdrange⟩

end Poincare4D.CoreReembedding.TransportedCassonDoubleCharts
