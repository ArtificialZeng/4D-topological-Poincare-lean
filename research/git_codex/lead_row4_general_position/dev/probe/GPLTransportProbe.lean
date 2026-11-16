import GPLPaste

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

/-- Local left inverses force injectivity of the derivative of a composition. -/
theorem injective_fderiv_comp_of_local_left_inverse
    {f : ℂ → E} {h k : E → E} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hh : DifferentiableAt ℝ h (f z))
    (hk : DifferentiableAt ℝ k (h (f z)))
    (hinv : (fun y => k (h y)) =ᶠ[nhds (f z)] id)
    (hrank : Function.Injective (fderiv ℝ f z)) :
    Function.Injective (fderiv ℝ (fun x => h (f x)) z) := by
  have hinv' : (k ∘ h) =ᶠ[nhds (f z)] id := hinv
  have he : (fderiv ℝ k (h (f z))).comp (fderiv ℝ h (f z)) = ContinuousLinearMap.id ℝ E := by
    have hd := (hk.hasFDerivAt.comp (f z) hh.hasFDerivAt).fderiv
    have hid : fderiv ℝ (k ∘ h) (f z) = fderiv ℝ id (f z) := hinv'.fderiv_eq
    exact hd.symm.trans (by simpa only [fderiv_id] using hid)
  have hval (a : E) : fderiv ℝ k (h (f z)) (fderiv ℝ h (f z) a) = a :=
    congrArg (fun L : E →L[ℝ] E => L a) he
  have hi : Function.Injective (fderiv ℝ h (f z)) := by
    intro a b hab
    have hv := congrArg (fun y => fderiv ℝ k (h (f z)) y) hab
    rwa [hval, hval] at hv
  have hd : fderiv ℝ (fun x => h (f x)) z =
      (fderiv ℝ h (f z)).comp (fderiv ℝ f z) := by
    exact (hh.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  rw [hd]
  exact hi.comp hrank

/-- Restrict joint chart smoothness to one time. -/
theorem smooth_chart_slice {X : Type*} [TopologicalSpace X]
    (M : IntersectionAmbient X) (H : ℝ → M.Space ≃ₜ M.Space) (hs : SmoothCharts M H)
    (t : ℝ) (i j x : M.Space) (hi : x ∈ (M.charts.chart i).source)
    (hj : H t x ∈ (M.charts.chart j).source) :
    ContDiffAt ℝ ∞ (fun y => M.charts.chart j (H t ((M.charts.chart i).symm y)))
      (M.charts.chart i x) :=
  (hs t i j x hi hj).comp _ (contDiffAt_const.prodMk contDiffAt_id)

/-- Chart expressions of inverse homeomorphisms are genuine local inverses. -/
theorem chart_left_inverse {Z : Type*} [TopologicalSpace Z]
    (c d : OpenPartialHomeomorph Z E) (h : Z ≃ₜ Z) (x : Z)
    (hx : x ∈ c.source) (hy : h x ∈ d.source) :
    (fun z => c (h.symm (d.symm (d (h (c.symm z)))))) =ᶠ[nhds (c x)] id := by
  have hc : ContinuousAt (fun z => h (c.symm z)) (c x) :=
    h.continuous.continuousAt.comp (c.symm.continuousAt (c.map_source hx))
  have hdy : h (c.symm (c x)) ∈ d.source := by rw [c.left_inv hx]; exact hy
  filter_upwards [c.open_target.mem_nhds (c.map_source hx),
    hc.eventually (d.open_source.mem_nhds hdy)] with z hz hdz
  change (c ∘ h.symm ∘ d.symm ∘ d ∘ h ∘ c.symm) z = z
  simp only [Function.comp_apply, d.left_inv hdz, h.symm_apply_apply, c.right_inv hz]

/-- Native immersion transport. Smoothness and rank are DERIVED from the
ambient family and its smooth inverse, rather than supplied as a new immersion. -/
theorem transport_immersion {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    (M : IntersectionAmbient X) {f : C(A, X)} (S : ImmersedSurface M f)
    (H : ℝ → M.Space ≃ₜ M.Space) (hs : SmoothCharts M H)
    (hsi : SmoothCharts M (fun t => (H t).symm))
    (t : ℝ) (k : X ≃ₜ X) (hmark : ∀ x, M.into (k x) = H t (M.into x))
    (hreg : ∀ x ∈ M.charts.regular, H t x ∈ M.charts.regular) :
    ∃ T : ImmersedSurface M (moved k f), T.source = S.source := by
  have himage : ∀ a ∈ S.source.regular, M.into (moved k f a) ∈ M.charts.regular := by
    intro a ha
    change M.into (k (f a)) ∈ M.charts.regular
    rw [hmark]
    exact hreg _ (S.image_regular a ha)
  have hpoint (a : A) (ha : a ∈ S.source.regular) :
      ContDiffAt ℝ ∞ (sheetCoordinates M S.source (moved k f) a (moved k f a)) (S.source.chart a a) ∧
      Function.Injective (fderiv ℝ (sheetCoordinates M S.source (moved k f) a (moved k f a))
        (S.source.chart a a)) := by
    let x := M.into (f a)
    let y := H t x
    let c := M.charts.chart x
    let d := M.charts.chart y
    let u := S.source.chart a
    let z := u a
    let old := sheetCoordinates M S.source f a (f a)
    let new := sheetCoordinates M S.source (moved k f) a (moved k f a)
    let h : E → E := fun b => d (H t (c.symm b))
    let hi : E → E := fun b => c ((H t).symm (d.symm b))
    have hua : a ∈ u.source := S.source.mem_source a ha
    have hcx : x ∈ c.source := M.charts.mem_source _ (S.image_regular a ha)
    have hdy : y ∈ d.source := M.charts.mem_source _ (hreg _ (S.image_regular a ha))
    have hold : old z = c x := by
      change c (M.into (f (u.symm (u a)))) = c x
      rw [u.left_inv hua]
    have hh : ContDiffAt ℝ ∞ h (old z) := by
      rw [hold]
      exact smooth_chart_slice M H hs t x y x hcx hdy
    have hhval : h (old z) = d y := by rw [hold]; change d (H t (c.symm (c x))) = d y; rw [c.left_inv hcx]
    have hhi : ContDiffAt ℝ ∞ hi (h (old z)) := by
      rw [hhval]
      apply smooth_chart_slice M (fun t => (H t).symm) hsi t y x y hdy
      change (H t).symm (H t x) ∈ c.source
      rw [Homeomorph.symm_apply_apply]; exact hcx
    have hleft : (fun b => hi (h b)) =ᶠ[nhds (old z)] id := by
      rw [hold]
      exact chart_left_inverse c d (H t) x hcx hdy
    have hbare : ContinuousAt (fun b => M.into (f (u.symm b))) z :=
      M.into.continuous.continuousAt.comp
        (f.continuous.continuousAt.comp (u.symm.continuousAt (u.map_source hua)))
    have hneigh : ∀ᶠ b in nhds z, M.into (f (u.symm b)) ∈ c.source :=
      hbare.eventually (c.open_source.mem_nhds (by change M.into (f (u.symm (u a))) ∈ c.source; rw [u.left_inv hua]; exact hcx))
    have heq : new =ᶠ[nhds z] (fun b => h (old b)) := by
      filter_upwards [hneigh] with b hb
      change M.charts.chart (M.into (k (f a))) (M.into (k (f (u.symm b)))) =
        d (H t (c.symm (c (M.into (f (u.symm b))))))
      rw [hmark, hmark, c.left_inv hb]
    have ho : ContDiffAt ℝ ∞ old z := S.smooth a ha
    have hnew : ContDiffAt ℝ ∞ new z := (hh.comp z ho).congr_of_eventuallyEq heq
    refine ⟨hnew, ?_⟩
    rw [heq.fderiv_eq]
    exact injective_fderiv_comp_of_local_left_inverse
      (ho.differentiableAt (by simp)) (hh.differentiableAt (by simp))
      (hhi.differentiableAt (by simp)) hleft (S.rank_two a ha)
  refine ⟨{
    source := S.source
    image_regular := himage
    smooth := fun a ha => (hpoint a ha).1
    rank_two := fun a ha => (hpoint a ha).2 }, rfl⟩

end Poincare4D.GPL.Global
