import GPLFixedSardStatements

/-! Vector-parameter versions of the GPLPaste open-cover arguments.
The support in these arguments is a single set throughout the parameter space. -/

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

/-- Open-cover gluing of joint continuity: chart source plus complement of the
closed compact support. Uses ContinuousAt.congr_of_eventuallyEq locally. -/
theorem vector_joint_of_chart_marking {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    (c : OpenPartialHomeomorph Z E) {K : Set E} (hK : IsCompact K) (hKt : K ⊆ c.target)
    (h : E → E ≃ₜ E) (hh : Continuous (fun p : E × E => h p.1 p.2))
    (hf : ∀ t x, x ∉ K → h t x = x)
    (H : E → Z ≃ₜ Z) (hm : ∀ t x, x ∈ c.source → H t x = c.symm (h t (c x)))
    (hfix : ∀ t x, x ∉ c.symm '' K → H t x = x) :
    Continuous (fun p : E × Z => H p.1 p.2) := by
  have hclosed : IsClosed (c.symm '' K) :=
    (hK.image_of_continuousOn (c.continuousOn_symm.mono hKt)).isClosed
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hx : p.2 ∈ c.source
  · have hmem := (invariant_of_fixed_compl (h p.1) hKt (hf p.1) (c p.2)).mp (c.map_source hx)
    have hc := (c.continuousAt hx).comp continuous_snd.continuousAt
    have hi := hh.continuousAt.comp (continuous_fst.continuousAt.prodMk hc)
    have hlast : ContinuousAt (fun q : E × Z => c.symm (h q.1 (c q.2))) p :=
      (c.symm.continuousAt hmem).comp_of_eq hi rfl
    apply hlast.congr_of_eventuallyEq
    filter_upwards [(c.open_source.preimage continuous_snd).mem_nhds hx] with q hq
    exact hm q.1 q.2 hq
  · have hxK : p.2 ∉ c.symm '' K := by
      rintro ⟨y, hy, he⟩; exact hx (he ▸ c.map_target (hKt hy))
    apply continuous_snd.continuousAt.congr_of_eventuallyEq
    filter_upwards [(hclosed.isOpen_compl.preimage continuous_snd).mem_nhds hxK] with q hq
    exact hfix q.1 q.2 hq

/-- Every other chart sees smooth transition maps composed with the local
family, or the identity on a neighbourhood outside its compact support. -/
theorem vector_smooth_of_chart_marking {X : Type*} [TopologicalSpace X]
    (M : IntersectionAmbient X) [T2Space M.Space] (q : M.Space) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (M.charts.chart q).target)
    (h : E → E ≃ₜ E) (hh : ContDiff ℝ ∞ (fun p : E × E => h p.1 p.2))
    (hf : ∀ t x, x ∉ K → h t x = x)
    (H : E → M.Space ≃ₜ M.Space)
    (hm : ∀ t x, x ∈ (M.charts.chart q).source →
      H t x = (M.charts.chart q).symm (h t (M.charts.chart q x)))
    (hfix : ∀ t x, x ∉ (M.charts.chart q).symm '' K → H t x = x) :
    ∀ t i j y, y ∈ (M.charts.chart i).source → H t y ∈ (M.charts.chart j).source →
      ContDiffAt ℝ ∞
        (fun p : E × E => M.charts.chart j (H p.1 ((M.charts.chart i).symm p.2)))
        (t, M.charts.chart i y) := by
  let c := M.charts.chart q
  have hclosed : IsClosed (c.symm '' K) :=
    (hK.image_of_continuousOn (c.continuousOn_symm.mono hKt)).isClosed
  intro t i j x hxi hxj
  let a := M.charts.chart i
  let b := M.charts.chart j
  have ha : ContinuousAt (fun p : E × E => a.symm p.2) (t, a x) :=
    (a.symm.continuousAt (a.map_source hxi)).comp_of_eq
      (continuous_snd.continuousAt : ContinuousAt (fun p : E × E => p.2) (t, a x)) rfl
  by_cases hx : x ∈ c.source
  · have hmem := (invariant_of_fixed_compl (h t) hKt (hf t) (c x)).mp (c.map_source hx)
    have hHc : H t x ∈ c.source := by rw [hm t x hx]; exact c.map_target hmem
    have hcoord : c (H t x) = h t (c x) := by rw [hm t x hx, c.right_inv hmem]
    have hout := transition_smooth_at M.charts q j (H t x) hHc hxj
    rw [hcoord] at hout
    have hin := (transition_smooth_at M.charts i q x hxi hx).comp
      (t, a x) contDiffAt_snd
    have hmid := hh.contDiffAt.comp (t, a x) (contDiffAt_fst.prodMk hin)
    have hmid' : ContDiffAt ℝ ∞ (fun p : E × E => h p.1 (c (a.symm p.2))) (t, a x) := hmid
    have hout' : ContDiffAt ℝ ∞ (b ∘ c.symm) (h t (c (a.symm (a x)))) := by
      rwa [a.left_inv hxi]
    apply (hout'.comp (t, a x) hmid').congr_of_eventuallyEq
    have hneigh : ∀ᶠ p in nhds (t, a x), a.symm p.2 ∈ c.source :=
      ha.eventually (c.open_source.mem_nhds (by change a.symm (a x) ∈ c.source; rw [a.left_inv hxi]; exact hx))
    filter_upwards [hneigh] with p hp
    change b (H p.1 (a.symm p.2)) = b (c.symm (h p.1 (c (a.symm p.2))))
    rw [hm p.1 _ hp]
  · have hxK : x ∉ c.symm '' K := by
      rintro ⟨y, hy, he⟩; exact hx (he ▸ c.map_target (hKt hy))
    have hxj' : x ∈ b.source := by rw [hfix t x hxK] at hxj; exact hxj
    apply ((transition_smooth_at M.charts i j x hxi hxj').comp
      (t, a x) contDiffAt_snd).congr_of_eventuallyEq
    have hneigh : ∀ᶠ p in nhds (t, a x), a.symm p.2 ∉ c.symm '' K :=
      ha.eventually (hclosed.isOpen_compl.mem_nhds (by change a.symm (a x) ∉ c.symm '' K; rw [a.left_inv hxi]; exact hxK))
    filter_upwards [hneigh] with p hp
    change b (H p.1 (a.symm p.2)) = b (a.symm p.2)
    rw [hfix p.1 _ hp]

end Poincare4D.GPL.Global
