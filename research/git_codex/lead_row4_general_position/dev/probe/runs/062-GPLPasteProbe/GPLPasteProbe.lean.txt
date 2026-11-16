import GPLGlobalLift
import DifferentialGeometry.Topology.Homeomorph.CompactSupportExtension
import Mathlib.Topology.UniformSpace.HeineCantor

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

/-- Extend a genuine chart-domain homeomorphism by identity. The generic
supplier uses open-cover continuity; no quotient-specific extension is used. -/
theorem exists_chart_extension {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    (c : OpenPartialHomeomorph Z E) {K : Set E} (hK : IsCompact K) (hKt : K ⊆ c.target)
    (h : E ≃ₜ E) (hfix : ∀ x, x ∉ K → h x = x) :
    ∃ H : Z ≃ₜ Z,
      (∀ x ∈ c.source, H x = c.symm (h (c x))) ∧
      (∀ x ∈ c.source, H.symm x = c.symm (h.symm (c x))) ∧
      (∀ x, x ∉ c.symm '' K → H x = x ∧ H.symm x = x) ∧
      IsCompact (c.symm '' K) ∧ c.symm '' K ⊆ c.source := by
  have hi := invariant_of_fixed_compl h hKt hfix
  let e : ↥c.symm.source ≃ₜ ↥c.symm.source := h.subtype hi
  let j : ↥c.symm.source → Z := c.symm.source.domRestrict c.symm
  have hsub : IsCompact (Subtype.val ⁻¹' K : Set ↥c.symm.source) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe]
    change IsCompact (c.target ∩ K)
    rwa [inter_eq_right.mpr hKt]
  obtain ⟨H, hm, hf, _⟩ := DifferentialGeometry.Topology.exists_homeomorph_extension_of_isOpenEmbedding
    c.symm.isOpenEmbedding_restrict e hsub (fun p hp => Subtype.ext (hfix p hp))
  have hsupport : j '' (Subtype.val ⁻¹' K : Set ↥c.symm.source) = c.symm '' K := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨⟨p, hKt hp⟩, hp, rfl⟩
  have hm' : ∀ y : ↥c.symm.source, H (j y) = j (e y) := hm
  have hf' : ∀ x, x ∉ j '' (Subtype.val ⁻¹' K : Set ↥c.symm.source) → H x = x := hf
  have hinv (p : ↥c.symm.source) : H.symm (j p) = j (e.symm p) := by
    apply H.injective
    rw [H.apply_symm_apply, hm', e.apply_symm_apply]
  refine ⟨H, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hh := hm ⟨c x, c.map_source hx⟩
    change H (c.symm (c x)) = c.symm (h (c x)) at hh
    rwa [c.left_inv hx] at hh
  · intro x hx
    have hh := hinv ⟨c x, c.map_source hx⟩
    change H.symm (c.symm (c x)) = c.symm (h.symm (c x)) at hh
    rwa [c.left_inv hx] at hh
  · intro x hx
    have he := hf' x (by rwa [hsupport])
    exact ⟨he, H.symm_apply_eq.mpr he.symm⟩
  · exact hK.image_of_continuousOn (c.continuousOn_symm.mono hKt)
  · rintro x ⟨y, hy, rfl⟩; exact c.map_target (hKt hy)

/-- Smooth chart transitions at an actual overlap point, in the original atlas. -/
theorem transition_smooth_at {Z : Type*} [TopologicalSpace Z]
    (C : OrientedCharts E Z) (i j x : Z)
    (hi : x ∈ (C.chart i).source) (hj : x ∈ (C.chart j).source) :
    ContDiffAt ℝ ∞ ((C.chart j) ∘ (C.chart i).symm) (C.chart i x) := by
  have ho : IsOpen ((C.chart i).target ∩ (C.chart i).symm ⁻¹' (C.chart j).source) :=
    ((C.chart i).symm.trans (C.chart j)).open_source
  apply (C.smooth_transition i j).contDiffAt (ho.mem_nhds ?_)
  exact ⟨(C.chart i).map_source hi, by change (C.chart i).symm ((C.chart i) x) ∈ (C.chart j).source; rw [(C.chart i).left_inv hi]; exact hj⟩

/-- Uniform ambient-metric smallness on the SAME compact chart support. -/
theorem chart_inverse_modulus {Z : Type*} [MetricSpace Z]
    (c : OpenPartialHomeomorph Z E) {K : Set E} (hK : IsCompact K) (hKt : K ⊆ c.target)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∈ K,
      dist x y < δ → dist (c.symm x) (c.symm y) < ε := by
  exact Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (c.continuousOn_symm.mono hKt)) ε hε

/-- Open-cover gluing of joint continuity: chart source plus complement of the
closed compact support. Uses ContinuousAt.congr_of_eventuallyEq locally. -/
theorem joint_of_chart_marking {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    (c : OpenPartialHomeomorph Z E) {K : Set E} (hK : IsCompact K) (hKt : K ⊆ c.target)
    (h : ℝ → E ≃ₜ E) (hh : Continuous (fun p : ℝ × E => h p.1 p.2))
    (hf : ∀ t x, x ∉ K → h t x = x)
    (H : ℝ → Z ≃ₜ Z) (hm : ∀ t x, x ∈ c.source → H t x = c.symm (h t (c x)))
    (hfix : ∀ t x, x ∉ c.symm '' K → H t x = x) :
    Continuous (fun p : ℝ × Z => H p.1 p.2) := by
  have hclosed : IsClosed (c.symm '' K) :=
    (hK.image_of_continuousOn (c.continuousOn_symm.mono hKt)).isClosed
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hx : p.2 ∈ c.source
  · have hmem := (invariant_of_fixed_compl (h p.1) hKt (hf p.1) (c p.2)).mp (c.map_source hx)
    have hc := (c.continuousAt hx).comp continuous_snd.continuousAt
    have hi := hh.continuousAt.comp (continuous_fst.continuousAt.prodMk hc)
    have hlast : ContinuousAt (fun q : ℝ × Z => c.symm (h q.1 (c q.2))) p :=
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
theorem smooth_of_chart_marking {X : Type*} [TopologicalSpace X]
    (M : IntersectionAmbient X) [T2Space M.Space] (q : M.Space) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (M.charts.chart q).target)
    (h : ℝ → E ≃ₜ E) (hh : ContDiff ℝ ∞ (fun p : ℝ × E => h p.1 p.2))
    (hf : ∀ t x, x ∉ K → h t x = x)
    (H : ℝ → M.Space ≃ₜ M.Space)
    (hm : ∀ t x, x ∈ (M.charts.chart q).source →
      H t x = (M.charts.chart q).symm (h t (M.charts.chart q x)))
    (hfix : ∀ t x, x ∉ (M.charts.chart q).symm '' K → H t x = x) :
    SmoothCharts M H := by
  let c := M.charts.chart q
  have hclosed : IsClosed (c.symm '' K) :=
    (hK.image_of_continuousOn (c.continuousOn_symm.mono hKt)).isClosed
  intro t i j x hxi hxj
  let a := M.charts.chart i
  let b := M.charts.chart j
  have ha : ContinuousAt (fun p : ℝ × E => a.symm p.2) (t, a x) :=
    (a.symm.continuousAt (a.map_source hxi)).comp_of_eq
      (continuous_snd.continuousAt : ContinuousAt (fun p : ℝ × E => p.2) (t, a x)) rfl
  by_cases hx : x ∈ c.source
  · have hmem := (invariant_of_fixed_compl (h t) hKt (hf t) (c x)).mp (c.map_source hx)
    have hHc : H t x ∈ c.source := by rw [hm t x hx]; exact c.map_target hmem
    have hcoord : c (H t x) = h t (c x) := by rw [hm t x hx, c.right_inv hmem]
    have hout := transition_smooth_at M.charts q j (H t x) hHc hxj
    rw [hcoord] at hout
    have hin := (transition_smooth_at M.charts i q x hxi hx).comp
      (t, a x) contDiffAt_snd
    have hmid := hh.contDiffAt.comp (t, a x) (contDiffAt_fst.prodMk hin)
    have hmid' : ContDiffAt ℝ ∞ (fun p : ℝ × E => h p.1 (c (a.symm p.2))) (t, a x) := hmid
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

structure PastedFamily {X : Type*} [TopologicalSpace X] (M : IntersectionAmbient X)
    (q : M.Space) (K : Set E) (h : ℝ → E ≃ₜ E) where
  H : ℝ → M.Space ≃ₜ M.Space
  target_support : K ⊆ (M.charts.chart q).target
  local_fixed : ∀ t x, x ∉ K → h t x = x
  marking : ∀ t x, x ∈ (M.charts.chart q).source →
    H t x = (M.charts.chart q).symm (h t (M.charts.chart q x))
  inverse_marking : ∀ t x, x ∈ (M.charts.chart q).source →
    (H t).symm x = (M.charts.chart q).symm ((h t).symm (M.charts.chart q x))
  joint : Continuous (fun p : ℝ × M.Space => H p.1 p.2)
  joint_inverse : Continuous (fun p : ℝ × M.Space => (H p.1).symm p.2)
  smooth : SmoothCharts M H
  smooth_inverse : SmoothCharts M (fun t => (H t).symm)
  fixed : ∀ t x, x ∉ (M.charts.chart q).symm '' K → H t x = x ∧ (H t).symm x = x
  compact : IsCompact ((M.charts.chart q).symm '' K)
  support_chart : (M.charts.chart q).symm '' K ⊆ (M.charts.chart q).source
  regular : ∀ t x, x ∈ M.charts.regular → H t x ∈ M.charts.regular

/-- Full joint/smooth pasting of a local family onto the SAME ambient space. -/
theorem exists_pasted_family {X : Type*} [TopologicalSpace X]
    (M : IntersectionAmbient X) [T2Space M.Space] (q : M.Space) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (M.charts.chart q).target)
    (h : ℝ → E ≃ₜ E)
    (hs : ContDiff ℝ ∞ (fun p : ℝ × E => h p.1 p.2))
    (hsi : ContDiff ℝ ∞ (fun p : ℝ × E => (h p.1).symm p.2))
    (hf : ∀ t x, x ∉ K → h t x = x) : Nonempty (PastedFamily M q K h) := by
  choose H hm hmi hfix hc hsource using fun t => exists_chart_extension (M.charts.chart q) hK hKt (h t) (hf t)
  have hfi : ∀ t x, x ∉ K → (h t).symm x = x :=
    fun t x hx => (h t).symm_apply_eq.mpr (hf t x hx).symm
  refine ⟨{
    H := H
    target_support := hKt
    local_fixed := hf
    marking := hm
    inverse_marking := hmi
    joint := joint_of_chart_marking _ hK hKt h hs.continuous hf H hm (fun t x hx => (hfix t x hx).1)
    joint_inverse := joint_of_chart_marking _ hK hKt _ hsi.continuous hfi _ hmi (fun t x hx => (hfix t x hx).2)
    smooth := smooth_of_chart_marking M q hK hKt h hs hf H hm (fun t x hx => (hfix t x hx).1)
    smooth_inverse := smooth_of_chart_marking M q hK hKt _ hsi hfi _ hmi (fun t x hx => (hfix t x hx).2)
    fixed := hfix
    compact := hc 0
    support_chart := hsource 0
    regular := ?_ }⟩
  intro t x hx
  apply (invariant_of_fixed_compl (H t) ?_ (fun y hy => (hfix t y hy).1) x).mp hx
  exact (hsource 0).trans (M.charts.source_subset q)

theorem PastedFamily.eq_of_local_eq {X : Type*} [TopologicalSpace X]
    {M : IntersectionAmbient X} {q : M.Space} {K : Set E} {h : ℝ → E ≃ₜ E}
    (P : PastedFamily M q K h) (s t : ℝ) (he : h s = h t) : P.H s = P.H t := by
  apply Homeomorph.ext
  intro x
  by_cases hx : x ∈ (M.charts.chart q).source
  · rw [P.marking s x hx, P.marking t x hx, he]
  · have hn : x ∉ (M.charts.chart q).symm '' K := fun hh => hx (P.support_chart hh)
    rw [(P.fixed s x hn).1, (P.fixed t x hn).1]

theorem PastedFamily.identity_of_local {X : Type*} [TopologicalSpace X]
    {M : IntersectionAmbient X} {q : M.Space} {K : Set E} {h : ℝ → E ≃ₜ E}
    (P : PastedFamily M q K h) (t : ℝ) (he : h t = Homeomorph.refl E) :
    P.H t = Homeomorph.refl M.Space := by
  apply Homeomorph.ext
  intro x
  by_cases hx : x ∈ (M.charts.chart q).source
  · rw [P.marking t x hx, he]
    exact (M.charts.chart q).left_inv hx
  · exact (P.fixed t x (fun hh => hx (P.support_chart hh))).1

/-- The frozen chart-smallness is existential in the finite atlas: the chart
of the move suffices for one pasted family. No bound in every chart is claimed. -/
theorem PastedFamily.chart_small {X : Type*} [TopologicalSpace X]
    {M : IntersectionAmbient X} (D : Geometry M) (i : Fin D.atlas.count)
    {K : Set E} {h : ℝ → E ≃ₜ E} (P : PastedFamily M (D.atlas.anchor i) K h)
    {ε : ℝ} (hb : ∀ t z, dist (h t z) z < ε) : ChartSmall D P.H ε := by
  intro t x
  by_cases he : P.H t x = x
  · exact Or.inl he
  · have hxK : x ∈ (M.charts.chart (D.atlas.anchor i)).symm '' K := by
      by_contra hn
      exact he (P.fixed t x hn).1
    have hx := P.support_chart hxK
    have hhx := (invariant_of_fixed_compl (P.H t) P.support_chart
      (fun y hy => (P.fixed t y hy).1) x).mp hx
    refine Or.inr ⟨i, hx, hhx, ?_⟩
    have hmem := (invariant_of_fixed_compl (h t) P.target_support (P.local_fixed t)
      (M.charts.chart (D.atlas.anchor i) x)).mp ((M.charts.chart _).map_source hx)
    rw [P.marking t x hx, (M.charts.chart _).right_inv hmem]
    exact hb t _

/-- The same pasted family with its inverse; chart_small now applies in both directions. -/
def PastedFamily.symm {X : Type*} [TopologicalSpace X]
    {M : IntersectionAmbient X} {q : M.Space} {K : Set E} {h : ℝ → E ≃ₜ E}
    (P : PastedFamily M q K h) : PastedFamily M q K (fun t => (h t).symm) where
  H := fun t => (P.H t).symm
  target_support := P.target_support
  local_fixed := fun t x hx => (h t).symm_apply_eq.mpr (P.local_fixed t x hx).symm
  marking := P.inverse_marking
  inverse_marking := by simpa only [Homeomorph.symm_symm] using P.marking
  joint := P.joint_inverse
  joint_inverse := by simpa only [Homeomorph.symm_symm] using P.joint
  smooth := P.smooth_inverse
  smooth_inverse := by simpa only [Homeomorph.symm_symm] using P.smooth
  fixed := by
    intro t x hx
    simpa only [Homeomorph.symm_symm] using And.symm (P.fixed t x hx)
  compact := P.compact
  support_chart := P.support_chart
  regular := by
    intro t x hx
    apply (invariant_of_fixed_compl (P.H t)
      (P.support_chart.trans (M.charts.source_subset q))
      (fun y hy => (P.fixed t y hy).1) ((P.H t).symm x)).mpr
    simpa only [Homeomorph.apply_symm_apply] using hx

end Poincare4D.GPL.Global
