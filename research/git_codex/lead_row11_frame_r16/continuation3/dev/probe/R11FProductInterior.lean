import R11FRelativeProduct

noncomputable section

namespace Poincare4D.R11F

open Set Metric Topology TopologicalSpace
open scoped ContinuousMap
open ReferenceWhitneyIsotopy

/-- A compatible marked atlas supplies local flatness in the full disk
interior, with the actual disk as the zero section on one open product. -/
theorem RelativeProductAtlas.open_center_product
    {S : Type} [TopologicalSpace S] {r n : ℝ}
    {ret : C(disk r × disk n,S)} {g : C(disk (2*r),S)}
    {D A : Set S} {p q : S}
    (T : RelativeProductAtlas r n ret g D A p q) (hn : 0 < n) :
    ∃ E : OpenPartialHomeomorph (ℂ × ℂ) S,
      E.source = ball (0 : ℂ) (2*r) ×ˢ ball (0 : ℂ) n ∧
      (∀ z ∈ E.source, E z ∈ range g ↔ z.2 = 0) ∧
      ∀ z : disk (2*r), z.val ∈ ball 0 (2*r) → E (z.val,0) = g z := by
  let e := T.param.trans T.adapted.chart
  let U := ball (0 : ℂ) (2*r) ×ˢ ball (0 : ℂ) n
  have hU : IsOpen U := isOpen_ball.prod isOpen_ball
  have hbox : closedBall (0 : ℂ) (2*r) ×ˢ closedBall (0 : ℂ) n ⊆ e.source := by
    intro z hz
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨T.domain hz,T.adapted.room (T.in_room hz)⟩
  have hsub : U ⊆ e.source := fun _ hz =>
    hbox ⟨ball_subset_closedBall hz.1,ball_subset_closedBall hz.2⟩
  let E := e.restrOpen U hU
  have hsource : E.source = U := by
    rw [OpenPartialHomeomorph.restrOpen_source,inter_eq_right.mpr hsub]
  refine ⟨E,hsource,?_,?_⟩
  · intro z hz
    have hzs : z ∈ U := hsource ▸ hz
    change e z ∈ range g ↔ z.2 = 0
    constructor
    · rintro ⟨w,hw⟩
      have hW : (w.val,0) ∈ e.source := hbox ⟨w.property,mem_closedBall_self hn.le⟩
      have eq := (T.center_eq hn.le w).trans hw
      have heq : e (w.val,0) = e z := eq
      exact (congrArg Prod.snd (e.injOn hW (hsub hzs) heq)).symm
    · intro h
      let w : disk (2*r) := ⟨z.1,ball_subset_closedBall hzs.1⟩
      have heq : (w.val,0) = z := Prod.ext rfl h.symm
      refine ⟨w,?_⟩
      rw [← heq]
      exact (T.center_eq hn.le w).symm
  · intro z _
    exact T.center_eq hn.le z

theorem reference_open_center_product :
    ∃ M : FittedAmbientModel, ∃ E : OpenPartialHomeomorph (ℂ × ℂ) Standard,
      E.source = ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) (1/2 : ℝ) ∧
      ∀ z ∈ E.source, E z ∈ range M.localModel.marked.coreShadow.glue ↔ z.2 = 0 := by
  obtain ⟨M,⟨T⟩⟩ := referenceRelativeAtlas_nonempty
  obtain ⟨E,he,hg,_⟩ := T.open_center_product (by norm_num)
  exact ⟨M,E,by simpa only [show 2 * (1/2 : ℝ) = 1 by norm_num] using he,hg⟩

end Poincare4D.R11F
