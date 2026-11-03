import TwoHandleCollapseTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalTwoHandleCollapse
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open DifferentialGeometry.Topology.Handle ProperMorseHandleAttachment

theorem isEmbedding_closedCore : IsEmbedding closedCore := by
  have h : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
      {x : EuclideanSpace ℝ (Fin 2) | ‖x‖≤1} := by
    intro x hx
    exact (show ‖x‖<1 from by simpa only [Metric.mem_ball,dist_zero_right] using hx).le
  exact IsEmbedding.inclusion h

theorem isEmbedding_interiorHandle : IsEmbedding interiorHandle :=
  isEmbedding_closedCore.prodMap IsEmbedding.id

variable {H X : Type} [TopologicalSpace H] [TopologicalSpace X] [T2Space X]
  [ChartedSpace H X] {I : ModelWithCorners ℝ (MorseModel 5) H} {g : X → ℝ} {c : ℝ}

omit [T2Space X] in
theorem interiorHandle_above_lower (D : MorseChart 5 2 (by decide) c I g)
    (w : OpenCore × ClosedCell 3) : c-handleHeight D<g (closedHandle D (interiorHandle w)) := by
  apply lt_of_not_ge
  intro h
  have he := (closedHandle_lower_iff D (interiorHandle w)).mp h
  change ‖w.1.val‖=1 at he
  have hn : ‖w.1.val‖<1 := by simpa only [Metric.mem_ball,dist_zero_right] using w.1.property
  exact (ne_of_lt hn) he

def physicalOpenPoint (D : MorseChart 5 2 (by decide) c I g) (hg : Continuous g)
    (w : OpenCore × ClosedCell 3) : carrierOpen D hg :=
  ⟨handlePoint D (interiorHandle w),interiorHandle_above_lower D w⟩

theorem isEmbedding_physicalOpenPoint (D : MorseChart 5 2 (by decide) c I g) (hg : Continuous g) :
    IsEmbedding (physicalOpenPoint D hg) := by
  have he := (isClosedEmbedding_closedHandle D).isEmbedding.comp isEmbedding_interiorHandle
  exact (he.codRestrict (carrier D) (fun w=>Or.inr ⟨interiorHandle w,rfl⟩)).codRestrict
    (carrierOpen D hg) (interiorHandle_above_lower D)

omit [T2Space X] in
theorem physicalOpenPoint_surjective (D : MorseChart 5 2 (by decide) c I g) (hg : Continuous g) :
    Surjective (physicalOpenPoint D hg) := by
  intro y
  have hy : c-handleHeight D<g y.val.val := y.property
  rcases y.val.property with hl | ⟨p,hp⟩
  · exact ((not_lt_of_ge hl) hy).elim
  · have hnot : ‖p.1.val‖≠1 := by
      intro he
      have hl := (closedHandle_lower_iff D p).mpr he
      rw [hp] at hl
      exact (not_lt_of_ge hl) hy
    have hle : ‖p.1.val‖≤1 := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using p.1.property
    let u : OpenCore := ⟨p.1.val,by
      simpa only [Metric.mem_ball,dist_zero_right] using (lt_of_le_of_ne hle hnot)⟩
    refine ⟨(u,p.2),?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change closedHandle D (interiorHandle (u,p.2))=y.val.val
    have hi : interiorHandle (u,p.2)=p := by
      apply Prod.ext
      · apply Subtype.ext; rfl
      · rfl
    rw [hi]
    exact hp

/-- Inverse continuity comes from the actual full-handle embedding. The target
is the entire complement of the same lower sublevel, not a selected small patch. -/
def actualOpenHandleChart (D : MorseChart 5 2 (by decide) c I g) (hg : Continuous g) :
    OpenCore × ClosedCell 3 ≃ₜ carrierOpen D hg :=
  (isEmbedding_physicalOpenPoint D hg).toHomeomorphOfSurjective
    (physicalOpenPoint_surjective D hg)

theorem actualOpenHandleChart_value (D : MorseChart 5 2 (by decide) c I g) (hg : Continuous g)
    (w : OpenCore × ClosedCell 3) :
    (actualOpenHandleChart D hg w).val=handlePoint D (interiorHandle w) := rfl

end Poincare4D.ActualOriginalTwoHandleCollapse
