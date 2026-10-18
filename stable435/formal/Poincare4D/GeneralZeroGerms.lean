import Poincare4D.GeneralNormalSection
import Poincare4D.NormalGraphCoreFrame
import Poincare4D.GlobalPushOffCoordinates

/-! Genuine open source and ambient chart germs at every zero of a general
bounded section. Positions follow from nonzero boundary and hole values.
The ordered derivative determinant is that of the actual normal derivative. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.RegularNormalPushOff
open Set Metric Topology
open GlobalSelfPlumbing GlobalPlumbingCore GlobalPlumbingPushOff GlobalPlumbingInteriorCharts
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

def graph (f : Plane → Plane) (z : Plane) : Ambient := (z, f z)

theorem hasFDerivAt_graph (f : Plane → Plane) (z : Plane) (hd : DifferentiableAt ℝ f z) :
    HasFDerivAt (graph f) ((ContinuousLinearMap.id ℝ Plane).prod (fderiv ℝ f z)) z :=
  (hasFDerivAt_id z).prodMk hd.hasFDerivAt

def outsideDerivativeFrame (f : Plane → Plane) (z : Plane) : Ambient →L[ℝ] Ambient :=
  (fderiv ℝ (graph f) z).coprod (fderiv ℝ (PlumbingPushOffLocalSigns.leftPushOff 0) z)

theorem outsideDerivativeFrame_eq (f : Plane → Plane) (z : Plane) (hd : DifferentiableAt ℝ f z) :
    outsideDerivativeFrame f z = NormalSectionLocalIndices.graphFrame (fderiv ℝ f z) := by
  rw [outsideDerivativeFrame, (hasFDerivAt_graph f z hd).fderiv,
    PlumbingPushOffLocalSigns.fderiv_leftPushOff]
  rfl

theorem det_outsideDerivativeFrame (f : Plane → Plane) (z : Plane) (hd : DifferentiableAt ℝ f z) :
    (outsideDerivativeFrame f z).toLinearMap.det = (fderiv ℝ f z).toLinearMap.det := by
  rw [outsideDerivativeFrame_eq f z hd, NormalSectionLocalIndices.det_graphFrame]

theorem bijective_outsideDerivativeFrame (f : Plane → Plane) (z : Plane)
    (hd : DifferentiableAt ℝ f z) (hr : (fderiv ℝ f z).toLinearMap.det ≠ 0) :
    Function.Bijective (outsideDerivativeFrame f z) := by
  have hu : IsUnit (outsideDerivativeFrame f z).toLinearMap.det :=
    isUnit_iff_ne_zero.mpr (by rw [det_outsideDerivativeFrame f z hd]; exact hr)
  have he := (LinearMap.equivOfIsUnitDet hu).bijective
  convert he using 1
  funext p
  exact (LinearMap.equivOfIsUnitDet_apply hu p).symm

theorem zero_continuousAt (f : Plane → Plane) (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hboundary : ∀ z, ‖z‖ = 3 → f z ≠ 0) (z : zeroSet f) : ContinuousAt f (z : Plane) :=
  hf.continuousAt (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr (zero_norm_lt f hboundary z)))

theorem zero_graph_mem_outsideSource (f : Plane → Plane) (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane))
    (hboundary : ∀ z, ‖z‖ = 3 → f z ≠ 0) (z : zeroSet f) : graph f z ∈ outsideSource := by
  refine ⟨zero_norm_lt f hboundary z, ?_, ?_, ?_⟩
  · simpa [graph, GlobalSelfPlumbing.center] using zero_far_holes f w hw hh z false
  · simpa [graph, GlobalSelfPlumbing.center] using zero_far_holes f w hw hh z true
  · change ‖f z‖ < normalRadius
    rw [z.property.2]
    norm_num [normalRadius]

theorem exists_zero_chart_ball (f : Plane → Plane) (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane))
    (hboundary : ∀ z, ‖z‖ = 3 → f z ≠ 0) (z : zeroSet f) :
    ∃ ε > 0, ∀ v ∈ ball (z : Plane) ε,
      v ∈ ball (0 : Plane) 3 ∧ graph f v ∈ outsideSource ∧ (v, (0 : Plane)) ∈ outsideSource := by
  have hc := zero_continuousAt f hf hboundary z
  have hg : ContinuousAt (graph f) (z : Plane) := continuousAt_id.prodMk hc
  have hm := zero_graph_mem_outsideSource f w hw hh hboundary z
  have hn : (fun v : Plane => (v, (0 : Plane))) ⁻¹' outsideSource ∈ 𝓝 (z : Plane) := by
    apply (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds
    simpa only [graph, z.property.2, id_eq] using isOpen_outsideSource.mem_nhds hm
  have hall : {v : Plane | v ∈ ball (0 : Plane) 3 ∧
      graph f v ∈ outsideSource ∧ (v, (0 : Plane)) ∈ outsideSource} ∈ 𝓝 (z : Plane) :=
    Filter.inter_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (zero_norm_lt f hboundary z)))
      (Filter.inter_mem (hg.preimage_mem_nhds (isOpen_outsideSource.mem_nhds hm)) hn)
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp hall
  exact ⟨ε, hε, hs⟩

def sourceChart (z : Plane) (ε : ℝ) (hε : ball z ε ⊆ closedBall (0 : Plane) 3)
    (v : ball z ε) : SourceDisk := ⟨v, hε v.property⟩

theorem isOpenEmbedding_sourceChart (z : Plane) (ε : ℝ)
    (hε : ball z ε ⊆ closedBall (0 : Plane) 3) : IsOpenEmbedding (sourceChart z ε hε) :=
  (Homeomorph.refl Plane).isOpenEmbedding.restrict hε isOpen_ball

theorem push_outsideChart (negative : Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius)
    (x : SourceDisk) (hx : graph f x ∈ outsideSource) :
    push negative f hf hb x = outsideChart negative ⟨graph f x, hx⟩ := by
  have ho : x ∈ outerPiece := (outsideLift ⟨graph f x, hx⟩).1.property
  rw [push, VariablePlumbingPushOff.sectionPush_on_outerPiece negative _ ⟨x, ho⟩]
  rfl

theorem core_outsideChart (negative : Bool) (x : SourceDisk)
    (hx : ((x : Plane), (0 : Plane)) ∈ outsideSource) :
    core negative x = outsideChart negative ⟨((x : Plane), 0), hx⟩ := by
  have ho : x ∈ outerPiece := (outsideLift ⟨((x : Plane), 0), hx⟩).1.property
  rw [core_on_outerPiece negative ⟨x, ho⟩]
  rfl

def outsideRangeHomeomorph (negative : Bool) : outsideSource ≃ₜ range (outsideChart negative) :=
  (isOpenEmbedding_outsideChart negative).isEmbedding.toHomeomorph

theorem push_outside_inverse (negative : Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius)
    (x : SourceDisk) (hx : graph f x ∈ outsideSource) :
    (outsideRangeHomeomorph negative).symm
      ⟨push negative f hf hb x, ⟨⟨graph f x, hx⟩, (push_outsideChart negative f hf hb x hx).symm⟩⟩ =
        ⟨graph f x, hx⟩ := by
  apply (outsideRangeHomeomorph negative).injective
  rw [Homeomorph.apply_symm_apply]
  exact Subtype.ext (push_outsideChart negative f hf hb x hx)

theorem core_outside_inverse (negative : Bool) (x : SourceDisk)
    (hx : ((x : Plane), (0 : Plane)) ∈ outsideSource) :
    (outsideRangeHomeomorph negative).symm
      ⟨core negative x, ⟨⟨((x : Plane), 0), hx⟩, (core_outsideChart negative x hx).symm⟩⟩ =
        ⟨((x : Plane), 0), hx⟩ := by
  apply (outsideRangeHomeomorph negative).injective
  rw [Homeomorph.apply_symm_apply]
  exact Subtype.ext (core_outsideChart negative x hx)

theorem exists_zero_outside_germs (negative : Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane))
    (hboundary : ∀ z, ‖z‖ = 3 → f z ≠ 0) (z : zeroSet f) :
    ∃ ε > 0, ∃ hε : ball (z : Plane) ε ⊆ closedBall (0 : Plane) 3,
      ∀ v : ball (z : Plane) ε,
        ∃ hg : graph f (v : Plane) ∈ outsideSource,
        ∃ hc : ((v : Plane), (0 : Plane)) ∈ outsideSource,
          push negative f hf hb (sourceChart z ε hε v) = outsideChart negative ⟨graph f v, hg⟩ ∧
          core negative (sourceChart z ε hε v) = outsideChart negative ⟨((v : Plane), 0), hc⟩ := by
  obtain ⟨ε, hp, hs⟩ := exists_zero_chart_ball f hf w hw hh hboundary z
  let hε : ball (z : Plane) ε ⊆ closedBall (0 : Plane) 3 := fun v hv => ball_subset_closedBall (hs v hv).1
  refine ⟨ε, hp, hε, ?_⟩
  intro v
  obtain ⟨_, hg, hc⟩ := hs v v.property
  exact ⟨hg, hc, push_outsideChart negative f hf hb _ hg, core_outsideChart negative _ hc⟩

theorem push_eq_constant_on_hole (negative : Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane))
    (b : Bool) (x : SourceDisk) (hx : x ∈ holePiece b) : push negative f hf hb x = pushOff negative w x := by
  rw [push, VariablePlumbingPushOff.sectionPush_apply, section_on_hole f hf hb w hh b x hx]

theorem push_hole_sourceChart (negative : Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) 3))
    (hb : ∀ z ∈ closedBall (0 : Plane) 3, ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hh : ∀ b z, dist z (GlobalSelfPlumbing.center b) ≤ portRadius → f z = (w : Plane))
    (b : Bool) (v : ball (0 : Plane) normalRadius) :
    push negative f hf hb (GlobalPushOffCoordinates.sourceChart normalRadius (by norm_num) b v) =
      localChart negative ⟨GlobalPushOffCoordinates.affineSheet negative b w v,
        GlobalPushOffCoordinates.affineSheet_mem_localSource negative b w (mem_ball_zero_iff.mp v.property)⟩ := by
  have hx : GlobalPushOffCoordinates.sourceChart normalRadius (by norm_num) b v ∈ holePiece b :=
    sourceHolePoint_mem_hole b _
  rw [push_eq_constant_on_hole negative f hf hb w hh b _ hx]
  exact GlobalPushOffCoordinates.pushOff_sourceChart negative b w v

end Poincare4D.RegularNormalPushOff
