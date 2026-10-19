import Poincare4D.FiniteNormalCharts
import Poincare4D.GeneralZeroGerms

/-! Whole-neighborhood outside coordinates at every actual zero of a finite
normal field. Zero positions follow from literal boundary/hole values; the
ordered derivatives are those of the actual graph and core parametrizations. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.FiniteNormalGerms
open Set Metric Topology
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open GlobalPlumbingPushOff (NormalDisk)
open FiniteKinkCore
open FiniteKinkPorts (Label outerRadius)
open FiniteNormalPushOff
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
  AddCommGroup.toAddCommMonoid
variable {n : ℕ}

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

theorem zero_continuousAt (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hboundary : ∀ z, ‖z‖ = outerRadius n → f z ≠ 0) (z : zeroSet n f) :
    ContinuousAt f (z : Plane) :=
  hf.continuousAt (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr (zero_norm_lt f hboundary z)))

theorem zero_graph_mem_outsideSource (f : Plane → Plane) (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (hboundary : ∀ z, ‖z‖ = outerRadius n → f z ≠ 0) (z : zeroSet n f) :
    graph f z ∈ outsideSource n := by
  refine ⟨⟨zero_norm_lt f hboundary z, fun a => zero_far_holes f w hw hh z a⟩, ?_⟩
  change ‖f z‖ < normalRadius
  rw [z.property.2]
  norm_num [normalRadius]

theorem exists_zero_chart_ball (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (hboundary : ∀ z, ‖z‖ = outerRadius n → f z ≠ 0) (z : zeroSet n f) :
    ∃ ε > 0, ∀ v ∈ ball (z : Plane) ε,
      v ∈ ball (0 : Plane) (outerRadius n) ∧ graph f v ∈ outsideSource n ∧
        (v, (0 : Plane)) ∈ outsideSource n := by
  have hc := zero_continuousAt f hf hboundary z
  have hg : ContinuousAt (graph f) (z : Plane) := continuousAt_id.prodMk hc
  have hm := zero_graph_mem_outsideSource f w hw hh hboundary z
  have hn : (fun v : Plane => (v, (0 : Plane))) ⁻¹' outsideSource n ∈ 𝓝 (z : Plane) := by
    apply (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds
    simpa only [graph, z.property.2, id_eq] using (isOpen_outsideSource n).mem_nhds hm
  have hall : {v : Plane | v ∈ ball (0 : Plane) (outerRadius n) ∧
      graph f v ∈ outsideSource n ∧ (v, (0 : Plane)) ∈ outsideSource n} ∈ 𝓝 (z : Plane) :=
    Filter.inter_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (zero_norm_lt f hboundary z)))
      (Filter.inter_mem (hg.preimage_mem_nhds ((isOpen_outsideSource n).mem_nhds hm)) hn)
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp hall
  exact ⟨ε, hε, hs⟩

def sourceChart (z : Plane) (ε : ℝ)
    (hε : ball z ε ⊆ closedBall (0 : Plane) (outerRadius n)) (v : ball z ε) : SourceDisk n :=
  ⟨v, hε v.property⟩

theorem isOpenEmbedding_sourceChart (z : Plane) (ε : ℝ)
    (hε : ball z ε ⊆ closedBall (0 : Plane) (outerRadius n)) :
    IsOpenEmbedding (sourceChart z ε hε) :=
  (Homeomorph.refl Plane).isOpenEmbedding.restrict hε isOpen_ball

theorem push_outsideChart (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (x : SourceDisk n) (hx : graph f x ∈ outsideSource n) :
    fieldPush sign f hf hb x = outsideChart sign ⟨graph f x, hx⟩ := by
  have ho : x ∈ outerPiece n := (outsideLift ⟨graph f x, hx⟩).1.property
  rw [fieldPush, sectionPush_on_outerPiece sign _ ⟨x, ho⟩]
  rfl

theorem core_outsideChart (sign : Fin n → Bool) (x : SourceDisk n)
    (hx : ((x : Plane), (0 : Plane)) ∈ outsideSource n) :
    coreDisk sign x = outsideChart sign ⟨((x : Plane), 0), hx⟩ := by
  have ho : x ∈ outerPiece n := (outsideLift ⟨((x : Plane), 0), hx⟩).1.property
  rw [core_on_outerPiece sign ⟨x, ho⟩]
  rfl

theorem push_outside_inverse (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (x : SourceDisk n) (hx : graph f x ∈ outsideSource n) :
    (outsideRangeHomeomorph sign).symm
      ⟨fieldPush sign f hf hb x, ⟨⟨graph f x, hx⟩, (push_outsideChart sign f hf hb x hx).symm⟩⟩ =
        ⟨graph f x, hx⟩ := by
  apply (outsideRangeHomeomorph sign).injective
  rw [Homeomorph.apply_symm_apply]
  exact Subtype.ext (push_outsideChart sign f hf hb x hx)

theorem core_outside_inverse (sign : Fin n → Bool) (x : SourceDisk n)
    (hx : ((x : Plane), (0 : Plane)) ∈ outsideSource n) :
    (outsideRangeHomeomorph sign).symm
      ⟨coreDisk sign x, ⟨⟨((x : Plane), 0), hx⟩, (core_outsideChart sign x hx).symm⟩⟩ =
        ⟨((x : Plane), 0), hx⟩ := by
  apply (outsideRangeHomeomorph sign).injective
  rw [Homeomorph.apply_symm_apply]
  exact Subtype.ext (core_outsideChart sign x hx)

theorem exists_zero_outside_germs (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (hboundary : ∀ z, ‖z‖ = outerRadius n → f z ≠ 0) (z : zeroSet n f) :
    ∃ ε > 0, ∃ hε : ball (z : Plane) ε ⊆ closedBall (0 : Plane) (outerRadius n),
      ∀ v : ball (z : Plane) ε,
        ∃ hg : graph f (v : Plane) ∈ outsideSource n,
        ∃ hc : ((v : Plane), (0 : Plane)) ∈ outsideSource n,
          fieldPush sign f hf hb (sourceChart z ε hε v) = outsideChart sign ⟨graph f v, hg⟩ ∧
          coreDisk sign (sourceChart z ε hε v) = outsideChart sign ⟨((v : Plane), 0), hc⟩ := by
  obtain ⟨ε, hp, hs⟩ := exists_zero_chart_ball f hf w hw hh hboundary z
  let hε : ball (z : Plane) ε ⊆ closedBall (0 : Plane) (outerRadius n) :=
    fun v hv => ball_subset_closedBall (hs v hv).1
  refine ⟨ε, hp, hε, ?_⟩
  intro v
  obtain ⟨_, hg, hc⟩ := hs v v.property
  exact ⟨hg, hc, push_outsideChart sign f hf hb _ hg, core_outsideChart sign _ hc⟩

theorem push_eq_constant_on_hole (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (a : Label n) (x : SourceDisk n) (hx : x ∈ holePiece a) :
    fieldPush sign f hf hb x = pushOff sign w x := by
  rw [fieldPush, sectionPush_apply, section_on_hole f hf hb w hh a x hx]

theorem push_holeSourceChart (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius) (w : NormalDisk)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (a : Label n) (v : ball (0 : Plane) normalRadius) :
    fieldPush sign f hf hb (holeSourceChart normalRadius (by norm_num) a v) =
      localChart sign a.1 ⟨GlobalPushOffCoordinates.affineSheet (sign a.1) a.2 w v,
        GlobalPushOffCoordinates.affineSheet_mem_localSource (sign a.1) a.2 w
          (mem_ball_zero_iff.mp v.property)⟩ := by
  have hx : holeSourceChart normalRadius (by norm_num) a v ∈ holePiece a :=
    sourceHolePoint_mem_hole a _
  rw [push_eq_constant_on_hole sign f hf hb w hh a _ hx]
  exact pushOff_holeSourceChart sign a w v

end Poincare4D.FiniteNormalGerms
