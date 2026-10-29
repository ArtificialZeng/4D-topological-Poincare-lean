import WindowCoordinateCore
import WindowParameterCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalOpenWindows
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop
open ActualOriginalFootProduct ActualOriginalAttachingCollar ActualOriginalFiniteCollars
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (B : CollarBundle X) (c : BundleCollar B)

lemma normalized_window_continuous : ContinuousOn (normalizedWindowChart B) B.P.plumbing.normalForm.chart.source :=
  (outputNormalization B.side).continuous.comp_continuousOn
    B.P.plumbing.normalForm.chart.contMDiffOn.continuousOn

lemma actual_window_ambient_open : IsOpen (openAttachingWindow B c) := by
  let V : Set (ℂ × ℂ) := {v | |‖v.1‖-B.P.plumbing.radius|<c.room.eps ∧
    ‖(centerNormal B.selected.foot).symm v.2‖<c.room.eta}
  have hRad : Continuous (fun v : ℂ × ℂ => |‖v.1‖-B.P.plumbing.radius|) :=
    (continuous_fst.norm.sub continuous_const).abs
  have hNorm : Continuous (fun v : ℂ × ℂ => ‖(centerNormal B.selected.foot).symm v.2‖) :=
    ((centerNormal B.selected.foot).symm.continuous.comp continuous_snd).norm
  have hV : IsOpen V := (isOpen_lt hRad continuous_const).inter (isOpen_lt hNorm continuous_const)
  exact (normalized_window_continuous B).isOpen_inter_preimage
    B.P.plumbing.normalForm.chart.open_source hV

lemma strict_window_embedding : IsEmbedding (strictWindowMap B c) :=
  c.embedding.comp (strictToClosed_embedding c.room.eps c.room.eta)

lemma openWindowParameter_left (p : OpenWindowParameters c.room.eps c.room.eta) :
    openWindowParameter B c (strictWindowMap B c p) (strict_window_map_mem B c p)=p := by
  refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · exact c.circle_recovery (strictToClosed p)
  · exact c.radial_recovery (strictToClosed p)
  · exact c.normal_recovery (strictToClosed p)

/-- A genuine Homeomorph with the explicit coordinate inverse. Its inverse
continuity follows from the independently proved actual embedding, not from an
assumed global coordinate coverage or invariance-of-domain shortcut. -/
def actualWindowHomeomorph : OpenWindowParameters c.room.eps c.room.eta ≃ₜ openAttachingWindow B c where
  toFun p := ⟨strictWindowMap B c p,strict_window_map_mem B c p⟩
  invFun y := openWindowParameter B c y.val y.property
  left_inv p := openWindowParameter_left B c p
  right_inv y := Subtype.ext (openWindowParameter_right B c y.val y.property)
  continuous_toFun := (strict_window_embedding B c).continuous.subtype_mk _
  continuous_invFun := by
    apply (strict_window_embedding B c).continuous_iff.mpr
    have heq : strictWindowMap B c ∘ (fun y : openAttachingWindow B c =>
        openWindowParameter B c y.val y.property)=(fun y : openAttachingWindow B c => y.val) :=
      funext (fun y => openWindowParameter_right B c y.val y.property)
    rw [heq]
    exact continuous_subtype_val

lemma actual_strict_window_open_embedding : IsOpenEmbedding (strictWindowMap B c) := by
  refine ⟨strict_window_embedding B c,?_⟩
  rw [actual_strict_window_range]
  exact actual_window_ambient_open B c

lemma original_core_inside_window : range (bundleCore B)⊆openAttachingWindow B c := by
  rintro y ⟨u,rfl⟩
  let p : OpenWindowParameters c.room.eps c.room.eta :=
    (u,⟨0,⟨neg_lt_zero.mpr c.room.eps_pos,c.room.eps_pos⟩⟩,⟨0,mem_ball_self c.room.eta_pos⟩)
  have heq : strictWindowMap B c p=bundleCore B u := by
    simpa [strictWindowMap,bundleMap,strictToClosed,p,bundleCore] using
      c.zero_core u (strictToClosed p).2.1
  rw [←heq]
  exact strict_window_map_mem B c p

end Poincare4D.ActualOriginalOpenWindows
#print axioms Poincare4D.ActualOriginalOpenWindows.actualWindowHomeomorph
