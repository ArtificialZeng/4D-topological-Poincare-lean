import ThinCollarCollapseTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualNativeCellCollapse
open Set Function Metric Topology unitInterval
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualDoublePointPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalClosedMixedPairs ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars ActualOriginalAttachingCollar
open ActualOriginalFootProduct ActualOriginalPlumbingNormalLoop ActualOriginalAnnularNormalTransition
open ActualOriginalResidualPlumbingOverlap ActualOriginalTubeWindows
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]


omit [T2Space X] [IsManifold JFour ∞ X] in
lemma dominant_wedge_open (side : Bool) : IsOpen (dominantWedge side) := by
  cases side
  · exact isOpen_lt (continuous_const.mul continuous_snd.norm) continuous_fst.norm
  · exact isOpen_lt (continuous_const.mul continuous_fst.norm) continuous_snd.norm

lemma bundle_core_dominant (B : CollarBundle X) (u : Circle) :
    B.P.plumbing.normalForm.chart (bundleCore B u)∈dominantWedge B.side := by
  rw [bundle_core_chart]
  have hn : ‖B.P.plumbing.radius*(u:ℂ)‖=B.P.plumbing.radius := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos B.P.plumbing.radius_pos,Circle.norm_coe,mul_one]
  cases hb : B.side <;> simpa [dominantWedge,axisValue,hb,hn] using B.P.plumbing.radius_pos.ne'

theorem dominant_controlled_shrink (B : CollarBundle X) (V : Set X)
    (hV : IsOpen V) (hCore : range (bundleCore B)⊆V) :
    ∃ L : ControlledCollarShrink B V,
      ∀ p,B.P.plumbing.normalForm.chart
        (bundleMap B L.collar.room.eps L.collar.room.eta p)∈dominantWedge B.side := by
  let e := B.P.plumbing.normalForm.chart
  let Q := e.source∩e ⁻¹' dominantWedge B.side
  have hQ : IsOpen Q := e.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage e.open_source (dominant_wedge_open B.side)
  have hCoreQ : range (bundleCore B)⊆V∩Q := by
    rintro z ⟨u,rfl⟩
    exact ⟨hCore ⟨u,rfl⟩,mixedCell_chart_source B.P (bundle_core_cell B ⟨u,rfl⟩),bundle_core_dominant B u⟩
  obtain ⟨R⟩ := produce_controlled_collar_shrink B (V∩Q) (hV.inter hQ) hCoreQ
  let L : ControlledCollarShrink B V := {
    collar := R.collar,eps_lt := R.eps_lt,eta_lt := R.eta_lt,
    agreement := R.agreement,image_in := fun p hp => (R.image_in hp).1 }
  exact ⟨L,fun p => (R.image_in (mem_univ p)).2.2⟩

lemma collar_chart_source (B : CollarBundle X)
    (c : TwoSidedAttachingCollar B.P B.selected.annular B.selected.foot
      B.selected.product B.selected.cell B.selected.overlap)
    (p : CollarParameters c.room.eps c.room.eta) :
    bundleMap B c.room.eps c.room.eta p∈B.P.plumbing.normalForm.chart.source :=
  B.selected.foot.room.image_chart (B.selected.product.K_maps (c.room.source_domain p))

lemma collar_normal_scale_continuous (eps eta : ℝ) :
    Continuous (fun q : I × CollarParameters eps eta => normalScale q.1 q.2) := by
  unfold normalScale
  fun_prop

lemma collar_interior_cut (B : CollarBundle X)
    (c : TwoSidedAttachingCollar B.P B.selected.annular B.selected.foot
      B.selected.product B.selected.cell B.selected.overlap)
    (p : CollarParameters c.room.eps c.room.eta) :
    bundleMap B c.room.eps c.room.eta p∈interior (mixedCell B.P) ↔ (p.2.1:ℝ)<0 := by
  constructor
  · intro hi
    have hc := (c.cell_iff p).mp (interior_subset hi)
    have hf : (p.2.1:ℝ)≠0 := by
      intro h0
      exact (mem_interior_iff_notMem_frontier (interior_subset hi)).mp hi ((c.frontier_iff p).mpr h0)
    exact lt_of_le_of_ne hc hf
  · intro ht
    have hc := (c.cell_iff p).mpr ht.le
    apply (mem_interior_iff_notMem_frontier hc).mpr
    intro hf
    exact ht.ne ((c.frontier_iff p).mp hf)

end Poincare4D.ActualNativeCellCollapse
#print axioms Poincare4D.ActualNativeCellCollapse.dominant_controlled_shrink
