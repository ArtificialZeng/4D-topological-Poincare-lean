import Poincare4DModern.Core.OAITowerWhitneyBridge4D
import OAI.DifferentialTopology.Handles.StackTowers

/-! Concrete nonempty-index witness for the literal OAI inward-tower
chart type. The root is a genuine smoothly embedded disk, using OAI's
empty-site framed surface constructor. The chart and inward region are
bounded, the attaching germ is the identity, and the interior contains
the origin.

IMPORTANT: the root has genus zero. `Tower.HasLevels` quantifies over
all existing outlets, so its tail is vacuous when there are no outlets.
Thus the witness satisfies the literal four-entry cappingPattern but
does not exhibit a positive-genus root or a four-stage nonempty branch.
Those stronger geometric non-vacuity properties are separate work. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles

/-- Bounded model chart around the unit disk and its full attaching germ. -/
def oaiNonvacuityChartBox : Set complexTwoSpace :=
  {z | ‖z.1‖ < 2 ∧ ‖z.2‖ < 2}

/-- The inward domain in the model chart. -/
def oaiNonvacuityInwardBox : Set complexTwoSpace :=
  {z | ‖z.1‖ < 1 ∧ ‖z.2‖ < 2}

lemma oaiNonvacuityChartBox_open : IsOpen oaiNonvacuityChartBox :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)

lemma oaiNonvacuityInwardBox_open : IsOpen oaiNonvacuityInwardBox :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)

lemma oaiNonvacuityInwardBox_subset :
    oaiNonvacuityInwardBox ⊆ oaiNonvacuityChartBox := by
  intro z hz
  exact ⟨hz.1.trans (by norm_num), hz.2⟩

/-- Literal capping-pattern witness in an actual bounded chart, with a
singleton (not empty) index family. Its tower support is exactly the
closed standard disk and its attaching boundary is the prescribed
identity germ. The last clause records the no-site root explicitly
rather than hiding the tail-vacuity of HasLevels. -/
theorem oaiInwardTower_singleton_nonvacuous :
    ∃ C : Unit → OAIInwardTowerChart complexTwoSpace,
      (∀ k, (C k).V = oaiNonvacuityChartBox) ∧
      (∀ k, (C k).W = oaiNonvacuityChartBox) ∧
      (∀ k, (C k).U = oaiNonvacuityInwardBox) ∧
      (∀ k, (C k).tower.support = zeroSlice closedUnitDisk) ∧
      (∀ k, SameBoundaryGerm (C k).tower.attachingBoundary.chart id) ∧
      (∀ k, (0 : complexTwoSpace) ∈ (C k).tower.interiorSupport) ∧
      Pairwise (fun i j => Disjoint (C i).V (C j).V) ∧
      LocallyFinite (fun k => (C k).V) ∧
      (∀ k, ∃ r : TowerStage .uncapped,
        r.surface.sites.sites = ∅ ∧ (C k).tower = Tower.singleStage r) := by
  obtain ⟨t, hsites, hgerm, himage⟩ :=
    empty_framedSurface (g := id) (DiffeoOn.id (zeroSlice closedUnitDisk))
  let r : TowerStage .uncapped := {
    surface := t
    freeFactorUntwisted := fun i _ => ((t.no_ports hsites).false i).elim
    cap := fun _ => t
    capsHaveNoSites := by intro h; cases h
    boundaryMatches := by intro h; cases h
    disjointCaps := by intro h; cases h
    disjointFromSurface := by intro h; cases h }
  let x := Tower.singleStage r
  have hadm : x.Admissible := Tower.singleStage_ok r
  have hlevels : x.HasLevels Tower.cappingPattern := by
    change (Tower.attach r (fun i => Tower.terminal (r.outletCircle i))).HasLevels
      [.uncapped, .uncapped, .partiallyCapped, .partiallyCapped]
    apply Tower.depth_attach.mpr
    refine ⟨rfl, ?_⟩
    intro i
    exact ((t.no_ports hsites).false i.1).elim
  have hbg : SameBoundaryGerm x.attachingBoundary.chart id := hgerm
  have hsup : x.support = zeroSlice closedUnitDisk := by
    change (Tower.singleStage r).support = _
    rw [Tower.singleStage_W, r.support_of_single_sheet (by decide)]
    change t.image = _
    simpa only [Set.image_id] using himage
  have hb : x.attachingBoundary.support = attachingCircle := by
    change x.attachingBoundary.chart '' attachingCircle = _
    rw [hbg.image_attachingCircle_eq, Set.image_id]
  have hsub : x.interiorSupport ⊆ oaiNonvacuityInwardBox := by
    intro z hz
    change z ∈ x.support \ x.attachingBoundary.support at hz
    rw [hsup, hb] at hz
    have hnorm : ‖z.1‖ ≤ 1 := mem_closedUnitDisk_iff.mp hz.1.1
    have hnormal : z.2 = 0 := hz.1.2
    refine ⟨lt_of_le_of_ne hnorm ?_, by rw [hnormal, norm_zero]; norm_num⟩
    intro h
    exact hz.2 (attachingCircle_iff.mpr ⟨h, hnormal⟩)
  have hinward : InwardBoundary x.attachingBoundary oaiNonvacuityInwardBox := by
    intro z hz
    have hn : ‖z.2‖ < 2 := by
      rw [(attachingCircle_iff.mp hz).2, norm_zero]
      norm_num
    have hnormal : ∀ᶠ y : complexTwoSpace in 𝓝 z, ‖y.2‖ < 2 :=
      (show ContinuousAt (fun y : complexTwoSpace => ‖y.2‖) z from
        continuous_snd.norm.continuousAt).eventually (Iio_mem_nhds hn)
    filter_upwards [hbg.compactOpenNhds hz, hnormal] with y hy hy2
    change x.attachingBoundary.chart y = y at hy
    rw [hy]
    exact ⟨fun h => h.1, fun h => ⟨h, hy2⟩⟩
  have hboundary : MapsTo x.attachingBoundary.chart attachingCircle oaiNonvacuityChartBox := by
    intro z hz
    have heq := hbg.eqOn_attachingCircle hz
    change x.attachingBoundary.chart z = z at heq
    rw [heq]
    obtain ⟨h1, h2⟩ := attachingCircle_iff.mp hz
    exact ⟨by rw [h1]; norm_num, by rw [h2, norm_zero]; norm_num⟩
  let c : OAIInwardTowerChart complexTwoSpace := {
    V := oaiNonvacuityChartBox
    W := oaiNonvacuityChartBox
    U := oaiNonvacuityInwardBox
    chart := Homeomorph.refl _
    openV := oaiNonvacuityChartBox_open
    openW := oaiNonvacuityChartBox_open
    openU := oaiNonvacuityInwardBox_open
    U_sub := oaiNonvacuityInwardBox_subset
    tower := x
    admissible := hadm
    levels := hlevels
    inward := hinward
    interior_sub := hsub
    boundary_sub := hboundary }
  have hzero : (0 : complexTwoSpace) ∈ x.interiorSupport := by
    change (0 : complexTwoSpace) ∈ x.support \ x.attachingBoundary.support
    rw [hsup, hb]
    simp [zeroSlice, closedUnitDisk, attachingCircle_iff]
  refine ⟨fun _ => c, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => hsup, fun _ => hbg, fun _ => hzero, ?_, locallyFinite_of_finite _,
    fun _ => ⟨r, hsites, rfl⟩⟩
  intro i j hij
  exact (hij (Subsingleton.elim i j)).elim

#print axioms oaiInwardTower_singleton_nonvacuous

end Poincare4DModern.Core
