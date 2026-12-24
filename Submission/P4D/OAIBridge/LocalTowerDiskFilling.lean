import Submission.P4D.Port436
import Submission.P4D.OAI.DifferentialTopology.Handles.CommonExterior.Existence
import Submission.P4D.OAI.DifferentialTopology.Handles.DiskFillingCriterion
import Submission.P4D.OAIBridge.NoncompactPasting
import Submission.P4D.OAIBridge.EuclideanCompat
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section

/-! Transport OAI's disk filling to a chart, with an actual open framed neighborhood.
The inward filling domain excludes the attaching circle; the chart domain must contain
both the inward domain and the attaching circle. No compactness of the ambient is needed. -/

open Set Function Filter Topology Metric
open OAI.DifferentialTopology.Handles
noncomputable section
namespace OAIBridge

abbrev ClosedD2 := closedBall (0 : ℂ) 1
abbrev OpenD2 := ball (0 : ℂ) 1

def tubeDomain (ε : ℝ) : Set complexTwoSpace :=
  ball (0 : ℂ) (1 + ε) ×ˢ ball (0 : ℂ) ε

theorem isOpen_tubeDomain (ε : ℝ) : IsOpen (tubeDomain ε) :=
  isOpen_ball.prod isOpen_ball

/-- Compactness of the closed core disk supplies a uniform open product tube. -/
theorem exists_uniform_disk_tube (d : complexTwoSpace ≃ₜ complexTwoSpace)
    {W : Set complexTwoSpace} (hw : IsOpen W)
    (hc : MapsTo (diskMap d) ClosedD2 W) :
    ∃ ε : ℝ, 0 < ε ∧ MapsTo d (tubeDomain ε) W := by
  have hcore : ClosedD2 ×ˢ ({0} : Set ℂ) ⊆ d ⁻¹' W := by
    rintro ⟨z,w⟩ ⟨hz,hw'⟩
    have : w = 0 := hw'
    subst w
    exact hc hz
  obtain ⟨A,B,hAo,hBo,hA,hB,hAB⟩ :=
    generalized_tube_lemma (isCompact_closedBall (0 : ℂ) 1) isCompact_singleton
      (hw.preimage d.continuous) hcore
  obtain ⟨a,ha,hAt⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hAo hA
  rw [thickening_closedBall ha (by norm_num : 0 ≤ (1 : ℝ))] at hAt
  obtain ⟨b,hb,hBb⟩ := Metric.isOpen_iff.mp hBo 0 (hB (by simp))
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro z hz
  exact hAB ⟨hAt (ball_subset_ball (by linarith [min_le_left a b]) hz.1),
    hBb (ball_subset_ball (min_le_right a b) hz.2)⟩

/-- The precise obstruction to using an inward domain as the containing chart. -/
theorem attachingBoundary_notMem_of_inward {g : FramedCircle} {U : Set complexTwoSpace}
    (hu : InwardBoundary g U) {p : complexTwoSpace} (hp : p ∈ attachingCircle) :
    g.chart p ∉ U := by
  have h := (hu p hp).self_of_nhds
  rw [(attachingCircle_iff.mp hp).1] at h
  exact fun hm => (lt_irrefl (1 : ℝ)) (h.mp hm)

theorem closedDisk_mapsTo_of_interior_and_germ
    {d : complexTwoSpace ≃ₜ complexTwoSpace} {g : FramedCircle}
    {U W : Set complexTwoSpace} (hUW : U ⊆ W)
    (hg : SameBoundaryGerm d g.chart) (hi : MapsTo (diskMap d) OpenD2 U)
    (hb : MapsTo g.chart attachingCircle W) :
    MapsTo (diskMap d) ClosedD2 W := by
  intro z hz
  by_cases h : ‖z‖ < 1
  · exact hUW (hi (mem_ball_zero_iff.mpr h))
  · have hp : (z, (0 : ℂ)) ∈ attachingCircle :=
      attachingCircle_iff.mpr ⟨le_antisymm (mem_closedBall_zero_iff.mp hz) (le_of_not_gt h), rfl⟩
    change d (z,0) ∈ W
    rw [hg.eqOn_attachingCircle hp]
    exact hb hp

variable {M : Type*} [TopologicalSpace M] {V : Set M} {W U : Set complexTwoSpace}

/-- A framed, filled disk in a chart. The germ is the exact ambient OAI germ,
not merely agreement of the boundary circle as a set. -/
structure LocalTowerDisk (φ : V ≃ₜ W) (x : Tower) (U : Set complexTwoSpace) where
  ambient : complexTwoSpace ≃ₜ complexTwoSpace
  germ : SameBoundaryGerm ambient x.attachingBoundary.chart
  interior : MapsTo (diskMap ambient) OpenD2 U
  closedCore : MapsTo (diskMap ambient) ClosedD2 W
  radius : ℝ
  radius_pos : 0 < radius
  tubeMaps : MapsTo ambient (tubeDomain radius) W

namespace LocalTowerDisk

variable {φ : V ≃ₜ W} {x : Tower} (D : LocalTowerDisk φ x U)

/-- Open tubular chart, with the original OAI coordinates. -/
def tube (p : tubeDomain D.radius) : M :=
  φ.symm (⟨D.ambient p, D.tubeMaps p.property⟩)

theorem tube_isOpenEmbedding (hv : IsOpen V) :
    IsOpenEmbedding D.tube :=
  (hv.isOpenEmbedding_subtypeVal.comp φ.symm.isOpenEmbedding).comp
    (D.ambient.isOpenEmbedding.restrict D.tubeMaps (isOpen_tubeDomain _))

theorem tube_mem (p : tubeDomain D.radius) : D.tube p ∈ V :=
  (φ.symm (⟨D.ambient p, D.tubeMaps p.property⟩)).property

/-- Filled closed core, with the ambient framing retained by `tube`. -/
def disk (z : ClosedD2) : M := φ.symm (⟨diskMap D.ambient z, D.closedCore z.property⟩)

theorem disk_mem (z : ClosedD2) : D.disk z ∈ V :=
  (φ.symm (⟨diskMap D.ambient z, D.closedCore z.property⟩)).property

theorem disk_isEmbedding [T2Space M] : IsEmbedding D.disk := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  apply Topology.IsClosedEmbedding.isEmbedding
  apply Continuous.isClosedEmbedding
  · exact continuous_subtype_val.comp (φ.symm.continuous.comp
      ((D.ambient.continuous.comp (continuous_id.prodMk continuous_const)).restrict D.closedCore))
  · intro z w he
    apply Subtype.ext
    have h := φ.symm.injective (Subtype.ext he)
    exact congrArg Prod.fst (D.ambient.injective (congrArg Subtype.val h))

/-- The unit closed disk times a unit closed normal disk, rescaled in the normal
coordinate into a strictly smaller tube. It extends into the open chart above. -/
def framedParam (p : ClosedD2 × ClosedD2) : complexTwoSpace :=
  (p.1, (D.radius / 2) • (p.2 : ℂ))

theorem framedParam_mem (p : ClosedD2 × ClosedD2) : D.framedParam p ∈ tubeDomain D.radius := by
  constructor
  · apply mem_ball_zero_iff.mpr
    have h := mem_closedBall_zero_iff.mp p.1.property
    change ‖(p.1 : ℂ)‖ < 1 + D.radius
    linarith [D.radius_pos]
  · apply mem_ball_zero_iff.mpr
    simp only [framedParam, norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos D.radius_pos)]
    have h := mem_closedBall_zero_iff.mp p.2.property
    calc
      D.radius / 2 * ‖(p.2 : ℂ)‖ ≤ D.radius / 2 * 1 :=
        mul_le_mul_of_nonneg_left h (half_pos D.radius_pos).le
      _ < D.radius := by linarith [D.radius_pos]

def framedDisk (p : ClosedD2 × ClosedD2) : M :=
  D.tube ⟨D.framedParam p, D.framedParam_mem p⟩

theorem framedDisk_isEmbedding [T2Space M] (hv : IsOpen V) : IsEmbedding D.framedDisk := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  apply Topology.IsClosedEmbedding.isEmbedding
  apply Continuous.isClosedEmbedding
  · apply (D.tube_isOpenEmbedding hv).continuous.comp
    apply Continuous.subtype_mk
    unfold framedParam
    fun_prop
  · intro p q he
    have h := (D.tube_isOpenEmbedding hv).injective he
    have e := congrArg Subtype.val h
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst e)
    · apply Subtype.ext
      exact smul_right_injective ℂ (ne_of_gt (half_pos D.radius_pos)) (congrArg Prod.snd e)

theorem framedDisk_mem (p : ClosedD2 × ClosedD2) : D.framedDisk p ∈ V := D.tube_mem _

theorem framedDisk_core (z : ClosedD2) :
    D.framedDisk (z, ⟨0, by simp⟩) = D.disk z := by
  unfold framedDisk tube disk
  apply congrArg (fun z : W => (φ.symm z : M))
  apply Subtype.ext
  change D.ambient (D.framedParam (z, ⟨0, by simp⟩)) = D.ambient (z,0)
  simp [framedParam]

/-- Exact boundary germ after transport: wherever the collar and the filling
agree in OAI coordinates, their transported points agree in M. -/
theorem tube_eq_attachingChart_near :
    ∀ᶠ p in 𝓝ˢ attachingCircle, ∀ hp : p ∈ tubeDomain D.radius,
      ∃ hw : x.attachingBoundary.chart p ∈ W,
        D.tube ⟨p,hp⟩ = (φ.symm ⟨x.attachingBoundary.chart p,hw⟩ : M) := by
  filter_upwards [D.germ] with p he hp
  refine ⟨he ▸ D.tubeMaps hp, ?_⟩
  change (φ.symm ⟨D.ambient p, D.tubeMaps hp⟩ : M) = _
  exact congrArg (fun z : W => (φ.symm z : M)) (Subtype.ext (show D.ambient p = x.attachingBoundary.chart p from he))

end LocalTowerDisk

/-- Apply the verified OAI disk filling theorem inside the smaller inward domain,
then transport the whole framed disk through a chart containing the attaching circle. -/
theorem exists_local_flat_disk_of_openEmbedding_tower
    (φ : V ≃ₜ W) (x : Tower) (hw : IsOpen W)
    (ha : x.Admissible) (hl : x.HasLevels Tower.cappingPattern)
    (hu : IsOpen U) (hUW : U ⊆ W)
    (hi : InwardBoundary x.attachingBoundary U) (hs : x.interiorSupport ⊆ U)
    (hb : MapsTo x.attachingBoundary.chart attachingCircle W) :
    Nonempty (LocalTowerDisk φ x U) := by
  obtain ⟨d,hg,hd⟩ := CommonExterior.fill_tower_disk x ha hl U hu hi hs
  have hc := closedDisk_mapsTo_of_interior_and_germ hUW hg hd hb
  obtain ⟨ε,he,ht⟩ := exists_uniform_disk_tube d hw hc
  exact ⟨⟨d,hg,hd,hc,ε,he,ht⟩⟩

/-- Infinite (arbitrary index type) families of filled disks with disjoint,
locally finite framed images, and arbitrary real-valued within-chart control. -/
theorem exists_locallyFinite_disjoint_flat_disks_of_towers
    {ι : Type*} [T2Space M] (V : ι → Set M) (W U : ι → Set complexTwoSpace)
    (φ : ∀ i, V i ≃ₜ W i) (x : ι → Tower)
    (hv : ∀ i, IsOpen (V i)) (hw : ∀ i, IsOpen (W i))
    (hfin : LocallyFinite V) (hdis : Pairwise (Disjoint on V))
    (ha : ∀ i, (x i).Admissible) (hl : ∀ i, (x i).HasLevels Tower.cappingPattern)
    (hu : ∀ i, IsOpen (U i)) (hUW : ∀ i, U i ⊆ W i)
    (hi : ∀ i, InwardBoundary (x i).attachingBoundary (U i))
    (hs : ∀ i, (x i).interiorSupport ⊆ U i)
    (hb : ∀ i, MapsTo (x i).attachingBoundary.chart attachingCircle (W i))
    (r : M → ℝ) (δ : ℝ → ℝ)
    (hc : ∀ i p q, p ∈ V i → q ∈ V i → |r q - r p| ≤ δ (r p)) :
    ∃ D : ∀ i, LocalTowerDisk (φ i) (x i) (U i),
      (∀ i, IsOpenEmbedding (D i).tube ∧ IsEmbedding (D i).disk ∧ IsEmbedding (D i).framedDisk) ∧
      LocallyFinite (fun i => range (D i).framedDisk) ∧
      Pairwise (Disjoint on fun i => range (D i).framedDisk) ∧
      (∀ i p q, |r ((D i).framedDisk q) - r ((D i).framedDisk p)| ≤ δ (r ((D i).framedDisk p))) := by
  let D i := Classical.choice (exists_local_flat_disk_of_openEmbedding_tower (φ i) (x i) (hw i)
    (ha i) (hl i) (hu i) (hUW i) (hi i) (hs i) (hb i))
  have hsub i : range (D i).framedDisk ⊆ V i := by
    rintro _ ⟨p,rfl⟩
    exact (D i).framedDisk_mem p
  exact ⟨D, fun i => ⟨(D i).tube_isOpenEmbedding (hv i), (D i).disk_isEmbedding,
    (D i).framedDisk_isEmbedding (hv i)⟩, hfin.subset hsub,
    fun i j hij => (hdis hij).mono (hsub i) (hsub j),
    fun i p q => hc i _ _ ((D i).framedDisk_mem p) ((D i).framedDisk_mem q)⟩

end OAIBridge

#print axioms OAIBridge.isOpen_tubeDomain
#print axioms OAIBridge.exists_uniform_disk_tube
#print axioms OAIBridge.attachingBoundary_notMem_of_inward
#print axioms OAIBridge.closedDisk_mapsTo_of_interior_and_germ
#print axioms OAIBridge.LocalTowerDisk.tube_isOpenEmbedding
#print axioms OAIBridge.LocalTowerDisk.tube_mem
#print axioms OAIBridge.LocalTowerDisk.disk_isEmbedding
#print axioms OAIBridge.LocalTowerDisk.disk_mem
#print axioms OAIBridge.LocalTowerDisk.framedParam_mem
#print axioms OAIBridge.LocalTowerDisk.framedDisk_isEmbedding
#print axioms OAIBridge.LocalTowerDisk.framedDisk_mem
#print axioms OAIBridge.LocalTowerDisk.framedDisk_core
#print axioms OAIBridge.LocalTowerDisk.tube_eq_attachingChart_near
#print axioms OAIBridge.exists_local_flat_disk_of_openEmbedding_tower
#print axioms OAIBridge.exists_locallyFinite_disjoint_flat_disks_of_towers
