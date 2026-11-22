import R3CRadialTrack
import GPLRow3FaceRim
import SeamQuotient

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.Row34R3
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex)
open PlacementContractR3
open Thm51Rows34
open GlobalSelfPlumbing (normalRadius portRadius)
open CassonDesignRealization.ArbitraryTree (nodeBlock disjoint_regions region_nested block)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected
  (adjacent_block_equal_iff levelSet block_not_mem_two_levels antitone_levelSet)

private theorem shallower_block_misses {Q : LevelTree} {d e : ℕ} (hde : e < d)
    (v : Vertex Q d) (p : Block (Q.sign d v)) (w : Vertex Q e) (q : Block (Q.sign e w))
    (hin : p ∉ range (FiniteCorrectedOuterMark.correctedMark (Q.sign d v))) :
    nodeBlock Q e w q ≠ nodeBlock Q d v p := by
  intro heq
  by_cases h : d = e + 1
  · subst d
    by_cases hw : w = (Q.children e v).1
    · subst w
      obtain ⟨z, _, hz⟩ := (adjacent_block_equal_iff Q e v q p).mp heq
      exact hin ⟨z, hz.symm⟩
    · exact disjoint_left.mp (disjoint_regions Q e hw)
        ⟨block (Q.sign e w) q, rfl⟩
        (region_nested Q e v ⟨block (Q.sign (e+1) v) p, heq.symm⟩)
  · have hm := antitone_levelSet Q (by omega : e + 2 ≤ d)
      (mem_iUnion.mpr ⟨v, ⟨block (Q.sign d v) p, rfl⟩⟩ : nodeBlock Q d v p ∈ levelSet Q d)
    exact block_not_mem_two_levels Q e w q (heq ▸ hm)

private def torusBlockPoint {Q : LevelTree} {d : ℕ} (a : PortIndex Q d) (p : S1 × S1) :
    Block (Q.sign d a.1) :=
  FiniteKinkPlumbing.localInclusion (Q.sign d a.1) a.2 (torusPatch (Q.sign d a.1 a.2) p)

private theorem torusBlockPoint_off_mark {Q : LevelTree} {d : ℕ} (a : PortIndex Q d) (p : S1 × S1) :
    torusBlockPoint a p ∉ range (FiniteCorrectedOuterMark.correctedMark (Q.sign d a.1)) := by
  rw [FiniteCorrectedOuterMark.range_correctedMark]
  rintro ⟨x, hx⟩
  exact row3Rim_not_blockOutside (Q.sign d a.1) a.2 p.1 p.2 ⟨_, hx⟩

private theorem torusBlockPoint_on_boundary {Q : LevelTree} {d : ℕ}
    (a : PortIndex Q d) (p : S1 × S1) :
    torusBlockPoint a p ∈ FiniteKinkBoundary.boundarySet (Q.sign d a.1) := by
  apply (FiniteKinkBoundary.localInclusion_mem_iff _ _ _).2
  change ¬ (‖(KinkyPlumbing.closedRealization _ (by norm_num : normalRadius ≤ portRadius)
      (torusPatch (Q.sign d a.1 a.2) p)).1‖ < normalRadius ∨
    ‖(KinkyPlumbing.closedRealization _ (by norm_num : normalRadius ≤ portRadius)
      (torusPatch (Q.sign d a.1 a.2) p)).2‖ < normalRadius)
  rw [torusPatch_realization]
  have hu := mem_sphere_zero_iff_norm.mp p.1.property
  have hv := mem_sphere_zero_iff_norm.mp p.2.property
  change ¬ (‖normalRadius • (p.1 : ℂ)‖ < normalRadius ∨
    ‖ThreeStageMeridian.faceRadius • (p.2 : ℂ)‖ < normalRadius)
  rw [norm_smul, norm_smul, hu, hv, mul_one, mul_one]
  norm_num [ThreeStageMeridian.faceRadius, BoundaryPeriodicLocal.gap, normalRadius]

private theorem last_block_mem_physicalBoundary {Q : LevelTree} {m : ℕ} (v : Vertex Q m)
    (p : Block (Q.sign m v)) (hb : p ∈ FiniteKinkBoundary.boundarySet (Q.sign m v))
    (hin : p ∉ range (FiniteCorrectedOuterMark.correctedMark (Q.sign m v))) :
    blockIn Q m m le_rfl v p ∈ physicalBoundary Q m := by
  refine ⟨mem_iUnion.mpr ⟨Fin.last m, mem_iUnion.mpr ⟨v, ⟨p, hb, rfl⟩⟩⟩, ?_⟩
  intro h
  obtain ⟨e, he⟩ := mem_iUnion.mp h
  obtain ⟨b, hb⟩ := mem_iUnion.mp he
  obtain ⟨z, hz⟩ := hb
  exact shallower_block_misses e.isLt v p b.1 _ hin (congrArg Subtype.val hz)

/-- On the last visible block the named torus lies in the physical boundary.
Every open seam of the finite stage has a strictly shallower parent block. -/
theorem last_torus_physicalBoundary (Q : LevelTree) (m : ℕ) (a : PortIndex Q m) (p : S1 × S1) :
    distinguishedTorus Q m m le_rfl a.1 a.2 p ∈ physicalBoundary Q m :=
  last_block_mem_physicalBoundary a.1 _ (torusBlockPoint_on_boundary a p)
    (torusBlockPoint_off_mark a p)

theorem last_generator_physicalBoundary (Q : LevelTree) (m : ℕ) (a : PortIndex Q m)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (FiniteBranchingPlumbingTower.childCount Q m a))) :
    blockIn Q m m le_rfl a.1 (generatorCircle Q m a z) ∈ physicalBoundary Q m := by
  let count := fun k => FiniteBranchingPlumbingTower.childCount Q m ⟨a.1,k⟩
  let p : FiniteKinkPorts.OuterTorus (count a.2) := (z,GlobalPlumbingCore.normalZero)
  apply last_block_mem_physicalBoundary
  · exact CoreFramedTubeBridge.explicitAttachMap_mem_boundary _ _ _ p
  · rintro ⟨w,hw⟩
    exact ThreeStageSmoothAtlas.explicitAttachMap_ne_correctedMark _ _ _ p w hw.symm

theorem last_torus_avoids_rootMark (Q : LevelTree) (m : ℕ) (hm : 0 < m)
    (a : PortIndex Q m) (p : S1 × S1) :
    distinguishedTorus Q m m le_rfl a.1 a.2 p ∉ range (rootMark Q m) := by
  rintro ⟨z, hz⟩
  exact shallower_block_misses hm a.1 (torusBlockPoint a p) (FiniteBranchingPlumbingTower.rootVertex Q) _
    (torusBlockPoint_off_mark a p) (congrArg Subtype.val hz)

theorem last_torus_avoids_innerTower {Q T : LevelTree} (I : InternalTower Q 3 T 3)
    (a : PortIndex Q 3) (p : S1 × S1) :
    distinguishedTorus Q 3 3 le_rfl a.1 a.2 p ∉ range I.into := by
  intro h
  apply last_torus_avoids_rootMark Q 3 (by decide) a p
  rw [← I.boundary_meet]
  exact ⟨h, last_torus_physicalBoundary Q 3 a p⟩

private def rescaleTime (δ : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1) : C(unitInterval,unitInterval) :=
  ⟨fun t => ⟨δ * (t : ℝ), mul_nonneg hd.le (unitInterval.nonneg t),
    (mul_le_of_le_one_right hd.le (unitInterval.le_one t)).trans hd'⟩,
    (continuous_const.mul continuous_subtype_val).subtype_mk _⟩

private theorem rescaleTime_embedding {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    IsEmbedding (rescaleTime δ hd hd') :=
  ((rescaleTime δ hd hd').continuous.isClosedEmbedding
    (fun _ _ h => Subtype.ext (mul_left_cancel₀ hd.ne' (congrArg Subtype.val h)))).isEmbedding

/-- A genuine inward torus track in the exact collar of every internal stage-four tower.
This is the topological torus input of both clean-collar records. -/
def actualCollarTorusPush {Q T : LevelTree} (S : SmoothStage Q 3) (I : InternalTower Q 3 T 3)
    (a : PortIndex Q 3) : CollarTorusPush I (distinguishedTorus Q 3 3 le_rfl a.1 a.2) := by
  let hhalf : 0 < (1 / 2 : ℝ) := by norm_num
  let hhalf' : (1 / 2 : ℝ) < 1 := by norm_num
  let f := radialTorusTrack Q 3 3 le_rfl a hhalf hhalf'
  let V : Set (unitInterval × (S1 × S1)) := f ⁻¹' (range I.into)ᶜ
  have hV : IsOpen V := (isCompact_range I.into.continuous).isClosed.isOpen_compl.preimage f.continuous
  have hf : ({0} : Set unitInterval) ×ˢ (univ : Set (S1 × S1)) ⊆ V := by
    rintro ⟨t,p⟩ ⟨ht,_⟩
    have ht' : t = 0 := ht
    subst t
    change f (0,p) ∉ range I.into
    rw [radialTorusTrack_initial]
    exact last_torus_avoids_innerTower I a p
  let rooms := generalized_tube_lemma isCompact_singleton isCompact_univ hV hf
  let U := rooms.choose
  let W := rooms.choose_spec.choose
  have hU : IsOpen U := rooms.choose_spec.choose_spec.1
  have h0 : (0 : unitInterval) ∈ U := rooms.choose_spec.choose_spec.2.2.1 (mem_singleton 0)
  have hall : (univ : Set (S1 × S1)) ⊆ W := rooms.choose_spec.choose_spec.2.2.2.1
  have hug : U ×ˢ W ⊆ V := rooms.choose_spec.choose_spec.2.2.2.2
  let width := Metric.isOpen_iff.mp hU 0 h0
  let r := width.choose
  have hr : 0 < r := width.choose_spec.1
  have hball : ball (0 : unitInterval) r ⊆ U := width.choose_spec.2
  let δ := min (r / 2) 1
  have hδ : 0 < δ := lt_min (by linarith) zero_lt_one
  have hδ' : δ ≤ 1 := min_le_right _ _
  let k := rescaleTime δ hδ hδ'
  let K : C(unitInterval × (S1 × S1), unitInterval × (S1 × S1)) :=
    ⟨fun q => (k q.1,q.2), (k.continuous.comp continuous_fst).prodMk continuous_snd⟩
  have hfemb : IsEmbedding f := radialTorusTrack_embedding Q 3 3 le_rfl a hhalf hhalf'
  have hKemb : IsEmbedding K := (rescaleTime_embedding hδ hδ').prodMap IsEmbedding.id
  refine {
    track := f.comp K
    embedding := hfemb.comp hKemb
    initial := ?_
    in_collar := ?_
    off_boundary := ?_ }
  · intro p
    have hzero : k 0 = 0 := by
      apply Subtype.ext
      change δ * 0 = 0
      exact mul_zero _
    change f (k 0,p) = _
    rw [hzero, radialTorusTrack_initial]
  · rintro _ ⟨⟨t,p⟩,rfl⟩
    have hk : k t ∈ ball (0 : unitInterval) r := by
      have hb := mul_le_of_le_one_right hδ.le (unitInterval.le_one t)
      change |δ * (t : ℝ) - (0 : ℝ)| < r
      rw [sub_zero, abs_of_nonneg (mul_nonneg hδ.le (unitInterval.nonneg t))]
      have hδr : δ ≤ r / 2 := min_le_left _ _
      linarith
    have hm := hug (show (k t,p) ∈ U ×ˢ W from ⟨hball hk, hall (mem_univ p)⟩)
    exact Or.inl hm
  · intro t ht p
    exact radialTorusTrack_off_boundary Q 3 3 le_rfl a S hhalf hhalf' (k t) (mul_pos hδ ht) p

end Poincare4D.Row34R3
