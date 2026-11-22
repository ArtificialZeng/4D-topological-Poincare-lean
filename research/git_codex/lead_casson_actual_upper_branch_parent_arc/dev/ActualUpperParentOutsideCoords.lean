import ActualUpperParentExit

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Function Metric Topology ContinuousMap unitInterval
open GlobalSelfPlumbing
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (Stage blockIn)
open SmoothStageLead
open CassonDesignRealization.ArbitraryTree (nodeBlock isClosedEmbedding_nodeBlock)

variable (T : LevelTree) (v : Vertex T 6) (w : BranchVertex T v 1)

def firstOutsidePhase (t : ℝ) : ℝ := firstEntryLength T v w * t / 4

theorem firstOutsidePhase_pos {t : I} (ht : t ≠ 0) :
    0 < firstOutsidePhase T v w t := by
  have h : (0:ℝ) < t := lt_of_le_of_ne t.property.1 (fun h => ht (Subtype.ext h.symm))
  exact div_pos (mul_pos (firstEntryLength_pos T v w) h) (by norm_num)

theorem firstOutsidePhase_mem (t : I) : firstOutsidePhase T v w t ∈ Icc (0 : ℝ) (1/4) := by
  constructor
  · exact div_nonneg (mul_nonneg (firstEntryLength_pos T v w).le t.2.1) (by norm_num)
  · apply (div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 4))
    exact (mul_le_of_le_one_right (firstEntryLength_pos T v w).le t.2.2).trans
      (firstEntryLength_le_one T v w)

def firstOutsideBase (t : ℝ) : ℂ :=
  FiniteKinkGeneratorTubes.blockCenter (firstPort T v w) +
    BoundaryPeriodicOutside.gamma (firstOutsidePhase T v w t) 0

theorem firstParentArc_native_coords {t : I} (ht : t ≠ 0) :
    ∃ p : FiniteNormalGerms.outsideSource (T.kinkCount 6 v),
      p.val.1 = firstOutsideBase T v w t ∧
      firstParentArc T v w t = FiniteNormalGerms.outsideChart (T.sign 6 v) p := by
  obtain ⟨q,hq,he⟩ := firstParentArc_outside_read T v w ht
  let s := firstSeam T v w
  have hparent : s.parent = v := w.property
  have convert (a b : Vertex T 6) (h : a = b)
      (p : FiniteNormalGerms.outsideSource (T.kinkCount 6 a)) :
      ∃ r : FiniteNormalGerms.outsideSource (T.kinkCount 6 b), r.val = p.val ∧
        stageBlockMap T 7 6 (by decide) a none p =
          blockIn T 7 6 (by decide) b (FiniteNormalGerms.outsideChart (T.sign 6 b) r) := by
    subst b
    exact ⟨p,rfl,rfl⟩
  obtain ⟨p,hp,he'⟩ := convert _ _ hparent q
  refine ⟨p,?_,?_⟩
  · rw [hp, hq]
    change FiniteKinkGeneratorTubes.blockCenter s.port +
      BoundaryPeriodicOutside.gamma
        (2 - 2 * ((firstEntryCoord T v w (firstEntryTime T v w t)).1 + 1).re) 0 = _
    unfold firstOutsideBase
    have hoff : FiniteKinkGeneratorTubes.blockCenter s.port =
        FiniteKinkGeneratorTubes.blockCenter (firstPort T v w) := rfl
    rw [hoff]
    congr 2
    change 2 - 2 * (-((firstEntryLength T v w) * (t : ℝ)) / 8 + 1) =
      firstEntryLength T v w * (t : ℝ) / 4
    ring
  · exact (isClosedEmbedding_nodeBlock T 6 v).injective (congrArg Subtype.val (he.trans he'))

theorem entryOne_ne_zero : (1 : I) ≠ 0 := by
  intro h
  have hh := congrArg (fun t : I => (t : ℝ)) h
  norm_num at hh

def firstOutsideExit : FiniteNormalGerms.outsideSource (T.kinkCount 6 v) :=
  (firstParentArc_native_coords T v w (t := 1) entryOne_ne_zero).choose

theorem firstOutsideExit_read :
    firstParentArc T v w 1 = FiniteNormalGerms.outsideChart (T.sign 6 v) (firstOutsideExit T v w) :=
  (firstParentArc_native_coords T v w (t := 1) entryOne_ne_zero).choose_spec.2

theorem firstOutsideExit_base : (firstOutsideExit T v w).val.1 = firstOutsideBase T v w 1 :=
  (firstParentArc_native_coords T v w (t := 1) entryOne_ne_zero).choose_spec.1

theorem firstOutsideBase_real_slot (t : I) :
    (firstOutsideBase T v w t).re ∈
      Icc (4 * ((firstPort T v w : Fin (T.kinkCount 6 v)) : ℝ))
        (4 * ((firstPort T v w : Fin (T.kinkCount 6 v)) : ℝ) + 1) := by
  let a := firstOutsidePhase T v w t
  have ha := firstOutsidePhase_mem T v w t
  have hgam : 0 ≤ (BoundaryPeriodicOutside.gamma a 0).re :=
    BoundaryPeriodicOutside.gamma_re_nonneg ⟨ha.1,ha.2.trans (by norm_num)⟩ _
  have hs := BoundaryPeriodicOutside.smoothstep_mem
    (show a ∈ Icc (0 : ℝ) 1 from ⟨ha.1,ha.2.trans (by norm_num)⟩)
  have hr := BoundaryPeriodicOutside.gamma_core_re a
  change 4 * (firstPort T v w : ℝ) ≤
      4 * (firstPort T v w : ℝ) + (BoundaryPeriodicOutside.gamma a 0).re ∧ _
  exact ⟨by linarith, by change 4 * (firstPort T v w : ℝ) +
    (BoundaryPeriodicOutside.gamma a 0).re ≤ 4 * (firstPort T v w : ℝ) + 1; linarith [hs.1]⟩

theorem firstOutsideBase_height (t : I) :
    (firstOutsideBase T v w t).im ≤ (7 : ℝ) / 16 := by
  rw [firstOutsideBase, Complex.add_im,
    show (FiniteKinkGeneratorTubes.blockCenter (firstPort T v w)).im = 0 by rfl,
    zero_add, BoundaryPeriodicOutside.gamma_core_im]
  have h := BoundaryPeriodicOutside.hump_le_quarter (firstOutsidePhase T v w t)
  unfold BoundaryPeriodicOutside.hump at h
  norm_num [portRadius]
  linarith

theorem firstOutsideBase_height_pos {t : I} (ht : t ≠ 0) :
    portRadius < (firstOutsideBase T v w t).im := by
  rw [firstOutsideBase, Complex.add_im,
    show (FiniteKinkGeneratorTubes.blockCenter (firstPort T v w)).im = 0 by rfl,
    zero_add, BoundaryPeriodicOutside.gamma_core_im]
  have h := mul_pos (firstOutsidePhase_pos T v w ht)
    (sub_pos.mpr (lt_of_le_of_lt (firstOutsidePhase_mem T v w t).2 (by norm_num : (1:ℝ)/4 < 1)))
  norm_num [portRadius] at *
  nlinarith

theorem firstOutsideBase_re_injective :
    Injective (fun t : I => (firstOutsideBase T v w t).re) := by
  intro t u h
  let a := firstOutsidePhase T v w
  change 4 * (firstPort T v w : ℝ) + (BoundaryPeriodicOutside.gamma (a t) 0).re =
    4 * (firstPort T v w : ℝ) + (BoundaryPeriodicOutside.gamma (a u) 0).re at h
  simp only [BoundaryPeriodicOutside.gamma_core_re] at h
  have hstep : BoundaryPeriodicOutside.smoothstep (a t) =
      BoundaryPeriodicOutside.smoothstep (a u) := by linarith
  have hmem (r : I) : a r ∈ Icc (0 : ℝ) 1 :=
    ⟨(firstOutsidePhase_mem T v w r).1,(firstOutsidePhase_mem T v w r).2.trans (by norm_num)⟩
  have he := BoundaryPeriodicOutside.strictMonoOn_smoothstep.injOn (hmem t) (hmem u) hstep
  apply Subtype.ext
  exact mul_left_cancel₀ (firstEntryLength_pos T v w).ne' (by
    change firstEntryLength T v w * (t : ℝ) / 4 =
      firstEntryLength T v w * (u : ℝ) / 4 at he
    linarith)

theorem firstOutsideBase_re_disjoint {u : BranchVertex T v 1} (hwu : w ≠ u) (s t : I) :
    (firstOutsideBase T v w s).re ≠ (firstOutsideBase T v u t).re := by
  intro h
  have hw := firstOutsideBase_real_slot T v w s
  have hu := firstOutsideBase_real_slot T v u t
  have hj := (firstPort_injective T v).ne hwu
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · have hh : (firstPort T v w : ℝ) + 1 ≤ (firstPort T v u : ℝ) := by
      exact_mod_cast (show (firstPort T v w).val + 1 ≤ (firstPort T v u).val from hlt)
    linarith [hw.2,hu.1]
  · have hh : (firstPort T v u : ℝ) + 1 ≤ (firstPort T v w : ℝ) := by
      exact_mod_cast (show (firstPort T v u).val + 1 ≤ (firstPort T v w).val from hgt)
    linarith [hw.1,hu.2]

end Poincare4D.ActualMitosis
