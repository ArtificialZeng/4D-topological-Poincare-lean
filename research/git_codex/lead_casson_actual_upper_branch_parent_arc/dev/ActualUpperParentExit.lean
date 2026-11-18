import ActualUpperParentPaste

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Metric Topology ContinuousMap unitInterval
open GlobalSelfPlumbing
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (Stage blockIn)
open SmoothStageLead SSLeafCrossing ParentCollarLead
open ActualExplicitSeam (collar halves)

variable (T : LevelTree) (v : Vertex T 6) (w : BranchVertex T v 1)

private theorem firstParentArc_read_native (t : I) :
    blockIn T 7 6 (by decide) v (firstParentArc T v w t) =
      blockIn T 7 (firstSeam T v w).d (le_of_lt (firstSeam T v w).hd) (firstSeam T v w).parent
        ((halves (firstSeam T v w)).P.G (firstEntryCoord T v w (firstEntryTime T v w t))) := by
  rw [firstParentArc_stage, firstEntryStage_read]
  exact SBA5.R2.glued_parent_eq _ _ (firstEntryCoord_im_nonpos T v w _)

private theorem firstEntryTime_pos {t : I} (ht : t ≠ 0) :
    0 < (firstEntryTime T v w t : ℝ) :=
  mul_pos (firstEntryLength_pos T v w)
    (lt_of_le_of_ne t.property.1 (fun h => ht (Subtype.ext h.symm)))

/-- The parent arc has the native positive-inside depth throughout its noninitial part. -/
theorem firstParentArc_off_parent_boundary {t : I} (ht : t ≠ 0) :
    firstParentArc T v w t ∉ FiniteKinkBoundary.boundarySet (T.sign 6 v) := by
  let p : SBA5.BaseR2.offBlock T 7 6 (by decide) v :=
    ⟨firstParentArc T v w t, firstParentArc_avoids_seams T v w ht⟩
  intro hb
  have hphys := (SBA5.BaseR2.offBlock_boundary T 7 6 (by decide) v p).mpr hb
  change blockIn T 7 6 (by decide) v (firstParentArc T v w t) ∈ PlacementContractR3.physicalBoundary T 7 at hphys
  rw [firstParentArc_stage, firstEntryStage_read] at hphys
  let s := firstSeam T v w
  let q := firstEntryCoord T v w (firstEntryTime T v w t)
  have hq := (crossingSrc_model _ _ (firstEntryCoord_mem T v w (firstEntryTime T v w t))).1
  have hi : q.1.im < 0 := mul_neg_of_neg_of_pos
    (by linarith [(collar s).ε_pos]) (firstEntryTime_pos T v w ht)
  rcases ((collar s).boundary q hq).mp hphys with h | h
  · exact hi.ne h.1
  · exact (not_le_of_gt hi) h.1

/-- The original outside-arc formula, read at the periodic representative near phase 1. -/
theorem firstParentArc_outside_read {t : I} (ht : t ≠ 0) :
    ∃ p : FiniteNormalGerms.outsideSource (T.kinkCount 6 (firstSeam T v w).parent),
      (p.val : Ambient) = ThreeStageSmoothAtlas.parentCoord
        (T.sign 6 (firstSeam T v w).parent) (firstSeam T v w).port
        ((firstEntryCoord T v w (firstEntryTime T v w t)).1 + 1, 0) ∧
      blockIn T 7 6 (by decide) v (firstParentArc T v w t) =
        stageBlockMap T 7 6 (by decide) (firstSeam T v w).parent none p := by
  let s := firstSeam T v w
  let P := (halves s).P
  let u : I := firstEntryTime T v w t
  let q := firstEntryCoord T v w u
  let r : Ambient := (q.1 + 1, 0)
  have hq : q ∈ parentSide s.delta P.ε :=
    ⟨(crossingSrc_model _ _ (firstEntryCoord_mem T v w u)).1, firstEntryCoord_im_nonpos T v w u⟩
  have hr : r ∈ parentSide s.delta P.ε := by
    have he : r.1.im = q.1.im := by simp [r]
    have hn : r.1.im ≤ 0 := he.symm ▸ hq.2
    exact ⟨⟨he.symm ▸ hq.1.1, hq.1.2.1, Or.inl hn⟩, hn⟩
  have hu : 0 < (u : ℝ) := firstEntryTime_pos T v w ht
  have hex : r.1.re = 1 - (u : ℝ) / 8 := by simp [r, q, firstEntryCoord]; ring
  have hix : r.1.im = (-P.ε / 2) * (u : ℝ) := by
    simp only [r, Complex.add_im, Complex.one_im, add_zero]
    rfl
  have hrPhase : r.1.re ∈ Ico (1 / 2) 1 := by
    rw [hex]
    exact ⟨by linarith [u.property.2], by linarith⟩
  have hreg : 0 < regDepth P.lam (-r.1.im) r.2 := by
    unfold regDepth
    apply Real.sqrt_pos_of_pos
    rw [hix]
    have hmul : -P.ε / 2 * (u : ℝ) < 0 :=
      mul_neg_of_neg_of_pos (by linarith [P.ε_pos]) hu
    exact add_pos_of_pos_of_nonneg (pow_pos (neg_pos.mpr hmul) _) (sq_nonneg _)
  obtain ⟨o,ho,he⟩ := P.outside_formula r hr hreg hrPhase.1 hrPhase.2.le
  let z := ThreeStageSmoothAtlas.parentCoord (T.sign 6 s.parent) s.port r
  have hγ : 2 - 2 * r.1.re ∈ Ioc (0 : ℝ) (1 / 4) := by
    rw [hex]
    exact ⟨by linarith, by linarith [u.property.2]⟩
  have hγ' : 2 - 2 * r.1.re ∈ Icc (0 : ℝ) 1 :=
    ⟨hγ.1.le,hγ.2.trans (by norm_num)⟩
  have hb : z.1 = FiniteKinkGeneratorTubes.blockCenter s.port +
      BoundaryPeriodicOutside.gamma (2 - 2 * r.1.re) 0 := rfl
  have hy : portRadius < z.1.im := by
    rw [hb, Complex.add_im, show (FiniteKinkGeneratorTubes.blockCenter s.port).im = 0 by rfl,
      zero_add, BoundaryPeriodicOutside.gamma_core_im]
    have h := mul_pos hγ.1 (sub_pos.mpr (lt_of_le_of_lt hγ.2 (by norm_num : (1:ℝ)/4 < 1)))
    nlinarith [show (0 : ℝ) < portRadius by norm_num [portRadius]]
  have hz : z ∈ FiniteNormalGerms.outsideSource (T.kinkCount 6 s.parent) := by
    change (‖z.1‖ < FiniteKinkPorts.outerRadius _ ∧
      ∀ a : FiniteKinkPorts.Label (T.kinkCount 6 s.parent), portRadius < dist z.1 (FiniteKinkPorts.center a)) ∧
      ‖z.2‖ < normalRadius
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [hb]
      refine (norm_add_le _ _).trans_lt ?_
      rw [FiniteKinkGeneratorTubes.blockCenter, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hk : (s.port : ℝ) < (T.kinkCount 6 s.parent : ℝ) := by exact_mod_cast s.port.isLt
      unfold FiniteKinkPorts.outerRadius
      linarith [BoundaryPeriodicOutside.gamma_core_norm_lt hγ']
    · intro a
      rw [dist_eq_norm]
      have h := Complex.abs_im_le_norm (z.1 - FiniteKinkPorts.center a)
      rw [Complex.sub_im, show (FiniteKinkPorts.center a).im = 0 by rfl,
        sub_zero, abs_of_nonneg (le_of_lt ((show (0:ℝ) < portRadius by norm_num [portRadius]).trans hy))] at h
      exact hy.trans_le h
    · change ‖(normalRadius + r.1.im) • (↑(Circle.exp _) : ℂ)‖ < normalRadius
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_lt]
      have hε : P.ε < normalRadius := by
        have hδ := ExplicitFiniteGeneratorTubes.radius_pos (T.sign s.d s.parent) s.port
        have hs := P.ε_small
        norm_num [normalRadius] at ⊢
        linarith
      have hl : -P.ε < r.1.im := neg_lt_of_abs_lt (by simpa [r] using hq.1.1)
      have hneg : r.1.im < 0 := by rw [hix]; exact mul_neg_of_neg_of_pos (by linarith [P.ε_pos]) hu
      exact ⟨by linarith, by linarith⟩
  refine ⟨⟨z,hz⟩,rfl,?_⟩
  have ho' : FiniteNormalGerms.outsideLift ⟨z,hz⟩ = o :=
    Prod.ext (Subtype.ext (congrArg Prod.fst ho).symm) (Subtype.ext (congrArg Prod.snd ho).symm)
  have hg : P.G q = FiniteKinkPlumbing.outsideInclusion (T.sign s.d s.parent) (FiniteNormalGerms.outsideLift ⟨z,hz⟩) := by
    rw [ho']
    exact (P.periodic q hq).symm.trans he
  rw [firstParentArc_read_native]
  exact congrArg (blockIn T 7 s.d (le_of_lt s.hd) s.parent) hg

/-- Every positive portion, in particular every free exit, lies in the same actual
canonical outside chart of the original depth-six parent block. -/
theorem firstParentArc_common_outside_chart {t : I} (ht : t ≠ 0) :
    blockIn T 7 6 (by decide) v (firstParentArc T v w t) ∈
      (canonChart T 7 6 (by decide) v none).source := by
  obtain ⟨p,_,he⟩ := firstParentArc_outside_read T v w ht
  have hm : blockIn T 7 6 (by decide) v (firstParentArc T v w t) ∈
      (canonChart T 7 6 (by decide) (firstSeam T v w).parent none).source := by
    rw [canonChart_source]
    exact ⟨p,he.symm⟩
  have hc := congrArg (fun a : Vertex T 6 => (canonChart T 7 6 (by decide) a none).source)
    (show (firstSeam T v w).parent = v from w.property)
  rw [← hc]
  exact hm

end Poincare4D.ActualMitosis
