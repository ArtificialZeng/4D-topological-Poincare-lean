import ActualUpperFirstChildComplex
import ActualExplicitSeamAtlas

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Function Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (Stage stageMap blockIn)
open SmoothStageLead SSLeafCrossing
open ActualExplicitSeam (collar)
open InteriorHalfSpace (modelChart)
open GlobalPlumbingInteriorAtlas (ambientEquiv)

variable (T : LevelTree) (v : Vertex T 6)

def firstSeam (w : BranchVertex T v 1) : SeamIndex T 7 :=
  ⟨6, by decide, w.val⟩

variable (w : BranchVertex T v 1)

def firstEntryCoord (t : ℝ) : Ambient :=
  (⟨-t / 8, -(collar (firstSeam T v w)).ε / 2 * t⟩, 0)

theorem firstEntryCoord_mem (t : I) :
    firstEntryCoord T v w t ∈ crossingSrc (collar (firstSeam T v w)) 0 := by
  let C := collar (firstSeam T v w)
  have ht : |(t : ℝ)| ≤ 1 := by simpa [abs_of_nonneg t.property.1] using t.property.2
  change |(-C.ε / 2) * (t : ℝ)| < C.ε ∧ ‖(0 : ℂ)‖ < (firstSeam T v w).delta ∧
    |-(t : ℝ) / 8 - 0| < 1 / 4
  rw [abs_mul, abs_of_nonpos (show -C.ε / 2 ≤ 0 by linarith [C.ε_pos])]
  refine ⟨lt_of_le_of_lt (mul_le_of_le_one_right (by linarith [C.ε_pos]) ht)
      (by linarith [C.ε_pos]), ?_, ?_⟩
  · simpa using C.ε_pos.trans C.ε_lt
  · rw [sub_zero, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith

theorem firstEntryCoord_im_nonpos (t : I) : (firstEntryCoord T v w t).1.im ≤ 0 := by
  change (-(collar (firstSeam T v w)).ε / 2) * (t : ℝ) ≤ 0
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(collar (firstSeam T v w)).ε_pos]) t.property.1

theorem firstEntryCoord_im_neg {t : I} (ht : t ≠ 0) : (firstEntryCoord T v w t).1.im < 0 := by
  change (-(collar (firstSeam T v w)).ε / 2) * (t : ℝ) < 0
  exact mul_neg_of_neg_of_pos (by linarith [(collar (firstSeam T v w)).ε_pos])
    (lt_of_le_of_ne t.property.1 (fun h => ht (Subtype.ext h.symm)))

/-- The actual stage crossing chart, centered at the original positive axis phase. -/
def firstEntryChart : OpenPartialHomeomorph (Stage T 7) H4 :=
  (crossingPatch (collar (firstSeam T v w)) 0).half

theorem firstEntryChart_atlas :
    firstEntryChart T v w ∈ (ActualExplicitSeam.smoothStage T 7).charts.atlas :=
  ActualExplicitSeam.crossing_mem_atlas (firstSeam T v w) 0

/-- The normal-zero parent half of the exact two-sided crossing window. -/
def firstEntryStage : C(I, Stage T 7) := by
  let C := collar (firstSeam T v w)
  let P := crossingPatch C 0
  let f : C(I, P.src) := ⟨fun t => ⟨firstEntryCoord T v w t, firstEntryCoord_mem T v w t⟩,
    (show Continuous (fun t : I => firstEntryCoord T v w t) by
      have h (t : I) : firstEntryCoord T v w t =
          ((-(t : ℝ) / 8 : ℝ) + Complex.ofReal (-C.ε / 2 * (t : ℝ)) * Complex.I, 0) := by
        apply Prod.ext
        · apply Complex.ext <;> simp [firstEntryCoord, C]
        · rfl
      simp only [h]
      fun_prop).subtype_mk _⟩
  exact ⟨fun t => P.map (f t), P.emb.continuous.comp f.continuous⟩

theorem firstEntryStage_read (t : I) :
    firstEntryStage T v w t = (collar (firstSeam T v w)).Γ (firstEntryCoord T v w t) := rfl

theorem firstEntryStage_chart_source (t : I) :
    firstEntryStage T v w t ∈ (firstEntryChart T v w).source := by
  rw [firstEntryChart, crossing_source]
  exact ⟨_, firstEntryCoord_mem T v w t, rfl⟩

theorem firstEntryStage_chart (t : I) :
    firstEntryChart T v w (firstEntryStage T v w t) =
      modelChart (ambientEquiv (firstEntryCoord T v w t)) :=
  (crossingPatch (collar (firstSeam T v w)) 0).half_apply ⟨_, firstEntryCoord_mem T v w t⟩

theorem firstEntryCoord_transverse (t : ℝ) :
    HasDerivAt (fun u => (firstEntryCoord T v w u).1.im)
      (-(collar (firstSeam T v w)).ε / 2) t ∧
      -(collar (firstSeam T v w)).ε / 2 < 0 := by
  constructor
  · change HasDerivAt (fun u => _ * u) _ t
    simpa using (hasDerivAt_id t).const_mul (-(collar (firstSeam T v w)).ε / 2)
  · linarith [(collar (firstSeam T v w)).ε_pos]

theorem firstEntryStage_injective : Injective (firstEntryStage T v w) := by
  intro t u h
  let C := collar (firstSeam T v w)
  have ht := (crossingSrc_model C 0 (firstEntryCoord_mem T v w t)).1
  have hu := (crossingSrc_model C 0 (firstEntryCoord_mem T v w u)).1
  have he := (C.inj _ ht _ hu h).2.1
  apply Subtype.ext
  change (-C.ε / 2) * (u : ℝ) = (-C.ε / 2) * (t : ℝ) at he
  exact (mul_left_cancel₀ (show -C.ε / 2 ≠ 0 by linarith [C.ε_pos]) he).symm

theorem firstEntryStage_avoids_seams {t : I} (ht : t ≠ 0) :
    firstEntryStage T v w t ∉ seamLocus T 7 := by
  intro h
  have q := (collar (firstSeam T v w)).off_seams _
    (crossingSrc_model _ _ (firstEntryCoord_mem T v w t)).1 h
  exact (firstEntryCoord_im_neg T v w ht).ne q.1

theorem firstEntryStage_parent (t : I) :
    firstEntryStage T v w t ∈ range (blockIn T 7 6 (by decide) v) := by
  have h := (collar (firstSeam T v w)).parent _
    (crossingSrc_model _ _ (firstEntryCoord_mem T v w t)).1
    (firstEntryCoord_im_nonpos T v w t)
  change firstEntryStage T v w t ∈ range (blockIn T 7 6 _ (T.children 6 w.val).1) at h
  rw [show (T.children 6 w.val).1 = v from w.property] at h
  exact h

/-- The strict parent half of the crossing chart is open in the actual successor. -/
theorem firstEntryStage_mem_parent_interior {t : I} (ht : t ≠ 0) :
    firstEntryStage T v w t ∈ interior (range (blockIn T 7 6 (by decide) v)) := by
  let C := collar (firstSeam T v w)
  let P := crossingPatch C 0
  let O : Set P.src := {p | (p.val : Ambient).1.im < 0}
  have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
  apply interior_maximal (t := P.map '' O) _ (P.emb.isOpenMap _ hO)
  · exact ⟨⟨_, firstEntryCoord_mem T v w t⟩, firstEntryCoord_im_neg T v w ht, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    have h := C.parent p (crossingSrc_model C 0 p.property).1 (le_of_lt hp)
    change P.map p ∈ range (blockIn T 7 6 _ (T.children 6 w.val).1) at h
    rw [show (T.children 6 w.val).1 = v from w.property] at h
    exact h

theorem firstEntryStage_parent_chart {t : I} (ht : t ≠ 0) :
    let C := collar (firstSeam T v w)
    firstEntryStage T v w t ∈ (C.parentChart 0).source ∧
      (C.parentChart 0 (firstEntryStage T v w t)).val =
        !₂[(C.ε / 2) * (t : ℝ), -(t : ℝ) / 8, 0, 0] := by
  let C := collar (firstSeam T v w)
  let p := firstEntryCoord T v w t
  have hp := crossingSrc_model _ _ (firstEntryCoord_mem T v w t)
  have h : p ∈ parentPiece (firstSeam T v w).delta C.ε ∩ phaseWindow 0 :=
    ⟨⟨hp.1, Or.inl (firstEntryCoord_im_neg T v w ht)⟩, hp.2⟩
  refine ⟨by rw [C.parentChart_source]; exact ⟨p,h,rfl⟩, ?_⟩
  rw [firstEntryStage_read, C.parentChart_apply 0 p h]
  simp [p, firstEntryCoord, neg_div]

private theorem axisMark_phase (n : ℕ) :
    (FiniteOuterCoordinates.circleCoordinate n).symm ((0 : ℝ) : loopCircle) = (axisMark n).1 := by
  apply Subtype.ext
  rw [FiniteOuterCoordinates.circleCoordinate_symm_coe]
  change FiniteKinkPorts.outerRadius n •
    ((AddCircle.homeomorphCircle one_ne_zero ((0 : ℝ) : loopCircle) : Circle) : ℂ) = _
  rw [AddCircle.homeomorphCircle_apply]
  simp [axisMark, Complex.real_smul]

theorem firstEntryStage_zero_mark :
    firstEntryStage T v w 0 = (firstSeam T v w).childMark (axisMark (FirstCount T v w)) := by
  let q := firstEntryCoord T v w 0
  have hq := (crossingSrc_model _ _ (firstEntryCoord_mem T v w 0)).1
  have hi : q.1.im = 0 := by simp [q, firstEntryCoord]
  have hz : ‖q.2‖ ≤ (firstSeam T v w).delta := by
    simpa [q, firstEntryCoord] using (collar (firstSeam T v w)).ε_pos.le.trans
      (collar (firstSeam T v w)).ε_lt.le
  obtain ⟨a, ha, hb, he⟩ := (collar (firstSeam T v w)).seam _ hq hi hz
  have hp : a = axisMark (FirstCount T v w) := by
    apply Prod.ext
    · rw [show (firstEntryCoord T v w (0 : I)).1.re = 0 by simp [firstEntryCoord]] at ha
      exact ha.trans (axisMark_phase _)
    · apply Subtype.ext
      change (a.2 : ℂ) = 0
      simpa [q, firstEntryCoord] using hb
  exact he.trans (congrArg (firstSeam T v w).childMark hp)

private theorem originalAxis_parent_read :
    (firstCollarArc T v w 1).val = (firstSeam T v w).childMark (axisMark (FirstCount T v w)) := by
  let a := axisMark (FirstCount T v w)
  rw [firstCollarArc_one, branchStep_val]
  have hr (p : FiniteKinkPlumbing.Space (T.sign 6 v)) :
      (branchRootHomeomorph T v p).val = blockIn T 6 6 le_rfl v p := rfl
  rw [hr]
  have he : blockIn T 6 6 le_rfl v (firstParentMark T v ⟨w,a⟩) =
      ActualCorrectedFrontier.reparamAttach T 6 w.val a := by
    change ((branchRootHomeomorph T v) ((branchRootHomeomorph T v).symm
      (branchReparamAttach T v 0 w a))).val = _
    rw [Homeomorph.apply_symm_apply]
    rfl
  rw [he]
  let e := FiniteCorrectedOuterMark.markingTwist (T.sign 7 w.val)
  have hfix : e a = a := FiniteCorrectedOuterMark.markingTwist_center _ a.1
  have hs : e.symm a = a := by
    rw [← hfix, Homeomorph.symm_apply_apply]
    exact hfix.symm
  change stageMap T (Nat.le_succ 6) (ActualCorrectedFrontier.attaching T 6 w.val (e.symm a)) = _
  rw [hs]
  exact (ActualCorrectedFrontier.corrected_trace T 6 w.val a).symm

theorem firstEntryStage_zero :
    firstEntryStage T v w 0 = (firstCollarArc T v w 1).val :=
  (firstEntryStage_zero_mark T v w).trans (originalAxis_parent_read T v w).symm

end Poincare4D.ActualMitosis
