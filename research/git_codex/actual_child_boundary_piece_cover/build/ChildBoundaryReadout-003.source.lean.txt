import ChildBoundaryPieceCoverTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 400000
namespace Poincare4D.ActualChildBoundaryPieceCover
open Set Metric Function Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open GlobalSelfPlumbing (normalRadius)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open ThreeStageSmoothAtlas
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily FIndex fSrc fMap fVal)
open ActualTruncatedThirdCoreIncidence (truncC3Map truncC3Map_inl)
open ActualC3OutsideTimeZero (outsideSeamIndex)

abbrev R (T : LevelTree) (w : Vertex T 2) : ℝ := FiniteKinkPorts.outerRadius (T.kinkCount 2 w)

theorem radius_four (T : LevelTree) (w : Vertex T 2) : 4 ≤ R T w := by
  unfold R FiniteKinkPorts.outerRadius
  have : (0 : ℝ) ≤ (T.kinkCount 2 w : ℝ) := Nat.cast_nonneg _
  linarith

theorem polar_mem (T : LevelTree) (w : Vertex T 2) (z : ℂ) (h0 : 0 ≤ z.im) (h1 : z.im < 1/16) :
    (R T w - z.im) • eArg z.re ∈ closedBall (0 : ℂ) (R T w) := by
  rw [mem_closedBall_zero_iff, norm_smul, norm_eArg, mul_one,
    Real.norm_of_nonneg (by linarith [radius_four T w])]
  linarith

/-- The exact child-core value, including depth zero. -/
def childPolar (T : LevelTree) (w : Vertex T 2) (z : ℂ) (h0 : 0 ≤ z.im) (h1 : z.im < 1/16) :
    ieSet T (T.children 1 w).1 :=
  truncC3Map T w (Sum.inl ⟨(R T w - z.im) • eArg z.re, polar_mem T w z h0 h1⟩)

/-- Any original outside representative with these coordinates is the original child core. -/
theorem outside_eq_child (T : LevelTree) (w : Vertex T 2) (z : ℂ) (h0 : 0 ≤ z.im) (h1 : z.im < 1/16)
    (a : FiniteKinkPorts.Outside (T.kinkCount 2 w))
    (hb : (a.1 : ℂ) = (R T w - z.im) • eArg z.re) (hn : (a.2 : ℂ) = 0) :
    blockIn T 2 w (FiniteKinkPlumbing.outsideInclusion (T.sign 2 w) a) =
      fVal T (T.children 1 w).1 (childPolar T w z h0 h1) := by
  have hbase := (child_base_mem (T.kinkCount 2 w) (re := z.re) h0 h1).1
  change _ = fVal T _ (truncC3Map T w (Sum.inl _))
  rw [truncC3Map_inl, FiniteKinkCore.core_on_outerPiece _ ⟨⟨_, polar_mem T w z h0 h1⟩, hbase⟩]
  apply congrArg (blockIn T 2 w)
  apply congrArg (FiniteKinkPlumbing.outsideInclusion (T.sign 2 w))
  exact Prod.ext (Subtype.ext hb) (Subtype.ext hn)

def crossIndex (T : LevelTree) (w : Vertex T 2) (c : LCentre T w) : FIndex T (T.children 1 w).1 :=
  Sum.inl (Sum.inl (Sum.inr ⟨⟨w, rfl⟩, c⟩))

def junctionIndex (T : LevelTree) (w : Vertex T 2) (j : Bool) : FIndex T (T.children 1 w).1 :=
  Sum.inl (Sum.inr (⟨w, rfl⟩, j))

theorem cross_child_readout (T : LevelTree) (w : Vertex T 2) (c : LCentre T w) (z : ℂ)
    (hm : (z, 0) ∈ fSrc T (T.children 1 w).1 (crossIndex T w c))
    (h0 : 0 ≤ z.im) (h1 : z.im < 1/16) :
    fMap T (T.children 1 w).1 (crossIndex T w c) ⟨(z, 0), hm⟩ = childPolar T w z h0 h1 := by
  apply Subtype.ext
  apply Subtype.ext
  change crossChart (lcData c) ⟨(z, 0), hm⟩ = _
  rw [crossChart_child _ _ h0]
  exact outside_eq_child T w z h0 h1 _ rfl (by change eArg z.re ^ _ * (_ • (0 : ℂ)) = 0; simp)

theorem junction_child_readout (T : LevelTree) (w : Vertex T 2) (j : Bool) (z : ℂ)
    (hm : (z, 0) ∈ fSrc T (T.children 1 w).1 (junctionIndex T w j))
    (h0 : 0 ≤ z.im) (h1 : z.im < 1/16) :
    fMap T (T.children 1 w).1 (junctionIndex T w j) ⟨(z, 0), hm⟩ = childPolar T w z h0 h1 := by
  apply Subtype.ext
  apply Subtype.ext
  change jChart T w j ⟨(z, 0), hm⟩ = _
  rw [jChart_child _ _ _ _ h0]
  exact outside_eq_child T w z h0 h1 _ rfl (by change eArg z.re ^ _ * (_ • (0 : ℂ)) = 0; simp)

theorem outside_child_readout (T : LevelTree) (w : Vertex T 2) (z : ℂ)
    (hm : (z, 0) ∈ fSrc T (T.children 1 w).1 (outsideSeamIndex T w))
    (h0 : 0 ≤ z.im) (h1 : z.im < 1/16) :
    fMap T (T.children 1 w).1 (outsideSeamIndex T w) ⟨(z, 0), hm⟩ = childPolar T w z h0 h1 := by
  apply Subtype.ext
  apply Subtype.ext
  change seamChart T w ⟨(z, 0), hm⟩ = _
  rw [seamChart_child _ _ _ h0]
  exact outside_eq_child T w z h0 h1 _ rfl (by change eArg z.re ^ _ * (_ • (0 : ℂ)) = 0; simp)

/-- Shift the angle by its integer period to cover the endpoint 1 in the junction at 0. -/
theorem eArg_sub_one (τ : ℝ) : eArg (τ - 1) = eArg τ := by
  rw [← phase_eq_eArg, ← phase_eq_eArg]
  congr 2
  simp

def shift (b : Bool) (z : ℂ) : ℂ := if b then z - 1 else z

theorem shift_im (b : Bool) (z : ℂ) : (shift b z).im = z.im := by cases b <;> simp [shift]
theorem eArg_shift (b : Bool) (z : ℂ) : eArg (shift b z).re = eArg z.re := by
  cases b <;> simp [shift, eArg_sub_one]

theorem childPolar_shift (T : LevelTree) (w : Vertex T 2) (b : Bool) (z : ℂ)
    (h0 : 0 ≤ z.im) (h1 : z.im < 1/16) :
    childPolar T w (shift b z) (by simpa [shift_im] using h0) (by simpa [shift_im] using h1) =
      childPolar T w z h0 h1 := by
  apply congrArg (fun p => truncC3Map T w (Sum.inl p))
  apply Subtype.ext
  simp only [shift_im, eArg_shift]

/-- Every angle of the compact interval, including both junctions and 1, has an ORIGINAL child plane chart. -/
theorem chart_at_angle (T : LevelTree) (w : Vertex T 2) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∃ (b : Bool) (i : FIndex T (T.children 1 w).1),
      (shift b (τ : ℂ), 0) ∈ fSrc T (T.children 1 w).1 i ∧
      ∀ (z : ℂ) (hm : (shift b z, 0) ∈ fSrc T (T.children 1 w).1 i)
        (h0 : 0 ≤ z.im) (h1 : z.im < 1/16),
        fMap T (T.children 1 w).1 i ⟨(shift b z, 0), hm⟩ = childPolar T w z h0 h1 := by
  have hj (b : Bool) (j : Bool) (he : (shift b (τ : ℂ)).re = jTau j) :
      ∃ i : FIndex T (T.children 1 w).1,
        (shift b (τ : ℂ), 0) ∈ fSrc T (T.children 1 w).1 i ∧
        ∀ (z : ℂ) (hm : (shift b z, 0) ∈ fSrc T (T.children 1 w).1 i)
          (h0 : 0 ≤ z.im) (h1 : z.im < 1/16),
          fMap T (T.children 1 w).1 i ⟨(shift b z, 0), hm⟩ = childPolar T w z h0 h1 := by
    refine ⟨junctionIndex T w j, ?_, ?_⟩
    · change |(shift b (τ : ℂ)).re - jTau j| < jEta T w j ∧
        |(shift b (τ : ℂ)).im| < jEta T w j ∧ ‖(0 : ℂ)‖ < seamDelta T w
      simpa [he, shift_im] using And.intro (jEta_pos T w j) (And.intro (jEta_pos T w j) (seamDelta_pos T w))
    · intro z hm h0 h1
      exact (junction_child_readout T w j (shift b z) hm (by simpa only [shift_im] using h0) (by simpa only [shift_im] using h1)).trans
        (childPolar_shift T w b z h0 h1)
  by_cases h0 : τ = 0
  · exact ⟨false, hj false false (by simp [shift, h0, jTau])⟩
  by_cases hh : τ = 1/2
  · exact ⟨false, hj false true (by simp [shift, hh, jTau])⟩
  by_cases h1 : τ = 1
  · exact ⟨true, hj true false (by simp [shift, h1, jTau])⟩
  by_cases hl : τ < 1/2
  · let c : LCentre T w := ⟨(τ, 0), ⟨⟨lt_of_le_of_ne hτ.1 (Ne.symm h0), hl⟩, by simpa using seamDelta_pos T w⟩⟩
    refine ⟨false, crossIndex T w c, ?_, ?_⟩
    · exact centre_mem c
    · intro z hm h0 h1
      exact cross_child_readout T w c z hm h0 h1
  · refine ⟨false, outsideSeamIndex T w, ?_, ?_⟩
    · change 1/2 < (τ : ℂ).re ∧ (τ : ℂ).re < 1 ∧ |(τ : ℂ).im| < seamEps ∧ ‖(0 : ℂ)‖ < seamDelta T w
      simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero, norm_zero]
      exact ⟨lt_of_le_of_ne (le_of_not_gt hl) (Ne.symm hh), lt_of_le_of_ne hτ.2 h1, seamEps_pos, seamDelta_pos T w⟩
    · intro z hm h0 h1
      exact outside_child_readout T w z hm h0 h1
end Poincare4D.ActualChildBoundaryPieceCover
