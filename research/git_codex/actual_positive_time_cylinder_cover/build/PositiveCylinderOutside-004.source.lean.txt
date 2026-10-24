import PositiveCylinderLocalCompact
import FullLocalArc
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualPositiveTimeCylinderCover
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open GlobalSelfPlumbing (Ambient normalRadius portRadius Plane)
open FiniteKinkPorts (Label center outerRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open ActualThirdCoreTrack (thirdCoreTrack)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (IPlane ICoord JFour)

def circleAt (T : LevelTree) (w : Vertex T 2) (τ : ℝ) :=
  (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm
    (τ : DifferentialGeometry.Topology.loopCircle)

/-- Total notation for the literal original cylinder on its valid parameters. -/
def paramTrack (T : LevelTree) (w : Vertex T 2) (z : ℂ) : ieSet T (T.children 1 w).1 := by
  classical
  exact if h : z.re ∈ I ∧ z.re ≤ t₁ then
    truncC3Map T w (Sum.inr ⟨(⟨z.re,h.1⟩,circleAt T w z.im),h.2⟩)
  else truncC3Map T w (Sum.inr ⟨(0,circleAt T w z.im),by norm_num [t₁]⟩)

theorem paramTrack_eq (T : LevelTree) (w : Vertex T 2) (z : ℂ)
    (ht : z.re ∈ I) (hc : z.re ≤ t₁) :
    paramTrack T w z = truncC3Map T w (Sum.inr ⟨(⟨z.re,ht⟩,circleAt T w z.im),hc⟩) := by
  unfold paramTrack
  rw [dite_eq_left ⟨ht,hc⟩]

def outsideCoord (T : LevelTree) (w : Vertex T 2) (z : ℂ) : Ambient :=
  parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2
    (⟨z.im,-z.re * normalRadius⟩,0)

theorem outsideCoord_smooth (T : LevelTree) (w : Vertex T 2) : ContDiff ℝ ∞ (outsideCoord T w) := by
  apply (contDiff_parentCoord _ _).comp
  have heq : (fun z : ℂ => ((⟨z.im,-z.re * normalRadius⟩ : ℂ),(0:ℂ))) =
      (fun z : ℂ => ((z.im : ℂ) + ((-z.re * normalRadius : ℝ) : ℂ) * Complex.I,(0:ℂ))) := by
    funext z
    apply Prod.ext
    · apply Complex.ext <;> simp
    · rfl
  rw [heq]
  exact ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).add
    ((Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.neg.mul contDiff_const)).mul
      contDiff_const)).prodMk contDiff_const

/-- Closed outside arc, including both endpoints, in original outside coordinates. -/
theorem outside_realization (T : LevelTree) (w : Vertex T 2) (t : I) (τ : ℝ)
    (hτ : τ ∈ Icc (1/2 : ℝ) 1) :
    ∃ o : FiniteKinkPorts.Outside (T.kinkCount 1 (T.children 1 w).1),
      thirdCoreTrack T w t (circleAt T w τ) =
        blockIn T 1 (T.children 1 w).1 (FiniteKinkPlumbing.outsideInclusion (T.sign 1 (T.children 1 w).1) o) ∧
      ((o.1 : ℂ),(o.2 : ℂ)) = outsideCoord T w ⟨(t : ℝ),τ⟩ := by
  obtain ⟨o,ha,hp⟩ := outsideArcFormula_holds (T.kinkCount 1 (T.children 1 w).1)
    (T.sign 1 (T.children 1 w).1) (fun _ => T.kinkCount 2 w) (T.children 1 w).2 τ hτ
    GlobalPlumbingCore.normalZero
  refine ⟨FiniteKinkRetraction.outsideHomotopy (T.kinkCount 1 (T.children 1 w).1) (t,o),?_,?_⟩
  · unfold thirdCoreTrack circleAt
    rw [ha,FiniteKinkRetraction.homotopyFun_outside]
  · have hp' : ((o.1 : ℂ),(o.2 : ℂ)) = parentCoord (T.sign 1 (T.children 1 w).1)
        (T.children 1 w).2 ((τ : ℂ),0) := by
      simpa only [show ((GlobalPlumbingCore.normalZero : closedBall (0 : ℂ) normalRadius) : ℂ) = 0 from rfl,
        smul_zero] using hp
    apply Prod.ext
    · have h := congrArg Prod.fst hp'
      exact h
    · change (1-(t:ℝ)) • (o.2 : ℂ) = _
      have h : (o.2 : ℂ) = (parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 ((τ : ℂ),0)).2 := congrArg Prod.snd hp'
      rw [h]
      simp only [outsideCoord,parentCoord,Complex.ofReal_re,Complex.ofReal_im,add_zero,smul_smul]
      congr 1
      ring

/-- Coordinates have strict outer and normal bounds for positive t. The base
may lie on a port circle; that is intentionally allowed here. -/
theorem outside_bounds (T : LevelTree) (w : Vertex T 2) (t : I) (τ : ℝ)
    (hτ : τ ∈ Icc (1/2 : ℝ) 1) (ht : 0 < (t : ℝ)) :
    ‖(outsideCoord T w ⟨(t : ℝ),τ⟩).1‖ < outerRadius (T.kinkCount 1 (T.children 1 w).1) ∧
    ‖(outsideCoord T w ⟨(t : ℝ),τ⟩).2‖ < normalRadius := by
  constructor
  · have hc := gamma_mem_corridor (arcParam_mem hτ) (by norm_num : |(0:ℝ)| ≤ 1/16)
    exact FiniteKinkGeneratorTubes.translation_norm_lt_outer (T.children 1 w).2 hc
  · change ‖(normalRadius + -(t:ℝ)*normalRadius) • (Circle.exp _ : ℂ)‖ < normalRadius
    rw [norm_smul,Circle.norm_coe,mul_one,Real.norm_of_nonneg]
    · change 1/8 + -(t:ℝ)*(1/8) < (1/8:ℝ)
      linarith
    · have := t.2.2
      norm_num [normalRadius]
      linarith

/-- Any genuine outside point with strict outer/normal bounds has an original
block chart at its exact pair of coordinates, also at a port junction. -/
theorem outside_has_block_chart {n : ℕ} (_sign : Fin n → Bool) (o : FiniteKinkPorts.Outside n)
    (hb : ‖(o.1 : ℂ)‖ < outerRadius n) (hn : ‖(o.2 : ℂ)‖ < normalRadius) :
    ∃ j : Option (Label n), ((o.1 : ℂ),(o.2 : ℂ)) ∈ blockSrc j := by
  classical
  by_cases hf : ∀ a : Label n, portRadius < dist (o.1 : ℂ) (center a)
  · exact ⟨none,⟨⟨hb,hf⟩,hn⟩⟩
  · obtain ⟨a,ha⟩ := not_forall.mp hf
    exact ⟨some a,⟨by norm_num [portRadius] at ha ⊢; linarith,hn⟩⟩

/-- Every available block chart reads the SAME outside point at this coordinate. -/
theorem block_chart_outside {n : ℕ} (sign : Fin n → Bool) (o : FiniteKinkPorts.Outside n)
    (j : Option (Label n)) (h : ((o.1 : ℂ),(o.2 : ℂ)) ∈ blockSrc j) :
    (blockMap sign j ⟨_,h⟩ : FiniteKinkPlumbing.Space sign) = FiniteKinkPlumbing.outsideInclusion sign o := by
  cases j with
  | none => rfl
  | some a =>
    change diskChart sign a ⟨_,h⟩ = _
    have hd : portRadius ≤ dist (o.1 : ℂ) (center a) := by
      have ho := o.1.2.2
      rw [mem_iUnion,not_exists] at ho
      exact not_lt.mp (ho a)
    rw [diskChart_out sign a _ hd]

/-- Genuine source and value for any applicable chart of the closed outside arc. -/
theorem outside_wSrc (T : LevelTree) (w : Vertex T 2) (t : I) (τ : ℝ)
    (hτ : τ ∈ Icc (1/2 : ℝ) 1) (ht : (t : ℝ) < 1)
    (j : Option (Label (T.kinkCount 1 (T.children 1 w).1)))
    (hj : outsideCoord T w ⟨(t:ℝ),τ⟩ ∈ blockSrc j) :
    outsideCoord T w ⟨(t:ℝ),τ⟩ ∈ wSrc T (T.children 1 w).1 j ∧
    gMap T (T.children 1 w).1 j ⟨_,hj⟩ = thirdCoreTrack T w t (circleAt T w τ) := by
  obtain ⟨o,he,hq⟩ := outside_realization T w t τ hτ
  have hv : gMap T (T.children 1 w).1 j ⟨_,hj⟩ = thirdCoreTrack T w t (circleAt T w τ) := by
    rw [he]
    change blockIn T 1 (T.children 1 w).1 (blockMap (T.sign 1 (T.children 1 w).1) j ⟨_,hj⟩).val = _
    apply congrArg (blockIn T 1 (T.children 1 w).1)
    have eq := block_chart_outside (T.sign 1 (T.children 1 w).1) o j (hq ▸ hj)
    simpa only [hq] using eq
  refine ⟨⟨⟨_,hj⟩,?_,rfl⟩,hv⟩
  change gMap T (T.children 1 w).1 j ⟨_,hj⟩ ∉ ThreeStageMeridian.lowSpine T
  rw [hv]
  exact (ActualTruncatedThirdCoreIncidence.track_mem T w t _ ht).2
end Poincare4D.ActualPositiveTimeCylinderCover
