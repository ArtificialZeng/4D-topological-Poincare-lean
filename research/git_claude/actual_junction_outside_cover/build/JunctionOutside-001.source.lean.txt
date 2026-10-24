import JunctionOutsideTarget

/-! # CL-RESUME-JUNCTION-OUTSIDE-COVER: the proof

1. **Physical exactness (`physical`).**
   - `outsideArcFormula_holds` on the CLOSED arc `[1/2, 1]` at `outsideLift j τ` with normal `0`. At the left junction
     the circle point is moved back by the actual equality `(τ + 1 : loopCircle) = τ`.
   - Then `thirdCoreTrack` unfolded, and `homotopyFun_outside`, which keeps the base and scales the normal by `1 - t`.
2. **Junction chart readout (`chart_readout`).** At `Q = (τ - i t/8, 0)` (`Im ≤ 0`, so `t = 0` is included):
   - `jWC_out` gives weight `1` on the outside half INCLUDING equality, so the polar point is the outside collar `jOut`;
   - `jChart_parent` (valid for `Im ≤ 0`) gives the closed port disk point `cdisk`;
   - it is the OUTSIDE point by `cdisk_out`. The radius `≥ portRadius` comes from `parent_base_free` strictly inside the
     arc, and at the endpoint from `jz_slice_norm`, because the outside radius does not depend on `Im`;
   - `jDisk_jOut` identifies the parent coordinates `parentCoord (Q + jLift j)`, which are exactly the reduced physical
     point of 1.
3. **Cover.** On the compact outside half-rectangle `K`, `g z = (z, 0)` lands in the junction `fSrc = jSW`. My
   `ieChartCompactPieceCoverTarget_holds` (`235b98763`) gives finitely many global smooth pieces equal to `fMap` there,
   hence to the literal value by 2. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualJunctionOutsideCover
open Set Metric Function Topology unitInterval
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open FiniteKinkPorts (center)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open ThreeStageSmoothAtlas
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily FIndex fSrc fMap fVal)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualTruncatedThirdCoreIncidence (truncC3Map truncC3Map_inr t₁)

theorem junctionQ_eq (t τ : ℝ) : junctionQ t τ = ((τ : ℂ) - Complex.I * (t : ℂ) / 8, 0) := by
  apply Prod.ext
  · apply Complex.ext <;> simp [junctionQ]
    ring
  · rfl

/-- **The left junction's actual circle equality.** -/
theorem loop_left (τ : ℝ) : ((outsideLift false τ : ℝ) : loopCircle) = (τ : loopCircle) := by
  simp only [outsideLift, Bool.false_eq_true, ↓reduceIte]
  exact AddCircle.coe_add_period 1 τ

theorem loop_lift_any (j : Bool) (τ : ℝ) : ((outsideLift j τ : ℝ) : loopCircle) = (τ : loopCircle) := by
  cases j
  · exact loop_left τ
  · rfl

/-- The outside half lands in the CLOSED outside arc. -/
theorem lift_mem (j : Bool) {δ τ : ℝ} (hδ : δ ≤ 1/2) (h1 : |τ - jTau j| ≤ δ) (h2 : jSide j * (τ - jTau j) ≤ 0) :
    outsideLift j τ ∈ Icc (1/2 : ℝ) 1 := by
  have hb := abs_le.mp h1
  cases j
  · simp only [outsideLift, jSide, jTau, Bool.false_eq_true, ↓reduceIte] at h2 hb ⊢
    constructor <;> linarith [hb.1, hb.2]
  · simp only [outsideLift, jSide, jTau, ↓reduceIte] at h2 hb ⊢
    constructor <;> linarith [hb.1, hb.2]

theorem lift_re (j : Bool) (t τ : ℝ) : (junctionQ t τ + jLift j).1.re = outsideLift j τ := by
  cases j <;> simp [junctionQ, jLift, outsideLift]

/-- The parent coordinates of the lifted chart parameter are the reduced physical point. -/
theorem parent_lift {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (j : Bool) (t τ : ℝ) :
    parentCoord sign k (junctionQ t τ + jLift j) =
      ((parentCoord sign k (((outsideLift j τ : ℝ) : ℂ), 0)).1,
       (1 - t) • (parentCoord sign k (((outsideLift j τ : ℝ) : ℂ), 0)).2) := by
  have hre := lift_re j t τ
  have him : (junctionQ t τ + jLift j).1.im = -t / 8 := by cases j <;> simp [junctionQ, jLift]
  have h2 : (junctionQ t τ + jLift j).2 = 0 := by cases j <;> simp [junctionQ, jLift]
  apply Prod.ext
  · simp only [parentCoord, hre, h2, Complex.ofReal_re]
  · simp only [parentCoord, hre, h2, him, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
      Complex.zero_im, add_zero, smul_smul]
    congr 1
    norm_num [normalRadius]
    ring

/-- **Physical exactness**: the ORIGINAL outside point with the reduced normal, `t = 0` included. -/
theorem physical (T : LevelTree) (w : Vertex T 2) (j : Bool) (t : I) (τ : ℝ)
    (hl : outsideLift j τ ∈ Icc (1/2 : ℝ) 1) (ht : (t : ℝ) ≤ t₁) :
    ∃ o : FiniteKinkPorts.Outside (T.kinkCount 1 (T.children 1 w).1),
      fVal T (T.children 1 w).1 (truncC3Map T w (Sum.inr ⟨(t,
        (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle)), ht⟩)) =
        blockIn T 1 (T.children 1 w).1 (FiniteKinkPlumbing.outsideInclusion (T.sign 1 (T.children 1 w).1) o) ∧
      ((o.1 : ℂ), (o.2 : ℂ)) =
        ((parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 (((outsideLift j τ : ℝ) : ℂ), 0)).1,
         (1 - (t : ℝ)) •
          (parentCoord (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 (((outsideLift j τ : ℝ) : ℂ), 0)).2) := by
  obtain ⟨o, hatt, hpc⟩ := outsideArcFormula_holds (T.kinkCount 1 (T.children 1 w).1)
    (T.sign 1 (T.children 1 w).1) (fun _ => T.kinkCount 2 w) (T.children 1 w).2 (outsideLift j τ) hl
    GlobalPlumbingCore.normalZero
  rw [loop_lift_any j τ] at hatt
  have hz : ((GlobalPlumbingCore.normalZero : closedBall (0 : ℂ) normalRadius) : ℂ) = 0 := rfl
  rw [hz, smul_zero] at hpc
  refine ⟨FiniteKinkRetraction.outsideHomotopy _ (t, o), ?_, ?_⟩
  · rw [truncC3Map_inr]
    unfold ActualThirdCoreTrack.thirdCoreTrack
    dsimp only [Subtype.coe_mk, Prod.fst, Prod.snd]
    rw [hatt, FiniteKinkRetraction.homotopyFun_outside]
  · have hp1 : (o.1 : ℂ) = _ := congrArg Prod.fst hpc
    have hp2 : (o.2 : ℂ) = _ := congrArg Prod.snd hpc
    apply Prod.ext
    · change (o.1 : ℂ) = _
      exact hp1
    · change (1 - (t : ℝ)) • (o.2 : ℂ) = _
      rw [hp2]

/-- The outside radius of the junction polar point is at least `portRadius`, ALSO off the seam. -/
theorem outside_radius (T : LevelTree) (w : Vertex T 2) (j : Bool) {q : ℂ × ℂ} (hq : q ∈ jSW T w j)
    (hside : jSide j * (q.1.re - jTau j) ≤ 0) :
    portRadius ≤ (jOut (jNeg T w) j q).1.re := by
  have hf := jSW_facts T w j hq
  rcases hside.lt_or_eq with hlt | heq
  · have ht : jOutT j q ∈ Ioo (0 : ℝ) 1 := by
      have := abs_lt.mp hf.1
      cases j <;> simp [jOutT, jSide, jTau] at hlt this ⊢ <;> constructor <;> linarith
    have hfree := (parent_base_free (T.children 1 w).2 ht
      ((Complex.abs_re_le_norm _).trans_lt (hf.2.2.1.trans (seamDelta_lt_outsideWidth T w))) hf.2.2.2.le).2.2
      (jLab T w j)
    rw [center_eq, dist_eq_norm] at hfree
    unfold jOut
    simp only
    convert hfree.le using 2
    ring
  · have hX0 : q.1.re - jTau j = 0 := by
      have hs := jSide_sq j
      have : jSide j * (jSide j * (q.1.re - jTau j)) = 0 := by rw [heq, mul_zero]
      rwa [← mul_assoc, hs, one_mul] at this
    have hT : jOutT j q = jOutT j ((jTau j : ℂ), q.2) := by
      have hre : q.1.re = jTau j := by linarith
      unfold jOutT
      rw [hre]
      simp
    unfold jOut
    simp only
    rw [hT, jz_slice_norm]

/-- **The actual junction chart reads the literal value** on the closed outside half (`t = 0` and the endpoint). -/
theorem chart_readout (T : LevelTree) (w : Vertex T 2) (j : Bool) (t : I) (τ : ℝ)
    (hm : junctionQ t τ ∈ jSW T w j) (hside : jSide j * (τ - jTau j) ≤ 0)
    (hl : outsideLift j τ ∈ Icc (1/2 : ℝ) 1) (ht : (t : ℝ) ≤ t₁) :
    fMap T (T.children 1 w).1 (junctionIndex T w j) ⟨junctionQ t τ, hm⟩ =
      truncC3Map T w (Sum.inr ⟨(t,
        (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm (τ : loopCircle)), ht⟩) := by
  obtain ⟨o, hval, hcoord⟩ := physical T w j t τ hl ht
  have hneg : (junctionQ t τ).1.im ≤ 0 := by
    change -(t : ℝ) / 8 ≤ 0
    linarith [t.2.1]
  have hside' : jSide j * ((junctionQ t τ).1.re - jTau j) ≤ 0 := hside
  have hpol : jPolarC (jNeg T w) j (junctionQ t τ) = jOut (jNeg T w) j (junctionQ t τ) := by
    unfold jPolarC
    rw [jWC_out j hside', one_smul, add_sub_cancel]
  have hdist : portRadius ≤ dist (jDisk (jNeg T w) (center (jLab T w j))
      (jPolarC (jNeg T w) j (junctionQ t τ))).1 (center (jLab T w j)) := by
    rw [jDist_PP T w j hm, hpol]
    exact outside_radius T w j hm hside'
  apply Subtype.ext
  apply Subtype.ext
  change jChart T w j ⟨junctionQ t τ, hm⟩ = fVal T (T.children 1 w).1 (truncC3Map T w _)
  rw [hval, jChart_parent T w j _ hneg, cdisk_out _ _ _ hdist]
  apply congrArg (blockIn T 1 (T.children 1 w).1)
  apply congrArg (FiniteKinkPlumbing.outsideInclusion (T.sign 1 (T.children 1 w).1))
  have hpl := parent_lift (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 j (t : ℝ) τ
  apply Prod.ext
  · apply Subtype.ext
    change (jDisk (jNeg T w) (center (jLab T w j)) (jPolarC (jNeg T w) j (junctionQ t τ))).1 = (o.1 : ℂ)
    rw [hpol, jDisk_jOut (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 j, hpl]
    exact (congrArg Prod.fst hcoord).symm
  · apply Subtype.ext
    change (jDisk (jNeg T w) (center (jLab T w j)) (jPolarC (jNeg T w) j (junctionQ t τ))).2 = (o.2 : ℂ)
    rw [hpol, jDisk_jOut (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 j, hpl]
    exact (congrArg Prod.snd hcoord).symm

/-- The compact outside half-rectangle of the junction-chart parameters. -/
def outsideRect (j : Bool) (δ : ℝ) : Set ℂ :=
  (Icc (if j then 1/2 else -δ) (if j then 1/2 + δ else 0)) ×ℂ (Icc (-δ / 8) 0)

theorem outsideRect_isCompact (j : Bool) (δ : ℝ) : IsCompact (outsideRect j δ) :=
  isCompact_Icc.reProdIm isCompact_Icc

/-- **The frozen target holds.** -/
theorem junctionOutsideCoverTarget_holds : junctionOutsideCoverTarget := by
  refine ⟨junctionQ_eq, loop_left, fun T _hT w j => ?_⟩
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  have hη := jEta_pos T w j
  have hη' := jEta_le T w j
  set δ := jEta T w j / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδη : δ < jEta T w j := by rw [hδ]; linarith
  have hδs : δ ≤ 1/2 := by rw [hδ]; linarith
  -- the chart parameter lies in the junction source
  have hmem : ∀ (t : ℝ), 0 ≤ t → t ≤ δ → ∀ τ : ℝ, |τ - jTau j| ≤ δ → junctionQ t τ ∈ jSW T w j := by
    intro t h0 h1 τ hτ
    change |τ - jTau j| < jEta T w j ∧ |-t / 8| < jEta T w j ∧ ‖(0 : ℂ)‖ < seamDelta T w
    refine ⟨hτ.trans_lt hδη, ?_, by simpa using seamDelta_pos T w⟩
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h0) (by norm_num))]
    linarith
  refine ⟨δ, hδ0, by change δ < 1/4; linarith, by linarith, fun τ h1 h2 => lift_mem j hδs h1 h2,
    fun t _ τ h1 h2 ht => physical T w j t τ (lift_mem j hδs h1 h2) ht,
    fun t htδ τ h1 h2 ht => ⟨hmem t t.2.1 htδ τ h1,
      chart_readout T w j t τ (hmem t t.2.1 htδ τ h1) h2 (lift_mem j hδs h1 h2) ht⟩, ?_⟩
  -- the cover: my compact-chart producer on the compact outside half-rectangle
  have hg : ContDiff ℝ ∞ (fun z : ℂ => ((z, 0) : Ambient)) := contDiff_id.prodMk contDiff_const
  have hKs : ∀ z ∈ outsideRect j δ, ((z, 0) : Ambient) ∈ fSrc T (T.children 1 w).1 (junctionIndex T w j) := by
    intro z hz
    obtain ⟨hre, him⟩ := hz
    change |z.re - jTau j| < jEta T w j ∧ |z.im| < jEta T w j ∧ ‖(0 : ℂ)‖ < seamDelta T w
    refine ⟨?_, ?_, by simpa using seamDelta_pos T w⟩
    · have hre' : z.re ∈ Icc (if j then 1/2 else -δ) (if j then 1/2 + δ else 0) := hre
      cases j <;> simp only [jTau, Bool.false_eq_true, ↓reduceIte] at hre' ⊢ <;> rw [abs_lt] <;>
        constructor <;> linarith [hre'.1, hre'.2]
    · have him' : z.im ∈ Icc (-δ / 8) 0 := him
      rw [abs_lt]
      constructor <;> linarith [him'.1, him'.2]
  obtain ⟨n, e, L, h1, h2, h3, -⟩ := ActualCompactChartPieceCover.ieChartCompactPieceCoverTarget_holds T
    (T.children 1 w).1 (junctionIndex T w j) (fun z => ((z, 0) : Ambient)) hg (outsideRect j δ)
    (outsideRect_isCompact j δ) hKs
  refine ⟨n, e, L, h1, h2, ?_⟩
  intro t htδ τ hτ hside ht
  have hb := abs_le.mp hτ
  have hx : (⟨τ, -(t : ℝ) / 8⟩ : ℂ) ∈ outsideRect j δ := by
    refine ⟨?_, ?_⟩
    · change τ ∈ Icc (if j then 1/2 else -δ) (if j then 1/2 + δ else 0)
      cases j <;> simp only [jTau, jSide, Bool.false_eq_true, ↓reduceIte] at hb hside ⊢ <;>
        constructor <;> linarith [hb.1, hb.2]
    · change -(t : ℝ) / 8 ∈ Icc (-δ / 8) 0
      constructor <;> linarith [t.2.1]
  have hm := hmem t t.2.1 htδ τ hτ
  obtain ⟨i, hxi, he⟩ := h3 _ hx hm
  refine mem_iUnion.mpr ⟨i, ⟨_, hxi, ?_⟩⟩
  rw [he]
  exact chart_readout T w j t τ hm hside (lift_mem j hδs hτ hside) ht

/-- The frozen literal raw consumer, applied to the real producer. -/
theorem junctionOutsideCover_exact : junctionOutsideCoverTarget :=
  junctionOutsideCoverExactRaw junctionOutsideCoverTarget_holds

end Poincare4D.ActualJunctionOutsideCover
#print axioms Poincare4D.ActualJunctionOutsideCover.junctionOutsideCoverTarget_holds
