import A9ZFirstHalf
import A9XCoreTrack4

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Metric Topology Filter
open scoped ContDiff

namespace Poincare4D.A9Y
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount)
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)
open DifferentialGeometry.Topology (loopCircle)
open ThreeStageSmoothAtlas (expI jSide jTau jDisk jPolarC cReg cdisk cdisk_out cdisk_le jPolarC_OK cdisk_not_core)
open A9X

namespace CollarPortParams
variable {Q : LevelTree} {S : SmoothStage Q 2} {a : PortIndex Q 1} (P : CollarPortParams S a)

/-! ### Agreements at `lam = 0` and `u = 1` -/

private theorem gamma_zero_norm_le (t : unitInterval) :
    ‖BoundaryPeriodicOutside.gamma t.val 0‖ ≤ 3 / 2 := by
  have hre : (BoundaryPeriodicOutside.gamma t.val 0).re =
      (1 - 2 * t.val) * (1 + 2 * (t.val * (1 - t.val))) := by
    rw [BoundaryPeriodicOutside.gamma_core_re]; unfold BoundaryPeriodicOutside.smoothstep; ring
  have him : (BoundaryPeriodicOutside.gamma t.val 0).im =
      portRadius * (1 + 3 * (t.val * (1 - t.val))) := by
    rw [BoundaryPeriodicOutside.gamma_core_im]; ring
  set s := t.val * (1 - t.val)
  have hs0 : 0 ≤ s := mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)
  have hs1 : s ≤ 1 / 4 := by dsimp [s]; nlinarith [sq_nonneg (t.val - 1 / 2)]
  have hre2 : (BoundaryPeriodicOutside.gamma t.val 0).re ^ 2 ≤ 1 := by
    rw [hre, mul_pow, show (1 - 2 * t.val) ^ 2 = 1 - 4 * s by dsimp [s]; ring]; nlinarith [sq_nonneg s]
  have him2 : (BoundaryPeriodicOutside.gamma t.val 0).im ^ 2 ≤ 1 / 4 := by
    rw [him]; norm_num [portRadius]; nlinarith
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩

theorem outsidePiece_zero_eq_extended (u τ : unitInterval) (hτ : 1 / 2 < τ.val) :
    P.outsidePiece 0 u.val τ.val le_rfl zero_le_one u.2.1 u.2.2 ⟨hτ.le, τ.2.2⟩ =
      extendedCoreCylinderStage Q a
        ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (τ.val : loopCircle), u) := by
  let t : unitInterval := ⟨2 - 2 * τ.val, by constructor <;> linarith [τ.2.2]⟩
  have ht : t.val < 1 := by change 2 - 2 * τ.val < 1; linarith
  have hph : generatorOutsidePhase t = (τ.val : loopCircle) := by
    unfold generatorOutsidePhase; congr 1; dsimp [t]; ring
  rw [← hph]
  change blockIn Q 2 1 one_le_two a.1 (FiniteKinkPlumbing.outsideInclusion _ _) =
    blockIn Q 2 1 one_le_two a.1 (connecting (SpinesR3Assembly.finiteSpines Q 2) (1 : Fin 2) a _)
  rw [connecting_outsideGenerator Q a t u ht, CassonDesignRealization.ArbitraryFinite.block_outside,
    BlockSpineConstruction.homotopy_outsideRun]
  congr 2
  have hraw := generatorOutsideRaw_read a t u (gamma_zero_norm_le t)
  obtain ⟨h1, h2⟩ := P.outsidePoint_coords le_rfl zero_le_one u.2.1 u.2.2 ⟨hτ.le, τ.2.2⟩
  have hθ : BoundaryPeriodicFamily.normalAngle P.b (2 - 2 * τ.val) 0 0 = Real.pi / 2 := by
    unfold BoundaryPeriodicFamily.normalAngle; ring
  have hs0 : P.sParam 0 u.val = u.val := by unfold sParam; ring
  have hd0 : P.dParam 0 u.val = 0 := by unfold dParam; ring
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · exact h1.trans (congrArg Prod.fst hraw).symm
  · rw [h2, hs0, hd0, sub_zero, hθ]
    exact (congrArg ((u.val * normalRadius) • ·) circleExp_halfPi).trans (congrArg Prod.snd hraw).symm

theorem collarCylRaw_zero_outside (u τ : unitInterval) (hτ : 1 / 2 ≤ τ.val) :
    P.collarCylRaw 0 u τ = extendedCoreCylinderStage Q a
      ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (τ.val : loopCircle), u) := by
  let f₁ : unitInterval → Stage Q 2 := fun x => P.collarCylRaw 0 u x
  let f₂ : unitInterval → Stage Q 2 := fun x => extendedCoreCylinderStage Q a
    ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (x.val : loopCircle), u)
  have hf1 : Continuous f₁ := P.continuous_collarCylRaw.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hf2 : Continuous f₂ := (extendedCoreCylinderStage Q a).continuous.comp
    (((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm.continuous.comp
      ((QuotientAddGroup.continuous_mk).comp continuous_subtype_val)).prodMk continuous_const)
  have hcl : IsClosed {x : unitInterval | f₁ x = f₂ x} := isClosed_eq hf1 hf2
  have hgt : ∀ x : unitInterval, 1 / 2 < x.val → f₁ x = f₂ x := fun x hx =>
    (P.collarCylRaw_eq_outside 0 u x hx.le).trans (P.outsidePiece_zero_eq_extended u x hx)
  rcases hτ.eq_or_lt with hEq | hlt
  · have hmem : τ ∈ closure {x : unitInterval | 1 / 2 < x.val} := by
      rw [Metric.mem_closure_iff]; intro ε hε
      let δ := min (1 / 2) (ε / 2)
      have hδ : 0 < δ := lt_min (by norm_num) (half_pos hε)
      refine ⟨⟨1 / 2 + δ, by constructor <;> linarith [min_le_left (1/2) (ε/2)]⟩, by change 1 / 2 < 1 / 2 + δ; linarith, ?_⟩
      change |τ.val - (1 / 2 + δ)| < ε
      rw [← hEq, sub_add_cancel_left, abs_neg, abs_of_pos hδ]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    exact hcl.closure_subset_iff.mpr (fun x hx => hgt x hx) hmem
  · exact hgt τ hlt

private theorem local_cross_mem_zero (u τ : unitInterval) (hτ : τ.val ≤ 1 / 2) :
    localArcScaled P.b (P.s1Param 0 u.val τ.val) (P.s2Param 0 u.val τ.val) 0 τ.val ∈ ClosedCoreCross := by
  obtain ⟨c10, c11⟩ := chi1_bounds τ.val; obtain ⟨c20, c21⟩ := chi2_bounds τ.val
  have hs0 : P.sParam 0 u.val = u.val := by unfold sParam; ring
  exact localArcScaled_mem_closedCrossSet P.b
    (by unfold s1Param; rw [hs0]; nlinarith [u.2.1, u.2.2]) (by unfold s1Param; rw [hs0]; nlinarith [u.2.1, u.2.2])
    (by unfold s2Param; rw [hs0]; nlinarith [u.2.1, u.2.2]) (by unfold s2Param; rw [hs0]; nlinarith [u.2.1, u.2.2])
    le_rfl (by norm_num) τ.2.1 hτ

theorem collarCylRaw_zero_local (u τ : unitInterval) (hτ : τ.val ≤ 1 / 2) :
    P.collarCylRaw 0 u τ =
      rawCoreStage a ⟨localArcScaled P.b (P.s1Param 0 u.val τ.val) (P.s2Param 0 u.val τ.val) 0 τ.val,
        P.local_cross_mem_zero u τ hτ⟩ := by
  have hloc_raw : ∀ (x : unitInterval) (hx : x.val ≤ 1 / 2),
      P.localPiece 0 u.val x.val le_rfl zero_le_one u.2.1 u.2.2 ⟨x.2.1, hx⟩ =
      rawCoreStage a ⟨localArcScaled P.b (P.s1Param 0 u.val x.val) (P.s2Param 0 u.val x.val) 0 x.val,
        P.local_cross_mem_zero u x hx⟩ := fun x hx => by
    unfold localPiece rawCoreStage
    change blockIn Q 2 1 one_le_two a.1 (FiniteKinkPlumbing.localInclusion (Q.sign 1 a.1) a.2
      ((KinkyPlumbing.closedPlumbingHomeomorph P.b _).symm _)) =
      blockIn Q 2 1 one_le_two a.1 (FiniteKinkPlumbing.localInclusion (Q.sign 1 a.1) a.2
      ((KinkyPlumbing.closedPlumbingHomeomorph P.b _).symm _))
    congr 3; exact Subtype.ext (by dsimp only; rw [show P.dParam 0 u.val = 0 by unfold dParam; ring])
  let I : Set unitInterval := {x | x.val ≤ 1 / 2}
  let f₁ : I → Stage Q 2 := fun x => P.collarCylRaw 0 u x.1
  let f₂ : I → Stage Q 2 := fun x => rawCoreStage a
    ⟨localArcScaled P.b (P.s1Param 0 u.val x.1.val) (P.s2Param 0 u.val x.1.val) 0 x.1.val, P.local_cross_mem_zero u x.1 x.2⟩
  have hf1 : Continuous f₁ := P.continuous_collarCylRaw.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_subtype_val))
  have hf2 : Continuous f₂ := by
    have hτs : Continuous (fun x : I => x.1.val) := continuous_subtype_val.comp continuous_subtype_val
    have hcA := (ThreeStageSmoothAtlas.continuous_cA P.b).comp
      ((hτs.prodMk (continuous_const (y := (0 : ℂ)))).prodMk (continuous_const (y := (0 : ℝ))))
    have hσ : Continuous (fun x : I => localSigma P.b 0 x.1.val) := by
      rw [show (fun x : I => localSigma P.b 0 x.1.val) = fun x => (ThreeStageSmoothAtlas.cA P.b ((x.1.val, 0), 0)).1 from funext fun x => localSigma_eq_cA P.b _ _]
      exact continuous_fst.comp hcA
    have hθ : Continuous (fun x : I => localTheta P.b 0 x.1.val) := by
      rw [show (fun x : I => localTheta P.b 0 x.1.val) = fun x => (ThreeStageSmoothAtlas.cA P.b ((x.1.val, 0), 0)).2.1 from funext fun x => localTheta_eq_cA1 P.b _ _]
      exact continuous_fst.comp (continuous_snd.comp hcA)
    have hQ := ((hσ.pow 2).add ((continuous_const (y := (0 : ℝ))).pow 2)).sqrt
    have hr1 : Continuous (fun x : I => ThreeStageSmoothAtlas.collarRadius1 0 (localSigma P.b 0 x.1.val)) :=
      (continuous_const.add ((hσ.add hQ).div_const 2)).sub (continuous_const (y := (0 : ℝ)))
    have hr2 : Continuous (fun x : I => ThreeStageSmoothAtlas.collarRadius2 0 (localSigma P.b 0 x.1.val)) :=
      (continuous_const.add ((hσ.neg.add hQ).div_const 2)).sub (continuous_const (y := (0 : ℝ)))
    have hs1 : Continuous (fun x : I => P.s1Param 0 u.val x.1.val) := ((continuous_const.sub (contDiff_chi1.continuous.comp hτs)).mul continuous_const).add (contDiff_chi1.continuous.comp hτs)
    have hs2 : Continuous (fun x : I => P.s2Param 0 u.val x.1.val) := ((continuous_const.sub (contDiff_chi2.continuous.comp hτs)).mul continuous_const).add (contDiff_chi2.continuous.comp hτs)
    exact (rawCoreStage a).continuous.comp ((((hs1.mul hr1).smul (ThreeStageSmoothAtlas.contDiff_expI.continuous.comp hθ)).prodMk ((hs2.mul hr2).smul (ThreeStageSmoothAtlas.contDiff_expI.continuous.comp hθ))).subtype_mk _)
  have hcl : IsClosed {x : I | f₁ x = f₂ x} := isClosed_eq hf1 hf2
  have hoo : ∀ x : I, 0 < x.1.val → x.1.val < 1 / 2 → f₁ x = f₂ x := fun x h0 h1 => by
    dsimp [f₁, f₂]; rw [← hloc_raw x.1 x.2]
    by_cases hc1 : x.1.val < P.η_cone
    · rw [P.collarCylRaw_eq_cone_false 0 u x.1 hc1]
      exact P.conePiece_eq_localPiece false le_rfl zero_le_one u.2.1 u.2.2 ⟨x.1.2.1, x.2⟩
        _ (by simp [jSide, jTau, h0]) (by simp [jSide, jTau, dParam]; linarith)
    · by_cases hc2 : x.1.val ≤ 1 / 2 - P.η_cone / 2
      · exact P.collarCylRaw_eq_local 0 u x.1 (by linarith [P.η_cone_pos]) hc2
      · rw [P.collarCylRaw_eq_cone_true 0 u x.1 (by linarith [P.η_cone_pos]) x.2]
        exact P.conePiece_eq_localPiece true le_rfl zero_le_one u.2.1 u.2.2 ⟨x.1.2.1, x.2⟩
          _ (by simp [jSide, jTau]; linarith) (by simp [jSide, jTau, dParam]; linarith)
  have hmem : (⟨τ, hτ⟩ : I) ∈ closure {x : I | 0 < x.1.val ∧ x.1.val < 1 / 2} := by
    rw [Metric.mem_closure_iff]; intro ε hε
    let δ := min (1 / 8) (ε / 2)
    have hδ : 0 < δ := lt_min (by norm_num) (half_pos hε); have hδle : δ ≤ 1 / 8 := min_le_left _ _
    by_cases hmid : τ.val ≤ 1 / 4
    · refine ⟨⟨⟨τ.val + δ, ⟨by linarith [τ.2.1], by linarith⟩⟩, by change τ.val + δ ≤ 1 / 2; linarith⟩,
        ⟨by change 0 < τ.val + δ; linarith [τ.2.1], by change τ.val + δ < 1 / 2; linarith⟩, ?_⟩
      change |τ.val - (τ.val + δ)| < ε
      rw [sub_add_cancel_left, abs_neg, abs_of_pos hδ]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · refine ⟨⟨⟨τ.val - δ, ⟨by linarith, by linarith [τ.2.2]⟩⟩, by change τ.val - δ ≤ 1 / 2; linarith⟩,
        ⟨by change 0 < τ.val - δ; linarith, by change τ.val - δ < 1 / 2; linarith⟩, ?_⟩
      change |τ.val - (τ.val - δ)| < ε
      rw [sub_sub_cancel, abs_of_pos hδ]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  exact hcl.closure_subset_iff.mpr (fun x hx => hoo x hx.1 hx.2) hmem

theorem collarCylRaw_u1 (lam τ : unitInterval) :
    P.collarCylRaw lam 1 τ = extendedCoreCylinderStage Q a
      ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (τ.val : loopCircle), 1) := by
  have heq : P.collarCylRaw lam 1 τ = P.collarCylRaw 0 1 τ := by
    have hd : P.dParam lam.val 1 = P.dParam 0 1 := by simp [dParam_one]
    have hs : P.sParam lam.val 1 = P.sParam 0 1 := by simp [sParam_one]
    have hs1 : P.s1Param lam.val 1 τ.val = P.s1Param 0 1 τ.val := by unfold s1Param; rw [hs]
    have hs2 : P.s2Param lam.val 1 τ.val = P.s2Param 0 1 τ.val := by unfold s2Param; rw [hs]
    have h0v : ((0 : unitInterval) : ℝ) = 0 := rfl
    have h1v : ((1 : unitInterval) : ℝ) = 1 := rfl
    unfold collarCylRaw; split_ifs with h1 h2 h3
    · unfold conePiece; congr 2; apply Subtype.ext; dsimp only; rw [h0v, h1v, hd, hs]
    · unfold localPiece; congr 3; apply Subtype.ext; dsimp only; rw [h0v, h1v, hd, hs1, hs2]
    · unfold conePiece; congr 2; apply Subtype.ext; dsimp only; rw [h0v, h1v, hd, hs]
    · unfold outsidePiece; congr 2
      have c1 := P.outsidePoint_coords lam.2.1 lam.2.2 (1 : unitInterval).2.1 (1 : unitInterval).2.2 ⟨le_of_not_ge h3, τ.2.2⟩
      have c2 := P.outsidePoint_coords (0 : unitInterval).2.1 (0 : unitInterval).2.2 (1 : unitInterval).2.1 (1 : unitInterval).2.2 ⟨le_of_not_ge h3, τ.2.2⟩
      exact Prod.ext (Subtype.ext (c1.1.trans c2.1.symm)) (Subtype.ext (by rw [c1.2, c2.2, h0v, h1v, hd, hs]))
  rw [heq]
  rcases le_or_gt τ.val (1 / 2) with h | h
  · rw [P.collarCylRaw_zero_local 1 τ h]
    have h1 := (P.firstHalfLocal_props 1 1 τ h).2.2.2.1 rfl
    have he2 : P.firstHalfLocal 1 1 τ h = localArcScaled P.b (P.s1Param 0 1 τ.val) (P.s2Param 0 1 τ.val) 0 τ.val := by
      unfold firstHalfLocal; simp
    have hph : localCylinderPortParam a ⟨2 * τ.val, by constructor <;> linarith [τ.2.1, h]⟩ 1 =
        ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (τ.val : loopCircle), 1) := by
      unfold localCylinderPortParam generatorLocalPhase; congr 3; ring
    rw [← hph]; exact rawCoreStage_generator a _ 1 _ (he2.symm.trans h1)
  · exact P.collarCylRaw_zero_outside 1 τ h.le

/-! ### Lower-spine avoidance (`u > 0`) and arrival (`u = 0`) -/

private theorem blockIn_core_mem_lowerSpine {q : FiniteKinkPlumbing.Space (Q.sign 1 a.1)}
    (hq : q ∈ range (FiniteKinkCore.coreDisk (Q.sign 1 a.1))) :
    blockIn Q 2 1 one_le_two a.1 q ∈ lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 := by
  left; apply mem_iUnion.mpr; refine ⟨(1 : Fin 2), mem_iUnion.mpr ⟨a.1, ?_⟩⟩
  obtain ⟨c, rfl⟩ := hq; exact ⟨c, rfl⟩

private theorem outside_zero_mem_core (o : FiniteKinkPorts.Outside (Q.kinkCount 1 a.1)) (ho : (o.2 : ℂ) = 0) :
    FiniteKinkPlumbing.outsideInclusion (Q.sign 1 a.1) o ∈ range (FiniteKinkCore.coreDisk (Q.sign 1 a.1)) := by
  let p : FiniteKinkCore.SourceDisk (Q.kinkCount 1 a.1) := ⟨o.1.val, o.1.2.1⟩
  let y : FiniteKinkCore.outerPiece (Q.kinkCount 1 a.1) := ⟨p, o.1.2⟩
  refine ⟨p, (FiniteKinkCore.core_on_outerPiece (Q.sign 1 a.1) y).trans ?_⟩
  exact congrArg (FiniteKinkPlumbing.outsideInclusion (Q.sign 1 a.1)) (Prod.ext rfl (Subtype.ext ho.symm))

theorem collarCylRaw_u0_mem_lower (lam τ : unitInterval) :
    P.collarCylRaw lam 0 τ ∈ lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 := by
  have hs0 : P.sParam lam.val 0 = 0 := P.sParam_zero
  have hcone0 : ∀ (j : Bool) (hτ : |τ.val - jTau j| < P.η_cone),
      cdisk (Q.sign 1 a.1) (a.2, j) ⟨_, P.cone_cReg_mem j lam.2.1 lam.2.2 le_rfl zero_le_one hτ⟩ ∈
        range (FiniteKinkCore.coreDisk (Q.sign 1 a.1)) := fun j hτ => by
    set q := jDisk P.b (center ((a.2, j) : Label (Q.kinkCount 1 a.1)))
      (scaleNorm (P.sParam lam.val 0) (jPolarC P.b j (⟨τ.val, -P.dParam lam.val 0⟩, 0)))
    have hq2 : q.2 = 0 := by simp [q, jDisk, scaleNorm, hs0]
    rcases le_or_gt (dist q.1 (center ((a.2, j) : Label (Q.kinkCount 1 a.1)))) portRadius with hd | hd
    · rw [cdisk_le _ _ _ hd]
      refine (BlockSpineConstruction.local_core_iff (Q.sign 1 a.1) ⟨a.2, _⟩).mpr ?_
      change (KinkyPlumbing.closedRealization P.b (by norm_num : normalRadius ≤ portRadius) _).1 = 0 ∨
        (KinkyPlumbing.closedRealization P.b (by norm_num : normalRadius ≤ portRadius) _).2 = 0
      rw [ThreeStageSmoothAtlas.realization_symm]
      unfold ThreeStageSmoothAtlas.patchCoord ThreeStageSmoothAtlas.portMap
      cases j
      · right; exact hq2
      · left; simp [KinkyPlumbing.planeTwist]; exact hq2
    · rw [cdisk_out _ _ _ hd.le]; exact outside_zero_mem_core _ hq2
  have h0v : ((0 : unitInterval) : ℝ) = 0 := rfl
  unfold collarCylRaw; split_ifs with h1 h2 h3
  · exact blockIn_core_mem_lowerSpine (hcone0 false (by simp only [jTau, Bool.false_eq_true, ite_false, sub_zero, abs_of_nonneg τ.2.1]; linarith [P.η_cone_pos]))
  · refine blockIn_core_mem_lowerSpine ((BlockSpineConstruction.local_core_iff (Q.sign 1 a.1) ⟨a.2, _⟩).mpr ?_)
    change (KinkyPlumbing.closedRealization P.b (by norm_num : normalRadius ≤ portRadius) _).1 = 0 ∨
      (KinkyPlumbing.closedRealization P.b (by norm_num : normalRadius ≤ portRadius) _).2 = 0
    rw [ThreeStageSmoothAtlas.realization_symm]; dsimp only; rw [h0v]
    rcases chi1_or_chi2_zero τ.val with hc | hc
    · left; unfold localArcScaled s1Param; rw [hc, hs0]; simp
    · right; unfold localArcScaled s2Param; rw [hc, hs0]; simp
  · exact blockIn_core_mem_lowerSpine (hcone0 true (by simp only [jTau, ite_true]; rw [abs_lt]; constructor <;> linarith [P.η_cone_pos, h2, h3]))
  · refine blockIn_core_mem_lowerSpine (outside_zero_mem_core _ ?_)
    change (P.sParam lam.val (0 : unitInterval).val * (normalRadius - P.dParam lam.val (0 : unitInterval).val)) • expI _ = 0
    rw [h0v, hs0, zero_mul, zero_smul]

theorem collarCylRaw_pos_off_lower (lam u τ : unitInterval) (hu : 0 < u.val) :
    P.collarCylRaw lam u τ ∉ lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 := by
  have hspos : 0 < P.sParam lam.val u.val := P.sParam_pos lam.2.1 lam.2.2 hu u.2.2
  obtain ⟨hd0, hd1⟩ := P.dParam_bounds lam.2.1 lam.2.2 u.2.2
  have hblk_off : ∀ {q : FiniteKinkPlumbing.Space (Q.sign 1 a.1)},
      q ∉ FiniteKinkRetraction.coreSet (Q.sign 1 a.1) →
      blockIn Q 2 1 one_le_two a.1 q ∉ lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 := fun {q} hq h =>
    (ThreeStageMeridian.child_mem Q a.1 q hq).2
      (spine_pullback Q (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 1 a.1 q) _
        (by rwa [r2_spines_eq]) (compare_block Q 1 a.1 q))
  have hcone_off : ∀ (j : Bool) (t : ℝ) (ht : |t - jTau j| < P.η_cone),
      P.conePiece j lam.val u.val t lam.2.1 lam.2.2 u.2.1 u.2.2 ht ∉
        lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 := fun j t ht => by
    have hok := jPolarC_OK P.b j (P.hbox j) (P.jSrc_mem_of_cone j lam.2.1 lam.2.2 u.2.2 ht)
    have hρ : 0 < P.sParam lam.val u.val * (jPolarC P.b j (⟨t, -P.dParam lam.val u.val⟩, 0)).1.im := mul_pos hspos hok.2.2.1
    refine hblk_off (cdisk_not_core (Q.sign 1 a.1) (a.2, j) _ (norm_pos_iff.mp ?_))
    change 0 < ‖(P.sParam lam.val u.val * (jPolarC P.b j (⟨t, -P.dParam lam.val u.val⟩, 0)).1.im) • expI _‖
    rw [norm_smul, ThreeStageSmoothAtlas.norm_expI, mul_one, Real.norm_of_nonneg hρ.le]; exact hρ
  by_cases hτ1 : τ.val = 1
  · have h1 : τ = 1 := Subtype.ext hτ1
    rw [h1, ← P.collarCylRaw_zero_eq_one lam u, P.collarCylRaw_eq_cone_false lam u 0 (by simpa using P.η_cone_pos)]
    exact hcone_off false 0 _
  · unfold collarCylRaw; split_ifs with h1 h2 h3
    · exact hcone_off false τ.val _
    · obtain ⟨hl1, hl2, _, _, _⟩ := collarRadii_local_bounds P.b hd0 (hd1.trans P.D₀_le_64) τ.2.1 (by linarith [P.η_cone_pos])
      have hr1 : 0 < ThreeStageSmoothAtlas.collarRadius1 (P.dParam lam.val u.val) (localSigma P.b (P.dParam lam.val u.val) τ.val) := by linarith [P.D₀_lt_norm]
      have hr2 : 0 < ThreeStageSmoothAtlas.collarRadius2 (P.dParam lam.val u.val) (localSigma P.b (P.dParam lam.val u.val) τ.val) := by linarith [P.D₀_lt_norm]
      have hs1 : 0 < P.s1Param lam.val u.val τ.val := by unfold s1Param; obtain ⟨c0, c1⟩ := chi1_bounds τ.val; rcases eq_or_lt_of_le c0 with h | h <;> nlinarith
      have hs2 : 0 < P.s2Param lam.val u.val τ.val := by unfold s2Param; obtain ⟨c0, c1⟩ := chi2_bounds τ.val; rcases eq_or_lt_of_le c0 with h | h <;> nlinarith
      exact rawCoreStage_off_lower a ⟨_, P.local_cross_mem lam.2.1 lam.2.2 u.2.1 u.2.2 ⟨τ.2.1, by linarith [P.η_cone_pos]⟩⟩
        (norm_pos_iff.mp (by change 0 < ‖(_ * _) • (Circle.exp _ : ℂ)‖; rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (mul_nonneg hs1.le hr1.le)]; exact mul_pos hs1 hr1))
        (norm_pos_iff.mp (by change 0 < ‖(_ * _) • (Circle.exp _ : ℂ)‖; rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (mul_nonneg hs2.le hr2.le)]; exact mul_pos hs2 hr2))
    · exact hcone_off true τ.val _
    · have ht0 : 0 < 2 - 2 * τ.val := by linarith [lt_of_le_of_ne τ.2.2 hτ1]
      have ht1 : 2 - 2 * τ.val < 1 := by linarith [not_le.mp h3]
      obtain ⟨h1c, h2c⟩ := P.outsidePoint_coords lam.2.1 lam.2.2 u.2.1 u.2.2 ⟨le_of_not_ge h3, τ.2.2⟩
      refine hblk_off (ThreeStageMeridian.outside_not_core (Q.sign 1 a.1) _ ?_ ?_)
      · rw [h2c]; have hrad : 0 < P.sParam lam.val u.val * (normalRadius - P.dParam lam.val u.val) := mul_pos hspos (by linarith [P.D₀_lt_norm])
        exact norm_pos_iff.mp (by rw [norm_smul, ThreeStageSmoothAtlas.norm_expI, mul_one, Real.norm_of_nonneg hrad.le]; exact hrad)
      · rintro ⟨l, t⟩ ha
        have hc : ((P.outsidePoint lam.val u.val τ.val lam.2.1 lam.2.2 u.2.1 u.2.2 ⟨le_of_not_ge h3, τ.2.2⟩).1 : ℂ) = center l + (t.1 : ℂ) :=
          (congrArg (fun o : FiniteKinkPorts.Outside _ => (o.1 : ℂ)) ha).symm
        have hdist : dist ((P.outsidePoint lam.val u.val τ.val lam.2.1 lam.2.2 u.2.1 u.2.2 ⟨le_of_not_ge h3, τ.2.2⟩).1 : ℂ) (center l) = portRadius := by
          rw [hc, dist_eq_norm, add_sub_cancel_left]; exact mem_sphere_zero_iff_norm.mp t.1.2
        have him_l : (center l).im = 0 := by rcases l with ⟨k, j⟩; rw [← FiniteKinkGeneratorTubes.center_formula]; cases j <;> simp [FiniteKinkGeneratorTubes.blockCenter, GlobalSelfPlumbing.center]
        have him_b : (FiniteKinkGeneratorTubes.blockCenter a.2).im = 0 := by simp [FiniteKinkGeneratorTubes.blockCenter]
        have him_g : portRadius < (BoundaryPeriodicOutside.gamma (2 - 2 * τ.val) 0).im := by rw [BoundaryPeriodicOutside.gamma_core_im]; norm_num [portRadius]; nlinarith
        have hle : |((P.outsidePoint lam.val u.val τ.val lam.2.1 lam.2.2 u.2.1 u.2.2 ⟨le_of_not_ge h3, τ.2.2⟩).1 : ℂ).im - (center l).im| ≤ portRadius := by
          rw [← hdist, dist_eq_norm, ← Complex.sub_im]; exact Complex.abs_im_le_norm _
        rw [h1c, Complex.add_im, him_b, zero_add, him_l, sub_zero, abs_of_pos (lt_trans (by norm_num [portRadius]) him_g)] at hle
        linarith

end CollarPortParams
end Poincare4D.A9Y
