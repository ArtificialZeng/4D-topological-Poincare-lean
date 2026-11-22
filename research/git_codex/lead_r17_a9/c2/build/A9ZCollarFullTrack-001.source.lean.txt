import A9ZCollarTrack

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Metric Topology Filter
open scoped ContDiff

namespace Poincare4D.A9Y
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount)
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open DifferentialGeometry.Topology (loopCircle)
open A9X

namespace CollarPortParams
variable {Q : LevelTree} {S : SmoothStage Q 2} {a : PortIndex Q 1} (P : CollarPortParams S a)

/-! ### Full two-stage raw track `fullTrackRaw : I × I × I → Stage Q 2` -/

def fullTrackRaw (m u τ : unitInterval) : Stage Q 2 :=
  if hm : m.val ≤ 1 / 2 then
    if hτ : τ.val ≤ 1 / 2 then
      rawCoreStage a ⟨P.firstHalfLocal ⟨2 * m.val, by constructor <;> linarith [m.2.1, hm]⟩ u τ hτ,
        (P.firstHalfLocal_props _ u τ hτ).1⟩
    else P.collarCylRaw 0 u τ
  else P.collarCylRaw ⟨2 * m.val - 1, by constructor <;> linarith [m.2.2, not_le.mp hm]⟩ u τ

theorem fullTrackRaw_eq_firstHalf (m u τ : unitInterval) (hm : m.val ≤ 1 / 2) (hτ : τ.val ≤ 1 / 2) :
    P.fullTrackRaw m u τ =
      rawCoreStage a ⟨P.firstHalfLocal ⟨2 * m.val, by constructor <;> linarith [m.2.1, hm]⟩ u τ hτ,
        (P.firstHalfLocal_props _ u τ hτ).1⟩ := by
  unfold fullTrackRaw; rw [dite_eq_left hm, dite_eq_left hτ]

theorem fullTrackRaw_eq_firstHalf_out (m u τ : unitInterval) (hm : m.val ≤ 1 / 2) (hτ : 1 / 2 ≤ τ.val) :
    P.fullTrackRaw m u τ = P.collarCylRaw 0 u τ := by
  rcases hτ.eq_or_lt with hEq | hlt
  · rw [P.fullTrackRaw_eq_firstHalf m u τ hm hEq.symm.le, P.collarCylRaw_zero_local u τ hEq.symm.le]
    have h1 := (P.firstHalfLocal_props ⟨2 * m.val, by constructor <;> linarith [m.2.1, hm]⟩ u τ hEq.symm.le).2.2.2.2.2 hEq.symm
    have h2 := (P.firstHalfLocal_props 1 u τ hEq.symm.le).2.2.2.2.2 hEq.symm
    have h3 : P.firstHalfLocal 1 u τ hEq.symm.le = localArcScaled P.b (P.s1Param 0 u.val τ.val) (P.s2Param 0 u.val τ.val) 0 τ.val := by
      unfold firstHalfLocal; simp
    congr 1; apply Subtype.ext; exact h1.trans (h2.symm.trans h3)
  · unfold fullTrackRaw; rw [dite_eq_left hm, dite_eq_right (not_le.mpr hlt)]

theorem fullTrackRaw_eq_secondHalf (m u τ : unitInterval) (hm : 1 / 2 ≤ m.val) :
    P.fullTrackRaw m u τ = P.collarCylRaw ⟨2 * m.val - 1, by constructor <;> linarith [m.2.2, hm]⟩ u τ := by
  rcases hm.eq_or_lt with hEq | hlt
  · have hzero : (⟨2 * m.val - 1, by constructor <;> linarith [m.2.2, hm]⟩ : unitInterval) = 0 :=
      Subtype.ext (by change 2 * m.val - 1 = 0; linarith)
    rw [hzero]
    rcases le_or_gt τ.val (1 / 2) with hτ | hτ
    · rw [P.fullTrackRaw_eq_firstHalf m u τ hEq.symm.le hτ, P.collarCylRaw_zero_local u τ hτ]
      have hone : (⟨2 * m.val, by constructor <;> linarith [m.2.1, hEq.symm.le]⟩ : unitInterval) = 1 :=
        Subtype.ext (by change 2 * m.val = 1; linarith)
      congr 1; apply Subtype.ext; rw [hone]; unfold firstHalfLocal; simp
    · exact P.fullTrackRaw_eq_firstHalf_out m u τ hEq.symm.le hτ.le
  · unfold fullTrackRaw; rw [dite_eq_right (not_le.mpr hlt)]

theorem fullTrackRaw_zero_eq_one (m u : unitInterval) : P.fullTrackRaw m u 0 = P.fullTrackRaw m u 1 := by
  rcases le_or_gt m.val (1 / 2) with hm | hm
  · rw [P.fullTrackRaw_eq_firstHalf m u 0 hm (by norm_num), P.fullTrackRaw_eq_firstHalf_out m u 1 hm (by norm_num),
      ← P.collarCylRaw_zero_eq_one 0 u, P.collarCylRaw_zero_local u 0 (by norm_num)]
    have h1 := (P.firstHalfLocal_props ⟨2 * m.val, by constructor <;> linarith [m.2.1, hm]⟩ u 0 (by norm_num)).2.2.2.2.1 rfl
    have h2 := (P.firstHalfLocal_props 1 u 0 (by norm_num)).2.2.2.2.1 rfl
    have h3 : P.firstHalfLocal 1 u 0 (by norm_num) = localArcScaled P.b (P.s1Param 0 u.val 0) (P.s2Param 0 u.val 0) 0 0 := by
      unfold firstHalfLocal; simp
    congr 1; apply Subtype.ext; exact h1.trans (h2.symm.trans h3)
  · rw [P.fullTrackRaw_eq_secondHalf m u 0 hm.le, P.fullTrackRaw_eq_secondHalf m u 1 hm.le]; exact P.collarCylRaw_zero_eq_one _ u

theorem fullTrackRaw_m0 (u τ : unitInterval) :
    P.fullTrackRaw 0 u τ = extendedCoreCylinderStage Q a
      ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (τ.val : loopCircle), u) := by
  rcases le_or_gt τ.val (1 / 2) with hτ | hτ
  · rw [P.fullTrackRaw_eq_firstHalf 0 u τ (by norm_num) hτ]
    have hz : (⟨2 * (0 : unitInterval).val, by norm_num⟩ : unitInterval) = 0 := Subtype.ext (by norm_num)
    have hph : localCylinderPortParam a ⟨2 * τ.val, by constructor <;> linarith [τ.2.1, hτ]⟩ u =
        ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (τ.val : loopCircle), u) := by
      unfold localCylinderPortParam generatorLocalPhase; congr 3; ring
    rw [← hph]; exact rawCoreStage_generator a _ u _ (by rw [hz]; unfold firstHalfLocal; simp)
  · rw [P.fullTrackRaw_eq_firstHalf_out 0 u τ (by norm_num) hτ.le]; exact P.collarCylRaw_zero_outside u τ hτ.le

theorem fullTrackRaw_m1 (u τ : unitInterval) : P.fullTrackRaw 1 u τ = P.collarCylRaw 1 u τ := by
  rw [P.fullTrackRaw_eq_secondHalf 1 u τ (by norm_num)]; congr 1; exact Subtype.ext (by norm_num)

theorem fullTrackRaw_u1 (m τ : unitInterval) :
    P.fullTrackRaw m 1 τ = extendedCoreCylinderStage Q a
      ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (τ.val : loopCircle), 1) := by
  rcases le_or_gt m.val (1 / 2) with hm | hm
  · rcases le_or_gt τ.val (1 / 2) with hτ | hτ
    · rw [P.fullTrackRaw_eq_firstHalf m 1 τ hm hτ]
      have hph : localCylinderPortParam a ⟨2 * τ.val, by constructor <;> linarith [τ.2.1, hτ]⟩ 1 =
          ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (τ.val : loopCircle), 1) := by
        unfold localCylinderPortParam generatorLocalPhase; congr 3; ring
      rw [← hph]; exact rawCoreStage_generator a _ 1 _ ((P.firstHalfLocal_props _ 1 τ hτ).2.2.2.1 rfl)
    · rw [P.fullTrackRaw_eq_firstHalf_out m 1 τ hm hτ.le]; exact P.collarCylRaw_u1 0 τ
  · rw [P.fullTrackRaw_eq_secondHalf m 1 τ hm.le]; exact P.collarCylRaw_u1 _ τ

theorem fullTrackRaw_u0_mem_lower (m τ : unitInterval) :
    P.fullTrackRaw m 0 τ ∈ lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 := by
  rcases le_or_gt m.val (1 / 2) with hm | hm
  · rcases le_or_gt τ.val (1 / 2) with hτ | hτ
    · rw [P.fullTrackRaw_eq_firstHalf m 0 τ hm hτ]
      left; apply mem_iUnion.mpr; refine ⟨(1 : Fin 2), mem_iUnion.mpr ⟨a.1, ?_⟩⟩
      have hcore := (BlockSpineConstruction.local_core_iff (Q.sign 1 a.1)
        ⟨a.2, (KinkyPlumbing.closedPlumbingHomeomorph P.b (by norm_num : normalRadius ≤ portRadius)).symm
          ⟨P.firstHalfLocal ⟨2 * m.val, by constructor <;> linarith [m.2.1, hm]⟩ 0 τ hτ,
            (P.firstHalfLocal_props _ 0 τ hτ).1⟩⟩).mpr (by
          change (KinkyPlumbing.closedRealization P.b (by norm_num : normalRadius ≤ portRadius)
            ((KinkyPlumbing.closedPlumbingHomeomorph P.b (by norm_num : normalRadius ≤ portRadius)).symm _)).1 = 0 ∨
            (KinkyPlumbing.closedRealization P.b (by norm_num : normalRadius ≤ portRadius)
            ((KinkyPlumbing.closedPlumbingHomeomorph P.b (by norm_num : normalRadius ≤ portRadius)).symm _)).2 = 0
          rw [ThreeStageSmoothAtlas.realization_symm]
          exact (P.firstHalfLocal_props _ 0 τ hτ).2.2.1 rfl)
      obtain ⟨c, hc⟩ := hcore; exact ⟨c, congrArg (blockIn Q 2 1 one_le_two a.1) hc⟩
    · rw [P.fullTrackRaw_eq_firstHalf_out m 0 τ hm hτ.le]; exact P.collarCylRaw_u0_mem_lower 0 τ
  · rw [P.fullTrackRaw_eq_secondHalf m 0 τ hm.le]; exact P.collarCylRaw_u0_mem_lower _ τ

theorem fullTrackRaw_pos_off_lower (m u τ : unitInterval) (hu : 0 < u.val) :
    P.fullTrackRaw m u τ ∉ lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 := by
  rcases le_or_gt m.val (1 / 2) with hm | hm
  · rcases le_or_gt τ.val (1 / 2) with hτ | hτ
    · rw [P.fullTrackRaw_eq_firstHalf m u τ hm hτ]
      obtain ⟨h1, h2⟩ := (P.firstHalfLocal_props _ u τ hτ).2.1 hu; exact rawCoreStage_off_lower a _ h1 h2
    · rw [P.fullTrackRaw_eq_firstHalf_out m u τ hm hτ.le]; exact P.collarCylRaw_pos_off_lower 0 u τ hu
  · rw [P.fullTrackRaw_eq_secondHalf m u τ hm.le]; exact P.collarCylRaw_pos_off_lower _ u τ hu

theorem continuous_fullTrackRaw :
    Continuous (fun p : unitInterval × unitInterval × unitInterval => P.fullTrackRaw p.1 p.2.1 p.2.2) := by
  let A₁ : Set (unitInterval × unitInterval × unitInterval) := {p | p.1.val ≤ 1 / 2 ∧ p.2.2.val ≤ 1 / 2}
  let A₂ : Set (unitInterval × unitInterval × unitInterval) := {p | p.1.val ≤ 1 / 2 ∧ 1 / 2 ≤ p.2.2.val}
  let A₃ : Set (unitInterval × unitInterval × unitInterval) := {p | 1 / 2 ≤ p.1.val}
  have hm : Continuous (fun p : unitInterval × unitInterval × unitInterval => p.1.val) := continuous_subtype_val.comp continuous_fst
  have hu : Continuous (fun p : unitInterval × unitInterval × unitInterval => p.2.1.val) := continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hτ : Continuous (fun p : unitInterval × unitInterval × unitInterval => p.2.2.val) := continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hA₁ : IsClosed A₁ := (isClosed_le hm continuous_const).inter (isClosed_le hτ continuous_const)
  have hA₂ : IsClosed A₂ := (isClosed_le hm continuous_const).inter (isClosed_le continuous_const hτ)
  have hA₃ : IsClosed A₃ := isClosed_le continuous_const hm
  have hc₁ : ContinuousOn (fun p : unitInterval × unitInterval × unitInterval => P.fullTrackRaw p.1 p.2.1 p.2.2) A₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfn : A₁.domRestrict (fun p : unitInterval × unitInterval × unitInterval => P.fullTrackRaw p.1 p.2.1 p.2.2) =
        fun p : A₁ => rawCoreStage a ⟨P.firstHalfLocal ⟨2 * p.1.1.val, by constructor <;> linarith [p.1.1.2.1, p.2.1]⟩ p.1.2.1 p.1.2.2 p.2.2,
          (P.firstHalfLocal_props _ p.1.2.1 p.1.2.2 p.2.2).1⟩ := funext fun p => P.fullTrackRaw_eq_firstHalf p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2
    rw [hfn]
    have hτs : Continuous (fun p : A₁ => p.1.2.2.val) := hτ.comp continuous_subtype_val
    have hus : Continuous (fun p : A₁ => p.1.2.1.val) := hu.comp continuous_subtype_val
    have hms : Continuous (fun p : A₁ => 2 * p.1.1.val) := (continuous_const (y := (2 : ℝ))).mul (hm.comp continuous_subtype_val)
    have hcA := (ThreeStageSmoothAtlas.continuous_cA P.b).comp ((hτs.prodMk (continuous_const (y := (0 : ℂ)))).prodMk (continuous_const (y := (0 : ℝ))))
    have hσ : Continuous (fun p : A₁ => localSigma P.b 0 p.1.2.2.val) := by
      rw [show (fun p : A₁ => localSigma P.b 0 p.1.2.2.val) = fun p => (ThreeStageSmoothAtlas.cA P.b ((p.1.2.2.val, 0), 0)).1 from funext fun p => localSigma_eq_cA P.b _ _]
      exact continuous_fst.comp hcA
    have hθ : Continuous (fun p : A₁ => localTheta P.b 0 p.1.2.2.val) := by
      rw [show (fun p : A₁ => localTheta P.b 0 p.1.2.2.val) = fun p => (ThreeStageSmoothAtlas.cA P.b ((p.1.2.2.val, 0), 0)).2.1 from funext fun p => localTheta_eq_cA1 P.b _ _]
      exact continuous_fst.comp (continuous_snd.comp hcA)
    have hQ := ((hσ.pow 2).add ((continuous_const (y := (0 : ℝ))).pow 2)).sqrt
    have hr1 : Continuous (fun p : A₁ => ThreeStageSmoothAtlas.collarRadius1 0 (localSigma P.b 0 p.1.2.2.val)) :=
      (continuous_const.add ((hσ.add hQ).div_const 2)).sub (continuous_const (y := (0 : ℝ)))
    have hr2 : Continuous (fun p : A₁ => ThreeStageSmoothAtlas.collarRadius2 0 (localSigma P.b 0 p.1.2.2.val)) :=
      (continuous_const.add ((hσ.neg.add hQ).div_const 2)).sub (continuous_const (y := (0 : ℝ)))
    have hloc1 : Continuous (fun p : A₁ => localArcScaled P.b 1 1 0 p.1.2.2.val) :=
      (((continuous_const (y := (1 : ℝ))).mul hr1).smul (ThreeStageSmoothAtlas.contDiff_expI.continuous.comp hθ)).prodMk
        (((continuous_const (y := (1 : ℝ))).mul hr2).smul (ThreeStageSmoothAtlas.contDiff_expI.continuous.comp hθ))
    have hgc_eq : ∀ (τ : unitInterval) (hτ : τ.val ≤ 1 / 2),
        generatorLocalCoordinates P.b ⟨2 * τ.val, by constructor <;> linarith [τ.2.1, hτ]⟩ =
          localArcScaled P.b 1 1 0 τ.val := fun τ hτ => by
      set t : unitInterval := ⟨2 * τ.val, by constructor <;> linarith [τ.2.1, hτ]⟩
      have h1 := (P.firstHalfLocal_props 1 1 τ hτ).2.2.2.1 rfl
      have h2 : P.firstHalfLocal 1 1 τ hτ = localArcScaled P.b 1 1 0 τ.val := by
        unfold firstHalfLocal s1Param s2Param sParam; simp
      have h1v : ((1 : unitInterval) : ℝ) = 1 := rfl
      have hgc1 : generatorLocalFlowCoords P.b t 1 = generatorLocalCoordinates P.b t := by
        change BlockSpineConstruction.localCylinder 1 (generatorLocalCoordinates P.b t) = _
        have hmem := generatorLocalCoordinates_mem P.b t
        have hrim : generatorLocalCoordinates P.b t ∈ BlockSpineConstruction.localRim := by
          refine ⟨hmem.2.1, hmem.2.2, ?_⟩
          rcases hmem.1 with h | h
          · exact Or.inl ⟨h.1, le_antisymm h.2 hmem.2.2⟩
          · exact Or.inr ⟨le_antisymm h.1 hmem.2.1, h.2⟩
        rcases le_total ‖(generatorLocalCoordinates P.b t).2‖ ‖(generatorLocalCoordinates P.b t).1‖ with ho | ho
        · rw [BlockSpineConstruction.localCylinder_arm 1 _ hrim ho, h1v]; simp
        · have hrim' : (generatorLocalCoordinates P.b t).swap ∈ BlockSpineConstruction.localRim := by
            refine ⟨hrim.2.1, hrim.1, ?_⟩
            rcases hrim.2.2 with h | h
            · exact Or.inr ⟨h.2, h.1⟩
            · exact Or.inl ⟨h.2, h.1⟩
          have hsw := BlockSpineConstruction.localCylinder_arm 1 (generatorLocalCoordinates P.b t).swap hrim' ho
          rw [BlockSpineConstruction.localCylinder_swap, h1v] at hsw
          simpa using congrArg Prod.swap hsw
      exact hgc1.symm.trans (h1.symm.trans h2)
    have hgen : Continuous (fun p : A₁ => generatorLocalFlowCoords P.b ⟨2 * p.1.2.2.val, by constructor <;> linarith [p.1.2.2.2.1, p.2.2]⟩ p.1.2.1) := by
      have hpatch : Continuous (fun p : A₁ => generatorLocalPatch P.b ⟨2 * p.1.2.2.val, by constructor <;> linarith [p.1.2.2.2.1, p.2.2]⟩) := by
        have hpeq : (fun p : A₁ => generatorLocalPatch P.b ⟨2 * p.1.2.2.val, by constructor <;> linarith [p.1.2.2.2.1, p.2.2]⟩) =
            fun p => (KinkyPlumbing.closedPlumbingHomeomorph P.b (by norm_num : normalRadius ≤ portRadius)).symm
              ⟨localArcScaled P.b 1 1 0 p.1.2.2.val, hgc_eq p.1.2.2 p.2.2 ▸ (generatorLocalCoordinates_mem P.b _).1⟩ := funext fun p => by
          unfold generatorLocalPatch; congr 1; exact Subtype.ext (hgc_eq p.1.2.2 p.2.2)
        rw [hpeq]
        exact (KinkyPlumbing.closedPlumbingHomeomorph P.b _).symm.continuous.comp (hloc1.subtype_mk _)
      rw [show (fun p : A₁ => generatorLocalFlowCoords P.b ⟨2 * p.1.2.2.val, by constructor <;> linarith [p.1.2.2.2.1, p.2.2]⟩ p.1.2.1) =
          fun p => KinkyPlumbing.closedRealization P.b (by norm_num : normalRadius ≤ portRadius)
            (GlobalPlumbingRetraction.localHomotopy P.b (unitInterval.symm p.1.2.1,
              generatorLocalPatch P.b ⟨2 * p.1.2.2.val, by constructor <;> linarith [p.1.2.2.2.1, p.2.2]⟩)) from
          funext fun p => (generatorLocalFlowCoords_read P.b _ p.1.2.1).symm]
      exact continuous_subtype_val.comp ((KinkyPlumbing.closedPlumbingHomeomorph P.b _).continuous.comp
        ((GlobalPlumbingRetraction.continuous_localHomotopy P.b).comp
          ((unitInterval.continuous_symm.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk hpatch)))
    have hs1 : Continuous (fun p : A₁ => P.s1Param 0 p.1.2.1.val p.1.2.2.val) := by
      rw [show (fun p : A₁ => P.s1Param 0 p.1.2.1.val p.1.2.2.val) = fun p => (1 - chi1 p.1.2.2.val) * p.1.2.1.val + chi1 p.1.2.2.val from funext fun p => by unfold s1Param sParam; ring]
      exact (((continuous_const (y := (1 : ℝ))).sub (contDiff_chi1.continuous.comp hτs)).mul hus).add (contDiff_chi1.continuous.comp hτs)
    have hs2 : Continuous (fun p : A₁ => P.s2Param 0 p.1.2.1.val p.1.2.2.val) := by
      rw [show (fun p : A₁ => P.s2Param 0 p.1.2.1.val p.1.2.2.val) = fun p => (1 - chi2 p.1.2.2.val) * p.1.2.1.val + chi2 p.1.2.2.val from funext fun p => by unfold s2Param sParam; ring]
      exact (((continuous_const (y := (1 : ℝ))).sub (contDiff_chi2.continuous.comp hτs)).mul hus).add (contDiff_chi2.continuous.comp hτs)
    have hloc : Continuous (fun p : A₁ => localArcScaled P.b (P.s1Param 0 p.1.2.1.val p.1.2.2.val) (P.s2Param 0 p.1.2.1.val p.1.2.2.val) 0 p.1.2.2.val) :=
      ((hs1.mul hr1).smul (ThreeStageSmoothAtlas.contDiff_expI.continuous.comp hθ)).prodMk
        ((hs2.mul hr2).smul (ThreeStageSmoothAtlas.contDiff_expI.continuous.comp hθ))
    exact (rawCoreStage a).continuous.comp (((((continuous_const (y := (1 : ℝ))).sub hms).smul hgen).add (hms.smul hloc)).subtype_mk _)
  have hc₂ : ContinuousOn (fun p : unitInterval × unitInterval × unitInterval => P.fullTrackRaw p.1 p.2.1 p.2.2) A₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    rw [show A₂.domRestrict (fun p : unitInterval × unitInterval × unitInterval => P.fullTrackRaw p.1 p.2.1 p.2.2) =
        fun p : A₂ => P.collarCylRaw 0 p.1.2.1 p.1.2.2 from funext fun p => P.fullTrackRaw_eq_firstHalf_out p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2]
    exact P.continuous_collarCylRaw.comp ((continuous_const (y := (0 : unitInterval))).prodMk (continuous_snd.comp continuous_subtype_val))
  have hc₃ : ContinuousOn (fun p : unitInterval × unitInterval × unitInterval => P.fullTrackRaw p.1 p.2.1 p.2.2) A₃ := by
    rw [continuousOn_iff_continuous_domRestrict]
    rw [show A₃.domRestrict (fun p : unitInterval × unitInterval × unitInterval => P.fullTrackRaw p.1 p.2.1 p.2.2) =
        fun p : A₃ => P.collarCylRaw ⟨2 * p.1.1.val - 1, by have h : 1 / 2 ≤ p.1.1.val := p.2; constructor <;> linarith [p.1.1.2.2, h]⟩ p.1.2.1 p.1.2.2 from
      funext fun p => P.fullTrackRaw_eq_secondHalf p.1.1 p.1.2.1 p.1.2.2 p.2]
    exact P.continuous_collarCylRaw.comp
      (((((continuous_const (y := (2 : ℝ))).mul (hm.comp continuous_subtype_val)).sub (continuous_const (y := (1 : ℝ)))).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val))
  have hcov : (A₁ ∪ A₂) ∪ A₃ = univ := eq_univ_of_forall fun p => by
    rcases le_or_gt p.1.val (1 / 2) with h1 | h1
    · rcases le_or_gt p.2.2.val (1 / 2) with h2 | h2
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
      · exact Or.inl (Or.inr ⟨h1, h2.le⟩)
    · exact Or.inr h1.le
  rw [← continuousOn_univ, ← hcov]
  exact (hc₁.union_of_isClosed hc₂ hA₁ hA₂).union_of_isClosed hc₃ (hA₁.union hA₂) hA₃

end CollarPortParams
end Poincare4D.A9Y
