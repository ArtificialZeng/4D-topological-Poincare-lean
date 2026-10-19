import Poincare4D.BoundaryPortFlowbox
import Poincare4D.LocalPlumbingBoundary

/-! The actual full transverse transition from a port flowbox's strict local
side to the physical lateral boundary coordinates. All right-side phases
retain the actual signed swap. No framing or return-map condition is input. -/

noncomputable section

open Set Metric Topology
open Poincare4D.GlobalSelfPlumbing

namespace Poincare4D.BoundaryLocalTransition

open BoundaryPhaseCoordinates

def phaseTwist (negative : Bool) : Phase ≃ₜ Phase where
  toFun z := ⟨KinkyPlumbing.planeTwist negative z, by
    apply mem_sphere_zero_iff_norm.mpr
    simp [mem_sphere_zero_iff_norm.mp z.2]⟩
  invFun z := ⟨KinkyPlumbing.planeTwist negative z, by
    apply mem_sphere_zero_iff_norm.mpr
    simp [mem_sphere_zero_iff_norm.mp z.2]⟩
  left_inv z := Subtype.ext (KinkyPlumbing.planeTwist_involutive negative z)
  right_inv z := Subtype.ext (KinkyPlumbing.planeTwist_involutive negative z)
  continuous_toFun := ((KinkyPlumbing.planeTwist negative).continuous.comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((KinkyPlumbing.planeTwist negative).continuous.comp
    continuous_subtype_val).subtype_mk _

@[simp] theorem phaseTwist_coe (negative : Bool) (z : Phase) :
    (phaseTwist negative z : Plane) = KinkyPlumbing.planeTwist negative (z : Plane) := rfl

@[simp] theorem phaseTwist_involutive (negative : Bool) (z : Phase) :
    phaseTwist negative (phaseTwist negative z) = z :=
  Subtype.ext (KinkyPlumbing.planeTwist_involutive negative z)

def lowSource (b : Bool) : Set (BoundaryPortFlowbox.CoordinateSource b) :=
  {p | ‖BoundaryPortFlowbox.baseMap b p.1‖ < portRadius}

abbrev LowSource (b : Bool) := lowSource b

theorem isOpen_lowSource (b : Bool) : IsOpen (lowSource b) :=
  isOpen_lt ((BoundaryPortFlowbox.baseHomeomorph b).continuous.comp
    (continuous_subtype_val.comp continuous_fst)).norm continuous_const

def basePoint (b : Bool) (p : LowSource b) : Plane :=
  BoundaryPortFlowbox.baseMap b p.1.1

theorem continuous_basePoint (b : Bool) : Continuous (basePoint b) :=
  (BoundaryPortFlowbox.baseHomeomorph b).continuous.comp
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))

theorem basePoint_norm_gt (b : Bool) (p : LowSource b) : normalRadius < ‖basePoint b p‖ := by
  have h := p.1.1.2.1
  change portRadius - GlobalPlumbingBoundarySeam.width < ‖basePoint b p‖ at h
  norm_num [portRadius, normalRadius, GlobalPlumbingBoundarySeam.width] at *
  linarith

theorem basePoint_norm_pos (b : Bool) (p : LowSource b) : 0 < ‖basePoint b p‖ :=
  (by norm_num : 0 < normalRadius).trans (basePoint_norm_gt b p)

def basePhase (b : Bool) (p : LowSource b) : Phase :=
  LocalPlumbingBoundary.phaseOf (basePoint b p) (basePoint_norm_pos b p)

theorem continuous_basePhase (b : Bool) : Continuous (basePhase b) :=
  (((continuous_basePoint b).norm.inv₀ (fun p => (basePoint_norm_pos b p).ne')).smul
    (continuous_basePoint b)).subtype_mk _

def normalPhase (b : Bool) (p : LowSource b) : Phase :=
  phaseWindow (Real.pi / 2) p.1.2

theorem continuous_normalPhase (b : Bool) : Continuous (normalPhase b) :=
  (isOpenEmbedding_phaseWindow _).continuous.comp (continuous_snd.comp continuous_subtype_val)

def sigma (b : Bool) (p : LowSource b) : ℝ :=
  if b then normalRadius - ‖basePoint b p‖ else ‖basePoint b p‖ - normalRadius

theorem sigma_mem (b : Bool) (p : LowSource b) :
    sigma b p ∈ Ioo (-(portRadius-normalRadius)) (portRadius-normalRadius) := by
  have hlo := basePoint_norm_gt b p
  have hhi : ‖basePoint b p‖ < portRadius := p.2
  have hrr : normalRadius < portRadius := by norm_num
  cases b <;> dsimp [sigma] <;> constructor <;> linarith

def transition (negative b : Bool) (p : LowSource b) :
    LocalPlumbingBoundary.Source normalRadius portRadius :=
  (⟨sigma b p, sigma_mem b p⟩,
    if b then (phaseTwist negative (normalPhase b p), phaseTwist negative (basePhase b p))
    else (basePhase b p, normalPhase b p))

theorem continuous_transition (negative b : Bool) : Continuous (transition negative b) := by
  cases b
  · exact (((continuous_basePoint false).norm.sub continuous_const).subtype_mk _).prodMk
      ((continuous_basePhase false).prodMk (continuous_normalPhase false))
  · exact ((continuous_const.sub (continuous_basePoint true).norm).subtype_mk _).prodMk
      (((phaseTwist negative).continuous.comp (continuous_normalPhase true)).prodMk
        ((phaseTwist negative).continuous.comp (continuous_basePhase true)))

theorem transition_radii (b : Bool) (p : LowSource b) :
    LocalPlumbingBoundary.firstRadius normalRadius (sigma b p) =
      (if b then normalRadius else ‖basePoint b p‖) ∧
    LocalPlumbingBoundary.secondRadius normalRadius (sigma b p) =
      (if b then ‖basePoint b p‖ else normalRadius) := by
  have h := (basePoint_norm_gt b p).le
  cases b <;> dsimp [sigma, LocalPlumbingBoundary.firstRadius,
    LocalPlumbingBoundary.secondRadius]
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (by linarith)]
    constructor <;> ring
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (by linarith)]
    constructor <;> ring

theorem basePhase_reconstruct (b : Bool) (p : LowSource b) :
    ‖basePoint b p‖ • (basePhase b p : Plane) = basePoint b p := by
  change ‖basePoint b p‖ • (‖basePoint b p‖⁻¹ • basePoint b p) = _
  rw [smul_smul, mul_inv_cancel₀ (basePoint_norm_pos b p).ne', one_smul]

/-- The entire transverse coordinate pair reconstructs the actual signed
physical point of the corresponding marked tube. -/
theorem transition_physical (negative b : Bool) (p : LowSource b) :
    ((LocalPlumbingBoundary.lateralHomeomorph (by norm_num : 0 < normalRadius)
      (by norm_num : normalRadius < portRadius) (transition negative b p) :
        LocalPlumbingBoundary.lateralSet normalRadius portRadius) : Ambient) =
      if b then KinkyPlumbing.signedSwap negative
        (basePoint b p, normalRadius • (normalPhase b p : Plane))
      else (basePoint b p, normalRadius • (normalPhase b p : Plane)) := by
  rw [LocalPlumbingBoundary.lateralHomeomorph_apply_coe]
  have hr := transition_radii b p
  cases b
  · change (LocalPlumbingBoundary.firstRadius normalRadius (sigma false p) •
      (basePhase false p : Plane),
      LocalPlumbingBoundary.secondRadius normalRadius (sigma false p) •
      (normalPhase false p : Plane)) = _
    simp only [Bool.false_eq_true, ↓reduceIte] at hr ⊢
    rw [hr.1, hr.2, basePhase_reconstruct]
  · change (LocalPlumbingBoundary.firstRadius normalRadius (sigma true p) •
      KinkyPlumbing.planeTwist negative (normalPhase true p : Plane),
      LocalPlumbingBoundary.secondRadius normalRadius (sigma true p) •
      KinkyPlumbing.planeTwist negative (basePhase true p : Plane)) = _
    simp only [↓reduceIte] at hr ⊢
    rw [hr.1, hr.2, KinkyPlumbing.signedSwap_apply]
    apply Prod.ext
    · exact ((KinkyPlumbing.planeTwist negative).map_smul normalRadius _).symm
    · change ‖basePoint true p‖ • KinkyPlumbing.planeTwist negative (basePhase true p : Plane) =
        KinkyPlumbing.planeTwist negative (basePoint true p)
      rw [← (KinkyPlumbing.planeTwist negative).map_smul, basePhase_reconstruct]

theorem boundaryChart_transition (negative b : Bool) (p : LowSource b) :
    LocalPlumbingBoundary.boundaryChart negative (transition negative b p) =
      BoundaryPortFlowbox.flowboxMap negative b p.1 := by
  have hp : ‖BoundaryPortFlowbox.baseMap b p.1.1‖ ≤ portRadius := p.2.le
  let l : GlobalPlumbingBoundarySeam.lowPiece :=
    ⟨BoundaryPortFlowbox.seamSource b p.1, by
      change ‖BoundaryPortFlowbox.baseMap b p.1.1‖ ≤ portRadius
      exact hp⟩
  have hlocal : LocalPlumbingBoundary.lateralLocal negative
      (LocalPlumbingBoundary.lateralHomeomorph (by norm_num : 0 < normalRadius)
        (by norm_num : normalRadius < portRadius) (transition negative b p)) =
      GlobalPlumbingBoundarySeam.tubeMap negative b
        (GlobalPlumbingBoundarySeam.lowTube l) := by
    apply (Subtype.val_injective.comp (KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius ≤ portRadius)).injective)
    change KinkyPlumbing.closedRealization negative (by norm_num)
      (LocalPlumbingBoundary.lateralLocal negative
        (LocalPlumbingBoundary.lateralHomeomorph (by norm_num : 0 < normalRadius)
          (by norm_num : normalRadius < portRadius) (transition negative b p))) =
      KinkyPlumbing.closedRealization negative (by norm_num)
        (GlobalPlumbingBoundarySeam.tubeMap negative b (GlobalPlumbingBoundarySeam.lowTube l))
    rw [LocalPlumbingBoundary.realization_lateralLocal, transition_physical,
      GlobalPlumbingBoundarySeam.tubeMap_realization]
    rfl
  apply Subtype.ext
  change localInclusion negative _ = _
  rw [BoundaryPortFlowbox.flowboxMap_low_val negative b p.1 hp, hlocal]

theorem isOpenEmbedding_transition (negative b : Bool) : IsOpenEmbedding (transition negative b) := by
  apply IsOpenEmbedding.of_comp _ (LocalPlumbingBoundary.isOpenEmbedding_boundaryChart negative)
  have h := (BoundaryPortFlowbox.isOpenEmbedding_flowboxMap negative b).comp
    (isOpen_lowSource b).isOpenEmbedding_subtypeVal
  have he : LocalPlumbingBoundary.boundaryChart negative ∘ transition negative b =
      BoundaryPortFlowbox.flowboxMap negative b ∘ Subtype.val :=
    funext (boundaryChart_transition negative b)
  rw [he]
  exact h

theorem range_transition (negative b : Bool) :
    range (transition negative b) =
      LocalPlumbingBoundary.boundaryChart negative ⁻¹'
        (BoundaryPortFlowbox.flowboxMap negative b '' lowSource b) := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.1, p.2, (boundaryChart_transition negative b p).symm⟩
  · rintro ⟨p, hp, he⟩
    refine ⟨⟨p, hp⟩, ?_⟩
    apply (LocalPlumbingBoundary.isOpenEmbedding_boundaryChart negative).injective
    exact (boundaryChart_transition negative b ⟨p, hp⟩).trans he

def transitionHomeomorph (negative b : Bool) : LowSource b ≃ₜ range (transition negative b) :=
  (isOpenEmbedding_transition negative b).isEmbedding.toHomeomorph

def canonicalBase (negative b : Bool)
    (q : LocalPlumbingBoundary.Source normalRadius portRadius) : Plane :=
  if b then (normalRadius - (q.1 : ℝ)) • (phaseTwist negative q.2.2 : Plane)
  else (normalRadius + (q.1 : ℝ)) • (q.2.1 : Plane)

def canonicalNormal (negative b : Bool)
    (q : LocalPlumbingBoundary.Source normalRadius portRadius) : Phase :=
  if b then phaseTwist negative q.2.1 else q.2.2

@[simp] theorem canonicalBase_transition (negative b : Bool) (p : LowSource b) :
    canonicalBase negative b (transition negative b p) = basePoint b p := by
  cases b
  · change (normalRadius + (‖basePoint false p‖-normalRadius)) • (basePhase false p : Plane) = _
    have hr : normalRadius + (‖basePoint false p‖-normalRadius) = ‖basePoint false p‖ := by ring
    rw [hr, basePhase_reconstruct]
  · change (normalRadius - (normalRadius-‖basePoint true p‖)) •
      (phaseTwist negative (phaseTwist negative (basePhase true p)) : Plane) = _
    rw [phaseTwist_involutive]
    have hr : normalRadius - (normalRadius-‖basePoint true p‖) = ‖basePoint true p‖ := by ring
    rw [hr, basePhase_reconstruct]

@[simp] theorem canonicalNormal_transition (negative b : Bool) (p : LowSource b) :
    canonicalNormal negative b (transition negative b p) = normalPhase b p := by
  cases b
  · rfl
  · exact phaseTwist_involutive negative _

def inverseCoordinates (negative b : Bool)
    (q : LocalPlumbingBoundary.Source normalRadius portRadius) : (ℝ × ℝ) × ℝ :=
  ((BoundaryPortFlowbox.baseHomeomorph b).symm (canonicalBase negative b q),
    centeredArgument (Real.pi / 2) (canonicalNormal negative b q))

/-- Both actual Cartesian base coordinates and the actual normal angle are
read back on the whole overlap. Argument is only used on its proved window. -/
theorem inverseCoordinates_transition (negative b : Bool) (p : LowSource b) :
    inverseCoordinates negative b (transition negative b p) =
      ((p.1.1 : ℝ × ℝ), (p.1.2 : ℝ)) := by
  unfold inverseCoordinates
  rw [canonicalBase_transition, canonicalNormal_transition]
  apply Prod.ext
  · exact (BoundaryPortFlowbox.baseHomeomorph b).symm_apply_apply p.1.1
  · exact centeredArgument_phaseWindow _ _

theorem transitionHomeomorph_symm_coordinates (negative b : Bool)
    (q : range (transition negative b)) :
    inverseCoordinates negative b q.1 =
      ((((transitionHomeomorph negative b).symm q).1.1 : ℝ × ℝ),
        (((transitionHomeomorph negative b).symm q).1.2 : ℝ)) := by
  have hq : transition negative b ((transitionHomeomorph negative b).symm q) = q.1 :=
    congrArg Subtype.val ((transitionHomeomorph negative b).apply_symm_apply q)
  rw [← hq]
  exact inverseCoordinates_transition negative b _

end Poincare4D.BoundaryLocalTransition
