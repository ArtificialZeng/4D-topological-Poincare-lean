import ActualOutsideDetector

/-! An explicit, nowhere-zero phase bridge on the entire actual local
plumbing boundary. The closed L-shaped radial parameter is retained. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.PreferredFramingTraceObligation
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FramingInvariant unitInterval

abbrev LocalBoundary (s : Bool) := GlobalPlumbingBoundaryDefs.localBoundary s

def localPhysical (s : Bool) : C(LocalBoundary s,KinkyPlumbing.Ambient) :=
  ⟨fun q => KinkyPlumbing.closedRealization s (by norm_num : normalRadius ≤ portRadius) q.val,
    continuous_subtype_val.comp
      ((KinkyPlumbing.closedPlumbingHomeomorph s
        (by norm_num : normalRadius ≤ portRadius)).continuous.comp continuous_subtype_val)⟩

theorem local_physical_bounds (s : Bool) (q : LocalBoundary s) :
    normalRadius ≤ ‖(localPhysical s q).1‖ ∧ ‖(localPhysical s q).1‖ ≤ portRadius ∧
    normalRadius ≤ ‖(localPhysical s q).2‖ ∧ ‖(localPhysical s q).2‖ ≤ portRadius := by
  have hlo : normalRadius ≤ ‖(localPhysical s q).1‖ ∧ normalRadius ≤ ‖(localPhysical s q).2‖ := by
    have hq : (⟨(0 : Fin 1),q.val⟩ : FiniteKinkPlumbing.LocalPatches (oneSign s)) ∈
        FiniteKinkBoundary.localBoundary (oneSign s) := q.property
    exact (FiniteKinkBoundary.localBoundary_iff (oneSign s) _).mp hq
  have hcross := ((KinkyPlumbing.closedPlumbingHomeomorph s
    (by norm_num : normalRadius ≤ portRadius)) q.val).property
  change (‖(localPhysical s q).1‖ ≤ portRadius ∧ ‖(localPhysical s q).2‖ ≤ normalRadius) ∨
    (‖(localPhysical s q).1‖ ≤ normalRadius ∧ ‖(localPhysical s q).2‖ ≤ portRadius) at hcross
  rcases hcross with h | h
  · exact ⟨hlo.1,h.1,hlo.2,h.2.trans (by norm_num [normalRadius,portRadius])⟩
  · exact ⟨hlo.1,h.1.trans (by norm_num [normalRadius,portRadius]),hlo.2,h.2⟩

def localFirstNormal (s : Bool) : C(LocalBoundary s,PuncturedDisk portRadius) where
  toFun q := ⟨⟨(localPhysical s q).1,mem_closedBall_zero_iff.mpr (local_physical_bounds s q).2.1⟩,
    fun h => by
      change (localPhysical s q).1 = 0 at h
      have hb := (local_physical_bounds s q).1
      rw [h,norm_zero] at hb
      norm_num [normalRadius] at hb⟩
  continuous_toFun := (((localPhysical s).continuous.fst).subtype_mk _).subtype_mk _

def localSecondNormal (s : Bool) : C(LocalBoundary s,PuncturedDisk portRadius) where
  toFun q := ⟨⟨(localPhysical s q).2,mem_closedBall_zero_iff.mpr (local_physical_bounds s q).2.2.2⟩,
    fun h => by
      change (localPhysical s q).2 = 0 at h
      have hb := (local_physical_bounds s q).2.2.1
      rw [h,norm_zero] at hb
      norm_num [normalRadius] at hb⟩
  continuous_toFun := (((localPhysical s).continuous.snd).subtype_mk _).subtype_mk _

def localFirstPhase (s : Bool) : C(LocalBoundary s,Circle) :=
  (normalPhase portRadius).comp (localFirstNormal s)

def localSecondPhase (s : Bool) : C(LocalBoundary s,Circle) :=
  (normalPhase portRadius).comp (localSecondNormal s)

def localClock (s : Bool) : C(LocalBoundary s,I) where
  toFun q := ⟨(portRadius-‖(localPhysical s q).1‖+‖(localPhysical s q).2‖-normalRadius) /
      (2*(portRadius-normalRadius)),by
    have hb := local_physical_bounds s q
    norm_num [portRadius,normalRadius] at hb ⊢
    constructor <;> linarith [hb.1,hb.2.1,hb.2.2.1,hb.2.2.2]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (((continuous_const.sub (localPhysical s).continuous.fst.norm).add
      (localPhysical s).continuous.snd.norm).sub continuous_const).div_const _

def bridgeMain (s : Bool) : C(LocalBoundary s,Plane) where
  toFun q := (2 : ℂ) *
    (FiniteOuterTorusTwist.phaseCoordinate ((((localClock s q : I) : ℝ)/2 : ℝ) : loopCircle) : Circle)
  continuous_toFun := by
    have h : Continuous (fun q : LocalBoundary s =>
        (((localClock s q : I) : ℝ)/2 : ℝ)) :=
      (continuous_subtype_val.comp (localClock s).continuous).div_const 2
    exact continuous_const.mul (continuous_subtype_val.comp
      (FiniteOuterTorusTwist.phaseCoordinate.continuous.comp
        ((AddCircle.continuous_mk' (1 : ℝ)).comp h)))

def bridgePerturbation (s : Bool) : C(LocalBoundary s,Plane) where
  toFun q := (portRadius : ℂ) *
    ((((1-((localClock s q : I) : ℝ) : ℝ) : ℂ) * (localFirstPhase s q : Circle)) +
      ((((localClock s q : I) : ℝ) : ℂ) * KinkyPlumbing.planeTwist s (localSecondPhase s q : Circle)))
  continuous_toFun := by
    have ht : Continuous (fun q : LocalBoundary s => ((localClock s q : I) : ℝ)) :=
      continuous_subtype_val.comp (localClock s).continuous
    have hu := continuous_subtype_val.comp (localFirstPhase s).continuous
    have hv := (KinkyPlumbing.planeTwist s).continuous.comp
      (continuous_subtype_val.comp (localSecondPhase s).continuous)
    exact continuous_const.mul
      (((Complex.continuous_ofReal.comp (continuous_const.sub ht)).mul hu).add
        ((Complex.continuous_ofReal.comp ht).mul hv))

theorem bridgeMain_norm (s : Bool) (q : LocalBoundary s) : ‖bridgeMain s q‖ = 2 := by
  simp [bridgeMain]

theorem bridgePerturbation_norm_le (s : Bool) (q : LocalBoundary s) :
    ‖bridgePerturbation s q‖ ≤ portRadius := by
  let t : ℝ := localClock s q
  have ht0 : 0 ≤ t := (localClock s q).property.1
  have ht1 : t ≤ 1 := (localClock s q).property.2
  have h := norm_add_le
    (((1-t : ℝ) : ℂ) * (localFirstPhase s q : Circle))
    ((t : ℂ) * KinkyPlumbing.planeTwist s (localSecondPhase s q : Circle))
  have hsum : ‖(((1-t : ℝ) : ℂ) * (localFirstPhase s q : Circle)) +
      ((t : ℂ) * KinkyPlumbing.planeTwist s (localSecondPhase s q : Circle))‖ ≤ 1 := by
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht1),abs_of_nonneg ht0,
      KinkyPlumbing.norm_planeTwist,Circle.norm_coe,mul_one,sub_add_cancel] using h
  change ‖(portRadius : ℂ) * _‖ ≤ portRadius
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num [portRadius])]
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num [portRadius])).trans_eq (mul_one _)

def bridgeValue (s : Bool) : C(LocalBoundary s,Plane) := bridgeMain s + bridgePerturbation s

theorem bridgeValue_ne_zero (s : Bool) (q : LocalBoundary s) : bridgeValue s q ≠ 0 := by
  intro h
  have he : bridgeMain s q = -bridgePerturbation s q := eq_neg_of_add_eq_zero_left h
  have hn := bridgeMain_norm s q
  rw [he,norm_neg] at hn
  have hb := bridgePerturbation_norm_le s q
  rw [hn] at hb
  norm_num [portRadius] at hb

def bridgePhase (s : Bool) : C(LocalBoundary s,Circle) where
  toFun q := phase (bridgeValue s q) (bridgeValue_ne_zero s q)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (bridgeValue s).continuous.div
      (Complex.continuous_ofReal.comp (bridgeValue s).continuous.norm)
      (fun q => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (bridgeValue_ne_zero s q)))

/-- Explicit circle-valued map on the actual ENTIRE local plumbing boundary.
The two full port equalities with outsideDetector are not asserted here. -/
def localDetector (s : Bool) : C(LocalBoundary s,Circle) where
  toFun q := (localFirstPhase s q) ^ signExponent s * localSecondPhase s q *
    (bridgePhase s q) ^ signExponent s
  continuous_toFun :=
    (((localFirstPhase s).continuous.zpow (signExponent s)).mul
      (localSecondPhase s).continuous).mul ((bridgePhase s).continuous.zpow (signExponent s))

end Poincare4D.PreferredFramingTraceObligation
