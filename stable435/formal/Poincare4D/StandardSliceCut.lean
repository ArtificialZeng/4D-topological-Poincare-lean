import Poincare4D.RadialBodyBall
import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.BasedCircle

/-! The independent dotted complement cut along its actual constant-phase
three-cell.  The whole quotient fibers identify only corresponding endpoint
points; the complete reference tube has a literal lifted cylinder. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.StandardSliceCut
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology FiniteOuterTorusTwist StandardDottedComplement

abbrev CutSpace (ε : ℝ) := I × radialBody ε

theorem isCompact_radialBody (ε : ℝ) : IsCompact (radialBody ε) := by
  have he : radialBody ε = CocoreBall.linearCoordinates ⁻¹' cap ε := by
    rw [← image_radialBody, preimage_image_eq _ CocoreBall.linearCoordinates.injective]
  rw [he]
  exact CocoreBall.linearCoordinates.isCompact_preimage.mpr (isCompact_cap ε)

instance instCompactRadialBody (ε : ℝ) : CompactSpace (radialBody ε) :=
  isCompact_iff_compactSpace.mp (isCompact_radialBody ε)

def phaseTime : C(I, Circle) :=
  ⟨fun t => phaseCoordinate ((t : ℝ) : loopCircle),
    phaseCoordinate.continuous.comp
      ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val)⟩

theorem phaseTime_surjective : Function.Surjective phaseTime := by
  intro c
  obtain ⟨t, ht⟩ := unitInterval_to_loopCircle_surjective (phaseCoordinate.symm c)
  change ((t : ℝ) : loopCircle) = phaseCoordinate.symm c at ht
  refine ⟨t, ?_⟩
  change phaseCoordinate ((t : ℝ) : loopCircle) = c
  rw [ht, Homeomorph.apply_symm_apply]

/-- The complete native interval-to-circle fibers, with both endpoints kept. -/
theorem phaseTime_eq_iff (s t : I) : phaseTime s = phaseTime t ↔
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  constructor
  · intro h
    have hc : ((s : ℝ) : loopCircle) = ((t : ℝ) : loopCircle) :=
      phaseCoordinate.injective h
    by_cases hs : s = 1 <;> by_cases ht : t = 1
    · exact Or.inl (hs.trans ht.symm)
    · have hti : (t : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨t.2.1,
        lt_of_le_of_ne t.2.2 (fun h => ht (Subtype.ext h))⟩
      have ht0 : t = 0 := by
        apply Subtype.ext
        apply (AddCircle.coe_eq_zero_iff_of_mem_Ico hti).mp
        rw [hs] at hc
        exact hc.symm.trans (AddCircle.coe_period (1 : ℝ))
      exact Or.inr (Or.inr ⟨hs, ht0⟩)
    · have hsi : (s : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨s.2.1,
        lt_of_le_of_ne s.2.2 (fun h => hs (Subtype.ext h))⟩
      have hs0 : s = 0 := by
        apply Subtype.ext
        apply (AddCircle.coe_eq_zero_iff_of_mem_Ico hsi).mp
        rw [ht] at hc
        exact hc.trans (AddCircle.coe_period (1 : ℝ))
      exact Or.inr (Or.inl ⟨hs0, ht⟩)
    · have hsi : (s : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := ⟨s.2.1,
        by simpa only [zero_add] using lt_of_le_of_ne s.2.2 (fun h => hs (Subtype.ext h))⟩
      have hti : (t : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := ⟨t.2.1,
        by simpa only [zero_add] using lt_of_le_of_ne t.2.2 (fun h => ht (Subtype.ext h))⟩
      exact Or.inl (Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico hsi hti).mp hc))
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · change phaseCoordinate ((0 : ℝ) : loopCircle) = phaseCoordinate ((1 : ℝ) : loopCircle)
      rw [AddCircle.coe_zero, AddCircle.coe_period]
    · change phaseCoordinate ((1 : ℝ) : loopCircle) = phaseCoordinate ((0 : ℝ) : loopCircle)
      rw [AddCircle.coe_zero, AddCircle.coe_period]

/-- The actual polar fold of the full cut-space onto the independent region. -/
def fold {ε : ℝ} (hε : 0 < ε) : C(CutSpace ε, Space ε) :=
  ⟨fun p => (coordinates hε).symm (phaseTime p.1, p.2),
    (coordinates hε).symm.continuous.comp
      ((phaseTime.continuous.comp continuous_fst).prodMk continuous_snd)⟩

@[simp] theorem coordinates_fold {ε : ℝ} (hε : 0 < ε) (p : CutSpace ε) :
    coordinates hε (fold hε p) = (phaseTime p.1, p.2) :=
  (coordinates hε).apply_symm_apply _

@[simp] theorem fold_value {ε : ℝ} (hε : 0 < ε) (p : CutSpace ε) :
    (fold hε p).val =
      (((p.2.val.1 : ℂ) * (phaseTime p.1 : ℂ)), p.2.val.2) := rfl

theorem fold_surjective {ε : ℝ} (hε : 0 < ε) : Function.Surjective (fold hε) := by
  intro x
  obtain ⟨t, ht⟩ := phaseTime_surjective (coordinates hε x).1
  refine ⟨(t, (coordinates hε x).2), ?_⟩
  apply (coordinates hε).injective
  rw [coordinates_fold, ht]

theorem isQuotientMap_fold {ε : ℝ} (hε : 0 < ε) : IsQuotientMap (fold hε) :=
  IsQuotientMap.of_surjective_continuous (fold_surjective hε) (fold hε).continuous

/-- All fibers are exactly the same radial point at equal times or opposite
closed endpoints. No radial point or additional trace is identified. -/
theorem fold_eq_iff {ε : ℝ} (hε : 0 < ε) (p q : CutSpace ε) :
    fold hε p = fold hε q ↔ p.2 = q.2 ∧
      (p.1 = q.1 ∨ (p.1 = 0 ∧ q.1 = 1) ∨ (p.1 = 1 ∧ q.1 = 0)) := by
  have he : fold hε p = fold hε q ↔
      (phaseTime p.1, p.2) = (phaseTime q.1, q.2) :=
    (coordinates hε).injective.eq_iff.symm.trans (by simp only [coordinates_fold])
  rw [he, Prod.mk.injEq, phaseTime_eq_iff, and_comm]

def feet (ε : ℝ) (b : Bool) : C(radialBody ε, CutSpace ε) :=
  ⟨fun p => (if b then 1 else 0, p), continuous_const.prodMk continuous_id⟩

theorem isClosedEmbedding_feet (ε : ℝ) (b : Bool) : IsClosedEmbedding (feet ε b) := by
  apply (feet ε b).continuous.isClosedEmbedding
  exact fun p q h => congrArg Prod.snd h

theorem disjoint_feet (ε : ℝ) : Disjoint (range (feet ε false)) (range (feet ε true)) := by
  rw [disjoint_left]
  rintro x ⟨p, hp⟩ ⟨q, hq⟩
  have h := congrArg (fun x : CutSpace ε => (x.1 : ℝ)) (hp.trans hq.symm)
  norm_num [feet] at h

theorem fold_feet {ε : ℝ} (hε : 0 < ε) (p : radialBody ε) :
    fold hε (feet ε false p) = fold hε (feet ε true p) :=
  (fold_eq_iff hε _ _).mpr ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

/-- The same full reference transverse disk, in the actual radial body. -/
def tubeBody {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (hr1 : r < 1)
    (hsmall : ε ^ 2 + r ^ 2 ≤ 1) : C(closedBall (0 : ℂ) r, radialBody ε) where
  toFun w := (coordinates hε (referenceTube hε hr hr1 hsmall (0, w))).2
  continuous_toFun := continuous_snd.comp
    ((coordinates hε).continuous.comp
      ((referenceTube hε hr hr1 hsmall).continuous.comp
        (continuous_const.prodMk continuous_id)))

@[simp] theorem tubeBody_value {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (hr1 : r < 1)
    (hsmall : ε ^ 2 + r ^ 2 ≤ 1) (w : closedBall (0 : ℂ) r) :
    (tubeBody hε hr hr1 hsmall w).val = (StandardKirbyReference.height w, (w : ℂ)) :=
  coordinates_referenceTube_radial hε hr hr1 hsmall (0, w)

/-- The entire tube cylinder before endpoint folding. -/
def tubeLift {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (hr1 : r < 1)
    (hsmall : ε ^ 2 + r ^ 2 ≤ 1) : C(I × closedBall (0 : ℂ) r, CutSpace ε) :=
  ⟨fun p => (p.1, tubeBody hε hr hr1 hsmall p.2),
    continuous_fst.prodMk ((tubeBody hε hr hr1 hsmall).continuous.comp continuous_snd)⟩

theorem isClosedEmbedding_tubeLift {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (hr1 : r < 1)
    (hsmall : ε ^ 2 + r ^ 2 ≤ 1) : IsClosedEmbedding (tubeLift hε hr hr1 hsmall) := by
  apply (tubeLift hε hr hr1 hsmall).continuous.isClosedEmbedding
  rintro ⟨t,w⟩ ⟨s,v⟩ h
  have ht : t = s := congrArg (fun p : CutSpace ε => p.1) h
  apply Prod.ext ht
  apply Subtype.ext
  have hh := congrArg (fun p : CutSpace ε => p.2.val.2) h
  change (tubeBody hε hr hr1 hsmall w).val.2 =
    (tubeBody hε hr hr1 hsmall v).val.2 at hh
  rw [tubeBody_value, tubeBody_value] at hh
  exact hh

theorem fold_tubeLift {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (hr1 : r < 1)
    (hsmall : ε ^ 2 + r ^ 2 ≤ 1) (p : I × closedBall (0 : ℂ) r) :
    fold hε (tubeLift hε hr hr1 hsmall p) =
      referenceTube hε hr hr1 hsmall (((p.1 : ℝ) : loopCircle), p.2) := by
  apply (coordinates hε).injective
  rw [coordinates_fold]
  change (phaseTime p.1, tubeBody hε hr hr1 hsmall p.2) = _
  apply Prod.ext
  · exact (coordinates_referenceTube_phase hε hr hr1 hsmall
      (((p.1 : ℝ) : loopCircle), p.2)).symm
  · apply Subtype.ext
    change (tubeBody hε hr hr1 hsmall p.2).val = _
    rw [tubeBody_value, coordinates_referenceTube_radial]

theorem tubeLift_endpoint {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (hr1 : r < 1)
    (hsmall : ε ^ 2 + r ^ 2 ≤ 1) (b : Bool) (w : closedBall (0 : ℂ) r) :
    tubeLift hε hr hr1 hsmall (if b then 1 else 0, w) =
      feet ε b (tubeBody hε hr hr1 hsmall w) := rfl

end Poincare4D.StandardSliceCut
