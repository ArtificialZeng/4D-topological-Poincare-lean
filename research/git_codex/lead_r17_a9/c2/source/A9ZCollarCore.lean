import A9ZCollarFullTrack

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Metric Topology Filter
open scoped ContDiff

namespace Poincare4D.A9Y
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount)
open FiniteKinkPorts (outerRadius)
open DifferentialGeometry.Topology (loopCircle)
open A9X

namespace CollarPortParams
variable {Q : LevelTree} {S : SmoothStage Q 2} {a : PortIndex Q 1} (P : CollarPortParams S a)

/-! ### Quotient descent to `collarCylinderTrack`, `collarTrack`, and `collarCore` -/

private def cylQuotMap (Q : LevelTree) (a : PortIndex Q 1) :
    unitInterval × unitInterval × unitInterval →
      unitInterval × (sphere (0 : ℂ) (outerRadius (childCount Q 1 a)) × unitInterval) :=
  fun p => (p.1, ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (p.2.2.val : loopCircle), p.2.1))

private theorem cylQuotMap_surj (Q : LevelTree) (a : PortIndex Q 1) : Function.Surjective (cylQuotMap Q a) := by
  rintro ⟨m, w, u⟩
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a) w)
  let τ : unitInterval := ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  refine ⟨(m, u, τ), Prod.ext rfl (Prod.ext ?_ rfl)⟩
  have hcoe : (τ.val : loopCircle) = (t : loopCircle) := by
    change ((Int.fract t : ℝ) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ))
    rw [Int.fract, QuotientAddGroup.eq]
    change -(t - (⌊t⌋ : ℝ)) + t ∈ AddSubgroup.zmultiples (1 : ℝ)
    refine ⟨⌊t⌋, ?_⟩; simp only [zsmul_eq_mul, mul_one]; ring
  dsimp [cylQuotMap]; rw [hcoe, ht, Homeomorph.symm_apply_apply]

private theorem fullTrackRaw_factors {p q : unitInterval × unitInterval × unitInterval}
    (h : cylQuotMap Q a p = cylQuotMap Q a q) :
    P.fullTrackRaw p.1 p.2.1 p.2.2 = P.fullTrackRaw q.1 q.2.1 q.2.2 := by
  have hm : p.1 = q.1 := congrArg (fun x => x.1) h
  have hu : p.2.1 = q.2.1 := congrArg (fun x => x.2.2) h
  have hτ : (p.2.2.val : loopCircle) = (q.2.2.val : loopCircle) :=
    (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm.injective (congrArg (fun x => x.2.1) h)
  rw [QuotientAddGroup.eq] at hτ
  obtain ⟨k, hk⟩ := hτ
  have hdiff : q.2.2.val - p.2.2.val = (k : ℝ) := by
    have : -(p.2.2.val) + q.2.2.val = k • (1 : ℝ) := hk.symm
    simp [zsmul_eq_mul] at this; linarith
  have hk_lo : (-1 : ℤ) ≤ k := by exact_mod_cast (by linarith [p.2.2.2.2, q.2.2.2.1] : (-1 : ℝ) ≤ (k : ℝ))
  have hk_hi : k ≤ 1 := by exact_mod_cast (by linarith [p.2.2.2.1, q.2.2.2.2] : (k : ℝ) ≤ 1)
  rw [hm, hu]
  interval_cases k
  · have hp1 : p.2.2 = 1 := Subtype.ext (by change p.2.2.val = 1; push_cast at hdiff; linarith [p.2.2.2.2, q.2.2.2.1])
    have hq0 : q.2.2 = 0 := Subtype.ext (by change q.2.2.val = 0; push_cast at hdiff; linarith [p.2.2.2.2, q.2.2.2.1])
    rw [hp1, hq0]; exact (P.fullTrackRaw_zero_eq_one q.1 q.2.1).symm
  · have heq : p.2.2 = q.2.2 := Subtype.ext (by push_cast at hdiff; linarith)
    rw [heq]
  · have hp0 : p.2.2 = 0 := Subtype.ext (by change p.2.2.val = 0; push_cast at hdiff; linarith [p.2.2.2.1, q.2.2.2.2])
    have hq1 : q.2.2 = 1 := Subtype.ext (by change q.2.2.val = 1; push_cast at hdiff; linarith [p.2.2.2.1, q.2.2.2.2])
    rw [hp0, hq1]; exact P.fullTrackRaw_zero_eq_one q.1 q.2.1

def collarCylinderTrack :
    C(unitInterval × (sphere (0 : ℂ) (outerRadius (childCount Q 1 a)) × unitInterval), Stage Q 2) :=
  let f : unitInterval × (sphere (0 : ℂ) (outerRadius (childCount Q 1 a)) × unitInterval) → Stage Q 2 :=
    fun x => let p := (cylQuotMap_surj Q a x).choose; P.fullTrackRaw p.1 p.2.1 p.2.2
  have hcomp : f ∘ cylQuotMap Q a = fun p => P.fullTrackRaw p.1 p.2.1 p.2.2 := funext fun p =>
    P.fullTrackRaw_factors (cylQuotMap_surj Q a (cylQuotMap Q a p)).choose_spec
  have hqCont : Continuous (cylQuotMap Q a) :=
    continuous_fst.prodMk (((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm.continuous.comp
      (QuotientAddGroup.continuous_mk.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))).prodMk
      (continuous_fst.comp continuous_snd))
  have hqQuot : Topology.IsQuotientMap (cylQuotMap Q a) :=
    (hqCont.isClosedMap).isQuotientMap hqCont (cylQuotMap_surj Q a)
  ⟨f, hqQuot.continuous_iff.mpr (hcomp.symm ▸ P.continuous_fullTrackRaw)⟩

theorem collarCylinderTrack_eval (m u τ : unitInterval) :
    P.collarCylinderTrack (m, ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (τ.val : loopCircle), u)) =
      P.fullTrackRaw m u τ :=
  P.fullTrackRaw_factors (cylQuotMap_surj Q a (cylQuotMap Q a (m, u, τ))).choose_spec

theorem collarCylinderTrack_glue (m : unitInterval) (z : sphere (0 : ℂ) P.r) :
    extendedCoreDiskStage Q a ⟨z.val, z.property.le⟩ = P.collarCylinderTrack (m, (z, 1)) := by
  obtain ⟨⟨m', u', τ'⟩, h⟩ := cylQuotMap_surj Q a (m, (z, 1))
  have hz : (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (τ'.val : loopCircle) = z :=
    congrArg (fun x => x.2.1) h
  rw [← hz, P.collarCylinderTrack_eval, P.fullTrackRaw_u1, hz]; exact extendedCore_boundary_agrees Q a z

theorem collarCylinderTrack_off_lower (m : unitInterval)
    (p : sphere (0 : ℂ) P.r × unitInterval) (hp : 0 < p.2.val) :
    P.collarCylinderTrack (m, p) ∉ lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1 := by
  obtain ⟨⟨m', u', τ'⟩, h⟩ := cylQuotMap_surj Q a (m, p)
  have hz : (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (τ'.val : loopCircle) = p.1 :=
    congrArg (fun x => x.2.1) h
  rw [show (m, p) = (m, (p.1, p.2)) from rfl, ← hz, P.collarCylinderTrack_eval]
  exact P.fullTrackRaw_pos_off_lower m p.2 τ' hp

def collarTrack : C(unitInterval × Plane, Complement Q) :=
  coreTrack P.r_pos (extendedCoreDiskStage Q a) P.collarCylinderTrack
    P.collarCylinderTrack_glue (extendedCoreDiskStage_off Q a) P.collarCylinderTrack_off_lower

def collarCore : C(Plane, Complement Q) :=
  P.collarTrack.comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩

theorem collarTrack_proper : IsProperMap P.collarTrack := by
  apply coreTrack_proper; intro m z
  obtain ⟨⟨m', u', τ'⟩, h⟩ := cylQuotMap_surj Q a (m, (z, 0))
  have hz : (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (τ'.val : loopCircle) = z :=
    congrArg (fun x => x.2.1) h
  rw [← hz, P.collarCylinderTrack_eval]; exact P.fullTrackRaw_u0_mem_lower m τ'

theorem collarCore_proper : IsProperMap P.collarCore := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨P.collarCore.continuous, fun K hK => ?_⟩
  let L := P.collarTrack ⁻¹' K ∩ {p | p.1 = 1}
  have hL : IsCompact L := (P.collarTrack_proper.isCompact_preimage hK).inter_right
    (isClosed_eq continuous_fst continuous_const)
  convert hL.image continuous_snd using 1
  ext z; constructor
  · intro hz; exact ⟨(1, z), ⟨hz, rfl⟩, rfl⟩
  · rintro ⟨⟨m, w⟩, ⟨hm, he⟩, rfl⟩; change m = 1 at he; subst m; exact hm

theorem collarTrack_disk (m : unitInterval) (z : closedBall (0 : ℂ) P.r) :
    (P.collarTrack (m, z.val)).val = extendedCoreDiskStage Q a z :=
  coreTrackStage_disk P.r_pos _ _ _ m z

theorem collarTrack_cylinder (m : unitInterval) (z : coreExterior P.r) :
    (P.collarTrack (m, z.val)).val = P.collarCylinderTrack (m, coreExteriorCoordinates P.r_pos z) :=
  coreTrackStage_cylinder P.r_pos _ _ _ m z

theorem collarTrack_zero (z : Plane) : P.collarTrack (0, z) = actualExtendedCore Q a z := by
  apply Subtype.ext
  rcases le_total ‖z‖ P.r with h | h
  · let p : closedBall (0 : ℂ) P.r := ⟨z, mem_closedBall_zero_iff.mpr h⟩
    exact (P.collarTrack_disk 0 p).trans (corePlaneMapStage_disk P.r_pos _ _ _ p).symm
  · let p : coreExterior P.r := ⟨z, h⟩
    rw [P.collarTrack_cylinder 0 p]
    refine Eq.trans ?_ (corePlaneMapStage_cylinder P.r_pos _ _ _ p).symm
    obtain ⟨⟨m', u', τ'⟩, hq⟩ := cylQuotMap_surj Q a (0, coreExteriorCoordinates P.r_pos p)
    have hz : (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (τ'.val : loopCircle) =
        (coreExteriorCoordinates P.r_pos p).1 := congrArg (fun x => x.2.1) hq
    rw [show coreExteriorCoordinates P.r_pos p = ((coreExteriorCoordinates P.r_pos p).1, (coreExteriorCoordinates P.r_pos p).2) from rfl,
      ← hz, P.collarCylinderTrack_eval, P.fullTrackRaw_m0, hz]

theorem collarTrack_one (z : Plane) : P.collarTrack (1, z) = P.collarCore z := rfl

theorem collarTrack_fixed (m : unitInterval) (z : Plane) (hz : z ∉ joinSupportR2 a) :
    P.collarTrack (m, z) = actualExtendedCore Q a z := by
  have hlt := not_mem_joinSupportR2_norm_lt a hz
  let p : closedBall (0 : ℂ) P.r := ⟨z, mem_closedBall_zero_iff.mpr hlt.le⟩
  exact Subtype.ext ((P.collarTrack_disk m p).trans (corePlaneMapStage_disk P.r_pos _ _ _ p).symm)

theorem collarCore_disk (z : closedBall (0 : ℂ) P.r) :
    (P.collarCore z.val).val = extendedCoreDiskStage Q a z := P.collarTrack_disk 1 z

theorem collarCore_cylinder (z : coreExterior P.r) :
    (P.collarCore z.val).val = P.collarCylinderTrack (1, coreExteriorCoordinates P.r_pos z) :=
  P.collarTrack_cylinder 1 z

end CollarPortParams
end Poincare4D.A9Y
