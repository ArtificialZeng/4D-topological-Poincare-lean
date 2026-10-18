import Round2ActualRoofTori
import Poincare4D.ExplicitFiniteTubeProtection

/-! Actual replacement solid torus in the same filled quotient. Immediate
consumer: compression of the actual parent page described in CONSTRUCTION.md,
and then the still-unproved full retained solid-torus pair homeomorphism.
No parent page, unknotting map, or relative-standardness certificate is an input.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.Round3ActualSurgeryBoundary
open Set Metric Topology
open DifferentialGeometry.Topology ReferenceCancellation

/- Immediate consumer: `sphereCoordinates`.
This is an explicit chart on the known unmarked ball, not a new recognition
assumption or a claimed normalization of its retained attaching torus. -/
private def unitProductCross :
    closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 ≃ₜ
      KinkyPlumbing.closedCrossSet 1 1 :=
  (Homeomorph.Set.prod _ _).symm.trans
    (Homeomorph.setCongr (by
      ext z
      simp [KinkyPlumbing.closedCrossSet, KinkyPlumbing.closedTube]))

/- Immediate consumer: `replacement_mem_sphere`.
The existing cancellation is used unchanged; both product factors are then
put in the existing explicit radial cross-ball chart. -/
def sphereCoordinates (sign : Fin 1 → Bool) :
    FiniteSingleCancellation.Filled sign ≃ₜ
      closedBall (0 : ClosedCrossBall.E4) 1 :=
  (FiniteSingleCancellation.cancellation sign).trans
    (((BoundaryTubeMarking.diskScale 2 1 (by norm_num) (by norm_num)).prodCongr
      (BoundaryTubeMarking.diskScale (FiniteSingleCancellation.tubeRadius sign) 1
        (FiniteSingleCancellation.tubeRadius_pos sign) (by norm_num))).trans
          (unitProductCross.trans (ClosedCrossBall.homeomorph
            (by norm_num : (0 : ℝ) < 1) (by norm_num))))

/- Immediate consumers: `replacement_coordinates`, `replacement_gluing`.
This is the actual complete FREE boundary D2 x S1 of the attached child.
The other boundary S1 x D2 is the existing full generator attachment. -/
def replacement (sign : Fin 1 → Bool) :
    C(Disk × sphere (0 : ℂ) (FiniteSingleCancellation.tubeRadius sign),
      FiniteSingleCancellation.Filled sign) :=
  ⟨fun p => (FiniteSingleCancellation.filledToSingle sign).symm
      (adjunctionCell (attachingInclusion (FiniteSingleCancellation.tubeRadius sign))
        (SingleKinkCancellation.restrictedTube (sign 0)
          (FiniteSingleCancellation.tubeRadius_le sign))
        (p.1, ⟨p.2, sphere_subset_closedBall p.2.property⟩)),
    (FiniteSingleCancellation.filledToSingle sign).symm.continuous.comp
      ((continuous_adjunctionCell _ _).comp
        (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))⟩

/- Immediate consumers: `replacement_mem_sphere`, `replacement_isClosedEmbedding`.
The entire attached-child disk and entire transverse circle are retained. -/
theorem replacement_coordinates (sign : Fin 1 → Bool)
    (p : Disk × sphere (0 : ℂ) (FiniteSingleCancellation.tubeRadius sign)) :
    ((FiniteSingleCancellation.cancellation sign (replacement sign p)).1 : ℂ) =
        (SingleKinkCancellation.diskShift p.1 : ℂ) ∧
      ((FiniteSingleCancellation.cancellation sign (replacement sign p)).2 : ℂ) = (p.2 : ℂ) := by
  simp only [FiniteSingleCancellation.cancellation, replacement,
    ContinuousMap.coe_mk, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  exact ⟨SingleKinkCancellation.cancellation_cell _ _ _ _ _,
    congrArg Subtype.val (SingleKinkCancellation.cancellation_cell_normal _ _ _ _ _)⟩

/- Immediate consumer: compression of the page in the actual filled sphere.
The whole replacement solid torus, not merely the two central caps, is in S3. -/
theorem replacement_mem_sphere (sign : Fin 1 → Bool)
    (p : Disk × sphere (0 : ℂ) (FiniteSingleCancellation.tubeRadius sign)) :
    (sphereCoordinates sign (replacement sign p) : ClosedCrossBall.E4) ∈
      sphere (0 : ClosedCrossBall.E4) 1 := by
  rw [mem_sphere_zero_iff_norm]
  change ‖((ClosedCrossBall.homeomorph (by norm_num : (0 : ℝ) < 1) (by norm_num))
    (unitProductCross _ ) : ClosedCrossBall.E4)‖ = 1
  rw [ClosedCrossBall.homeomorph_norm]
  change ClosedCrossBall.crossGauge 1 1
    (((1 / 2 : ℝ) •
      ((FiniteSingleCancellation.cancellation sign (replacement sign p)).1 : ℂ)),
    ((1 / FiniteSingleCancellation.tubeRadius sign : ℝ) •
      ((FiniteSingleCancellation.cancellation sign (replacement sign p)).2 : ℂ))) = 1
  rw [(replacement_coordinates sign p).1, (replacement_coordinates sign p).2]
  have hz : ‖(1 / 2 : ℝ) • (SingleKinkCancellation.diskShift p.1 : ℂ)‖ ≤ 1 := by
    rw [norm_smul]
    have h := mem_closedBall_zero_iff.mp (SingleKinkCancellation.diskShift p.1).property
    norm_num at *
    linarith
  have hw : ‖(1 / FiniteSingleCancellation.tubeRadius sign : ℝ) • (p.2 : ℂ)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg
      (one_div_pos.mpr (FiniteSingleCancellation.tubeRadius_pos sign)).le,
      mem_sphere_zero_iff_norm.mp p.2.property]
    exact one_div_mul_cancel (FiniteSingleCancellation.tubeRadius_pos sign).ne'
  simp only [ClosedCrossBall.crossGauge, div_one, hw, max_eq_right hz, min_self]

/- Immediate consumer: compression of the actual page; no self-identification
of the replacement torus is introduced by the existing attachment quotient. -/
theorem replacement_isClosedEmbedding (sign : Fin 1 → Bool) :
    IsClosedEmbedding (replacement sign) := by
  apply (replacement sign).continuous.isClosedEmbedding
  intro p q h
  have he := congrArg (FiniteSingleCancellation.cancellation sign) h
  have hb := congrArg (fun x => (x.1 : ℂ)) he
  have hn := congrArg (fun x => (x.2 : ℂ)) he
  rw [(replacement_coordinates sign p).1, (replacement_coordinates sign q).1] at hb
  rw [(replacement_coordinates sign p).2, (replacement_coordinates sign q).2] at hn
  exact Prod.ext (SingleKinkCancellation.diskShift.injective (Subtype.ext hb)) (Subtype.ext hn)

/-- The complete boundary torus of the actual replacement is glued to the
actual explicit finite generator tube with exactly the original transverse
circle parameter. This checks the full surgery-edge framing equation. -/
theorem replacement_gluing (sign : Fin 1 → Bool)
    (θ : loopCircle)
    (w : sphere (0 : ℂ) (FiniteSingleCancellation.tubeRadius sign)) :
    replacement sign (diskBoundary (FiniteOuterTorusTwist.phaseCoordinate θ), w) =
      CoreFramedTubeBridge.parentInclusion sign
        FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns
        (ExplicitFiniteGeneratorTubes.tube sign 0
          (θ, ⟨w, sphere_subset_closedBall w.property⟩)) := by
  apply (FiniteSingleCancellation.filledToSingle sign).injective
  change (FiniteSingleCancellation.filledToSingle sign)
    ((FiniteSingleCancellation.filledToSingle sign).symm _) = _
  rw [Homeomorph.apply_symm_apply, FiniteSingleCancellation.filledToSingle_parent,
    CoreFramedTubeBridge.SingleKink.homeomorph_tube]
  exact adjunction_coherence
    (attachingInclusion (FiniteSingleCancellation.tubeRadius sign))
    (SingleKinkCancellation.restrictedTube (sign 0)
      (FiniteSingleCancellation.tubeRadius_le sign))
    (θ, ⟨w, sphere_subset_closedBall w.property⟩)

/- Immediate consumer: `replacement_disjoint_outer`.
This identifies the constructed free-face map with the actual child
inclusion, using the existing full child-coordinate comparison. -/
private theorem replacement_children (sign : Fin 1 → Bool)
    (p : Disk × sphere (0 : ℂ) (FiniteSingleCancellation.tubeRadius sign)) :
    replacement sign p =
      CoreFramedTubeBridge.childrenInclusion sign
        FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns
        ((FiniteSingleCancellation.childrenCoordinates
          (FiniteSingleCancellation.tubeRadius_pos sign)).symm
            (p.1, ⟨p.2, sphere_subset_closedBall p.2.property⟩)) := by
  apply (FiniteSingleCancellation.filledToSingle sign).injective
  change (FiniteSingleCancellation.filledToSingle sign)
    ((FiniteSingleCancellation.filledToSingle sign).symm _) = _
  rw [Homeomorph.apply_symm_apply, FiniteSingleCancellation.filledToSingle_children,
    Homeomorph.apply_symm_apply]

/-- The actual surgery replacement is disjoint from the entire retained
corrected outer solid torus, including its closed normal-disk edge. -/
theorem replacement_disjoint_outer (sign : Fin 1 → Bool) :
    Disjoint (range (replacement sign))
      (range (fun a : FiniteKinkPorts.OuterTorus 1 =>
        CoreFramedTubeBridge.parentInclusion sign
          FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns
          (FiniteCorrectedOuterMark.correctedMark sign a))) := by
  rw [disjoint_left]
  rintro x ⟨p, rfl⟩ ⟨a, ha⟩
  rw [replacement_children] at ha
  have hi := FiniteKinkMarkedAttachment.injective_parentMark
    (CoreFramedTubeBridge.explicitAttachMap sign FiniteSingleCancellation.zeroCount)
    (fun k => (CoreFramedTubeBridge.isClosedEmbedding_explicitAttachMap sign
      FiniteSingleCancellation.zeroCount k).injective)
    (CoreFramedTubeBridge.disjoint_explicitAttachMaps sign FiniteSingleCancellation.zeroCount)
  obtain ⟨t, _, ht⟩ := (adjunction_cell_eq_lower_iff
    (CoreFramedTubeBridge.correctedChildMark FiniteSingleCancellation.childSigns)
    (FiniteKinkMarkedAttachment.parentMark
      (CoreFramedTubeBridge.explicitAttachMap sign FiniteSingleCancellation.zeroCount))
    hi _ _).mp ha.symm
  apply ExplicitFiniteGeneratorTubes.tube_avoids_outerCollar sign t.1
    (FiniteOuterCoordinates.torusCoordinates 0
      (ExplicitFiniteGeneratorTubes.radius sign t.1)
      (ExplicitFiniteGeneratorTubes.radius_pos sign t.1) t.2)
  refine ⟨(FiniteCorrectedOuterMark.markingTwist sign a, 0), ?_⟩
  rw [FiniteChildOuterCollar.collar_zero]
  exact ht.symm

/- Immediate consumer: `cap`.
These are the two actual transverse-circle points, not points in the open
normal disk. Using interior points would not give boundary compression caps. -/
def capNormal (sign : Fin 1 → Bool) (side : Bool) :
    sphere (0 : ℂ) (FiniteSingleCancellation.tubeRadius sign) :=
  ⟨((if side then FiniteSingleCancellation.tubeRadius sign else
      -FiniteSingleCancellation.tubeRadius sign : ℝ) : ℂ), by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs]
    cases side <;> simp [abs_of_pos (FiniteSingleCancellation.tubeRadius_pos sign)]⟩

/- Immediate consumers: `cap_mem_sphere`, `cap_gluing`, `caps_disjoint`.
The two actual closed compression disks in the attached child's free face. -/
def cap (sign : Fin 1 → Bool) (side : Bool) :
    C(Disk, FiniteSingleCancellation.Filled sign) :=
  (replacement sign).comp
    ⟨fun z => (z, capNormal sign side), continuous_id.prodMk continuous_const⟩

/- Immediate consumer: gluing the actual compressed parent page.
The whole disks, including their boundaries, are in the actual filled S3. -/
theorem cap_mem_sphere (sign : Fin 1 → Bool) (side : Bool) (z : Disk) :
    (sphereCoordinates sign (cap sign side z) : ClosedCrossBall.E4) ∈
      sphere (0 : ClosedCrossBall.E4) 1 :=
  replacement_mem_sphere sign (z, capNormal sign side)

/- Immediate consumer: embeddedness of the compressed page.
Neither cap is allowed to have a quotient self-identification. -/
theorem cap_isClosedEmbedding (sign : Fin 1 → Bool) (side : Bool) :
    IsClosedEmbedding (cap sign side) := by
  apply (cap sign side).continuous.isClosedEmbedding
  intro z y h
  exact congrArg Prod.fst ((replacement_isClosedEmbedding sign).injective h)

/- Immediate consumer: embeddedness of the compressed page.
The two entire boundary compression disks are disjoint in the actual quotient. -/
theorem caps_disjoint (sign : Fin 1 → Bool) :
    Disjoint (range (cap sign false)) (range (cap sign true)) := by
  rw [disjoint_left]
  rintro x ⟨z, rfl⟩ ⟨y, hy⟩
  have he := (replacement_isClosedEmbedding sign).injective hy
  have h := congrArg (fun p => ((p.2 : ℂ).re)) he
  change FiniteSingleCancellation.tubeRadius sign =
    -FiniteSingleCancellation.tubeRadius sign at h
  have hr := FiniteSingleCancellation.tubeRadius_pos sign
  linarith

/-- Each full cap boundary is exactly its specified actual tube longitude.
The parent page needed to glue these caps to a spanning disk is still missing. -/
theorem cap_gluing (sign : Fin 1 → Bool) (side : Bool) (θ : loopCircle) :
    cap sign side (diskBoundary (FiniteOuterTorusTwist.phaseCoordinate θ)) =
      CoreFramedTubeBridge.parentInclusion sign
        FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns
        (ExplicitFiniteGeneratorTubes.tube sign 0
          (θ, ⟨capNormal sign side, sphere_subset_closedBall
            (capNormal sign side).property⟩)) :=
  replacement_gluing sign θ (capNormal sign side)

end Poincare4D.Round3ActualSurgeryBoundary
