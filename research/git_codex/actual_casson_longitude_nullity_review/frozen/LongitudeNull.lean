import PushoffDisk

/-!
# CL-ACTUAL-THREE-STAGE-MERIDIAN, CP2 leaves L4b/L4c: the tube longitude is null (proof)

We prove the frozen `longitudeNullTarget`.

- **L4b (`longitudeAt`, ascent).** The descended parent longitude at time `t` lies in `T₃ − C₁₋₂` for all
  `0 ≤ t < 1`:
  - for `t > 0` by the L2b membership `descendedAt_mem` (`tubeNormalAt_one`);
  - at `t = 0` through the depth-0 corrected seam (`seam_zero`), where it is the child's corrected
    parallel.
  So the time-`s` longitude is freely homotopic to the corrected parallel by running the SDR time from
  `s` down to `0`.
- **L4c (`correctedParallel_null`).** The corrected parallel bounds the child's pushoff disk
  (`PushoffDisk`), whose hole loops are null by the depth-2 cores (`ChildTorus`).
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ThreeStageMeridian

open Set Metric Topology unitInterval Function
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open FiniteOuterTorusTwist (phaseCoordinate phaseCoordinate_real)
open FiniteKinkPorts (Label center outerRadius)

/-! ### L4b: the descended parent longitude ascends to the corrected parallel -/

theorem tubeNormalAt_one (m : ℕ) (b : sphere (0 : Plane) (outerRadius m)) :
    tubeNormalAt m b 1 ⟨1, by simp⟩ = (b, longitudeNormal) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change meridianRadius • (((1 : Circle) : ℂ) * 1) = ((meridianRadius : ℝ) : ℂ)
  simp [Complex.real_smul]

theorem seam_zero (T : LevelTree) (v : Vertex T 1) (a : FiniteKinkPorts.OuterTorus (T.kinkCount 1 v)) :
    blockIn T 0 (parentOf T v)
        (CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (parentOf T v)) (fun _ => T.kinkCount 1 v) (kinkOf T v) a) =
      blockIn T 1 v (FiniteCorrectedOuterMark.correctedMark (T.sign 1 v) a) :=
  Quotient.sound (Relation.EqvGen.rel _ _
    (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Edge.seam 0 v a))

/-- The descended parent longitude point at time `t`. -/
def longitudeAt (T : LevelTree) (v : Vertex T 1) (t : I) (θ : loopCircle) : BlockUnion T :=
  blockIn T 0 (parentOf T v) (FiniteKinkRetraction.homotopyFun (T.sign 0 (parentOf T v))
    (t, CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (parentOf T v)) (fun _ => T.kinkCount 1 v) (kinkOf T v)
      (bdry _ (faceTheta (T.sign 0 (parentOf T v) (kinkOf T v))) θ, longitudeNormal)))

theorem longitudeAt_zero (T : LevelTree) (v : Vertex T 1) (θ : loopCircle) :
    longitudeAt T v 0 θ =
      (correctedParallelLoop T v (faceTheta (T.sign 0 (parentOf T v) (kinkOf T v))) θ).val := by
  unfold longitudeAt
  rw [FiniteKinkRetraction.homotopyFun_zero, seam_zero]
  rfl

theorem longitudeAt_mem (T : LevelTree) (v : Vertex T 1) (t : I) (ht : (t : ℝ) < 1) (θ : loopCircle) :
    longitudeAt T v t θ ∈ threeStagePrefix T \ lowSpine T := by
  rcases eq_or_lt_of_le t.2.1 with h0 | h0
  · obtain rfl : t = 0 := Subtype.ext h0.symm
    rw [longitudeAt_zero]
    exact (correctedParallelLoop T v _ θ).2
  · have h := descendedAt_mem T v (bdry _ (faceTheta (T.sign 0 (parentOf T v) (kinkOf T v))) θ) 1 t ht h0
      ⟨1, by simp⟩
    unfold descendedAt at h
    change blockIn T 0 (parentOf T v) (FiniteKinkRetraction.homotopyFun _ (t,
      CoreFramedTubeBridge.explicitAttachMap _ _ _ (tubeNormalAt _ _ 1 ⟨1, _⟩))) ∈ _ at h
    rw [tubeNormalAt_one] at h
    exact h

theorem continuous_longitudeAt (T : LevelTree) (v : Vertex T 1) {Y : Type*} [TopologicalSpace Y]
    (f : Y → I) (g : Y → loopCircle) (hf : Continuous f) (hg : Continuous g) :
    Continuous fun y => longitudeAt T v (f y) (g y) :=
  (blockIn T 0 (parentOf T v)).continuous.comp ((FiniteKinkRetraction.continuous_homotopyFun _).comp
    (hf.prodMk ((CoreFramedTubeBridge.explicitAttachMap _ _ _).continuous.comp
      (((continuous_bdry _ _).comp hg).prodMk continuous_const))))

/-- The ascent time `(1 - t) s`. -/
def ascentTime (s t : I) : I :=
  ⟨(1 - (t : ℝ)) * s, by
    constructor
    · exact mul_nonneg (by linarith [t.2.2]) s.2.1
    · nlinarith [t.2.1, t.2.2, s.2.1, s.2.2]⟩

/-- **L4b + L4c.** -/
theorem longitudeNull_holds : longitudeNullTarget := by
  intro T v s hs0 hs
  have hlt : ∀ t : I, ((ascentTime s t : I) : ℝ) < 1 := fun t => by
    change (1 - (t : ℝ)) * s < 1
    nlinarith [t.2.1, t.2.2, s.2.1]
  let L : C(loopCircle, ThreeStageLowSpineComplement T) :=
    ⟨fun θ => ⟨longitudeAt T v s θ, longitudeAt_mem T v s hs θ⟩,
      (continuous_longitudeAt T v _ _ continuous_const continuous_id).subtype_mk _⟩
  have hasc : Continuous fun t : I => ascentTime s t := by
    unfold ascentTime
    exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).subtype_mk _
  have hcont : Continuous fun p : I × loopCircle => longitudeAt T v (ascentTime s p.1) p.2 :=
    continuous_longitudeAt T v _ _ (hasc.comp continuous_fst) continuous_snd
  have h0 : ascentTime s 0 = s := Subtype.ext (by change (1 - ((0 : I) : ℝ)) * s = s; simp)
  have h1 : ascentTime s 1 = 0 := Subtype.ext (by change (1 - ((1 : I) : ℝ)) * s = 0; simp)
  let A : ContinuousMap.Homotopy L (correctedParallelLoop T v (faceTheta (T.sign 0 (parentOf T v) (kinkOf T v)))) :=
    { toFun := fun p => ⟨longitudeAt T v (ascentTime s p.1) p.2, longitudeAt_mem T v _ (hlt p.1) p.2⟩
      continuous_toFun := hcont.subtype_mk _
      map_zero_left := fun θ => by
        apply Subtype.ext
        change longitudeAt T v (ascentTime s 0) θ = longitudeAt T v s θ
        rw [h0]
      map_one_left := fun θ => by
        apply Subtype.ext
        change longitudeAt T v (ascentTime s 1) θ = _
        rw [h1, longitudeAt_zero] }
  obtain ⟨x, ⟨F⟩⟩ := correctedParallel_null T v (faceTheta (T.sign 0 (parentOf T v) (kinkOf T v)))
  let H := A.trans F
  refine ⟨H.toContinuousMap, fun θ => ?_, x, fun θ => H.apply_one θ⟩
  change (H (0, θ)).val = _
  rw [H.apply_zero]
  rfl

end Poincare4D.ThreeStageMeridian
