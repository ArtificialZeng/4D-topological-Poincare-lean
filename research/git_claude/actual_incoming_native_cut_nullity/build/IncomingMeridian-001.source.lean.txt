import IncomingCutGeometry

/-!
# CL-ACTUAL-INCOMING-NATIVE-CUT-NULLITY, part A2: the ORIGINAL second-core meridian contracts in `ieSet`

The explicit old chain at the ONE fixed time `s = 1/2`, each map rebuilt with codomain `ieSet T v` after a
full-range proof:
1. the seam slide `seamSlide` (depth-one interior before its last instant, M1; the original incoming corrected
   seam at the last instant, M2);
2. the slide along the child's outer circle (`outerArc`, M2 throughout);
3. the parent SDR descent `descendedAt` at the face-B parameter (M2 at time zero, M3 after);
4. the three angle families `dispRot`/`dispLin`/`dispRad` (M3);
5. the square loop contracts by the corner commutator (`ieCornerCommutator_null`).
No old existential (`seamSlide_holds`, `tubeMeridian_holds`, `torusCommutator_holds`,
`lemma41_meridian_filling`) is used.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualIncomingNativeCutNextSpec

open Set Metric Topology unitInterval Function
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open FiniteOuterTorusTwist (phaseCoordinate phaseCoordinate_real)
open ThreeStageMeridian
open ThreeStageSmoothAtlas (blockInterior)
open ThreeStageSmoothAtlas.Incoming (ieSet fVal footprint_sub)

/-! ### The square loop contracts in `ieSet` -/

section Square

variable (T : LevelTree) (v : Vertex T 1) (s : I) (hs0 : 0 < (s : ℝ)) (hs : (s : ℝ) < 1)

/-- The commutator loop at the corner, in `ieSet`. -/
def ieCornerLoop : Path (ieRootPt T v s hs0 hs _ (corner_off T v)) (ieRootPt T v s hs0 hs _ (corner_off T v)) :=
  ((ieZCorner T v s hs0 hs).trans (ieWCorner T v s hs0 hs)).trans
    ((ieZCorner T v s hs0 hs).symm.trans (ieWCorner T v s hs0 hs).symm)

/-- The `ieSet` corner loop has the literal points of the original corner loop. -/
theorem ieCornerLoop_val (t : I) : (ieCornerLoop T v s hs0 hs t).val = cornerLoop T v s hs0 hs t := by
  have hι : Continuous (Subtype.val : ieSet T v → ThreeStageLowSpineComplement T) := continuous_subtype_val
  have hz : (ieZCorner T v s hs0 hs).map hι = zCorner T v s hs0 hs := by ext; rfl
  have hw : (ieWCorner T v s hs0 hs).map hι = wCorner T v s hs0 hs := by ext; rfl
  change ((ieCornerLoop T v s hs0 hs).map hι) t = _
  rw [ieCornerLoop, Path.map_trans, Path.map_trans, Path.map_trans, ← Path.map_symm, ← Path.map_symm, hz, hw]
  rfl

theorem angleFamily_ie (D : I × sphere (0 : ℂ) 1 → ℝ × ℝ) (hDc : Continuous D)
    (hD : ∀ p, D p ≠ 0 ∧ |(D p).1| ≤ Real.pi ∧ |(D p).2| ≤ Real.pi) (p : I × sphere (0 : ℂ) 1) :
    angleFamily T v s hs0 hs D hDc hD p ∈ ieSet T v :=
  ie_of_rootTrack T v _ _ (faceLocal_boundary _ _ _) (faceLocal_ne_outerMark _ _ _) s hs0 rfl

/-- An original angle family (displacement from the puncture), with codomain `ieSet`. -/
def ieAngleFamily (D : I × sphere (0 : ℂ) 1 → ℝ × ℝ) (hDc : Continuous D)
    (hD : ∀ p, D p ≠ 0 ∧ |(D p).1| ≤ Real.pi ∧ |(D p).2| ≤ Real.pi) : C(I × sphere (0 : ℂ) 1, ieSet T v) :=
  liftIe T v (angleFamily T v s hs0 hs D hDc hD) (angleFamily_ie T v s hs0 hs D hDc hD)

include hs0 hs in
/-- **The square loop is null in `ieSet`.** -/
theorem ieSquareEnd_null (hT : CoreCassonTarget.NoTerminalVertices T) (L : C(sphere (0 : ℂ) 1, ieSet T v))
    (hL : ∀ z, fVal T v (L z) = squareLoop T v s z) : L.Nullhomotopic := by
  let G := ieAngleFamily T v s hs0 hs sqDisp continuous_sqDisp sqDisp_good
  let F : ContinuousMap.Homotopy L ((pathToCircle (ieCornerLoop T v s hs0 hs)).comp sqAngle) :=
    { toContinuousMap := G
      map_zero_left := fun z => by
        apply Subtype.ext; apply Subtype.ext
        change torusLoopPoint T v s (_ + sqDisp (0, z)) = fVal T v (L z)
        rw [hL]
        change torusLoopPoint T v s (_ + sqDisp (0, z)) = torusLoopPoint T v s (_ + Real.pi • squareDir z)
        simp [sqDisp, squareDir_eq_sqdR]
      map_one_left := fun z => by
        apply Subtype.ext; apply Subtype.ext
        obtain ⟨u, hu⟩ := unitInterval_to_loopCircle_surjective (sqAngle z)
        change ((u : ℝ) : loopCircle) = sqAngle z at hu
        change torusLoopPoint T v s (_ + sqDisp (1, z)) =
          ((pathToCircle (ieCornerLoop T v s hs0 hs) (sqAngle z)).val).val
        rw [← hu, pathToCircle_coe, ieCornerLoop_val, cornerLoop_eq]
        simp [sqDisp, ← hu, pathToCircle_coe] }
  exact nullhomotopic_of_homotopic ⟨F⟩
    (((pathToCircle_nullhomotopic_iff _).mpr (ieCornerCommutator_null T v s hs0 hs hT)).comp_left sqAngle)

end Square

/-! ### The meridian chain in `ieSet` -/

section Chain

variable (T : LevelTree) (v : Vertex T 1)

theorem meridianNormal_lt (n : ℕ) (z : sphere (0 : ℂ) 1) :
    ‖(((meridianOutside n z).2 : GlobalPlumbingPushOff.NormalDisk) : Plane)‖ < normalRadius := by
  change ‖meridianRadius • (z : ℂ)‖ < normalRadius
  rw [norm_smul, mem_sphere_zero_iff_norm.mp z.2, mul_one,
    Real.norm_of_nonneg (by norm_num [meridianRadius, normalRadius])]
  norm_num [meridianRadius, normalRadius]

/-- An outside point strictly inside both radii is a non-boundary block point. -/
theorem outside_interior {n : ℕ} (sign : Fin n → Bool) (o : FiniteKinkPorts.Outside n)
    (h1 : ‖(o.1 : Plane)‖ < FiniteKinkPorts.outerRadius n) (h2 : ‖(o.2 : Plane)‖ < normalRadius) :
    FiniteKinkPlumbing.outsideInclusion sign o ∈ blockInterior sign := by
  intro hb
  rw [FiniteKinkBoundary.outsideInclusion_mem_iff, FiniteKinkBoundary.outsideBoundary_iff] at hb
  rcases hb with h | h
  · exact absurd h (ne_of_lt h1)
  · exact absurd h (ne_of_lt h2)

theorem meridian_ie (z : sphere (0 : ℂ) 1) : secondCoreMeridian T v z ∈ ieSet T v := by
  refine ie_of_childInterior T v _ _ (outside_interior _ _ ?_ (meridianNormal_lt (T.kinkCount 1 v) z)) rfl
  change ‖meridianBase‖ < FiniteKinkPorts.outerRadius (T.kinkCount 1 v)
  have hn : (0 : ℝ) ≤ (T.kinkCount 1 v : ℝ) := Nat.cast_nonneg _
  rw [meridianBase, norm_mul, Complex.norm_two, Complex.norm_I, mul_one, FiniteKinkPorts.outerRadius]
  linarith

/-- **The ORIGINAL second-core meridian, as a loop of `ieSet`.** -/
def ieMeridian : C(sphere (0 : ℂ) 1, ieSet T v) := liftIe T v (secondCoreMeridian T v) (meridian_ie T v)

theorem seamSlide_ie (p : I × sphere (0 : ℂ) 1) : seamSlide T v p ∈ ieSet T v := by
  rcases eq_or_lt_of_le p.1.2.2 with h1 | h1
  · obtain ⟨t, z⟩ := p
    obtain rfl : t = 1 := Subtype.ext h1
    refine ie_of_outerMark T v _ (seamPoint (T.kinkCount 1 v), (meridianOutside (T.kinkCount 1 v) z).2)
      (meridianNormal_lt (T.kinkCount 1 v) z) ?_
    change blockIn T 1 v (FiniteKinkPlumbing.outsideInclusion _ (slideOutside _ (1, z))) = _
    rw [slideOutside_one]
    rfl
  · refine ie_of_childInterior T v _ _
      (outside_interior _ (slideOutside (T.kinkCount 1 v) p) ?_ (meridianNormal_lt (T.kinkCount 1 v) p.2)) rfl
    have hR := two_le_outerRadius (T.kinkCount 1 v)
    have hR4 : (4 : ℝ) ≤ FiniteKinkPorts.outerRadius (T.kinkCount 1 v) := by
      have hn : (0 : ℝ) ≤ (T.kinkCount 1 v : ℝ) := Nat.cast_nonneg _
      unfold FiniteKinkPorts.outerRadius; linarith
    have ht0 := p.1.2.1
    change ‖((slideHeight (T.kinkCount 1 v) p.1 : ℝ) : ℂ) * Complex.I‖ < _
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [(slideHeight_bounds (T.kinkCount 1 v) p.1).1])]
    unfold slideHeight
    nlinarith

theorem outerArcMark_mem (b : sphere (0 : Plane) (FiniteKinkPorts.outerRadius (T.kinkCount 1 v)))
    (p : I × sphere (0 : ℂ) 1) :
    blockIn T 1 v (FiniteKinkPlumbing.outerMark (T.sign 1 v)
      (outerArc (T.kinkCount 1 v) b p.1, (meridianOutside (T.kinkCount 1 v) p.2).2)) ∈
        threeStagePrefix T \ lowSpine T := outerMark_mem T v _ p.2

/-- The slide along the child's outer circle, in the ORIGINAL complement. -/
def outerSlide (b : sphere (0 : Plane) (FiniteKinkPorts.outerRadius (T.kinkCount 1 v))) :
    C(I × sphere (0 : ℂ) 1, ThreeStageLowSpineComplement T) :=
  ⟨fun p => ⟨_, outerArcMark_mem T v b p⟩,
    ((blockIn T 1 v).continuous.comp ((FiniteKinkPlumbing.isClosedEmbedding_outerMark _).continuous.comp
      (((continuous_outerArc _ b).comp continuous_fst).prodMk
        (continuous_snd.comp ((continuous_meridianOutside _).comp continuous_snd))))).subtype_mk _⟩

theorem outerSlide_ie (b : sphere (0 : Plane) (FiniteKinkPorts.outerRadius (T.kinkCount 1 v)))
    (p : I × sphere (0 : ℂ) 1) : outerSlide T v b p ∈ ieSet T v :=
  ie_of_outerMark T v _ _ (meridianNormal_lt (T.kinkCount 1 v) p.2) rfl

/-- **The ORIGINAL second-core meridian is null in the SAME `ieSet`** (at the fixed time `s = 1/2`). -/
theorem ieMeridian_null (hT : CoreCassonTarget.NoTerminalVertices T) : (ieMeridian T v).Nullhomotopic := by
  let s : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hs0 : 0 < (s : ℝ) := by change (0 : ℝ) < 1 / 2; norm_num
  have hs : (s : ℝ) < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  let b := faceBPoint T v
  obtain ⟨c, hc⟩ := outerMark_eq_tube T v b
  have hzero : ∀ z, blockIn T 1 v (FiniteKinkPlumbing.outerMark (T.sign 1 v)
      (b, (meridianOutside (T.kinkCount 1 v) z).2)) = descendedAt T v b c 0 z := fun z => by
    rw [hc z]
    change _ = blockIn T 0 (parentOf T v) (FiniteKinkRetraction.homotopyFun _ (0, _))
    rw [FiniteKinkRetraction.homotopyFun_zero]
  let τs : I → I := fun r => ⟨(r : ℝ) * s, unitInterval.mul_mem r.2 s.2⟩
  have hτc : Continuous τs := ((continuous_subtype_val).mul continuous_const).subtype_mk _
  have hτ0 : τs 0 = 0 := Subtype.ext (by simp [τs])
  have hτ1 : τs 1 = s := Subtype.ext (by simp [τs])
  have hτlt : ∀ r, (τs r : ℝ) < 1 := fun r => lt_of_le_of_lt (mul_le_of_le_one_left s.2.1 r.2.2) hs
  have hmem : ∀ t : I, (t : ℝ) < 1 → ∀ z, descendedAt T v b c t z ∈ threeStagePrefix T \ lowSpine T := by
    intro t ht z
    by_cases ht0 : (t : ℝ) = 0
    · obtain rfl : t = 0 := Subtype.ext ht0
      rw [← hzero z]
      exact outerMark_mem T v b z
    · exact descendedAt_mem T v b c t ht (lt_of_le_of_ne t.2.1 (Ne.symm ht0)) z
  let K₀ : C(I × sphere (0 : ℂ) 1, ThreeStageLowSpineComplement T) :=
    ⟨fun p => ⟨descendedAt T v b c (τs p.1) p.2, hmem _ (hτlt p.1) p.2⟩,
      ((continuous_descendedAt T v b c).comp ((hτc.comp continuous_fst).prodMk continuous_snd)).subtype_mk _⟩
  have hK : ∀ p, K₀ p ∈ ieSet T v := by
    intro p
    by_cases ht0 : ((τs p.1 : I) : ℝ) = 0
    · have h0 : τs p.1 = 0 := Subtype.ext ht0
      refine ie_of_outerMark T v _ (b, (meridianOutside (T.kinkCount 1 v) p.2).2)
        (meridianNormal_lt (T.kinkCount 1 v) p.2) ?_
      change descendedAt T v b c (τs p.1) p.2 = _
      rw [h0, hzero]
    · exact ie_of_rootTrack T v _ _ (CoreFramedTubeBridge.explicitAttachMap_mem_boundary _ _ _ _)
        (explicitAttach_ne_outerMark _ _ _ _) (τs p.1) (lt_of_le_of_ne (τs p.1).2.1 (Ne.symm ht0)) rfl
  let S := liftIe T v (seamSlide T v) (seamSlide_ie T v)
  let G := liftIe T v (outerSlide T v b) (outerSlide_ie T v b)
  let K := liftIe T v K₀ hK
  let A₁ := ieAngleFamily T v s hs0 hs (dispRot T v c) (continuous_dispRot T v c) (dispRot_good T v c)
  let A₂ := ieAngleFamily T v s hs0 hs (dispLin T v) (continuous_dispLin T v) (dispLin_good T v)
  let A₃ := ieAngleFamily T v s hs0 hs (dispRad T v) (continuous_dispRad T v) (dispRad_good T v)
  let e₁ : C(sphere (0 : ℂ) 1, I × sphere (0 : ℂ) 1) := ⟨fun z => (1, z), by fun_prop⟩
  let F₁ : ContinuousMap.Homotopy (ieMeridian T v) (S.comp e₁) :=
    { toContinuousMap := S
      map_zero_left := fun z => Subtype.ext (Subtype.ext (by
        change blockIn T 1 v (FiniteKinkPlumbing.outsideInclusion _ (slideOutside _ (0, z))) = _
        rw [slideOutside_zero]
        rfl))
      map_one_left := fun _ => rfl }
  let F₂ : ContinuousMap.Homotopy (S.comp e₁) (G.comp e₁) :=
    { toContinuousMap := G
      map_zero_left := fun z => Subtype.ext (Subtype.ext (by
        change blockIn T 1 v (FiniteKinkPlumbing.outerMark (T.sign 1 v)
          (outerArc (T.kinkCount 1 v) b 0, (meridianOutside (T.kinkCount 1 v) z).2)) =
          blockIn T 1 v (FiniteKinkPlumbing.outsideInclusion _ (slideOutside _ (1, z)))
        rw [outerArc_zero, slideOutside_one]
        rfl))
      map_one_left := fun _ => rfl }
  let F₃ : ContinuousMap.Homotopy (G.comp e₁) (K.comp e₁) :=
    { toContinuousMap := K
      map_zero_left := fun z => Subtype.ext (Subtype.ext (by
        change descendedAt T v b c (τs 0) z = blockIn T 1 v (FiniteKinkPlumbing.outerMark (T.sign 1 v)
          (outerArc (T.kinkCount 1 v) b 1, (meridianOutside (T.kinkCount 1 v) z).2))
        rw [hτ0, outerArc_one, hzero z]))
      map_one_left := fun _ => rfl }
  let F₄ : ContinuousMap.Homotopy (K.comp e₁) (A₁.comp e₁) :=
    { toContinuousMap := A₁
      map_zero_left := fun z => Subtype.ext (Subtype.ext (by
        change torusLoopPoint T v s (facePuncture (T.sign 0 (parentOf T v) (kinkOf T v)) + dispRot T v c (0, z)) =
          descendedAt T v b c (τs 1) z
        rw [hτ1, dispRot_zero, descendedAt_face]))
      map_one_left := fun _ => rfl }
  let F₅ : ContinuousMap.Homotopy (A₁.comp e₁) (A₂.comp e₁) :=
    { toContinuousMap := A₂
      map_zero_left := fun z => Subtype.ext (Subtype.ext (congrArg (fun d => torusLoopPoint T v s
        (facePuncture (T.sign 0 (parentOf T v) (kinkOf T v)) + d)) (dispRot_one T v c z).symm))
      map_one_left := fun _ => rfl }
  let F₆ : ContinuousMap.Homotopy (A₂.comp e₁) (A₃.comp e₁) :=
    { toContinuousMap := A₃
      map_zero_left := fun z => Subtype.ext (Subtype.ext (congrArg (fun d => torusLoopPoint T v s
        (facePuncture (T.sign 0 (parentOf T v) (kinkOf T v)) + d)) (dispLin_one T v z).symm))
      map_one_left := fun _ => rfl }
  have hend : ∀ z, fVal T v ((A₃.comp e₁) z) = squareLoop T v s z := fun z => by
    change torusLoopPoint T v s (facePuncture (T.sign 0 (parentOf T v) (kinkOf T v)) + dispRad T v (1, z)) = _
    rw [dispRad_one]
    rfl
  exact nullhomotopic_of_homotopic
    ⟨((((F₁.trans F₂).trans F₃).trans F₄).trans F₅).trans F₆⟩
    (ieSquareEnd_null T v s hs0 hs hT (A₃.comp e₁) hend)

end Chain

end Poincare4D.ActualIncomingNativeCutNextSpec
