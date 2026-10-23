import CorrectedSeamSmoothPiecesTarget
import SeamCornerLocus
import CorrectedMarkSmoothLift

/-!
# CL-ACTUAL-CORRECTED-SEAM-SMOOTH-PIECES: proof

The whole one-step seam of the ORIGINAL `CorrectedNext`, on `D = [0,1] × closedBall 0 normalRadius`.

- **19 closed convex pieces.** There are 18 local pieces: the first half `t ≤ 1/2` pulled back through the affine
  `firstHalf` into root's sealed `cell` (`c76c08247`). The 19th is the outside half `1/2 ≤ t`. Each physical map is
  `ContDiff ℝ ∞` on all of `ℝ × ℂ`: root's `extension ∘ firstHalf`, or `outsideF`, a translation of root's
  `outsidePhysical`. Together they cover exactly `D` (`pieces_cover`).
- **Local representatives.** These use `local_chain`, the injectivity of `oldMap`, `coordinateLift_periodicFamily`,
  `periodicFamily_first_half` and `localPoint_formula`. They give `explicitAttachMap = localInclusion (localPoint …)`.
  The realization is root's `extension`, by `localPoint_realization` and `extension_agrees`.
- **Outside representative.** `common_outside` sends every common point whose old image is a single-kink outside point
  to a corridor point. Ports are included, through `adjunction_cell_eq_lower_iff` and `adjunction_coherence`. Then
  `translatedOutside` with `actualMap_outside` is the original finite outside representative. Its time is `2 - 2t`
  (`periodicFamily_second_half`).
- **Coherence.** Each side comes from the original `corrected_coherence`, rewritten by its chain.
- **Child.** `correctedMark = outsideInclusion ∘ outerMark ∘ markingTwist` holds by `rfl`. Its pair is the existing
  smooth `physical` (`twist_base`, `twist_normal`).
- **Spec correction.** The contract's literal outside time `2t - 1` is false (`literal_fails`). At `(1/2, 0)` it would
  force `gamma 0 0 = gamma 1 0`, i.e. `1 = -1`.

NOT claimed: Kirby zero framing, a full Stage PS atlas, differential rank (root's `actual_boundary_piece_immersion`),
general position, 4.3, DET.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualCorrectedSeamSmoothPiecesProof
open Set Metric Topology Function
open scoped ContDiff
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualPeriodicBoundarySmoothPieces (Piece cell extension outsidePhysical)
open ActualCorrectedSeamSmoothPiecesNext

section Geometry
variable {n : ℕ} (parentSign : Fin n → Bool) (k : Fin n)

theorem firstHalf_eq (p : ℝ × ℂ) :
    firstHalf parentSign k p =
      (BoundaryPeriodicLocal.leftParameter (parentSign k) + (2 * p.1) *
          (BoundaryPeriodicLocal.rightParameter (parentSign k) - BoundaryPeriodicLocal.leftParameter (parentSign k)),
        (ExplicitFiniteGeneratorTubes.radius parentSign k / normalRadius) * p.2.re,
        (ExplicitFiniteGeneratorTubes.radius parentSign k / normalRadius) * p.2.im) := by
  simp only [firstHalf, scaled, AffineMap.lineMap_apply_ring', Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring_nf

theorem contDiff_firstHalf : ContDiff ℝ ∞ (firstHalf parentSign k) := by
  have he : firstHalf parentSign k = fun p : ℝ × ℂ =>
      (BoundaryPeriodicLocal.leftParameter (parentSign k) + (2 * p.1) *
          (BoundaryPeriodicLocal.rightParameter (parentSign k) - BoundaryPeriodicLocal.leftParameter (parentSign k)),
        (ExplicitFiniteGeneratorTubes.radius parentSign k / normalRadius) * p.2.re,
        (ExplicitFiniteGeneratorTubes.radius parentSign k / normalRadius) * p.2.im) := funext (firstHalf_eq parentSign k)
  rw [he]
  have hre : ContDiff ℝ ∞ (fun p : ℝ × ℂ => p.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ (fun p : ℝ × ℂ => p.2.im) := Complex.imCLM.contDiff.comp contDiff_snd
  exact (contDiff_const.add ((contDiff_const.mul contDiff_fst).mul contDiff_const)).prodMk
    ((contDiff_const.mul hre).prodMk (contDiff_const.mul him))

theorem firstHalf_combo (x y : ℝ × ℂ) (a b : ℝ) (hab : a + b = 1) :
    firstHalf parentSign k (a • x + b • y) = a • firstHalf parentSign k x + b • firstHalf parentSign k y := by
  rw [firstHalf_eq, firstHalf_eq, firstHalf_eq]
  simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, smul_eq_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only
    have hb : b = 1 - a := by linarith
    subst hb
    ring
  · simp only; ring
  · simp only; ring

theorem convex_D : Convex ℝ D := (convex_Icc (0:ℝ) 1).prod (convex_closedBall (0:ℂ) normalRadius)

theorem isClosed_D : IsClosed D := isClosed_Icc.prod isClosed_closedBall

theorem piece_closed (i : Piece ⊕ Unit) : IsClosed (piece parentSign k i) := by
  rcases i with j | u
  · exact (isClosed_D.inter (isClosed_le continuous_fst continuous_const)).inter
      ((ActualPeriodicBoundarySmoothPieces.cell_closed (parentSign k) j).preimage
        (contDiff_firstHalf parentSign k).continuous)
  · exact isClosed_D.inter (isClosed_le continuous_const continuous_fst)

theorem piece_convex (i : Piece ⊕ Unit) : Convex ℝ (piece parentSign k i) := by
  rcases i with j | u
  · refine (convex_D.inter ?_).inter ?_
    · intro x hx y hy a b ha hb hab
      change (a • x + b • y).1 ≤ 1/2
      have hx' : x.1 ≤ 1/2 := hx
      have hy' : y.1 ≤ 1/2 := hy
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      nlinarith
    · intro x hx y hy a b ha hb hab
      change firstHalf parentSign k (a • x + b • y) ∈ cell (parentSign k) j
      rw [firstHalf_combo parentSign k x y a b hab]
      exact ActualPeriodicBoundarySmoothPieces.cell_convex (parentSign k) j hx hy ha hb hab
  · refine convex_D.inter ?_
    intro x hx y hy a b ha hb hab
    change 1/2 ≤ (a • x + b • y).1
    have hx' : 1/2 ≤ x.1 := hx
    have hy' : 1/2 ≤ y.1 := hy
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    nlinarith

theorem contDiff_outsideF : ContDiff ℝ ∞ (outsideF parentSign k) := by
  let A : ℝ × ℂ → ActualPeriodicBoundarySmoothPieces.Coordinates := fun p =>
    (2 - 2 * p.1, (scaled parentSign k p.2).re, (scaled parentSign k p.2).im)
  have hA : ContDiff ℝ ∞ A := by
    have hs : ContDiff ℝ ∞ (fun p : ℝ × ℂ => scaled parentSign k p.2) :=
      (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ)).const_smul
        (ExplicitFiniteGeneratorTubes.radius parentSign k / normalRadius)
    have hre : ContDiff ℝ ∞ (fun p : ℝ × ℂ => (scaled parentSign k p.2).re) := Complex.reCLM.contDiff.comp hs
    have him : ContDiff ℝ ∞ (fun p : ℝ × ℂ => (scaled parentSign k p.2).im) := Complex.imCLM.contDiff.comp hs
    exact (contDiff_const.sub (contDiff_const.mul contDiff_fst)).prodMk (hre.prodMk him)
  have hG := (ActualPeriodicBoundarySmoothPieces.outsidePhysical_contDiff (parentSign k)).comp hA
  exact (contDiff_const.add hG.fst).prodMk hG.snd

theorem physicalMap_contDiff (i : Piece ⊕ Unit) : ContDiff ℝ ∞ (physicalMap parentSign k i) := by
  rcases i with j | u
  · exact (ActualPeriodicBoundarySmoothPieces.extension_contDiff (parentSign k) j).comp (contDiff_firstHalf parentSign k)
  · exact contDiff_outsideF parentSign k

theorem pieces_cover : (⋃ i, piece parentSign k i) = D := by
  ext p
  constructor
  · rintro hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    rcases i with j | u
    · exact hi.1.1
    · exact hi.1
  · intro hp
    by_cases h : p.1 ≤ 1/2
    · have hc : firstHalf parentSign k p ∈ ⋃ j, cell (parentSign k) j := by
        rw [ActualPeriodicBoundarySmoothPieces.cells_cover]; trivial
      obtain ⟨j,hj⟩ := mem_iUnion.mp hc
      exact mem_iUnion.mpr ⟨.inl j,⟨hp,h⟩,hj⟩
    · exact mem_iUnion.mpr ⟨.inr (),hp,le_of_lt (not_le.mp h)⟩

end Geometry

section Chains
variable {n : ℕ} (parentSign : Fin n → Bool) (count : Fin n → ℕ) (k : Fin n)

/-- The parent tube coordinates of the seam point (the SAME `diskScale`). -/
abbrev tubeCoords (p : ℝ × ℂ) (hw : p.2 ∈ closedBall (0:ℂ) normalRadius) :
    ExplicitFiniteGeneratorTubes.SolidTorus parentSign k :=
  FiniteOuterCoordinates.torusCoordinates (count k) (ExplicitFiniteGeneratorTubes.radius parentSign k)
    (ExplicitFiniteGeneratorTubes.radius_pos parentSign k) (seamPoint count k p hw)

/-- Its periodic-family transverse parameter. -/
abbrev transverse (p : ℝ × ℂ) (hw : p.2 ∈ closedBall (0:ℂ) normalRadius) : BoundaryPeriodicFamily.Transverse :=
  ExplicitFiniteGeneratorTubes.transverseCoordinates parentSign k (tubeCoords parentSign count k p hw).2

theorem tubeCoords_fst (p : ℝ × ℂ) (hw : p.2 ∈ closedBall (0:ℂ) normalRadius) :
    (tubeCoords parentSign count k p hw).1 = ((p.1 : ℝ) : loopCircle) := by
  change FiniteOuterCoordinates.circleCoordinate (count k)
    ((FiniteOuterCoordinates.circleCoordinate (count k)).symm (p.1:loopCircle)) = _
  rw [Homeomorph.apply_symm_apply]

/-- **Local chain**: on the first half, the ORIGINAL `explicitAttachMap` point is the original local representative. -/
theorem local_chain (p : ℝ × ℂ) (hw : p.2 ∈ closedBall (0:ℂ) normalRadius) (s : unitInterval)
    (hs : (s:ℝ) = 2 * p.1) :
    CoreFramedTubeBridge.explicitAttachMap parentSign count k (seamPoint count k p hw) =
      FiniteKinkPlumbing.localInclusion parentSign k
        (ActualSeamCornerLocusProof.localPoint (parentSign k) s (transverse parentSign count k p hw)) := by
  have hT1 : (tubeCoords parentSign count k p hw).1 = ((((s:ℝ)/2 : ℝ)) : loopCircle) := by
    rw [tubeCoords_fst, hs]
    exact congrArg (fun a : ℝ => (a : loopCircle)) (by ring)
  have hc : ExplicitFiniteGeneratorTubes.coordinateLift parentSign k (tubeCoords parentSign count k p hw) =
      adjunctionCell (FiniteKinkPlumbing.localPorts parentSign) FiniteKinkGeneratorTubes.commonPort
        ⟨k, ActualSeamCornerLocusProof.localPoint (parentSign k) s (transverse parentSign count k p hw)⟩ := by
    apply (FiniteKinkGeneratorTubes.isOpenEmbedding_oldMap parentSign).injective
    rw [ExplicitFiniteGeneratorTubes.coordinateLift_periodicFamily, FiniteKinkGeneratorTubes.oldMap_local, hT1,
      ActualSeamCornerLocusProof.periodicFamily_first_half, ← ActualSeamCornerLocusProof.localPoint_formula]
  change FiniteKinkGeneratorTubes.actualMap parentSign
    (ExplicitFiniteGeneratorTubes.coordinateLift parentSign k (tubeCoords parentSign count k p hw)) = _
  rw [hc]
  rfl

/-- Every common point whose old image is a single-kink OUTSIDE point is a corridor point (ports included, through
`adjunction_coherence`). -/
theorem common_outside (sign : Fin n → Bool) (x : FiniteKinkGeneratorTubes.CommonSpace sign) (j : Fin n)
    (o : GlobalSelfPlumbing.Outside)
    (h : FiniteKinkGeneratorTubes.oldMap sign x = ⟨j, GlobalSelfPlumbing.outsideInclusion (sign j) o⟩) :
    ∃ c : TwoKinkGeneratorTubes.CorridorOutside,
      x = adjunctionLower (i := FiniteKinkPlumbing.localPorts sign) FiniteKinkGeneratorTubes.commonPort ⟨j,c⟩ ∧
      TwoKinkGeneratorTubes.oldOutside c = o := by
  have hx : x ∈ range (adjunctionCell (FiniteKinkPlumbing.localPorts sign) FiniteKinkGeneratorTubes.commonPort) ∪
      range (adjunctionLower (i := FiniteKinkPlumbing.localPorts sign) FiniteKinkGeneratorTubes.commonPort) := by
    rw [Manifold.Attachment.adjunction_inclusions_cover]; trivial
  rcases hx with ⟨⟨j',l⟩,rfl⟩ | ⟨⟨j',c⟩,rfl⟩
  · rw [FiniteKinkGeneratorTubes.oldMap_local] at h
    obtain ⟨hj,h2⟩ := Sigma.mk.inj h
    subst hj
    obtain ⟨a',ha',hao⟩ := (adjunction_cell_eq_lower_iff (GlobalSelfPlumbing.localPorts (sign j'))
      GlobalSelfPlumbing.outsidePorts GlobalSelfPlumbing.injective_outsidePorts l o).mp (eq_of_heq h2)
    refine ⟨(FiniteKinkGeneratorTubes.commonPort ⟨(j',a'.1),a'.2⟩).2,?_,?_⟩
    · rw [← ha']
      exact adjunction_coherence (FiniteKinkPlumbing.localPorts sign) FiniteKinkGeneratorTubes.commonPort
        ⟨(j',a'.1),a'.2⟩
    · rw [← hao]
      rfl
  · rw [FiniteKinkGeneratorTubes.oldMap_outside] at h
    obtain ⟨hj,h2⟩ := Sigma.mk.inj h
    subst hj
    exact ⟨c,rfl,(GlobalSelfPlumbing.isClosedEmbedding_outsideInclusion (sign j')).injective (eq_of_heq h2)⟩

/-- **Outside chain**: on the second half, the ORIGINAL `explicitAttachMap` point has an actual finite outside
representative whose physical pair is `outsideF` (outside time `2 - 2t`). -/
theorem outside_chain (p : ℝ × ℂ) (hw : p.2 ∈ closedBall (0:ℂ) normalRadius) (h0 : 1/2 ≤ p.1) (h1 : p.1 ≤ 1) :
    ∃ r : FiniteKinkPorts.Outside n, ((r.1 : Plane), (r.2 : Plane)) = outsideF parentSign k p ∧
      FiniteKinkPlumbing.outsideInclusion parentSign r =
        CoreFramedTubeBridge.explicitAttachMap parentSign count k (seamPoint count k p hw) := by
  let s : unitInterval := ⟨2 * p.1 - 1, by constructor <;> linarith⟩
  have hT1 : (tubeCoords parentSign count k p hw).1 = ((((1+(s:ℝ))/2 : ℝ)) : loopCircle) := by
    rw [tubeCoords_fst]
    exact congrArg (fun a : ℝ => (a : loopCircle)) (by change p.1 = (1 + (2 * p.1 - 1))/2; ring)
  have hold : FiniteKinkGeneratorTubes.oldMap parentSign
      (ExplicitFiniteGeneratorTubes.coordinateLift parentSign k (tubeCoords parentSign count k p hw)) =
      ⟨k, GlobalSelfPlumbing.outsideInclusion (parentSign k)
        (BoundaryPeriodicFamily.outsidePoint (parentSign k) (unitInterval.symm s) (transverse parentSign count k p hw))⟩ := by
    rw [ExplicitFiniteGeneratorTubes.coordinateLift_periodicFamily, hT1, ActualSeamCornerLocusProof.periodicFamily_second_half]
    rfl
  obtain ⟨c,hc,hco⟩ := common_outside parentSign _ k _ hold
  have hsv : ((unitInterval.symm s : unitInterval) : ℝ) = 2 - 2 * p.1 := by
    change 1 - (2 * p.1 - 1) = _
    ring
  refine ⟨FiniteKinkGeneratorTubes.translatedOutside k c,?_,?_⟩
  · have h1' := congrArg (fun o : GlobalSelfPlumbing.Outside => (o.1 : Plane)) hco
    have h2' := congrArg (fun o : GlobalSelfPlumbing.Outside => (o.2 : Plane)) hco
    change ((c.1 : GlobalSelfPlumbing.outsideBase) : Plane) =
      BoundaryPeriodicOutside.gamma (unitInterval.symm s) (transverse parentSign count k p hw).1 at h1'
    change (c.2 : Plane) = normalRadius • (Circle.exp (BoundaryPeriodicFamily.normalAngle (parentSign k)
      (unitInterval.symm s) (transverse parentSign count k p hw).1 (transverse parentSign count k p hw).2) : Plane) at h2'
    refine Prod.ext ?_ ?_
    · change FiniteKinkGeneratorTubes.translation k ((c.1 : GlobalSelfPlumbing.outsideBase) : Plane) =
        FiniteKinkGeneratorTubes.translation k
          (BoundaryPeriodicOutside.gamma (2 - 2 * p.1) (scaled parentSign k p.2).re)
      rw [h1', hsv]
      rfl
    · change (c.2 : Plane) = normalRadius • (Circle.exp (BoundaryPeriodicFamily.normalAngle (parentSign k)
        (2 - 2 * p.1) (scaled parentSign k p.2).re (scaled parentSign k p.2).im) : Plane)
      rw [h2', hsv]
      rfl
  · change FiniteKinkGeneratorTubes.actualMap parentSign
        (adjunctionLower (i := FiniteKinkPlumbing.localPorts parentSign) FiniteKinkGeneratorTubes.commonPort ⟨k,c⟩) =
      FiniteKinkGeneratorTubes.actualMap parentSign
        (ExplicitFiniteGeneratorTubes.coordinateLift parentSign k (tubeCoords parentSign count k p hw))
    rw [hc]

end Chains

section Assembly
variable {n : ℕ} (parentSign : Fin n → Bool) (count : Fin n → ℕ) (childSign : ∀ k, Fin (count k) → Bool) (k : Fin n)

/-- Each of the 18 local pieces: the original local representative, realized by root's extension, with
`corrected_coherence`. -/
theorem local_clause (j : Piece) (p : ℝ × ℂ) (hp : p ∈ piece parentSign k (.inl j)) :
    ∃ r : GlobalSelfPlumbing.LocalPatch (parentSign k),
      KinkyPlumbing.closedRealization (parentSign k) (by norm_num : normalRadius ≤ portRadius) r =
        physicalMap parentSign k (.inl j) p ∧
      FiniteKinkPlumbing.localInclusion parentSign k r =
        CoreFramedTubeBridge.explicitAttachMap parentSign count k (seamPoint count k p hp.1.1.2) ∧
      CoreFramedTubeBridge.childrenInclusion parentSign count childSign
          ⟨k, FiniteCorrectedOuterMark.correctedMark (childSign k) (seamPoint count k p hp.1.1.2)⟩ =
        CoreFramedTubeBridge.parentInclusion parentSign count childSign
          (FiniteKinkPlumbing.localInclusion parentSign k r) := by
  have ht0 : 0 ≤ p.1 := hp.1.1.1.1
  have ht1 : p.1 ≤ 1/2 := hp.1.2
  let s : unitInterval := ⟨2 * p.1, by constructor <;> linarith⟩
  have hchain := local_chain parentSign count k p hp.1.1.2 s rfl
  refine ⟨ActualSeamCornerLocusProof.localPoint (parentSign k) s (transverse parentSign count k p hp.1.1.2), ?_,
    hchain.symm, ?_⟩
  · rw [ActualSeamCornerLocusProof.localPoint_realization]
    exact (ActualPeriodicBoundarySmoothPieces.extension_agrees (parentSign k) j hp.2).symm
  · rw [← hchain]
    exact CoreFramedTubeBridge.corrected_coherence parentSign count childSign k _

/-- The 19th (outside) piece: the actual finite outside representative, with `corrected_coherence`. -/
theorem outside_clause (p : ℝ × ℂ) (hp : p ∈ piece parentSign k (.inr ())) :
    ∃ r : FiniteKinkPorts.Outside n,
      ((r.1 : Plane), (r.2 : Plane)) = physicalMap parentSign k (.inr ()) p ∧
      FiniteKinkPlumbing.outsideInclusion parentSign r =
        CoreFramedTubeBridge.explicitAttachMap parentSign count k (seamPoint count k p hp.1.2) ∧
      CoreFramedTubeBridge.childrenInclusion parentSign count childSign
          ⟨k, FiniteCorrectedOuterMark.correctedMark (childSign k) (seamPoint count k p hp.1.2)⟩ =
        CoreFramedTubeBridge.parentInclusion parentSign count childSign
          (FiniteKinkPlumbing.outsideInclusion parentSign r) := by
  obtain ⟨r, hr, hchain⟩ := outside_chain parentSign count k p hp.1.2 hp.2 hp.1.1.2
  refine ⟨r, hr, hchain, ?_⟩
  rw [hchain]
  exact CoreFramedTubeBridge.corrected_coherence parentSign count childSign k _

/-- The child side: the literal `correctedMark` and its existing smooth physical pair. -/
theorem child_clause (p : ℝ × ℂ) (hp : p ∈ D) :
    FiniteCorrectedOuterMark.correctedMark (childSign k) (seamPoint count k p hp.2) =
      FiniteKinkPlumbing.outsideInclusion (childSign k)
        (FiniteKinkPorts.outerMark (FiniteCorrectedOuterMark.markingTwist (childSign k) (seamPoint count k p hp.2))) ∧
    (((FiniteKinkPorts.outerMark
        (FiniteCorrectedOuterMark.markingTwist (childSign k) (seamPoint count k p hp.2))).1 : Plane),
      ((FiniteKinkPorts.outerMark
        (FiniteCorrectedOuterMark.markingTwist (childSign k) (seamPoint count k p hp.2))).2 : Plane)) =
      ActualCorrectedMarkSmoothLiftNext.physical (childSign k) p :=
  ⟨rfl, Prod.ext (ActualCorrectedMarkSmoothLiftProof.twist_base (childSign k) p.1 ⟨p.2, hp.2⟩)
    (ActualCorrectedMarkSmoothLiftProof.twist_normal (childSign k) p.1 ⟨p.2, hp.2⟩)⟩

/-- **Counterexample at `(1/2, 0)`** to the contract's literal outside time `2t - 1`. -/
theorem literal_fails :
    ¬ (∀ (p : ℝ × ℂ) (hp : p ∈ piece parentSign k (.inr ())),
      ∃ r : FiniteKinkPorts.Outside n,
        ((r.1 : Plane), (r.2 : Plane)) = outsideF_literal parentSign k p ∧
        FiniteKinkPlumbing.outsideInclusion parentSign r =
          CoreFramedTubeBridge.explicitAttachMap parentSign count k (seamPoint count k p hp.1.2)) := by
  intro h
  have hp0 : ((1/2 : ℝ), (0:ℂ)) ∈ piece parentSign k (.inr ()) :=
    ⟨⟨⟨by norm_num, by norm_num⟩, Metric.mem_closedBall_self (by norm_num)⟩,
      show (1/2:ℝ) ≤ 1/2 from le_rfl⟩
  obtain ⟨r, hr, hri⟩ := h _ hp0
  obtain ⟨r', hr', hri'⟩ := outside_chain parentSign count k _ hp0.1.2 hp0.2 hp0.1.1.2
  have hrr : r = r' :=
    (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion parentSign).injective (hri.trans hri'.symm)
  subst hrr
  have h1 := congrArg Prod.fst (hr.symm.trans hr')
  change FiniteKinkGeneratorTubes.translation k _ = FiniteKinkGeneratorTubes.translation k _ at h1
  have h2 := (FiniteKinkGeneratorTubes.translation k).injective h1
  change BoundaryPeriodicOutside.gamma (2 * (1/2:ℝ) - 1) (scaled parentSign k 0).re =
    BoundaryPeriodicOutside.gamma (2 - 2 * (1/2:ℝ)) (scaled parentSign k 0).re at h2
  have hs0 : (scaled parentSign k 0).re = 0 := by simp [scaled]
  rw [hs0, show (2 * (1/2:ℝ) - 1) = 0 by norm_num, show (2 - 2 * (1/2:ℝ)) = 1 by norm_num,
    BoundaryPeriodicOutside.gamma_zero, BoundaryPeriodicOutside.gamma_one, neg_zero] at h2
  have h3 := congrArg Complex.re (add_right_cancel h2)
  norm_num at h3

end Assembly

/-- **The frozen target.** -/
theorem correctedSeamSmoothPiecesTarget_holds : correctedSeamSmoothPiecesTarget := by
  intro n parentSign count childSign k
  exact ⟨fun i => ⟨piece_closed parentSign k i, piece_convex parentSign k i, physicalMap_contDiff parentSign k i⟩,
    pieces_cover parentSign k,
    fun j p hp => local_clause parentSign count childSign k j p hp,
    fun p hp => outside_clause parentSign count childSign k p hp,
    fun p hp => child_clause count childSign k p hp,
    literal_fails parentSign count k⟩

end Poincare4D.ActualCorrectedSeamSmoothPiecesProof

#print axioms Poincare4D.ActualCorrectedSeamSmoothPiecesProof.correctedSeamSmoothPiecesTarget_holds
