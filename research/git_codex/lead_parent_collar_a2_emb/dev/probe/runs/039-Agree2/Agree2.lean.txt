import PCEPieces
noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.ParentCollarLead.PCE
open PCA2 ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (leftParameter rightParameter epsilon phaseConstant)
open DifferentialGeometry.Topology (loopCircle)
open FiniteKinkPorts (Label center)
/- Core extension arguments adapted with attribution from PCA2CoreCase9 source.
   Polar conversion adapted from JunctionFormula.patchCoord_jLocal. -/
theorem core_local_extension {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hc : q.1.im = 0 ∧ ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k)
    (ht : q.1.re ∈ Icc (0 : ℝ) (1/2)) :
    ∃ hm : collarRealR (sign k) C.lam (toCollar q) ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius,
      pieceMap C N q = localPoint sign k C.lam q hm := by
  obtain ⟨a,ha,hζ,he⟩ := pieceMap_trace C N q hq hc.1 hc.2
  have hb : (ExplicitFiniteGeneratorTubes.radius sign k/normalRadius) • (a.2 : ℂ) = q.2 := by
    rw [hζ,smul_smul,div_mul_div_cancel₀ (by norm_num [normalRadius]),
      div_self (ExplicitFiniteGeneratorTubes.radius_pos sign k).ne',one_smul]
  obtain ⟨h,hattach⟩ := localArcFormula sign (fun _ => N) k q.1.re ht a.2
  simp only [hb] at h hattach
  have hR : collarRealR (sign k) C.lam (toCollar q) = collarReal (sign k) ((q.1.re,q.2),0) := by
    rw [Poincare4D.RevPC.collarRealR_core (sign k) C.lam C.profile (toCollar q)
      (neg_nonneg.mpr hq.2) hc.2]
    simp only [toCollar,hc.1,neg_zero]
  have hm : collarRealR (sign k) C.lam (toCollar q) ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
    rw [hR]; exact h
  refine ⟨hm,?_⟩
  have ha0 : a = ((FiniteOuterCoordinates.circleCoordinate N).symm (q.1.re : loopCircle),a.2) := Prod.ext ha rfl
  rw [he,ha0,hattach]
  unfold localPoint
  congr 2
  exact Subtype.ext hR.symm

theorem core_outside_extension {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hc : q.1.im = 0 ∧ ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k)
    (ht : q.1.re ∈ Icc (1/2 : ℝ) 1) :
    ∃ o : FiniteKinkPorts.Outside n, ((o.1 : ℂ),(o.2 : ℂ)) = parentCoord sign k q ∧
      pieceMap C N q = FiniteKinkPlumbing.outsideInclusion sign o := by
  obtain ⟨a,ha,hζ,he⟩ := pieceMap_trace C N q hq hc.1 hc.2
  have hb : (ExplicitFiniteGeneratorTubes.radius sign k/normalRadius) • (a.2 : ℂ) = q.2 := by
    rw [hζ,smul_smul,div_mul_div_cancel₀ (by norm_num [normalRadius]),
      div_self (ExplicitFiniteGeneratorTubes.radius_pos sign k).ne',one_smul]
  obtain ⟨o,hattach,hcoord⟩ := outsideArcFormula_holds n sign (fun _ => N) k q.1.re ht a.2
  rw [hb] at hcoord
  have hq0 : ((q.1.re : ℂ),q.2) = q := by
    apply Prod.ext
    · apply Complex.ext <;> simp [hc.1]
    · rfl
  rw [hq0] at hcoord
  refine ⟨o,hcoord,?_⟩
  have ha0 : a = ((FiniteOuterCoordinates.circleCoordinate N).symm (q.1.re : loopCircle),a.2) := Prod.ext ha rfl
  rw [he,ha0,hattach]

theorem patchCoord_jLocalR {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (j : Bool) (lam : ℝ → ℝ) (q : ℂ × ℂ) :
    patchCoord sign (k, j) (jDisk (sign k) (center ((k, j) : Label n)) (jLocalR (sign k) j lam q)) =
      collarRealR (sign k) lam (toCollar q) := by
  have he := epsilon_sq (sign k)
  unfold patchCoord portMap jDisk jLocalR collarRealR collarCoordR toCollar collarAngle
  cases j
  · simp only [Bool.false_eq_true, ite_false, ContinuousLinearMap.id_apply, add_sub_cancel_left]
    refine Prod.ext rfl ?_
    change _ • expI _ = _ • expI _
    congr 2
    linear_combination (-(smoothWeight (regDepth lam (-q.1.im) q.2) _ * q.2.im)) * he
  · simp only [ite_true, add_sub_cancel_left]
    change KinkyPlumbing.signedSwap (sign k) _ = _
    rw [KinkyPlumbing.signedSwap_apply]
    cases hs : sign k
    · simp only [KinkyPlumbing.planeTwist, Bool.false_eq_true, ite_false, ContinuousLinearEquiv.refl_apply]
      refine Prod.ext ?_ ?_
      · change _ • expI _ = _ • expI _
        congr 2
        simp [epsilon, phaseConstant]; ring
      · change _ • expI _ = _ • expI _
        congr 2
        simp [epsilon, phaseConstant]
    · simp only [KinkyPlumbing.planeTwist, ite_true, Complex.conjCLE_apply]
      refine Prod.ext ?_ ?_
      · change (starRingEnd ℂ) (_ • expI _) = _ • expI _
        rw [conj_smul_expI]
        congr 1
        apply expI_eq_of_sub _ _ (-1)
        simp [epsilon, phaseConstant]; ring
      · change (starRingEnd ℂ) (_ • expI _) = _ • expI _
        rw [conj_smul_expI]
        congr 1
        apply expI_eq_of_sub _ _ (-1)
        simp [epsilon, phaseConstant]; ring


theorem cdisk_local_extension {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (j : Bool)
    (lam : ℝ → ℝ) (q : ℂ × ℂ)
    (hc : collarRealR (sign k) lam (toCollar q) ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius)
    (hm : jDisk (sign k) (center (k,j)) (jLocalR (sign k) j lam q) ∈ cReg (k,j)) :
    cdisk sign (k,j) ⟨_,hm⟩ = localPoint sign k lam q hc := by
  have hp := patchCoord_jLocalR sign k j lam q
  have hd : dist (jDisk (sign k) (center (k,j)) (jLocalR (sign k) j lam q)).1 (center (k,j)) ≤ portRadius := by
    rcases patchCoord_norms_reg sign (k,j) (jDisk (sign k) (center (k,j)) (jLocalR (sign k) j lam q)) with h | h
    · rw [← h.1,hp]; exact (cross_bound hc).1
    · rw [← h.1,hp]; exact (cross_bound hc).2
  rw [cdisk_le sign (k,j) ⟨_,hm⟩ hd]
  unfold localPoint
  congr 2
  exact Subtype.ext hp

theorem core_cone_polar_local (negative j : Bool) (lam : ℝ → ℝ) {δ L κ : ℝ}
    (hp : IsProfile lam δ L κ) (η : ℝ) (q : ℂ × ℂ)
    (hc : q.1.im = 0 ∧ ‖q.2‖ ≤ δ) (hu : |q.2.re| < 1/16)
    (hx : 0 ≤ jSide j * (q.1.re-jTau j)) :
    jPolarR2 negative j lam η q = jLocalR negative j lam q := by
  have hd : regDepth lam (-q.1.im) q.2 = 0 := by simp [regDepth,hc.1,hp.2.1 _ hc.2]
  have hL := jLocalR2_core negative j lam hp η q hc.1.le hc.2
  rcases hx.eq_or_lt with hz | hpos
  · rw [jPolarR2_outside negative j lam η q hz.symm.le]
    have hX : q.1.re-jTau j = 0 := by
      have h := congrArg (fun x : ℝ => jSide j * x) hz.symm
      rw [← mul_assoc,jSide_sq,one_mul,mul_zero] at h; exact h
    have hloc : jLocalR negative j lam q = jLocal negative j q := by
      dsimp only [jLocalR,jLocal]
      rw [regDepth_core lam hp (by linarith [hc.1]) hc.2]
    rw [hloc,slice_eq hc.1 hX]
    exact sub_eq_zero.mp (slice_diff_zero negative j q.2 hu)
  · have hw := jWeightR_zero j lam q hpos (by rw [hd]; positivity)
    simp only [jPolarR2,hw,zero_smul,add_zero,hL]

theorem pieceMap_eq_localFormula {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (q : closedLocal C) : pieceMap C N q = localFormula C q := by
  by_cases hc : q.val.1.im = 0 ∧ ‖q.val.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k
  · obtain ⟨hm,he⟩ := core_local_extension C N q q.property.1 hc
      ⟨by linarith [q.property.2.1,C.η_pos],by linarith [q.property.2.2,C.η_pos]⟩
    exact he
  · obtain ⟨hm,he⟩ := pieceMap_local_formula C N q q.property.1
      (parent_noncore_depth C q q.property.1 hc) q.property.2.1 q.property.2.2
    exact he

theorem pieceMap_eq_outsideFormula {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (q : closedOutside C) : pieceMap C N q = outsideFormula C q := by
  have hex : ∃ o : FiniteKinkPorts.Outside n, ((o.1 : ℂ),(o.2 : ℂ)) = parentCoord sign k q ∧
      pieceMap C N q = FiniteKinkPlumbing.outsideInclusion sign o := by
    by_cases hc : q.val.1.im = 0 ∧ ‖q.val.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k
    · exact core_outside_extension C N q q.property.1 hc q.property.2
    · exact pieceMap_outside_formula C N q q.property.1
        (parent_noncore_depth C q q.property.1 hc) q.property.2.1 q.property.2.2
  obtain ⟨o,ho,he⟩ := hex
  have heq : o = outsidePoint C q := by
    have hc := ho.trans (outsideExists C q).choose_spec.symm
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hc)) (Subtype.ext (congrArg Prod.snd hc))
  simpa only [outsideFormula,heq] using he

theorem pieceMap_eq_conePoint {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (j : Bool) (q : closedCone T.coordinates j) :
    pieceMap T.coordinates N q = conePoint T j q := by
  have ht : 0 ≤ q.val.1.re ∧ q.val.1.re ≤ 1/2 := by
    have h := q.property.2
    have hη := T.coordinates.η_small
    cases j <;> simp [jSide,jTau] at h <;> constructor <;> linarith
  change pieceMap T.coordinates N q = cdisk sign (k,j) ⟨_,closedCone_mem T j q q.property⟩
  by_cases hc : q.val.1.im = 0 ∧ ‖q.val.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k
  · obtain ⟨hm,he⟩ := core_local_extension T.coordinates N q q.property.1 hc ht
    have hpolar := core_cone_polar_local (sign k) j _ T.coordinates.profile T.coordinates.η q hc
      ((Complex.abs_re_le_norm _).trans_lt (q.property.1.1.2.1.trans_le T.coordinates.small)) q.property.2.1
    have hmem := closedCone_mem T j q q.property
    rw [hpolar] at hmem
    have hv : (⟨_,closedCone_mem T j q q.property⟩ : cReg (k,j)) = ⟨_,hmem⟩ :=
      Subtype.ext (congrArg (jDisk (sign k) (center (k,j))) hpolar)
    exact he.trans ((cdisk_local_extension sign k j _ q hm hmem).symm.trans
      (congrArg (cdisk sign (k,j)) hv.symm))
  · by_cases hlt : jSide j * (q.val.1.re-jTau j) < T.coordinates.η
    · obtain ⟨hm,he⟩ := pieceMap_cone_formula T.coordinates N j q q.property.1
        (parent_noncore_depth T.coordinates q q.property.1 hc) q.property.2.1 hlt
      exact he
    · have hx : jSide j * (q.val.1.re-jTau j) = T.coordinates.η :=
        le_antisymm q.property.2.2 (le_of_not_gt hlt)
      have ht' : T.coordinates.η ≤ q.val.1.re ∧ q.val.1.re ≤ 1/2-T.coordinates.η := by
        have hη := T.coordinates.η_small
        cases j <;> simp [jSide,jTau] at hx <;> constructor <;> linarith
      obtain ⟨hm,he⟩ := pieceMap_local_formula T.coordinates N q q.property.1
        (parent_noncore_depth T.coordinates q q.property.1 hc) ht'.1 ht'.2
      have hD : -q.val.1.im ≤ T.coordinates.ε := (neg_le_abs _).trans q.property.1.1.1.le
      have hd : regDepth T.coordinates.lam (-q.val.1.im) q.val.2 ≤ T.coordinates.η := by
        have hf := T.coordinates.fits
        linarith [regDepth_le_add T.coordinates.profile (neg_nonneg.mpr q.property.1.2) q.val.2]
      have hpolar := jPolarR2_local (sign k) j _ T.coordinates.η_pos q hd hx.ge
      have hmem := closedCone_mem T j q q.property
      rw [hpolar] at hmem
      have hv : (⟨_,closedCone_mem T j q q.property⟩ : cReg (k,j)) = ⟨_,hmem⟩ :=
        Subtype.ext (congrArg (jDisk (sign k) (center (k,j))) hpolar)
      exact he.trans ((cdisk_local_extension sign k j _ q hm hmem).symm.trans
        (congrArg (cdisk sign (k,j)) hv.symm))

/-- Agreement of both closed formulas at any shared cone/local point. -/
theorem cone_local_agreement {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (j : Bool) (q : ℂ × ℂ)
    (hc : q ∈ closedCone T.coordinates j) (hl : q ∈ closedLocal T.coordinates) :
    conePoint T j ⟨q,hc⟩ = localFormula T.coordinates ⟨q,hl⟩ :=
  (pieceMap_eq_conePoint T N j ⟨q,hc⟩).symm.trans (pieceMap_eq_localFormula T.coordinates N ⟨q,hl⟩)

/-- Agreement of the closed true cone and outside formulas at phase one half. -/
theorem cone_outside_agreement {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (q : ℂ × ℂ)
    (hc : q ∈ closedCone T.coordinates true) (ho : q ∈ closedOutside T.coordinates) :
    conePoint T true ⟨q,hc⟩ = outsideFormula T.coordinates ⟨q,ho⟩ :=
  (pieceMap_eq_conePoint T N true ⟨q,hc⟩).symm.trans (pieceMap_eq_outsideFormula T.coordinates N ⟨q,ho⟩)

end Poincare4D.ParentCollarLead.PCE
