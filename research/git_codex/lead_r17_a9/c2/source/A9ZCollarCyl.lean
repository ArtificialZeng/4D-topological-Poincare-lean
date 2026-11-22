import A9ZCollarCoreDef

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open Set Metric Topology Filter
open scoped ContDiff

namespace Poincare4D.A9Y
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount)
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)
open DifferentialGeometry.Topology (loopCircle)
open ThreeStageSmoothAtlas (expI jSide jTau jOutT jWC jLocal jOut jPolar jPolarC
  jDisk jPolarOK jSrc cdisk cdisk_out cdisk_le jPolarC_OK jWC_out jWC_loc
  continuous_cdisk contDiff_jDisk continuousOn_jPolarC jParC gamma_mem_corridor arcParam_mem)
open A9X

namespace CollarPortParams
variable {Q : LevelTree} {S : SmoothStage Q 2} {a : PortIndex Q 1} (P : CollarPortParams S a)

/-! ### Exact agreements between the three pieces on their overlaps -/

theorem outsidePoint_coords {lam u τ : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hτ : τ ∈ Icc (1 / 2 : ℝ) 1) :
    ((P.outsidePoint lam u τ hl0 hl1 hu0 hu1 hτ).1 : ℂ) =
      FiniteKinkGeneratorTubes.blockCenter a.2 + BoundaryPeriodicOutside.gamma (2 - 2 * τ) 0 ∧
    ((P.outsidePoint lam u τ hl0 hl1 hu0 hu1 hτ).2 : ℂ) =
      (P.sParam lam u * (normalRadius - P.dParam lam u)) •
        expI (BoundaryPeriodicFamily.normalAngle P.b (2 - 2 * τ) 0 0) := by
  unfold outsidePoint; refine ⟨?_, rfl⟩
  change FiniteKinkGeneratorTubes.translation a.2 (BoundaryPeriodicOutside.gamma (2 - 2 * τ) 0) = _
  rw [FiniteKinkGeneratorTubes.translation, Homeomorph.coe_addLeft]

theorem conePiece_eq_outsidePiece (j : Bool) {lam u τ : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hτ : τ ∈ Icc (1 / 2 : ℝ) 1)
    (hτ' : |(if j then τ else τ - 1) - jTau j| < P.η_cone) :
    P.conePiece j lam u (if j then τ else τ - 1) hl0 hl1 hu0 hu1 hτ' =
      P.outsidePiece lam u τ hl0 hl1 hu0 hu1 hτ := by
  set τ' := if j then τ else τ - 1
  have hsX : jSide j * (τ' - jTau j) ≤ 0 := by
    cases j
    · simp only [τ', jSide, jTau, Bool.false_eq_true, ite_false]; linarith [hτ.2]
    · simp only [τ', jSide, jTau, ite_true]; linarith [hτ.1]
  have hpol : jPolarC P.b j (⟨τ', -P.dParam lam u⟩, 0) = jOut P.b j (⟨τ', -P.dParam lam u⟩, 0) := by
    unfold jPolarC; rw [jWC_out j hsX, one_smul, add_sub_cancel]
  have hjT : jOutT j (⟨τ', -P.dParam lam u⟩, 0) = 2 - 2 * τ := by
    cases j
    · simp only [τ', jOutT, Bool.false_eq_true, ite_false]; ring
    · simp only [τ', jOutT, ite_true]
  have hjd : jDisk P.b (center ((a.2, j) : Label (Q.kinkCount 1 a.1)))
      (scaleNorm (P.sParam lam u) (jPolarC P.b j (⟨τ', -P.dParam lam u⟩, 0))) =
      (((P.outsidePoint lam u τ hl0 hl1 hu0 hu1 hτ).1 : ℂ),
       ((P.outsidePoint lam u τ hl0 hl1 hu0 hu1 hτ).2 : ℂ)) := by
    rw [hpol, jDisk_scaleNorm_jOut, hjT]
    obtain ⟨h1, h2⟩ := P.outsidePoint_coords hl0 hl1 hu0 hu1 hτ
    exact Prod.ext h1.symm h2.symm
  have hdist : portRadius ≤ dist (jDisk P.b (center ((a.2, j) : Label (Q.kinkCount 1 a.1)))
      (scaleNorm (P.sParam lam u) (jPolarC P.b j (⟨τ', -P.dParam lam u⟩, 0)))).1
      (center ((a.2, j) : Label (Q.kinkCount 1 a.1))) := by
    rw [hjd]; have hmem := (P.outsidePoint lam u τ hl0 hl1 hu0 hu1 hτ).1.2.2
    rw [mem_iUnion, not_exists] at hmem; exact not_lt.mp (hmem (a.2, j))
  unfold conePiece outsidePiece; congr 1; rw [cdisk_out _ _ _ hdist]; congr 1
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hjd)) (Subtype.ext (congrArg Prod.snd hjd))

theorem conePiece_eq_localPiece (j : Bool) {lam u τ : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hτ : τ ∈ Icc (0 : ℝ) (1 / 2))
    (hτ' : |τ - jTau j| < P.η_cone) (hpos : 0 < jSide j * (τ - jTau j))
    (hcone : P.dParam lam u ≤ 2 * (jSide j * (τ - jTau j))) :
    P.conePiece j lam u τ hl0 hl1 hu0 hu1 hτ' = P.localPiece lam u τ hl0 hl1 hu0 hu1 hτ := by
  have hpol : jPolarC P.b j (⟨τ, -P.dParam lam u⟩, 0) = jLocal P.b j (⟨τ, -P.dParam lam u⟩, 0) := by
    unfold jPolarC; rw [jWC_loc j hpos (by simpa using hcone), zero_smul, add_zero]
  obtain ⟨hd0, hd1⟩ := P.dParam_bounds hl0 hl1 hu1
  obtain ⟨_, _, hu1', hu2', _⟩ := collarRadii_local_bounds P.b hd0 (hd1.trans P.D₀_le_64) hτ.1 hτ.2
  have hdist : dist (jDisk P.b (center ((a.2, j) : Label (Q.kinkCount 1 a.1)))
      (scaleNorm (P.sParam lam u) (jPolarC P.b j (⟨τ, -P.dParam lam u⟩, 0)))).1
      (center ((a.2, j) : Label (Q.kinkCount 1 a.1))) ≤ portRadius := by
    rw [hpol]; unfold jDisk scaleNorm; simp only [dist_eq_norm, add_sub_cancel_left]
    have hre_nn : 0 ≤ (jLocal P.b j (⟨τ, -P.dParam lam u⟩, 0)).1.re := by
      have := ((P.hbox j).2 _ (P.jSrc_mem_of_cone j hl0 hl1 hu1 hτ')).1.1; norm_num [normalRadius] at this; linarith
    rw [norm_smul, ThreeStageSmoothAtlas.norm_expI, mul_one, Real.norm_of_nonneg hre_nn, ThreeStageSmoothAtlas.jLocal_eq]
    have hjb : (ThreeStageSmoothAtlas.jBase P.b (⟨τ, -P.dParam lam u⟩, 0)).1 = localSigma P.b (P.dParam lam u) τ := by
      unfold ThreeStageSmoothAtlas.jBase localSigma ThreeStageSmoothAtlas.jS
      simp [ThreeStageSmoothAtlas.lineMap_real, localS]
    cases j <;> simp only [ite_true, Bool.false_eq_true, ite_false, neg_neg, hjb]
    · exact hu1'.trans (sub_le_self _ (by positivity))
    · exact hu2'.trans (sub_le_self _ (by positivity))
  have hs12 : (if j then P.sParam lam u else 1) = P.s1Param lam u τ ∧
      (if j then 1 else P.sParam lam u) = P.s2Param lam u τ := by
    have hle := P.η_cone_le
    cases j
    · simp only [jTau, Bool.false_eq_true, ite_false, sub_zero] at hτ'
      have hτle : τ ≤ 3 / 16 := by linarith [(abs_lt.mp hτ').2]
      simp [s1Param, s2Param, chi1_eq_one hτle, chi2_eq_zero (by linarith : τ ≤ 1 / 4)]
    · simp only [jTau, ite_true] at hτ'
      have hτge : 5 / 16 ≤ τ := by linarith [(abs_lt.mp hτ').1]
      simp [s1Param, s2Param, chi1_eq_zero (by linarith : 1 / 4 ≤ τ), chi2_eq_one hτge]
  unfold conePiece localPiece; congr 1; rw [cdisk_le _ _ _ hdist]; congr 2; apply Subtype.ext
  dsimp only
  rw [hpol, patchCoord_jDisk_scaleNorm_jLocal, hs12.1, hs12.2]

/-! ### The glued 4-strip cylinder family on `unitInterval × unitInterval × unitInterval` -/

def collarCylRaw (lam u τ : unitInterval) : Stage Q 2 :=
  if h1 : τ.val < 2 * P.η_cone / 3 then
    P.conePiece false lam.val u.val τ.val lam.2.1 lam.2.2 u.2.1 u.2.2
      (by simp [jTau, abs_of_nonneg τ.2.1]; linarith [P.η_cone_pos])
  else if h2 : τ.val ≤ 1 / 2 - 2 * P.η_cone / 3 then
    P.localPiece lam.val u.val τ.val lam.2.1 lam.2.2 u.2.1 u.2.2 ⟨τ.2.1, by linarith [P.η_cone_pos]⟩
  else if h3 : τ.val ≤ 1 / 2 then
    P.conePiece true lam.val u.val τ.val lam.2.1 lam.2.2 u.2.1 u.2.2
      (by simp only [jTau, ite_true]; rw [abs_lt]; constructor <;> linarith [P.η_cone_pos])
  else
    P.outsidePiece lam.val u.val τ.val lam.2.1 lam.2.2 u.2.1 u.2.2 ⟨le_of_not_ge h3, τ.2.2⟩

theorem collarCylRaw_eq_cone_false (lam u τ : unitInterval) (hτ : τ.val < P.η_cone) :
    P.collarCylRaw lam u τ =
      P.conePiece false lam.val u.val τ.val lam.2.1 lam.2.2 u.2.1 u.2.2
        (by simp [jTau, abs_of_nonneg τ.2.1]; exact hτ) := by
  unfold collarCylRaw
  by_cases h1 : τ.val < 2 * P.η_cone / 3
  · rw [dite_eq_left h1]
  · rw [dite_eq_right h1, dite_eq_left (by linarith [P.η_cone_le] : τ.val ≤ 1 / 2 - 2 * P.η_cone / 3)]
    exact (P.conePiece_eq_localPiece false lam.2.1 lam.2.2 u.2.1 u.2.2 ⟨τ.2.1, by linarith [P.η_cone_le]⟩
      (by simp [jTau, abs_of_nonneg τ.2.1]; exact hτ)
      (by simp only [jSide, jTau, Bool.false_eq_true, ite_false, one_mul, sub_zero]; linarith [P.η_cone_pos])
      (by simp only [jSide, jTau, Bool.false_eq_true, ite_false, one_mul, sub_zero]; linarith [(P.dParam_bounds lam.2.1 lam.2.2 u.2.2).2, P.D₀_le_cone, P.η_cone_pos])).symm

theorem collarCylRaw_eq_local (lam u τ : unitInterval)
    (h1 : P.η_cone / 2 ≤ τ.val) (h2 : τ.val ≤ 1 / 2 - P.η_cone / 2) :
    P.collarCylRaw lam u τ =
      P.localPiece lam.val u.val τ.val lam.2.1 lam.2.2 u.2.1 u.2.2 ⟨τ.2.1, by linarith [P.η_cone_pos]⟩ := by
  unfold collarCylRaw
  by_cases hc1 : τ.val < 2 * P.η_cone / 3
  · rw [dite_eq_left hc1]
    exact P.conePiece_eq_localPiece false lam.2.1 lam.2.2 u.2.1 u.2.2 ⟨τ.2.1, by linarith [P.η_cone_pos]⟩
      _ (by simp only [jSide, jTau, Bool.false_eq_true, ite_false, one_mul, sub_zero]; linarith [P.η_cone_pos])
      (by simp only [jSide, jTau, Bool.false_eq_true, ite_false, one_mul, sub_zero]; linarith [(P.dParam_bounds lam.2.1 lam.2.2 u.2.2).2, P.D₀_le_cone, P.η_cone_pos])
  · rw [dite_eq_right hc1]
    by_cases hc2 : τ.val ≤ 1 / 2 - 2 * P.η_cone / 3
    · rw [dite_eq_left hc2]
    · rw [dite_eq_right hc2, dite_eq_left (by linarith [P.η_cone_pos] : τ.val ≤ 1 / 2)]
      exact P.conePiece_eq_localPiece true lam.2.1 lam.2.2 u.2.1 u.2.2 ⟨τ.2.1, by linarith [P.η_cone_pos]⟩
        _ (by simp only [jSide, jTau, ite_true]; linarith [P.η_cone_pos])
        (by simp only [jSide, jTau, ite_true]; linarith [(P.dParam_bounds lam.2.1 lam.2.2 u.2.2).2, P.D₀_le_cone, P.η_cone_pos])

theorem collarCylRaw_eq_cone_true (lam u τ : unitInterval)
    (h1 : 1 / 2 - P.η_cone < τ.val) (h2 : τ.val ≤ 1 / 2) :
    P.collarCylRaw lam u τ =
      P.conePiece true lam.val u.val τ.val lam.2.1 lam.2.2 u.2.1 u.2.2
        (by simp only [jTau, ite_true]; rw [abs_lt]; constructor <;> linarith [P.η_cone_pos]) := by
  unfold collarCylRaw
  rw [dite_eq_right (by linarith [P.η_cone_le] : ¬ τ.val < 2 * P.η_cone / 3)]
  by_cases hc2 : τ.val ≤ 1 / 2 - 2 * P.η_cone / 3
  · rw [dite_eq_left hc2]
    exact (P.conePiece_eq_localPiece true lam.2.1 lam.2.2 u.2.1 u.2.2 ⟨τ.2.1, h2⟩
      _ (by simp only [jSide, jTau, ite_true]; linarith [P.η_cone_pos])
      (by simp only [jSide, jTau, ite_true]; linarith [(P.dParam_bounds lam.2.1 lam.2.2 u.2.2).2, P.D₀_le_cone, P.η_cone_pos])).symm
  · rw [dite_eq_right hc2, dite_eq_left h2]

theorem collarCylRaw_eq_outside (lam u τ : unitInterval) (hτ : 1 / 2 ≤ τ.val) :
    P.collarCylRaw lam u τ =
      P.outsidePiece lam.val u.val τ.val lam.2.1 lam.2.2 u.2.1 u.2.2 ⟨hτ, τ.2.2⟩ := by
  rcases hτ.eq_or_lt with hEq | hlt
  · rw [P.collarCylRaw_eq_cone_true lam u τ (by linarith [P.η_cone_pos]) hEq.symm.le]
    exact P.conePiece_eq_outsidePiece true lam.2.1 lam.2.2 u.2.1 u.2.2 ⟨hτ, τ.2.2⟩
      (by simp only [jTau, ite_true, ← hEq, sub_self, abs_zero]; exact P.η_cone_pos)
  · unfold collarCylRaw
    rw [dite_eq_right (by linarith [P.η_cone_le]), dite_eq_right (by linarith [P.η_cone_pos]),
      dite_eq_right (not_le.mpr hlt)]

theorem collarCylRaw_zero_eq_one (lam u : unitInterval) :
    P.collarCylRaw lam u 0 = P.collarCylRaw lam u 1 := by
  rw [P.collarCylRaw_eq_cone_false lam u 0 (by simpa using P.η_cone_pos),
    P.collarCylRaw_eq_outside lam u 1 (by norm_num)]
  have h := P.conePiece_eq_outsidePiece false lam.2.1 lam.2.2 u.2.1 u.2.2
    (show (1 : unitInterval).val ∈ Icc (1 / 2 : ℝ) 1 by norm_num)
    (by simp [jTau, P.η_cone_pos])
  convert h using 1; congr 1; norm_num

private theorem continuous_mkC {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => (⟨f x, g x⟩ : ℂ)) := by
  have : (fun x => (⟨f x, g x⟩ : ℂ)) = fun x => (f x : ℂ) + (g x : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp
  rw [this]; exact (Complex.continuous_ofReal.comp hf).add ((Complex.continuous_ofReal.comp hg).mul continuous_const)

theorem continuous_collarCylRaw :
    Continuous (fun p : unitInterval × unitInterval × unitInterval => P.collarCylRaw p.1 p.2.1 p.2.2) := by
  let S₁ : Set (unitInterval × unitInterval × unitInterval) := {p | p.2.2.val ≤ 2 * P.η_cone / 3}
  let S₂ : Set (unitInterval × unitInterval × unitInterval) := {p | P.η_cone / 2 ≤ p.2.2.val ∧ p.2.2.val ≤ 1 / 2 - P.η_cone / 2}
  let S₃ : Set (unitInterval × unitInterval × unitInterval) := {p | 1 / 2 - 2 * P.η_cone / 3 ≤ p.2.2.val ∧ p.2.2.val ≤ 1 / 2}
  let S₄ : Set (unitInterval × unitInterval × unitInterval) := {p | 1 / 2 ≤ p.2.2.val}
  have hτc : Continuous (fun p : unitInterval × unitInterval × unitInterval => p.2.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hS₁ : IsClosed S₁ := isClosed_le hτc continuous_const
  have hS₂ : IsClosed S₂ := (isClosed_le continuous_const hτc).inter (isClosed_le hτc continuous_const)
  have hS₃ : IsClosed S₃ := (isClosed_le continuous_const hτc).inter (isClosed_le hτc continuous_const)
  have hS₄ : IsClosed S₄ := isClosed_le continuous_const hτc
  have hdCont : Continuous (fun p : unitInterval × unitInterval × unitInterval => P.dParam p.1.val p.2.1.val) :=
    (continuous_subtype_val.comp continuous_fst).mul
      ((contDiff_collarDepthProf P.r_pos P.D₀_pos P.D₀_le_r).continuous.comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
  have hsCont : Continuous (fun p : unitInterval × unitInterval × unitInterval => P.sParam p.1.val p.2.1.val) := by
    unfold sParam
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).mul
        ((contDiff_collarScaleProf P.r_pos P.D₀_pos P.D₀_le_r).continuous.comp
          (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))))
  have hconeCont : ∀ (j : Bool) (T : Set (unitInterval × unitInterval × unitInterval))
      (hT : ∀ p ∈ T, |p.2.2.val - jTau j| < P.η_cone),
      (∀ p (hp : p ∈ T), P.collarCylRaw p.1 p.2.1 p.2.2 =
        P.conePiece j p.1.val p.2.1.val p.2.2.val p.1.2.1 p.1.2.2 p.2.1.2.1 p.2.1.2.2 (hT p hp)) →
      ContinuousOn (fun p : unitInterval × unitInterval × unitInterval => P.collarCylRaw p.1 p.2.1 p.2.2) T := by
    intro j T hT heq; rw [continuousOn_iff_continuous_domRestrict]
    have hqCont : Continuous (fun p : T => ((⟨p.1.2.2.val, -P.dParam p.1.1.val p.1.2.1.val⟩, 0) : ℂ × ℂ)) :=
      (continuous_mkC (hτc.comp continuous_subtype_val) (hdCont.comp continuous_subtype_val).neg).prodMk continuous_const
    have hpolCont : Continuous (fun p : T => jPolarC P.b j (⟨p.1.2.2.val, -P.dParam p.1.1.val p.1.2.1.val⟩, 0)) :=
      (continuousOn_jPolarC P.b j P.δ_lt (P.hbox j).1).comp_continuous hqCont fun p =>
        ⟨P.jSrc_mem_of_cone j p.1.1.2.1 p.1.1.2.2 p.1.2.1.2.2 (hT p.1 p.2),
         by simp [(P.dParam_bounds p.1.1.2.1 p.1.1.2.2 p.1.2.1.2.2).1]⟩
    have hscCont : Continuous (fun p : T => scaleNorm (P.sParam p.1.1.val p.1.2.1.val)
        (jPolarC P.b j (⟨p.1.2.2.val, -P.dParam p.1.1.val p.1.2.1.val⟩, 0))) := by
      unfold scaleNorm
      exact (continuous_mkC (Complex.continuous_re.comp (continuous_fst.comp hpolCont))
        ((hsCont.comp continuous_subtype_val).mul (Complex.continuous_im.comp (continuous_fst.comp hpolCont)))).prodMk
        (continuous_snd.comp hpolCont)
    have hfn : T.domRestrict (fun p : unitInterval × unitInterval × unitInterval => P.collarCylRaw p.1 p.2.1 p.2.2) =
        fun p : T => blockIn Q 2 1 one_le_two a.1 (cdisk (Q.sign 1 a.1) (a.2, j)
          ⟨jDisk P.b (center ((a.2, j) : Label (Q.kinkCount 1 a.1)))
            (scaleNorm (P.sParam p.1.1.val p.1.2.1.val) (jPolarC P.b j (⟨p.1.2.2.val, -P.dParam p.1.1.val p.1.2.1.val⟩, 0))),
            P.cone_cReg_mem j p.1.1.2.1 p.1.1.2.2 p.1.2.1.2.1 p.1.2.1.2.2 (hT p.1 p.2)⟩) := funext fun p => heq p.1 p.2
    rw [hfn]
    exact (blockIn Q 2 1 one_le_two a.1).continuous.comp
      ((continuous_cdisk (Q.sign 1 a.1) (a.2, j)).comp (((contDiff_jDisk P.b _).continuous.comp hscCont).subtype_mk _))
  have hc₁ := hconeCont false S₁
    (fun p hp => by have hle : p.2.2.val ≤ 2 * P.η_cone / 3 := hp; simp only [jTau, Bool.false_eq_true, ite_false, sub_zero, abs_of_nonneg p.2.2.2.1]; linarith [P.η_cone_pos])
    (fun p hp => by have hle : p.2.2.val ≤ 2 * P.η_cone / 3 := hp; exact P.collarCylRaw_eq_cone_false p.1 p.2.1 p.2.2 (by linarith [P.η_cone_pos]))
  have hc₃ := hconeCont true S₃
    (fun p hp => by obtain ⟨h1, h2⟩ := hp; simp only [jTau, ite_true]; rw [abs_lt]; constructor <;> linarith [P.η_cone_pos])
    (fun p hp => by obtain ⟨h1, h2⟩ := hp; exact P.collarCylRaw_eq_cone_true p.1 p.2.1 p.2.2 (by linarith [P.η_cone_pos]) h2)
  have hc₂ : ContinuousOn (fun p : unitInterval × unitInterval × unitInterval => P.collarCylRaw p.1 p.2.1 p.2.2) S₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hτs : Continuous (fun p : S₂ => p.1.2.2.val) := hτc.comp continuous_subtype_val
    have hds : Continuous (fun p : S₂ => P.dParam p.1.1.val p.1.2.1.val) := hdCont.comp continuous_subtype_val
    have hss : Continuous (fun p : S₂ => P.sParam p.1.1.val p.1.2.1.val) := hsCont.comp continuous_subtype_val
    have hcA := (ThreeStageSmoothAtlas.continuous_cA P.b).comp ((hτs.prodMk (continuous_const (y := (0 : ℂ)))).prodMk hds)
    have hσ : Continuous (fun p : S₂ => localSigma P.b (P.dParam p.1.1.val p.1.2.1.val) p.1.2.2.val) := by
      have : (fun p : S₂ => localSigma P.b (P.dParam p.1.1.val p.1.2.1.val) p.1.2.2.val) =
          fun p => (ThreeStageSmoothAtlas.cA P.b ((p.1.2.2.val, 0), P.dParam p.1.1.val p.1.2.1.val)).1 := funext fun p => localSigma_eq_cA P.b _ _
      rw [this]; exact continuous_fst.comp hcA
    have hθ : Continuous (fun p : S₂ => localTheta P.b (P.dParam p.1.1.val p.1.2.1.val) p.1.2.2.val) := by
      have : (fun p : S₂ => localTheta P.b (P.dParam p.1.1.val p.1.2.1.val) p.1.2.2.val) =
          fun p => (ThreeStageSmoothAtlas.cA P.b ((p.1.2.2.val, 0), P.dParam p.1.1.val p.1.2.1.val)).2.1 := funext fun p => localTheta_eq_cA1 P.b _ _
      rw [this]; exact continuous_fst.comp (continuous_snd.comp hcA)
    have hQ := ((hσ.pow 2).add (hds.pow 2)).sqrt
    have hr1 : Continuous (fun p : S₂ => ThreeStageSmoothAtlas.collarRadius1 (P.dParam p.1.1.val p.1.2.1.val) (localSigma P.b (P.dParam p.1.1.val p.1.2.1.val) p.1.2.2.val)) := (continuous_const.add ((hσ.add hQ).div_const 2)).sub hds
    have hr2 : Continuous (fun p : S₂ => ThreeStageSmoothAtlas.collarRadius2 (P.dParam p.1.1.val p.1.2.1.val) (localSigma P.b (P.dParam p.1.1.val p.1.2.1.val) p.1.2.2.val)) := (continuous_const.add ((hσ.neg.add hQ).div_const 2)).sub hds
    have hs1 : Continuous (fun p : S₂ => P.s1Param p.1.1.val p.1.2.1.val p.1.2.2.val) := ((continuous_const.sub (contDiff_chi1.continuous.comp hτs)).mul hss).add (contDiff_chi1.continuous.comp hτs)
    have hs2 : Continuous (fun p : S₂ => P.s2Param p.1.1.val p.1.2.1.val p.1.2.2.val) := ((continuous_const.sub (contDiff_chi2.continuous.comp hτs)).mul hss).add (contDiff_chi2.continuous.comp hτs)
    have hlocCont : Continuous (fun p : S₂ => localArcScaled P.b (P.s1Param p.1.1.val p.1.2.1.val p.1.2.2.val) (P.s2Param p.1.1.val p.1.2.1.val p.1.2.2.val) (P.dParam p.1.1.val p.1.2.1.val) p.1.2.2.val) :=
      ((hs1.mul hr1).smul (ThreeStageSmoothAtlas.contDiff_expI.continuous.comp hθ)).prodMk ((hs2.mul hr2).smul (ThreeStageSmoothAtlas.contDiff_expI.continuous.comp hθ))
    have hfn : S₂.domRestrict (fun p : unitInterval × unitInterval × unitInterval => P.collarCylRaw p.1 p.2.1 p.2.2) =
        fun p : S₂ => P.localPiece p.1.1.val p.1.2.1.val p.1.2.2.val p.1.1.2.1 p.1.1.2.2 p.1.2.1.2.1 p.1.2.1.2.2 ⟨p.1.2.2.2.1, by linarith [p.2.2, P.η_cone_pos]⟩ := funext fun p => P.collarCylRaw_eq_local p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2
    rw [hfn]; unfold localPiece
    exact (blockIn Q 2 1 one_le_two a.1).continuous.comp ((FiniteKinkPlumbing.isClosedEmbedding_localInclusion (Q.sign 1 a.1) a.2).continuous.comp ((KinkyPlumbing.closedPlumbingHomeomorph P.b _).symm.continuous.comp (hlocCont.subtype_mk _)))
  have hc₄ : ContinuousOn (fun p : unitInterval × unitInterval × unitInterval => P.collarCylRaw p.1 p.2.1 p.2.2) S₄ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfn : S₄.domRestrict (fun p : unitInterval × unitInterval × unitInterval => P.collarCylRaw p.1 p.2.1 p.2.2) =
        fun p : S₄ => P.outsidePiece p.1.1.val p.1.2.1.val p.1.2.2.val p.1.1.2.1 p.1.1.2.2 p.1.2.1.2.1 p.1.2.1.2.2 ⟨p.2, p.1.2.2.2.2⟩ := funext fun p => P.collarCylRaw_eq_outside p.1.1 p.1.2.1 p.1.2.2 p.2
    rw [hfn]; unfold outsidePiece outsidePoint
    have htCont : Continuous (fun p : S₄ => (⟨2 - 2 * p.1.2.2.val, arcParam_mem ⟨p.2, p.1.2.2.2.2⟩⟩ : unitInterval)) :=
      (continuous_const.sub (continuous_const.mul (hτc.comp continuous_subtype_val))).subtype_mk _
    have hbase : Continuous (fun p : S₄ =>
        (P.outsidePoint p.1.1.val p.1.2.1.val p.1.2.2.val p.1.1.2.1 p.1.1.2.2 p.1.2.1.2.1 p.1.2.1.2.2 ⟨p.2, p.1.2.2.2.2⟩).1) :=
      ((continuous_const.add (continuous_subtype_val.comp (continuous_fst.comp
        ((BoundaryPeriodicFamily.continuous_outsidePoint P.b).comp (htCont.prodMk continuous_const))))).subtype_mk _)
    have hAng : Continuous (fun p : S₄ => BoundaryPeriodicFamily.normalAngle P.b (2 - 2 * p.1.2.2.val) 0 0) := by
      have : (fun p : S₄ => BoundaryPeriodicFamily.normalAngle P.b (2 - 2 * p.1.2.2.val) 0 0) = fun _ => Real.pi / 2 :=
        funext fun _ => by unfold BoundaryPeriodicFamily.normalAngle; ring
      rw [this]; exact continuous_const
    have hNorm : Continuous (fun p : S₄ =>
        (P.outsidePoint p.1.1.val p.1.2.1.val p.1.2.2.val p.1.1.2.1 p.1.1.2.2 p.1.2.1.2.1 p.1.2.1.2.2 ⟨p.2, p.1.2.2.2.2⟩).2) :=
      (((hsCont.comp continuous_subtype_val).mul (continuous_const.sub (hdCont.comp continuous_subtype_val))).smul (ThreeStageSmoothAtlas.contDiff_expI.continuous.comp hAng)).subtype_mk _
    exact (blockIn Q 2 1 one_le_two a.1).continuous.comp ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion (Q.sign 1 a.1)).continuous.comp (hbase.prodMk hNorm))
  have hcov : ((S₁ ∪ S₂) ∪ S₃) ∪ S₄ = univ := by
    apply eq_univ_of_forall; intro p
    rcases le_or_gt p.2.2.val (2 * P.η_cone / 3) with h1 | h1
    · exact Or.inl (Or.inl (Or.inl h1))
    · rcases le_or_gt p.2.2.val (1 / 2 - P.η_cone / 2) with h2 | h2
      · exact Or.inl (Or.inl (Or.inr ⟨by linarith [P.η_cone_pos], h2⟩))
      · rcases le_or_gt p.2.2.val (1 / 2) with h3 | h3
        · exact Or.inl (Or.inr ⟨by linarith [P.η_cone_pos], h3⟩)
        · exact Or.inr h3.le
  rw [← continuousOn_univ, ← hcov]
  exact (((hc₁.union_of_isClosed hc₂ hS₁ hS₂).union_of_isClosed hc₃ (hS₁.union hS₂) hS₃).union_of_isClosed hc₄ ((hS₁.union hS₂).union hS₃) hS₄)

end CollarPortParams
end Poincare4D.A9Y
