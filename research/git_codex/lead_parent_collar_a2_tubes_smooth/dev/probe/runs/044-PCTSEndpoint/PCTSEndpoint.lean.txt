import PCTSSmoothGlue

noncomputable section
set_option autoImplicit false
open Set Metric
namespace Poincare4D.ParentCollarLead
namespace PCTS
open ThreeStageSmoothAtlas PCA2
open GlobalSelfPlumbing (Ambient normalRadius portRadius)

/-- The radial correction cutoff is positive on the ENTIRE interior of the box. -/
theorem cutoff_pos_inside {η X : ℝ} (hη : 0 < η) (hX : |X| < η) : 0 < jCut η X := by
  unfold jCut
  apply Real.smoothTransition.pos_of_pos
  have hr : 2*|X|/η < 2 := (div_lt_iff₀ hη).mpr (by linarith)
  linarith

/-- In the open outer half-shell the cutoff is strictly between 0 and 1, not zero. -/
theorem cutoff_outer_half {η X : ℝ} (hη : 0 < η) (hlo : η/2 < |X|) (hhi : |X| < η) :
    0 < jCut η X ∧ jCut η X < 1 := by
  refine ⟨cutoff_pos_inside hη hhi,?_⟩
  unfold jCut
  apply Real.smoothTransition.lt_one_of_lt_one
  have hr : 1 < 2*|X|/η := (lt_div_iff₀ hη).mpr (by linarith)
  linarith

theorem cutoff_three_quarters {η : ℝ} (hη : 0 < η) : jCut η (3*η/4) = 1/2 := by
  unfold jCut
  rw [abs_of_pos (by positivity : 0 < 3*η/4)]
  have he : 2-2*(3*η/4)/η = (1/2 : ℝ) := by field_simp; ring
  rw [he,RevPC.st_half]

/-- The outside blending weight vanishes in this shell, but the radial correction remains. -/
theorem shell_blend_zero (j : Bool) (lam : ℝ → ℝ) {η : ℝ} (hη : 0 < η) (q : Ambient)
    (hlo : η/2 ≤ jSide j*(q.1.re-jTau j))
    (hd : 0 < regDepth lam (-q.1.im) q.2) (hdη : regDepth lam (-q.1.im) q.2 ≤ η) :
    jWeightR j lam q = 0 := by
  have ht : 1 ≤ 2*jSide j*(q.1.re-jTau j)/regDepth lam (-q.1.im) q.2 := by
    rw [le_div_iff₀ hd]
    nlinarith
  simp only [jWeightR,ite_eq_left hd,Real.smoothTransition.one_of_one_le ht,sub_self]

/-- The actual first polar radius differs from the neighbouring LOCAL formula throughout
an annular shell with nonzero regularized-depth defect. -/
theorem shell_radius_defect (negative j : Bool) (lam : ℝ → ℝ) {η : ℝ}
    (hη : 0 < η) (q : Ambient) (hlo : η/2 ≤ jSide j*(q.1.re-jTau j))
    (hhi : jSide j*(q.1.re-jTau j) < η)
    (hd : 0 < regDepth lam (-q.1.im) q.2) (hdη : regDepth lam (-q.1.im) q.2 ≤ η)
    (hdef : 0 < regDepth lam (-q.1.im) q.2+q.1.im) :
    (jLocalR negative j lam q).1.re-(jPolarR2 negative j lam η q).1.re =
      jCut η (q.1.re-jTau j)*(regDepth lam (-q.1.im) q.2+q.1.im) ∧
    (jPolarR2 negative j lam η q).1.re < (jLocalR negative j lam q).1.re := by
  have hx : |q.1.re-jTau j| < η := by
    cases j
    · simp only [jSide,Bool.false_eq_true,↓reduceIte,one_mul] at hlo hhi
      rw [abs_of_nonneg (by linarith)]
      exact hhi
    · simp only [jSide,↓reduceIte,neg_one_mul] at hlo hhi
      rw [abs_of_nonpos (by linarith)]
      exact hhi
  have hw := shell_blend_zero j lam hη q hlo hd hdη
  have he : (jLocalR negative j lam q).1.re-(jPolarR2 negative j lam η q).1.re =
      jCut η (q.1.re-jTau j)*(regDepth lam (-q.1.im) q.2+q.1.im) := by
    simp only [jPolarR2,hw,zero_smul,add_zero,jLocalR2]
    ring
  exact ⟨he,by linarith [mul_pos (cutoff_pos_inside hη hx) hdef]⟩

/-- Explicit annular negative input of the ACTUAL prepared map. -/
def shellPoint {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) : Ambient :=
  (⟨3*T.coordinates.η/4,-T.coordinates.ε/2⟩,
    (ExplicitFiniteGeneratorTubes.radius sign k+T.coordinates.ε/2 : ℝ))

theorem shellPoint_parent {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) :
    shellPoint T ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε ∧
    (shellPoint T).1.im < 0 ∧ ExplicitFiniteGeneratorTubes.radius sign k < ‖(shellPoint T).2‖ := by
  have hε := T.coordinates.ε_pos
  have hδ := ExplicitFiniteGeneratorTubes.radius_pos sign k
  have hn : ‖(shellPoint T).2‖ = ExplicitFiniteGeneratorTubes.radius sign k+T.coordinates.ε/2 := by
    change ‖((ExplicitFiniteGeneratorTubes.radius sign k+T.coordinates.ε/2 : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < ExplicitFiniteGeneratorTubes.radius sign k+T.coordinates.ε/2)]
  refine ⟨⟨⟨?_,?_,Or.inl ?_⟩,?_⟩,?_,?_⟩
  · change |-T.coordinates.ε/2| < T.coordinates.ε
    rw [abs_of_neg (by linarith)]
    linarith
  · rw [hn]; linarith
  · change -T.coordinates.ε/2 ≤ 0; linarith
  · change -T.coordinates.ε/2 ≤ 0; linarith
  · change -T.coordinates.ε/2 < 0; linarith
  · rw [hn]; linarith

/-- Exact nonzero correction at 3eta/4, for EVERY actual prepared tube, not a freely
chosen artificial profile. No FundamentalInjectivityProduced hypothesis is used. -/
theorem prepared_shell_defect {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) :
    let q := shellPoint T
    jWeightR false T.coordinates.lam q = 0 ∧
    jCut T.coordinates.η (q.1.re-jTau false) = 1/2 ∧
    0 < regDepth T.coordinates.lam (-q.1.im) q.2+q.1.im ∧
    (jLocalR (sign k) false T.coordinates.lam q).1.re-
      (jPolarR2 (sign k) false T.coordinates.lam T.coordinates.η q).1.re =
        (regDepth T.coordinates.lam (-q.1.im) q.2+q.1.im)/2 := by
  let q := shellPoint T
  have hq := (shellPoint_parent T).1
  have hn := (shellPoint_parent T).2.1
  have ha := (shellPoint_parent T).2.2
  have hl : 0 < T.coordinates.lam ‖q.2‖ := T.coordinates.profile.2.2.1 _ ha
  have hd : 0 < regDepth T.coordinates.lam (-q.1.im) q.2 := by
    unfold regDepth
    exact Real.sqrt_pos.2 (by nlinarith [sq_nonneg (-q.1.im)])
  have hD : 0 ≤ -q.1.im := le_of_lt (neg_pos.mpr hn)
  have hdef : 0 < regDepth T.coordinates.lam (-q.1.im) q.2+q.1.im := by
    have hh : (-q.1.im)^2 < (-q.1.im)^2+(T.coordinates.lam ‖q.2‖)^2 := by nlinarith
    have hs := Real.sqrt_lt_sqrt (sq_nonneg (-q.1.im)) hh
    rw [Real.sqrt_sq hD] at hs
    simpa only [regDepth,sub_neg_eq_add] using (sub_pos.mpr hs)
  have hdη : regDepth T.coordinates.lam (-q.1.im) q.2 ≤ T.coordinates.η := by
    have hb := (neg_le_abs q.1.im).trans_lt hq.1.1
    exact (regDepth_le_add T.coordinates.profile hD q.2).trans (by linarith [T.coordinates.fits])
  have hx : q.1.re-jTau false = 3*T.coordinates.η/4 := by simp [q,shellPoint,jTau]
  have hlo : T.coordinates.η/2 ≤ jSide false*(q.1.re-jTau false) := by
    simp only [jSide,Bool.false_eq_true,↓reduceIte,one_mul,hx]
    linarith [T.coordinates.η_pos]
  have hhi : jSide false*(q.1.re-jTau false) < T.coordinates.η := by
    simp only [jSide,Bool.false_eq_true,↓reduceIte,one_mul,hx]
    linarith [T.coordinates.η_pos]
  have hc : jCut T.coordinates.η (q.1.re-jTau false) = 1/2 := by
    rw [hx]; exact cutoff_three_quarters T.coordinates.η_pos
  have he := (shell_radius_defect (sign k) false T.coordinates.lam T.coordinates.η_pos q hlo hhi hd hdη hdef).1
  rw [hc] at he
  refine ⟨shell_blend_zero false T.coordinates.lam T.coordinates.η_pos q hlo hd hdη,hc,hdef,?_⟩
  linarith

/-- The shell defect survives in the SAME canonical port chart of the produced map.
Both the cone point and uncorrected local polar point have genuine diskSource membership;
their canonical chart images are unequal. This is not merely a total-function diagnostic. -/
theorem produced_shell_noncoincidence (hJ : junctionSmallTarget) {n : ℕ}
    (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    let T := chosenTube hJ sign k ε₀ hε₀
    let q := shellPoint T
    let C := jDisk (sign k) (FiniteKinkPorts.center (k,false))
      (jPolarR2 (sign k) false T.coordinates.lam T.coordinates.η q)
    let L := jDisk (sign k) (FiniteKinkPorts.center (k,false)) (jLocalR (sign k) false T.coordinates.lam q)
    ∃ hc : C ∈ diskSource (k,false), ∃ hl : L ∈ diskSource (k,false),
      producedMap hJ sign k N ε₀ hε₀ q = diskChart sign (k,false) ⟨C,hc⟩ ∧
      dist C.1 (FiniteKinkPorts.center (k,false)) =
        (jLocalR (sign k) false T.coordinates.lam q).1.re-
          (regDepth T.coordinates.lam (-q.1.im) q.2+q.1.im)/2 ∧
      producedMap hJ sign k N ε₀ hε₀ q ≠ diskChart sign (k,false) ⟨L,hl⟩ := by
  let T := chosenTube hJ sign k ε₀ hε₀
  let q := shellPoint T
  let c := jPolarR2 (sign k) false T.coordinates.lam T.coordinates.η q
  let l := jLocalR (sign k) false T.coordinates.lam q
  have hq := (shellPoint_parent T).1
  have hn : q.1.im < 0 := (shellPoint_parent T).2.1
  have hη := T.coordinates.η_pos
  have hlo : 0 ≤ jSide false*(q.1.re-jTau false) := by
    simp only [jSide,jTau,Bool.false_eq_true,↓reduceIte,one_mul,sub_zero]
    change 0 ≤ 3*T.coordinates.η/4
    positivity
  have hhi : jSide false*(q.1.re-jTau false) < T.coordinates.η := by
    simp only [jSide,jTau,Bool.false_eq_true,↓reduceIte,one_mul,sub_zero]
    change 3*T.coordinates.η/4 < T.coordinates.η
    linarith [T.coordinates.η_pos]
  obtain ⟨_,_,hdef,he⟩ := prepared_shell_defect T
  obtain ⟨hc,hmap⟩ := cone_disk_formula T N false q hq hn hlo hhi
  have hcp : 0 < c.1.re :=
    (by norm_num [normalRadius] : (0:ℝ)<normalRadius).trans (prepared_cone_OK T false q hq hn hlo hhi).1
  have hdistc : dist (jDisk (sign k) (FiniteKinkPorts.center (k,false)) c).1
      (FiniteKinkPorts.center (k,false)) = c.1.re := by
    simp only [jDisk,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,norm_expI,
      mul_one,abs_of_pos hcp]
  have hbase := (cone_original_rows T.small T.small.eta_bound false q hq hlo hhi).1
  have hbl : normalRadius < l.1.re ∧ l.1.re < 1/2 := by
    change |l.1.re-portRadius| < 1/32 at hbase
    rw [abs_lt] at hbase
    norm_num [normalRadius,portRadius] at *
    constructor <;> linarith
  have hD : 0 ≤ -q.1.im := le_of_lt (neg_pos.mpr hn)
  obtain ⟨hnlo,hnhi⟩ := local_normal_bounds (sign k) false T.coordinates.lam q hD hbl.1
  have hnp : 0 < l.1.im := by
    have hh := prepared_depth_pos T q hq
    change normalRadius- -q.1.im ≤ l.1.im at hnlo
    linarith
  have hnlt : l.1.im < normalRadius := by
    change l.1.im ≤ normalRadius-(-q.1.im)/2 at hnhi
    exact hnhi.trans_lt (sub_lt_self normalRadius (half_pos (neg_pos.mpr hn)))
  have hl : jDisk (sign k) (FiniteKinkPorts.center (k,false)) l ∈ diskSource (k,false) := by
    refine ⟨?_,?_⟩
    · simpa only [jDisk,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,norm_expI,
        mul_one,abs_of_pos ((by norm_num [normalRadius] : (0:ℝ)<normalRadius).trans hbl.1)] using hbl.2
    · simpa only [jDisk,norm_smul,Real.norm_eq_abs,norm_expI,mul_one,abs_of_pos hnp] using hnlt
  refine ⟨hc,hl,hmap,?_,?_⟩
  · rw [hdistc]
    change c.1.re = l.1.re-(regDepth T.coordinates.lam (-q.1.im) q.2+q.1.im)/2
    linarith
  · intro heq
    have hp := (isOpenEmbedding_diskChart sign (k,false)).injective (hmap.symm.trans heq)
    have hd := congrArg (fun x : diskSource (k,false) => dist (x : Ambient).1 (FiniteKinkPorts.center (k,false))) hp
    have hdistl : dist (jDisk (sign k) (FiniteKinkPorts.center (k,false)) l).1
        (FiniteKinkPorts.center (k,false)) = l.1.re := by
      simp only [jDisk,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,norm_expI,
        mul_one,abs_of_pos ((by norm_num [normalRadius] : (0:ℝ)<normalRadius).trans hbl.1)]
    change dist (jDisk (sign k) (FiniteKinkPorts.center (k,false)) c).1 _ =
      dist (jDisk (sign k) (FiniteKinkPorts.center (k,false)) l).1 _ at hd
    rw [hdistc,hdistl] at hd
    change 0 < regDepth T.coordinates.lam (-q.1.im) q.2+q.1.im at hdef
    change l.1.re-c.1.re = (regDepth T.coordinates.lam (-q.1.im) q.2+q.1.im)/2 at he
    linarith

end PCTS
end Poincare4D.ParentCollarLead
