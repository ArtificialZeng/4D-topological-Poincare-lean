import PCA2AngleBounds

/-! Actual angular-window production at the unchanged chosen junction scale. -/
noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.ParentCollarLead
namespace PCA2
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (leftParameter rightParameter epsilon phaseConstant)

def regBase (negative : Bool) (lam : ℝ → ℝ) (q : ℂ × ℂ) : ℝ × ℝ :=
  collarBase negative (regDepth lam (-q.1.im) q.2)
    (AffineMap.lineMap (leftParameter negative) (rightParameter negative) (2*q.1.re),q.2.re)

/-- A port base radius separated from the corner forces the appropriate sign of sigma. -/
theorem zero_radius_sign (j : Bool) (σ : ℝ)
    (hb : 3/16 < (if j then collarRadius2 0 σ else collarRadius1 0 σ)) :
    if j then σ < -1/16 else 1/16 < σ := by
  cases j <;> simp only [Bool.false_eq_true, ↓reduceIte, collarRadius1, collarRadius2,
    zero_pow (by norm_num : (2:ℕ) ≠ 0), add_zero, Real.sqrt_sq_eq_abs, sub_zero] at hb ⊢
  all_goals
    by_cases hs : 0 ≤ σ
    · rw [abs_of_nonneg hs] at hb
      norm_num [normalRadius] at hb <;> linarith
    · rw [abs_of_neg (lt_of_not_ge hs)] at hb
      norm_num [normalRadius] at hb <;> linarith

/-- The two outer linear branches of the PL graph are forced by the signed sigma margin. -/
theorem negative_zero_phase (j : Bool) (u v : ℝ) (hv : |v| ≤ 1/16)
    (hσ : if j then (collarBase true 0 (u,v)).1 < -1/16 else 1/16 < (collarBase true 0 (u,v)).1) :
    (collarBase true 0 (u,v)).2 = phaseRef true j + v/2 := by
  obtain ⟨hvl,hvu⟩ := abs_le.mp hv
  unfold collarBase at hσ ⊢
  simp only [ite_true, smoothGraph_zero] at hσ ⊢
  unfold BoundaryLocalFlowbox.graph at hσ ⊢
  by_cases hleft : u+v/2 ≤ Real.pi/2
  · rw [max_eq_right (by linarith : u+v/2-Real.pi/2 ≤ 0),
      max_eq_right (by linarith [Real.pi_pos] : u+v/2-3*Real.pi/2 ≤ 0)] at hσ ⊢
    cases j with
    | false => simp only [phaseRef, Bool.false_eq_true, ↓reduceIte]; ring
    | true => simp only [ite_true] at hσ; exfalso; linarith
  · by_cases hright : u+v/2 ≤ 3*Real.pi/2
    · rw [max_eq_left (by linarith : 0 ≤ u+v/2-Real.pi/2),
        max_eq_right (by linarith : u+v/2-3*Real.pi/2 ≤ 0)] at hσ ⊢
      cases j <;> simp only [Bool.false_eq_true, ↓reduceIte] at hσ <;> exfalso <;> linarith
    · rw [max_eq_left (by linarith [Real.pi_pos] : 0 ≤ u+v/2-Real.pi/2),
        max_eq_left (by linarith : 0 ≤ u+v/2-3*Real.pi/2)] at hσ ⊢
      cases j with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at hσ; exfalso; linarith
      | true => simp only [phaseRef, ite_true]; ring

/-- Exact zero-depth base phase, deduced from the already-proved uniform radial control. -/
theorem base_zero_phase {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hlo : 0 ≤ jSide j * (q.1.re-jTau j)) (hhi : jSide j * (q.1.re-jTau j) < T.coordinates.η) :
    (collarBase (sign k) 0
      (AffineMap.lineMap (leftParameter (sign k)) (rightParameter (sign k)) (2*q.1.re),q.2.re)).2 =
      phaseRef (sign k) j + q.2.re/2 := by
  have hx : |q.1.re-jTau j| < T.coordinates.η := by
    cases j with
    | false => simp only [jSide, Bool.false_eq_true, ↓reduceIte, one_mul] at hlo hhi; rw [abs_of_nonneg hlo]; exact hhi
    | true => simp only [jSide, ↓reduceIte, neg_one_mul] at hlo hhi; rw [abs_of_nonpos (by linarith)]; exact hhi
  have hp : ‖((0,0,q.1.re-jTau j) : RadialParam)‖ < controlRadius (sign k) := by
    have hn : ‖((0,0,q.1.re-jTau j) : RadialParam)‖ = |q.1.re-jTau j| := by
      simp [Prod.norm_def, Real.norm_eq_abs]
    rw [hn]
    exact hx.trans_le (T.small.eta_bound.trans (by linarith [controlRadius_pos (sign k)]))
  have hζ : ‖q.2‖ ≤ 1/16 := hq.1.2.1.le.trans T.coordinates.small
  have hc := (controlRadius_spec (sign k) j (0,0,q.1.re-jTau j) q.2 hp hζ).1
  have he : jTau j+(q.1.re-jTau j) = q.1.re := by ring
  let u := AffineMap.lineMap (leftParameter (sign k)) (rightParameter (sign k)) (2*q.1.re)
  have hB : 3/16 < (if j then collarRadius2 0 (collarBase (sign k) 0 (u,q.2.re)).1
      else collarRadius1 0 (collarBase (sign k) 0 (u,q.2.re)).1) := by
    have hl := (abs_lt.mp hc).1
    cases j <;> simp [localBaseParam, jLocalR, regDepth, he, u] at hl ⊢ <;>
      norm_num [portRadius] at hl <;> linarith only [hl]
  have hs := zero_radius_sign j _ hB
  cases hn : sign k with
  | false => simp [hn, collarBase, phaseRef]
  | true =>
    have hh := negative_zero_phase j u q.2.re ((Complex.abs_re_le_norm _).trans hζ) (by simpa only [hn] using hs)
    simpa only [u, hn] using hh

/-- The actual regularized base phase remains within 1/16 of its correct junction center. -/
theorem regBase_phase_bound {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hlo : 0 ≤ jSide j * (q.1.re-jTau j)) (hhi : jSide j * (q.1.re-jTau j) < T.coordinates.η) :
    |(regBase (sign k) T.coordinates.lam q).2-phaseRef (sign k) j| < 1/16 := by
  have hd0 : 0 ≤ -q.1.im := neg_nonneg.mpr hq.2
  have hκ : T.coordinates.κ < T.coordinates.η/16 := by
    have hh := (div_lt_iff₀ T.small.data.η_pos).mp T.small.kappa_bound
    change T.small.data.κ < T.small.data.η/16
    linarith only [hh]
  have hε : T.coordinates.ε ≤ T.coordinates.η/16 := T.small.epsilon_bound
  have hη : T.coordinates.η ≤ 1/128 := T.small.eta_cap
  have hdε := (neg_le_abs q.1.im).trans_lt hq.1.1
  have hd : regDepth T.coordinates.lam (-q.1.im) q.2 < 1/32 := by
    have hh := regDepth_le_add T.coordinates.profile hd0 q.2
    linarith only [hh,hκ,hε,hη,hdε]
  have hb0 := base_zero_phase T j q hq hlo hhi
  have hlip := base_phase_depth_lip (sign k) (regDepth T.coordinates.lam (-q.1.im) q.2)
    (AffineMap.lineMap (leftParameter (sign k)) (rightParameter (sign k)) (2*q.1.re)) q.2.re
    (Real.sqrt_nonneg _)
  obtain ⟨hll, hlu⟩ := abs_le.mp hlip
  have hz := abs_le.mp ((Complex.abs_re_le_norm _).trans (hq.1.2.1.le.trans T.coordinates.small))
  unfold regBase
  rw [abs_lt]
  constructor <;> linarith only [hb0,hll,hlu,hz.1,hz.2,hd]

/-- Both local-side phases obey exactly the windows needed by jDisk_injOn. -/
theorem local_angles_produced {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hlo : 0 ≤ jSide j * (q.1.re-jTau j)) (hhi : jSide j * (q.1.re-jTau j) < T.coordinates.η) :
    |(jLocalR2 (sign k) j T.coordinates.lam T.coordinates.η q).2.re-Real.pi/2| < Real.pi/2 ∧
      |jTheta (sign k) (jLocalR2 (sign k) j T.coordinates.lam T.coordinates.η q)-Real.pi/2| < Real.pi/2 := by
  have hb := regBase_phase_bound T j q hq hlo hhi
  have hv : |q.2.im| ≤ 1/16 := (Complex.abs_im_le_norm _).trans (hq.1.2.1.le.trans T.coordinates.small)
  obtain ⟨hw0,hw1⟩ := smoothWeight_bounds (regDepth T.coordinates.lam (-q.1.im) q.2)
    (regBase (sign k) T.coordinates.lam q).1
  have hh := phaseModel_window (sign k) j (regBase (sign k) T.coordinates.lam q).2 q.2.im _ hb hv hw0 hw1
  cases j <;> simpa only [phaseModel, jLocalR2, jLocalR, regBase, jTheta,
    Bool.false_eq_true, ↓reduceIte] using hh

/-- Full angular-window producer for the actual unchanged cone map. -/
theorem cone_angles_produced {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hlo : 0 ≤ jSide j * (q.1.re-jTau j)) (hhi : jSide j * (q.1.re-jTau j) < T.coordinates.η) :
    jPolarOK (sign k) (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q) := by
  obtain ⟨hb0,hb1,_⟩ := cone_polar_bounds T.small T.small.eta_bound j q hq hlo hhi
  have hbase := (cone_original_rows T.small T.small.eta_bound j q hq hlo hhi).1
  have hbase' : normalRadius < (jLocalR (sign k) j T.coordinates.lam q).1.re := by
    change normalRadius < (jLocalR (sign k) j T.small.data.lam q).1.re
    have hl := (abs_lt.mp hbase).1
    norm_num [portRadius, normalRadius] at hl ⊢
    linarith only [hl]
  have hn := (cone_normal_bounds (sign k) j T.coordinates.lam T.coordinates.η q (neg_nonneg.mpr hq.2) hbase').1
  have hd := (neg_le_abs q.1.im).trans_lt hq.1.1
  have hε : T.coordinates.ε ≤ T.coordinates.η/16 := T.small.epsilon_bound
  have hη : T.coordinates.η ≤ 1/128 := T.small.eta_cap
  have hn0 : 0 < (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q).1.im := by
    norm_num [normalRadius] at hn
    linarith only [hn,hd,hε,hη]
  obtain ⟨hlα,hlθ⟩ := local_angles_produced T j q hq hlo hhi
  have hu : |q.2.re| ≤ 1/16 := (Complex.abs_re_le_norm _).trans (hq.1.2.1.le.trans T.coordinates.small)
  have hv : |q.2.im| ≤ 1/16 := (Complex.abs_im_le_norm _).trans (hq.1.2.1.le.trans T.coordinates.small)
  obtain ⟨hoα,hoθ⟩ := outside_angles (sign k) j q hlo (hhi.le.trans hη) hu hv
  obtain ⟨hw0,hw1⟩ := jWeightR_bounds j T.coordinates.lam q
  refine ⟨hb0,hb1,hn0,?_,?_⟩
  · have he : (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q).2.re =
      (1-jWeightR j T.coordinates.lam q)*(jLocalR2 (sign k) j T.coordinates.lam T.coordinates.η q).2.re+
        jWeightR j T.coordinates.lam q*(jOut (sign k) j q).2.re := by simp [jPolarR2]; ring
    rw [he]
    exact abs_comb_lt hlα hoα hw0 hw1
  · rw [jPolarR2, jTheta_comb]
    exact abs_comb_lt hlθ hoθ hw0 hw1

end PCA2
end Poincare4D.ParentCollarLead
