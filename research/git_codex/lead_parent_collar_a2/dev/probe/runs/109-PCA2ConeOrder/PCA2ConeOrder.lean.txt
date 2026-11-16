import PCA2CutoffOrder

/-! Quantitative cone/local ordering on the positive sign where the blend weight is zero. -/
noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.ParentCollarLead.PCA2
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (gap leftParameter rightParameter)

theorem parent_profile_le {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε) :
    C.lam ‖q.2‖ ≤ C.ε/4 := by
  by_cases h : ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k
  · rw [C.profile.2.1 _ h]; exact div_nonneg C.ε_pos.le (by norm_num)
  · have hδ := C.profile.2.1 _ (le_refl (ExplicitFiniteGeneratorTubes.radius sign k))
    have hh := C.profile.2.2.2.1 ‖q.2‖ (ExplicitFiniteGeneratorTubes.radius sign k)
    rw [hδ,sub_zero,abs_of_nonneg (profile_nonneg C.profile _),abs_of_pos (sub_pos.mpr (lt_of_not_ge h))] at hh
    linarith [hq.1.2.1]

theorem parent_regDepth_gap {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε) :
    0 ≤ regDepth C.lam (-q.1.im) q.2-(-q.1.im) ∧
      regDepth C.lam (-q.1.im) q.2-(-q.1.im) ≤ C.ε/4 := by
  have hD : 0 ≤ -q.1.im := neg_nonneg.mpr hq.2
  have hlam0 : 0 ≤ C.lam ‖q.2‖ := profile_nonneg C.profile _
  have hlo : -q.1.im ≤ regDepth C.lam (-q.1.im) q.2 := by
    calc -q.1.im = Real.sqrt ((-q.1.im)^2) := (Real.sqrt_sq hD).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (C.lam ‖q.2‖)])
  have hhi : regDepth C.lam (-q.1.im) q.2 ≤ -q.1.im+C.lam ‖q.2‖ := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith
  exact ⟨sub_nonneg.mpr hlo,by linarith [parent_profile_le C q hq]⟩

def cutGap {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (j : Bool) (q : ℂ × ℂ) : ℝ :=
  jCut C.η (q.1.re-jTau j)*(regDepth C.lam (-q.1.im) q.2-(-q.1.im))

theorem cutGap_le_edge {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hlo : 0 ≤ jSide j*(q.1.re-jTau j)) (hhi : jSide j*(q.1.re-jTau j) < T.coordinates.η) :
    cutGap T.coordinates j q ≤ (T.coordinates.η-jSide j*(q.1.re-jTau j))/16 := by
  let X := jSide j*(q.1.re-jTau j)
  have hX : |q.1.re-jTau j| = X := by
    cases j <;> simp only [X,jSide,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul] at hlo ⊢
    · exact abs_of_nonneg hlo
    · exact abs_of_nonpos (by linarith)
  have hx0 : 0 ≤ X := hlo
  have hxη : X < T.coordinates.η := hhi
  have hcut : jCut T.coordinates.η (q.1.re-jTau j) ≤ 4*(T.coordinates.η-X)/T.coordinates.η := by
    have he : jCut T.coordinates.η (q.1.re-jTau j) = jCut T.coordinates.η X := by
      simp only [jCut,hX,abs_of_nonneg hx0]
    rw [he]
    exact jCut_le_edge T.coordinates.η_pos hlo hhi.le
  have hnon : 0 ≤ 4*(T.coordinates.η-X)/T.coordinates.η :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hxη.le)) T.coordinates.η_pos.le
  have hgap := parent_regDepth_gap T.coordinates q hq
  have heps : T.coordinates.ε ≤ T.coordinates.η/16 := T.small.epsilon_bound
  have hh := mul_le_mul hcut (by linarith : regDepth T.coordinates.lam (-q.1.im) q.2-(-q.1.im) ≤ T.coordinates.η/64)
    hgap.1 hnon
  unfold cutGap
  calc jCut T.coordinates.η (q.1.re-jTau j)*(regDepth T.coordinates.lam (-q.1.im) q.2-(-q.1.im)) ≤
      (4*(T.coordinates.η-X)/T.coordinates.η)*(T.coordinates.η/64) := hh
    _ = (T.coordinates.η-X)/16 := by field_simp [T.coordinates.η_pos.ne']; ring

def positiveLocalPhase (j : Bool) (y : ℂ × ℂ) : ℝ :=
  if j then 2*(gap-(y.1.im-y.1.re)) else 2*(gap-(y.1.re-y.1.im))

theorem positive_phase_zero_weight {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (j : Bool) (q : ℂ × ℂ) (hn : sign k = false)
    (hw : jWeightR j C.lam q = 0) :
    jSide j*(positiveLocalPhase j (jPolarR2 (sign k) j C.lam C.η q)-jTau j) =
      jSide j*(q.1.re-jTau j)+2*cutGap C j q := by
  cases j <;>
    simp [positiveLocalPhase,jPolarR2,hw,jLocalR2,jLocalR,hn,collarBase,lineMap_real,
      collarRadius1,collarRadius2,jSide,jTau,leftParameter,rightParameter,cutGap,gap,normalRadius,portRadius] <;> ring

/-- In the zero-weight part the recovered positive local phase stays strictly on the cone side. -/
theorem positive_zero_weight_order {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hlo : 0 ≤ jSide j*(q.1.re-jTau j)) (hhi : jSide j*(q.1.re-jTau j) < T.coordinates.η)
    (hn : sign k = false) (hw : jWeightR j T.coordinates.lam q = 0) :
    jSide j*(positiveLocalPhase j (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q)-jTau j) < T.coordinates.η := by
  rw [positive_phase_zero_weight T.coordinates j q hn hw]
  have hh := cutGap_le_edge T j q hq hlo hhi
  linarith

end Poincare4D.ParentCollarLead.PCA2
