import HoleCDisjoint

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealDesign
open Set Metric
open Poincare4D.BingShrinking.Whitehead (Ambient solidTorus)

private theorem dist_lt_three {X : Type} [PseudoMetricSpace X] {x y z w : X} {tol : ℝ}
    (h1 : dist x y < tol/3) (h2 : dist y z < tol/3) (h3 : dist z w < tol/3) : dist x w < tol := by
  have := dist_triangle x y w
  have := dist_triangle y z w
  linarith

namespace HoleCData
variable {P : List Bool → Set (List Step)} {θ : List Bool → List Step → ℝ × ℝ → ℝ}
  {e : List Bool} {p : List Step} {lam₁ tol : ℝ}
  {Xc Xm : Type} [MetricSpace Xc] [MetricSpace Xm] {qc : ↥coreK → Xc} {qm : ↥coreK → Xm}
  {B : HoleCBase P θ e p lam₁ qc qm} (D : HoleCData B tol)

theorem ratio_lip (i : D.Idx) (q q' : Ambient) :
    |D.ratio i q-D.ratio i q'| ≤ 2*|q.2.1-q'.2.1| := D.window_lip (D.side i) _ _

theorem vertical (hP : IsPathDesign P) (hp : p ∈ P e) (i : D.Idx)
    {q q' : Ambient} (hq : q ∈ solidTorus 1) (hq' : q' ∈ solidTorus 1)
    (ha : q.1=q'.1) (hw : q.2.2=q'.2.2) (ht : |q.2.1-q'.2.1| ≤ 2*D.s) :
    dist (D.chart i q) (D.chart i q') < tol := by
  have hv := D.ratio_valid i hq
  have hv' := D.ratio_valid i hq'
  have hX := D.facePoint_mem hP hp i hq
  have heq : D.facePoint i q = D.facePoint i q' := by simp only [facePoint,chartFace,ha,hw]
  have hdiff : |D.ratio i q-D.ratio i q'| < D.ηc := by
    have := D.ratio_lip i q q'
    have := D.numerical.1
    linarith
  rw [D.chart_apply,D.chart_apply,← heq]
  exact (D.modc _ ⟨hv.1.le,hv.2.1⟩ _ ⟨hv'.1.le,hv'.2.1⟩ _ hX.1 hX.2 hdiff).trans
    (by have := D.tol_pos; linarith)

theorem ratio_top (i : D.Idx) {q : Ambient} (hq : q ∈ solidTorus 1) : D.ratio i q ≤ lam₁+D.gamma := by
  have hh := (D.ratio_mem i hq).2
  have hd := D.delta_pos
  have hg := D.gamma_pos
  have hl := B.one_lt
  cases hi : D.side i <;> simp only [hi,n3,Bool.false_eq_true,↓reduceIte] at hh <;> linarith

theorem slab (hP : IsPathDesign P) (hp : p ∈ P e) (i : D.Idx)
    {q q' : Ambient} (hq : q ∈ solidTorus 1) (hq' : q' ∈ solidTorus 1)
    (ht : |q.2.1-q'.2.1| ≤ D.s) : dist (B.a (D.chart i q)) (B.a (D.chart i q')) < tol := by
  let u := D.ratio i q
  let v := D.ratio i q'
  let μ := min u lam₁
  have hu := D.ratio_valid i hq
  have hv := D.ratio_valid i hq'
  have hX := D.facePoint_mem hP hp i hq
  have hY := D.facePoint_mem hP hp i hq'
  have hμ : μ ∈ Icc 0 lam₁ := ⟨le_min hu.1.le (by have := B.one_lt; linarith),min_le_right _ _⟩
  have hμL : μ ∈ Icc 0 B.L := ⟨hμ.1,hμ.2.trans B.lam_lt.le⟩
  have huμ : |u-μ| ≤ D.gamma := by
    dsimp [μ]
    rw [abs_of_nonneg (sub_nonneg.2 (min_le_left _ _))]
    have hh := D.ratio_top i hq
    rcases le_total u lam₁ with h | h
    · rw [min_eq_left h]; have := D.gamma_pos; linarith
    · rw [min_eq_right h]; linarith
  have huv : |u-v| ≤ 2*D.s := (D.ratio_lip i q q').trans (by linarith)
  have hμv : |μ-v| < D.ηm := by
    have hh := abs_sub_le μ u v
    rw [abs_sub_comm μ u] at hh
    have := D.numerical.2.1
    linarith
  have huμ' : |u-μ| < D.ηm := by have := D.s_pos; have := D.numerical.2.1; linarith
  rw [D.chart_apply,D.chart_apply,B.aq_param,B.aq_param]
  apply dist_lt_three
    (y := holeCParam qm e p μ (D.facePoint i q)) (z := holeCParam qm e p μ (D.facePoint i q'))
  · exact D.modm u ⟨hu.1.le,hu.2.1⟩ μ hμL _ hX.1 hX.2 huμ'
  · exact D.smallm (D.face i) (D.tube i) i.2.1 _ (D.facePoint_tube i hq) _ (D.facePoint_tube i hq') μ hμ
  · exact D.modm μ hμL v ⟨hv.1.le,hv.2.1⟩ _ hY.1 hY.2 hμv

theorem apex (hne : ∀ e, ([] : List Step) ∉ P e)
    {ρ ε κ : List Bool → ℝ} {W : List Bool → List Step → ℝ}
    (hF : IsDiskFamily P ρ ε κ W θ) (hp : p ∈ P e) (hqc : IsHoleCQuotient P θ e p qc)
    {u v : ℝ} (hu : u ∈ Icc 0 B.L) (hv : v ∈ Icc 0 B.L) (hul : u ≤ 2*D.lo) (hvl : v ≤ 2*D.lo)
    {X Y : Ambient} (hX : X ∈ faceModel e) (hY : Y ∈ faceModel e)
    (hXr : ‖X.2.2‖ ≤ B.r₀) (hYr : ‖Y.2.2‖ ≤ B.r₀) :
    dist (holeCParam qc e p u X) (holeCParam qc e p v Y) < tol := by
  have hL : 0 ≤ B.L := by have := B.one_lt; have := B.lam_lt; linarith
  have hzero : holeCParam qc e p 0 X = holeCParam qc e p 0 Y := by
    unfold holeCParam
    rw [coreProj_of_mem (B.param_core ⟨le_rfl,hL⟩ hX hXr),coreProj_of_mem (B.param_core ⟨le_rfl,hL⟩ hY hYr)]
    exact (hqc.2.2 _ _).2 (Or.inr (Or.inl ⟨holeRay_zero_mem_disk hne hF hp X,holeRay_zero_mem_disk hne hF hp Y⟩))
  have hx := D.modc u hu 0 ⟨le_rfl,hL⟩ X hX hXr
    (by rw [sub_zero,abs_of_nonneg hu.1]; exact hul.trans_lt D.numerical.2.2.2.2.1)
  have hy := D.modc 0 ⟨le_rfl,hL⟩ v hv Y hY hYr
    (by rw [zero_sub,abs_neg,abs_of_nonneg hv.1]; exact hvl.trans_lt D.numerical.2.2.2.2.1)
  rw [hzero] at hx
  have hh := dist_triangle (holeCParam qc e p u X) (holeCParam qc e p 0 Y) (holeCParam qc e p v Y)
  have := D.tol_pos
  linarith

theorem face_near {u v : ℝ} (hu : u ∈ Icc 0 B.L) (hv : v ∈ Icc 0 B.L)
    (hu1 : |u-1| ≤ 2*D.delta) (hv1 : |v-1| ≤ 2*D.delta)
    {d : Bool} {r : List Step} (hr : r ∈ holeCModelIdx P e p d D.K)
    {x y : Real.Angle × ℂ} (hx : x ∈ tube3 r) (hy : y ∈ tube3 r)
    (hX : ((x.1,holeCFaceLevel e d,x.2) : Ambient) ∈ faceModel e)
    (hY : ((y.1,holeCFaceLevel e d,y.2) : Ambient) ∈ faceModel e)
    (hXr : ‖x.2‖ ≤ B.r₀) (hYr : ‖y.2‖ ≤ B.r₀) :
    dist (holeCParam qc e p u (x.1,holeCFaceLevel e d,x.2))
      (holeCParam qc e p v (y.1,holeCFaceLevel e d,y.2)) < tol := by
  have h1 : (1 : ℝ) ∈ Icc 0 B.L := ⟨by norm_num, B.one_lt.le.trans B.lam_lt.le⟩
  apply dist_lt_three (y := holeCParam qc e p 1 (x.1,holeCFaceLevel e d,x.2))
    (z := holeCParam qc e p 1 (y.1,holeCFaceLevel e d,y.2))
  · exact D.modc u hu 1 h1 _ hX hXr (hu1.trans_lt D.numerical.2.2.2.2.2.1)
  · exact D.smallc d r hr x hx y hy
  · exact D.modc 1 h1 v hv _ hY hYr (by rw [abs_sub_comm]; exact hv1.trans_lt D.numerical.2.2.2.2.2.1)
end HoleCData
end Poincare4D.IdealDesign
