import RelativeConnectedFinger

/-! A one-sided, source-supported finger on one connected source. The whole
negative sheet is fixed, so it can contain a marked boundary arc of an
auxiliary disk. Three unchanged real coordinates keep every time immersed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.MarkedFinger
open Set Metric Topology KinkyPlumbing Filter
open scoped ContDiff Manifold

abbrev a : ℝ := RelativeConnectedFinger.a
def b : ℝ := 1/256
def maximum : ℝ := 21*a/8
abbrev Time := Icc (0 : ℝ) maximum

def positiveBump : ContDiffBump (1 : ℝ) where
  rIn := 1/32
  rOut := 1/16
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def weight (z : Plane) : ℝ := positiveBump z.re * RelativeConnectedFinger.cutoffY z.im

def map (c : ℝ) (z : Plane) : Ambient :=
  (((z.re^2 : ℝ) : Plane)+(z.im : Plane)*Complex.I,
    ((z.re*(z.re^2-1) : ℝ) : Plane)+
      ((z.re*(z.im^2+a)-c*weight z : ℝ) : Plane)*Complex.I)

@[simp] theorem map_fst_re (c : ℝ) (z : Plane) : (map c z).1.re = z.re^2 := by
  simp only [map,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero]
@[simp] theorem map_fst_im (c : ℝ) (z : Plane) : (map c z).1.im = z.im := by
  simp only [map,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero,zero_add]
@[simp] theorem map_snd_re (c : ℝ) (z : Plane) : (map c z).2.re = z.re*(z.re^2-1) := by
  simp only [map,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero]
@[simp] theorem map_snd_im (c : ℝ) (z : Plane) : (map c z).2.im = z.re*(z.im^2+a)-c*weight z := by
  simp only [map,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero,zero_add]

theorem weight_nonneg (z : Plane) : 0 ≤ weight z :=
  mul_nonneg positiveBump.nonneg RelativeConnectedFinger.cutoffY.nonneg

theorem weight_le_one (z : Plane) : weight z ≤ 1 := by
  exact (mul_le_mul_of_nonneg_right positiveBump.le_one RelativeConnectedFinger.cutoffY.nonneg).trans
    (by simpa using RelativeConnectedFinger.cutoffY.le_one (x := z.im))

theorem weight_of_re_one {z : Plane} (hz : z.re = 1) :
    weight z = RelativeConnectedFinger.cutoffY z.im := by
  have h : positiveBump 1 = 1 := positiveBump.one_of_mem_closedBall (by norm_num [positiveBump,Real.dist_eq])
  simp [weight,hz,h]

theorem weight_of_re_neg_one {z : Plane} (hz : z.re = -1) : weight z = 0 := by
  have h : positiveBump (-1) = 0 := positiveBump.zero_of_le_dist (by norm_num [positiveBump,Real.dist_eq])
  simp [weight,hz,h]

theorem weight_at_positive (y : ℝ) : weight (ConnectedFinger.positiveSource y) =
    RelativeConnectedFinger.cutoffY y := by
  simpa using weight_of_re_one (z := ConnectedFinger.positiveSource y) (by simp)
theorem weight_at_negative (y : ℝ) : weight (ConnectedFinger.negativeSource y) = 0 :=
  weight_of_re_neg_one (by simp)

theorem weight_plateau {z : Plane} (hx : |z.re-1| ≤ 1/32) (hy : |z.im| ≤ 1/64) :
    weight z = 1 := by
  have hp : positiveBump z.re = 1 := positiveBump.one_of_mem_closedBall (by
    simpa [mem_closedBall,Real.dist_eq,positiveBump] using hx)
  have hq : RelativeConnectedFinger.cutoffY z.im = 1 :=
    RelativeConnectedFinger.cutoffY.one_of_mem_closedBall (by
      simpa [RelativeConnectedFinger.cutoffY] using hy)
  simp [weight,hp,hq]

theorem map_initial (z : Plane) : map 0 z = ConnectedFinger.map (-a) z := by
  apply Prod.ext <;> apply Complex.ext <;>
    simp only [map_fst_re,map_fst_im,map_snd_re,map_snd_im,ConnectedFinger.map_fst_re,
      ConnectedFinger.map_fst_im,ConnectedFinger.map_snd_re,ConnectedFinger.map_snd_im,
      zero_mul,sub_zero,sub_neg_eq_add]

theorem positive_read (c y : ℝ) : map c (ConnectedFinger.positiveSource y) =
    ((⟨1,y⟩ : Plane),(⟨0,y^2+a-c*RelativeConnectedFinger.cutoffY y⟩ : Plane)) := by
  apply Prod.ext <;> apply Complex.ext <;> simp [weight_at_positive]
theorem negative_read (c y : ℝ) : map c (ConnectedFinger.negativeSource y) =
    ((⟨1,y⟩ : Plane),(⟨0,-(y^2+a)⟩ : Plane)) := by
  apply Prod.ext <;> apply Complex.ext <;> simp [weight_at_negative]

theorem contDiff_weight : ContDiff ℝ ∞ weight :=
  (positiveBump.contDiff.comp Complex.reCLM.contDiff).mul
    (RelativeConnectedFinger.cutoffY.contDiff.comp Complex.imCLM.contDiff)

theorem contDiff_joint : ContDiff ℝ ∞ (fun p : ℝ × Plane => map p.1 p.2) := by
  let hr : ContDiff ℝ ∞ (fun p : ℝ × Plane => p.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
  let hi : ContDiff ℝ ∞ (fun p : ℝ × Plane => p.2.im) := Complex.imCLM.contDiff.comp contDiff_snd
  exact ((Complex.ofRealCLM.contDiff.comp (hr.pow 2)).add
    ((Complex.ofRealCLM.contDiff.comp hi).mul contDiff_const)).prodMk
    ((Complex.ofRealCLM.contDiff.comp (hr.mul ((hr.pow 2).sub contDiff_const))).add
      ((Complex.ofRealCLM.contDiff.comp ((hr.mul ((hi.pow 2).add contDiff_const)).sub
        (contDiff_fst.mul (contDiff_weight.comp contDiff_snd)))).mul contDiff_const))

theorem contDiff_map (c : ℝ) : ContDiff ℝ ∞ (map c) :=
  contDiff_joint.comp (contDiff_const.prodMk contDiff_id)

theorem fixed_off_rectangle (c : ℝ) {z : Plane}
    (hz : 1/16 ≤ |z.re-1| ∨ 1/32 ≤ |z.im|) : map c z = map 0 z := by
  have hw : weight z = 0 := by
    rcases hz with hx|hy
    · rw [weight,positiveBump.zero_of_le_dist (by simpa [positiveBump,Real.dist_eq] using hx),zero_mul]
    · rw [weight,RelativeConnectedFinger.cutoffY.zero_of_le_dist
        (by simpa [RelativeConnectedFinger.cutoffY] using hy),mul_zero]
  apply Prod.ext <;> apply Complex.ext <;> simp [hw]

theorem fixed_of_norm_ge (c : ℝ) {z : Plane} (hz : 7/4 ≤ ‖z‖) : map c z = map 0 z := by
  apply fixed_off_rectangle c
  by_contra hn
  simp only [not_or,not_le] at hn
  have hx := abs_lt.mp hn.1
  have hy := abs_lt.mp hn.2
  have hb := Complex.norm_le_abs_re_add_abs_im z
  have hre : |z.re| ≤ 17/16 := abs_le.mpr ⟨by linarith,by linarith⟩
  linarith

/-- Complete fibers of the whole connected source, including the cutoff
transition. Only the positive branch moves. -/
theorem map_eq_iff (c : ℝ) (z v : Plane) : map c z = map c v ↔
    z = v ∨ (z.im = v.im ∧ 2*(z.im^2+a) = c*RelativeConnectedFinger.cutoffY z.im ∧
      ((z.re = 1 ∧ v.re = -1) ∨ (z.re = -1 ∧ v.re = 1))) := by
  constructor
  · intro h
    have hsq := congrArg (fun p : Ambient => p.1.re) h
    have hi := congrArg (fun p : Ambient => p.1.im) h
    have hc := congrArg (fun p : Ambient => p.2.re) h
    have hd := congrArg (fun p : Ambient => p.2.im) h
    simp only [map_fst_re,map_fst_im,map_snd_re,map_snd_im] at hsq hi hc hd
    by_cases he : z.re = v.re
    · exact Or.inl (Complex.ext he hi)
    have hn : z.re = -v.re := (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left he
    have hz : z.re ≠ 0 := by intro hz; apply he; linarith
    have hv : v.re = -z.re := by linarith
    have hzero : z.re*(z.re^2-1) = 0 := by
      rw [hv] at hc
      linear_combination (1/2 : ℝ)*hc
    have hsq1 : z.re^2 = 1 := by
      have hh := (mul_eq_zero.mp hzero).resolve_left hz
      linarith
    rcases sq_eq_one_iff.mp hsq1 with hz1|hz1
    · have hv1 : v.re = -1 := by linarith
      have hwz := weight_of_re_one hz1
      have hwv := weight_of_re_neg_one hv1
      rw [hz1,hv1,hwz,hwv,← hi] at hd
      refine Or.inr ⟨hi,by linarith,Or.inl ⟨hz1,hv1⟩⟩
    · have hv1 : v.re = 1 := by linarith
      have hwz := weight_of_re_neg_one hz1
      have hwv := weight_of_re_one hv1
      rw [hz1,hv1,hwz,hwv,← hi] at hd
      refine Or.inr ⟨hi,by linarith,Or.inr ⟨hz1,hv1⟩⟩
  · rintro (rfl|⟨hi,ht,hx|hx⟩)
    · rfl
    all_goals
      apply Prod.ext <;> apply Complex.ext
      all_goals simp only [map_fst_re,map_fst_im,map_snd_re,map_snd_im,hx.1,hx.2,← hi]
      all_goals try norm_num
    · rw [weight_of_re_one hx.1,weight_of_re_neg_one hx.2]
      linarith
    · rw [weight_of_re_neg_one hx.1,weight_of_re_one hx.2,←hi]
      linarith

/-- A real last-coordinate perturbation with its actual derivative. -/
def verticalDerivative (c : ℝ) (z : Plane) : Plane →L[ℝ] Ambient :=
  (0 : Plane →L[ℝ] Plane).prod
    ((NormalSectionLocalIndices.complexMul Complex.I).comp
      (Complex.ofRealCLM.comp (c • fderiv ℝ weight z)))
def derivative (c : ℝ) (z : Plane) : Plane →L[ℝ] Ambient :=
  ConnectedFinger.derivative (-a) z - verticalDerivative c z

theorem hasFDerivAt_map (c : ℝ) (z : Plane) : HasFDerivAt (map c) (derivative c z) z := by
  have hv := (hasFDerivAt_const (0 : Plane) z).prodMk
    ((Complex.ofRealCLM.hasFDerivAt.comp z
      ((contDiff_weight.differentiable (by simp) z).hasFDerivAt.const_mul c)).mul_const Complex.I)
  convert (ConnectedFinger.hasFDerivAt_map (-a) z).sub hv using 1
  · funext v
    apply Prod.ext <;> apply Complex.ext
    all_goals simp [map,ConnectedFinger.map,-Complex.ofReal_pow]
  · ext u <;> simp [derivative,verticalDerivative,NormalSectionLocalIndices.complexMul]
    all_goals ring

@[simp] theorem fderiv_map (c : ℝ) (z : Plane) : fderiv ℝ (map c) z = derivative c z :=
  (hasFDerivAt_map c z).fderiv

theorem injective_derivative (c : ℝ) (z : Plane) : Function.Injective (derivative c z) := by
  intro u v h
  have h1 := congrArg (fun p : Ambient => p.1.re) h
  have h2 := congrArg (fun p : Ambient => p.1.im) h
  have h3 := congrArg (fun p : Ambient => p.2.re) h
  change (((ConnectedFinger.derivative (-a) z) u).1-0).re =
    (((ConnectedFinger.derivative (-a) z) v).1-0).re at h1
  change (((ConnectedFinger.derivative (-a) z) u).1-0).im =
    (((ConnectedFinger.derivative (-a) z) v).1-0).im at h2
  simp only [sub_zero,ConnectedFinger.derivative_fst_re] at h1
  simp only [sub_zero,ConnectedFinger.derivative_fst_im] at h2
  change (((ConnectedFinger.derivative (-a) z) u).2-Complex.I*((c*(fderiv ℝ weight z) u : ℝ) : Plane)).re =
    (((ConnectedFinger.derivative (-a) z) v).2-Complex.I*((c*(fderiv ℝ weight z) v : ℝ) : Plane)).re at h3
  simp only [Complex.sub_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,
    zero_mul,mul_zero,sub_self,sub_zero,ConnectedFinger.derivative_snd_re] at h3
  apply Complex.ext _ h2
  by_cases hz : z.re = 0
  · simpa [hz] using h3
  · exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hz) h1

theorem isImmersionAt_map (c : ℝ) (z : Plane) :
    _root_.Manifold.IsImmersionAt 𝓘(ℝ,Plane) 𝓘(ℝ,Ambient) ∞ (map c) z := by
  apply DifferentialGeometry.Topology.Manifold.isImmersionAt_of_injective_mfderiv
    (by simp) (contDiff_map c).contMDiff z
  rw [mfderiv_eq_fderiv,fderiv_map]
  exact (NormedSpace.fromTangentSpace (map c z)).symm.injective.comp
    ((injective_derivative c z).comp (NormedSpace.fromTangentSpace z).injective)


/-- A solution of the fiber equation cannot hide in the cutoff transition. -/
theorem root_plateau (c : Time) {y : ℝ}
    (hy : 2*(y^2+a) = c.val*RelativeConnectedFinger.cutoffY y) : |y| ≤ 1/64 := by
  have hη0 := RelativeConnectedFinger.cutoffY.nonneg (x := y)
  have hη1 := RelativeConnectedFinger.cutoffY.le_one (x := y)
  have hc0 := c.2.1
  have hprod : c.val*RelativeConnectedFinger.cutoffY y ≤ c.val := by nlinarith
  have hc1 := c.2.2
  have hs : y^2 ≤ (1/64 : ℝ)^2 := by
    norm_num [maximum,a,RelativeConnectedFinger.a] at hc1
    norm_num [a,RelativeConnectedFinger.a] at hy
    nlinarith
  exact abs_le_of_sq_le_sq hs (by norm_num)

/-- At every permitted time all nontrivial whole-source fibers lie on the
actual two plateaux, hence satisfy the exact quadratic equation. -/
theorem time_fibers (c : Time) (z v : Plane) : map c z = map c v ↔
    z = v ∨ (z.im = v.im ∧ 2*(z.im^2+a) = c.val ∧
      ((z.re=1 ∧ v.re= -1) ∨ (z.re= -1 ∧ v.re=1))) := by
  rw [map_eq_iff]
  constructor
  · rintro (h|⟨hi,ht,hx⟩)
    · exact Or.inl h
    · have hp := root_plateau c ht
      have hη : RelativeConnectedFinger.cutoffY z.im = 1 :=
        RelativeConnectedFinger.cutoffY.one_of_mem_closedBall (by
          simpa [RelativeConnectedFinger.cutoffY] using hp)
      exact Or.inr ⟨hi,by simpa [hη] using ht,hx⟩
  · rintro (h|⟨hi,ht,hx⟩)
    · exact Or.inl h
    · have hs : z.im^2 ≤ (1/64 : ℝ)^2 := by
        have hc := c.2.2
        norm_num [maximum,a,RelativeConnectedFinger.a] at hc ht
        nlinarith
      have hη : RelativeConnectedFinger.cutoffY z.im = 1 :=
        RelativeConnectedFinger.cutoffY.one_of_mem_closedBall (by
          simpa [RelativeConnectedFinger.cutoffY] using abs_le_of_sq_le_sq hs (by norm_num))
      exact Or.inr ⟨hi,by simpa [hη] using ht,hx⟩

def finalTime : Time := ⟨maximum,by norm_num [maximum,a,RelativeConnectedFinger.a],le_rfl⟩
def root : ℝ := Real.sqrt (5*a/16)
theorem root_pos : 0 < root := Real.sqrt_pos.mpr (by norm_num [a,RelativeConnectedFinger.a])
theorem root_sq : root^2 = 5*a/16 := Real.sq_sqrt (by norm_num [a,RelativeConnectedFinger.a])
theorem root_lt : root < 1/64 := by
  have hh := root_sq
  have hp := root_pos
  norm_num [a,RelativeConnectedFinger.a] at hh
  nlinarith

/-- Exactly two additional double fibers, not an unspecified collection. -/
theorem final_fibers (z v : Plane) : map maximum z = map maximum v ↔
    z=v ∨ (z.im=v.im ∧ (z.im=root ∨ z.im= -root) ∧
      ((z.re=1 ∧ v.re= -1) ∨ (z.re= -1 ∧ v.re=1))) := by
  have h := time_fibers finalTime z v
  have heq : (2*(z.im^2+a)=maximum) ↔ (z.im=root ∨ z.im= -root) := by
    have hr := root_sq
    constructor
    · intro he
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      dsimp [maximum] at he
      linarith
    · rintro (h|h) <;> rw [h] <;> dsimp [maximum] <;> nlinarith
  simpa only [finalTime,heq] using h

theorem weight_eventually_one {y : ℝ} (hy : |y| < 1/64) :
    weight =ᶠ[𝓝 (ConnectedFinger.positiveSource y)] (fun _ => 1) := by
  have ho : IsOpen {z : Plane | |z.re-1|<1/32 ∧ |z.im|<1/64} :=
    (isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const)
  filter_upwards [ho.mem_nhds (by simpa using (And.intro (by norm_num : |(1:ℝ)-1|<1/32) hy))]
    with z hz
  exact weight_plateau hz.1.le hz.2.le

theorem weight_eventually_zero (y : ℝ) :
    weight =ᶠ[𝓝 (ConnectedFinger.negativeSource y)] (fun _ => 0) := by
  filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds
    (show (ConnectedFinger.negativeSource y).re < 0 by simp)] with z hz
  have hb : positiveBump z.re = 0 := positiveBump.zero_of_le_dist (by
    rw [Real.dist_eq,abs_of_neg (by linarith : z.re-1<0)]
    change 1/16 ≤ -(z.re-1)
    linarith)
  simp [weight,hb]

theorem derivative_at_positive (c y : ℝ) (hy : |y|<1/64) :
    fderiv ℝ (map c) (ConnectedFinger.positiveSource y) =
      ConnectedFinger.derivative (-a) (ConnectedFinger.positiveSource y) := by
  have hw : fderiv ℝ weight (ConnectedFinger.positiveSource y) = 0 := by
    rw [(weight_eventually_one hy).fderiv_eq]
    exact fderiv_const_apply _
  simp [derivative,verticalDerivative,hw]
  ext u <;> simp
theorem derivative_at_negative (c y : ℝ) :
    fderiv ℝ (map c) (ConnectedFinger.negativeSource y) =
      ConnectedFinger.derivative (-a) (ConnectedFinger.negativeSource y) := by
  have hw : fderiv ℝ weight (ConnectedFinger.negativeSource y) = 0 := by
    rw [(weight_eventually_zero y).fderiv_eq]
    exact fderiv_const_apply _
  simp [derivative,verticalDerivative,hw]
  ext u <;> simp

def crossingFrame (c y : ℝ) : Ambient →L[ℝ] Ambient :=
  (fderiv ℝ (map c) (ConnectedFinger.positiveSource y)).coprod
    (fderiv ℝ (map c) (ConnectedFinger.negativeSource y))

set_option maxHeartbeats 2000000 in
/-- The actual derivative sign of the two one-sided sheets. -/
theorem det_crossingFrame (c y : ℝ) (hy : |y|<1/64) :
    (crossingFrame c y).toLinearMap.det = -32*y := by
  let B := (Complex.basisOneI.prod Complex.basisOneI).reindex
    (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)
  have hm : LinearMap.toMatrix B B (crossingFrame c y).toLinearMap =
      (!![2,0,-2,0; 0,1,0,1; 2,0,2,0; y^2+a,2*y,y^2+a,-2*y] :
        Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [crossingFrame,derivative_at_positive c y hy,derivative_at_negative]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [LinearMap.toMatrix_apply,B,Module.Basis.repr_reindex_apply,
        Module.Basis.reindex_apply,finSumFinEquiv,Fin.addCases,
        ConnectedFinger.derivative,NormalSectionLocalIndices.complexMul,-Complex.ofReal_pow]
  rw [← LinearMap.det_toMatrix B,hm]
  norm_num [Matrix.det_succ_row_zero,Matrix.det_fin_three,Matrix.det_fin_two,
    Matrix.det_fin_one,Fin.sum_univ_succ,Fin.succAbove]
  ring

theorem opposite_final_determinants :
    (crossingFrame maximum root).toLinearMap.det < 0 ∧
      0 < (crossingFrame maximum (-root)).toLinearMap.det := by
  rw [det_crossingFrame maximum root (by simpa [abs_of_pos root_pos] using root_lt),
    det_crossingFrame maximum (-root) (by simpa [abs_of_pos root_pos] using root_lt)]
  constructor <;> nlinarith [root_pos]

end Poincare4D.CoreReembedding.MarkedFinger
