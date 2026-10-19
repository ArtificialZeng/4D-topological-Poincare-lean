import OriginalBoxCap

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped NNReal
namespace Poincare4D.EndRoundingSameCut
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

abbrev NegativeUnit (k : ℕ) := {u : EuclideanSpace ℝ (Fin k) // ‖u‖=1}
abbrev LowerCoordinates (n k : ℕ) :=
  NegativeUnit k × ((EuclideanSpace ℝ (Fin (n-k)) × ℝ≥0) × ℝ≥0)

variable {n k : ℕ} (hk : k≤n) (c ε : ℝ)

def lowerDepth (z : MorseModel n × ℝ) : ℝ :=
  ‖negPart hk z.1‖^2-2*ε-‖posPart hk z.1‖^2-2*z.2

theorem lowerDepth_nonneg {z : MorseModel n × ℝ} (hz : z∈lowerCone hk c ε) :
    0≤lowerDepth hk ε z := by
  have h:=hz.2
  rw [morseNormalForm_split] at h
  dsimp [lowerDepth]
  linarith

theorem lower_negative_pos (hε : 0<ε) {z : MorseModel n × ℝ}
    (hz : z∈lowerCone hk c ε) : 0<‖negPart hk z.1‖ := by
  have h:=hz.2
  have ht:=hz.1
  rw [morseNormalForm_split] at h
  nlinarith [sq_nonneg ‖posPart hk z.1‖,norm_nonneg (negPart hk z.1)]

/-- The original closed lower region has actual negative-normal collar
coordinates, including arbitrary physical nonnegative time and full depth. -/
def lowerToCoordinates (hε : 0<ε) (z : lowerCone hk c ε) : LowerCoordinates n k :=
  (⟨‖negPart hk z.1.1‖⁻¹ • negPart hk z.1.1,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr
      (lower_negative_pos hk c ε hε z.2)),inv_mul_cancel₀
        (lower_negative_pos hk c ε hε z.2).ne']⟩,
   ((posPart hk z.1.1,⟨z.1.2,z.2.1⟩),⟨lowerDepth hk ε z.1,lowerDepth_nonneg hk c ε z.2⟩))

def lowerFromFormula (q : LowerCoordinates n k) : MorseModel n × ℝ :=
  (recombine hk
    (Real.sqrt (2*ε+‖q.2.1.1‖^2+2*(q.2.1.2:ℝ)+(q.2.2:ℝ)) • q.1.1)
    q.2.1.1,(q.2.1.2:ℝ))

theorem lowerFrom_radius_pos (hε : 0<ε) (q : LowerCoordinates n k) :
    0<2*ε+‖q.2.1.1‖^2+2*(q.2.1.2:ℝ)+(q.2.2:ℝ) := by positivity

theorem lowerFrom_negative_sq (hε : 0<ε) (q : LowerCoordinates n k) :
    ‖negPart hk (lowerFromFormula hk ε q).1‖^2 =
      2*ε+‖q.2.1.1‖^2+2*(q.2.1.2:ℝ)+(q.2.2:ℝ) := by
  change ‖negPart hk (recombine hk _ _)‖^2=_
  rw [negPart_recombine,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt
      (lowerFrom_radius_pos ε hε q).le,q.1.2]
  ring

theorem lowerFrom_value (hε : 0<ε) (q : LowerCoordinates n k) :
    morseNormalForm hk c (lowerFromFormula hk ε q).1+(lowerFromFormula hk ε q).2 =
      c-ε-(q.2.2:ℝ)/2 := by
  rw [morseNormalForm_split,lowerFrom_negative_sq hk ε hε q]
  change c+(1/2:ℝ)*(‖posPart hk (recombine hk _ _)‖^2-_)+(q.2.1.2:ℝ)=_
  rw [posPart_recombine]
  ring

def lowerFromCoordinates (hε : 0<ε) (q : LowerCoordinates n k) : lowerCone hk c ε :=
  ⟨lowerFromFormula hk ε q,⟨q.2.1.2.property,by
    rw [lowerFrom_value hk c ε hε q]
    have hd:=q.2.2.property
    linarith⟩⟩

theorem lowerFrom_to (hε : 0<ε) (z : lowerCone hk c ε) :
    lowerFromCoordinates hk c ε hε (lowerToCoordinates hk c ε hε z)=z := by
  apply Subtype.ext
  apply Prod.ext
  · change recombine hk (Real.sqrt (2*ε+‖posPart hk z.1.1‖^2+2*z.1.2+
      lowerDepth hk ε z.1) • (‖negPart hk z.1.1‖⁻¹ • negPart hk z.1.1))
      (posPart hk z.1.1)=z.1.1
    have harg : 2*ε+‖posPart hk z.1.1‖^2+2*z.1.2+lowerDepth hk ε z.1=
        ‖negPart hk z.1.1‖^2 := by dsimp [lowerDepth]; ring
    rw [harg,Real.sqrt_sq (norm_nonneg _),smul_smul,
      mul_inv_cancel₀ (lower_negative_pos hk c ε hε z.2).ne',one_smul,recombine_decompose]
  · rfl

theorem lowerTo_from (hε : 0<ε) (q : LowerCoordinates n k) :
    lowerToCoordinates hk c ε hε (lowerFromCoordinates hk c ε hε q)=q := by
  let A:=Real.sqrt (2*ε+‖q.2.1.1‖^2+2*(q.2.1.2:ℝ)+(q.2.2:ℝ))
  have hA : 0<A := Real.sqrt_pos.mpr (lowerFrom_radius_pos ε hε q)
  have hn : ‖negPart hk (lowerFromFormula hk ε q).1‖=A := by
    change ‖negPart hk (recombine hk _ _)‖=A
    rw [negPart_recombine,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),q.1.2,mul_one]
  apply Prod.ext
  · apply Subtype.ext
    change ‖negPart hk (lowerFromFormula hk ε q).1‖⁻¹ •
      negPart hk (lowerFromFormula hk ε q).1=q.1.1
    rw [hn]
    simp only [lowerFromFormula,negPart_recombine]
    change A⁻¹ • (A • q.1.1)=q.1.1
    rw [smul_smul,inv_mul_cancel₀ hA.ne',one_smul]
  · apply Prod.ext
    · apply Prod.ext
      · exact posPart_recombine hk _ _
      · rfl
    · apply Subtype.ext
      change lowerDepth hk ε (lowerFromFormula hk ε q)=(q.2.2:ℝ)
      dsimp only [lowerDepth]
      rw [lowerFrom_negative_sq hk ε hε q]
      change 2*ε+‖q.2.1.1‖^2+2*(q.2.1.2:ℝ)+(q.2.2:ℝ)-2*ε-
        ‖posPart hk (recombine hk _ _)‖^2-2*(q.2.1.2:ℝ)=(q.2.2:ℝ)
      rw [posPart_recombine]
      ring

theorem continuous_lowerToCoordinates (hε : 0<ε) :
    Continuous (lowerToCoordinates hk c ε hε) := by
  have hn : Continuous (fun z : lowerCone hk c ε => negPart hk z.1.1) :=
    (continuous_negPart hk).comp (continuous_fst.comp continuous_subtype_val)
  have hv : Continuous (fun z : lowerCone hk c ε => posPart hk z.1.1) :=
    (continuous_posPart hk).comp (continuous_fst.comp continuous_subtype_val)
  have ht : Continuous (fun z : lowerCone hk c ε => z.1.2) :=
    continuous_snd.comp continuous_subtype_val
  have hunit : Continuous (fun z : lowerCone hk c ε =>
      (‖negPart hk z.1.1‖⁻¹ • negPart hk z.1.1)) :=
    (hn.norm.inv₀ (fun z => (lower_negative_pos hk c ε hε z.2).ne')).smul hn
  have hdepth : Continuous (fun z : lowerCone hk c ε => lowerDepth hk ε z.1) := by
    exact (((hn.norm.pow 2).sub continuous_const).sub (hv.norm.pow 2)).sub
      (continuous_const.mul ht)
  exact (hunit.subtype_mk _).prodMk
    ((hv.prodMk (ht.subtype_mk _)).prodMk (hdepth.subtype_mk _))

theorem continuous_lowerFromCoordinates (hε : 0<ε) :
    Continuous (lowerFromCoordinates hk c ε hε) := by
  have hvec : Continuous (fun q : LowerCoordinates n k => q.2.1.1) := by fun_prop
  have htime : Continuous (fun q : LowerCoordinates n k => (q.2.1.2:ℝ)) := by fun_prop
  have hdepth : Continuous (fun q : LowerCoordinates n k => (q.2.2:ℝ)) := by fun_prop
  have hunit : Continuous (fun q : LowerCoordinates n k => (q.1:EuclideanSpace ℝ (Fin k))) :=
    continuous_subtype_val.comp continuous_fst
  have hrad : Continuous (fun q : LowerCoordinates n k =>
      Real.sqrt (2*ε+‖q.2.1.1‖^2+2*(q.2.1.2:ℝ)+(q.2.2:ℝ))) := by
    exact Real.continuous_sqrt.comp
      (((continuous_const.add (hvec.norm.pow 2)).add (continuous_const.mul htime)).add hdepth)
  have hformula : Continuous (lowerFromFormula hk ε) :=
    (((continuous_recombine hk).comp ((hrad.smul hunit).prodMk hvec)).prodMk htime)
  exact hformula.subtype_mk _

/-- Explicit complete normal collar for the original lower sublevel. The
zero depth slice is the literal attaching level, and depth≥D is the original
`N+t≤c-ε-D/2` deep lower subset. -/
def lowerNormalCollar (hε : 0<ε) :
    (lowerCone hk c ε) ≃ₜ LowerCoordinates n k where
  toFun := lowerToCoordinates hk c ε hε
  invFun := lowerFromCoordinates hk c ε hε
  left_inv := lowerFrom_to hk c ε hε
  right_inv := lowerTo_from hk c ε hε
  continuous_toFun := continuous_lowerToCoordinates hk c ε hε
  continuous_invFun := continuous_lowerFromCoordinates hk c ε hε

end Poincare4D.EndRoundingSameCut
