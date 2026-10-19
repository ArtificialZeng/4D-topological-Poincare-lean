import LowerDepthExtension

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped NNReal
namespace Poincare4D.EndRoundingSameCut
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

abbrev NegativeDisk (k : ℕ) := {u : EuclideanSpace ℝ (Fin k) // ‖u‖≤1}
abbrev CapCoordinates (n k : ℕ) := NegativeDisk k × PositiveCoordinates (n-k)

variable {n k : ℕ} (hk : k≤n) (ε : ℝ)

def filledCap : Set (MorseModel n × ℝ) :=
  {z | 0≤z.2 ∧ ‖negPart hk z.1‖^2≤2*ε+‖posPart hk z.1‖^2+2*z.2}

def capRadius (w : PositiveCoordinates (n-k)) : ℝ :=
  Real.sqrt (2*ε+‖w.1‖^2+2*(w.2:ℝ))

theorem capRadius_pos (hε : 0<ε) (w : PositiveCoordinates (n-k)) :
    0<capRadius ε w := Real.sqrt_pos.mpr (by positivity)

def capFromFormula (q : CapCoordinates n k) : MorseModel n × ℝ :=
  (recombine hk (capRadius ε q.2 • q.1.1) q.2.1,(q.2.2:ℝ))

theorem capFrom_mem (hε : 0<ε) (q : CapCoordinates n k) :
    capFromFormula hk ε q∈filledCap hk ε := by
  refine ⟨q.2.2.property,?_⟩
  change ‖negPart hk (recombine hk _ _)‖^2≤_
  rw [negPart_recombine]
  change ‖capRadius ε q.2 • q.1.1‖^2≤
    2*ε+‖posPart hk (recombine hk _ _)‖^2+2*(q.2.2:ℝ)
  rw [posPart_recombine,norm_smul,Real.norm_eq_abs,
    abs_of_pos (capRadius_pos ε hε q.2),mul_pow]
  have hs : (capRadius ε q.2)^2=2*ε+‖q.2.1‖^2+2*(q.2.2:ℝ) :=
    Real.sq_sqrt (by positivity)
  rw [hs]
  have hnorm : ‖q.1.1‖^2≤1 := by nlinarith [q.1.2,norm_nonneg q.1.1]
  exact (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_eq (mul_one _)

def capFromCoordinates (hε : 0<ε) (q : CapCoordinates n k) : filledCap hk ε :=
  ⟨capFromFormula hk ε q,capFrom_mem hk ε hε q⟩

def capToCoordinates (hε : 0<ε) (z : filledCap hk ε) : CapCoordinates n k :=
  (⟨(capRadius ε (posPart hk z.1.1,⟨z.1.2,z.2.1⟩))⁻¹ • negPart hk z.1.1,by
    let w : PositiveCoordinates (n-k) := (posPart hk z.1.1,⟨z.1.2,z.2.1⟩)
    have hA := capRadius_pos ε hε w
    have hs : (capRadius ε w)^2=2*ε+‖posPart hk z.1.1‖^2+2*z.1.2 :=
      Real.sq_sqrt (by have ht:=z.2.1; positivity)
    have hn : ‖negPart hk z.1.1‖≤capRadius ε w := by
      nlinarith [z.2.2,norm_nonneg (negPart hk z.1.1)]
    change ‖(capRadius ε w)⁻¹ • negPart hk z.1.1‖≤1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hA)]
    exact (inv_mul_le_one₀ hA).mpr hn⟩,
    (posPart hk z.1.1,⟨z.1.2,z.2.1⟩))

theorem capFrom_to (hε : 0<ε) (z : filledCap hk ε) :
    capFromCoordinates hk ε hε (capToCoordinates hk ε hε z)=z := by
  apply Subtype.ext
  apply Prod.ext
  · change recombine hk (capRadius ε (posPart hk z.1.1,⟨z.1.2,z.2.1⟩) •
      ((capRadius ε (posPart hk z.1.1,⟨z.1.2,z.2.1⟩))⁻¹ • negPart hk z.1.1))
      (posPart hk z.1.1)=z.1.1
    rw [smul_smul,mul_inv_cancel₀ (capRadius_pos ε hε _).ne',one_smul,recombine_decompose]
  · rfl

theorem capTo_from (hε : 0<ε) (q : CapCoordinates n k) :
    capToCoordinates hk ε hε (capFromCoordinates hk ε hε q)=q := by
  apply Prod.ext
  · apply Subtype.ext
    change (capRadius ε (posPart hk (recombine hk _ _),_))⁻¹ •
      negPart hk (recombine hk _ _)=q.1.1
    rw [posPart_recombine,negPart_recombine]
    change (capRadius ε q.2)⁻¹ • (capRadius ε q.2 • q.1.1)=q.1.1
    rw [smul_smul,inv_mul_cancel₀ (capRadius_pos ε hε q.2).ne',one_smul]
  · apply Prod.ext
    · exact posPart_recombine hk _ _
    · rfl

theorem continuous_capRadius : Continuous (capRadius (n:=n) (k:=k) ε) := by
  exact Real.continuous_sqrt.comp
    ((continuous_const.add (continuous_fst.norm.pow 2)).add
      (continuous_const.mul (NNReal.continuous_coe.comp continuous_snd)))

theorem continuous_capFromCoordinates (hε : 0<ε) :
    Continuous (capFromCoordinates hk ε hε) := by
  have hr : Continuous (fun q : CapCoordinates n k => capRadius ε q.2) :=
    (continuous_capRadius ε).comp continuous_snd
  have hu : Continuous (fun q : CapCoordinates n k => q.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hv : Continuous (fun q : CapCoordinates n k => q.2.1) :=
    continuous_fst.comp continuous_snd
  have ht : Continuous (fun q : CapCoordinates n k => (q.2.2:ℝ)) :=
    NNReal.continuous_coe.comp (continuous_snd.comp continuous_snd)
  exact ((((continuous_recombine hk).comp ((hr.smul hu).prodMk hv)).prodMk ht)).subtype_mk _

theorem continuous_capToCoordinates (hε : 0<ε) :
    Continuous (capToCoordinates hk ε hε) := by
  have hn : Continuous (fun z : filledCap hk ε => negPart hk z.1.1) :=
    (continuous_negPart hk).comp (continuous_fst.comp continuous_subtype_val)
  have hv : Continuous (fun z : filledCap hk ε => posPart hk z.1.1) :=
    (continuous_posPart hk).comp (continuous_fst.comp continuous_subtype_val)
  have ht : Continuous (fun z : filledCap hk ε => z.1.2) :=
    continuous_snd.comp continuous_subtype_val
  have hw : Continuous (fun z : filledCap hk ε =>
      (posPart hk z.1.1,(⟨z.1.2,z.2.1⟩:ℝ≥0))) := hv.prodMk (ht.subtype_mk _)
  have hrad : Continuous (fun z : filledCap hk ε =>
      (capRadius ε (posPart hk z.1.1,(⟨z.1.2,z.2.1⟩:ℝ≥0)))⁻¹) :=
    ((continuous_capRadius ε).comp hw).inv₀ (fun z => (capRadius_pos ε hε _).ne')
  exact ((hrad.smul hn).subtype_mk _).prodMk hw

/-- Full positive-cone coordinates of the filled handle. No point or end
coordinate is removed, including in the zero-index case. -/
def filledCapHomeomorph (hε : 0<ε) : (filledCap hk ε) ≃ₜ CapCoordinates n k where
  toFun := capToCoordinates hk ε hε
  invFun := capFromCoordinates hk ε hε
  left_inv := capFrom_to hk ε hε
  right_inv := capTo_from hk ε hε
  continuous_toFun := continuous_capToCoordinates hk ε hε
  continuous_invFun := continuous_capFromCoordinates hk ε hε

end Poincare4D.EndRoundingSameCut
