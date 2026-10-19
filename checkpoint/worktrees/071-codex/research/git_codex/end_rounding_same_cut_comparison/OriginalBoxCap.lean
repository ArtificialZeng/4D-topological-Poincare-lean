import EndConeSlab

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.EndRoundingSameCut
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open CommonEndCutProducer ProperMorseHandleAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment

variable {n k : ℕ} (hk : k ≤ n)

/-- Rectangular half-cap in the unchanged physical coordinates. -/
def rectangularCap (ε R h : ℝ) : Set (MorseModel n × ℝ) :=
  {z | 0≤z.2 ∧ z.2≤h ∧ ‖posPart hk z.1‖≤R ∧
    ‖negPart hk z.1‖^2≤2*ε+‖posPart hk z.1‖^2+2*z.2}

/-- Explicit model expression for the original common-cut half-handle. -/
def boxCapMap (ε R h : ℝ) (q : Cell k (n-k)) : MorseModel n × ℝ :=
  (recombine hk
    (Real.sqrt (2*ε+‖R • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2+2*h*(q.2:ℝ)) •
      (q.1.1:EuclideanSpace ℝ (Fin k)))
    (R • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))),h*(q.2:ℝ))

theorem boxCapMap_neg (ε R h : ℝ) (q : Cell k (n-k)) :
    negPart hk (boxCapMap hk ε R h q).1 =
      Real.sqrt (2*ε+‖R • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2+2*h*(q.2:ℝ)) •
        (q.1.1:EuclideanSpace ℝ (Fin k)) := by
  exact negPart_recombine hk _ _

theorem boxCapMap_pos (ε R h : ℝ) (q : Cell k (n-k)) :
    posPart hk (boxCapMap hk ε R h q).1 =
      R • (q.1.2:EuclideanSpace ℝ (Fin (n-k))) := by
  exact posPart_recombine hk _ _

theorem boxCapMap_mem (ε R h : ℝ) (hε : 0≤ε) (hR : 0≤R) (hh : 0≤h)
    (q : Cell k (n-k)) : boxCapMap hk ε R h q∈rectangularCap hk ε R h := by
  have ht:=q.2.property
  have hqt : 0≤(q.2:ℝ):=q.2.property.1
  have hu:=q.1.1.property
  have hv:=q.1.2.property
  have hnorm : ‖R • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖≤R := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hR]
    exact mul_le_of_le_one_right hR hv
  refine ⟨mul_nonneg hh ht.1,mul_le_of_le_one_right hh ht.2,?_,?_⟩
  · simpa only [boxCapMap_pos] using hnorm
  · rw [boxCapMap_neg,boxCapMap_pos,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (by positivity)]
    change (2*ε+‖R • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2+2*h*(q.2:ℝ))*
      ‖(q.1.1:EuclideanSpace ℝ (Fin k))‖^2 ≤
      2*ε+‖R • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2+2*(h*(q.2:ℝ))
    have hu2 : ‖(q.1.1:EuclideanSpace ℝ (Fin k))‖^2≤1 :=
      by nlinarith [norm_nonneg (q.1.1:EuclideanSpace ℝ (Fin k))]
    nlinarith [mul_le_mul_of_nonneg_left hu2
      (show 0≤2*ε+‖R • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2+2*h*(q.2:ℝ) by positivity)]

/-- Every point of the full rectangular cap is produced by the original
standard disks and interval; the negative inverse uses ε>0, not a puncture. -/
theorem range_boxCapMap (ε R h : ℝ) (hε : 0<ε) (hR : 0<R) (hh : 0<h) :
    range (boxCapMap hk ε R h) = rectangularCap hk ε R h := by
  apply subset_antisymm
  · rintro z ⟨q,rfl⟩
    exact boxCapMap_mem hk ε R h hε.le hR.le hh.le q
  · intro z hz
    let A := Real.sqrt (2*ε+‖posPart hk z.1‖^2+2*z.2)
    have hA : 0<A := Real.sqrt_pos.mpr (by
      have ht:=hz.1; positivity)
    have hAsq : A^2=2*ε+‖posPart hk z.1‖^2+2*z.2 :=
      Real.sq_sqrt (by have ht:=hz.1; positivity)
    have hneg : ‖negPart hk z.1‖≤A := by
      have h:=hz.2.2.2
      have hn:=norm_nonneg (negPart hk z.1)
      nlinarith only [h,hAsq,hA,hn]
    let qu : {u : EuclideanSpace ℝ (Fin k) // ‖u‖≤1} := ⟨A⁻¹ • negPart hk z.1,by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hA)]
      exact (inv_mul_le_one₀ hA).mpr hneg⟩
    let qv : {v : EuclideanSpace ℝ (Fin (n-k)) // ‖v‖≤1} := ⟨R⁻¹ • posPart hk z.1,by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
      exact (inv_mul_le_one₀ hR).mpr hz.2.2.1⟩
    let qt : unitInterval := ⟨z.2/h,div_nonneg hz.1 hh.le,(div_le_one hh).mpr hz.2.1⟩
    have hv : R • (qv:EuclideanSpace ℝ (Fin (n-k)))=posPart hk z.1 := by
      change R • (R⁻¹ • posPart hk z.1)=_
      rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
    have ht : h*(qt:ℝ)=z.2 := by
      change h*(z.2/h)=z.2
      field_simp
    refine ⟨((qu,qv),qt),?_⟩
    apply Prod.ext
    · change recombine hk (Real.sqrt (2*ε+‖R • (qv:EuclideanSpace ℝ (Fin (n-k)))‖^2+
        2*h*(qt:ℝ)) • (qu:EuclideanSpace ℝ (Fin k)))
        (R • (qv:EuclideanSpace ℝ (Fin (n-k))))=z.1
      have harg : 2*ε+‖R • (qv:EuclideanSpace ℝ (Fin (n-k)))‖^2+2*h*(qt:ℝ)=
          2*ε+‖posPart hk z.1‖^2+2*z.2 := by rw [hv]; nlinarith only [ht]
      rw [harg,hv]
      change recombine hk (A • (A⁻¹ • negPart hk z.1)) (posPart hk z.1)=z.1
      rw [smul_smul,mul_inv_cancel₀ hA.ne',one_smul,recombine_decompose]
    · exact ht

/-- The old chart's *actual* common-cut reparameterization is the rectangular
physical cap formula, with its original radius and physical extent retained. -/
theorem original_parameters_boxCap (d : CutData) (q : Cell k (n-k)) :
    (modelHandleMap hk d.E d.R (parameters d q).1,
      d.e*((parameters d q).2:ℝ)/2) =
    boxCapMap hk d.δ (d.R*d.s) (d.e*d.s/2) q := by
  have hD : 0<2*d.E+d.R^2*‖d.s • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2 := by
    have h:=d.E_pos; positivity
  have hN : 0<2*d.δ+d.R^2*‖d.s • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2+
      d.e*d.s*(q.2:ℝ) := by
    have hδ:=d.δ_pos; have he:=d.e_pos; have hs:=d.s_pos; have ht:=q.2.property.1
    positivity
  have hnorm : ‖(d.R*d.s) • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2 =
      d.R^2*‖d.s • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2 := by
    rw [mul_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have hmul : Real.sqrt (2*d.E+d.R^2*‖d.s • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2)*
      factor d q =
      Real.sqrt (2*d.δ+‖(d.R*d.s) • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2+
        2*(d.e*d.s/2)*(q.2:ℝ)) := by
    have hsquare : (Real.sqrt (2*d.E+d.R^2*‖d.s •
        (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2)*factor d q)^2 =
        2*d.δ+d.R^2*‖d.s • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2+
          d.e*d.s*(q.2:ℝ) := by
      rw [mul_pow,Real.sq_sqrt hD.le]
      dsimp [factor]
      rw [Real.sq_sqrt (div_nonneg hN.le hD.le)]
      field_simp
    rw [hnorm]
    have htime : 2*(d.e*d.s/2)*(q.2:ℝ)=d.e*d.s*(q.2:ℝ) := by ring
    rw [htime]
    have hsqright := Real.sq_sqrt hN.le
    have hleft := mul_nonneg (Real.sqrt_nonneg (2*d.E+d.R^2*‖d.s •
      (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2)) (factor_bounds d q).1.le
    nlinarith only [hsquare,hsqright,hleft,Real.sqrt_nonneg
      (2*d.δ+d.R^2*‖d.s • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2+
        d.e*d.s*(q.2:ℝ))]

  apply Prod.ext
  · change recombine hk _ _ = recombine hk _ _
    congr 1
    · change Real.sqrt (2*d.E+d.R^2*‖d.s •
        (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2) •
          (factor d q • (q.1.1:EuclideanSpace ℝ (Fin k))) = _
      rw [smul_smul,hmul]
    · change d.R • (d.s • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))) = _
      rw [smul_smul]
  · change d.e*(d.s*(q.2:ℝ))/2=(d.e*d.s/2)*(q.2:ℝ)
    ring

/-- Full range characterization of the actual old common-cut parameters.
In particular, the rectangular cap is not being replaced by a half-ball. -/
theorem range_original_parameters (d : CutData) (hR : 0<d.R) :
    range (fun q : Cell k (n-k) =>
      (modelHandleMap hk d.E d.R (parameters d q).1,d.e*((parameters d q).2:ℝ)/2)) =
      rectangularCap hk d.δ (d.R*d.s) (d.e*d.s/2) := by
  have heq : (fun q : Cell k (n-k) =>
      (modelHandleMap hk d.E d.R (parameters d q).1,d.e*((parameters d q).2:ℝ)/2)) =
      boxCapMap hk d.δ (d.R*d.s) (d.e*d.s/2) :=
    funext (original_parameters_boxCap hk d)
  rw [heq]
  exact range_boxCapMap hk d.δ (d.R*d.s) (d.e*d.s/2) d.δ_pos
    (mul_pos hR d.s_pos) (by have he:=d.e_pos; have hs:=d.s_pos; positivity)

theorem original_chart_parameters_boxCap
    {c : ℝ} {H X : Type*} [TopologicalSpace H] [TopologicalSpace X]
    [ChartedSpace H X] {I : ModelWithCorners ℝ (MorseModel n) H} {f : X→ℝ}
    (D : MorseChart n k hk c I f) (e : unitInterval) (d : CutData)
    (hE : d.E=handleHeight D) (hR : d.R=handleRadius D) (he : d.e=(e:ℝ))
    (q : Cell k (n-k)) :
    (closedHandle D (parameters d q).1,(e:ℝ)*((parameters d q).2:ℝ)/2) =
      (D.χ (boxCapMap hk d.δ (d.R*d.s) (d.e*d.s/2) q).1,
        (boxCapMap hk d.δ (d.R*d.s) (d.e*d.s/2) q).2) := by
  have h:=congrArg (fun z : MorseModel n × ℝ => (D.χ z.1,z.2))
    (original_parameters_boxCap hk d q)
  simpa only [hE,hR,he,closedHandle] using h

end Poincare4D.EndRoundingSameCut
