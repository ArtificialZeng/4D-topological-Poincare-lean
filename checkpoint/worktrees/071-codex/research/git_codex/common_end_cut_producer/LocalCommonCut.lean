import CommonCutParameters

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.CommonEndCutProducer
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseSlabCrossing

variable {n k : ℕ} {hk : k≤n} {c : ℝ}
  {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel n) H} {f : X→ℝ}

theorem handleHeight_pos (D : MorseChart n k hk c I f) : 0 < handleHeight D := by
  have hR := lt_min D.radius_pos D.smoothRadius_pos
  dsimp [handleHeight]
  positivity

theorem exists_cutData (D : MorseChart n k hk c I f) (e : unitInterval)
    (he : 0 < (e:ℝ)) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hδE : δ < handleHeight D/2) :
    ∃ d : CutData, d.E=handleHeight D ∧ d.R=handleRadius D ∧ d.e=(e:ℝ) ∧ d.δ=δ ∧
      d.R^2*d.s^2+d.e*d.s < ε := by
  let E := handleHeight D
  let R := handleRadius D
  let A := R^2+(e:ℝ)+1
  have hE : 0 < E := handleHeight_pos D
  have hA : 0 < A := by dsimp [A]; positivity
  let s := min (1/2:ℝ) (min (E/((e:ℝ)+1)) (ε/A))
  have hs : 0 < s := lt_min (by norm_num) (lt_min
    (div_pos hE (by positivity)) (div_pos hε hA))
  have hs1 : s ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hsE : s ≤ E/((e:ℝ)+1) := (min_le_right _ _).trans (min_le_left _ _)
  have hsA : s ≤ ε/A := (min_le_right _ _).trans (min_le_right _ _)
  have hEs : (e:ℝ)*s ≤ E := by
    have h := (le_div_iff₀ (by positivity : 0 < (e:ℝ)+1)).mp hsE
    nlinarith
  refine ⟨⟨E,R,e,δ,s,hE,hδ,hδE,hs,hs1,he,hEs⟩,rfl,rfl,rfl,rfl,?_⟩
  change R^2*s^2+(e:ℝ)*s < ε
  have h := (le_div_iff₀ hA).mp hsA
  have hss : s^2 ≤ s := by nlinarith
  have hRs := mul_le_mul_of_nonneg_left hss (sq_nonneg R)
  dsimp [A] at h
  nlinarith

/-- Evaluation in the original chart and original inward-time coordinate. -/
theorem parameters_value (D : MorseChart n k hk c I f) (e : unitInterval)
    (d : CutData) (hE : d.E=handleHeight D) (hR : d.R=handleRadius D)
    (he : d.e=(e:ℝ)) (q : Cell k (n-k)) :
    f (closedHandle D (parameters d q).1)+(e:ℝ)*((parameters d q).2:ℝ)/2 =
      c-d.δ+(d.δ+(d.R^2*‖d.s • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2+
        d.e*d.s*(q.2:ℝ))/2)*(1-‖(q.1.1:EuclideanSpace ℝ (Fin k))‖^2) := by
  have hD : 0 < 2*d.E+d.R^2*‖d.s • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2 := by
    have h:=d.E_pos; positivity
  have hN : 0 ≤ 2*d.δ+d.R^2*‖d.s • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2+
      d.e*d.s*(q.2:ℝ) := by
    have hδ:=d.δ_pos; have he:=d.e_pos; have hs:=d.s_pos; have ht:=q.2.property.1
    positivity
  have hsq : factor d q^2 =
      (2*d.δ+d.R^2*‖d.s • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2+
        d.e*d.s*(q.2:ℝ))/(2*d.E+d.R^2*‖d.s • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2) :=
    Real.sq_sqrt (div_nonneg hN hD.le)
  have hcancel :
      (2*d.E+d.R^2*‖d.s • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2)*factor d q^2 =
        2*d.δ+d.R^2*‖d.s • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2+
          d.e*d.s*(q.2:ℝ) := by rw [hsq]; field_simp
  rw [closedHandle_value D (parameters d q).1]
  change c+(1/2)*(-((2*handleHeight D+handleRadius D^2*
      ‖d.s • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2)*
      ‖factor d q • (q.1.1:EuclideanSpace ℝ (Fin k))‖^2)+
      handleRadius D^2*‖d.s • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2)+
      (e:ℝ)*(d.s*(q.2:ℝ))/2 = _
  rw [←hE, ←hR, ←he]
  have hu : ‖factor d q • (q.1.1:EuclideanSpace ℝ (Fin k))‖ =
      factor d q * ‖(q.1.1:EuclideanSpace ℝ (Fin k))‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (factor_bounds d q).1]
  rw [hu, mul_pow]
  nlinarith only [congrArg (fun x : ℝ =>
    x*‖(q.1.1:EuclideanSpace ℝ (Fin k))‖^2) hcancel]

theorem parameters_lower_iff (D : MorseChart n k hk c I f) (e : unitInterval)
    (d : CutData) (hE : d.E=handleHeight D) (hR : d.R=handleRadius D)
    (he : d.e=(e:ℝ)) (q : Cell k (n-k)) :
    f (closedHandle D (parameters d q).1)+(e:ℝ)*((parameters d q).2:ℝ)/2 ≤ c-d.δ ↔
      ‖(q.1.1:EuclideanSpace ℝ (Fin k))‖=1 := by
  rw [parameters_value D e d hE hR he q]
  have hN : 0 < d.δ+(d.R^2*‖d.s • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2+
      d.e*d.s*(q.2:ℝ))/2 := by
    have hδ:=d.δ_pos; have he:=d.e_pos; have hs:=d.s_pos; have ht:=q.2.property.1
    positivity
  have hu:=q.1.1.property
  have hu0:=norm_nonneg (q.1.1:EuclideanSpace ℝ (Fin k))
  constructor
  · intro h
    have hz : 1-‖(q.1.1:EuclideanSpace ℝ (Fin k))‖^2≤0 :=
      nonpos_of_mul_nonpos_right (by linarith) hN
    nlinarith
  · intro h
    rw [h]
    simp

theorem parameters_band (D : MorseChart n k hk c I f) (e : unitInterval)
    (d : CutData) (hE : d.E=handleHeight D) (hR : d.R=handleRadius D)
    (he : d.e=(e:ℝ)) (ε : ℝ) (hδ : d.δ < ε)
    (hs : d.R^2*d.s^2+d.e*d.s < ε) (q : Cell k (n-k)) :
    f (closedHandle D (parameters d q).1)+(e:ℝ)*((parameters d q).2:ℝ)/2 ∈
      Ioo (c-ε) (c+ε) := by
  rw [parameters_value D e d hE hR he q]
  have hnorm : 0 ≤ 1-‖(q.1.1:EuclideanSpace ℝ (Fin k))‖^2 := by
    have h:=q.1.1.property; have h0:=norm_nonneg (q.1.1:EuclideanSpace ℝ (Fin k))
    nlinarith
  have hN : 0 < d.δ+(d.R^2*‖d.s • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2+
      d.e*d.s*(q.2:ℝ))/2 := by
    have hδ:=d.δ_pos; have he:=d.e_pos; have hs:=d.s_pos; have ht:=q.2.property.1
    positivity
  have hsq : ‖d.s • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2 ≤ d.s^2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos d.s_pos, mul_pow]
    have h:=q.1.2.property; have h0:=norm_nonneg (q.1.2:EuclideanSpace ℝ (Fin (n-k)))
    exact mul_le_of_le_one_right (sq_nonneg d.s) (by nlinarith)
  have ht : d.e*d.s*(q.2:ℝ) ≤ d.e*d.s :=
    mul_le_of_le_one_right (mul_pos d.e_pos d.s_pos).le q.2.property.2
  have hRnorm := mul_le_mul_of_nonneg_left hsq (sq_nonneg d.R)
  have hupper := mul_le_of_le_one_right hN.le
    (by nlinarith [sq_nonneg ‖(q.1.1:EuclideanSpace ℝ (Fin k))‖] :
      1-‖(q.1.1:EuclideanSpace ℝ (Fin k))‖^2 ≤ 1)
  have hlower := mul_nonneg hN.le hnorm
  have hδpos:=d.δ_pos
  constructor <;> nlinarith

def origin (k l : ℕ) : Cell k l :=
  ((⟨0, by simp⟩, ⟨0, by simp⟩), 0)

theorem parameters_origin (d : CutData) :
    parameters d (origin k (n-k)) = origin k (n-k) := by
  apply Prod.ext
  · apply Prod.ext <;> apply Subtype.ext <;> simp [parameters, origin]
  · apply Subtype.ext
    simp [parameters, origin]

theorem closedHandle_origin (D : MorseChart n k hk c I f) :
    closedHandle D (origin k (n-k)).1 = D.p := by
  have hz : modelHandleMap hk (handleHeight D) (handleRadius D) (origin k (n-k)).1 = 0 := by
    ext i
    simp [modelHandleMap, origin, recombine]
  exact (congrArg D.χ hz).trans D.map_zero

#print axioms parameters_value
#print axioms parameters_lower_iff
#print axioms parameters_band
end Poincare4D.CommonEndCutProducer
