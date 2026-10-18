import CappedHalfHandles

/-! A full attaching-face-normalized half-handle, obtained INSIDE the already
constructed compact inward box. The bend is explicit and preserves all disk
parameters. It compensates the inward linear height in the original function. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.ProperMorseSlabCrossing
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment

variable {n k : ℕ} {hk : k≤n} {c : ℝ}
  {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel n) H} {f : X→ℝ}

private theorem E_pos (D : MorseChart n k hk c I f) : 0<handleHeight D := by
  have h:=lt_min D.radius_pos D.smoothRadius_pos
  dsimp [handleHeight]
  positivity

def halfThickness (D : MorseChart n k hk c I f) (e : unitInterval) : ℝ :=
  min (e:ℝ) (handleHeight D)

private theorem halfThickness_pos (D : MorseChart n k hk c I f)
    (e : unitInterval) (he : 0<(e:ℝ)) : 0<halfThickness D e := lt_min he (E_pos D)

private def bendFactor (D : MorseChart n k hk c I f) (e : unitInterval)
    (q : StandardHandle k (n-k)×unitInterval) : ℝ :=
  Real.sqrt ((handleHeight D+handleRadius D^2*‖(q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2+
    halfThickness D e*(q.2:ℝ))/(2*handleHeight D+
      handleRadius D^2*‖(q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2))

private theorem factor_bounds (D : MorseChart n k hk c I f) (e : unitInterval)
    (q : StandardHandle k (n-k)×unitInterval) :
    0<bendFactor D e q ∧ bendFactor D e q≤1 := by
  have hE:=E_pos D
  have hb : 0≤halfThickness D e := le_min e.property.1 (E_pos D).le
  have hm : halfThickness D e≤handleHeight D := min_le_right _ _
  have ht : halfThickness D e*(q.2:ℝ)≤handleHeight D :=
    (mul_le_of_le_one_right hb q.2.property.2).trans hm
  have hn : 0<handleHeight D+handleRadius D^2*‖(q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2+
      halfThickness D e*(q.2:ℝ) := by
    have ht0 := q.2.property.1
    positivity
  have hd : 0<2*handleHeight D+
      handleRadius D^2*‖(q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2 := by positivity
  constructor
  · exact Real.sqrt_pos.mpr (div_pos hn hd)
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    norm_num only [one_pow]
    apply (div_le_one hd).mpr
    linarith

/-- Embedding of the standard half-handle into its fixed old inward box.
The new lower height is c−E/2. Normal disk and inward time are all retained. -/
def bentParameters (D : MorseChart n k hk c I f) (e : unitInterval)
    (q : StandardHandle k (n-k)×unitInterval) : StandardHandle k (n-k)×unitInterval :=
  ((⟨bendFactor D e q • (q.1.1:EuclideanSpace ℝ (Fin k)),by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (factor_bounds D e q).1]
      exact (mul_le_mul_of_nonneg_left q.1.1.property (factor_bounds D e q).1.le).trans
        (by simpa using (factor_bounds D e q).2)⟩,q.1.2),
    ⟨(halfThickness D e/(e:ℝ))*(q.2:ℝ),by
      have hb : 0≤halfThickness D e := le_min e.property.1 (E_pos D).le
      have hr : halfThickness D e/(e:ℝ)≤1 := by
        by_cases hp : 0<(e:ℝ)
        · exact (div_le_one hp).mpr (min_le_left _ _)
        · have hz : (e:ℝ)=0 := le_antisymm (le_of_not_gt hp) e.property.1
          rw [hz,div_zero];norm_num
      constructor
      · exact mul_nonneg (div_nonneg hb e.property.1) q.2.property.1
      · exact (mul_le_of_le_one_right (div_nonneg hb e.property.1) q.2.property.2).trans hr⟩)

private theorem continuous_bentParameters (D : MorseChart n k hk c I f)
    (e : unitInterval) : Continuous (bentParameters D e) := by
  have hE:=E_pos D
  have hd (q : StandardHandle k (n-k)×unitInterval) :
      2*handleHeight D+handleRadius D^2*‖(q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2≠0 := by
    positivity
  have hα : Continuous (bendFactor D e) := by
    unfold bendFactor
    apply Continuous.sqrt
    apply Continuous.div
    · fun_prop
    · fun_prop
    · exact hd
  unfold bentParameters
  fun_prop

theorem isClosedEmbedding_bentParameters (D : MorseChart n k hk c I f)
    (e : unitInterval) (he : 0<(e:ℝ)) : IsClosedEmbedding (bentParameters D e) := by
  apply (continuous_bentParameters D e).isClosedEmbedding
  intro p q hpq
  have ht:=congrArg (fun z : StandardHandle k (n-k)×unitInterval=>(z.2:ℝ)) hpq
  change halfThickness D e/(e:ℝ)*(p.2:ℝ)=halfThickness D e/(e:ℝ)*(q.2:ℝ) at ht
  have hpos:=div_pos (halfThickness_pos D e he) he
  have htime : p.2=q.2 := Subtype.ext (by nlinarith)
  have hv : p.1.2=q.1.2 := by
    have h := congrArg (fun z : StandardHandle k (n-k)×unitInterval=>z.1.2) hpq
    exact h
  have hα : bendFactor D e p=bendFactor D e q := by simp only [bendFactor,htime,hv]
  have hu:=congrArg (fun z : StandardHandle k (n-k)×unitInterval=>
    (z.1.1:EuclideanSpace ℝ (Fin k))) hpq
  change bendFactor D e p • (p.1.1:EuclideanSpace ℝ (Fin k))=
    bendFactor D e q • (q.1.1:EuclideanSpace ℝ (Fin k)) at hu
  rw [←hα] at hu
  have hup := congrArg (fun y : EuclideanSpace ℝ (Fin k)=>(bendFactor D e p)⁻¹ • y) hu
  simp only [smul_smul,inv_mul_cancel₀ (factor_bounds D e p).1.ne',one_smul] at hup
  exact Prod.ext (Prod.ext (Subtype.ext hup) hv) htime

/-- The explicit original-function normal form of the normalized half-handle. -/
def halfNormalForm (D : MorseChart n k hk c I f) (e : unitInterval)
    (q : StandardHandle k (n-k)×unitInterval) : ℝ :=
  c-handleHeight D/2+(1/2)*
    (handleHeight D+handleRadius D^2*‖(q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2+
      halfThickness D e*(q.2:ℝ))*(1-‖(q.1.1:EuclideanSpace ℝ (Fin k))‖^2)

/-- The whole original-function value after bending. In particular the
complete lower-sublevel preimage is exactly the attaching face, for all time. -/
theorem bent_value (D : MorseChart n k hk c I f) (e : unitInterval) (he : 0<(e:ℝ))
    (q : StandardHandle k (n-k)×unitInterval) :
    f (closedHandle D (bentParameters D e q).1)+
      (e:ℝ)*((bentParameters D e q).2:ℝ)/2 =
      c-handleHeight D/2+(1/2)*
        (handleHeight D+handleRadius D^2*‖(q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2+
          halfThickness D e*(q.2:ℝ))*(1-‖(q.1.1:EuclideanSpace ℝ (Fin k))‖^2) := by
  have hE:=E_pos D
  have hd : 0<2*handleHeight D+
      handleRadius D^2*‖(q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2 := by positivity
  have hb:=halfThickness_pos D e he
  have hαsq : bendFactor D e q^2=
      (handleHeight D+handleRadius D^2*‖(q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2+
        halfThickness D e*(q.2:ℝ))/(2*handleHeight D+
          handleRadius D^2*‖(q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2) := by
    exact Real.sq_sqrt (div_nonneg (by
      have ht0 := q.2.property.1
      positivity) hd.le)
  have hcancel : (2*handleHeight D+
      handleRadius D^2*‖(q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2)*bendFactor D e q^2=
      handleHeight D+handleRadius D^2*‖(q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2+
        halfThickness D e*(q.2:ℝ) := by rw [hαsq];field_simp
  have ht : (e:ℝ)*(halfThickness D e/(e:ℝ)*(q.2:ℝ))=halfThickness D e*(q.2:ℝ) := by field_simp
  rw [closedHandle_value D (bentParameters D e q).1]
  change c+(1/2)*(-((2*handleHeight D+handleRadius D^2*
      ‖(q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2)*
      ‖bendFactor D e q • (q.1.1:EuclideanSpace ℝ (Fin k))‖^2)+
      handleRadius D^2*‖(q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2)+
      (e:ℝ)*(halfThickness D e/(e:ℝ)*(q.2:ℝ))/2=_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (factor_bounds D e q).1,mul_pow,ht]
  nlinarith only [congrArg (fun a : ℝ=>a*‖(q.1.1:EuclideanSpace ℝ (Fin k))‖^2) hcancel]

theorem bent_lower_iff (D : MorseChart n k hk c I f) (e : unitInterval) (he : 0<(e:ℝ))
    (q : StandardHandle k (n-k)×unitInterval) :
    f (closedHandle D (bentParameters D e q).1)+
      (e:ℝ)*((bentParameters D e q).2:ℝ)/2≤c-handleHeight D/2 ↔
      ‖(q.1.1:EuclideanSpace ℝ (Fin k))‖=1 := by
  rw [bent_value D e he q]
  have hE:=E_pos D
  have hb:=halfThickness_pos D e he
  have hN : 0<handleHeight D+handleRadius D^2*‖(q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2+
      halfThickness D e*(q.2:ℝ) := by
    have ht0 := q.2.property.1
    positivity
  have hu:=q.1.1.property
  have hu0:=norm_nonneg (q.1.1:EuclideanSpace ℝ (Fin k))
  constructor
  · intro h
    have hz : 1-‖(q.1.1:EuclideanSpace ℝ (Fin k))‖^2≤0 := by
      exact nonpos_of_mul_nonpos_right (by linarith :
        (handleHeight D+handleRadius D^2*‖(q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2+
          halfThickness D e*(q.2:ℝ))*(1-‖(q.1.1:EuclideanSpace ℝ (Fin k))‖^2)≤0) hN
    nlinarith
  · intro h
    rw [h]
    simp
end Poincare4D.ProperMorseSlabCrossing
