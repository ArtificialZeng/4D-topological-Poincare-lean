import TriadContractR4Target
import InstanceOnePair
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.TriadContractR4.OnePair4
open DifferentialGeometry.Topology CompactTriadInterface TriadContractR3
abbrev V2 := EuclideanSpace ℝ (Fin 2)
abbrev V3 := EuclideanSpace ℝ (Fin 3)
abbrev V5 := EuclideanSpace ℝ (Fin 5)
abbrev A := Sphere4 × unitInterval

def join23 (x : V2) (y : V3) : V5 := WithLp.toLp 2 ![x 0,x 1,y 0,y 1,y 2]
theorem join23_norm_sq (x : V2) (y : V3) :
    ‖join23 x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq,join23,Fin.sum_univ_succ]
  ring

theorem join23_continuous : Continuous (fun q : V2 × V3 => join23 q.1 q.2) := by
  apply (EuclideanSpace.equiv (Fin 5) ℝ).symm.continuous.comp
  apply continuous_pi_iff.mpr
  intro i
  fin_cases i <;> dsimp [join23] <;> fun_prop

def scale2 (v : Disk 3) : ℝ := Real.sqrt (1 - (1/2 : ℝ)^2 * ‖v.val‖^2)
theorem disk_norm_le {n : ℕ} (v : Disk n) : ‖v.val‖ ≤ 1 := by
  simpa only [Metric.mem_closedBall,dist_zero_right] using v.property

theorem scale2_pos (v : Disk 3) : 0 < scale2 v := by
  apply Real.sqrt_pos.mpr
  have hn := disk_norm_le v
  have hz := norm_nonneg v.val
  nlinarith

theorem scale2_sq (v : Disk 3) : scale2 v ^ 2 = 1 - (1/2 : ℝ)^2 * ‖v.val‖^2 := by
  apply Real.sq_sqrt
  have h := scale2_pos v
  exact le_of_lt (Real.sqrt_pos.mp h)

def attachTwoVector (q : Foot 2) : V5 :=
  join23 (scale2 q.val.2 • q.val.1.val) ((1/2 : ℝ) • q.val.2.val)

theorem attachTwoVector_norm (q : Foot 2) : ‖attachTwoVector q‖ = 1 := by
  have hq : ‖q.val.1.val‖ = 1 := q.property
  have hs := scale2_sq q.val.2
  have hp := le_of_lt (scale2_pos q.val.2)
  have hn : ‖attachTwoVector q‖ ^ 2 = 1 := by
    rw [attachTwoVector,join23_norm_sq]
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hp,hq,mul_one]
    norm_num
    nlinarith
  nlinarith [norm_nonneg (attachTwoVector q)]

def attachTwoPoint (q : Foot 2) : Sphere4 := ⟨attachTwoVector q, by
  simpa [Sphere4,Metric.mem_sphere,dist_zero_right] using attachTwoVector_norm q⟩

theorem join23_injective {x x' : V2} {y y' : V3}
    (h : join23 x y = join23 x' y') : x = x' ∧ y = y' := by
  constructor
  · ext i
    fin_cases i
    · exact congrArg (fun v : V5 => v 0) h
    · exact congrArg (fun v : V5 => v 1) h
  · ext i
    fin_cases i
    · exact congrArg (fun v : V5 => v 2) h
    · exact congrArg (fun v : V5 => v 3) h
    · exact congrArg (fun v : V5 => v 4) h

theorem attachTwoVector_injective : Injective attachTwoVector := by
  intro q r h
  obtain ⟨hfirst,hsecond⟩ := join23_injective h
  have hv : q.val.2 = r.val.2 := by
    apply Subtype.ext
    ext i
    have hi := congrArg (fun v : V3 => v i) hsecond
    change (1/2 : ℝ) * q.val.2.val i = (1/2 : ℝ) * r.val.2.val i at hi
    linarith
  have hu : q.val.1 = r.val.1 := by
    apply Subtype.ext
    ext i
    have hi := congrArg (fun v : V2 => v i) hfirst
    change scale2 q.val.2 * q.val.1.val i = scale2 r.val.2 * r.val.1.val i at hi
    rw [← hv] at hi
    exact mul_left_cancel₀ (ne_of_gt (scale2_pos q.val.2)) hi
  exact Subtype.ext (Prod.ext hu hv)

theorem scale2_continuous : Continuous scale2 := by unfold scale2; fun_prop

theorem attachTwoVector_continuous : Continuous attachTwoVector := by
  change Continuous ((fun q : V2 × V3 => join23 q.1 q.2) ∘
    fun q : Foot 2 => (scale2 q.val.2 • q.val.1.val, (1/2 : ℝ) • q.val.2.val))
  apply join23_continuous.comp
  apply Continuous.prodMk
  · exact (scale2_continuous.comp (continuous_snd.comp continuous_subtype_val)).smul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
  · fun_prop

def alphaTwo : C(Fin 1 × Foot 2,A) :=
  ⟨fun q => (attachTwoPoint q.2,1),
    ((attachTwoVector_continuous.subtype_mk _).comp continuous_snd).prodMk continuous_const⟩

theorem alphaTwo_injective : Injective alphaTwo := by
  intro q r h
  apply Prod.ext (Subsingleton.elim _ _)
  apply attachTwoVector_injective
  exact congrArg (fun a : A => a.1.val) h

instance footCompact (k : ℕ) : CompactSpace (Foot k) := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  exact isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const

theorem alphaTwo_embedding : IsClosedEmbedding alphaTwo :=
  alphaTwo.continuous.isClosedEmbedding alphaTwo_injective

def initialFaces : Faces A where
  lower := {x | x.2 = 0}
  upper := {x | x.2 = 1}
  lower_closed := isClosed_eq continuous_snd continuous_const
  upper_closed := isClosed_eq continuous_snd continuous_const
  disjoint := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact zero_ne_one (hx.symm.trans hy)

theorem alphaTwo_upper (q : Fin 1 × Foot 2) : alphaTwo q ∈ initialFaces.upper := rfl

/-- The small northern disk used in the first sphere factor of the 3-foot. -/
def capVector (b : Disk 2) : V3 := WithLp.toLp 2
  ![Real.sqrt (1 - (1/2 : ℝ)^2 * ‖b.val‖^2),(1/2 : ℝ)*b.val 0,(1/2 : ℝ)*b.val 1]

theorem capVector_norm (b : Disk 2) : ‖capVector b‖ = 1 := by
  have hn := disk_norm_le b
  have hz := norm_nonneg b.val
  have hp : 0 ≤ 1 - (1/2 : ℝ)^2 * ‖b.val‖^2 := by nlinarith
  have hs := Real.sq_sqrt hp
  have hb := EuclideanSpace.real_norm_sq_eq b.val
  have hc : ‖capVector b‖^2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [capVector,Fin.sum_univ_succ,Fin.val_zero,Fin.isValue,Matrix.cons_val_zero,
      Matrix.cons_val_succ,Fin.succ_zero_eq_one,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    simp [Fin.sum_univ_succ] at hb
    nlinarith
  nlinarith [norm_nonneg (capVector b)]

def cap (b : Disk 2) : Sphere2 := ⟨capVector b, by
  simpa only [Metric.mem_sphere,dist_zero_right] using capVector_norm b⟩

theorem cap_continuous : Continuous cap := by
  apply Continuous.subtype_mk
  apply (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
  apply continuous_pi_iff.mpr
  intro i
  fin_cases i <;> dsimp [capVector] <;> fun_prop

theorem cap_injective : Injective cap := by
  intro b c h
  apply Subtype.ext
  ext i
  have hv := congrArg Subtype.val h
  fin_cases i
  · change b.val 0 = c.val 0
    have hi := congrArg (fun v : V3 => v 1) hv
    change (1/2 : ℝ)*b.val 0 = (1/2 : ℝ)*c.val 0 at hi
    linarith
  · change b.val 1 = c.val 1
    have hi := congrArg (fun v : V3 => v 2) hv
    change (1/2 : ℝ)*b.val 1 = (1/2 : ℝ)*c.val 1 at hi
    linarith

theorem cap_embedding : IsClosedEmbedding cap := cap_continuous.isClosedEmbedding cap_injective

end Poincare4D.TriadContractR4.OnePair4
