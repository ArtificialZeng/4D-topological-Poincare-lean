import Submission.P4D.Port436
import Submission.P4D.CubicalGridIncoming

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The actual affine homeomorphism of the unit cube onto each closed grid
cell, and its precise incoming preimage in the original Cube k×I parameters. -/
noncomputable section
set_option autoImplicit false
open Set Topology Function LashofHandleContract

namespace LashofCubicalGrid

private def scaledCoordinate {k N : ℕ} (hN : 0 < N) (a : GridIndex k N)
    (x : Cube (k+1)) (i : Fin (k+1)) : unitInterval :=
  ⟨((a i : ℝ)+(x i : ℝ))/(N : ℝ),by
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have ha : (a i : ℝ)+1 ≤ N := by exact_mod_cast (a i).isLt
    constructor
    · have ha0 : (0 : ℝ) ≤ (a i : ℝ) := by exact_mod_cast (Nat.zero_le (a i : ℕ))
      exact div_nonneg (add_nonneg ha0 (x i).property.1) hNR.le
    · apply (div_le_iff₀ hNR).mpr
      nlinarith [(x i).property.2]⟩

private theorem scaledCoordinate_formula {k N : ℕ} (hN : 0 < N) (a : GridIndex k N)
    (x : Cube (k+1)) (i : Fin (k+1)) :
    (N : ℝ)*(scaledCoordinate hN a x i : ℝ) = (a i : ℝ)+(x i : ℝ) := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  change (N : ℝ)*(((a i : ℝ)+(x i : ℝ))/(N : ℝ)) = _
  exact mul_div_cancel₀ _ hn

/-- A real whole-cell homeomorphism, including all of its boundary and corners. -/
def cellChart {k N : ℕ} (hN : 0 < N) (a : GridIndex k N) :
    Cube (k+1) ≃ₜ (cell a) where
  toFun x := ⟨fun i => scaledCoordinate hN a x i,by
    intro i
    rw [scaledCoordinate_formula]
    constructor <;> linarith [(x i).property.1,(x i).property.2]⟩
  invFun y := fun i => ⟨(N : ℝ)*(y.val i : ℝ)-(a i : ℝ),by
    constructor <;> linarith [(y.property i).1,(y.property i).2]⟩
  left_inv x := by
    funext i
    apply Subtype.ext
    change (N : ℝ)*(scaledCoordinate hN a x i : ℝ)-(a i : ℝ) = (x i : ℝ)
    rw [scaledCoordinate_formula]
    ring
  right_inv y := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
    change ((a i : ℝ)+((N : ℝ)*(y.val i : ℝ)-(a i : ℝ)))/(N : ℝ) = (y.val i : ℝ)
    field_simp
    ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    have hc : Continuous (fun y : cell a => (y.val i : ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)
    exact (continuous_const.mul hc).sub continuous_const

@[simp] theorem cellChart_coordinate {k N : ℕ} (hN : 0 < N) (a : GridIndex k N)
    (x : Cube (k+1)) (i : Fin (k+1)) :
    (N : ℝ)*((cellChart hN a x).val i : ℝ) = (a i : ℝ)+(x i : ℝ) :=
  scaledCoordinate_formula hN a x i

/-- The original processed set pulls back to the actual selected lower faces.
No face-pair compatibility equation is an input. -/
theorem cellChart_incoming_iff {k N : ℕ} (hN : 0 < N) (a : GridIndex k N)
    (x : Cube (k+1)) :
    (cellChart hN a x).val ∈ originalFront k ∪ earlierUnion a ↔
      x 0 = 0 ∨ ∃ i : Fin k, 0 < (a i.succ : ℕ) ∧ x i.succ = 0 := by
  let y := cellChart hN a x
  have hy : y.val ∈ cell a := y.property
  have he := Set.ext_iff.mp (cell_inter_previous_eq_incoming hN a) y.val
  change (y.val ∈ cell a ∧ y.val ∈ originalFront k ∪ earlierUnion a) ↔
    (y.val ∈ cell a ∧ ((N : ℝ)*(y.val 0 : ℝ) = (a 0 : ℝ) ∨
      ∃ i : Fin k, 0 < (a i.succ : ℕ) ∧ (N : ℝ)*(y.val i.succ : ℝ) = (a i.succ : ℝ))) at he
  have hz (i : Fin (k+1)) : (N : ℝ)*(y.val i : ℝ) = (a i : ℝ) ↔ x i = 0 := by
    change (N : ℝ)*((cellChart hN a x).val i : ℝ) = (a i : ℝ) ↔ x i = 0
    rw [cellChart_coordinate]
    constructor
    · intro h
      apply Subtype.ext
      change (x i : ℝ) = 0
      linarith
    · intro h
      rw [h]
      simp
  simp only [hy,true_and] at he
  simp_rw [hz] at he
  exact he

/-- Actual original-parameter map of the whole unit cell onto its grid cell. -/
def parameterization {k N : ℕ} (hN : 0 < N) (a : GridIndex k N) :
    C(Cube k × unitInterval,Cube k × unitInterval) :=
  ⟨fun z => (timeFirst k).symm (cellChart hN a (timeFirst k z)).val,
    (timeFirst k).symm.continuous.comp (continuous_subtype_val.comp
      ((cellChart hN a).continuous.comp (timeFirst k).continuous))⟩

theorem injective_parameterization {k N : ℕ} (hN : 0 < N) (a : GridIndex k N) :
    Injective (parameterization hN a) := by
  intro x y he
  have h := (timeFirst k).symm.injective he
  have hc := (cellChart hN a).injective (Subtype.ext h)
  exact (timeFirst k).injective hc

theorem range_parameterization {k N : ℕ} (hN : 0 < N) (a : GridIndex k N) :
    Set.range (parameterization hN a) = parameterCell a := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    change (timeFirst k) ((timeFirst k).symm (cellChart hN a (timeFirst k x)).val) ∈ cell a
    rw [Homeomorph.apply_symm_apply]
    exact (cellChart hN a (timeFirst k x)).property
  · intro hz
    let y : cell a := ⟨timeFirst k z,hz⟩
    refine ⟨(timeFirst k).symm ((cellChart hN a).symm y),?_⟩
    change (timeFirst k).symm (cellChart hN a
      ((timeFirst k) ((timeFirst k).symm ((cellChart hN a).symm y)))).val = z
    rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
    exact (timeFirst k).symm_apply_apply z

/-- Precise whole incoming preimage in the original Cube k×I coordinates. -/
theorem parameterization_incoming_iff {k N : ℕ} (hN : 0 < N) (a : GridIndex k N)
    (z : Cube k × unitInterval) :
    parameterization hN a z ∈ Set.range (front k) ∪
      {u | ∃ b : GridIndex k N, Earlier b a ∧ u ∈ parameterCell b} ↔
    z.2 = 0 ∨ ∃ i : Fin k, 0 < (a i.succ : ℕ) ∧ z.1 i = 0 := by
  have he := cellChart_incoming_iff hN a (timeFirst k z)
  have hfront (u : Cube k × unitInterval) : u ∈ Set.range (front k) ↔ u.2 = 0 := by
    constructor
    · rintro ⟨p,rfl⟩
      rfl
    · intro hu
      exact ⟨u.1,Prod.ext rfl hu.symm⟩
  have hx : (cellChart hN a (timeFirst k z)).val =
      timeFirst k (parameterization hN a z) := by
    change _ = timeFirst k ((timeFirst k).symm _)
    rw [Homeomorph.apply_symm_apply]
  rw [hx] at he
  simpa only [originalFront,earlierUnion,parameterCell,Set.mem_union,Set.mem_ofPred_eq,
    Set.mem_preimage,timeFirst_time,timeFirst_space,hfront] using he

end LashofCubicalGrid
