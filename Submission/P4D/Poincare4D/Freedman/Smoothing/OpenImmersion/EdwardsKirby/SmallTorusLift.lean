import Submission.P4D.Port436
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic

noncomputable section

/-!
# Actual small lifts of families of period-eight four-torus homeomorphisms

The open parameter set is derived from compactness. The real displacement is
constructed with the native AddCircle chart, not supplied as a hypothesis.
-/

noncomputable section
set_option autoImplicit false

namespace EdwardsKirbyPeriodization.SmallTorusLift
open Set Topology Function

local instance : Fact (0 < (8 : ℝ)) := ⟨by norm_num⟩

abbrev E4 := Fin 4 → ℝ
abbrev T4 := Fin 4 → AddCircle (8 : ℝ)

/-- The actual coordinatewise period-eight quotient. -/
def cover (x : E4) : T4 := fun i => (x i : AddCircle (8 : ℝ))

theorem continuous_cover : Continuous cover :=
  continuous_pi fun i => (AddCircle.continuous_mk' (8 : ℝ)).comp (continuous_apply i)

@[simp] theorem cover_add (x y : E4) : cover (x + y) = cover x + cover y := rfl
@[simp] theorem cover_sub (x y : E4) : cover (x - y) = cover x - cover y := rfl
@[simp] theorem cover_zero : cover 0 = 0 := rfl

/-- The native chart with central interval restricted to (-1,1). -/
def smallChart : OpenPartialHomeomorph ℝ (AddCircle (8 : ℝ)) :=
  (AddCircle.openPartialHomeomorphCoe (8 : ℝ) (-4)).restrOpen (Ioo (-1) 1) isOpen_Ioo

@[simp] theorem smallChart_apply (x : ℝ) : smallChart x = (x : AddCircle (8 : ℝ)) := rfl

theorem zero_mem_source : (0 : ℝ) ∈ smallChart.source := by
  norm_num [smallChart, OpenPartialHomeomorph.restrOpen_source,
    AddCircle.openPartialHomeomorphCoe_source]

theorem zero_mem_target : (0 : AddCircle (8 : ℝ)) ∈ smallChart.target :=
  smallChart.map_source zero_mem_source

@[simp] theorem chart_symm_zero : smallChart.symm 0 = 0 :=
  smallChart.left_inv zero_mem_source

theorem chart_symm_abs_lt {z : AddCircle (8 : ℝ)} (hz : z ∈ smallChart.target) :
    |smallChart.symm z| < 1 := by
  have h := smallChart.map_target hz
  exact abs_lt.mpr h.2

variable {P : Type*}

/-- All torus displacements lie in the image of the small native chart. -/
def parameterSet (H : P → (T4 ≃ₜ T4)) : Set P :=
  {p | ∀ z : T4, ∀ i : Fin 4, H p z i - z i ∈ smallChart.target}

/-- Compactness makes the uniform small-chart condition an open condition on
an arbitrary topological parameter space. -/
theorem isOpen_parameterSet [TopologicalSpace P] (H : P → (T4 ≃ₜ T4))
    (hH : Continuous (fun q : P × T4 => H q.1 q.2)) :
    IsOpen (parameterSet H) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have ho : IsOpen {q : P × T4 | ∀ i : Fin 4, H q.1 q.2 i - q.2 i ∈ smallChart.target} := by
    have heq : {q : P × T4 | ∀ i : Fin 4, H q.1 q.2 i - q.2 i ∈ smallChart.target} =
        ⋂ i : Fin 4, (fun q : P × T4 => H q.1 q.2 i - q.2 i) ⁻¹' smallChart.target := by
      ext q
      simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i => smallChart.open_target.preimage
      (((continuous_apply i).comp hH).sub ((continuous_apply i).comp continuous_snd))
  have he := (isCompact_univ : IsCompact (univ : Set T4)).eventually_forall_of_forall_eventually
    (x₀ := p) (P := fun p z => ∀ i : Fin 4, H p z i - z i ∈ smallChart.target)
    (fun z _ => ho.mem_nhds (hp z))
  simpa only [parameterSet, Filter.Eventually, mem_univ, forall_true_left] using he

theorem base_mem_parameterSet (H : P → (T4 ≃ₜ T4)) (p₀ : P)
    (h₀ : H p₀ = Homeomorph.refl T4) : p₀ ∈ parameterSet H := by
  intro z i
  simpa [h₀] using zero_mem_target

/-- The unique small representatives, taken from the actual native chart. -/
def displacement (H : P → (T4 ≃ₜ T4)) (p : parameterSet H) (z : T4) : E4 :=
  fun i => smallChart.symm (H p.1 z i - z i)

theorem displacement_abs_lt (H : P → (T4 ≃ₜ T4)) (p : parameterSet H)
    (z : T4) (i : Fin 4) : |displacement H p z i| < 1 :=
  chart_symm_abs_lt (p.2 z i)

theorem norm_displacement_lt (H : P → (T4 ≃ₜ T4)) (p : parameterSet H)
    (z : T4) : ‖displacement H p z‖ < 1 := by
  apply (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).mpr
  intro i
  simpa only [Real.norm_eq_abs] using displacement_abs_lt H p z i

@[simp] theorem cover_displacement (H : P → (T4 ≃ₜ T4))
    (p : parameterSet H) (z : T4) : cover (displacement H p z) = H p.1 z - z := by
  funext i
  exact smallChart.right_inv (p.2 z i)

theorem continuous_displacement [TopologicalSpace P] (H : P → (T4 ≃ₜ T4))
    (hH : Continuous (fun q : P × T4 => H q.1 q.2)) :
    Continuous (fun q : parameterSet H × T4 => displacement H q.1 q.2) := by
  apply continuous_pi
  intro i
  have hc : Continuous (fun q : parameterSet H × T4 => H q.1.1 q.2 i - q.2 i) :=
    (((continuous_apply i).comp hH).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).sub
      ((continuous_apply i).comp continuous_snd)
  exact smallChart.continuousOn_symm.comp_continuous hc (fun q => q.1.2 q.2 i)

/-- The explicitly constructed whole-space forward map. -/
def forward (H : P → (T4 ≃ₜ T4)) (p : parameterSet H) (x : E4) : E4 :=
  x + displacement H p (cover x)

/-- The explicit inverse retains the original torus inverse. -/
def backward (H : P → (T4 ≃ₜ T4)) (p : parameterSet H) (y : E4) : E4 :=
  y - displacement H p ((H p.1).symm (cover y))

@[simp] theorem cover_forward (H : P → (T4 ≃ₜ T4)) (p : parameterSet H)
    (x : E4) : cover (forward H p x) = H p.1 (cover x) := by
  rw [forward, cover_add, cover_displacement]
  abel

@[simp] theorem cover_backward (H : P → (T4 ≃ₜ T4)) (p : parameterSet H)
    (y : E4) : cover (backward H p y) = (H p.1).symm (cover y) := by
  rw [backward, cover_sub, cover_displacement, Homeomorph.apply_symm_apply]
  abel

/-- Exact left inverse identity, on all of Euclidean space. -/
@[simp] theorem backward_forward (H : P → (T4 ≃ₜ T4)) (p : parameterSet H)
    (x : E4) : backward H p (forward H p x) = x := by
  rw [backward, cover_forward, Homeomorph.symm_apply_apply, forward]
  abel

/-- Exact right inverse identity, on all of Euclidean space. -/
@[simp] theorem forward_backward (H : P → (T4 ≃ₜ T4)) (p : parameterSet H)
    (y : E4) : forward H p (backward H p y) = y := by
  rw [forward, cover_backward, backward]
  abel

theorem continuous_forward [TopologicalSpace P] (H : P → (T4 ≃ₜ T4))
    (hH : Continuous (fun q : P × T4 => H q.1 q.2)) :
    Continuous (fun q : parameterSet H × E4 => forward H q.1 q.2) :=
  continuous_snd.add ((continuous_displacement H hH).comp
    (continuous_fst.prodMk (continuous_cover.comp continuous_snd)))

theorem continuous_backward [TopologicalSpace P] (H : P → (T4 ≃ₜ T4))
    (hH : Continuous (fun q : P × T4 => H q.1 q.2))
    (hInv : Continuous (fun q : P × T4 => (H q.1).symm q.2)) :
    Continuous (fun q : parameterSet H × E4 => backward H q.1 q.2) :=
  continuous_snd.sub ((continuous_displacement H hH).comp
    (continuous_fst.prodMk (hInv.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_cover.comp continuous_snd)))))

/-- Actual Euclidean homeomorphisms, built from the chart formula and its
verified explicit inverse. -/
def lift [TopologicalSpace P] (H : P → (T4 ≃ₜ T4))
    (hH : Continuous (fun q : P × T4 => H q.1 q.2))
    (hInv : Continuous (fun q : P × T4 => (H q.1).symm q.2))
    (p : parameterSet H) : E4 ≃ₜ E4 where
  toFun := forward H p
  invFun := backward H p
  left_inv := backward_forward H p
  right_inv := forward_backward H p
  continuous_toFun := (continuous_forward H hH).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (continuous_backward H hH hInv).comp
    (continuous_const.prodMk continuous_id)

@[simp] theorem lift_apply [TopologicalSpace P] (H : P → (T4 ≃ₜ T4))
    (hH : Continuous (fun q : P × T4 => H q.1 q.2))
    (hInv : Continuous (fun q : P × T4 => (H q.1).symm q.2))
    (p : parameterSet H) (x : E4) :
    lift H hH hInv p x = x + displacement H p (cover x) := rfl

@[simp] theorem lift_symm_apply [TopologicalSpace P] (H : P → (T4 ≃ₜ T4))
    (hH : Continuous (fun q : P × T4 => H q.1 q.2))
    (hInv : Continuous (fun q : P × T4 => (H q.1).symm q.2))
    (p : parameterSet H) (y : E4) :
    (lift H hH hInv p).symm y = y - displacement H p ((H p.1).symm (cover y)) := rfl

theorem norm_forward_sub_lt (H : P → (T4 ≃ₜ T4)) (p : parameterSet H)
    (x : E4) : ‖forward H p x - x‖ < 1 := by
  simpa only [forward, add_sub_cancel_left] using norm_displacement_lt H p (cover x)

theorem norm_backward_sub_lt (H : P → (T4 ≃ₜ T4)) (p : parameterSet H)
    (y : E4) : ‖backward H p y - y‖ < 1 := by
  have he : backward H p y - y = -displacement H p ((H p.1).symm (cover y)) := by
    dsimp [backward]
    abel
  rw [he, norm_neg]
  exact norm_displacement_lt H p _

/-- Integer period-eight translations in the native coordinate space. -/
def latticeVector (n : Fin 4 → ℤ) : E4 := fun i => n i • (8 : ℝ)

@[simp] theorem cover_latticeVector (n : Fin 4 → ℤ) : cover (latticeVector n) = 0 := by
  funext i
  change ((n i • (8 : ℝ) : ℝ) : AddCircle (8 : ℝ)) = 0
  rw [AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]

/-- Equivariance for every period-eight lattice translation. -/
theorem forward_lattice (H : P → (T4 ≃ₜ T4)) (p : parameterSet H)
    (x : E4) (n : Fin 4 → ℤ) :
    forward H p (x + latticeVector n) = forward H p x + latticeVector n := by
  simp only [forward, cover_add, cover_latticeVector, add_zero]
  abel

theorem backward_lattice (H : P → (T4 ≃ₜ T4)) (p : parameterSet H)
    (y : E4) (n : Fin 4 → ℤ) :
    backward H p (y + latticeVector n) = backward H p y + latticeVector n := by
  simp only [backward, cover_add, cover_latticeVector, add_zero]
  abel

@[simp] theorem displacement_base (H : P → (T4 ≃ₜ T4)) (p₀ : P)
    (h₀ : H p₀ = Homeomorph.refl T4) (z : T4) :
    displacement H ⟨p₀, base_mem_parameterSet H p₀ h₀⟩ z = 0 := by
  funext i
  simp [displacement, h₀]

theorem lift_base [TopologicalSpace P] (H : P → (T4 ≃ₜ T4))
    (hH : Continuous (fun q : P × T4 => H q.1 q.2))
    (hInv : Continuous (fun q : P × T4 => (H q.1).symm q.2))
    (p₀ : P) (h₀ : H p₀ = Homeomorph.refl T4) :
    lift H hH hInv ⟨p₀, base_mem_parameterSet H p₀ h₀⟩ = Homeomorph.refl E4 := by
  apply Homeomorph.ext
  intro x
  rw [lift_apply, displacement_base H p₀ h₀, add_zero]
  rfl

/-- Literal agreement with any other small real representative of the same
covered value. This supplies the central-agreement consumer for an original
Euclidean embedding once its independent smallness is established. -/
theorem forward_eq_of_small_representative (H : P → (T4 ≃ₜ T4))
    (p : parameterSet H) (x y : E4) (hcover : cover y = H p.1 (cover x))
    (hsmall : ∀ i : Fin 4, |y i - x i| < 1) : forward H p x = y := by
  funext i
  have hs : y i - x i ∈ smallChart.source := by
    have hi := abs_lt.mp (hsmall i)
    change y i - x i ∈ Ioo (-4 : ℝ) (-4 + 8) ∩ Ioo (-1) 1
    exact ⟨⟨by linarith, by linarith⟩, hi⟩
  have hc : smallChart (y i - x i) = H p.1 (cover x) i - cover x i := by
    change cover y i - cover x i = H p.1 (cover x) i - cover x i
    rw [hcover]
  have hd : displacement H p (cover x) i = y i - x i := by
    dsimp [displacement]
    rw [← hc]
    exact smallChart.left_inv hs
  change x i + displacement H p (cover x) i = y i
  rw [hd]
  ring

/-- Main producer: no Euclidean lift or small representative is an input.
The same uniform constant works for all parameters and all Euclidean points,
in both directions. The parameter space requires no separation hypothesis. -/
theorem exists_small_lift [TopologicalSpace P] (H : P → (T4 ≃ₜ T4))
    (hH : Continuous (fun q : P × T4 => H q.1 q.2))
    (hInv : Continuous (fun q : P × T4 => (H q.1).symm q.2))
    (p₀ : P) (h₀ : H p₀ = Homeomorph.refl T4) :
    ∃ (U : Set P) (_ : IsOpen U) (hp₀ : p₀ ∈ U) (F : U → (E4 ≃ₜ E4)),
      Continuous (fun q : U × E4 => F q.1 q.2) ∧
      Continuous (fun q : U × E4 => (F q.1).symm q.2) ∧
      (∀ p x, cover (F p x) = H p.1 (cover x)) ∧
      (∀ p y, cover ((F p).symm y) = (H p.1).symm (cover y)) ∧
      (∀ p x, ‖F p x - x‖ < 1) ∧
      (∀ p y, ‖(F p).symm y - y‖ < 1) ∧
      F ⟨p₀, hp₀⟩ = Homeomorph.refl E4 ∧
      (∀ p x n, F p (x + latticeVector n) = F p x + latticeVector n) ∧
      (∀ p y n, (F p).symm (y + latticeVector n) = (F p).symm y + latticeVector n) := by
  exact ⟨parameterSet H, isOpen_parameterSet H hH, base_mem_parameterSet H p₀ h₀,
    lift H hH hInv, continuous_forward H hH, continuous_backward H hH hInv,
    cover_forward H, cover_backward H, norm_forward_sub_lt H, norm_backward_sub_lt H,
    lift_base H hH hInv p₀ h₀, forward_lattice H, backward_lattice H⟩

/-- Product coordinates of the existing `cylinderTorusHomeomorph` consumer. -/
abbrev ProductTorus := AddCircle (8 : ℝ) × (Fin 3 → AddCircle (8 : ℝ))

/-- Native first-coordinate/tail reindexing; no geometric equivalence is
assumed. -/
def torusSplit : T4 ≃ₜ ProductTorus where
  toFun z := (z 0, fun i => z i.succ)
  invFun z := Fin.cases z.1 z.2
  left_inv z := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv z := by rfl
  continuous_toFun := (continuous_apply 0).prodMk
    (continuous_pi fun i => continuous_apply i.succ)
  continuous_invFun := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_fst
    · exact (continuous_apply j).comp continuous_snd

/-- Conjugation of the actual product-torus family into the fixed Fin 4 model. -/
def reindexFamily (K : P → (ProductTorus ≃ₜ ProductTorus)) (p : P) : T4 ≃ₜ T4 :=
  torusSplit.trans ((K p).trans torusSplit.symm)

theorem continuous_reindexFamily [TopologicalSpace P] (K : P → (ProductTorus ≃ₜ ProductTorus))
    (hK : Continuous (fun q : P × ProductTorus => K q.1 q.2)) :
    Continuous (fun q : P × T4 => reindexFamily K q.1 q.2) :=
  torusSplit.symm.continuous.comp (hK.comp
    (continuous_fst.prodMk (torusSplit.continuous.comp continuous_snd)))

theorem continuous_reindexFamily_symm [TopologicalSpace P] (K : P → (ProductTorus ≃ₜ ProductTorus))
    (hK : Continuous (fun q : P × ProductTorus => (K q.1).symm q.2)) :
    Continuous (fun q : P × T4 => (reindexFamily K q.1).symm q.2) :=
  torusSplit.symm.continuous.comp (hK.comp
    (continuous_fst.prodMk (torusSplit.continuous.comp continuous_snd)))

theorem reindexFamily_base (K : P → (ProductTorus ≃ₜ ProductTorus)) (p₀ : P)
    (h₀ : K p₀ = Homeomorph.refl ProductTorus) :
    reindexFamily K p₀ = Homeomorph.refl T4 := by
  apply Homeomorph.ext
  intro z
  change torusSplit.symm (K p₀ (torusSplit z)) = z
  rw [h₀]
  exact torusSplit.symm_apply_apply z

end EdwardsKirbyPeriodization.SmallTorusLift
