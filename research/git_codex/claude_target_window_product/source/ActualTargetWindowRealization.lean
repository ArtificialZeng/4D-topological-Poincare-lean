import ActualBoundaryPsiTorusMaps
import ActualBoundaryPsi

/-!
The literal short target window and its realization in the original BoundarySphere.
This proves the coordinate identification, not a punctured-torus product structure.
The coface removed below is the original corrected target, with all gauges proved equivalent.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.TargetWindowProduct

open Complex Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.CassonDesignRealization.ArbitraryFinite (CompactHandle)

/-- The closed, short unwrapped angle interval. -/
def windowInterval : Set ℝ := Icc thF' (2 * Real.pi + 1 / 4)

/-- The full cylinder before deleting the transverse interior of the target coface. -/
def coordinateBox : Set (ℝ × ℂ) := windowInterval ×ˢ closedBall (0 : ℂ) 8

/-- The original corrected coface with open transverse disk parameter. -/
def targetInterior (s rL rN : Bool) : Set (CompactHandle 1) :=
  {y | ∃ a : Parameters, ‖(a.2 : ℂ)‖ < 2 ∧ target s rL rN a = y}

theorem parameterGauge_involutive (rL rN : Bool) :
    Function.Involutive (parameterGauge rL rN) := by
  rintro ⟨u, z⟩
  apply Prod.ext
  · cases rL <;> simp [parameterGauge]
  · apply Subtype.ext
    cases rN <;> simp [parameterGauge]

theorem norm_parameterGauge_snd (rL rN : Bool) (a : Parameters) :
    ‖((parameterGauge rL rN a).2 : ℂ)‖ = ‖(a.2 : ℂ)‖ := by
  cases rN <;> simp [parameterGauge]

theorem target_reparametrize (s rL rN rL' rN' : Bool) (a : Parameters) :
    target s rL' rN' (parameterGauge rL' rN' (parameterGauge rL rN a)) =
      target s rL rN a := by
  unfold target
  rw [parameterGauge_involutive]

/-- No gauge pair changes the deleted strict transverse interior. -/
theorem targetInterior_gauge (s rL rN rL' rN' : Bool) :
    targetInterior s rL rN = targetInterior s rL' rN' := by
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨parameterGauge rL' rN' (parameterGauge rL rN a), ?_,
      target_reparametrize s rL rN rL' rN' a⟩
    simpa only [norm_parameterGauge_snd] using ha
  · rintro ⟨a, ha, rfl⟩
    refine ⟨parameterGauge rL rN (parameterGauge rL' rN' a), ?_,
      target_reparametrize s rL' rN' rL rN a⟩
    simpa only [norm_parameterGauge_snd] using ha

/-- The full actual short cylinder in the original boundary sphere. -/
def actualBox : Set (BoundarySphere 1) :=
  {y | ∃ θ ∈ windowInterval, ((y.val.2 : ℂ)) =
    GlobalSelfPlumbing.normalRadius • ((Circle.exp θ : Circle) : ℂ)}

/-- The literal target window: retain the lateral surface of the actual coface. -/
def targetWindowCoord (s : Bool) : Set (ℝ × ℂ) :=
  {x | x.1 ∈ Icc thF' (2 * Real.pi + 1 / 4) ∧ ‖x.2‖ ≤ 8 ∧
    ¬ ∃ a : Parameters, ‖(a.2 : ℂ)‖ < 2 ∧
      ((target s true false a).1 : ℂ) = x.2 ∧
      ((target s true false a).2 : ℂ) =
        GlobalSelfPlumbing.normalRadius • ((Circle.exp x.1 : Circle) : ℂ)}

/-- The same exterior, as a literal subset of the original BoundarySphere. -/
def targetWindowActual (s : Bool) : Set (BoundarySphere 1) :=
  {y | y ∈ actualBox ∧ y.val ∉ targetInterior s true false}

theorem targetWindowActual_gauge (s rL rN : Bool) :
    targetWindowActual s = {y | y ∈ actualBox ∧ y.val ∉ targetInterior s rL rN} := by
  rw [targetWindowActual, targetInterior_gauge s true false rL rN]

/-- The entire genuine outer cylinder is retained in the target window. -/
theorem outer_mem_targetWindowCoord (s : Bool) {θ : ℝ} (hθ : θ ∈ windowInterval)
    {q : ℂ} (hq : ‖q‖ = 8) : (θ, q) ∈ targetWindowCoord s := by
  refine ⟨hθ, hq.le, ?_⟩
  rintro ⟨a, _, hbase, _⟩
  have hn := norm_target_base s true false a
  rw [hbase, hq] at hn
  norm_num at hn

theorem targetWindowCoord_nonempty (s : Bool) : (targetWindowCoord s).Nonempty := by
  refine ⟨(thF', (8 : ℂ)), outer_mem_targetWindowCoord s ?_ (by norm_num)⟩
  change thF' ≤ thF' ∧ thF' ≤ 2 * Real.pi + 1 / 4
  exact ⟨le_rfl, by unfold thF'; linarith⟩

theorem norm_normalCircle (θ : ℝ) :
    ‖GlobalSelfPlumbing.normalRadius • ((Circle.exp θ : Circle) : ℂ)‖ =
      GlobalSelfPlumbing.normalRadius := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num [GlobalSelfPlumbing.normalRadius]), Circle.norm_coe, mul_one]

/-- Actual realization of the full cylinder. -/
def boxRealize (x : coordinateBox) : BoundarySphere 1 :=
  ⟨(⟨(x : ℝ × ℂ).2, by
      simpa only [FiniteKinkPorts.outerRadius, Nat.cast_one, show (4 : ℝ) * (1 + 1) = 8 by norm_num] using x.property.2⟩,
    ⟨GlobalSelfPlumbing.normalRadius • ((Circle.exp (x : ℝ × ℂ).1 : Circle) : ℂ), by
      rw [mem_closedBall_zero_iff, norm_normalCircle]⟩),
    Or.inr (norm_normalCircle _)⟩

@[simp] theorem boxRealize_base (x : coordinateBox) :
    (((boxRealize x).val.1) : ℂ) = (x : ℝ × ℂ).2 := rfl

@[simp] theorem boxRealize_normal (x : coordinateBox) :
    (((boxRealize x).val.2) : ℂ) =
      GlobalSelfPlumbing.normalRadius • ((Circle.exp (x : ℝ × ℂ).1 : Circle) : ℂ) := rfl

theorem continuous_boxRealize : Continuous boxRealize := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact continuous_snd.comp continuous_subtype_val
  · apply Continuous.subtype_mk
    have hθ : Continuous (fun x : coordinateBox => (x : ℝ × ℂ).1) :=
      continuous_fst.comp continuous_subtype_val
    exact (continuous_const : Continuous (fun _ : coordinateBox => GlobalSelfPlumbing.normalRadius)).smul
      (continuous_subtype_val.comp (Circle.exp.continuous.comp hθ))

theorem circle_exp_injective_window : InjOn Circle.exp windowInterval := by
  exact Circle.exp_injOn_Icc (by
    unfold thF'
    linarith [Real.two_le_pi])

theorem injective_boxRealize : Function.Injective boxRealize := by
  intro x y h
  apply Subtype.ext
  apply Prod.ext
  · apply circle_exp_injective_window x.property.1 y.property.1
    apply Subtype.ext
    have he := congrArg (fun z : BoundarySphere 1 => ((z.val.2 : ℂ))) h
    change GlobalSelfPlumbing.normalRadius • ((Circle.exp (x : ℝ × ℂ).1 : Circle) : ℂ) =
      GlobalSelfPlumbing.normalRadius • ((Circle.exp (y : ℝ × ℂ).1 : Circle) : ℂ) at he
    have he' : (GlobalSelfPlumbing.normalRadius : ℂ) * ((Circle.exp (x : ℝ × ℂ).1 : Circle) : ℂ) =
        (GlobalSelfPlumbing.normalRadius : ℂ) * ((Circle.exp (y : ℝ × ℂ).1 : Circle) : ℂ) := by
      simpa only [Complex.real_smul] using he
    exact mul_left_cancel₀ (by norm_num [GlobalSelfPlumbing.normalRadius] :
      (GlobalSelfPlumbing.normalRadius : ℂ) ≠ 0) he' 
  · exact congrArg (fun z : BoundarySphere 1 => ((z.val.1 : ℂ))) h

theorem range_boxRealize : range boxRealize = actualBox := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(x : ℝ × ℂ).1, x.property.1, rfl⟩
  · rintro ⟨θ, hθ, he⟩
    let x : coordinateBox := ⟨(θ, (y.val.1 : ℂ)), hθ, by
      simpa only [FiniteKinkPorts.outerRadius, Nat.cast_one, show (4 : ℝ) * (1 + 1) = 8 by norm_num] using y.val.1.property⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    exact Prod.ext (Subtype.ext rfl) (Subtype.ext he.symm)

theorem isCompact_coordinateBox : IsCompact coordinateBox :=
  isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) 8)

/-- A proved homeomorphism of the full short cylinder with its actual target image. -/
def boxHomeo : coordinateBox ≃ₜ actualBox := by
  have : CompactSpace coordinateBox := isCompact_iff_compactSpace.mp isCompact_coordinateBox
  let f : coordinateBox → actualBox := fun x => ⟨boxRealize x, range_boxRealize ▸ mem_range_self x⟩
  have hf : Continuous f := continuous_boxRealize.subtype_mk _
  have hi : Function.Injective f := fun x y h => injective_boxRealize (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    intro y
    have hy : (y : BoundarySphere 1) ∈ range boxRealize := by
      rw [range_boxRealize]
      exact y.property
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  exact hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi, hs⟩)

theorem boxHomeo_apply (x : coordinateBox) : (boxHomeo x : BoundarySphere 1) = boxRealize x := rfl

theorem coordinate_exterior_iff (s : Bool) (x : coordinateBox) :
    (x : ℝ × ℂ) ∈ targetWindowCoord s ↔ (boxRealize x).val ∉ targetInterior s true false := by
  constructor
  · rintro ⟨_, _, hn⟩ ⟨a, ha, he⟩
    exact hn ⟨a, ha, congrArg (fun y : CompactHandle 1 => (y.1 : ℂ)) he,
      congrArg (fun y : CompactHandle 1 => (y.2 : ℂ)) he⟩
  · intro hn
    refine ⟨x.property.1, mem_closedBall_zero_iff.mp x.property.2, ?_⟩
    rintro ⟨a, ha, hq, hv⟩
    apply hn
    refine ⟨a, ha, ?_⟩
    exact Prod.ext (Subtype.ext hq) (Subtype.ext hv)

/-- Flatten the coordinate-side exterior subtype without changing coordinates. -/
def coordExteriorFlatten (s : Bool) :
    {x : coordinateBox // (x : ℝ × ℂ) ∈ targetWindowCoord s} ≃ₜ targetWindowCoord s where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, x.property.1, mem_closedBall_zero_iff.mpr x.property.2.1⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Flatten the actual-side exterior subtype without changing the actual point. -/
def actualExteriorFlatten (s : Bool) :
    {y : actualBox // y.val.val ∉ targetInterior s true false} ≃ₜ targetWindowActual s where
  toFun y := ⟨y.val.val, y.val.property, y.property⟩
  invFun y := ⟨⟨y.val, y.property.1⟩, y.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The literal coordinate window is homeomorphic to the literal original actual window. -/
def actualWindowHomeo (s : Bool) : targetWindowCoord s ≃ₜ targetWindowActual s :=
  (coordExteriorFlatten s).symm.trans
    ((boxHomeo.subtype (fun x => coordinate_exterior_iff s x)).trans
      (actualExteriorFlatten s))

@[simp] theorem actualWindowHomeo_base (s : Bool) (x : targetWindowCoord s) :
    ((((actualWindowHomeo s x).val).val.1) : ℂ) = (x : ℝ × ℂ).2 := rfl

@[simp] theorem actualWindowHomeo_normal (s : Bool) (x : targetWindowCoord s) :
    ((((actualWindowHomeo s x).val).val.2) : ℂ) =
      GlobalSelfPlumbing.normalRadius • ((Circle.exp (x : ℝ × ℂ).1 : Circle) : ℂ) := rfl

end Poincare4D.ActualBoundaryPsi.TargetWindowProduct
