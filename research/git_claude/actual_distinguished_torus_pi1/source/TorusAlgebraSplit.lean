import DistinguishedTorusTarget
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# CL-ACTUAL-DISTINGUISHED-TORUS-PI1: torus loop algebra and classification (generic)

These statements hold for any continuous map `tor : C(Circle × Circle, X)`. They use the existing
`lineLoop` and `angleTor` of `ChildTorus.lean`.

- **`linePath_split`.** The based `(p, q)` line loop is path-homotopic to the `(p, 0)` line followed by the
  `(0, q)` line. Proof: a straight-line square in angle space.
- **`lineLoop_zsmul`.** Precomposing with `θ ↦ n • θ` multiplies both slopes by `n`.
- **`lineLoop_null_of_coords`.** If both coordinate loops are null at every base, every line loop of every
  integer slope is null. Arbitrary windings in both factors are included, not only `±1`.
- **`zLoop_null_of_line`.** The `(-ε, 1)` line and the w-loop null, with `ε² = 1`, give the z-loop null.
- **Classification (`loopPath_homotopic_line`).** Every loop `γ` of `Circle × Circle` is path-homotopic at
  its base, after `tor`, to a line loop. Each coordinate is lifted to `ℝ` by Mathlib's covering map
  `AddCircle.isCoveringMap_coe` and `IsCoveringMap.liftPath` (`exists_circle_lift`). Then a
  straight-line homotopy of lifts, relative to the endpoints, finishes the argument. No generic
  classification was duplicated: the lifting is Mathlib's.
- **`torus_loops_null`.** All line loops null implies every free loop of the torus is null.
- **`free_iff_based`.** All free loops null is equivalent to every based loop mapping to a loop
  path-homotopic to the constant.

None of this asserts that the torus map itself is null.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.DistinguishedTorus

open Set Metric Topology unitInterval Function
open DifferentialGeometry.Topology
open FiniteOuterTorusTwist (phaseCoordinate phaseCoordinate_real)
open ThreeStageMeridian (lineLoop angleTor angleTor_eq_of angleTor_zero lineLoop_real phase_pow_real
  nullhomotopic_of_homotopic lineLoop_homotopic)

section Split

variable {X : Type*} [TopologicalSpace X]

theorem lineLoop_zero_pt (tor : C(Circle × Circle, X)) (α β : Circle) (p q : ℤ) :
    lineLoop tor α β p q 0 = tor (α, β) := by
  have := lineLoop_real tor α β p q 0
  rw [mul_zero, mul_zero, angleTor_zero] at this
  simpa using this

theorem coe_I0 : (((0 : I) : ℝ) : loopCircle) = 0 := by simp
theorem coe_I1 : (((1 : I) : ℝ) : loopCircle) = 0 := by simp

/-- The based line loop of slope `(p, q)`. -/
def linePath (tor : C(Circle × Circle, X)) (α β : Circle) (p q : ℤ) : Path (tor (α, β)) (tor (α, β)) where
  toFun t := lineLoop tor α β p q ((t : ℝ) : loopCircle)
  continuous_toFun := (lineLoop tor α β p q).continuous.comp
    ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val)
  source' := by rw [coe_I0]; exact lineLoop_zero_pt tor α β p q
  target' := by rw [coe_I1]; exact lineLoop_zero_pt tor α β p q

theorem pathToCircle_linePath (tor : C(Circle × Circle, X)) (α β : Circle) (p q : ℤ) :
    pathToCircle (linePath tor α β p q) = lineLoop tor α β p q := by
  ext θ
  obtain ⟨τ, rfl⟩ := unitInterval_to_loopCircle_surjective θ
  change pathToCircle (linePath tor α β p q) ((τ : ℝ) : loopCircle) = _
  rw [pathToCircle_coe]
  rfl

/-- **Line splitting.** The `(p, q)` line is path-homotopic to the `(p, 0)` line followed by the `(0, q)`
line. -/
theorem linePath_split (tor : C(Circle × Circle, X)) (α β : Circle) (p q : ℤ) :
    (linePath tor α β p q).Homotopic ((linePath tor α β p 0).trans (linePath tor α β 0 q)) := by
  set x₀ := tor (α, β)
  let m₁ : Path ((0 : ℝ), (0 : ℝ)) (p * (2 * Real.pi), 0) :=
    { toFun := fun t => (p * (2 * Real.pi) * t, 0)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let m₂ : Path ((p * (2 * Real.pi) : ℝ), (0 : ℝ)) (p * (2 * Real.pi), q * (2 * Real.pi)) :=
    { toFun := fun t => (p * (2 * Real.pi), q * (2 * Real.pi) * t)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hsq := square_boundary_homotopic (linePath tor α β p q)
    ((linePath tor α β p 0).trans (linePath tor α β 0 q)) (Path.refl x₀) (Path.refl x₀)
    ⟨fun z : I × I => angleTor tor α β ((1 - (z.1 : ℝ)) • (p * (2 * Real.pi) * (z.2 : ℝ),
        q * (2 * Real.pi) * (z.2 : ℝ)) + (z.1 : ℝ) • (m₁.trans m₂) z.2),
      (angleTor tor α β).continuous.comp (by fun_prop)⟩
    (fun s => by
      change angleTor tor α β ((1 - ((0 : I) : ℝ)) • _ + ((0 : I) : ℝ) • _) = _
      simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      change _ = lineLoop tor α β p q ((s : ℝ) : loopCircle)
      rw [lineLoop_real])
    (fun s => by
      change angleTor tor α β ((1 - ((1 : I) : ℝ)) • _ + ((1 : I) : ℝ) • _) = _
      simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs with hs
      · change angleTor tor α β (p * (2 * Real.pi) * (2 * (s : ℝ)), 0) =
          lineLoop tor α β p 0 ((2 * (s : ℝ) : ℝ) : loopCircle)
        rw [lineLoop_real]
        congr 1
        ext <;> simp
      · change angleTor tor α β (p * (2 * Real.pi), q * (2 * Real.pi) * (2 * (s : ℝ) - 1)) =
          lineLoop tor α β 0 q ((2 * (s : ℝ) - 1 : ℝ) : loopCircle)
        rw [lineLoop_real]
        exact angleTor_eq_of tor α β _ _ p 0 (by simp) (by simp))
    (fun t => by
      change angleTor tor α β ((1 - (t : ℝ)) • (p * (2 * Real.pi) * ((0 : I) : ℝ), q * (2 * Real.pi) * ((0 : I) : ℝ)) +
        (t : ℝ) • (m₁.trans m₂) 0) = x₀
      rw [Path.source]
      simp only [Set.Icc.coe_zero, mul_zero, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
      exact angleTor_zero tor α β)
    (fun t => by
      change angleTor tor α β ((1 - (t : ℝ)) • (p * (2 * Real.pi) * ((1 : I) : ℝ), q * (2 * Real.pi) * ((1 : I) : ℝ)) +
        (t : ℝ) • (m₁.trans m₂) 1) = x₀
      rw [Path.target]
      have e1 : ((1 - (t : ℝ)) • (p * (2 * Real.pi) * ((1 : I) : ℝ), q * (2 * Real.pi) * ((1 : I) : ℝ)) +
          (t : ℝ) • ((p * (2 * Real.pi) : ℝ), q * (2 * Real.pi))).1 = (0 : ℝ) + (p : ℝ) * (2 * Real.pi) := by
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Set.Icc.coe_one]; ring
      have e2 : ((1 - (t : ℝ)) • (p * (2 * Real.pi) * ((1 : I) : ℝ), q * (2 * Real.pi) * ((1 : I) : ℝ)) +
          (t : ℝ) • ((p * (2 * Real.pi) : ℝ), q * (2 * Real.pi))).2 = (0 : ℝ) + (q : ℝ) * (2 * Real.pi) := by
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Set.Icc.coe_one]; ring
      exact (angleTor_eq_of tor α β (0, 0) _ p q e1 e2).trans (angleTor_zero tor α β))
  apply Path.Homotopic.Quotient.eq.mp
  have h := Path.Homotopic.Quotient.eq.mpr hsq
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] at h
  rw [h, Path.Homotopic.Quotient.mk_trans]

/-- Winding scaling: precomposing a line loop with `θ ↦ n • θ` multiplies both slopes by `n`. -/
theorem lineLoop_zsmul (tor : C(Circle × Circle, X)) (α β : Circle) (p q n : ℤ) :
    lineLoop tor α β (n * p) (n * q) = (lineLoop tor α β p q).comp ⟨fun θ => n • θ, continuous_zsmul n⟩ := by
  ext θ
  have h : phaseCoordinate (n • θ) = phaseCoordinate θ ^ n := by
    simp [phaseCoordinate, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zsmul]
  change tor (α * phaseCoordinate θ ^ (n * p), β * phaseCoordinate θ ^ (n * q)) =
    tor (α * phaseCoordinate (n • θ) ^ p, β * phaseCoordinate (n • θ) ^ q)
  rw [h, ← zpow_mul, ← zpow_mul]

theorem based_null_of_lineLoop (tor : C(Circle × Circle, X)) (α β : Circle) (p q : ℤ)
    (h : (lineLoop tor α β p q).Nullhomotopic) : (linePath tor α β p q).Homotopic (Path.refl _) := by
  apply (pathToCircle_nullhomotopic_iff _).mp
  rw [pathToCircle_linePath]
  exact h

theorem lineLoop_null_of_based (tor : C(Circle × Circle, X)) (α β : Circle) (p q : ℤ)
    (h : (linePath tor α β p q).Homotopic (Path.refl _)) : (lineLoop tor α β p q).Nullhomotopic := by
  rw [← pathToCircle_linePath]
  exact (pathToCircle_nullhomotopic_iff _).mpr h

/-- **Coordinate loops kill every line.** If both coordinate loops are null at every base, every line loop
of every slope is null. -/
theorem lineLoop_null_of_coords (tor : C(Circle × Circle, X))
    (hZ : ∀ α β : Circle, (lineLoop tor α β 1 0).Nullhomotopic)
    (hW : ∀ α β : Circle, (lineLoop tor α β 0 1).Nullhomotopic) (α β : Circle) (p q : ℤ) :
    (lineLoop tor α β p q).Nullhomotopic := by
  have hp : (lineLoop tor α β p 0).Nullhomotopic := by
    have := lineLoop_zsmul tor α β 1 0 p
    rw [mul_one, mul_zero] at this
    rw [this]
    exact (hZ α β).comp_left _
  have hq : (lineLoop tor α β 0 q).Nullhomotopic := by
    have := lineLoop_zsmul tor α β 0 1 q
    rw [mul_one, mul_zero] at this
    rw [this]
    exact (hW α β).comp_left _
  apply lineLoop_null_of_based
  apply Path.Homotopic.Quotient.eq.mp
  rw [Path.Homotopic.Quotient.eq.mpr (linePath_split tor α β p q), Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.eq.mpr (based_null_of_lineLoop tor α β p 0 hp),
    Path.Homotopic.Quotient.eq.mpr (based_null_of_lineLoop tor α β 0 q hq),
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]

/-- **The z-generator from the line relation.** If the `(-ε, 1)` line and the w-generator are null and
`ε² = 1`, the z-generator is null. -/
theorem zLoop_null_of_line (tor : C(Circle × Circle, X)) (α β : Circle) (ε : ℤ) (hε : ε * ε = 1)
    (hline : (lineLoop tor α β (-ε) 1).Nullhomotopic) (hW : (lineLoop tor α β 0 1).Nullhomotopic) :
    (lineLoop tor α β 1 0).Nullhomotopic := by
  have hB : (linePath tor α β (-ε) 0).Homotopic (Path.refl _) := by
    apply Path.Homotopic.Quotient.eq.mp
    have h := Path.Homotopic.Quotient.eq.mpr (linePath_split tor α β (-ε) 1)
    rw [Path.Homotopic.Quotient.eq.mpr (based_null_of_lineLoop tor α β _ _ hline),
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.mpr (based_null_of_lineLoop tor α β 0 1 hW),
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl] at h
    exact h.symm
  have hB' := lineLoop_null_of_based tor α β _ _ hB
  have := lineLoop_zsmul tor α β (-ε) 0 (-ε)
  rw [mul_zero, neg_mul_neg, hε] at this
  rw [this]
  exact hB'.comp_left _

end Split

/-! ### Every loop of a torus is homotopic to a line -/

section Classify

variable {X : Type*} [TopologicalSpace X]

instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

theorem phase_coe_add (a : ℝ) (n : ℤ) (t : ℝ) :
    phaseCoordinate ((a + n * t : ℝ) : loopCircle) = phaseCoordinate (a : loopCircle) * phaseCoordinate (t : loopCircle) ^ n := by
  rw [phaseCoordinate_real, phaseCoordinate_real, phaseCoordinate_real, ← Circle.exp_intCast_mul, ← Circle.exp_add]
  congr 1
  ring

/-- A continuous lift to `ℝ` of a loop in `Circle`, read through `phaseCoordinate`, with its winding. -/
theorem exists_circle_lift (g : C(loopCircle, Circle)) :
    ∃ f : C(I, ℝ), ∃ n : ℤ, (∀ t : I, phaseCoordinate ((f t : ℝ) : loopCircle) = g ((t : ℝ) : loopCircle)) ∧
      f 1 = f 0 + n := by
  let c : C(I, loopCircle) := ⟨fun t => phaseCoordinate.symm (g ((t : ℝ) : loopCircle)),
    phaseCoordinate.symm.continuous.comp (g.continuous.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp
      continuous_subtype_val))⟩
  obtain ⟨e, he⟩ := QuotientAddGroup.mk_surjective (c 0)
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let f := cov.liftPath c e he.symm
  have hf : ∀ t, ((f t : ℝ) : loopCircle) = c t := fun t => congrFun (cov.liftPath_lifts c e he.symm) t
  have h10 : ((f 1 : ℝ) : loopCircle) = ((f 0 : ℝ) : loopCircle) := by
    rw [hf, hf]
    change phaseCoordinate.symm (g (((1 : I) : ℝ) : loopCircle)) = phaseCoordinate.symm (g (((0 : I) : ℝ) : loopCircle))
    rw [coe_I1, coe_I0]
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp h10)
  refine ⟨f, -k, fun t => ?_, ?_⟩
  · rw [hf]
    exact Homeomorph.apply_symm_apply _ _
  · rw [zsmul_eq_mul, mul_one] at hk
    push_cast
    linarith

/-- The based loop of `tor ∘ γ`. -/
def loopPath {Y : Type*} [TopologicalSpace Y] (γ : C(loopCircle, Y)) : Path (γ 0) (γ 0) where
  toFun t := γ ((t : ℝ) : loopCircle)
  continuous_toFun := γ.continuous.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val)
  source' := by rw [coe_I0]
  target' := by rw [coe_I1]

theorem pathToCircle_loopPath {Y : Type*} [TopologicalSpace Y] (γ : C(loopCircle, Y)) :
    pathToCircle (loopPath γ) = γ := by
  ext θ
  obtain ⟨τ, rfl⟩ := unitInterval_to_loopCircle_surjective θ
  change pathToCircle (loopPath γ) ((τ : ℝ) : loopCircle) = _
  rw [pathToCircle_coe]
  rfl

theorem phase_one_pow (n : ℤ) : phaseCoordinate (((1 : ℝ)) : loopCircle) ^ n = 1 := by
  rw [phaseCoordinate_real, mul_one, Circle.exp_two_pi, one_zpow]

/-- **Classification.** Every loop of a torus is path-homotopic, at its own base, to a line loop. -/
theorem loopPath_homotopic_line (tor : C(Circle × Circle, X)) (γ : C(loopCircle, Circle × Circle)) :
    ∃ p q : ℤ, (loopPath (tor.comp γ)).Homotopic (linePath tor (γ 0).1 (γ 0).2 p q) := by
  obtain ⟨f₁, n₁, hf₁, h₁⟩ := exists_circle_lift ⟨fun θ => (γ θ).1, continuous_fst.comp γ.continuous⟩
  obtain ⟨f₂, n₂, hf₂, h₂⟩ := exists_circle_lift ⟨fun θ => (γ θ).2, continuous_snd.comp γ.continuous⟩
  have e₁ : phaseCoordinate ((f₁ 0 : ℝ) : loopCircle) = (γ 0).1 := by
    rw [hf₁]; change (γ (((0 : I) : ℝ) : loopCircle)).1 = _; rw [coe_I0]
  have e₂ : phaseCoordinate ((f₂ 0 : ℝ) : loopCircle) = (γ 0).2 := by
    rw [hf₂]; change (γ (((0 : I) : ℝ) : loopCircle)).2 = _; rw [coe_I0]
  let F : C(I × I, X) := ⟨fun z => tor
      (phaseCoordinate ((((1 - (z.1 : ℝ)) * f₁ z.2 + (z.1 : ℝ) * (f₁ 0 + n₁ * (z.2 : ℝ))) : ℝ) : loopCircle),
       phaseCoordinate ((((1 - (z.1 : ℝ)) * f₂ z.2 + (z.1 : ℝ) * (f₂ 0 + n₂ * (z.2 : ℝ))) : ℝ) : loopCircle)),
    tor.continuous.comp (by
      refine ((phaseCoordinate.continuous.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp ?_)).prodMk
        (phaseCoordinate.continuous.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp ?_)))
      · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (f₁.continuous.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))
      · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (f₂.continuous.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))))⟩
  refine ⟨n₁, n₂, ?_⟩
  have hsq := square_boundary_homotopic (loopPath (tor.comp γ)) (linePath tor (γ 0).1 (γ 0).2 n₁ n₂)
    (Path.refl _) (Path.refl _) F
    (fun t => by
      change tor (phaseCoordinate ((((1 - ((0 : I) : ℝ)) * f₁ t + ((0 : I) : ℝ) * _) : ℝ) : loopCircle),
        phaseCoordinate ((((1 - ((0 : I) : ℝ)) * f₂ t + ((0 : I) : ℝ) * _) : ℝ) : loopCircle)) =
        tor (γ ((t : ℝ) : loopCircle))
      simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      rw [hf₁, hf₂]
      rfl)
    (fun t => by
      change tor (phaseCoordinate ((((1 - ((1 : I) : ℝ)) * f₁ t + ((1 : I) : ℝ) * (f₁ 0 + n₁ * (t : ℝ))) : ℝ) : loopCircle),
        phaseCoordinate ((((1 - ((1 : I) : ℝ)) * f₂ t + ((1 : I) : ℝ) * (f₂ 0 + n₂ * (t : ℝ))) : ℝ) : loopCircle)) =
        tor ((γ 0).1 * phaseCoordinate ((t : ℝ) : loopCircle) ^ n₁, (γ 0).2 * phaseCoordinate ((t : ℝ) : loopCircle) ^ n₂)
      simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
      rw [phase_coe_add, phase_coe_add, e₁, e₂])
    (fun τ => by
      change tor (phaseCoordinate ((((1 - (τ : ℝ)) * f₁ 0 + (τ : ℝ) * (f₁ 0 + n₁ * ((0 : I) : ℝ))) : ℝ) : loopCircle),
        phaseCoordinate ((((1 - (τ : ℝ)) * f₂ 0 + (τ : ℝ) * (f₂ 0 + n₂ * ((0 : I) : ℝ))) : ℝ) : loopCircle)) =
        tor (γ 0)
      have a₁ : (1 - (τ : ℝ)) * f₁ 0 + (τ : ℝ) * (f₁ 0 + n₁ * ((0 : I) : ℝ)) = f₁ 0 := by simp; ring
      have a₂ : (1 - (τ : ℝ)) * f₂ 0 + (τ : ℝ) * (f₂ 0 + n₂ * ((0 : I) : ℝ)) = f₂ 0 := by simp; ring
      rw [a₁, a₂, e₁, e₂])
    (fun τ => by
      change tor (phaseCoordinate ((((1 - (τ : ℝ)) * f₁ 1 + (τ : ℝ) * (f₁ 0 + n₁ * ((1 : I) : ℝ))) : ℝ) : loopCircle),
        phaseCoordinate ((((1 - (τ : ℝ)) * f₂ 1 + (τ : ℝ) * (f₂ 0 + n₂ * ((1 : I) : ℝ))) : ℝ) : loopCircle)) =
        tor (γ 0)
      have a₁ : (1 - (τ : ℝ)) * f₁ 1 + (τ : ℝ) * (f₁ 0 + n₁ * ((1 : I) : ℝ)) = f₁ 0 + n₁ * 1 := by
        rw [h₁]; simp; ring
      have a₂ : (1 - (τ : ℝ)) * f₂ 1 + (τ : ℝ) * (f₂ 0 + n₂ * ((1 : I) : ℝ)) = f₂ 0 + n₂ * 1 := by
        rw [h₂]; simp; ring
      rw [a₁, a₂, phase_coe_add, phase_coe_add, phase_one_pow, phase_one_pow, mul_one, mul_one, e₁, e₂])
  apply Path.Homotopic.Quotient.eq.mp
  have h := Path.Homotopic.Quotient.eq.mpr hsq
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] at h
  exact h

/-- **All torus loops are null once every line loop is null.** -/
theorem torus_loops_null (tor : C(Circle × Circle, X))
    (hall : ∀ (α β : Circle) (p q : ℤ), (lineLoop tor α β p q).Nullhomotopic) (γ : C(loopCircle, Circle × Circle)) :
    (tor.comp γ).Nullhomotopic := by
  obtain ⟨p, q, h⟩ := loopPath_homotopic_line tor γ
  rw [← pathToCircle_loopPath (tor.comp γ)]
  apply (pathToCircle_nullhomotopic_iff _).mpr
  exact h.trans (based_null_of_lineLoop tor _ _ p q (hall _ _ p q))

/-- The image of a based loop. -/
theorem pathToCircle_map (tor : C(Circle × Circle, X)) {x : Circle × Circle} (p : Path x x) :
    pathToCircle (p.map tor.continuous) = tor.comp (pathToCircle p) := by
  ext θ
  obtain ⟨τ, rfl⟩ := unitInterval_to_loopCircle_surjective θ
  change pathToCircle (p.map tor.continuous) ((τ : ℝ) : loopCircle) = tor (pathToCircle p ((τ : ℝ) : loopCircle))
  rw [pathToCircle_coe, pathToCircle_coe]
  rfl

/-- **Free and based forms agree.** All free loops of the torus map to null loops iff every based loop maps
to a loop path-homotopic to the constant. -/
theorem free_iff_based (tor : C(Circle × Circle, X)) :
    (∀ γ : C(loopCircle, Circle × Circle), (tor.comp γ).Nullhomotopic) ↔
      ∀ (x : Circle × Circle) (p : Path x x), (p.map tor.continuous).Homotopic (Path.refl _) := by
  constructor
  · intro h x p
    apply (pathToCircle_nullhomotopic_iff _).mp
    rw [pathToCircle_map]
    exact h _
  · intro h γ
    have hb := h (γ 0) (loopPath γ)
    have hn := (pathToCircle_nullhomotopic_iff _).mpr hb
    rwa [pathToCircle_map, pathToCircle_loopPath] at hn

end Classify

end Poincare4D.DistinguishedTorus
