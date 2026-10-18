import Poincare4D.PuncturedNormalWinding
import Poincare4D.CircleGeneratorIndex
import DifferentialGeometry.Topology.FundamentalGroup.Product
import DifferentialGeometry.Topology.FundamentalGroup.HomotopyEquiv
import Mathlib.Analysis.Convex.Contractible

/-! Actual meridian generators in the open normal models for a regular
surface point and a transverse double point. These are local complements;
global normal generation still requires the complement-cover argument. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.CoreReembedding.NormalCrossingMeridians

open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology FramingInvariant FiniteOuterTorusTwist

abbrev PuncturedDisk (r : ℝ) := {w : ball (0 : ℂ) r // (w : ℂ) ≠ 0}
abbrev Radius (r : ℝ) := Ioo (0 : ℝ) r

def normalPhase (r : ℝ) : C(PuncturedDisk r, Circle) where
  toFun w := phase (w.val : ℂ) w.property
  continuous_toFun := by
    let v : PuncturedDisk r → ℂ := fun w => (w.val : ℂ)
    have hv : Continuous v := continuous_subtype_val.comp continuous_subtype_val
    apply Continuous.subtype_mk
    exact hv.div (Complex.continuous_ofReal.comp hv.norm)
      (fun w => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr w.property))

def polarCoordinates (r : ℝ) : PuncturedDisk r ≃ₜ (Radius r × Circle) where
  toFun w := (⟨‖(w.val : ℂ)‖, norm_pos_iff.mpr w.property,
    mem_ball_zero_iff.mp w.val.property⟩, normalPhase r w)
  invFun p := ⟨⟨(p.1.val : ℂ) * (p.2 : ℂ), by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos p.1.property.1, Circle.norm_coe, mul_one]
    exact p.1.property.2⟩,
    mul_ne_zero (Complex.ofReal_ne_zero.mpr p.1.property.1.ne') p.2.coe_ne_zero⟩
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    change (‖(w.val : ℂ)‖ : ℂ) * ((w.val : ℂ) / (‖(w.val : ℂ)‖ : ℂ)) = (w.val : ℂ)
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr w.property))
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos p.1.property.1,
        Circle.norm_coe, mul_one]
    · apply Subtype.ext
      change ((p.1.val : ℂ) * (p.2 : ℂ)) / (‖(p.1.val : ℂ) * (p.2 : ℂ)‖ : ℂ) = (p.2 : ℂ)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos p.1.property.1,
        Circle.norm_coe, mul_one]
      exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr p.1.property.1.ne')
  continuous_toFun :=
    (((continuous_subtype_val.comp continuous_subtype_val).norm).subtype_mk _).prodMk
      (normalPhase r).continuous
  continuous_invFun :=
    (((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _).subtype_mk _

def coordinates (r : ℝ) : PuncturedDisk r ≃ₜ (loopCircle × Radius r) :=
  (polarCoordinates r).trans
    (((Homeomorph.refl _).prodCongr phaseCoordinate.symm).trans (Homeomorph.prodComm _ _))

def meridian {r : ℝ} (a : Radius r) : C(loopCircle, PuncturedDisk r) :=
  ((coordinates r).symm : C(loopCircle × Radius r, PuncturedDisk r)).comp
    ((ContinuousMap.id _).prodMk (ContinuousMap.const _ a))

theorem meridian_formula {r : ℝ} (a : Radius r) (z : loopCircle) :
    ((meridian a z).val : ℂ) = (a.val : ℂ) * (phaseCoordinate z : ℂ) := rfl

theorem meridian_zero {r : ℝ} (a : Radius r) :
    ((meridian a 0).val : ℂ) = (a.val : ℂ) := by
  rw [meridian_formula]
  simp [phaseCoordinate, AddCircle.homeomorphCircle_apply]

theorem bijective_slice_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace Y] (x : X) (y : Y) :
    Function.Bijective
      (FundamentalGroup.map ((ContinuousMap.id X).prodMk (ContinuousMap.const X y)) x) := by
  let f := (ContinuousMap.id X).prodMk (ContinuousMap.const X y)
  have hm (g : FundamentalGroup X x) :
      fundamentalGroupProdEquiv x y (FundamentalGroup.map f x g) = (g, 1) := by
    rcases g with ⟨g⟩
    induction g using Path.Homotopic.Quotient.ind with
    | mk p =>
      apply Prod.ext
      · rfl
      · exact Subsingleton.elim _ _
  constructor
  · intro a b hab
    have he := congrArg (fun g => (fundamentalGroupProdEquiv x y g).1) hab
    change (fundamentalGroupProdEquiv x y (FundamentalGroup.map f x a)).1 =
      (fundamentalGroupProdEquiv x y (FundamentalGroup.map f x b)).1 at he
    simpa only [hm] using he
  · intro g
    refine ⟨(fundamentalGroupProdEquiv x y g).1, ?_⟩
    apply (fundamentalGroupProdEquiv x y).injective
    rw [hm]
    exact Prod.ext rfl (Subsingleton.elim _ _)

/-- Inclusion of the actual positive normal circle induces an isomorphism. -/
theorem bijective_meridian_map {r : ℝ} (a : Radius r) :
    Function.Bijective (FundamentalGroup.map (meridian a) 0) := by
  let : ContractibleSpace (Radius r) := (convex_Ioo (0 : ℝ) r).contractibleSpace ⟨a, a.property⟩
  let s := (ContinuousMap.id loopCircle).prodMk (ContinuousMap.const loopCircle a)
  let e := (coordinates r).symm
  have hs := bijective_slice_map (0 : loopCircle) a
  have he := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    e.toHomotopyEquiv (0, a) (e (0, a)) rfl
  have heq : FundamentalGroup.mapOfEq (e : C(loopCircle × Radius r, PuncturedDisk r))
      (rfl : e (0, a) = e (0, a)) = FundamentalGroup.map
        (e : C(loopCircle × Radius r, PuncturedDisk r)) (0, a) := by
    ext u
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  change Function.Bijective (FundamentalGroup.mapOfEq
    (e : C(loopCircle × Radius r, PuncturedDisk r)) (rfl : e (0, a) = e (0, a))) at he
  rw [heq] at he
  have hc : FundamentalGroup.map (meridian a) 0 =
      (FundamentalGroup.map (e : C(loopCircle × Radius r, PuncturedDisk r)) (0, a)).comp
        (FundamentalGroup.map s 0) := by
    ext g
    rcases g with ⟨g⟩
    induction g using Path.Homotopic.Quotient.ind with
    | mk p => rfl
  rw [hc]
  exact he.comp hs

def circleGenerator : FundamentalGroup loopCircle 0 :=
  FundamentalGroup.fromPath ⟦TwoKinkFundamentalGroup.standardCircleLoop⟧

theorem circle_generated (g : FundamentalGroup loopCircle 0) :
    ∃ n : ℤ, g = circleGenerator ^ n := by
  refine ⟨(fundamentalGroupUnitAddCircleEquivInt g).toAdd, ?_⟩
  apply fundamentalGroupUnitAddCircleEquivInt.injective
  rw [map_zpow]
  change fundamentalGroupUnitAddCircleEquivInt g =
    (fundamentalGroupUnitAddCircleEquivInt
      (FundamentalGroup.fromPath ⟦TwoKinkFundamentalGroup.standardCircleLoop⟧)) ^ _
  rw [TwoKinkFundamentalGroup.standardCircleLoop_index]
  apply Multiplicative.ext
  change (fundamentalGroupUnitAddCircleEquivInt g).toAdd =
    (fundamentalGroupUnitAddCircleEquivInt g).toAdd • (1 : ℤ)
  simp

def meridianClass {r : ℝ} (a : Radius r) : FundamentalGroup (PuncturedDisk r) (meridian a 0) :=
  FundamentalGroup.map (meridian a) 0 circleGenerator

theorem normal_complement_generated {r : ℝ} (a : Radius r)
    (g : FundamentalGroup (PuncturedDisk r) (meridian a 0)) :
    ∃ n : ℤ, g = meridianClass a ^ n := by
  obtain ⟨b, rfl⟩ := (bijective_meridian_map a).surjective g
  obtain ⟨n, rfl⟩ := circle_generated b
  exact ⟨n, map_zpow _ _ _⟩

def firstMeridian {r : ℝ} (a b : Radius r) : C(loopCircle, PuncturedDisk r × PuncturedDisk r) :=
  (meridian a).prodMk (ContinuousMap.const _ (meridian b 0))

def secondMeridian {r : ℝ} (a b : Radius r) : C(loopCircle, PuncturedDisk r × PuncturedDisk r) :=
  (ContinuousMap.const _ (meridian a 0)).prodMk (meridian b)

def firstClass {r : ℝ} (a b : Radius r) :
    FundamentalGroup (PuncturedDisk r × PuncturedDisk r) (meridian a 0, meridian b 0) :=
  FundamentalGroup.map (firstMeridian a b) 0 circleGenerator

def secondClass {r : ℝ} (a b : Radius r) :
    FundamentalGroup (PuncturedDisk r × PuncturedDisk r) (meridian a 0, meridian b 0) :=
  FundamentalGroup.map (secondMeridian a b) 0 circleGenerator

theorem product_firstClass {r : ℝ} (a b : Radius r) :
    fundamentalGroupProdEquiv (meridian a 0) (meridian b 0) (firstClass a b) =
      (meridianClass a, 1) := by
  apply Prod.ext
  · rfl
  · apply CategoryTheory.End.ext
    apply congrArg Path.Homotopic.Quotient.mk
    ext t
    rfl

theorem product_secondClass {r : ℝ} (a b : Radius r) :
    fundamentalGroupProdEquiv (meridian a 0) (meridian b 0) (secondClass a b) =
      (1, meridianClass b) := by
  apply Prod.ext
  · apply CategoryTheory.End.ext
    apply congrArg Path.Homotopic.Quotient.mk
    ext t
    rfl
  · rfl

/-- The actual two once-around normal circles generate the entire
transverse-double-point complement group; generation is proved. -/
theorem crossing_complement_generated {r : ℝ} (a b : Radius r)
    (g : FundamentalGroup (PuncturedDisk r × PuncturedDisk r) (meridian a 0, meridian b 0)) :
    ∃ n m : ℤ, g = firstClass a b ^ n * secondClass a b ^ m := by
  let e := fundamentalGroupProdEquiv (meridian a 0) (meridian b 0)
  obtain ⟨n, hn⟩ := normal_complement_generated a (e g).1
  obtain ⟨m, hm⟩ := normal_complement_generated b (e g).2
  refine ⟨n, m, e.injective ?_⟩
  rw [map_mul, map_zpow, map_zpow]
  change e g = (fundamentalGroupProdEquiv _ _ (firstClass a b)) ^ n *
    (fundamentalGroupProdEquiv _ _ (secondClass a b)) ^ m
  rw [product_firstClass, product_secondClass]
  apply Prod.ext
  · simpa using hn
  · simpa using hm

/-- The double-point complement is literally the open bidisk minus its
two coordinate sheets, expressed as a subtype of the ambient four-space. -/
abbrev CrossingComplement (r : ℝ) :=
  {p : ℂ × ℂ // ‖p.1‖ < r ∧ ‖p.2‖ < r ∧ p.1 ≠ 0 ∧ p.2 ≠ 0}

def crossingCoordinates (r : ℝ) : CrossingComplement r ≃ₜ PuncturedDisk r × PuncturedDisk r where
  toFun p := (⟨⟨p.val.1, mem_ball_zero_iff.mpr p.property.1⟩, p.property.2.2.1⟩,
    ⟨⟨p.val.2, mem_ball_zero_iff.mpr p.property.2.1⟩, p.property.2.2.2⟩)
  invFun p := ⟨((p.1.val : ℂ), (p.2.val : ℂ)),
    mem_ball_zero_iff.mp p.1.val.property, mem_ball_zero_iff.mp p.2.val.property,
    p.1.property, p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def regularMeridian {r : ℝ} (hr : 0 < r) (a : Radius r) :
    C(loopCircle, ball (0 : ℂ) r × PuncturedDisk r) :=
  (ContinuousMap.const _ ⟨0, by simpa⟩).prodMk (meridian a)

def regularClass {r : ℝ} (hr : 0 < r) (a : Radius r) :
    FundamentalGroup (ball (0 : ℂ) r × PuncturedDisk r) (regularMeridian hr a 0) :=
  FundamentalGroup.map (regularMeridian hr a) 0 circleGenerator

theorem regular_complement_generated {r : ℝ} (hr : 0 < r) (a : Radius r)
    (g : FundamentalGroup (ball (0 : ℂ) r × PuncturedDisk r) (regularMeridian hr a 0)) :
    ∃ n : ℤ, g = regularClass hr a ^ n := by
  let : ContractibleSpace (ball (0 : ℂ) r) := (convex_ball (0 : ℂ) r).contractibleSpace
    ⟨0, by simpa⟩
  let e := fundamentalGroupProdRightEquivOfSimplyConnected
    (⟨0, by simpa⟩ : ball (0 : ℂ) r) (meridian a 0)
  have he : e (regularClass hr a) = meridianClass a := rfl
  obtain ⟨n, hn⟩ := normal_complement_generated a (e g)
  refine ⟨n, e.injective ?_⟩
  rw [map_zpow, he]
  exact hn

/-- The same calculation for a genuine tubular neighborhood with any
simply connected base, including a closed proper disk. -/
theorem product_right_generated {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    (x : X) {r : ℝ} (a : Radius r)
    (g : FundamentalGroup (X × PuncturedDisk r) (x, meridian a 0)) :
    ∃ n : ℤ, g =
      (FundamentalGroup.map ((ContinuousMap.const _ x).prodMk (meridian a)) 0 circleGenerator) ^ n := by
  let e := fundamentalGroupProdRightEquivOfSimplyConnected x (meridian a 0)
  have he : e (FundamentalGroup.map
      ((ContinuousMap.const _ x).prodMk (meridian a)) 0 circleGenerator) = meridianClass a := rfl
  obtain ⟨n, hn⟩ := normal_complement_generated a (e g)
  refine ⟨n, e.injective ?_⟩
  rw [map_zpow, he]
  exact hn

end Poincare4D.CoreReembedding.NormalCrossingMeridians
