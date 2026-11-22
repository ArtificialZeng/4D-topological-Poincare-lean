import ActualWhiteheadPeripheralLoops
import ActualWhiteheadPeripheralWindingTools

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum
open Real Topology
open scoped unitInterval
open BingShrinking.Whitehead (locθ₀)

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

def angleWindingHom (x : Real.Angle) : FundamentalGroup Real.Angle x →* Multiplicative ℤ :=
  (AddCircle.windingNumberIso x).toMonoidHom

theorem angleWindingHom_injective (x : Real.Angle) :
    Function.Injective (angleWindingHom x) :=
  (AddCircle.windingNumberIso x).injective

theorem angleWindingHom_fromPath {x : Real.Angle} (p : Path x x) :
    angleWindingHom x (FundamentalGroup.fromPath ⟦p⟧) = Multiplicative.ofAdd (angularLoopWinding p) := rfl

theorem fundamentalGroup_map_comp_apply {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X,Y)) (g : C(Y,Z)) (x : X) (a : FundamentalGroup X x) :
    FundamentalGroup.map (g.comp f) x a =
      FundamentalGroup.map g (f x) (FundamentalGroup.map f x a) := by
  obtain ⟨p,hp⟩ := Quotient.mk_surjective a.toPath
  have he : FundamentalGroup.fromPath ⟦p⟧ = a := by rw [hp]
  rw [← he]
  change FundamentalGroup.fromPath ⟦p.map (g.comp f).continuous⟧ =
    FundamentalGroup.fromPath ⟦(p.map f.continuous).map g.continuous⟧
  exact congrArg (fun h => FundamentalGroup.fromPath ⟦h⟧) (Path.map_map p f.continuous g.continuous).symm

def firstPhaseWind (q : Real.Angle × Real.Angle) :
    FundamentalGroup (Real.Angle × Real.Angle) q →* Multiplicative ℤ :=
  (angleWindingHom q.1).comp (FundamentalGroup.map ContinuousMap.fst q)

def secondPhaseWind (q : Real.Angle × Real.Angle) :
    FundamentalGroup (Real.Angle × Real.Angle) q →* Multiplicative ℤ :=
  (angleWindingHom q.2).comp (FundamentalGroup.map ContinuousMap.snd q)

private def jointPhaseWind (q : Real.Angle × Real.Angle) :
    FundamentalGroup (Real.Angle × Real.Angle) q →* (Multiplicative ℤ × Multiplicative ℤ) :=
  (firstPhaseWind q).prod (secondPhaseWind q)

private def product_path_homotopy {q : Real.Angle × Real.Angle} (p : Path q q)
    (h₁ : (p.map continuous_fst).Homotopy (.refl q.1))
    (h₂ : (p.map continuous_snd).Homotopy (.refl q.2)) : p.Homotopy (.refl q) where
  toContinuousMap := h₁.toContinuousMap.prodMk h₂.toContinuousMap
  map_zero_left t := Prod.ext (h₁.map_zero_left t) (h₂.map_zero_left t)
  map_one_left t := Prod.ext (h₁.map_one_left t) (h₂.map_one_left t)
  prop' s t ht := Prod.ext (h₁.prop' s t ht) (h₂.prop' s t ht)

private theorem jointPhaseWind_injective (q : Real.Angle × Real.Angle) :
    Function.Injective (jointPhaseWind q) := by
  apply (injective_iff_map_eq_one _).mpr
  intro a ha
  have h₁ : firstPhaseWind q a = 1 := congrArg Prod.fst ha
  have h₂ : secondPhaseWind q a = 1 := congrArg Prod.snd ha
  have he₁ : FundamentalGroup.map ContinuousMap.fst q a = 1 := by
    apply angleWindingHom_injective q.1
    exact h₁.trans (map_one (angleWindingHom q.1)).symm
  have he₂ : FundamentalGroup.map ContinuousMap.snd q a = 1 := by
    apply angleWindingHom_injective q.2
    exact h₂.trans (map_one (angleWindingHom q.2)).symm
  obtain ⟨p,hp⟩ := Quotient.mk_surjective a.toPath
  have he : FundamentalGroup.fromPath ⟦p⟧ = a := by rw [hp]
  rw [← he] at he₁ he₂ ⊢
  have hp₁ := congrArg FundamentalGroup.toPath he₁
  have hp₂ := congrArg FundamentalGroup.toPath he₂
  change ⟦p.map continuous_fst⟧ = ⟦Path.refl q.1⟧ at hp₁
  change ⟦p.map continuous_snd⟧ = ⟦Path.refl q.2⟧ at hp₂
  obtain ⟨hp₁⟩ := Quotient.exact hp₁
  obtain ⟨hp₂⟩ := Quotient.exact hp₂
  exact congrArg FundamentalGroup.fromPath
    (Quotient.sound (show p.Homotopic (.refl q) from ⟨product_path_homotopy p hp₁ hp₂⟩))

abbrev innerLongitudeClass : FundamentalGroup (Real.Angle × Real.Angle) innerPeripheralPhaseBase :=
  FundamentalGroup.fromPath ⟦innerLongitudeGenerator⟧

abbrev innerMeridianClass : FundamentalGroup (Real.Angle × Real.Angle) innerPeripheralPhaseBase :=
  FundamentalGroup.fromPath ⟦innerMeridianGenerator⟧

private theorem longitude_phase_winding :
    angularLoopWinding (innerLongitudeGenerator.map continuous_fst) = 1 := by
  let f : C(unitInterval,ℝ) := ⟨fun t => locθ₀.toReal + 2 * π * (t : ℝ),
    continuous_const.add (continuous_const.mul continuous_subtype_val)⟩
  have hf : ((↑) : ℝ → Real.Angle) ∘ f = innerLongitudeGenerator.map continuous_fst := by
    funext t
    change ((locθ₀.toReal + 2 * π * (t : ℝ) : ℝ) : Real.Angle) = commonLongitudePhase t
    rw [Real.Angle.coe_add,Real.Angle.coe_toReal]
    rfl
  have hne : (2 * π : ℝ) ≠ 0 := by positivity
  apply Int.cast_injective (α := ℝ)
  refine (AddCircle.windingNumber_eq_div _ f hf).trans ?_
  change (f 1 - f 0) / (2 * π) = _
  have h : f 1 - f 0 = 2 * π := by
    change (locθ₀.toReal + 2 * π * 1) - (locθ₀.toReal + 2 * π * 0) = _
    ring
  rw [h,div_self hne]
  norm_num

private theorem meridian_phase_winding :
    angularLoopWinding (innerMeridianGenerator.map continuous_snd) = 1 := by
  let f : C(unitInterval,ℝ) := ⟨meridianRealPhase,continuous_meridianRealPhase⟩
  have hf : ((↑) : ℝ → Real.Angle) ∘ f = innerMeridianGenerator.map continuous_snd := rfl
  have hne : (2 * π : ℝ) ≠ 0 := by positivity
  apply Int.cast_injective (α := ℝ)
  refine (AddCircle.windingNumber_eq_div _ f hf).trans ?_
  change (meridianRealPhase 1 - meridianRealPhase 0) / (2 * π) = _
  have h : meridianRealPhase 1 - meridianRealPhase 0 = 2 * π := by simp [meridianRealPhase]
  rw [h,div_self hne]
  norm_num

private theorem longitude_const_winding :
    angularLoopWinding (innerLongitudeGenerator.map continuous_snd) = 0 :=
  (angularLoopWinding_eq_of_pointwise (b := Path.refl (meridianPhase 0)) (fun _ => rfl)).trans
    (angularLoopWinding_const _)

private theorem meridian_const_winding :
    angularLoopWinding (innerMeridianGenerator.map continuous_fst) = 0 :=
  (angularLoopWinding_eq_of_pointwise (b := Path.refl locθ₀) (fun _ => rfl)).trans
    (angularLoopWinding_const _)

private theorem firstPhaseWind_longitude :
    firstPhaseWind innerPeripheralPhaseBase innerLongitudeClass = Multiplicative.ofAdd 1 := by
  change Multiplicative.ofAdd (angularLoopWinding (innerLongitudeGenerator.map continuous_fst)) = _
  rw [longitude_phase_winding]

private theorem firstPhaseWind_meridian :
    firstPhaseWind innerPeripheralPhaseBase innerMeridianClass = 1 := by
  change Multiplicative.ofAdd (angularLoopWinding (innerMeridianGenerator.map continuous_fst)) = _
  rw [meridian_const_winding]
  rfl

private theorem secondPhaseWind_longitude :
    secondPhaseWind innerPeripheralPhaseBase innerLongitudeClass = 1 := by
  change Multiplicative.ofAdd (angularLoopWinding (innerLongitudeGenerator.map continuous_snd)) = _
  rw [longitude_const_winding]
  rfl

private theorem secondPhaseWind_meridian :
    secondPhaseWind innerPeripheralPhaseBase innerMeridianClass = Multiplicative.ofAdd 1 := by
  change Multiplicative.ofAdd (angularLoopWinding (innerMeridianGenerator.map continuous_snd)) = _
  rw [meridian_phase_winding]

theorem multiplicative_int_zpow (k n : ℤ) :
    (Multiplicative.ofAdd k) ^ n = Multiplicative.ofAdd (n * k) := by
  change n • k = n * k
  exact Int.zsmul_eq_mul n k

/-- The original marked longitude and meridian generate the entire
fundamental group of the actual phase torus at their common base. -/
theorem innerPeripheral_generators (a : FundamentalGroup (Real.Angle × Real.Angle) innerPeripheralPhaseBase) :
    a = innerLongitudeClass ^ (firstPhaseWind innerPeripheralPhaseBase a).toAdd *
      innerMeridianClass ^ (secondPhaseWind innerPeripheralPhaseBase a).toAdd := by
  apply jointPhaseWind_injective innerPeripheralPhaseBase
  apply Prod.ext
  · change (firstPhaseWind innerPeripheralPhaseBase) a = (firstPhaseWind innerPeripheralPhaseBase) _
    rw [map_mul,map_zpow,map_zpow,firstPhaseWind_longitude,firstPhaseWind_meridian,
      one_zpow,mul_one,multiplicative_int_zpow,mul_one]
    rfl
  · change (secondPhaseWind innerPeripheralPhaseBase) a = (secondPhaseWind innerPeripheralPhaseBase) _
    rw [map_mul,map_zpow,map_zpow,secondPhaseWind_longitude,secondPhaseWind_meridian,
      one_zpow,one_mul,multiplicative_int_zpow,mul_one]
    rfl

end Poincare4D.ActualDesignDatum
