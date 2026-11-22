import B2CHalfBirthBox

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Topology
namespace Poincare4D.B2S.HalfBirth
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def coordinateEquiv : (Base × ℝ) ≃ₗ[ℝ] E5 where
  toFun x := Fin.cons (x.1 0) (Fin.cons (x.2-x.1 0) (fun i : Fin 3 => x.1 i.succ))
  invFun y := (WithLp.toLp 2 (Fin.cons (y 0) (fun i : Fin 3 => y i.succ.succ)),y 0+y 1)
  left_inv := by
    intro x
    apply Prod.ext
    · ext i
      exact Fin.cases rfl (fun _ => rfl) i
    · change x.1 0 + (x.2-x.1 0) = x.2
      ring
  right_inv := by
    intro y
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => rfl) j) i
    · rfl
    · change y 0+y 1-y 0 = y 1
      ring
  map_add' := by
    intro x y
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => rfl) j) i
    · rfl
    · change x.2+y.2-(x.1 0+y.1 0) = x.2-x.1 0+(y.2-y.1 0)
      ring
  map_smul' := by
    intro t x
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => rfl) j) i
    · rfl
    · change t*x.2-t*x.1 0 = t*(x.2-x.1 0)
      ring

def coordinates : (Base × ℝ) ≃L[ℝ] E5 := coordinateEquiv.toContinuousLinearEquiv

def shift : Base × ℝ := (writeBase (1/2) 0,0)

def readBirth (x : HW) : E5 := coordinates ((x.val.1,(x.val.2:ℝ))-shift)

@[simp] theorem readBirth_zero (x : HW) : readBirth x 0 = baseHeight x-1/2 := by
  rfl

@[simp] theorem readBirth_one (x : HW) : readBirth x 1 = (x.val.2:ℝ)-(baseHeight x-1/2) := by
  change (x.val.2:ℝ)-0-(x.val.1 0 - 1/2) = (x.val.2:ℝ)-(x.val.1 0-1/2)
  rw [sub_zero]

@[simp] theorem readBirth_read (x : HW) (i : Fin 3) : readBirth x i.succ.succ = read x i := by
  change x.val.1 i.succ - 0 = x.val.1 i.succ
  rw [sub_zero]

def readProduct (x : HX) : Base × ℝ := (x.1,(x.2:ℝ))

theorem readProduct_smooth : ContMDiff nativeModel 𝓘(ℝ,Base×ℝ) ∞ readProduct := by
  have h : ContMDiff (𝓡∂ 1) 𝓘(ℝ,ℝ) ∞ (Subtype.val : unitInterval → ℝ) :=
    contMDiff_subtypeVal_Icc
  have h₁ : ContMDiff nativeModel 𝓘(ℝ,Base) ∞ (Prod.fst : HX → Base) :=
    contMDiff_fst
  have h₂ : ContMDiff nativeModel (𝓡∂ 1) ∞ (Prod.snd : HX → unitInterval) :=
    contMDiff_snd
  exact h₁.prodMk_space (h.comp h₂)

def affineRead (z : Base × ℝ) : E5 := coordinates (z-shift)

theorem affineRead_smooth : ContDiff ℝ ∞ affineRead :=
  coordinates.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)

theorem readBirth_smooth : ContMDiff nativeModel 𝓘(ℝ,E5) ∞ readBirth :=
  affineRead_smooth.contMDiff.comp (readProduct_smooth.comp val_smooth)

end Poincare4D.B2S.HalfBirth
