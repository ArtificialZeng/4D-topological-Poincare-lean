import NativeInteriorCharts
import NativeInteriorRegularity

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeInteriorPair
open DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open NativeCriticalAttachment ProperMorseHandleAttachment ProperMorseSlabCrossing ProperJointHandles
open CommonEndCutProducer ProperCobordism AllStrataCommonCut HCCommonEndCutContract
open ActualJointRoundingContract ActualCompactCollarScaleContract EndRoundingSameCut
open ActualBoundedEndPair EndLocalRounding ActualEndRoundingPatch ActualInteriorMorseCorrection

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
variable {F : JointFamily U g f₀ f₁ u v N} {c η : ℝ} (A : JointRoundings F c η)

def interiorInitialValue (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (x : CappedCylinder (U:Set P)) : ℝ :=
  g x+interiorCorrection (D:=A.DI p) (q:=A.qI p) (x,0)

theorem nativeInterior_original_value (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (y : interiorBall A p) :
    g (nativeInteriorPoint A p y)=morseNormalForm (F.interior.hk p.val) c y.1 := by
  have h := (A.DI p).normalForm_on y.1 (y.2.trans (A.qI p).R₂_le)
  exact h.trans (congrArg (fun a : ℝ => morseNormalForm (F.interior.hk p.val) a y.1) p.property)

/-- The closed physical region includes the outer seam.  Its formula follows
from the existing rounded-function definition on the inner closed ball and
its already-proved unchanged formula outside it. -/
theorem nativeInterior_rounded_value (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (y : interiorBall A p) :
    morseRoundedFunction (F.interior.hk p.val) (g p.val.val)
      (A.qI p).ε (A.qI p).r (A.qI p).δ (A.qI p).R₀ (A.qI p).R₁ (A.DI p)
      (nativeInteriorPoint A p y) =
    modelRoundedFunction (F.interior.hk p.val) c (A.qI p).ε (A.qI p).r
      (A.qI p).δ (A.qI p).R₀ (A.qI p).R₁ y.1 := by
  have hl := (A.DI p).χ.left_inv (interiorBall_source A p y)
  by_cases hy : morseNorm 5 y.1≤(A.qI p).R₁
  · rw [morseRoundedFunction_eq_model_of_mem_closedBall _ _ _ _ _ _ _ _
      (show nativeInteriorPoint A p y∈(A.DI p).χ '' {z | morseNorm 5 z≤(A.qI p).R₁}
        from ⟨y.1,hy,rfl⟩)]
    change modelRoundedFunction _ _ _ _ _ _ _ ((A.DI p).χ.symm ((A.DI p).χ y.1))=_
    rw [hl]
    exact congrArg (fun a : ℝ => modelRoundedFunction (F.interior.hk p.val) a
      (A.qI p).ε (A.qI p).r (A.qI p).δ (A.qI p).R₀ (A.qI p).R₁ y.1) p.property
  · have hout : nativeInteriorPoint A p y∉(A.DI p).χ '' {z | morseNorm 5 z≤(A.qI p).R₁} := by
      rintro ⟨z,hz,he⟩
      have hs := (A.DI p).closedBall_subset_source z (hz.trans ((A.qI p).R₁_R₂.le.trans (A.qI p).R₂_le))
      have heq := (A.DI p).χ.injOn hs (interiorBall_source A p y) he
      exact hy (heq ▸ hz)
    rw [morseRoundedFunction_eq_f_add_eps_of_not_mem_closedBall _ _ _ _ _ _ _ _ hout,
      modelRoundedFunction_eq_morse_add_eps_of_norm_ge _ _ _ _ _ _ _
        (A.qI p).R₀_R₁ (A.qI p).R₀_nonneg (not_le.mp hy).le,
      nativeInterior_original_value A p y]

theorem nativeInterior_initial_value (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (y : interiorBall A p) :
    interiorInitialValue A p (nativeInteriorPoint A p y)-c+(A.qI p).ε =
      modelSublevelFamily (F.interior.hk p.val) c (A.qI p).ε (A.qI p).r
        (A.qI p).δ (A.qI p).R₀ (A.qI p).R₁ 0 y.1 := by
  dsimp only [interiorInitialValue,interiorCorrection,morseSublevelIsotopyFamily,
    modelSublevelFamily]
  rw [nativeInterior_rounded_value]
  ring

theorem nativeInterior_lower_iff (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (y : interiorBall A p) :
    (y.1,0)∈lowerCone (F.interior.hk p.val) c (interiorCut A p).δ ↔
      g (nativeInteriorPoint A p y)≤c-A.b/4 := by
  rw [nativeInterior_original_value A p y]
  have hd : (interiorCut A p).δ=A.b/4 := (A.cut.δ_eq _).trans A.cut_eq
  simp only [lowerCone,mem_ofPred_eq,le_refl,add_zero,true_and,hd]

theorem nativeInterior_initial_iff (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (y : interiorBall A p) :
    (y.1,0)∈initialCone (F.interior.hk p.val) c (A.qI p).ε (A.qI p).r
      (A.qI p).δ (A.qI p).R₀ (A.qI p).R₁ ↔
    interiorInitialValue A p (nativeInteriorPoint A p y)≤c-A.b/4 := by
  simp only [initialCone,mem_ofPred_eq,le_refl,true_and,endFamily_boundary]
  rw [←nativeInterior_initial_value A p y,(A.ratiosI p).1]
  constructor <;> intro h <;> linarith

end Poincare4D.ActualNativeInteriorPair
