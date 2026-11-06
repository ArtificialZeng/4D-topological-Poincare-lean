import DesignDatumTarget

/-!
# CL-ACTUAL-DESIGN-DATUM: proofs (standardness lane, leaf S4b)

* `childPoint sign k b = targetBlock k (phaseDiskHomeomorph (innerPhaseExtension sign k) (cofaceParam 1 b))`. Its
  normal coordinate has norm `normalRadius` (`phase_norm`, `cofaceParam_normal`), so it lies in the coattaching part,
  and `childChart sign k` is its coface parameter.
* The chart is a closed embedding: continuous and injective on the compact `Parameters`, with `targetBlock`,
  `phaseDiskHomeomorph` and `cofaceParam` injective.
* Distinct children have disjoint images (`disjoint_targetBlocks`). The images lie in the open solid torus
  (`block_base_lt`).
* `stdPattern sign k = childChart sign k ∘ signedTubeParam₀ (sign k xor true) ∘ parameterGauge true (sign k)` holds by
  the definitions of `patternStd`, `multiTarget` and `ActualBoundaryPsi.target`. The gauge is an involution, hence
  onto.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualDesignDatum

open Set Topology Function
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualFilledCutBallBoundary
open Poincare4D.CassonDesignRealization.ArbitraryFinite
open Poincare4D.ActualMultiChildFramed
open Poincare4D.ActualDepthDesign
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

/-- **The prototype tube, literally.** -/
theorem prototypeTube_holds : prototypeTubeTarget := ⟨fun _ => rfl, fun _ => rfl⟩

section Chart

variable {n : ℕ} (sign : Fin n → Bool)

/-- The block point of child `k` over a model parameter. -/
def childPoint (k : Fin n) (b : Parameters) : CompactHandle n :=
  targetBlock k (phaseDiskHomeomorph (innerPhaseExtension sign k) (cofaceParam 1 b))

theorem childPoint_normal (k : Fin n) (b : Parameters) :
    ‖((childPoint sign k b).2 : ℂ)‖ = GlobalSelfPlumbing.normalRadius := by
  change ‖((phaseDiskHomeomorph (innerPhaseExtension sign k) (cofaceParam 1 b)).2 : GlobalSelfPlumbing.Plane)‖ = _
  rw [phase_norm]
  exact cofaceParam_normal 1 b

/-- **The chart of child `k`**: model coface parameters into the parent's coattaching parameters. -/
def childChart (k : Fin n) (b : Parameters) : Parameters :=
  (cofaceHomeomorph n).symm ⟨⟨childPoint sign k b, Or.inr (childPoint_normal sign k b)⟩, childPoint_normal sign k b⟩

theorem cofaceParam_childChart (k : Fin n) (b : Parameters) :
    cofaceParam n (childChart sign k b) = childPoint sign k b :=
  congrArg (fun x : CofacePart n => (x.1.1 : CompactHandle n)) ((cofaceHomeomorph n).apply_symm_apply _)

theorem injective_cofaceParam (q : ℕ) : Injective (cofaceParam q) := fun _ _ h =>
  injective_cofaceMap q (Subtype.ext (Subtype.ext h))

theorem continuous_childPoint (k : Fin n) : Continuous (childPoint sign k) :=
  (targetBlock k).continuous.comp ((phaseDiskHomeomorph (innerPhaseExtension sign k)).continuous.comp
    (continuous_cofaceParam 1))

theorem injective_childPoint (k : Fin n) : Injective (childPoint sign k) :=
  (injective_targetBlock k).comp ((phaseDiskHomeomorph (innerPhaseExtension sign k)).injective.comp
    (injective_cofaceParam 1))

theorem continuous_childChart (k : Fin n) : Continuous (childChart sign k) :=
  (cofaceHomeomorph n).symm.continuous.comp
    (((continuous_childPoint sign k).subtype_mk _).subtype_mk _)

theorem injective_childChart (k : Fin n) : Injective (childChart sign k) := fun a b h =>
  injective_childPoint sign k (by rw [← cofaceParam_childChart, ← cofaceParam_childChart, h])

theorem isClosedEmbedding_childChart (k : Fin n) : IsClosedEmbedding (childChart sign k) :=
  (continuous_childChart sign k).isClosedEmbedding (injective_childChart sign k)

theorem disjoint_childChart {k j : Fin n} (h : k ≠ j) :
    Disjoint (range (childChart sign k)) (range (childChart sign j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  have e : childPoint sign j b = childPoint sign k a := by
    rw [← cofaceParam_childChart, ← cofaceParam_childChart, hb]
  have h1 : childPoint sign k a ∈ range (targetBlock k) := ⟨_, rfl⟩
  have h2 : childPoint sign k a ∈ range (targetBlock j) := ⟨_, e⟩
  exact Set.disjoint_left.1 (disjoint_targetBlocks h) h1 h2

theorem childChart_interior (k : Fin n) (b : Parameters) : childChart sign k b ∈ interiorP := by
  change ‖((childChart sign k b).2 : ℂ)‖ < 2
  rw [childChart, cofaceHomeomorph_symm_apply]
  change ‖(2 / FiniteKinkPorts.outerRadius n) • ((childPoint sign k b).1 : ℂ)‖ < 2
  have hR := FiniteKinkPorts.outerRadius_pos n
  have hb : ‖((childPoint sign k b).1 : ℂ)‖ < FiniteKinkPorts.outerRadius n := block_base_lt k _
  rw [norm_smul, Real.norm_of_nonneg (div_pos two_pos hR).le]
  calc 2 / FiniteKinkPorts.outerRadius n * ‖((childPoint sign k b).1 : ℂ)‖
      < 2 / FiniteKinkPorts.outerRadius n * FiniteKinkPorts.outerRadius n :=
        mul_lt_mul_of_pos_left hb (div_pos two_pos hR)
    _ = 2 := div_mul_cancel₀ 2 hR.ne'

theorem stdPattern_eq_chart (k : Fin n) (a : Parameters) :
    stdPattern sign k a = childChart sign k (signedTubeParam₀ (sign k ^^ true) (parameterGauge true (sign k) a)) :=
  rfl

theorem parameterGauge_involutive (rL rN : Bool) (a : Parameters) :
    parameterGauge rL rN (parameterGauge rL rN a) = a := by
  obtain ⟨θ, z⟩ := a
  refine Prod.ext ?_ (Subtype.ext ?_)
  · cases rL <;> simp [parameterGauge]
  · cases rN <;> simp [parameterGauge]

theorem surjective_parameterGauge (rL rN : Bool) : Surjective (parameterGauge rL rN) := fun a =>
  ⟨parameterGauge rL rN a, parameterGauge_involutive rL rN a⟩

theorem range_stdPattern_eq (k : Fin n) :
    range (stdPattern sign k) = childChart sign k '' range (signedTubeParam₀ (sign k ^^ true)) := by
  have he : stdPattern sign k =
      childChart sign k ∘ (signedTubeParam₀ (sign k ^^ true) ∘ parameterGauge true (sign k)) :=
    funext (stdPattern_eq_chart sign k)
  rw [he, range_comp, (surjective_parameterGauge true (sign k)).range_comp]

end Chart

/-- **Child charts of an `n`-kink parent.** -/
theorem childChart_holds : childChartTarget := fun sign =>
  ⟨childChart sign, cofaceParam_childChart sign, isClosedEmbedding_childChart sign,
    fun _ _ h => disjoint_childChart sign h, fun k => by rintro _ ⟨b, rfl⟩; exact childChart_interior sign k b,
    stdPattern_eq_chart sign, range_stdPattern_eq sign⟩

/-- **The standard frontier stages are charted signed prototype Whitehead tubes.** -/
theorem standardStages_holds : standardStagesTarget := by
  intro T
  refine ⟨fun D w => childChart (T.sign D (T.children D w).1) (T.children D w).2,
    fun D w => isClosedEmbedding_childChart _ _,
    fun D w => by rintro _ ⟨b, rfl⟩; exact childChart_interior _ _ b,
    fun D w w' hp hw => ?_, fun D w => rfl⟩
  have hc : T.children D w ≠ T.children D w' := fun e => hw ((T.children D).injective e)
  change Disjoint (range (childChart (T.sign D (T.children D w).1) (T.children D w).2))
    (range (childChart (T.sign D (T.children D w').1) (T.children D w').2))
  generalize T.children D w = c at hc hp ⊢
  generalize T.children D w' = c' at hc hp ⊢
  obtain ⟨p, k⟩ := c
  obtain ⟨p', k'⟩ := c'
  obtain rfl : p = p' := hp
  have hk : k ≠ k' := fun e => hc (by rw [e])
  exact disjoint_childChart _ hk

#print axioms prototypeTube_holds
#print axioms childChart_holds
#print axioms standardStages_holds

end Poincare4D.ActualDesignDatum
