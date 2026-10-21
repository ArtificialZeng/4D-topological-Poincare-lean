import ActualCapCarrier

/-! Full-level old childD chart and its concrete comparison with the actual
cap collar. The original lvlMap and strand shift are retained on the whole
closed level interval. This is one local carrier comparison, not an iterated
carrier conjugacy or a shrinking assertion. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.Actual4DCarrierGeometry

open Set Metric Topology Function
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualMultiChildFramed
open Poincare4D.ActualDepthDesign
open Poincare4D.ActualStandardPrototypeBridge
open Poincare4D.CassonDesignRealization.ArbitraryFinite
open Poincare4D.BingShrinking.Whitehead

theorem continuous_correctedInput (s : Bool) : Continuous (correctedInput s) := by
  unfold correctedInput inputTwist
  have hg := ActualBoundaryPsi.continuous_parameterGauge true s
  have hu : Continuous (fun a : Parameters => ((parameterGauge true s a).1.toCircle : ℂ)) :=
    continuous_toCircle_coe.comp hg.fst
  exact hg.fst.prodMk (((hu.pow 2).mul (continuous_subtype_val.comp hg.snd)).subtype_mk _)

theorem injective_inputTwist : Injective inputTwist := by
  intro a b h
  have hu := congrArg Prod.fst h
  have hz := congrArg (fun a : Parameters => (a.2 : ℂ)) h
  change (a.1.toCircle : ℂ) ^ 2 * (a.2 : ℂ) = (b.1.toCircle : ℂ) ^ 2 * (b.2 : ℂ) at hz
  change a.1 = b.1 at hu
  rw [hu] at hz
  exact Prod.ext hu (Subtype.ext (mul_left_cancel₀ (pow_ne_zero 2 (Circle.coe_ne_zero b.1.toCircle)) hz))

theorem injective_correctedInput (s : Bool) : Injective (correctedInput s) :=
  injective_inputTwist.comp (ActualBoundaryPsi.injective_parameterGauge true s)

/-- The whole old real-level input, with the EXACT existing source gauge and
framing twist. The level is independent and is not discarded. -/
def fullPrototypeInput (s : Bool) (p : CarrierParameters) : Ambient :=
  ((correctedInput s p.2).1, ((p.1 : ℝ), ((correctedInput s p.2).2 : ℂ)))

theorem fullPrototypeInput_mem (s : Bool) (p : CarrierParameters) : fullPrototypeInput s p ∈ solidTorus 2 := by
  change ‖((p.1 : ℝ), ((correctedInput s p.2).2 : ℂ))‖ ≤ 2
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs]
  exact ⟨abs_le.2 p.1.property, mem_closedBall_zero_iff.1 (correctedInput s p.2).2.property⟩

theorem continuous_fullPrototypeInput (s : Bool) : Continuous (fullPrototypeInput s) := by
  have hc := (continuous_correctedInput s).comp (continuous_snd : Continuous (fun p : CarrierParameters => p.2))
  exact hc.fst.prodMk ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp hc.snd))

theorem injective_fullPrototypeInput (s : Bool) : Injective (fullPrototypeInput s) := by
  intro p q h
  have hy : p.1 = q.1 := Subtype.ext (congrArg (fun x : Ambient => x.2.1) h)
  have ha : correctedInput s p.2 = correctedInput s q.2 :=
    Prod.ext (congrArg (fun x : Ambient => x.1) h) (Subtype.ext (congrArg (fun x : Ambient => x.2.2) h))
  exact Prod.ext hy (injective_correctedInput s ha)

/-- The parameterization covers the WHOLE original four-dimensional solid
torus, not merely the old zero-level section or an unspecified subcarrier. -/
theorem range_fullPrototypeInput (s : Bool) : range (fullPrototypeInput s) = solidTorus 2 := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact fullPrototypeInput_mem s p
  · intro hx
    let y : Levels := ⟨x.2.1, abs_le.1 ((abs_snd_fst_le (p := x)).trans hx)⟩
    let a : Parameters := (x.1, ⟨x.2.2, mem_closedBall_zero_iff.2 ((norm_snd_snd_le (p := x)).trans hx)⟩)
    refine ⟨(y, inverseInput s a), ?_⟩
    change ((correctedInput s (inverseInput s a)).1,
      ((y : ℝ), ((correctedInput s (inverseInput s a)).2 : ℂ))) = x
    rw [correctedInput_inverseInput]

/-- Original full-level formula. The compact source bound is essential for
using the original localTube simplification of the strand shift. -/
theorem childD_full_formula (s b : Bool) (p : CarrierParameters) :
    childD (lvlC b) (fullPrototypeInput s p) =
      let w := tubeChart ((correctedInput s p.2).1, ((correctedInput s p.2).2 : ℂ))
      (w.1, (lvlMap (lvlC b) (p.1 : ℝ) + (1 / 16 : ℝ) * shiftB w, w.2)) := by
  rw [childD_apply, shiftMap_apply_of_mem (child₀D_mem_localTube b (fullPrototypeInput_mem s p)), child₀D_apply]
  rfl

/-- The actual original old signed childD on the complete four-dimensional
closed interval/disk, not its projection. -/
def prototypeCarrier (s b : Bool) (p : CarrierParameters) : Ambient :=
  signMap (xor s true) (childD (lvlC b) (fullPrototypeInput s p))

theorem continuous_prototypeCarrier (s b : Bool) : Continuous (prototypeCarrier s b) :=
  (signMap (xor s true)).continuous.comp
    ((childD (lvlC b)).continuousOn.comp_continuous (continuous_fullPrototypeInput s)
      (fun p => solidTorus_subset_childD_source _ (fullPrototypeInput_mem s p)))

theorem injective_prototypeCarrier (s b : Bool) : Injective (prototypeCarrier s b) := by
  intro p q h
  apply injective_fullPrototypeInput s
  apply (childD (lvlC b)).injOn
  · exact solidTorus_subset_childD_source _ (fullPrototypeInput_mem s p)
  · exact solidTorus_subset_childD_source _ (fullPrototypeInput_mem s q)
  · exact (signMap (xor s true)).injective h

theorem isClosedEmbedding_prototypeCarrier (s b : Bool) : IsClosedEmbedding (prototypeCarrier s b) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap (continuous_prototypeCarrier s b)
    (injective_prototypeCarrier s b) (continuous_prototypeCarrier s b).isClosedMap

theorem range_prototypeCarrier (s b : Bool) :
    range (prototypeCarrier s b) = signMap (xor s true) '' (childD (lvlC b) '' solidTorus 2) := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, ⟨fullPrototypeInput s p, fullPrototypeInput_mem s p, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    obtain ⟨p, hp⟩ := (range_fullPrototypeInput s).superset hq
    exact ⟨p, congrArg (fun q => signMap (xor s true) (childD (lvlC b) q)) hp⟩

/-- The retained real coordinate includes the original lvlMap AND strand shift. -/
theorem prototypeCarrier_level (s b : Bool) (p : CarrierParameters) :
    (prototypeCarrier s b p).2.1 =
      let w := tubeChart ((correctedInput s p.2).1, ((correctedInput s p.2).2 : ℂ))
      lvlMap (lvlC b) (p.1 : ℝ) + (1 / 16 : ℝ) * shiftB w := by
  have hs : ∀ x : Ambient, (signMap (xor s true) x).2.1 = x.2.1 := by
    intro x
    cases xor s true <;> rfl
  unfold prototypeCarrier
  rw [hs, childD_full_formula]

theorem prototypeCarrier_projection (s b : Bool) (p : CarrierParameters) :
    ((prototypeCarrier s b p).1, (prototypeCarrier s b p).2.2) =
      ((prototypePoint (xor s true) b (correctedInput s p.2)).1,
        (prototypePoint (xor s true) b (correctedInput s p.2)).2.2) := by
  unfold prototypeCarrier prototypePoint
  rw [childD_full_formula, childD_apply,
    shiftMap_apply_of_mem (child₀D_mem_localTube b (prototypeInput_mem (correctedInput s p.2))), child₀D_apply]
  cases xor s true <;> rfl

theorem prototypeCarrier_snd_mem (s b : Bool) (p : CarrierParameters) :
    (prototypeCarrier s b p).2.2 ∈ closedBall (0 : ℂ) 2 := by
  have hp := signMap_mem_solidTorus (xor s true) (childD_mem_solidTorus b (fullPrototypeInput_mem s p))
  exact mem_closedBall_zero_iff.2 ((norm_snd_snd_le (p := prototypeCarrier s b p)).trans hp)

/-- The complete four-dimensional carrier's boundary trace uses the old
full-level childD and consumes the already proved corrected section bridge. -/
theorem carrier_boundary_fullPrototype {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (m : ℕ) (b : Bool) (a : Parameters) :
    carrier sign k m (boundaryLevel, a) =
      let q := signMap (xor (sign k) true) (childD (lvlC b) (fullPrototypeInput (sign k) (boundaryLevel, a)))
      targetBlock k (phaseDiskHomeomorph (innerPhaseExtension sign k)
        (cofaceParam 1 (q.1, ⟨q.2.2, prototypeCarrier_snd_mem (sign k) b (boundaryLevel, a)⟩))) := by
  rw [carrier_boundary, stdPattern_coface_placed sign k b a]
  change targetBlock k (phaseDiskHomeomorph (innerPhaseExtension sign k)
      (cofaceParam 1 (prototypeParameter (xor (sign k) true) b (correctedInput (sign k) a)))) = _
  congr 3
  apply Prod.ext
  · exact (congrArg Prod.fst (prototypeCarrier_projection (sign k) b (boundaryLevel, a))).symm
  · apply Subtype.ext
    exact (congrArg Prod.snd (prototypeCarrier_projection (sign k) b (boundaryLevel, a))).symm

/-- Internally constructed comparison of TWO genuine full-dimensional image
carriers, from their proved original-coordinate embeddings. No comparison or
shrinking map is an input. Each b is a separate local chart comparison. -/
def prototypeToActual {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (m : ℕ) (b : Bool) :
    range (prototypeCarrier (sign k) b) ≃ₜ range (carrier sign k m) :=
  (isClosedEmbedding_prototypeCarrier (sign k) b).isEmbedding.toHomeomorph.symm.trans
    (isClosedEmbedding_carrier sign k m).isEmbedding.toHomeomorph

theorem prototypeToActual_point {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (m : ℕ) (b : Bool) (p : CarrierParameters) :
    prototypeToActual sign k m b ⟨prototypeCarrier (sign k) b p, ⟨p, rfl⟩⟩ =
      ⟨carrier sign k m p, ⟨p, rfl⟩⟩ := by
  change (isClosedEmbedding_carrier sign k m).isEmbedding.toHomeomorph
    ((isClosedEmbedding_prototypeCarrier (sign k) b).isEmbedding.toHomeomorph.symm
      ((isClosedEmbedding_prototypeCarrier (sign k) b).isEmbedding.toHomeomorph p)) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- A full old childD solid-torus image is compared to the actual four-
dimensional cap collar. This literal old range retains the free real level.
The result supplies a single carrier comparison, not parent compatibility. -/
def oldChildToActual {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (m : ℕ) (b : Bool) :
    (signMap (xor (sign k) true) '' (childD (lvlC b) '' solidTorus 2)) ≃ₜ range (carrier sign k m) :=
  (Homeomorph.setCongr (range_prototypeCarrier (sign k) b).symm).trans
    (prototypeToActual sign k m b)

end Poincare4D.Actual4DCarrierGeometry
