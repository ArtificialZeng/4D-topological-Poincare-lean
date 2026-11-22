import B2SOriginalMorseChart
import DifferentialGeometry.Topology.Morse.ModelTransport

noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} (S : MorseState D)

private theorem oldCritical {x : W U}
    (hx : IsCriticalPointAt nativeModel (reflectedHeight S.f) x) :
    IsCriticalPointAt nativeModel S.f x :=
  (isCriticalPointAt_reflectedHeight_iff nativeModel (S.smooth.mdifferentiableAt (by simp))).mp hx

private theorem reflectedChart_index (x : W U) (hx : x ∈ Z.carrier)
    (hc : IsCriticalPointAt nativeModel S.f x) :
    morseIndex fiveModel (reflectedHeight S.f) x = 5 - (S.chart x hx hc).k := by
  let d := S.chart x hx hc
  let e : W U ≃ₘ^∞⟮nativeModel,fiveModel⟯ W U :=
    ContinuousLinearEquiv.toTransContinuousLinearEquiv nativeModel (W U) fiveCoordinates
  have hInt : nativeModel.IsInteriorPoint x :=
    ((e.isLocalDiffeomorph x).isInteriorPoint_iff (by simp)).mpr (originalMorseChart_interior d)
  have hND : IsNondegenerateCriticalPointAt fiveModel S.f x :=
    (DifferentialGeometry.Morse.isNondegenerateCriticalPointAt_transContinuousLinearEquiv_iff
      nativeModel fiveCoordinates S.smooth hInt).mpr (S.nondegenerate x hx hc)
  have hi := morseIndex_reflectedHeight fiveModel hND
  rw [d.hkidx] at hi
  simpa using hi

/-- The full original state on the reversed marked collar, with the original
carrier, reflected height, and the negative of the actual old tangent field. -/
def reversedMorseState : MorseState (reversedBoundaryData D) where
  f := reflectedHeight S.f
  smooth := reflectedHeight_smooth nativeModel S.smooth
  fixed := eqOn_reflectedHeight_iff.mpr S.fixed
  range x hx := Icc.mem_iff_one_sub_mem.mp (S.range x hx)
  critical := by
    change {x | x ∈ Z.carrier ∧ IsCriticalPointAt nativeModel (reflectedHeight S.f) x}.Finite
    rw [reflectedState_critical S]
    exact S.critical
  nondegenerate x hx hc :=
    (isNondegenerateCriticalPointAt_reflectedHeight_iff nativeModel
      (S.smooth.mdifferentiableAt (by simp))).mpr (S.nondegenerate x hx (oldCritical S hc))
  critical_interior x hx hc := S.critical_interior x hx (oldCritical S hc)
  support := by
    obtain ⟨K,hK,hf⟩ := S.support
    exact ⟨K,hK,eqOn_reflectedHeight_iff.mpr hf⟩
  V x := -S.V x
  V_smooth := S.V_smooth.neg_section
  V_fixed x hx := congrArg Neg.neg (S.V_fixed x hx)
  negative x hx hn := by
    have hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.f :=
      fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth
    calc
      _ = NormedSpace.fromTangentSpace (S.f x)
          ((mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x) (S.V x)) :=
        mfderiv_reflectedHeight_neg_apply fiveModel (hf.mdifferentiableAt (by simp)) (S.V x)
      _ < 0 := S.negative x hx fun h =>
        hn ((isCriticalPointAt_reflectedHeight_iff nativeModel
          (S.smooth.mdifferentiableAt (by simp))).mpr h)
  chart x hx hc :=
    reflectedMorseNormalChart (S.chart x hx (oldCritical S hc))
      (reflectedChart_index S x hx (oldCritical S hc))
  model x hx hc y hy :=
    reflectedMorseNormalChart_model (S.chart x hx (oldCritical S hc))
      (reflectedChart_index S x hx (oldCritical S hc)) S.V (S.model x hx (oldCritical S hc)) y hy
  joint_support := reflectedState_jointSupport S

theorem crit_reversedMorseState : Crit (reversedMorseState S) = Crit S :=
  reflectedState_critical S

theorem index_reversedMorseState (x : W U) (hx : x ∈ Crit S) :
    Index (reversedMorseState S) x = 5 - Index S x :=
  reflectedState_index S x hx

theorem hessian_reversedMorseState (x : W U) :
    hessianAt nativeModel (reversedMorseState S).f x = -hessianAt nativeModel S.f x :=
  hessianAt_reflectedHeight nativeModel S.f x

private theorem index_le_five (x : W U) (hx : x ∈ Crit S) : Index S x ≤ 5 := by
  have hi := ActualMorseIndexReversal.morseIndex_neg_add_finrank (S.nondegenerate x hx.1 hx.2)
  have hi5 : morseIndex nativeModel (fun y => -S.f y) x + Index S x = 5 := by
    simpa [nativeModel, Euclidean4, Module.finrank_prod] using hi
  omega

theorem index_lt_reversedMorseState_iff {p q : W U} (hp : p ∈ Crit S) (hq : q ∈ Crit S) :
    Index (reversedMorseState S) p < Index (reversedMorseState S) q ↔ Index S q < Index S p := by
  rw [index_reversedMorseState S p hp,index_reversedMorseState S q hq]
  have hp5 := index_le_five S p hp
  have hq5 := index_le_five S q hq
  omega

theorem height_lt_reversedMorseState_iff (p q : W U) :
    (reversedMorseState S).f p < (reversedMorseState S).f q ↔ S.f q < S.f p := by
  change 1 - S.f p < 1 - S.f q ↔ _
  constructor <;> intro h <;> linarith

/-- Both the strict index comparison and the strict height comparison reverse. -/
theorem ordered_reversedMorseState_iff : Ordered (reversedMorseState S) ↔ Ordered S := by
  have hc := crit_reversedMorseState S
  constructor
  · intro h p hp q hq hi
    have h' := h q (hc.symm ▸ hq) p (hc.symm ▸ hp)
      ((index_lt_reversedMorseState_iff S hq hp).mpr hi)
    exact (height_lt_reversedMorseState_iff S q p).mp h'
  · intro h p hp q hq hi
    have hp' : p ∈ Crit S := hc ▸ hp
    have hq' : q ∈ Crit S := hc ▸ hq
    exact (height_lt_reversedMorseState_iff S p q).mpr
      (h q hq' p hp' ((index_lt_reversedMorseState_iff S hp' hq').mp hi))

theorem jointSupportWitness_reversedMorseState_iff (K : Set (W U)) :
    (InteriorSupport (reversedTriad Z) (reversedBoundaryData D) K ∧
      EqOn (reversedMorseState S).f (reversedBoundaryData D).base Kᶜ ∧
      ∀ x, x ∉ K → (reversedMorseState S).V x = (reversedBoundaryData D).Vref x) ↔
    (InteriorSupport Z D K ∧ EqOn S.f D.base Kᶜ ∧ ∀ x, x ∉ K → S.V x = D.Vref x) := by
  change (InteriorSupport Z D K ∧ EqOn (reflectedHeight S.f) (reflectedHeight D.base) Kᶜ ∧
    ∀ x, x ∉ K → -S.V x = -D.Vref x) ↔ _
  simp only [eqOn_reflectedHeight_iff, neg_inj]

/-- Each specified support witnesses the change exactly when it witnesses the
reflected change. No enlargement or union of supports is needed. -/
theorem changeWitness_reversedMorseState_iff (T : MorseState D) (K : Set (W U)) :
    (InteriorSupport (reversedTriad Z) (reversedBoundaryData D) K ∧
      EqOn (reversedMorseState T).f (reversedMorseState S).f Kᶜ ∧
      ∀ x, x ∉ K → (reversedMorseState T).V x = (reversedMorseState S).V x) ↔
    (InteriorSupport Z D K ∧ EqOn T.f S.f Kᶜ ∧ ∀ x, x ∉ K → T.V x = S.V x) := by
  change (InteriorSupport Z D K ∧ EqOn (reflectedHeight T.f) (reflectedHeight S.f) Kᶜ ∧
    ∀ x, x ∉ K → -T.V x = -S.V x) ↔ _
  simp only [eqOn_reflectedHeight_iff, neg_inj]

theorem changes_reversedMorseState_iff (T : MorseState D) :
    Changes (reversedMorseState S) (reversedMorseState T) ↔ Changes S T :=
  exists_congr (changeWitness_reversedMorseState_iff S T)

end Poincare4D.B2S
