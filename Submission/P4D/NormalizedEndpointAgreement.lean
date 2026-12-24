import Submission.P4D.Port436
import Submission.P4D.AmbientFormalContraction

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! A uniform equality on the original zero fibre becomes equality of the
whole normalized spatial germ after both actual ambient contractions. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open LashofFormalSpatialGerms LashofAmbientFormalContraction

namespace LashofFormalPointComparison

variable {E A Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace A] [TopologicalSpace Q] [ChartedSpace E Q]

/-- The common zero-fibre neighborhood gives one open agreement source
around the WHOLE diagonal, even though the original moving-base maps may
differ. Neither original representative is assumed to be a differential. -/
theorem normalized_endpoints_agree
    (R S : FormalRepresentative (E := E) A E Q ({0} : Set E))
    (hR : Convex ℝ (R.domain : Set E)) (hS : Convex ℝ (S.domain : Set E))
    (O : TopologicalSpace.Opens E) (h0O : (0 : E) ∈ O)
    (hzero : ∀ (a : A) (y : O),
      point R.domain a ⟨0,R.contains (mem_singleton 0)⟩ y.val ∈ R.map.source ∧
      point S.domain a ⟨0,S.contains (mem_singleton 0)⟩ y.val ∈ S.map.source ∧
      R.map.toFun (point R.domain a ⟨0,R.contains (mem_singleton 0)⟩ y.val) =
        S.map.toFun (point S.domain a ⟨0,S.contains (mem_singleton 0)⟩ y.val)) :
    UniformlyAgree ((contract R hR).reparam (atTime 1))
      ((contract S hS).reparam (atTime 1)) := by
  let W := R.domain ⊓ S.domain
  have h0W : ({0} : Set E) ⊆ W := fun x hx => ⟨R.contains hx,S.contains hx⟩
  have hWR : W ≤ R.domain := inf_le_left
  have hWS : W ≤ S.domain := inf_le_right
  let v : C(FamilyTotal (E := E) A E W,E) :=
    ⟨fun z => z.val.2.2 - z.val.1.2.val,by fun_prop⟩
  let T : Set (FamilyTotal (E := E) A E W) := v ⁻¹' (O : Set E)
  have hsec (b : A × W) : (FamilyBundle (E := E) A E W).sectionMap b ∈ T := by
    change b.2.val - b.2.val ∈ O
    simpa using h0O
  refine ⟨W,h0W,hWR,hWS,T,O.isOpen.preimage v.continuous,hsec,?_⟩
  intro z hz
  have h := hzero z.val.1.1 ⟨v z,hz⟩
  let zR := totalInclusion (E := E) hWR z
  let zS := totalInclusion (E := E) hWS z
  have hpr : shiftedPoint R.domain hR (R.contains (mem_singleton 0))
      (parameterTotal (atTime 1) R.domain zR) =
        point R.domain z.val.1.1 ⟨0,R.contains (mem_singleton 0)⟩ (v z) := by
    rw [parameterTotal_atTime,shiftedPoint_one]
    rfl
  have hps : shiftedPoint S.domain hS (S.contains (mem_singleton 0))
      (parameterTotal (atTime 1) S.domain zS) =
        point S.domain z.val.1.1 ⟨0,S.contains (mem_singleton 0)⟩ (v z) := by
    rw [parameterTotal_atTime,shiftedPoint_one]
    rfl
  change parameterTotal (atTime 1) R.domain zR ∈ (contract R hR).map.source ∧
    parameterTotal (atTime 1) S.domain zS ∈ (contract S hS).map.source ∧
    (contract R hR).map.toFun (parameterTotal (atTime 1) R.domain zR) =
      (contract S hS).map.toFun (parameterTotal (atTime 1) S.domain zS)
  constructor
  · apply (contract_source_iff R.domain hR _ R.base R.map _).2
    rw [hpr]
    exact h.1
  constructor
  · apply (contract_source_iff S.domain hS _ S.base S.map _).2
    rw [hps]
    exact h.2.1
  · change R.map.toFun (shiftedPoint R.domain hR _ _) =
      S.map.toFun (shiftedPoint S.domain hS _ _)
    rw [hpr,hps]
    exact h.2.2

theorem normalized_endpoint_germs_eq
    (R S : FormalRepresentative (E := E) A E Q ({0} : Set E))
    (hR : Convex ℝ (R.domain : Set E)) (hS : Convex ℝ (S.domain : Set E))
    (O : TopologicalSpace.Opens E) (h0O : (0 : E) ∈ O)
    (hzero : ∀ (a : A) (y : O),
      point R.domain a ⟨0,R.contains (mem_singleton 0)⟩ y.val ∈ R.map.source ∧
      point S.domain a ⟨0,S.contains (mem_singleton 0)⟩ y.val ∈ S.map.source ∧
      R.map.toFun (point R.domain a ⟨0,R.contains (mem_singleton 0)⟩ y.val) =
        S.map.toFun (point S.domain a ⟨0,S.contains (mem_singleton 0)⟩ y.val)) :
    reparam (germ (contract R hR)) (atTime 1) =
      reparam (germ (contract S hS)) (atTime 1) :=
  Quotient.sound (normalized_endpoints_agree R S hR hS O h0O hzero)

#print axioms normalized_endpoints_agree
#print axioms normalized_endpoint_germs_eq

end LashofFormalPointComparison
