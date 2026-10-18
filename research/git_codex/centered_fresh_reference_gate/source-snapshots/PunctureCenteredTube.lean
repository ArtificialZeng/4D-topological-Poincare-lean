import PunctureRaySeedPrimitive
import OneStep
import AnchoredTubeRecenter
import Mathlib.Topology.Metrizable.Uniformity

/-! A genuine regular ray chart centered at an arbitrary ORIGINAL puncture point.
The puncture is explicitly metrizable and contractible; neither follows from T2M. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.PunctureCenteredTube
open Set Topology TopologicalSpace
open LashofTubeAssembly.AnchoredFlatChartFamily
open PunctureRaySeedPrimitive

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E4 M]

/-- The inherited atlas on the literal original puncture. -/
@[instance_reducible]
private def punctureChartedSpace (p : M) : ChartedSpace E4 ({p}ᶜ : Set M) := by
  let U : Opens M := ⟨{p}ᶜ, isClosed_singleton.isOpen_compl⟩
  change ChartedSpace E4 U
  infer_instance

/-- Actual original-center producer. No seed or desired chart is an input. -/
theorem exists_centered_puncture_chart (p : M)
    [MetrizableSpace ({p}ᶜ : Set M)] [ContractibleSpace ({p}ᶜ : Set M)]
    (q : ({p}ᶜ : Set M)) :
    ∃ r : RegularRayChart ({p}ᶜ : Set M) 3, r.center = q := by
  let P := ({p}ᶜ : Set M)
  obtain ⟨F, ray, hF, hP, _, haxis, _, _⟩ := exists_puncture_ray_seed p
  let r0 : RegularRayChart P 3 :=
    { ray := ray
      F := F
      openEmbedding := hF
      properHalf := hP
      axis := haxis }
  let : MetricSpace P := TopologicalSpace.metrizableSpaceMetric P
  let : ChartedSpace E4 P := punctureChartedSpace p
  obtain ⟨j, hj, hj0⟩ := exists_point_chart (M := P) q
  let v : E4 := WithLp.toLp 2 (fun _ => (1 : ℝ))
  have hv : (0 : E4) ≠ v := by
    intro h
    have he := congrArg (fun x : E4 => x 0) h
    norm_num [v] at he
  let K := DSInteriorGrowth.edgeComplexAt hv
  have h0 : (0 : E4) ∈ K.space := DSInteriorGrowth.left_mem_edgeComplexAt_space hv
  obtain ⟨H, _, hK, _⟩ := DSInteriorGrowth.exists_one_step_growth
    r0 splitFour (C := ∅) isCompact_empty (empty_subset _) j hj K
    (DSInteriorGrowth.edgeComplexAt_faces_finite hv)
    (DSInteriorGrowth.edgeComplexAt_card_le_two hv)
  have hq : q ∈ (r0.ambientExtend H).F ''
      {x : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < x.1} := by
    apply hK
    exact ⟨0, h0, hj0⟩
  obtain ⟨r, hr, _, _⟩ := AnchoredTubeRecenter.exists_recentered (r0.ambientExtend H) hq
  exact ⟨r, hr⟩

/-- The single-chart omission consumer is tied to the ORIGINAL q, not merely to
an unnamed center of a supplied chart. No countable family is asserted. -/
theorem exists_original_point_omission (p : M)
    [MetrizableSpace ({p}ᶜ : Set M)] [ContractibleSpace ({p}ᶜ : Set M)]
    (q : ({p}ᶜ : Set M)) :
    ∃ Ψ : C(unitInterval × ({p}ᶜ : Set M), ({p}ᶜ : Set M)),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, IsOpenEmbedding fun x => Ψ (t, x)) ∧
      q ∉ range (fun x => Ψ (1, x)) := by
  obtain ⟨r, hr⟩ := exists_centered_puncture_chart p q
  let C := r.toRayTubeChart
  obtain ⟨Ψ, h0, hemb, hdisj⟩ := C.toChartFamilyData.toProducer.toGlobalIsotopy
  have hqD : q ∈ C.toChartFamilyData.D () := by
    have hC := C.center_mem_D
    change r.center ∈ C.toChartFamilyData.D () at hC
    exact hr ▸ hC
  refine ⟨Ψ, h0, hemb, ?_⟩
  intro hq
  exact Set.disjoint_left.mp hdisj hq (mem_iUnion.mpr ⟨(), hqD⟩)

/-- A genuine open neighborhood of the ORIGINAL q is omitted by the final map.
It is the interior of the actual derived disk, not an assumed hole. -/
theorem exists_original_neighborhood_omission (p : M)
    [MetrizableSpace ({p}ᶜ : Set M)] [ContractibleSpace ({p}ᶜ : Set M)]
    (q : ({p}ᶜ : Set M)) :
    ∃ U : Set ({p}ᶜ : Set M), IsOpen U ∧ q ∈ U ∧
      ∃ Ψ : C(unitInterval × ({p}ᶜ : Set M), ({p}ᶜ : Set M)),
        (∀ x, Ψ (0, x) = x) ∧
        (∀ t, IsOpenEmbedding fun x => Ψ (t, x)) ∧
        Disjoint (range fun x => Ψ (1, x)) U := by
  obtain ⟨r, hr⟩ := exists_centered_puncture_chart p q
  let C := r.toRayTubeChart
  obtain ⟨Ψ, h0, hemb, hdisj⟩ := C.toChartFamilyData.toProducer.toGlobalIsotopy
  have hqD : q ∈ interior (C.toChartFamilyData.D ()) := by
    have hC := C.center_mem_interior_D
    change r.center ∈ interior (C.toChartFamilyData.D ()) at hC
    exact hr ▸ hC
  refine ⟨interior (C.toChartFamilyData.D ()), isOpen_interior, hqD, Ψ, h0, hemb, ?_⟩
  exact hdisj.mono_right (fun x hx => mem_iUnion.mpr ⟨(), interior_subset hx⟩)

end Poincare4D.PunctureCenteredTube
