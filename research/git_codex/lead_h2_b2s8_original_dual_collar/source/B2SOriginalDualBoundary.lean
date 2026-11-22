import B2SOriginalDualTriad
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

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

private theorem mfderiv_one_sub
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f x) :
    mfderiv I 𝓘(ℝ,ℝ) (fun y => 1 - f y) x = -mfderiv I 𝓘(ℝ,ℝ) f x := by
  change mfderiv I 𝓘(ℝ,ℝ) ((fun _ => 1) - f) x = _
  rw [mfderiv_sub (mdifferentiableAt_const (c := (1 : ℝ))) hf, mfderiv_const]
  exact zero_sub (mfderiv I 𝓘(ℝ,ℝ) f x : TangentSpace I x →L[ℝ] ℝ)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The derivative at the old side point is negated by reversing its curve. -/
private theorem reversed_curve_velocity {c : ℝ → W U}
    (hc : ContMDiff 𝓘(ℝ,ℝ) fiveModel ∞ c) :
    mfderiv 𝓘(ℝ,ℝ) fiveModel (fun t : ℝ => c (-t)) 0 1 =
      -(mfderiv 𝓘(ℝ,ℝ) fiveModel c 0 1) := by
  have hneg : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t : ℝ => -t) := contMDiff_id.neg
  have hspeed : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun t : ℝ => -t) 0 1 = -1 := by
    change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (-(id : ℝ → ℝ)) 0 1 = -1
    rw [mfderiv_neg, mfderiv_id]
    rfl
  rw [show (fun t : ℝ => c (-t)) = c ∘ (fun t : ℝ => -t) from rfl,
    mfderiv_comp (0 : ℝ) (hc.mdifferentiableAt (by simp)) (hneg.mdifferentiableAt (by simp))]
  change mfderiv 𝓘(ℝ,ℝ) fiveModel c (-(0 : ℝ))
    (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun t : ℝ => -t) 0 1) = _
  rw [hspeed, neg_zero, map_neg]

/-- Reverse the actual collar height and the actual reference field on W. -/
def reversedBoundaryData {Z : RelTriad U} (D : BoundaryData Z) :
    BoundaryData (reversedTriad Z) where
  base x := 1 - D.base x
  smooth := contMDiff_const.sub D.smooth
  N := D.N
  open_N := D.open_N
  faces_in := D.faces_in
  lower x hx := by rw [D.upper x hx, sub_self]
  upper x hx := by rw [D.lower x hx, sub_zero]
  side x := by
    change 1 - D.base x.val = (unitInterval.symm (Z.side_chart x).2 : ℝ)
    rw [D.side x, unitInterval.coe_symm_eq]
  regular x hx hcrit := by
    apply D.regular x hx
    unfold IsCriticalPointAt at hcrit ⊢
    rw [mfderiv_one_sub nativeModel (D.smooth.mdifferentiableAt (by simp))] at hcrit
    exact neg_eq_zero.mp hcrit
  range x hx := Icc.mem_iff_one_sub_mem.mp (D.range x hx)
  Vref x := -D.Vref x
  Vref_smooth := D.Vref_smooth.neg_section
  Vref_negative x hx := by
    have hbase : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ D.base :=
      fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr D.smooth
    have hEval : (mfderiv fiveModel 𝓘(ℝ,ℝ) (fun y => 1 - D.base y) x) (-D.Vref x) =
        (mfderiv fiveModel 𝓘(ℝ,ℝ) D.base x) (D.Vref x) := by
      rw [mfderiv_one_sub fiveModel (hbase.mdifferentiableAt (by simp))]
      let A : TangentSpace fiveModel x →L[ℝ] ℝ := mfderiv fiveModel 𝓘(ℝ,ℝ) D.base x
      change (-A) (-D.Vref x) = A (D.Vref x)
      rw [neg_apply, map_neg, neg_neg]
    calc
      _ = NormedSpace.fromTangentSpace (D.base x)
          ((mfderiv fiveModel 𝓘(ℝ,ℝ) D.base x) (D.Vref x)) := hEval
      _ < 0 := D.Vref_negative x hx
  side_tangent x hx := by
    have hxOld : x ∈ Z.side \ (Z.lower ∪ Z.upper) := by
      simpa only [reversedTriad, union_comm] using hx
    obtain ⟨c,hc,hzero,hstay,hvel⟩ := D.side_tangent x hxOld
    have hneg : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t : ℝ => -t) := contMDiff_id.neg
    refine ⟨fun t => c (-t),hc.comp hneg,by simpa only [neg_zero] using hzero,?_,?_⟩
    · obtain ⟨ε,hε,hNear⟩ := hstay
      exact ⟨ε,hε,fun t ht => hNear (-t) (by simpa only [abs_neg] using ht)⟩
    · exact (reversed_curve_velocity hc).trans (congrArg (fun v : Fin 5 → ℝ => -v) hvel)

/-- Interior support uses the identical carrier and the identical fixed open set. -/
theorem interiorSupport_reversedBoundaryData_iff {Z : RelTriad U} (D : BoundaryData Z)
    (K : Set (W U)) :
    InteriorSupport (reversedTriad Z) (reversedBoundaryData D) K ↔ InteriorSupport Z D K :=
  Iff.rfl

/-- The original frozen first dual producer, with no extra assumptions. -/
theorem literal_b2s8_reverse {Z : RelTriad U} (D : BoundaryData Z) : B2S8Reverse D :=
  ⟨reversedTriad Z,reversedBoundaryData D,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Poincare4D.B2S
