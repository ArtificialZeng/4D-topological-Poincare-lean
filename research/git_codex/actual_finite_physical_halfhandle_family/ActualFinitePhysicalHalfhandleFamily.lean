import FinitePhysicalRetainedFamily

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualFinitePhysicalHalfhandleFamily
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube CollaredNeatTubeProducer
  SourceSafeRetainedHalfspaceChart ActualWholeCalibratedHalfhandle
  ActualClosedTailCompactRegion ActualSmoothRetainedHalfhandle
  ActualWholeHalfhandleTailAdjunction ActualFiniteSmoothRetainedHalfhandles
  ActualNativeHalfhandlePhysicalFaces NativeArcNormalLift

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}
variable {Ib Jt : Type} [Fintype Ib] [Fintype Jt] {m : ℕ}
variable {Db : Ib → Set P} {pb qb : Ib → P}
  {Tb : ∀ i, RegularArcTube (Db i) (pb i) (qb i)}
  {Cb : ∀ i, CollaredNeatTube (Tb i) R.bottom_function (R.inputs.level m)
    {x | ProperCobordism.bottom (U:Set P) x ∈ retainedSet R m}}
  {Hb : ∀ i, RetainedHalfspaceChart (Cb i) R.function (ProperCobordism.bottom (U:Set P))}
variable {Dt : Jt → Set U} {pt qt : Jt → U}
  {Tt : ∀ j, RegularArcTube (Dt j) (pt j) (qt j)}
  {Ct : ∀ j, CollaredNeatTube (Tt j) R.top_function (R.inputs.level m)
    {x | ProperCobordism.top (U:Set P) x ∈ retainedSet R m}}
  {Ht : ∀ j, RetainedHalfspaceChart (Ct j) R.function (ProperCobordism.top (U:Set P))}

namespace FinitePhysicalRetainedFamily
variable {F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht}
  (Q : FinitePhysicalRetainedFamily F)

theorem bottom_clock (i : Ib) (z : ArcEndParameters) :
    (((Q.family.Sb i).chart z).val.2:ℝ)=
      (2*(Q.family.Sb i).calibrated.parameters.width)*(z.2:ℝ) := (Q.bottom i).physical.clock z

theorem top_clock (j : Jt) (z : ArcEndParameters) :
    (((Q.family.St j).chart z).val.2:ℝ)=
      1-(2*(Q.family.St j).calibrated.parameters.width)*(z.2:ℝ) := (Q.top j).physical.clock z

/-- These are literal physical-face laws for every chosen NEW family member;
no clock law for the opaque original family is asserted. -/
theorem bottom_physical_face (i : Ib) (z : ArcEndParameters) :
    (Q.family.Sb i).chart z ∈ range (ProperCobordism.bottom (U:Set P)) ↔ z.2=0 := by
  rw [mem_bottom_iff_clock_zero,Q.bottom_clock]
  have hp := ActualNativeHalfhandlePhysicalFaces.Bottom.clock_coefficient_pos (Q.family.Sb i).calibrated
  constructor
  · intro h
    apply Subtype.ext
    exact (mul_eq_zero.mp h).resolve_left hp.ne'
  · intro h
    rw [h]
    exact mul_zero _

theorem top_physical_face (j : Jt) (z : ArcEndParameters) :
    (Q.family.St j).chart z ∈ range (ProperCobordism.top (U:Set P)) ↔ z.2=0 := by
  rw [mem_top_iff_clock_one,Q.top_clock]
  have hp := ActualNativeHalfhandlePhysicalFaces.Top.clock_coefficient_pos (Q.family.St j).calibrated
  constructor
  · intro h
    apply Subtype.ext
    exact (mul_eq_zero.mp (show (2*(Q.family.St j).calibrated.parameters.width)*(z.2:ℝ)=0 by linarith)).resolve_left hp.ne'
  · intro h
    rw [h]
    norm_num

theorem bottom_not_opposite (i : Ib) (z : ArcEndParameters) :
    (Q.family.Sb i).chart z ∉ range (ProperCobordism.top (U:Set P)) := by
  rw [mem_top_iff_clock_one,Q.bottom_clock]
  have hp := ActualNativeHalfhandlePhysicalFaces.Bottom.clock_coefficient_pos (Q.family.Sb i).calibrated
  have hl := ActualNativeHalfhandlePhysicalFaces.Bottom.clock_coefficient_lt_one (Q.family.Sb i).calibrated
  exact ne_of_lt ((mul_le_of_le_one_right hp.le z.2.property.2).trans_lt hl)

theorem top_not_opposite (j : Jt) (z : ArcEndParameters) :
    (Q.family.St j).chart z ∉ range (ProperCobordism.bottom (U:Set P)) := by
  rw [mem_bottom_iff_clock_zero,Q.top_clock]
  have hp := ActualNativeHalfhandlePhysicalFaces.Top.clock_coefficient_pos (Q.family.St j).calibrated
  have hl := ActualNativeHalfhandlePhysicalFaces.Top.clock_coefficient_lt_one (Q.family.St j).calibrated
  have hs := (mul_le_of_le_one_right hp.le z.2.property.2).trans_lt hl
  exact ne_of_gt (by linarith : 0 < 1-(2*(Q.family.St j).calibrated.parameters.width)*(z.2:ℝ))

theorem bottom_in_neighborhood (i : Ib) (z : ArcEndParameters)
    (hz : z ∈ (Q.family.Sb i).chart.source) :
    (Q.family.Sb i).chart z ∈ R.data.bottom_neighborhood := (Q.bottom i).physical.in_neighborhood z hz

theorem top_in_neighborhood (j : Jt) (z : ArcEndParameters)
    (hz : z ∈ (Q.family.St j).chart.source) :
    (Q.family.St j).chart z ∈ R.data.top_neighborhood := (Q.top j).physical.in_neighborhood z hz

/-- Although the added whole images become smaller, their literal old
physical zero-face traces are unchanged because every old base is preserved. -/
theorem bottom_trace_eq_old :
    ProperCobordism.bottom (U:Set P) ⁻¹'
      Aplus R m (fun i => (Q.family.Sb i).calibrated) (fun j => (Q.family.St j).calibrated) =
    ProperCobordism.bottom (U:Set P) ⁻¹'
      Aplus R m (fun i => (F.Sb i).calibrated) (fun j => (F.St j).calibrated) := by
  rw [Q.family.bottom_trace,F.bottom_trace]
  apply congrArg (fun V : Set P => ProperCobordism.bottom (U:Set P) ⁻¹' Aold R m ∪ V)
  apply iUnion_congr
  intro i
  rw [Q.bottom_base_eq i]

theorem top_trace_eq_old :
    ProperCobordism.top (U:Set P) ⁻¹'
      Aplus R m (fun i => (Q.family.Sb i).calibrated) (fun j => (Q.family.St j).calibrated) =
    ProperCobordism.top (U:Set P) ⁻¹'
      Aplus R m (fun i => (F.Sb i).calibrated) (fun j => (F.St j).calibrated) := by
  rw [Q.family.top_trace,F.top_trace]
  apply congrArg (fun V : Set U => ProperCobordism.top (U:Set P) ⁻¹' Aold R m ∪ V)
  apply iUnion_congr
  intro j
  rw [Q.top_base_eq j]
end FinitePhysicalRetainedFamily

/-- One simultaneous finite family, together with both actual open foot
charts for each member of that SAME family. It stores actual selected charts,
not unrelated pointwise existence statements. -/
structure FinitePhysicalFootFamily
    (F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht) where
  refinement : FinitePhysicalRetainedFamily F
  bottomFoot : ∀ (i : Ib) (c : ℝ), c=0 ∨ c=1 →
    BottomPhysicalFootPairChart (refinement.bottom i).physical c
  topFoot : ∀ (j : Jt) (c : ℝ), c=0 ∨ c=1 →
    TopPhysicalFootPairChart (refinement.top j).physical c

omit [Fintype Ib] [Fintype Jt] in
/-- Add full open-foot consumers to an ALREADY selected simultaneous
refinement, without changing any of its coherent members or DS141 family. -/
theorem exists_foot_family_of_refinement
    {F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht}
    (Q : FinitePhysicalRetainedFamily F)
    (hdb0 : ∀ i, deriv (fun t => R.bottom_function ((Tb i).center t)) 0 < 0)
    (hdb1 : ∀ i, 0 < deriv (fun t => R.bottom_function ((Tb i).center t)) 1)
    (hdt0 : ∀ j, deriv (fun t => R.top_function ((Tt j).center t)) 0 < 0)
    (hdt1 : ∀ j, 0 < deriv (fun t => R.top_function ((Tt j).center t)) 1) :
    ∃ G : FinitePhysicalFootFamily F, G.refinement=Q := by
  classical
  exact ⟨{
    refinement := Q
    bottomFoot := fun i c hc => Classical.choice
      (ActualNativeHalfhandlePhysicalFaces.Bottom.exists_open_physical_foot_pair_chart
        (Q.bottom i).physical (hdb0 i) (hdb1 i) c hc)
    topFoot := fun j c hc => Classical.choice
      (ActualNativeHalfhandlePhysicalFaces.Top.exists_open_physical_foot_pair_chart
        (Q.top j).physical (hdt0 j) (hdt1 j) c hc) },rfl⟩

omit [Fintype Ib] [Fintype Jt] in
/-- ANY original finite DS141 family has a simultaneous physical refinement
and full literal physical-foot charts, from original signed derivative data. -/
theorem exists_finite_physical_foot_family
    (F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht)
    (hdb0 : ∀ i, deriv (fun t => R.bottom_function ((Tb i).center t)) 0 < 0)
    (hdb1 : ∀ i, 0 < deriv (fun t => R.bottom_function ((Tb i).center t)) 1)
    (hdt0 : ∀ j, deriv (fun t => R.top_function ((Tt j).center t)) 0 < 0)
    (hdt1 : ∀ j, 0 < deriv (fun t => R.top_function ((Tt j).center t)) 1) :
    Nonempty (FinitePhysicalFootFamily F) := by
  obtain ⟨Q⟩ := exists_finite_physical_refinement F
  obtain ⟨G,_⟩ := exists_foot_family_of_refinement Q hdb0 hdb1 hdt0 hdt1
  exact ⟨G⟩

end Poincare4D.ActualFinitePhysicalHalfhandleFamily
