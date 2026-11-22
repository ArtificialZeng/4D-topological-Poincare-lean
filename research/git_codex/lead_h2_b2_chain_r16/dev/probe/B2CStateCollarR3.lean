import B2CClosedIntervalFlow
import B2CStatementsR3
import B2CCollarRegularR2

noncomputable section
set_option autoImplicit false
open Set Function Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z}

omit [T2Space P] in
theorem state_height_on_closed_collar (S : MorseState D) : EqOn S.f D.base (closure D.N) :=
  closure_minimal S.fixed (isClosed_eq S.smooth.continuous D.smooth.continuous)

theorem state_field_on_closed_collar (S : MorseState D) {x : W U} (hx : x ∈ closure D.N) :
    S.V x = D.Vref x := by
  let v (y : W U) : TangentBundle fiveModel (W U) := ⟨y,S.V y⟩
  let w (y : W U) : TangentBundle fiveModel (W U) := ⟨y,D.Vref y⟩
  have hclosed : IsClosed {y | v y = w y} :=
    isClosed_eq S.V_smooth.continuous D.Vref_smooth.continuous
  have hfixed : D.N ⊆ {y | v y = w y} := fun y hy =>
    congrArg (fun vy : TangentSpace fiveModel y =>
      (⟨y,vy⟩ : TangentBundle fiveModel (W U))) (S.V_fixed y hy)
  exact congrArg (fun q : TangentBundle fiveModel (W U) => (q.2 : Fin 5 → ℝ))
    (closure_minimal hfixed hclosed hx)

theorem closed_collar_state_descent (hA : AdmissibleInputR3 Z D) (S : MorseState D)
    {x : W U} (hx : x ∈ closure D.N ∩ Z.carrier) : dfV fiveModel S.f S.V x < 0 := by
  have hv : dfV fiveModel S.f S.V x = dfV fiveModel S.f D.Vref x :=
    congrArg (fun v => NormedSpace.fromTangentSpace (S.f x)
      ((mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x) v)) (state_field_on_closed_collar S hx.1)
  rw [hv]
  have he : toFiveField (toNativeField D.Vref) = D.Vref :=
    funext (toFiveField_toNativeField D.Vref)
  rw [← he, toFiveField_rate S.f S.smooth, state_base_mfderiv_on_closed_collar S hx.1]
  have hr := hA.closed_collar_descent x hx
  rw [← he, toFiveField_rate D.base D.smooth] at hr
  exact hr

private theorem complete_state_curve_misses_faces (hA : AdmissibleInputR3 Z D)
    (S : MorseState D) {γ : ℝ → W U} (hγ : IsMIntegralCurve (I := fiveModel) γ S.V)
    (hZ : range γ ⊆ Z.carrier) (t : ℝ) : γ t ∉ Z.lower ∪ Z.upper := by
  intro hFace
  have hN : γ t ∈ closure D.N := subset_closure (D.faces_in (by
    rw [Z.boundary_eq]
    rcases hFace with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h))
  have hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.f :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth
  have hd : HasDerivAt (fun u => S.f (γ u)) (dfV fiveModel S.f S.V (γ t)) t := by
    rw [hasDerivAt_iff_hasFDerivAt]
    apply (hasMFDerivAt_iff_hasFDerivAt.mp
      ((hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp t (hγ t))).congr_fderiv
    apply ContinuousLinearMap.ext
    intro r
    change (mfderiv fiveModel 𝓘(ℝ,ℝ) S.f (γ t)) (r • S.V (γ t)) =
      r • dfV fiveModel S.f S.V (γ t)
    rw [map_smul]
    rfl
  have hneg := closed_collar_state_descent hA S ⟨hN, hZ (mem_range_self t)⟩
  have hfixed := state_height_on_closed_collar S hN
  rcases hFace with hlo | hhi
  · have he : S.f (γ t) = 0 := hfixed.trans (D.lower _ hlo)
    have hm : IsLocalMin (fun u => S.f (γ u)) t :=
      (show IsMinOn (fun u => S.f (γ u)) univ t by
        intro u _
        exact he.trans_le (S.range _ (hZ (mem_range_self u))).1).isLocalMin Filter.univ_mem
    exact (ne_of_lt hneg) (hd.deriv.symm.trans hm.deriv_eq_zero)
  · have he : S.f (γ t) = 1 := hfixed.trans (D.upper _ hhi)
    have hm : IsLocalMax (fun u => S.f (γ u)) t :=
      (show IsMaxOn (fun u => S.f (γ u)) univ t by
        intro u _
        exact (S.range _ (hZ (mem_range_self u))).2.trans_eq he.symm).isLocalMax Filter.univ_mem
    exact (ne_of_lt hneg) (hd.deriv.symm.trans hm.deriv_eq_zero)

/-- Any complete integral curve of the state field that stays in the actual
carrier misses the whole closed collar. This includes the connecting orbits. -/
theorem connecting_orbits_avoid_collar (hA : AdmissibleInputR3 Z D) (S : MorseState D)
    {γ : ℝ → W U} (hγ : IsMIntegralCurve (I := fiveModel) γ S.V)
    (hZ : range γ ⊆ Z.carrier) : Disjoint (range γ) (closure D.N) := by
  apply disjoint_left.mpr
  rintro x ⟨t,rfl⟩ hx
  obtain ⟨L⟩ := hA.collar_fibers (γ t) ⟨hx, hZ (mem_range_self t)⟩
  let η := fun s : ℝ => γ (s + t)
  have hη : IsMIntegralCurve (I := fiveModel) η S.V := hγ.comp_add t
  have hL : IsMIntegralCurveOn (I := fiveModel) L.line S.V (uIcc 0 L.time) := by
    intro s hs
    rw [state_field_on_closed_collar S (L.trace hs).1]
    exact L.product_field s hs
  have heq := b2c_integralCurveOn_Icc_eqOn (I := fiveModel)
    (S.V_smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)) hL
    (hη.isMIntegralCurveOn (uIcc 0 L.time)) left_mem_uIcc
    (L.start.trans (by simp [η]))
  have hface : η L.time ∈ Z.lower ∪ Z.upper := by
    rw [← heq right_mem_uIcc]
    exact L.face
  exact complete_state_curve_misses_faces hA S hγ hZ _ hface

omit [T2Space P] in
theorem hmark_of_admissibleR3 (hA : AdmissibleInputR3 Z D) (S : MorseState D)
    (p q : W U) : Disjoint (Crit S \ {p,q}) (closure D.N) :=
  Disjoint.mono_left sdiff_subset (critical_disjoint_closed_collarR2 hA.toAdmissibleInput S)

end Poincare4D.B2S
