import B2CBandFlowR3

noncomputable section
set_option autoImplicit false
open Set Function Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Analysis.ODE NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} (A : AdmissibleInputR3 D)

omit [T2Space P] in
private theorem collar_exit_fiber (A : AdmissibleInputR3 D) {x : W U} (hx : x ∈ closure D.N ∩ Z.carrier) :
    ∃ T : ℝ, ∃ L : ℝ → W U, L 0 = x ∧ (D.base (L T) = 0 ∨ D.base (L T) = 1) ∧
      MapsTo L (uIcc 0 T) (closure D.N ∩ Z.carrier) ∧
      IsMIntegralCurveOn (I := fiveModel) L D.Vref (uIcc 0 T) := by
  have hcover : x ∈ A.low ∪ A.high ∪ A.side := by rwa [← A.partition]
  rcases hcover with (hl | hh) | hs
  · obtain ⟨T,hT,L,hL,hend,htrace,hV⟩ := A.low_fiber x hl
    rw [← uIcc_of_le hT] at htrace hV
    refine ⟨T,L,hL,Or.inl (D.lower _ hend),?_,hV⟩
    intro t ht
    rw [A.partition]
    exact Or.inl (Or.inl (htrace ht))
  · obtain ⟨T,hT,L,hL,hend,htrace,hV⟩ := A.high_fiber x hh
    rw [← uIcc_of_ge hT] at htrace hV
    refine ⟨T,L,hL,Or.inr (D.upper _ hend),?_,hV⟩
    intro t ht
    rw [A.partition]
    exact Or.inl (Or.inr (htrace ht))
  · obtain ⟨L,hL,htrace,hV,htime⟩ := A.side_fiber x hs
    have hR := D.range x hx.2
    let T := D.base x
    have hsub : uIcc 0 T ⊆ Icc (D.base x - 1) (D.base x) := by
      rw [uIcc_of_le hR.1]
      exact Icc_subset_Icc (sub_nonpos.mpr hR.2) le_rfl
    have he : D.base (L T) = 0 := (htime _ (hsub right_mem_uIcc)).trans (sub_self _)
    refine ⟨T,L,hL,Or.inl he,?_,fun t ht => (hV t (hsub ht)).mono hsub⟩
    exact fun _ ht => b2c_side_in_fixed_carrier A (htrace (hsub ht))

/-- Strong form of the positive review argument. A complete trajectory of
the state field that stays in the carrier never reaches a fixed collar
point, including the closed edge of that collar. -/
theorem connecting_orbits_avoid_collarR3 (A : AdmissibleInputR3 D) (S : MorseState D)
    {γ : ℝ → W U} (hγ : IsMIntegralCurve (I := fiveModel) γ S.V)
    (hZ : range γ ⊆ Z.carrier) : Disjoint (range γ) (closure D.N) := by
  apply disjoint_left.mpr
  rintro x ⟨t,rfl⟩ hx
  obtain ⟨T,L,h₀,hend,htrace,hV⟩ := collar_exit_fiber A ⟨hx,hZ (mem_range_self t)⟩
  have hcl := b2c_field_eq_on_closed D.N S.V_smooth D.Vref_smooth S.V_fixed
  have hint : IsMIntegralCurveOn (I := fiveModel) L S.V (uIcc 0 T) := by
    intro s hs
    rw [hcl _ (htrace hs).1]
    exact hV s hs
  let η := fun s : ℝ => γ (s+t)
  have hEq := b2c_integralCurveOn_Icc_eqOn (I := fiveModel)
    (S.V_smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)) hint
    ((hγ.comp_add t).isMIntegralCurveOn (uIcc 0 T)) left_mem_uIcc
    (h₀.trans (by simp [η]))
  have he : L T = γ (T+t) := hEq right_mem_uIcc
  let τ := T+t
  have hτ : γ τ ∈ closure D.N ∩ Z.carrier := he ▸ htrace right_mem_uIcc
  have hEnd : S.f (γ τ) = 0 ∨ S.f (γ τ) = 1 := by
    rw [b2c_band_height_eq_closed S hτ.1]
    exact he ▸ hend
  have hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.f :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth
  have rate := hasDerivAt_df_comp_integralCurve S.f hf S.V hγ τ
  have hNeg : dfV fiveModel S.f S.V (γ τ) < 0 := S.negative _ hτ.2 (fun h =>
    disjoint_left.mp (critical_disjoint_closed_collarR2 A.toAdmissibleInput S) ⟨hτ.2,h⟩ hτ.1)
  rcases hEnd with hlo | hhi
  · have hmin : IsLocalMin (fun r => S.f (γ r)) τ :=
      (show IsMinOn (fun r => S.f (γ r)) univ τ by
        intro r _
        exact hlo.trans_le (S.range _ (hZ (mem_range_self r))).1).isLocalMin Filter.univ_mem
    exact (ne_of_lt hNeg) (rate.deriv.symm.trans hmin.deriv_eq_zero)
  · have hmax : IsLocalMax (fun r => S.f (γ r)) τ :=
      (show IsMaxOn (fun r => S.f (γ r)) univ τ by
        intro r _
        exact (S.range _ (hZ (mem_range_self r))).2.trans_eq hhi.symm).isLocalMax Filter.univ_mem
    exact (ne_of_lt hNeg) (rate.deriv.symm.trans hmax.deriv_eq_zero)

omit [T2Space P] in
theorem b2c_frontier_in_fixed_of_A3 (D : BoundaryData Z)
    (hA3 : frontier Z.carrier ⊆ Z.boundary) : frontier Z.carrier ⊆ D.N :=
  hA3.trans D.faces_in

end Poincare4D.B2S
