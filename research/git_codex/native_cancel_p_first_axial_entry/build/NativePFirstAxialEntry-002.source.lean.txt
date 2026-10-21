import NativePFirstAxialEntryHelpers

/-! Actual first axial-annulus entry. Faithful source port/specialization of
CancelFlow1834--1889, replacing its prebuilt cancellationFlow by the supplied
arbitrary actual same-field Phi. The whole preceding closed-ball segment is
proved by the actual outer-sphere barrier; no stay/first-hit premise is added. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PFirstAxialEntry
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
open NativePFirstAxialEntryTargets NativePInnerAngularExitTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Exact original-data consumer. The same rhoS is selected once from the
frozen p-inner-angular supplier and carries all old cutoff/weight controls. -/
theorem nativePFirstAxialEntryTarget_holds :
    nativePFirstAxialEntryTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hΦ
  obtain ⟨ρs,hAs,hsB,hcut,hweight,hexit⟩ :=
    PInnerAngularExit.nativePInnerAngularExitWithControlsTarget_holds
      D F hg hp hq hε hchart hlt C K G Φ hΦ
  have hBpos : 0<C.data.ρB := C.data.rhoA_pos.trans_le (hAs.trans hsB.le)
  refine ⟨ρs,hAs,hsB,hcut,hweight,fun x hx=>?_⟩
  obtain ⟨t₀,ht₀,hexit₀⟩ := hexit x hx
  have hγ : Continuous (fun t:ℝ=>Φ t x) := (hΦ x).continuous
  have hinv : ∀ t : ℝ, 0≤t →
      (∀ s∈Icc 0 t,Φ s x∉pAxialAnnulus C K ρs) →
      ∀ s∈Icc 0 t,Φ s x∈pClosedBall C := by
    intro t _ hno
    have hQ : IsClosed {s:ℝ | Φ s x∈pClosedBall C} :=
      (isCompact_closedBall C).isClosed.preimage hγ
    refine Icc_subset_of_isClosed_of_step hQ (by
      change Φ 0 x∈pClosedBall C
      rw [Φ.map_zero_apply]
      exact inner_subset_closedBall C K hsB.le hx) fun s hs hIcc=>?_
    have hsW : Φ s x∈pClosedBall C := hIcc (right_mem_Icc.2 hs.1)
    have hs1 : Φ s x∈pInnerAngularRegion C K ρs := by
      have hU : Φ s x∈pInnerAngularRegion C K ρs∪pAxialAnnulus C K ρs :=
        (closedBall_eq_union C K hsB.le) ▸ hsW
      exact hU.resolve_right (hno s ⟨hs.1,hs.2.le⟩)
    have hρ := closedBall_inverse_norm C hsW
    have hT := closedBall_target C hsW
    rcases hρ.lt_or_eq with hρlt | hρeq
    · have hmem : Φ s x∈(D.chart p hp).χ '' {y | morseNorm 5 y<C.data.ρB} :=
        ⟨(D.chart p hp).χ.symm (Φ s x),hρlt,(D.chart p hp).χ.right_inv hT⟩
      have hev : ∀ᶠ u in 𝓝 s,Φ u x∈(D.chart p hp).χ '' {y | morseNorm 5 y<C.data.ρB} :=
        hγ.continuousAt.preimage_mem_nhds ((isOpen_innerBall C).mem_nhds hmem)
      change ∀ᶠ u in 𝓝[>] s,Φ u x∈pClosedBall C
      filter_upwards [nhdsWithin_le_nhds hev] with u hu
      obtain ⟨y,hy,heq⟩ := hu
      exact ⟨y,(show morseNorm 5 y<C.data.ρB from hy).le,heq⟩
    · have hB : K.τ^2/4≤CancelModel.axialDefect C.e₁ ((D.chart p hp).χ.symm (Φ s x)) := by
        have hy := PInnerAngularExit.inverse_mem C K hsB.le hs1
        rcases hy with h | h
        · exfalso
          rw [hρeq] at h
          linarith [hsB]
        · exact h.2.2
      have hy3 : morseNorm 5 ((D.chart p hp).χ.symm (Φ s x))^2<3*k.ε := by
        have hsq := pow_le_pow_left₀ (ModelField.morseNorm_nonneg ((D.chart p hp).χ.symm (Φ s x))) hρeq.le 2
        exact hsq.trans_lt (PInnerAngularExit.rhoB_sq_lt_three C hε hchart)
      have hd := morseNormSq_rate k Φ hΦ x s
        ⟨(D.chart p hp).χ.symm (Φ s x),hy3,(D.chart p hp).χ.right_inv hT⟩
      have hneg := POuterSphereInward.outer_sphere_dot_negative D F hg hp hq hε hchart hlt C K G hρeq hB
      have hev := eventually_lt_of_hasDerivAt_neg (by linarith :
        2*CancelModel.dot ((D.chart p hp).χ.symm (Φ s x))
          (PChartFlowRates.actualPVelocity k ((D.chart p hp).χ.symm (Φ s x)))<0) hd
      have heT : ∀ᶠ u in 𝓝[>] s,Φ u x∈(D.chart p hp).χ.target :=
        nhdsWithin_le_nhds (hγ.continuousAt.preimage_mem_nhds
          ((D.chart p hp).χ.open_target.mem_nhds hT))
      change ∀ᶠ u in 𝓝[>] s,Φ u x∈pClosedBall C
      filter_upwards [hev,heT] with u huN huT
      rw [hρeq] at huN
      have huB : morseNorm 5 ((D.chart p hp).χ.symm (Φ u x))≤C.data.ρB :=
        ((pow_lt_pow_iff_left₀ (ModelField.morseNorm_nonneg _) hBpos.le two_ne_zero).1 huN).le
      exact mem_closedBall_of_target C huT huB
  have hhit : ∃ s∈Icc 0 t₀,Φ s x∈pAxialAnnulus C K ρs := by
    by_contra h
    push Not at h
    have hW := hinv t₀ ht₀ h t₀ (right_mem_Icc.2 ht₀)
    have hU : Φ t₀ x∈pInnerAngularRegion C K ρs∪pAxialAnnulus C K ρs :=
      (closedBall_eq_union C K hsB.le) ▸ hW
    exact hexit₀ (hU.resolve_right (h t₀ (right_mem_Icc.2 ht₀)))
  obtain ⟨s₀,hs₀,hs₀A,hmin⟩ := exists_first_time (isCompact_annulus C K hAs).isClosed hγ hhit
  refine ⟨s₀,hs₀.1,hs₀A,fun s hs=>?_⟩
  rcases hs.2.eq_or_lt with heq | hlt₀
  · rw [heq]
    exact annulus_subset_closedBall C K ρs hs₀A
  · exact hinv s hs.1 (fun u hu=>hmin u ⟨hu.1,hu.2.trans_lt hlt₀⟩) s (right_mem_Icc.2 hs.1)

#print axioms nativePFirstAxialEntryTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.PFirstAxialEntry
