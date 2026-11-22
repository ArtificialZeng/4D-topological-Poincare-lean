import B2CStateCollarR3
import B2SOriginalLowerModelSection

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

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

/-- The actual normalized strip is only required to agree with the
reference where the protected fiber traverses its active band. -/
def B2CStripCollarAgreement (C : NativePair S) : Prop :=
  ∀ x ∈ closure D.N ∩ Z.carrier, S.f x ∈ Ioo C.a C.b → C.strip.V x = D.Vref x

private theorem crossing_orbit_disjoint_collarR3 (hA : AdmissibleInputR3 Z D)
    (X : OneCrossing C) (hV : B2CStripCollarAgreement C) :
    Disjoint (range X.gamma) (closure D.N) := by
  apply disjoint_left.mpr
  rintro x ⟨t,rfl⟩ hx
  have hz : X.gamma t ∈ Z.carrier :=
    interior_subset (C.tube_in (X.in_tube (mem_range_self t))).1
  obtain ⟨L⟩ := hA.collar_fibers (X.gamma t) ⟨hx,hz⟩
  let u := S.f (X.gamma t)
  have hbase : D.base (X.gamma t) = u := (state_height_on_closed_collar S hx).symm
  have hL (s : ℝ) (hs : s ∈ uIcc 0 L.time) : S.f (L.line s) = u - s := by
    rw [state_height_on_closed_collar S (L.trace hs).1, L.product_height s hs, hbase]
  have hu : S.f C.p < u ∧ u < S.f C.q := originalOrbit_strict_heights X t
  have huB : u ∈ Ioo C.a C.b :=
    ⟨C.window.2.1.trans hu.1,hu.2.trans C.window.2.2.2.1⟩
  obtain ⟨z,hzB,hzEdge,hzBad⟩ : ∃ z ∈ Ioo C.a C.b, u - z ∈ uIcc 0 L.time ∧
      z ∉ Ioo (S.f C.p) (S.f C.q) := by
    rcases L.face with hlo | hhi
    · have he : u - L.time = 0 :=
        (hL _ right_mem_uIcc).symm.trans
          ((state_height_on_closed_collar S (L.trace right_mem_uIcc).1).trans
            (D.lower _ hlo))
      let z := (C.a + S.f C.p) / 2
      have haz : C.a < z := by dsimp [z]; linarith [C.window.2.1]
      have hzp : z < S.f C.p := by dsimp [z]; linarith [C.window.2.1]
      refine ⟨z,⟨haz,hzp.trans (hu.1.trans huB.2)⟩,mem_uIcc_of_le ?_ ?_,
        fun hi => (not_lt_of_ge hzp.le) hi.1⟩
      · linarith [hu.1]
      · linarith [C.window.1]
    · have he : u - L.time = 1 :=
        (hL _ right_mem_uIcc).symm.trans
          ((state_height_on_closed_collar S (L.trace right_mem_uIcc).1).trans
            (D.upper _ hhi))
      let z := (S.f C.q + C.b) / 2
      have hzb : z < C.b := by dsimp [z]; linarith [C.window.2.2.2.1]
      have hqz : S.f C.q < z := by dsimp [z]; linarith [C.window.2.2.2.1]
      refine ⟨z,⟨huB.1.trans (hu.2.trans hqz),hzb⟩,mem_uIcc_of_ge ?_ ?_,
        fun hi => (not_lt_of_ge hqz.le) hi.2⟩
      · linarith [C.window.2.2.2.2]
      · linarith [hu.2]
  let T := u - z
  have hsub : uIcc 0 T ⊆ uIcc 0 L.time := uIcc_subset_uIcc left_mem_uIcc hzEdge
  have hb (s : ℝ) (hs : s ∈ uIcc 0 T) : S.f (L.line s) ∈ Ioo C.a C.b := by
    rw [hL s (hsub hs)]
    apply (show OrdConnected (Ioo C.a C.b) by infer_instance).uIcc_subset huB hzB
    rcases le_total 0 T with ht | ht
    · rw [uIcc_of_le ht] at hs
      exact mem_uIcc_of_ge (by dsimp [T] at hs; linarith [hs.2]) (by linarith [hs.1])
    · rw [uIcc_of_ge ht] at hs
      exact mem_uIcc_of_le (by linarith [hs.2]) (by dsimp [T] at hs; linarith [hs.1])
  have hL' : IsMIntegralCurveOn (I := fiveModel) L.line C.strip.V (uIcc 0 T) := by
    intro s hs
    rw [hV _ (L.trace (hsub hs)) (hb s hs)]
    exact (L.product_field s (hsub hs)).mono hsub
  let γ := fun s : ℝ => X.gamma (s+t)
  have hg : IsMIntegralCurve (I := fiveModel) X.gamma C.strip.V := by
    rw [crossing_gamma_eq_flow X]
    exact C.flow.integral _
  have he := b2c_integralCurveOn_Icc_eqOn (I := fiveModel)
    (C.strip.smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)) hL'
    ((hg.comp_add t).isMIntegralCurveOn (uIcc 0 T)) left_mem_uIcc
    (L.start.trans (by simp [γ]))
  have hEq : S.f (X.gamma (T+t)) = z := by
    change S.f (γ T) = z
    rw [← he right_mem_uIcc, hL T (hsub right_mem_uIcc)]
    simp [T]
  exact hzBad (hEq ▸ originalOrbit_strict_heights X (T+t))

theorem hclear_of_collared_stripR3 (hA : AdmissibleInputR3 Z D)
    (X : OneCrossing C) (hV : B2CStripCollarAgreement C) :
    closure (range X.gamma) ⊆ originalCancellationRoom D := by
  intro x hx
  refine ⟨(C.tube_in (crossing_closure_subset_tube X hx)).1,?_⟩
  rw [crossing_closure_range X] at hx
  intro hm
  rcases hx with h | h
  · exact disjoint_left.mp (crossing_orbit_disjoint_collarR3 hA X hV) h hm
  · have hc : x ∈ Crit S := by
      rcases h with h | h
      · exact (mem_singleton_iff.mp h).symm ▸ C.pcrit
      · exact (mem_singleton_iff.mp h).symm ▸ C.qcrit
    exact disjoint_left.mp (critical_disjoint_closed_collarR2 hA.toAdmissibleInput S) hc hm

/-- Even if the connecting orbit is clear, old clearance forces unit speed
at every marked point in the active band. The zero-time slice is in the sweep. -/
theorem hOld_obstructed_by_marked_nonunitR3 {x : W U}
    (hx : x ∈ closure D.N) (hband : S.f x ∈ Ioo C.a C.b)
    (hunit : dfV fiveModel S.f C.strip.V x ≠ -1) :
    ¬ (originalSweep C (C.b - C.a) (originalStripUnitDefect C) ∩
      S.f ⁻¹' Ioo C.a C.b ⊆ originalCancellationRoom D) := by
  intro h
  have hxB := subset_closure (show x ∈ {y | S.f y ∈ Icc C.a C.b ∧
    dfV fiveModel S.f C.strip.V y ≠ -1} from ⟨Ioo_subset_Icc_self hband,hunit⟩)
  have hlen : 0 ≤ C.b - C.a := sub_nonneg.mpr (hband.1.trans hband.2).le
  have hs : x ∈ originalSweep C (C.b - C.a) (originalStripUnitDefect C) :=
    ⟨(0,x),⟨⟨by linarith,hlen⟩,hxB⟩,C.flow.initial x⟩
  exact (h ⟨hs,hband⟩).2 hx

theorem b2s7R3_of_collared_native_pairs (D : BoundaryData Z)
    (halign : AdmissibleInputR3 Z D → ∀ (S : MorseState D) (C : NativePair S),
      OneCrossing C → B2CStripCollarAgreement C)
    (hold : AdmissibleInputR3 Z D → ∀ (S : MorseState D) (C : NativePair S),
      OneCrossing C → originalSweep C (C.b - C.a) (originalStripUnitDefect C) ∩
        S.f ⁻¹' Ioo C.a C.b ⊆ originalCancellationRoom D) : B2S7R3 D := by
  intro hA S C X
  exact b2s7R2_holds D S C X
    ⟨hclear_of_collared_stripR3 hA X (halign hA S C X),
      hold hA S C X, hmark_of_admissibleR3 hA S _ _⟩

end Poincare4D.B2S
