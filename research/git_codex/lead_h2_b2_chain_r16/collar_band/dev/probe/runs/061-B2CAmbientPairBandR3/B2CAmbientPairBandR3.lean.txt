import B2CActivePairWindowR3
import B2CNormalizeReferenceR3
import B2CCompactWindowStripR3
import B2CNativeWindowOrderR2

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {A : AdmissibleInputR3 D}

/-- The ambient height in the chosen closed window has no extra critical
points, is compact and avoids the physical boundary. Side collar points
are permitted in the window. No strip field or cutoff is included. -/
structure B2CAmbientPairBand (S : AdmissibleState A) (p q : W U) where
  a : ℝ
  b : ℝ
  a_in : A.δ < a
  b_in : b < 1 - A.δ
  hp : S.val.f p ∈ Ioo a b
  hq : S.val.f q ∈ Ioo a b
  compact : IsCompact (S.val.f ⁻¹' Icc a b)
  physically_interior : ∀ x ∈ S.val.f ⁻¹' Icc a b, nativeModel.IsInteriorPoint x
  pair_only : ∀ x, S.val.f x ∈ Icc a b → IsCriticalPointAt nativeModel S.val.f x → x = p ∨ x = q

def B2CAmbientPairBandSupply (A : AdmissibleInputR3 D) : Prop :=
  ∀ (S : AdmissibleState A), InjOn S.val.f (Crit S.val) →
    ∀ p q, (p,q) ∈ B2CInversions S.val →
      (∀ x ∈ Crit S.val, S.val.f x ∉ Ioo (S.val.f p) (S.val.f q)) →
      Nonempty (B2CAmbientPairBand S p q)

variable [SigmaCompactSpace (W U)]

theorem active_pair_window_of_ambient_band {S : AdmissibleState A} {p q : W U}
    (hinv : (p,q) ∈ B2CInversions S.val) (Wn : B2CAmbientPairBand S p q) :
    Nonempty (B2CActivePairWindow S p q) := by
  let T := S.val
  let a := Wn.a
  let b := Wn.b
  have hFin : {x | T.f x ∈ Icc a b ∧ IsCriticalPointAt nativeModel T.f x}.Finite :=
    ((finite_singleton p).union (finite_singleton q)).subset
      (fun x hx => (Wn.pair_only x hx.1 hx.2).elim (fun h => Or.inl h) (fun h => Or.inr h))
  have ha (x) (hx : T.f x = a) : ¬ IsCriticalPointAt nativeModel T.f x := by
    intro hc
    have hab : a ≤ b := (Wn.hp.1.trans Wn.hp.2).le
    have hx' : T.f x ∈ Icc a b := hx.symm ▸ (show a ∈ Icc a b from ⟨le_rfl,hab⟩)
    rcases Wn.pair_only x hx' hc with rfl | rfl
    · exact Wn.hp.1.ne hx.symm
    · exact Wn.hq.1.ne hx.symm
  have hb (x) (hx : T.f x = b) : ¬ IsCriticalPointAt nativeModel T.f x := by
    intro hc
    have hab : a ≤ b := (Wn.hp.1.trans Wn.hp.2).le
    have hx' : T.f x ∈ Icc a b := hx.symm ▸ (show b ∈ Icc a b from ⟨hab,le_rfl⟩)
    rcases Wn.pair_only x hx' hc with rfl | rfl
    · exact Wn.hp.2.ne hx
    · exact Wn.hq.2.ne hx
  have hCar (x) (hx : T.f x ∈ Icc a b) (hc : IsCriticalPointAt nativeModel T.f x) : x ∈ Crit T := by
    rcases Wn.pair_only x hx hc with rfl | rfl
    · exact hinv.1
    · exact hinv.2.1
  have hRoom (x) (hx : T.f x ∈ Icc a b) (hc : IsCriticalPointAt nativeModel T.f x) :
      x ∈ bandOrderingRoom D := by
    have h := hCar x hx hc
    exact ⟨⟨(T.critical_interior x h.1 h.2).1,
      disjoint_left.mp (critical_disjoint_closed_collarR2 A.toAdmissibleInput T) h⟩,
      state_critical_native_interior T h⟩
  obtain ⟨Ch,hCh⟩ := b2c_native_chart_background_in_room T.smooth Wn.compact hFin ha hb
    (fun x hx hc => T.nondegenerate x (hCar x hx hc).1 hc) Wn.physically_interior
    (bandOrderingRoom D) (bandOrderingRoom_open D) hRoom
  let K := (closure D.N ∩ Z.carrier) ∩ T.f ⁻¹' Icc a b
  have hK : IsCompact K := Z.compact.of_isClosed_subset
    ((isClosed_closure.inter Z.compact.isClosed).inter (isClosed_Icc.preimage T.smooth.continuous))
    (inter_subset_left.trans inter_subset_right)
  let V := toNativeField T.V
  have hVs := toNativeField_smooth T.V T.V_smooth
  have hVeq := b2c_field_eq_on_closed D.N T.V_smooth D.Vref_smooth T.V_fixed
  have hunit (x : W U) (hx : x ∈ K) :
      (mfderiv nativeModel 𝓘(ℝ,ℝ) T.f x (V x) : ℝ) = -1 := by
    have hS := b2c_active_fixed_point_side (S := T) A hx.1 Wn.a_in Wn.b_in hx.2
    have h := A.side_unit x hS
    have e : toFiveField (toNativeField D.Vref) = D.Vref :=
      funext (toFiveField_toNativeField D.Vref)
    rw [← e, toFiveField_rate D.base D.smooth] at h
    have hv : V x = toNativeField D.Vref x :=
      congrArg (mfderiv fiveModel nativeModel (modelChange U).symm x) (hVeq x hx.1.1)
    rw [hv, state_base_mfderiv_on_closed_collar T hx.1.1]
    exact h
  obtain ⟨Bg,hBg⟩ := native_background_fixed_at_unit_field T.smooth Ch.background hK V hVs
    (fun x hx => Wn.physically_interior x hx.2) hunit
  let Ch' : NativeChartBackground U T.f a b := {Ch with background := Bg}
  obtain ⟨G,hG,htan,_,hVg⟩ := b2c_relative_gradient_strip_with_background_germ T.smooth Ch'
  have hCharts (x) (hx : x ∈ Ch'.crit) :
      (G.chart x hx).χ '' Metric.ball 0 (G.chart x hx).R' ⊆ bandOrderingRoom D := by
    rw [(hG x hx).1,(hG x hx).2]
    exact hCh x hx
  have hBand : B2CActiveStripBand A T G := by
    refine ⟨Wn.a_in,Wn.b_in,?_, active_defect_inside_of_chart_room hCharts⟩
    intro x hx hw
    have hFixed := hVg x (fun r hr h => (hCh r hr h).1.2 hx.1)
    rw [hFixed]
    change mfderiv nativeModel fiveModel (modelChange U) x (Bg.V x) = T.V x
    rw [hBg x ⟨hx,hw⟩]
    exact toFiveField_toNativeField T.V x
  have hpc : p ∈ Ch'.crit := (Ch'.critical p).mpr ⟨Wn.hp,hinv.1.2⟩
  have hqc : q ∈ Ch'.crit := (Ch'.critical q).mpr ⟨Wn.hq,hinv.2.1.2⟩
  have hPair' (x) (hx : x ∈ Ch'.crit) : x = p ∨ x = q := by
    have he := (Ch'.critical x).mp hx
    exact Wn.pair_only x (Ioo_subset_Icc_self he.1) he.2
  exact ⟨⟨a,b,Ch'.crit,G,hBand,Ch'.critical,hPair',hpc,hqc,hCharts,htan⟩⟩

omit [T2Space P] [SigmaCompactSpace (W U)] in
/-- A competing ambient critical point between the two current heights
prevents this global-strip input. It may lie outside the carrier. -/
theorem ambient_pair_band_empty_of_extra_critical {S : AdmissibleState A} {p q x : W U}
    (hpx : S.val.f p < S.val.f x) (hxq : S.val.f x < S.val.f q)
    (hc : IsCriticalPointAt nativeModel S.val.f x) (hp : x ≠ p) (hq : x ≠ q) :
    IsEmpty (B2CAmbientPairBand S p q) :=
  ⟨fun B => (B.pair_only x ⟨B.hp.1.le.trans hpx.le,hxq.le.trans B.hq.2.le⟩ hc).elim hp hq⟩

theorem b2s2R3_of_ambient_pair_bands (win : B2CAmbientPairBandSupply A) : B2S2R3 A := by
  apply b2s2R3_of_active_pair_windows
  intro S hs p q hinv hadj
  obtain ⟨Wn⟩ := win S hs p q hinv hadj
  exact active_pair_window_of_ambient_band hinv Wn

end Poincare4D.B2S
