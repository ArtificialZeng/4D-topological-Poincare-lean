import H1I3NativePeriodicApproximation
import Mathlib.Topology.Piecewise

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3SmoothMiddle.PreparedTipPair
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3NativePeriodic I3SmoothMiddle
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
  {s : Side} {p q : W U} {L A : Path p q}
  (T : PreparedTipPair R m b N s L A)

theorem a_sample_protected : T.sampleTime T.a ∈ T.protectedClosed := by
  rw [T.a_exact]
  exact T.left_samples_protected le_rfl (by linarith [T.ε_pos])

theorem d_sample_protected : T.sampleTime T.d ∈ T.protectedClosed := by
  rw [T.d_exact]
  exact T.right_samples_protected (by linarith [T.ε_pos]) le_rfl

theorem lower_middle_frontier {t : I} (ht : t ∈ frontier (Icc T.a T.d)) :
    t = T.a ∨ t = T.d := by
  rw [frontier, isClosed_Icc.closure_eq] at ht
  by_contra! h
  have hi : t ∈ Ioo T.a T.d := ⟨lt_of_le_of_ne ht.1.1 h.1.symm,lt_of_le_of_ne ht.1.2 h.2⟩
  have hOpen : IsOpen (Ioo T.a T.d) := isOpen_Ioo
  have hi' : t ∈ interior (Ioo T.a T.d) := by rwa [hOpen.interior_eq]
  exact ht.2 (interior_mono Ioo_subset_Icc_self hi')

/-- Paste a protected periodic read on the exact middle cut and use the old
class bridge, keeping the old lower path, feet, band and tip germs. -/
theorem lower_class_of_protected_read (g : ℝ → PhysicalInterior U) (hg : Continuous g)
    (he : EqOn g T.nativeCurve T.protectedClosed)
    (hc : ∀ t ∈ Icc T.a T.d, (t,(g (T.sampleTime t)).val) ∈ T.middle.control.domain) :
    ∃ K : Path p q, ∃ H : T.lower.Homotopy K,
      (∀ t ∈ Icc T.a T.d, K t = (g (T.sampleTime t)).val) ∧
      EqOn K T.lower (Icc T.a T.d)ᶜ ∧
      (∀ z, (T.lowerHom.trans H) z ∈ X ∩ H1.band R m b) ∧
      (∀ t : I, (t:ℝ) ≤ 3*T.ε/4 → K t =
        tipGerm T.leftBox T.leftTangent true (insertedTipTime true true T.ε t)) ∧
      (∀ t : I, (t:ℝ) ≤ 3*T.ε/4 → K.symm t =
        tipGerm T.rightBox T.rightTangent false (insertedTipTime false true T.ε t)) := by
  classical
  let J := Icc T.a T.d
  let read : I → W U := fun t => (g (T.sampleTime t)).val
  have hRead : Continuous read := by
    apply continuous_subtype_val.comp (hg.comp _)
    unfold sampleTime
    fun_prop
  have hEq (t : I) (ht : t ∈ J) (hp : T.sampleTime t ∈ T.protectedClosed) :
      read t = T.lower t :=
    (congrArg Subtype.val (he hp)).trans (T.nativeCurve_sample ht)
  have hseam (t : I) (ht : t ∈ frontier J) : read t = T.lower t := by
    rcases T.lower_middle_frontier ht with h | h
    · subst t
      exact hEq _ ⟨le_rfl,T.a_lt_d.le⟩ T.a_sample_protected
    · subst t
      exact hEq _ ⟨T.a_lt_d.le,le_rfl⟩ T.d_sample_protected
  have h₀ : (0 : I) ∉ J := fun h => (not_le_of_gt T.a_pos) h.1
  have h₁ : (1 : I) ∉ J := fun h => (not_le_of_gt T.d_lt_one) h.2
  let K : Path p q :=
    ⟨⟨J.piecewise read T.lower,hRead.piecewise hseam T.lower.continuous⟩,
      (piecewise_eq_of_notMem J read T.lower h₀).trans T.lower.source,
      (piecewise_eq_of_notMem J read T.lower h₁).trans T.lower.target⟩
  have hmid (t : I) (ht : t ∈ J) : K t = read t := piecewise_eq_of_mem J read T.lower ht
  have hout : EqOn K T.lower Jᶜ := fun _ ht => piecewise_eq_of_notMem J read T.lower ht
  have hnear : K.toContinuousMap ∈ T.middle.neighborhood := by
    intro t ht
    change (t,K t) ∈ T.middle.control.domain
    rw [hmid t ht]
    exact hc t ht
  have hprotected (t : I) (ht : T.sampleTime t ∈ T.protectedClosed) : K t = T.lower t := by
    by_cases hj : t ∈ J
    · exact (hmid t hj).trans (hEq t hj ht)
    · exact hout hj
  have hleft (t : I) (ha : T.ε/2 ≤ (t:ℝ)) (hd : (t:ℝ) ≤ 3*T.ε/4) : K t = T.lower t :=
    hprotected t (T.left_samples_protected ha hd)
  have hright (t : I) (ha : T.ε/2 ≤ (t:ℝ)) (hd : (t:ℝ) ≤ 3*T.ε/4) :
      K.symm t = T.lower.symm t := by
    change K (unitInterval.symm t) = T.lower (unitInterval.symm t)
    apply hprotected
    apply T.right_samples_protected <;> rw [reverse_time_depth] <;> linarith
  obtain ⟨H,hold,hl,hr⟩ := T.protected_middle_replacement K hnear hout hleft hright
  exact ⟨K,H,hmid,hout,hold,hl,hr⟩

/-- A genuinely smoothed periodic middle with the original old-set relative class. -/
theorem native_smooth_middle_in_original_class :
    let _ := physicalAtlas U
    ∃ g : ℝ → PhysicalInterior U, ∃ K : Path p q, ∃ H : T.lower.Homotopy K,
      ContMDiff 𝓘(ℝ) physicalModel ∞ g ∧ Periodic g 1 ∧
      EqOn g T.nativeCurve T.protectedClosed ∧
      (∀ t ∈ Icc T.a T.d, K t = (g (T.sampleTime t)).val) ∧
      EqOn K T.lower (Icc T.a T.d)ᶜ ∧
      (∀ z, (T.lowerHom.trans H) z ∈ X ∩ H1.band R m b) ∧
      (∀ t : I, (t:ℝ) ≤ 3*T.ε/4 → K t =
        tipGerm T.leftBox T.leftTangent true (insertedTipTime true true T.ε t)) ∧
      (∀ t : I, (t:ℝ) ≤ 3*T.ε/4 → K.symm t =
        tipGerm T.rightBox T.rightTangent false (insertedTipTime false true T.ε t)) := by
  let _ := physicalAtlas U
  obtain ⟨g,hg,hp,he,hc⟩ := T.native_periodic_smoothing
  obtain ⟨K,H,hmid,hout,hold,hl,hr⟩ :=
    T.lower_class_of_protected_read g hg.continuous he hc
  exact ⟨g,K,H,hg,hp,he,hmid,hout,hold,hl,hr⟩

/-- Retain the original selected whiskers, lower homotopy and upper side class.
The supplied pair is the one on the same whiskered upper path. -/
theorem native_smooth_middle_with_whiskers
    {p₀ q₀ : W U} {γ δ : Path p₀ q₀} (Δ : γ.Homotopy δ)
    (left : Path p p₀) (right : Path q₀ q)
    (ηL : ((left.trans γ).trans right).Homotopy L)
    (T₀ : PreparedTipPair R m b N s L ((left.trans δ).trans right))
    (hηL : ∀ z, ηL z ∈ X ∩ H1.band R m b)
    (hleft : ∀ t, left t ∈ H1.band R m b)
    (hright : ∀ t, right t ∈ H1.band R m b)
    (hΔ : ∀ z, Δ z ∈ H1.band R m b) :
    let _ := physicalAtlas U
    ∃ g : ℝ → PhysicalInterior U, ∃ K : Path p q, ∃ H : T₀.lower.Homotopy K,
      ContMDiff 𝓘(ℝ) physicalModel ∞ g ∧ Periodic g 1 ∧
      EqOn g T₀.nativeCurve T₀.protectedClosed ∧
      (∀ t ∈ Icc T₀.a T₀.d, K t = (g (T₀.sampleTime t)).val) ∧
      EqOn K T₀.lower (Icc T₀.a T₀.d)ᶜ ∧
      (∀ z, (ηL.trans (T₀.lowerHom.trans H)) z ∈ X ∩ H1.band R m b) ∧
      (∀ z, (((ηL.trans (T₀.lowerHom.trans H)).symm.trans
          (I3Collar.whiskerHomotopy left right Δ)).trans T₀.upperHom) z ∈ H1.band R m b) ∧
      (∀ t : I, (t:ℝ) ≤ 3*T₀.ε/4 → K t =
        tipGerm T₀.leftBox T₀.leftTangent true (insertedTipTime true true T₀.ε t)) ∧
      (∀ t : I, (t:ℝ) ≤ 3*T₀.ε/4 → K.symm t =
        tipGerm T₀.rightBox T₀.rightTangent false (insertedTipTime false true T₀.ε t)) := by
  let _ := physicalAtlas U
  obtain ⟨g,K,H,hg,hp,he,hmid,hout,hold,hl,hr⟩ := T₀.native_smooth_middle_in_original_class
  obtain ⟨htrack,hband⟩ := middle_class_compositions Δ left right ηL (T₀.lowerHom.trans H)
    hηL hold hleft hright hΔ
  exact ⟨g,K,H,hg,hp,he,hmid,hout,htrack,
    I3Collar.trans_mem _ _ hband (fun z => (T₀.upper_side z).2),hl,hr⟩

end Poincare4D.H1.Handle.I3SmoothMiddle.PreparedTipPair
