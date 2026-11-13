import HLFLocalNormalize
import RegularSlabFields

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap Classical
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem ha_localLevelFieldTarget_holds : ha_localLevelFieldTarget U := by
  intro X N w hw
  by_cases hb : w ∈ range (bottom (U : Set P))
  · obtain ⟨p,rfl⟩ := hb
    let R : Set (W U) := {y | haHeight U y < 1 / 2}
    have hR : IsOpen R := isOpen_Iio.preimage haHeight_smooth.continuous
    have hpR : bottom (U : Set P) p ∈ R := by
      change (0 : ℝ) < 1 / 2; norm_num
    let e := (openSubtypePartialDiffeomorph nativeModel (CappedBoundary.cappedOpen U)
      ⟨bottom (U : Set P) p⟩).symm
    have hval (q : P × unitInterval) (hq : q ∈ e.source) : (e q).val = q := e.left_inv hq
    have hreg : ¬ Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4)
        (fun q : P => N.ρ (bottom (U : Set P) q)) (e.symm (bottom (U : Set P) p)).1 :=
      N.bottom_regular p hw
    obtain ⟨O,hpO,hO,hOR,V,hV,hq,hh⟩ := RegularSlabFields.exists_local_horizontal_transport
      e (haQb N) (haHeight U) (fun q : P => N.ρ (bottom (U : Set P) q))
      (N.smooth.comp ha_bottom_smooth) (fun _ : unitInterval => (0 : ℝ)) contMDiff_const
      R hR (by
        intro q hq _
        change N.ρ (bottom (U : Set P) (e q).val.1) = N.ρ (bottom (U : Set P) q.1) + 0
        rw [hval q hq,add_zero])
      (by intro q hq; exact congrArg (fun z : P × unitInterval => (z.2 : ℝ)) (hval q hq))
      (bottom (U : Set P) p) (mem_univ _) hpR hreg
    change ∀ y ∈ O, haD (haQb N) y (V y) = -1 at hq
    change ∀ y ∈ O, haD (haHeight U) y (V y) = 0 at hh
    have hr : haD N.ρ (bottom (U : Set P) p) (V _) = -1 :=
      (hlf_bottom_rate N p (V _) (hh _ hpO)).trans (hq _ hpO)
    obtain ⟨A,hA,hpA,hAO,Z,hZ,hZr,hZh⟩ := hlf_normalize N hO hpO V hV hr (haQb N) hq hh
    exact ⟨A,hA,hpA,Z,hZ,hZr,Or.inr (Or.inl ⟨fun y hy => (hOR (hAO hy)).1,hZh⟩)⟩
  by_cases ht : w ∈ range (top (U : Set P))
  · obtain ⟨p,rfl⟩ := ht
    let w := top (U : Set P) p
    let R : Set (W U) := {y | 1 / 2 < haHeight U y ∧ haPi U y ∈ U}
    have hR : IsOpen R := (isOpen_Ioi.preimage haHeight_smooth.continuous).inter
      (U.isOpen.preimage haPi_smooth.continuous)
    have hpR : w ∈ R := by
      constructor
      · change (1 / 2 : ℝ) < 1; norm_num
      · exact p.property
    let eA := DifferentialGeometry.Topology.PartialDiffeomorph.prod
      (openSubtypePartialDiffeomorph (𝓘(ℝ,Euclidean4)) U ⟨p⟩)
      (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞).toPartialDiffeomorph
    let eB := (openSubtypePartialDiffeomorph nativeModel (CappedBoundary.cappedOpen U) ⟨w⟩).symm
    let e := eA.trans eB
    have hsrc (q : U × unitInterval) : q ∈ e.source := by
      change q ∈ eA.source ∧ eA q ∈ eB.source
      refine ⟨⟨mem_univ _,mem_univ _⟩,?_⟩
      change (q.1.val,q.2) ∈ (openSubtypePartialDiffeomorph nativeModel
        (CappedBoundary.cappedOpen U) ⟨w⟩).target
      rw [openSubtypePartialDiffeomorph_target]
      exact Or.inr q.1.property
    have hval (q : U × unitInterval) : (e q).val = (q.1.val,q.2) := eB.left_inv (hsrc q).2
    have hc : e (p,w.val.2) = w := Subtype.ext (hval _)
    have htarget : w ∈ e.target := hc ▸ e.map_source (hsrc _)
    have hinv : e.symm w = (p,w.val.2) :=
      (congrArg (fun y => e.symm y) hc.symm).trans (e.left_inv (hsrc _))
    let : IsManifold (𝓘(ℝ,Euclidean4)) ∞ U :=
      { U.instHasGroupoid (contDiffGroupoid ∞ (𝓘(ℝ,Euclidean4))) with }
    obtain ⟨O,hpO,hO,hOR,V,hV,hq,hh⟩ := RegularSlabFields.exists_local_horizontal_transport
      e (haQt N) (haHeight U) (fun q : U => N.ρ (top (U : Set P) q))
      (N.smooth.comp ha_top_smooth) (fun _ : unitInterval => (0 : ℝ)) contMDiff_const
      R hR (by
        intro q _ _
        have heq : haPi U (e q) ∈ U := by change (e q).val.1 ∈ U; rw [hval]; exact q.1.property
        unfold haQt
        rw [dite_eq_left heq,add_zero]
        congr 2
        apply Subtype.ext
        exact congrArg Prod.fst (hval q))
      (by intro q _; exact congrArg (fun z : P × unitInterval => (z.2 : ℝ)) (hval q))
      w htarget hpR (by simpa only [hinv] using N.top_regular p hw)
    change ∀ y ∈ O, haD (haQt N) y (V y) = -1 at hq
    change ∀ y ∈ O, haD (haHeight U) y (V y) = 0 at hh
    have hr : haD N.ρ w (V w) = -1 :=
      (hlf_top_rate N p (V _) (hh _ hpO)).trans (hq _ hpO)
    obtain ⟨A,hA,hpA,hAO,Z,hZ,hZr,hZh⟩ := hlf_normalize N hO hpO V hV hr (haQt N) hq hh
    exact ⟨A,hA,hpA,Z,hZ,hZr,Or.inr (Or.inr ⟨fun y hy => (hOR (hAO hy)).1,hZh⟩)⟩
  obtain ⟨O,hO,hwO,V,hV,hr,hi⟩ := hlf_local_interior N w hw (by
    intro h; exact h.elim hb ht)
  exact ⟨O,hO,hwO,V,hV,hr,Or.inl hi⟩
end Poincare4D.H1.Handle
