import RepairedSelfNative
import RepairedSelfSets
import RepairedMixedNative
import RepairedMixedSets
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualRepairedCapNativeLedger
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualFiniteTripleExclusion ActualOriginalBoundarySelfCleaning ActualOriginalMixedTransversality
open ActualUnitCapSelfPairPreservation ActualOriginalSameCapBoundaryFrame
open ActualIntegerFramingObstruction ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap g : ℂ → X} {C : Set ℂ} {hc : ContMDiff IPlane JFour ∞ cap}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {beta : ℂ}
  {M : MarkedBoundaryFrame cap c beta}
  {Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma}
  {theta0 : Circle} {a : ℝ} {U : Set X} {caller : ℝ}

theorem same_R_generic (R : UnitSelfGClearRepairData M Dold g C theta0 a U caller)
    (old : NativeCapLedger cap g C) (m : ℤ) :
    NativeCapLedger (R.repaired.F.L m).capNew g C := by
  let S := R.all_self m
  have hg : ∀ x∈disk,∀ y∈C,(R.repaired.F.L m).capNew x=g y →
      (R.repaired.F.L m).capNew=ᶠ[𝓝 x] cap := by
    intro x hx y hy heq
    exact R.repaired.mixed_germ m x hx (Or.inr ⟨y,hy,heq.symm⟩)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact actual_self_transverse_transfer cap (R.repaired.F.L m).capNew S.relation
      (fun x hx y hy hn he => S.germs x hx y hy hn (Or.inr he)) old.self_transverse
  · exact (actual_self_triples_eq cap (R.repaired.F.L m).capNew S.relation).trans old.no_self_triples
  · have hp : selfPairs (R.repaired.F.L m).capNew disk=selfPairs cap disk := S.source_pairs
    exact hp.symm ▸ old.self_pairs_finite
  · exact actual_boundary_clean_transfer cap (R.repaired.F.L m).capNew S.relation old.boundary_clean
  · exact actual_mixed_transverse_transfer cap (R.repaired.F.L m).capNew g C
      (R.repaired.mixed m) hg old.mixed_transverse
  · have hp : mixedPairs (R.repaired.F.L m).capNew g C=mixedPairs cap g C := R.repaired.mixed_pairs m
    exact hp.symm ▸ old.mixed_pairs_finite
  · exact actual_two_cap_transfer cap (R.repaired.F.L m).capNew g C S.relation
      (R.repaired.mixed m) old.two_cap_one_g
  · exact actual_one_cap_transfer cap (R.repaired.F.L m).capNew g C
      (R.repaired.mixed m) old.one_cap_two_g

theorem same_R_ledger (R : UnitSelfGClearRepairData M Dold g C theta0 a U caller)
    (old : NativeCapLedger cap g C) (m : ℤ) : RepairedNativeLedger R m := by
  let L := R.repaired.F.L m
  let S := R.all_self m
  have hn : NativeCapLedger L.capNew g C := same_R_generic R old m
  have hmp : mixedPairs L.capNew g C=mixedPairs cap g C := R.repaired.mixed_pairs m
  have hg : ∀ x∈disk,∀ y∈C,L.capNew x=g y → L.capNew=ᶠ[𝓝 x] cap := by
    intro x hx y hy heq
    exact R.repaired.mixed_germ m x hx (Or.inr ⟨y,hy,heq.symm⟩)
  refine {
    generic := hn
    smooth := L.smooth
    immersion := L.immersion
    self_pairs_eq := S.source_pairs
    self_images_eq := ?_
    self_images_finite := actual_double_images_finite L.capNew hn.self_pairs_finite
    pair_involution := actual_pair_swap_involution L.capNew disk
    self_germs := S.germs
    self_values := S.actual_point_equalities
    self_difference := ?_
    self_difference_surjective := actual_self_difference_surjective L.capNew hn.self_transverse
    mixed_pairs_eq := hmp
    mixed_sources_eq := actual_mixed_sources_eq cap L.capNew g C hmp
    mixed_sources_finite := ?_
    mixed_germs := hg
    mixed_values := ?_
    mixed_difference := ?_
    mixed_image_injective := actual_mixed_image_injective L.capNew g C hn.two_cap_one_g hn.one_cap_two_g
    g_double_images_clear := actual_g_double_images_clear L.capNew g C hn.one_cap_two_g }
  · exact actual_self_images_eq cap L.capNew S.source_pairs
      (fun p hp => (S.actual_point_equalities p.1 hp.1 p.2 hp.2.1 hp.2.2.1 (Or.inr hp.2.2.2)).1)
  · intro x hx y hy heq hne hold
    have h := S.germs x hx y hy hne (Or.inr heq.symm)
    exact actual_self_difference_transfer cap L.capNew x y heq hold h.1 h.2
  · rw [actual_mixed_sources_fst]
    exact hn.mixed_pairs_finite.image Prod.fst
  · intro x hx y hy heq
    exact (hg x hx y hy heq).self_of_nhds
  · intro p hp
    exact actual_mixed_difference_from_germ cap L.capNew g p (hg p.1 hp.1 p.2 hp.2.1 hp.2.2)

theorem repairedNativeLedgerChosenTarget_holds : repairedNativeLedgerChosenTarget := by
  intro X _ _ _ _ cap g C hc c beta M Dold theta0 a U caller R old m
  exact same_R_ledger R old m

theorem repairedNativeLedgerPrimitiveTarget_holds : repairedNativeLedgerPrimitiveTarget := by
  intro X _ _ _ _ cap g C hC hg hc himm oldHint c theta0 beta a U hU caller M Dold
    hopen hanchor hclear hcaller ha hcol hsource old
  have hu : ∀ z∈disk,cap z=cap (theta0 : ℂ) → z=(theta0 : ℂ) := by
    intro z hz heq
    exact (old.boundary_clean (theta0 : ℂ) (mem_sphere_zero_iff_norm.mpr (Circle.norm_coe theta0)) z hz heq.symm).symm
  obtain ⟨R⟩ := actual_unit_self_g_clear_integer_repair X cap g C hC hg hc himm oldHint c
    theta0 beta a U hU caller M Dold hopen hanchor hclear hcaller ha hcol hsource hu
  exact ⟨R,fun m => same_R_ledger R old m⟩
end Poincare4D.ActualRepairedCapNativeLedger
#print axioms Poincare4D.ActualRepairedCapNativeLedger.repairedNativeLedgerChosenTarget_holds
#print axioms Poincare4D.ActualRepairedCapNativeLedger.repairedNativeLedgerPrimitiveTarget_holds
