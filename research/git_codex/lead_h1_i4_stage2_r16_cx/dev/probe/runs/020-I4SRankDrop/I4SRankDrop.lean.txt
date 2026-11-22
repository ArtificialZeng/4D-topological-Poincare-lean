import I4SDegenerate
import I4CTraceH1Single
import I4CSubExcision
import I4CSingleInv3

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.H1.Handle.I4S
open Poincare4D.H1 Poincare4D.H1.Handle I4C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Erasing one specified killed generator reduces the bound on the image
of a finite spanning set. The argument permits torsion and redundant generators. -/
theorem finite_span_drop_of_surjective {M A : Type*} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup A] [Module ℤ A] (q : M →ₗ[ℤ] A) (hq : Surjective q)
    (s : Finset M) {r : ℕ} (hs : s.card ≤ r + 1) (hspan : Submodule.span ℤ (s : Set M) = ⊤)
    {g : M} (hgs : g ∈ s) (hkill : q g = 0) :
    ∃ t : Finset A, t.card ≤ r ∧ Submodule.span ℤ (t : Set A) = ⊤ := by
  classical
  let t := (s.erase g).image q
  refine ⟨t, ?_, ?_⟩
  · change ((s.erase g).image q).card ≤ r
    have hcard : ((s.erase g).image q).card ≤ (s.erase g).card := Finset.card_image_le
    rw [Finset.card_erase_of_mem hgs] at hcard
    omega
  · apply top_unique
    intro a _
    obtain ⟨m, rfl⟩ := hq a
    have hm : m ∈ Submodule.span ℤ (s : Set M) := hspan ▸ Submodule.mem_top
    refine Submodule.span_induction
      (p := fun w _ => q w ∈ Submodule.span ℤ (t : Set A)) (fun w hw => ?_)
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun c x _ hx => by rw [q.map_smul]; exact Submodule.smul_mem _ c hx) hm
    by_cases he : w = g
    · rw [he, hkill]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _
        (Finset.mem_erase.mpr ⟨he, hw⟩)))

/-- Exact rank-decrease conclusion for the actual subtraction quotient, once
the chosen member of the spanning set has zero image in the trace quotient. -/
theorem h2GenBound_drop_of_single_interior_kill (n : ℕ) {X : Set (W U)}
    (N : NeatFrontier U X) {S : Fin 1 → HandleSiteR2 X N .subtract}
    (hp : (S 0).placement = .interior) (hk : (S 0).k = 2)
    {O : Set (W U)} (hO : closure O ⊆ interiorStratum U)
    (Res : HandleResultR2 X N .subtract S O)
    (hK : IsCompact (frontier Res.tail)) {r : ℕ}
    (s : Finset (integralRelativeHomology 2 (minusBoundary n X))) (hs : s.card ≤ r+1)
    (hspan : Submodule.span ℤ (s : Set (integralRelativeHomology 2 (minusBoundary n X))) = ⊤)
    {g : integralRelativeHomology 2 (minusBoundary n X)} (hg : g ∈ s)
    (hkill : integralRelativeHomologyMap 2 (ContinuousMap.id X)
        (subset_minusBoundary_traceMinus n Res.nested) g = 0) :
    H2GenBound n r Res.tail := by
  let e := LinearEquiv.ofBijective _ (i4SubtractionExcision_holds n 2 X Res.tail N Res.neat Res.nested hK)
  let q₀ := integralRelativeHomologyMap 2 (ContinuousMap.id X)
    (subset_minusBoundary_traceMinus n Res.nested)
  let q := e.symm.toLinearMap.comp q₀
  have hq : Surjective q := e.symm.surjective.comp
    (h2_quotient_surjective_of_single_interior_two n N hp hk hO Res)
  have hgq : q g = 0 := by
    change e.symm (q₀ g) = 0
    rw [show q₀ g = 0 from hkill, map_zero]
  exact finite_span_drop_of_surjective q hq s hs hspan hg hgq

end Poincare4D.H1.Handle.I4S
