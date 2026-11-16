import OriginalRealizationTerminalTarget

/-!
# Top of the chain: a terminal for the Morse realization's own `U` (proof)

`originalRealizationTerminal_holds : originalRealizationTerminalTarget`.

A. `terminal_of_ownProduct`. By `poincare4d_of_type0` it suffices to treat a Type-0 homotopy sphere `N`. Choose a
   point `p` (the image of a point of the sphere under the homotopy inverse), take the smooth structure, the open
   `U` and the realization from `exists_original_countable_morse_decomposition`, and apply the solver. The rest is
   the end of the proof of `poincare_of_actual_smoothing_and_bare_proper_product`, with the cap chart
   `R.cap_euclidean` of the realization: `endRespectingProduct_of_unmarked`, `capToBaseOfProduct`,
   `nonempty_homeomorph_sphere_of_euclidean_puncture`.
B. `ownProduct_of_blockCharts`: `actualBlockProductCore`.
-/

noncomputable section

set_option autoImplicit false

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.TopChainTerminal

open Poincare4D Poincare4D.ActualProductConsumer DifferentialGeometry.Topology ProperCobordism
  OriginalCountableMorseDecomposition

universe u

/-- **A.** A product for the realization's own `U` gives the theorem. -/
theorem terminal_of_ownProduct (solve : OwnRealizationProduct) (M : Type u) [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euclidean4 M] (h : M ≃ₕ Sphere4) : Nonempty (M ≃ₜ Sphere4) := by
  refine Poincare4D.UniverseTopologicalReduction.poincare4d_of_type0 (fun N _ _ _ hN => ?_) h
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 5))) (r := 1)).2 zero_le_one
  let p : N := hN.invFun ⟨x, hx⟩
  obtain ⟨c, hc, U, ⟨R⟩⟩ := exists_original_countable_morse_decomposition hN p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set N) := c
  let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set N) := hc
  let : CompactSpace N := compactSpace_of_homotopyEquiv_sphere4 hN
  obtain ⟨e⟩ := solve N hN p c hc U R
  obtain ⟨eU⟩ := R.cap_euclidean
  let : ContractibleSpace ({p}ᶜ : Set N) := contractibleSpace_compl_singleton_of_homotopyEquiv_sphere4 hN p
  let : ConnectedSpace ({p}ᶜ : Set N) := inferInstance
  let : ConnectedSpace U := eU.connectedSpace_iff.mpr inferInstance
  obtain ⟨em, _, ht⟩ := endRespectingProduct_of_unmarked U e
  let eP : ({p}ᶜ : Set N) ≃ₜ Euclidean4 := (capToBaseOfProduct U em ht).symm.trans eU
  exact nonempty_homeomorph_sphere_of_euclidean_puncture p eP

/-- **B.** Compact block charts for the realization's own `U` give the product. -/
theorem ownProduct_of_blockCharts (charts : OwnRealizationBlockCharts) : OwnRealizationProduct := by
  intro N _ _ _ hN p c hc U R
  obtain ⟨D, E, -, he⟩ := CompactBlockStage.actualBlockProductCore p U (charts N hN p c hc U R)
  exact he

/-- **A terminal for the realization's own `U`, and the consolidated conditional endpoint** (frozen
`originalRealizationTerminalTarget`). -/
theorem originalRealizationTerminal_holds : originalRealizationTerminalTarget.{u} :=
  ⟨fun solve M _ _ _ h => terminal_of_ownProduct solve M h, ownProduct_of_blockCharts⟩

/-- The consolidated form: block charts for the realization's own `U` give the theorem. -/
theorem terminal_of_ownBlockCharts (charts : OwnRealizationBlockCharts) (M : Type u) [TopologicalSpace M]
    [T2Space M] [ChartedSpace Euclidean4 M] (h : M ≃ₕ Sphere4) : Nonempty (M ≃ₜ Sphere4) :=
  terminal_of_ownProduct (ownProduct_of_blockCharts charts) M h

end Poincare4D.TopChainTerminal
