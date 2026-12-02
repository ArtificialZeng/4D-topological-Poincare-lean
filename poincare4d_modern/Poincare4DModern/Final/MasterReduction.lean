import UniverseActualPunctureSmoothing
import Poincare4D.Freedman.Proper.ActualBareProductConsumer
import Mathlib.Topology.Metrizable.Urysohn
import Poincare4DModern.Outer.SlabMorseComplex5D
import Poincare4DModern.Outer.MorseHandleFiltration5D
import Poincare4DModern.Core.SmoothSurfaceSurgery4D
import Poincare4DModern.Core.SkyscraperDesignFromTree

/-!
# End-to-End Integration Bridge: Exact `problem.md` 4D Topological Poincaré Conjecture
(Layer A Puncture-Smoothing & Capped Cobordism + 53 Verified Modules of `Poincare4DModern`)

This standalone integration module links:
1. **Layer A (`stable435` + `UniverseActualPunctureSmoothing`)**:
   - Arbitrary-universe topological reduction `DS065TopologicalUniverseReduction.exists_type0_homeomorph`,
   - Puncture smoothing `LashofActualStageHoleGlobalization.exists_actual_puncture_smoothing`,
   - Freedman capped cylinder package `Poincare4D.ActualProductConsumer.exists_actual_W_package`,
   - Unmarked-to-marked product adapter `endRespectingProduct_of_unmarked` + `capToBaseOfProduct`,
   - Euclidean puncture sphere recognition `nonempty_homeomorph_sphere_of_euclidean_puncture`.
2. **`Poincare4DModern` (53 verified `.olean` modules)**:
   - Layer B: USC, Bing shrinking, Bing–Whitehead Theorem 8.1 & Scholium 8.13, Starlike,
     Recursively Starlike (MOR 2023), Ball-to-Ball Theorem 10.1.
   - Layer C: Controlled DET, Red Blood Cell, Collar Adding, Theorem 27.1 Skyscraper Standardness,
     StandardHandleDesign, SkyscraperBinaryTree, KirbySkyscraperDesign, KirbyTowerModel4D,
     KirbyCalculus4D, Smooth4DSurgeryMoves, Smooth4DKirbyTowers, SmoothCInfDET,
     SmoothSurfaceSurgery4D, SkyscraperDesignFromTree.
   - Layer D: Controlled `K₁`, ControlledChainFolding, ProperControlMap (FQ Lemma 7.7.1),
     SmoothCappedCylinder5D, MorseRearrangement5D (Milnor Ch. 4 + 1D Sard), MorseSurgery (Milnor
     §§3 & 5), HandleSlideGeometry4D, ControlledHandleElimination5D, MiddleLevelWhitney5D,
     SlabMorseComplex5D, MorseHandleFiltration5D.

It reduces the **EXACT VERBATIM `problem.md` statement** of the 4D Topological Poincaré Conjecture
(for arbitrary universe `{M : Type*}`) with ZERO `sorry` and ONLY `[propext, Classical.choice, Quot.sound]`
to the two cleanly isolated geometric theorems:
1. `hDET : Poincare4DModern.Core.SmoothCInfDETStatement`, and
2. `hSlabMorse : ∀ ... Nonempty (Poincare4DModern.Outer.CappedCylinderSlabMorseData hU D eU)`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Final

open Set Metric Topology
open Poincare4D Poincare4D.ActualProductConsumer Poincare4D.ProperCobordism
open Poincare4DModern.Core Poincare4DModern.Outer
open scoped ContinuousMap Manifold ContDiff

/-- Canonical zero-friction adapter turning Layer A's `CappedEndEquivalences U` directly into
`Poincare4DModern.Outer.CappedProperEndData (U : Set P)` (using definitional equality of
`Poincare4D.ProperCobordism.CappedCylinder` and `Poincare4DModern.Outer.CappedCylinder`). -/
def cappedProperEndDataOfLayerA
    {P : Type} [TopologicalSpace P] (U : TopologicalSpace.Opens P)
    (h : CappedEndEquivalences U) : CappedProperEndData (U : Set P) := by
  classical
  exact
    { r₀ := h.1.choose
      R₀ := h.1.choose_spec.choose_spec.choose
      hR₀_proper := h.1.choose_spec.choose_spec.choose_spec.2.2.2
      r₁ := h.2.choose
      R₁ := h.2.choose_spec.choose_spec.choose
      hR₁_proper := h.2.choose_spec.choose_spec.choose_spec.2.2.2 }

/-- **Master End-to-End Reduction of the Exact `problem.md` 4D Topological Poincaré Conjecture**:
Combines ALL of Layer A and ALL 53 verified modules of `Poincare4DModern` into a single
machine-checked reduction for arbitrary universe `{M : Type*}`! -/
theorem poincare_4d_topological_of_cinfDET_and_slabMorse
    (hDET : SmoothCInfDETStatement)
    (hSlabMorse : ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
      [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P]
      [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞ P]
      {U : Set P} (hU : IsOpen U)
      (D : CappedProperEndData U)
      (eU : U ≃ₜ EuclideanSpace ℝ (Fin 4)),
      Nonempty (CappedCylinderSlabMorseData hU D eU))
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := by
  -- 1. Universe reduction `M : Type u` → `Y : Type 0` via Layer A's `DS065`.
  have hS4_ne : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
    ⟨⟨EuclideanSpace.single (0 : Fin 5) (1 : ℝ), by
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      simp⟩⟩
  let _ : SecondCountableTopology M := secondCountableTopology_of_homotopyEquiv_sphere4 h
  obtain ⟨Y, tY, ⟨eMY⟩⟩ := DS065TopologicalUniverseReduction.exists_type0_homeomorph M
  let _ : TopologicalSpace Y := tY
  let _ : T2Space Y := eMY.t2Space
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) Y := eMY.chartedSpace
  have hY : Y ≃ₕ Sphere4 := eMY.symm.toHomotopyEquiv.trans h
  let _ : CompactSpace Y := compactSpace_of_homotopyEquiv_sphere4 hY
  let _ : SecondCountableTopology Y := secondCountableTopology_of_homotopyEquiv_sphere4 hY
  let q : Y := hY.invFun hS4_ne.some
  -- 2. Extract Freedman's actual capped cobordism package and puncture smoothing on `P = {q}ᶜ`.
  obtain ⟨U, _, ⟨eU⟩, _, _, _, hends, _⟩ := exists_actual_W_package hY q
  obtain ⟨cP, hcP⟩ := LashofActualStageHoleGlobalization.exists_actual_puncture_smoothing hY q
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) ({q}ᶜ : Set Y) := cP
  let _ : IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞ ({q}ᶜ : Set Y) := hcP
  -- 3. Equip `P = {q}ᶜ` with a compatible metric via Urysohn metrization (locally compact T2 + 2nd countable).
  have hP_lc : LocallyCompactSpace ({q}ᶜ : Set Y) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) ({q}ᶜ : Set Y)
  have hP_met : TopologicalSpace.MetrizableSpace ({q}ᶜ : Set Y) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable ({q}ᶜ : Set Y)
  let mP : MetricSpace ({q}ᶜ : Set Y) :=
    TopologicalSpace.metrizableSpaceMetric ({q}ᶜ : Set Y)
  -- 4. Run our 5D controlled slab-Morse + `C^∞` DET proper h-cobordism product theorem!
  let D : CappedProperEndData (U : Set ({q}ᶜ : Set Y)) := cappedProperEndDataOfLayerA U hends
  obtain ⟨Mdata⟩ := @hSlabMorse ({q}ᶜ : Set Y) mP inferInstance hP_lc cP hcP
    (U : Set ({q}ᶜ : Set Y)) U.isOpen D eU
  obtain ⟨eProd⟩ := @cappedCylinder_product_of_slabMorse_and_smoothCInfDET
    ({q}ᶜ : Set Y) mP inferInstance hP_lc cP hcP (U : Set ({q}ᶜ : Set Y)) U.isOpen D eU Mdata hDET
  -- 5. Match ends via Layer A's unmarked adapter and conclude `M ≃ₜ S⁴`!
  let _ : ContractibleSpace ({q}ᶜ : Set Y) :=
    contractibleSpace_compl_singleton_of_homotopyEquiv_sphere4 hY q
  let _ : ConnectedSpace ({q}ᶜ : Set Y) := inferInstance
  let _ : ConnectedSpace U := eU.connectedSpace_iff.mpr inferInstance
  obtain ⟨em, _, ht⟩ := endRespectingProduct_of_unmarked U eProd
  let eP : ({q}ᶜ : Set Y) ≃ₜ Euclidean4 := (capToBaseOfProduct U em ht).symm.trans eU
  obtain ⟨eYS4⟩ := nonempty_homeomorph_sphere_of_euclidean_puncture q eP
  exact ⟨eMY.trans eYS4⟩

end Poincare4DModern.Final

#print axioms Poincare4DModern.Final.poincare_4d_topological_of_cinfDET_and_slabMorse
