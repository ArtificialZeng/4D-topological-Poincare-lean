import DerivedChartNormBridge
import ChartProtectedHornAdjoining

/-! Actual original derived cells, not arbitrary supplied charts, acquire the
four physical protected spatial/horn adjoining consumers. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyDerivedHandlePair
open LashofNormChartBridge
open LashofNeighborhoodLiftTransport
open LashofChartHandleAssembly (ProtectedAdjoiningOn ProtectedHornAdjoiningOn)
open LashofHandleContract (RegularFamily AgreeNear)
open LashofSimplexHornPair

namespace LashofDerivedCellAdjoining

private theorem one_core_image :
    oneToRound '' LashofHandleContract.handleCore = roundCore 1 := by
  have h : oneToRound ⁻¹' roundCore 1 = LashofHandleContract.handleCore := by
    ext x
    change (‖(oneToRound x).1‖ ≤ 1 ∧ ‖(oneToRound x).2‖ ≤ 1) ↔ _
    rw [oneToRound_fst_norm,oneToRound_snd_norm]
    rfl
  rw [← h,Set.image_preimage_eq _ oneToRound.surjective]

private theorem one_attaching_image :
    oneToRound '' LashofHandleContract.attaching = roundAttaching 1 := by
  have h : oneToRound ⁻¹' roundAttaching 1 = LashofHandleContract.attaching := by
    ext x
    change (‖(oneToRound x).1‖ = 1 ∧ ‖(oneToRound x).2‖ ≤ 1) ↔ _
    rw [oneToRound_fst_norm,oneToRound_snd_norm]
    rfl
  rw [← h,Set.image_preimage_eq _ oneToRound.surjective]

/-- All four real local producers, with a genuine ambient p1 comparison. -/
theorem round_model_lift {Q : Type*} [TopologicalSpace Q] [T2Space Q]
    (k : ℕ) (hk : k ≤ 3) :
    NeighborhoodLiftOn (RoundFactors k) Q (roundCore k) (roundAttaching k) := by
  interval_cases k
  · exact LashofNeighborhoodHandles.index_zero Q
  · have h := LashofOpenChartHandles.index_one (Q := Q)
      oneToRound.toOpenPartialHomeomorph (fun _ _ => mem_univ _)
    change NeighborhoodLiftOn (RoundFactors 1) Q
      (oneToRound '' LashofHandleContract.handleCore)
      (oneToRound '' LashofHandleContract.attaching) at h
    rw [one_core_image,one_attaching_image] at h
    exact h
  · exact LashofNeighborhoodHandles.index_two Q
  · exact LashofNeighborhoodHandles.index_three Q

private theorem compact_round_core (k : ℕ) : IsCompact (roundCore k) := by
  convert (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) 1).prod
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (4-k))) 1) using 1
  ext x
  simp [roundCore,mem_closedBall,dist_zero_right]

variable {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace Q] [T2Space Q]
  (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
  {s : Finset E} (hs : s ∈ K.faces)

include hs

/-- The chart is SELECTED by the actual geometric producer; all original
physical images are retained. No chart/lift/filler is an input. -/
theorem exists_chart_and_lifts {k : ℕ}
    (hdim : Module.finrank ℝ E = 4)
    (hK : IsCombinatorialManifoldWithBoundary 4 K)
    (hsB : s ∉ (boundaryComplex 4 K).faces) (hcard : s.card = k+1) (hk : k ≤ 3)
    (Ugeo Vgeo D₀ : Set E) (hUgeo : IsOpen Ugeo) (hVgeo : IsOpen Vgeo) (hD₀ : IsClosed D₀)
    (hAU : (derivedNeighborhoodCell K s).space ⊆ Ugeo)
    (hAD : Disjoint (derivedNeighborhoodCell K s).space D₀)
    (hBV : lowerTrace K s ⊆ Vgeo) :
    ∃ c : OpenPartialHomeomorph (RoundFactors k) E,
      c.source = univ ∧
      (∀ p, c p ∈ Ugeo ∧ c p ∉ D₀) ∧
      (∀ p, ‖p.1‖ = 1 → c p ∈ Vgeo) ∧
      c '' roundCore k = (derivedNeighborhoodCell K s).space ∧
      c '' roundAttaching k = lowerTrace K s ∧
      NeighborhoodLiftOn E Q (derivedNeighborhoodCell K s).space (lowerTrace K s) ∧
      ProtectedAdjoiningOn (Q := Q) (derivedNeighborhoodCell K s).space (lowerTrace K s) ∧
      ProtectedHornAdjoiningOn (Q := Q) (derivedNeighborhoodCell K s).space (lowerTrace K s) := by
  obtain ⟨c,hsrc,_hstar,hwhole,hside,_hcell,_htrace,hcore,hattach,_hprev,_hsame⟩ :=
    exists_round_protected_expanded_chart K hs hdim hK hsB hcard (hk.trans (by norm_num))
      Ugeo Vgeo D₀ hUgeo hVgeo hD₀ hAU hAD hBV
  have hKS : roundCore k ⊆ c.source := by rw [hsrc]; exact subset_univ _
  have hXS : roundAttaching k ⊆ c.source := by rw [hsrc]; exact subset_univ _
  have hlift := LashofOpenChartTransfer.of_openPartialHomeomorph c
    (round_model_lift (Q := Q) k hk) hKS hXS
  rw [hcore,hattach] at hlift
  have hcompact : IsCompact (derivedNeighborhoodCell K s).space := by
    rw [← hcore]
    exact (compact_round_core k).image_of_continuousOn (c.continuousOn.mono hKS)
  have hprotected := LashofChartHandleAssembly.protected_adjoining hcompact hlift
  exact ⟨c,hsrc,hwhole,hside,hcore,hattach,hlift,hprotected,
    LashofChartHandleAssembly.horn_of_cubical hprotected⟩

/-- Uniform actual one-derived-cell protected adjoining for indices0–3. -/
theorem protected_adjoining {k : ℕ}
    (hdim : Module.finrank ℝ E = 4) (hK : IsCombinatorialManifoldWithBoundary 4 K)
    (hsB : s ∉ (boundaryComplex 4 K).faces) (hcard : s.card = k+1) (hk : k ≤ 3)
    (Ugeo Vgeo D₀ : Set E) (hUgeo : IsOpen Ugeo) (hVgeo : IsOpen Vgeo) (hD₀ : IsClosed D₀)
    (hAU : (derivedNeighborhoodCell K s).space ⊆ Ugeo)
    (hAD : Disjoint (derivedNeighborhoodCell K s).space D₀) (hBV : lowerTrace K s ⊆ Vgeo) :
    ProtectedAdjoiningOn (Q := Q) (derivedNeighborhoodCell K s).space (lowerTrace K s) := by
  obtain ⟨_c,_hsrc,_hwhole,_hside,_hcore,_hattach,_hlift,hprotected,_hhorn⟩ :=
    exists_chart_and_lifts (Q := Q) K hs hdim hK hsB hcard hk
      Ugeo Vgeo D₀ hUgeo hVgeo hD₀ hAU hAD hBV
  exact hprotected

theorem protected_horn_adjoining {k : ℕ}
    (hdim : Module.finrank ℝ E = 4) (hK : IsCombinatorialManifoldWithBoundary 4 K)
    (hsB : s ∉ (boundaryComplex 4 K).faces) (hcard : s.card = k+1) (hk : k ≤ 3)
    (Ugeo Vgeo D₀ : Set E) (hUgeo : IsOpen Ugeo) (hVgeo : IsOpen Vgeo) (hD₀ : IsClosed D₀)
    (hAU : (derivedNeighborhoodCell K s).space ⊆ Ugeo)
    (hAD : Disjoint (derivedNeighborhoodCell K s).space D₀) (hBV : lowerTrace K s ⊆ Vgeo) :
    ProtectedHornAdjoiningOn (Q := Q) (derivedNeighborhoodCell K s).space (lowerTrace K s) := by
  obtain ⟨_c,_hsrc,_hwhole,_hside,_hcore,_hattach,_hlift,_hprotected,hhorn⟩ :=
    exists_chart_and_lifts (Q := Q) K hs hdim hK hsB hcard hk
      Ugeo Vgeo D₀ hUgeo hVgeo hD₀ hAU hAD hBV
  exact hhorn

/-- Direct consumption by the ORIGINAL global horn front and old family.
Geometric D₀ and the previous protected Dₚ are explicitly distinct. -/
theorem exists_original_horn_extension {k : ℕ}
    (hdim : Module.finrank ℝ E = 4) (hK : IsCombinatorialManifoldWithBoundary 4 K)
    (hsB : s ∉ (boundaryComplex 4 K).faces) (hcard : s.card = k+1) (hk : k ≤ 3)
    (Ugeo Vgeo D₀ : Set E) (hUgeo : IsOpen Ugeo) (hVgeo : IsOpen Vgeo) (hD₀ : IsClosed D₀)
    (hAU : (derivedNeighborhoodCell K s).space ⊆ Ugeo)
    (hAD : Disjoint (derivedNeighborhoodCell K s).space D₀) (hBV : lowerTrace K s ⊆ Vgeo)
    (m : ℕ) (i : Fin (m+2)) (U T : TopologicalSpace.Opens E) (Dₚ : Set E)
    (hDₚ : IsClosed Dₚ) (hDU : Dₚ ⊆ U) (hBD : lowerTrace K s ⊆ Dₚ)
    (hCD : (derivedNeighborhoodCell K s).space ∩ Dₚ ⊆ lowerTrace K s)
    (hCT : (derivedNeighborhoodCell K s).space ⊆ T)
    (f : RegularFamily (horn m i) E Q) (g : RegularFamily (Simplex m) U Q)
    (hfront : ∀ (p : horn m i) (x : U), g.eval (p.val,x) = f.eval (p,x.val)) :
    ∃ (N W : TopologicalSpace.Opens E)
      (_hCN : (derivedNeighborhoodCell K s).space ⊆ N)
      (_hNT : closure (N : Set E) ⊆ T) (_hDW : Dₚ ⊆ W) (hWU : W ≤ U),
      (∀ x : E, x ∉ T → (x ∈ W ↔ x ∈ U)) ∧
      (∀ x : E, x ∉ T → (x ∈ N ⊔ W ↔ x ∈ U)) ∧
      ∃ F : RegularFamily (Simplex m) ↥(N ⊔ W) Q,
        (∀ (p : horn m i) (x : ↥(N ⊔ W)), F.eval (p.val,x) = f.eval (p,x.val)) ∧
        (∀ (p : Simplex m) (x : W), F.eval (p,⟨x.val,Or.inr x.property⟩) =
          g.eval (p,⟨x.val,hWU x.property⟩)) ∧
        AgreeNear Dₚ F.eval g.eval ∧
        (∀ (p : Simplex m) (x : E) (hxU : x ∈ U), x ∉ T →
          ∃ hxZ : x ∈ N ⊔ W, F.eval (p,⟨x,hxZ⟩) = g.eval (p,⟨x,hxU⟩)) :=
  protected_horn_adjoining (Q := Q) K hs hdim hK hsB hcard hk
    Ugeo Vgeo D₀ hUgeo hVgeo hD₀ hAU hAD hBV m i U T Dₚ hDₚ hDU hBD hCD hCT f g hfront

section NamedIndices
variable (hdim : Module.finrank ℝ E = 4) (hK : IsCombinatorialManifoldWithBoundary 4 K)
  (hsB : s ∉ (boundaryComplex 4 K).faces)
  (Ugeo Vgeo D₀ : Set E) (hUgeo : IsOpen Ugeo) (hVgeo : IsOpen Vgeo) (hD₀ : IsClosed D₀)
  (hAU : (derivedNeighborhoodCell K s).space ⊆ Ugeo)
  (hAD : Disjoint (derivedNeighborhoodCell K s).space D₀) (hBV : lowerTrace K s ⊆ Vgeo)
include hdim hK hsB hUgeo hVgeo hD₀ hAU hAD hBV

theorem index_zero (hcard : s.card = 1) :
    ProtectedHornAdjoiningOn (Q := Q) (derivedNeighborhoodCell K s).space (lowerTrace K s) :=
  protected_horn_adjoining K hs hdim hK hsB hcard (by norm_num : 0 ≤ 3)
    Ugeo Vgeo D₀ hUgeo hVgeo hD₀ hAU hAD hBV

theorem index_one (hcard : s.card = 2) :
    ProtectedHornAdjoiningOn (Q := Q) (derivedNeighborhoodCell K s).space (lowerTrace K s) :=
  protected_horn_adjoining K hs hdim hK hsB hcard (by norm_num : 1 ≤ 3)
    Ugeo Vgeo D₀ hUgeo hVgeo hD₀ hAU hAD hBV

theorem index_two (hcard : s.card = 3) :
    ProtectedHornAdjoiningOn (Q := Q) (derivedNeighborhoodCell K s).space (lowerTrace K s) :=
  protected_horn_adjoining K hs hdim hK hsB hcard (by norm_num : 2 ≤ 3)
    Ugeo Vgeo D₀ hUgeo hVgeo hD₀ hAU hAD hBV

theorem index_three (hcard : s.card = 4) :
    ProtectedHornAdjoiningOn (Q := Q) (derivedNeighborhoodCell K s).space (lowerTrace K s) :=
  protected_horn_adjoining K hs hdim hK hsB hcard (by norm_num : 3 ≤ 3)
    Ugeo Vgeo D₀ hUgeo hVgeo hD₀ hAU hAD hBV

end NamedIndices

end LashofDerivedCellAdjoining
