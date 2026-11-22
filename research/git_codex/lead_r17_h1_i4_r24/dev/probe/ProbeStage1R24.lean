import I4TTwoStepStage2
import I4DStage15Assembly

/-!
# Stage 1 Closure on R24 & Reduction of I4 to One Leaf (`I4UStage1R24`)

Proves UNCONDITIONALLY (zero open hypotheses, standard axioms only):
1. `subsingleton_connectedComponents_frontier_of_frontierSide`: connected `frontierSide s Y` +
   `FrontierComponentsMeetSide U s Y` implies connected `frontier Y`.
2. **T2 GATE ROOT** `i4Stage1ConnectedR24_holds (R) : I4T.I4Stage1ConnectedR24 R`:
   closes R24 Stage 1 directly from the accepted `I4C.i4Stage1ArchFree_connectedFrontierSide R`.
3. **T2 NON-VACUITY** `stage1ConnectedR24_removes_arch_on_archTail` &
   `exists_anchored_r24_stage1_discharged`: inhabits `I4Stage1ConnectedR24 R` on actual tails
   (including non-arch-free `archTail n Φ`) and on anchored realizations of any homotopy 4-sphere.
4. **T3 GATE ROOT** `i4GeometryWR22_of_half_prep_leaf (R) :
   I4T.I4Stage2ConnectedHalfPrepLeaf R → I4C.i4GeometryWR22 R`:
   reduces frozen `i4GeometryWR22 R` to ONE open leaf under R24.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical

namespace Poincare4D.H1.Handle.I4U
open Poincare4D.H1 Poincare4D.H1.Handle I4C I4T
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- If every component of `frontier Y` meets `Y ∩ sideSet U s` and `frontierSide s Y` has at most
one connected component, then `frontier Y` has at most one connected component. -/
theorem subsingleton_connectedComponents_frontier_of_frontierSide {s : Side} {Y : Set (W U)}
    (hFront : FrontierComponentsMeetSide U s Y)
    (hSubSide : Subsingleton (ConnectedComponents (frontierSide s Y))) :
    Subsingleton (ConnectedComponents (frontier Y)) := by
  have liftSide (z : frontier Y) :
      ∃ w : frontierSide s Y,
        ConnectedComponents.mk z = ccMap (inclFrontierSide s Y) (ConnectedComponents.mk w) := by
    obtain ⟨w, hw_cc, _, hws⟩ := hFront z.val z.property
    have hwf : w ∈ frontier Y := connectedComponentIn_subset (frontier Y) z.val hw_cc
    refine ⟨⟨w, hwf, hws⟩, ?_⟩
    rw [ccMap_mk]
    apply ConnectedComponents.coe_eq_coe.mpr
    rw [connectedComponentIn_eq_image z.property] at hw_cc
    obtain ⟨z', hz', hzw⟩ := hw_cc
    have : z' = inclFrontierSide s Y ⟨w, hwf, hws⟩ := Subtype.ext hzw
    rw [← this]
    exact connectedComponent_eq hz'
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := cc_exists_mk a
  obtain ⟨y, rfl⟩ := cc_exists_mk b
  obtain ⟨wx, hwx⟩ := liftSide x
  obtain ⟨wy, hwy⟩ := liftSide y
  rw [hwx, hwy, hSubSide.allEq (ConnectedComponents.mk wx) (ConnectedComponents.mk wy)]

/-- **T2 GATE ROOT (UNCONDITIONAL)**: Stage 1 on revision R24 holds for every
`R : OriginalRealization U`, directly from `I4C.i4Stage1ArchFree_connectedFrontierSide R`. -/
theorem i4Stage1ConnectedR24_holds (R : OriginalRealization U) :
    I4T.I4Stage1ConnectedR24 R := by
  intro m n hn X N hX hInv hQ4 habove h hdeep
  obtain ⟨b₁, r, L₁, hb₁, hprog⟩ :=
    i4Stage1ArchFree_connectedFrontierSide R m n hn X N hX hInv hQ4 habove h hdeep
  refine ⟨b₁, r, L₁, hb₁, iterProg_stepW_mono Subset.rfl ?_ hprog⟩
  rintro Y NY ⟨h1, h2, h3, h4, h5, h6, h7, hsubSide, h8, h9, h10, h11⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8,
    subsingleton_connectedComponents_frontier_of_frontierSide h7 hsubSide, h9, h10, h11⟩

/-- **T3 GATE ROOT**: reduces frozen `I4C.i4GeometryWR22 R` to ONE open leaf under R24
(`I4T.I4Stage2ConnectedHalfPrepLeaf R`). -/
theorem i4GeometryWR22_of_half_prep_leaf (R : OriginalRealization U) :
    I4T.I4Stage2ConnectedHalfPrepLeaf R → I4C.i4GeometryWR22 R := fun hPrep =>
  I4T.i4GeometryWR22_of_stage1_stage2_R24 R (i4Stage1ConnectedR24_holds R)
    (I4T.i4Stage2ConnectedR24_of_half_prep_leaf R hPrep)

/-- **T2/T3 NON-VACUOUS CHECK ON `archTail n Φ`**: on any admissible polynomial arch tail,
`i4Stage1ConnectedR24_holds R` produces an actual terminal neat subtail `Y ⊆ archTail n Φ`
with `Y ≠ archTail n Φ`, `I4ArchFree (minusSide n) Y`, and connected `frontier Y`. -/
theorem stage1ConnectedR24_removes_arch_on_archTail (R : OriginalRealization U) {m n h : ℕ}
    (hn : 0 < n) {X_init : Set (W U)} (hX : IsClosed X_init) (Φ : ProductChartInTail U X_init)
    (N : NeatFrontier U (archTail n Φ))
    (hInv : InvUpTo 3 n (archTail n Φ))
    (hQ4 : ComponentsMeetFrontier U (minusSide n) (archTail n Φ))
    (habove : archTail n Φ ⊆ {x | R.inputs.level m < R.function x})
    (hdeep : {x | R.inputs.level h ≤ R.function x} ⊆ archTail n Φ) :
    ¬ I4ArchFree (minusSide n) (archTail n Φ) ∧
    ∃ (b₁ r L₁ : ℕ), h ≤ b₁ ∧
      ∃ (Y : Set (W U)) (_NY : NeatFrontier U Y),
        Y ⊆ archTail n Φ ∧ Y ≠ archTail n Φ ∧
        IsClosed Y ∧ InvUpTo 3 n Y ∧ ComponentsMeetFrontier U (minusSide n) Y ∧
        FrontierComponentsMeetSide U (minusSide n) Y ∧
        I4ArchFree (minusSide n) Y ∧
        Subsingleton (ConnectedComponents (frontier Y)) ∧
        H2GenBound n r Y := by
  have hnotAF : ¬ I4ArchFree (minusSide n) (archTail n Φ) := not_i4ArchFree_archTail n hX Φ
  obtain ⟨b₁, r, L₁, hb₁, hprog⟩ :=
    i4Stage1ConnectedR24_holds R m n hn (archTail n Φ) N
      (isClosed_archTail n hX Φ) hInv hQ4 habove h hdeep
  obtain ⟨Y, NY, hY, hsub, _, _, hYinv, hYQ, hYF, hYAF, hYconn, hYBnd, _, _⟩ :=
    exists_terminal_of_iterProg_stepW hprog
  exact ⟨hnotAF, b₁, r, L₁, hb₁, Y, NY, hsub, fun heq => hnotAF (heq ▸ hYAF),
    hY, hYinv, hYQ, hYF, hYAF, hYconn, hYBnd⟩

/-- Ambient NON-VACUITY producer for T2 and T3: every homotopy 4-sphere produces an actual
`OriginalRealization U` with `I4Stage1ConnectedR24 R` PROVED unconditionally and `H1Target R`
reduced to `i3GeometryW R`, `I4Stage2ConnectedHalfPrepLeaf R`, and `i5GeometryW R`. -/
theorem exists_anchored_r24_stage1_discharged
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃ hc : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃ U : Opens ({p}ᶜ : Set M), ∃ R : OriginalRealization U,
          H1F.InitialExhaustionMeetsSides R ∧ stagesMeetFrontier R ∧
          I4T.I4Stage1ConnectedR24 R ∧
          (i3GeometryW R → I4T.I4Stage2ConnectedHalfPrepLeaf R → i5GeometryW R → H1Target R) := by
  obtain ⟨c, hc, U, R, init, meets, hasm⟩ := I4T.exists_anchored_r24_realization h p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
  exact ⟨c, hc, U, R, init, meets, i4Stage1ConnectedR24_holds R, fun h3 hPrep h5 =>
    hasm h3 (i4Stage1ConnectedR24_holds R) (I4T.i4Stage2ConnectedR24_of_half_prep_leaf R hPrep) h5⟩

end Poincare4D.H1.Handle.I4U
