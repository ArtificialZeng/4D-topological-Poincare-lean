import I4CStatementsR23
import I4CArchObstruction

/-!
# R23 Compiled Reduction `i4GeometryWR22_of_stage1_stage2_R23` & Non-Vacuity (`I4CReductionR23`)

Proves:
1. `i4GeometryWR22_of_stage1_stage2_R23`: composes `I4Stage1ArchFree R`, `I4BandRelPi1Leaf R`, and
   `I4Stage2ArchFreeR23 R` into `i4GeometryWR22 R` (with NO `∃ b` before `∀ X` and explicit `I4ArchFree`).
2. `h1Target_of_i3_i4R23_i5`: anchored H1 assembly from the R23 leaves.
3. Non-vacuity checks:
   - `not_i4ArchFree_archTail`: proves `¬ I4ArchFree (minusSide n) (archTail n Φ)` on the concrete
     polynomial arch model (proving `I4ArchFree` is nontrivial and genuinely excludes arches!).
   - `exists_anchored_r23_realization`: inhabits `OriginalRealization U` + `stagesMeetFrontier R`
     on an actual punctured homotopy 4-sphere.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical

namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle Poincare4D.H1.Handle.H1F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- T1 COMPILED REDUCTION (R23): `i4GeometryWR22 R` follows from `I4Stage1ArchFree R`,
`I4BandRelPi1Leaf R`, and `I4Stage2ArchFreeR23 R` (NO `∃ b` before `∀ X`, explicit `I4ArchFree`). -/
theorem i4GeometryWR22_of_stage1_stage2_R23 (R : OriginalRealization U)
    (hStage1 : I4Stage1ArchFree R) (hBand : I4BandRelPi1Leaf R)
    (hStage2 : I4Stage2ArchFreeR23 R) : i4GeometryWR22 R := by
  have hmono : StrictMono R.inputs.level :=
    strictMono_nat_of_lt_succ fun k => (R.inputs.lower k).trans (R.inputs.upper k)
  obtain ⟨d, hd⟩ := hBand
  refine ⟨d, fun m n hn X N hX hInv hQ4 habove h hdeep => ?_⟩
  have hab0 : X ⊆ {x | R.inputs.level m < R.function x} := fun x hx =>
    lt_of_le_of_lt (hmono.monotone (Nat.le_add_right m d)) (habove hx)
  obtain ⟨b₁, r, L₁, hb₁, hS1⟩ := hStage1 m n hn X N hX hInv hQ4 hab0 h hdeep
  have hdeep1 : {x | R.inputs.level b₁ ≤ R.function x} ⊆ X := fun x hx =>
    hdeep (le_trans (hmono.monotone hb₁) hx)
  obtain ⟨b₂, hb₂, hBP_X⟩ := hd m n hn X N hX hInv habove b₁ hdeep1
  obtain ⟨L₂, hS2⟩ := hStage2 m n b₁ b₂ r hn hb₂
  have hband_sub : band R m b₁ ⊆ band R m b₂ := fun x hx =>
    ⟨hx.1, lt_of_lt_of_le hx.2 (hmono.monotone hb₂)⟩
  refine ⟨b₂, le_trans hb₁ hb₂, L₁ + L₂,
    iterProg_stepW_bind (iterProg_stepW_mono hband_sub (fun _ _ h => h) hS1) ?_⟩
  intro Y NY ⟨hY, hYX, hfrY, _, hInvY, hQ4Y, hFCMY, hAFY, hGenY, hdeepY, hBP_pres⟩
  exact hS2 Y NY hY (hYX.trans hab0) hfrY hdeepY hInvY hQ4Y hFCMY hAFY hGenY (hBP_pres b₂ hb₂ hBP_X)

/-- Anchored H1 assembly restated with the R23 leaves. -/
theorem h1Target_of_i3_i4R23_i5 (R : OriginalRealization U)
    (h3 : i3GeometryW R) (hStage1 : I4Stage1ArchFree R) (hBand : I4BandRelPi1Leaf R)
    (hStage2 : I4Stage2ArchFreeR23 R) (h5 : i5GeometryW R) (hC : stagesMeetFrontier R) :
    H1Target R :=
  h1Target_of_i3_i4R22_i5_of_stagesMeetFrontier R h3
    (i4GeometryWR22_of_stage1_stage2_R23 R hStage1 hBand hStage2) h5 hC

/-- NON-VACUITY OF `I4ArchFree` ON THE ARCH MODEL: `archTail n Φ` is NOT arch-free!
Its lower semicircle joins two points of `frontierSide (minusSide n) (archTail n Φ)` in the SAME
connected component of `frontier (archTail n Φ)` that lie in DIFFERENT connected components of
`frontierSide (minusSide n) (archTail n Φ)` (separated by `archUFun Φ = 0` vs `= 1`). -/
theorem not_i4ArchFree_archTail (n : ℕ) {X_init : Set (W U)} (hX : IsClosed X_init)
    (Φ : ProductChartInTail U X_init) :
    ¬ I4ArchFree (minusSide n) (archTail n Φ) := by
  intro hAF
  obtain ⟨D, -, hD_plus, hD_minus, hD_up, hD_down⟩ := archTail_exists_mixed_disk n Φ
  let pPlusW : W U := (D ⟨archEPlus.val, sphere_subset_closedBall archEPlus.property⟩).val
  let pMinusW : W U := (D ⟨archEMinus.val, sphere_subset_closedBall archEMinus.property⟩).val
  have hpP_fr : pPlusW ∈ frontier (archTail n Φ) := hD_down archEPlus (by change Real.sin 0 ≤ 0; simp)
  have hpM_fr : pMinusW ∈ frontier (archTail n Φ) := hD_down archEMinus (by change Real.sin Real.pi ≤ 0; simp)
  have hpP_s : pPlusW ∈ sideSet U (minusSide n) := (hD_up archEPlus (by change 0 ≤ Real.sin 0; simp)).2
  have hpM_s : pMinusW ∈ sideSet U (minusSide n) := (hD_up archEMinus (by change 0 ≤ Real.sin Real.pi; simp)).2
  let xP : frontierSide (minusSide n) (archTail n Φ) := ⟨pPlusW, hpP_fr, hpP_s⟩
  let xM : frontierSide (minusSide n) (archTail n Φ) := ⟨pMinusW, hpM_fr, hpM_s⟩
  -- Lower semicircle path in `frontier (archTail n Φ)` joining `xP` to `xM`
  let arc (t : unitInterval) : ArchS1 := archCirclePt (-(Real.pi * (t : ℝ)))
  have harc_cont : Continuous arc :=
    continuous_archCirclePt.comp ((continuous_const.mul continuous_subtype_val).neg)
  have harc_down (t : unitInterval) : (arc t).val 1 ≤ 0 := by
    change Real.sin (-(Real.pi * (t : ℝ))) ≤ 0
    rw [Real.sin_neg, neg_nonpos]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.property.1)
      (mul_le_of_le_one_right Real.pi_pos.le t.property.2)
  let γ : Path (inclFrontierSide (minusSide n) (archTail n Φ) xP)
      (inclFrontierSide (minusSide n) (archTail n Φ) xM) :=
    ⟨⟨fun t => ⟨(D ⟨(arc t).val, sphere_subset_closedBall (arc t).property⟩).val, hD_down (arc t) (harc_down t)⟩,
      (continuous_subtype_val.comp (D.continuous.comp ((continuous_subtype_val.comp harc_cont).subtype_mk _))).subtype_mk _⟩,
      Subtype.ext (by simp [arc, archCirclePt_zero, pPlusW, xP, inclFrontierSide]),
      Subtype.ext (by simp [arc, archCirclePt_neg_pi, pMinusW, xM, inclFrontierSide])⟩
  have hsame : ccMap (inclFrontierSide (minusSide n) (archTail n Φ)) (ConnectedComponents.mk xP) =
      ccMap (inclFrontierSide (minusSide n) (archTail n Φ)) (ConnectedComponents.mk xM) := by
    rw [ccMap_mk, ccMap_mk]
    exact ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq (pathComponent_subset_component _ ⟨γ⟩))
  have hcc_side : connectedComponent xP = connectedComponent xM :=
    ConnectedComponents.coe_eq_coe.mp (hAF hsame)
  -- Separate `xP` (`archUFun = 0`) and `xM` (`archUFun = 1`) by a clopen set in `frontierSide`
  let U0 : Set (frontierSide (minusSide n) (archTail n Φ)) := {z | archUFun Φ z.val = 0}
  let U1 : Set (frontierSide (minusSide n) (archTail n Φ)) := {z | archUFun Φ z.val = 1}
  have hU0_cl : IsClosed U0 := (isClosed_eq (continuous_archUFun Φ) continuous_const).preimage continuous_subtype_val
  have hU1_cl : IsClosed U1 := (isClosed_eq (continuous_archUFun Φ) continuous_const).preimage continuous_subtype_val
  have hU0_compl : U0ᶜ = U1 := by
    ext z; simp only [mem_compl_iff, mem_ofPred_eq, U0, U1]; constructor
    · intro hne
      rcases archTail_frontier_side_split hX Φ z.property with h0 | h1
      · exact absurd h0 hne
      · exact h1
    · intro h1 h0; linarith
  have hU0_clopen : IsClopen U0 := ⟨hU0_cl, isClosed_compl_iff.mp (by rw [hU0_compl]; exact hU1_cl)⟩
  have hsub := isConnected_connectedComponent.isPreconnected.subset_isClopen hU0_clopen
    ⟨xP, mem_connectedComponent, hD_plus⟩
  have hxM0 : archUFun Φ pMinusW = 0 := hsub (hcc_side.symm ▸ mem_connectedComponent)
  have hxM1 : archUFun Φ pMinusW = 1 := hD_minus
  linarith

/-- Non-vacuity of the ambient input: every homotopy 4-sphere produces an actual
`OriginalRealization U` with `stagesMeetFrontier R` feeding `h1Target_of_i3_i4R23_i5`. -/
theorem exists_anchored_r23_realization
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃ hc : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃ U : Opens ({p}ᶜ : Set M), ∃ R : OriginalRealization U,
          InitialExhaustionMeetsSides R ∧ stagesMeetFrontier R ∧
            (i3GeometryW R → I4Stage1ArchFree R → I4BandRelPi1Leaf R →
              I4Stage2ArchFreeR23 R → i5GeometryW R → H1Target R) := by
  obtain ⟨c, hc, U, R, init, meets, hasm⟩ := exists_anchored_h1Target_of_i3_i4R22_i5 h p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
  exact ⟨c, hc, U, R, init, meets, fun h3 hS1 hB hS2 h5 =>
    hasm h3 (i4GeometryWR22_of_stage1_stage2_R23 R hS1 hB hS2) h5⟩

end Poincare4D.H1.Handle.I4C
