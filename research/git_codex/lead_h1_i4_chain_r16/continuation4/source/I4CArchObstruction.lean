import I4CArchDisk
import I4CStage2Reduction

/-!
# T1 Official Arch Obstruction & Decision on `I4RealizeRelDisk R` (`I4CArchObstruction`)

Officially builds in `lead_h1_i4_chain_r16/continuation4`:
1. `archTail_obstruction_batch_ne_zero` & `archTail_obstruction_disk_class_ne_zero`
2. `not_i4GeneratorBatchConnected_of_archWitness` (EXACT required name)
3. **Compiled decision on `I4RealizeRelDisk R` and `I4SingleKillConnected R` as frozen in Continuation 3**:
   YES — the exact same arch witness refutes BOTH `I4RealizeRelDisk R` (`not_i4RealizeRelDisk_of_archWitness`)
   and `I4SingleKillConnected R` (`not_i4SingleKillConnected_of_archWitness`)!
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical

namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- On `archTail n Φ`, there exists an explicit continuous relative 2-disk `(D, hD_maps)` and class `w`
such that NO subtracted handle batch `S` in `band R m b` sends `D_*(w)` to `0`. -/
theorem archTail_obstruction_disk_class_ne_zero (R : OriginalRealization U) {m n b : ℕ}
    {X_init : Set (W U)} (hX : IsClosed X_init) (Φ : ProductChartInTail U X_init)
    (N : NeatFrontier U (archTail n Φ)) :
    ∃ (D : C(CXDiskTwo, archTail n Φ))
      (hD_maps : MapsTo D cxDiskTwoBoundary (minusBoundary n (archTail n Φ)))
      (w : integralRelativeHomology 2 cxDiskTwoBoundary),
      ∀ {j : ℕ} (S : Fin j → HandleSiteR2 (archTail n Φ) N .subtract)
        {O : Set (W U)} (_hOB : O ⊆ band R m b)
        (Res : HandleResultR2 (archTail n Φ) N .subtract S O),
        integralRelativeHomologyMap 2 (ContinuousMap.id (archTail n Φ))
          (subset_minusBoundary_traceMinus n Res.nested)
          (integralRelativeHomologyMap 2 D hD_maps w) ≠ 0 := by
  let u : C(W U, ℝ) := ⟨archUFun Φ, continuous_archUFun Φ⟩
  let M0 : Set (W U) := {w | u w = 0}
  let M1 : Set (W U) := {w | u w = 1}
  have hM0_cl : IsClosed M0 := isClosed_eq u.continuous continuous_const
  have hM1_cl : IsClosed M1 := isClosed_eq u.continuous continuous_const
  have hM_disj : Disjoint M0 M1 := disjoint_left.mpr fun _ h0 h1 => by
    change u _ = 0 at h0; change u _ = 1 at h1; linarith
  have hu_range : ∀ w, u w ∈ Icc (0 : ℝ) 1 := fun w => by
    change archUFun Φ w ∈ Icc 0 1; unfold archUFun
    split_ifs
    · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hM_cov : frontier (archTail n Φ) ∩ sideSet U (minusSide n) ⊆ M0 ∪ M1 :=
    archTail_frontier_side_split hX Φ
  obtain ⟨D, hD_maps, hD_plus, hD_minus, hD_up, hD_down⟩ := archTail_exists_mixed_disk n Φ
  obtain ⟨c, hc⟩ := exists_nonzero_h1_circle
  obtain ⟨w, hw⟩ := arch_exists_relative_h2_disk_class c
  refine ⟨D, hD_maps, w, fun {j} S {O} hOB Res => ?_⟩
  have hM0_sub4 : M0 ⊆ Φ.toFun '' (closedBall (0 : Euclidean4) 4 ×ˢ univ) := by
    intro z hz; by_contra h4
    change archUFun Φ z = 0 at hz; unfold archUFun at hz; rw [ite_eq_right h4] at hz; norm_num at hz
  have hM0_comp : IsCompact M0 :=
    (Φ.isCompact_image_of_isClosed (isClosed_closedBall.prod isClosed_univ)
      (prod_mono (closedBall_subset_closedBall (by norm_num)) Subset.rfl)).of_isClosed_subset hM0_cl hM0_sub4
  have hO_sub : closure O ⊆ {z | R.function z ≤ R.inputs.level b} :=
    closure_minimal (fun z hz => (hOB hz).2.le) (isClosed_le R.data.smooth.continuous continuous_const)
  have hM0O_comp : IsCompact (M0 ∪ closure O) :=
    hM0_comp.union ((R.exhaustion.isCompact b).of_isClosed_subset isClosed_closure (by rw [R.exhaustion_eq]; exact hO_sub))
  have hcov_exh : M0 ∪ closure O ⊆ ⋃ k : ℕ, {z | R.function z < R.inputs.level k} := by
    intro z _
    have hk := R.exhaustion.mem_find z
    have hlt : R.inputs.level (R.exhaustion.find z) < R.inputs.level (R.exhaustion.find z + 1) :=
      (R.inputs.lower _).trans (R.inputs.upper _)
    exact mem_iUnion.mpr ⟨R.exhaustion.find z + 1, lt_of_le_of_lt (by simpa [R.exhaustion_eq] using hk) hlt⟩
  obtain ⟨Ffin, hFfin⟩ := hM0O_comp.elim_finite_subcover
    (fun k => {z | R.function z < R.inputs.level k})
    (fun _ => isOpen_lt R.data.smooth.continuous continuous_const) hcov_exh
  let b_ext := Ffin.sup id
  have hmono : StrictMono R.inputs.level :=
    strictMono_nat_of_lt_succ fun k => (R.inputs.lower k).trans (R.inputs.upper k)
  have hM0_lt : M0 ∪ closure O ⊆ {z | R.function z < R.inputs.level b_ext} := fun z hz => by
    obtain ⟨k, hkF, hkz⟩ := mem_iUnion₂.mp (hFfin hz)
    exact lt_of_lt_of_le hkz (hmono.monotone (Finset.le_sup (f := id) hkF))
  exact arch_obstruction_disk_class_ne_zero R hM0_cl hM1_cl hM_disj hM_cov u hu_range
    (fun _ h => h) (fun _ h => h) D hD_maps hD_plus hD_minus hD_up hD_down w ⟨c, hc, hw⟩ S hM0_lt Res

theorem archTail_obstruction_batch_ne_zero (R : OriginalRealization U) {m n b : ℕ}
    {X_init : Set (W U)} (hX : IsClosed X_init) (Φ : ProductChartInTail U X_init)
    (N : NeatFrontier U (archTail n Φ))
    {j : ℕ} (S : Fin j → HandleSiteR2 (archTail n Φ) N .subtract)
    {O : Set (W U)} (hOB : O ⊆ band R m b)
    (Res : HandleResultR2 (archTail n Φ) N .subtract S O) :
    integralRelativeHomologyMap 2 (ContinuousMap.id (archTail n Φ))
      (subset_minusBoundary_traceMinus n Res.nested) ≠ 0 := by
  obtain ⟨D, hD_maps, w, hne⟩ := archTail_obstruction_disk_class_ne_zero R (m := m) (b := b) hX Φ N
  intro hzero; exact hne S hOB Res (by rw [hzero]; rfl)

/-- Explicit regularity + invariants + `FrontierComponentsMeetSide` packet for `archTail n Φ`. -/
def ArchWitnessPacket (R : OriginalRealization U) : Prop :=
  ∀ d : ℕ, ∃ (m n h : ℕ) (X_init : Set (W U)) (Φ : ProductChartInTail U X_init),
    0 < n ∧ IsClosed X_init ∧
    X_init ⊆ {x | R.inputs.level (m + d) < R.function x} ∧
    {x | R.inputs.level h ≤ R.function x} ⊆ archTail n Φ ∧
    Nonempty (NeatFrontier U (archTail n Φ)) ∧
    InvUpTo 3 n (archTail n Φ) ∧
    ComponentsMeetFrontier U (minusSide n) (archTail n Φ) ∧
    FrontierComponentsMeetSide U (minusSide n) (archTail n Φ)

/-- T1 OFFICIAL REFUTATION: `I4GeneratorBatchConnected R` (`I4CRepairR22.lean`) is FALSE on any
realization carrying an arch witness (even with `FrontierComponentsMeetSide` satisfied!). -/
theorem not_i4GeneratorBatchConnected_of_archWitness (R : OriginalRealization U)
    (hw : ArchWitnessPacket R) : ¬ I4GeneratorBatchConnected R := by
  rintro ⟨d, hd⟩
  obtain ⟨m, n, h, X_init, Φ, hn, hX, hab, hdeep, ⟨Nbad⟩, hInv3, hQ4, hFCM⟩ := hw d
  obtain ⟨b, -, hbatch⟩ := hd m n h hn
  have hab' : archTail n Φ ⊆ {x | R.inputs.level (m + d) < R.function x} := fun x hx => hab hx.1
  have hFG : Module.Finite ℤ (integralRelativeHomology 2 (minusBoundary n (archTail n Φ))) :=
    i4FiniteGenH2_holds R n (archTail n Φ) Nbad (isCompact_compactCompl_of_deep R hdeep)
  obtain ⟨j, S, -, hdisj, O, hO, hSO, hOB, hzero⟩ :=
    hbatch (archTail n Φ) Nbad (isClosed_archTail n hX Φ) hInv3 hQ4 hFCM hab' hdeep hFG
  obtain ⟨Res⟩ := handleNeatTargetR2_holds .subtract (archTail n Φ) Nbad j S hdisj O hO hSO
  exact archTail_obstruction_batch_ne_zero R hX Φ Nbad S hOB Res (hzero Res)

/-- T1 COMPILED DECISION ON `I4RealizeRelDisk R`: FALSE AS FROZEN! The exact same arch witness
defeats `I4RealizeRelDisk R` (`I4CStage2Reduction.lean:137`) because `archTail n Φ` satisfies
`FrontierComponentsMeetSide` and carries a continuous mixed relative 2-disk whose class no
subtracted handle can kill. -/
theorem not_i4RealizeRelDisk_of_archWitness (R : OriginalRealization U)
    (hw : ArchWitnessPacket R) : ¬ I4RealizeRelDisk R := by
  rintro ⟨d, hd⟩
  obtain ⟨m, n, h, X_init, Φ, hn, hX, hab, hdeep, ⟨Nbad⟩, hInv3, hQ4, hFCM⟩ := hw d
  obtain ⟨b, -, hstep⟩ := hd m n h hn
  have hab' : archTail n Φ ⊆ {x | R.inputs.level (m + d) < R.function x} := fun x hx => hab hx.1
  obtain ⟨D, hD_maps, w, hne⟩ := archTail_obstruction_disk_class_ne_zero R (m := m) (b := b) hX Φ Nbad
  obtain ⟨S, -, -, O, hO, hSO, hO_cl, hkill⟩ :=
    hstep (archTail n Φ) Nbad (isClosed_archTail n hX Φ) hInv3 hQ4 hFCM hab' hdeep D hD_maps w
  have hdisj : Pairwise (fun i i' : Fin 1 => Disjoint (S i).disk (S i').disk) :=
    fun i i' h => False.elim (h (Subsingleton.elim i i'))
  obtain ⟨Res⟩ := handleNeatTargetR2_holds .subtract (archTail n Φ) Nbad 1 S hdisj O hO
    (fun i => Subsingleton.elim i 0 ▸ hSO)
  exact hne S ((subset_closure.trans hO_cl).trans inter_subset_left) Res (hkill Res)

/-- T1 COMPILED DECISION ON `I4SingleKillConnected R`: also FALSE AS FROZEN on the same arch witness! -/
theorem not_i4SingleKillConnected_of_archWitness (R : OriginalRealization U)
    (hw : ArchWitnessPacket R) : ¬ I4SingleKillConnected R := by
  rintro ⟨d, hd⟩
  obtain ⟨m, n, h, X_init, Φ, hn, hX, hab, hdeep, ⟨Nbad⟩, hInv3, hQ4, hFCM⟩ := hw d
  obtain ⟨b, -, hstep⟩ := hd m n h hn
  have hab' : archTail n Φ ⊆ {x | R.inputs.level (m + d) < R.function x} := fun x hx => hab hx.1
  obtain ⟨D, hD_maps, w, hne⟩ := archTail_obstruction_disk_class_ne_zero R (m := m) (b := b) hX Φ Nbad
  obtain ⟨S, -, -, O, hO, hSO, hO_cl, hkill⟩ :=
    hstep (archTail n Φ) Nbad (isClosed_archTail n hX Φ) hInv3 hQ4 hFCM hab' hdeep
      (integralRelativeHomologyMap 2 D hD_maps w)
  have hdisj : Pairwise (fun i i' : Fin 1 => Disjoint (S i).disk (S i').disk) :=
    fun i i' h => False.elim (h (Subsingleton.elim i i'))
  obtain ⟨Res⟩ := handleNeatTargetR2_holds .subtract (archTail n Φ) Nbad 1 S hdisj O hO
    (fun i => Subsingleton.elim i 0 ▸ hSO)
  exact hne S ((subset_closure.trans hO_cl).trans inter_subset_left) Res (hkill Res)

end Poincare4D.H1.Handle.I4C
