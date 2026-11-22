import I4UStage1R24

/-!
# Single `.half` 1-Handle Core Preservation, `g = 0` Check, and Top-of-Band Forcing (`I4UHalfCorePreserve`)

Proves UNCONDITIONALLY (standard axioms only):
1. `subsingleton_frontierSide_of_single_half_one` &
   `connectedStage2Core_and_archFree_of_single_half_one`:
   for ANY single `.half (minusSide n)` 1-handle (`j = 1`, `k = 1`, `O ⊆ band R m b₂`), EVERY
   `Res : HandleResultR2` preserves connected `frontierSide`, `I4ArchFree`, connected `frontier`,
   `FrontierComponentsMeetSide`, `ComponentsMeetFrontier`, and `InvUpTo 3`.
2. `half_prep_holds_at_zero_of_interior_frontier`:
   degenerate case `g = 0` of `I4Stage2ConnectedHalfPrepLeaf` holds via `j = 0, O = ∅` whenever
   `(frontier X ∩ interiorStratum U).Nonempty`.
3. `b1_eq_b2_of_core_above_prev` & `b1_eq_b2_of_disk_above_prev`:
   when `b₂ ≤ k + 1` and either a subtracted core or the filling disk `f` meets `originalTail R k`,
   any `b₁ ≤ b₂` satisfying the `I4Stage2ConnectedHalfPrepLeaf` post-conditions is FORCED to equal `b₂`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical unitInterval

namespace Poincare4D.H1.Handle.I4U
open Poincare4D.H1 Poincare4D.H1.Handle I4C I4S I4T
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem subsingleton_frontierSide_of_conn_archFree {s : Side} {X : Set (W U)}
    (hConn : Subsingleton (ConnectedComponents (frontier X))) (hAF : I4ArchFree s X) :
    Subsingleton (ConnectedComponents (frontierSide s X)) :=
  ⟨fun _ _ => hAF (hConn.allEq _ _)⟩

theorem subsingleton_frontierSide_of_single_half_one {s : Side} {X : Set (W U)}
    (N : NeatFrontier U X) {S : Fin 1 → HandleSiteR2 X N .subtract}
    (hp : (S 0).placement = .half s) (hk : (S 0).k = 1)
    {O : Set (W U)} (Res : HandleResultR2 X N .subtract S O)
    (hConn : Subsingleton (ConnectedComponents (frontier X))) (hAF : I4ArchFree s X) :
    Subsingleton (ConnectedComponents (frontierSide s Res.tail)) := by
  have hSubX : Subsingleton (ConnectedComponents (frontierSide s X)) :=
    subsingleton_frontierSide_of_conn_archFree hConn hAF
  obtain ⟨e⟩ := frontierSide_pi0_equiv_half_coreUnion N hp hk Res
  let As : Set (W U) := frontierSide s X ∪ (S 0).disk
  let incA : C(frontierSide s X, As) :=
    ⟨fun w => ⟨w.val, Or.inl w.property⟩, continuous_subtype_val.subtype_mk _⟩
  have hsurj : Surjective (ccMap incA) := fun c => by
    obtain ⟨z, rfl⟩ := cc_exists_mk c
    rcases z.property with hfs | ⟨v, hv, hfv⟩
    · exact ⟨ConnectedComponents.mk ⟨z.val, hfs⟩, rfl⟩
    · have hdom : coreDom (S 0).placement (S 0).k = closedBall (0 : Disk (S 0).k) 1 := by
        rw [hp]; rfl
      have hstr : (S 0).disk ⊆ sideSet U s := by
        have h := (S 0).in_stratum; unfold HandleSiteR2.disk; rw [hp] at h ⊢; exact h
      let e0 : Disk (S 0).k := PiLp.single 2 ⟨0, (S 0).one_le⟩ (1 : ℝ)
      have he0S : e0 ∈ sphere (0 : Disk (S 0).k) 1 := by simp [e0, PiLp.norm_single]
      have hatt : (S 0).core e0 ∈ frontierSide s X :=
        ⟨by have h := (S 0).attaching; rw [hp] at h; exact h ⟨e0, he0S, rfl⟩,
          hstr ⟨e0, hdom.symm ▸ sphere_subset_closedBall he0S, rfl⟩⟩
      let seg (t : unitInterval) : Disk (S 0).k := (1 - (t : ℝ)) • e0 + (t : ℝ) • v
      have hseg (t : unitInterval) : seg t ∈ closedBall 0 1 :=
        convex_closedBall 0 1 (sphere_subset_closedBall he0S) (hdom ▸ hv)
          (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
      have hj : Joined (incA ⟨(S 0).core e0, hatt⟩) z :=
        ⟨⟨⟨fun t => ⟨(S 0).core (seg t), Or.inr ⟨seg t, hdom.symm ▸ hseg t, rfl⟩⟩,
          ((S 0).smooth.continuous.comp (((continuous_const.sub continuous_subtype_val).smul
            continuous_const).add (continuous_subtype_val.smul continuous_const))).subtype_mk _⟩,
          Subtype.ext (by simp [seg, incA]), Subtype.ext (by simp [seg, hfv])⟩⟩
      exact ⟨ConnectedComponents.mk ⟨(S 0).core e0, hatt⟩,
        ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq (pathComponent_subset_component _ hj))⟩
  have hSubAs : Subsingleton (ConnectedComponents As) := ⟨fun a b => by
    obtain ⟨a', rfl⟩ := hsurj a
    obtain ⟨b', rfl⟩ := hsurj b
    exact congrArg (ccMap incA) (hSubX.allEq a' b')⟩
  exact ⟨fun a b => e.injective (hSubAs.allEq (e a) (e b))⟩

/-- Every single `.half (minusSide n)` 1-handle inside `band R m b₂` preserves ALL of
`ConnectedStage2Core`, `I4ArchFree`, and connected `frontierSide` for EVERY `Res`. -/
theorem connectedStage2Core_and_archFree_of_single_half_one (R : OriginalRealization U)
    {m n b₂ : ℕ} {X : Set (W U)} (N : NeatFrontier U X)
    (hCore : ConnectedStage2Core R m n X) (hAF : I4ArchFree (minusSide n) X)
    (hdeep : originalTail R b₂ ⊆ X)
    {S : Fin 1 → HandleSiteR2 X N .subtract}
    (hp : (S 0).placement = .half (minusSide n)) (hk : (S 0).k = 1)
    {O : Set (W U)} (hOB : O ⊆ band R m b₂)
    (Res : HandleResultR2 X N .subtract S O) :
    ConnectedStage2Core R m n Res.tail ∧
    I4ArchFree (minusSide n) Res.tail ∧
    Subsingleton (ConnectedComponents (frontierSide (minusSide n) Res.tail)) := by
  let s := minusSide n
  have hdp_new : {x | R.inputs.level b₂ ≤ R.function x} ⊆ Res.tail := fun x hx => by
    have hxO : x ∈ X \ O := ⟨hdeep hx, fun ho => not_lt_of_ge hx (hOB ho).2⟩
    rw [← Res.outside] at hxO; exact hxO.1
  have hInv_new := invUpTo_three_of_single_half_one_subtract R hCore.1 hp hk hOB Res hCore.2.2.1
  have hne_fs : (frontierSide s Res.tail).Nonempty := by
    obtain ⟨f, _, _, _, hbF', _, _, hflat⟩ := cocore_half1_data Res.closed hp hk (Res.cocore 0)
    let e0 : Disk 3 := PiLp.single 2 ⟨0, by decide⟩ (1 : ℝ)
    have he0S : e0 ∈ sphere (0 : Disk 3) 1 := by simp [e0, PiLp.norm_single]
    have hs' : (e0, (0 : ℝ)) ∈ sphere (0 : Disk 3 × ℝ) 1 :=
      mem_sphere_zero_iff_norm.mpr (by
        rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg e0)]
        exact mem_sphere_zero_iff_norm.mp he0S)
    exact ⟨f (e0, 0), hbF' ⟨(e0, 0), ⟨hs', sphere_subset_closedBall hs', (le_rfl : (0 : ℝ) ≤ 0)⟩, rfl⟩,
      hflat e0 (sphere_subset_closedBall he0S)⟩
  have hQ_new := componentsMeetFrontier_of_nonempty_frontierSide R Res.neat hInv_new hdp_new hne_fs
  have hF_new := frontierComponentsMeetSide_of_single_half_one N hp hk Res hCore.2.2.2.2.1
  have hSubSide := subsingleton_frontierSide_of_single_half_one N hp hk Res hCore.2.2.2.2.2 hAF
  have hConn_new := subsingleton_connectedComponents_frontier_of_frontierSide hF_new hSubSide
  exact ⟨⟨Res.closed, Res.nested.trans hCore.2.1, hInv_new, hQ_new, hF_new, hConn_new⟩,
    fun _ _ _ => hSubSide.allEq _ _, hSubSide⟩

/-- Degenerate `g = 0` check: `I4Stage2ConnectedHalfPrepLeaf` holds at `g = 0` via `j = 0, O = ∅`
whenever `(frontier X ∩ interiorStratum U).Nonempty`. -/
theorem half_prep_holds_at_zero_of_interior_frontier (R : OriginalRealization U)
    {m n b₂ : ℕ} {X : Set (W U)} (N : NeatFrontier U X)
    (hCore : ConnectedStage2Core R m n X) (hBand : Stage2BandState R m n b₂ X)
    (hp : (frontier X ∩ interiorStratum U).Nonempty) :
    ∃ (j : ℕ) (S : Fin j → HandleSiteR2 X N .subtract)
      (hhalf : ∀ i, (S i).placement = .half (minusSide n)),
      (∀ i, (S i).k = 1) ∧ Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) ∧
      ∃ O : Set (W U), IsOpen O ∧ (∀ i, (S i).disk ⊆ O) ∧ O ⊆ band R m b₂ ∧
        ∀ Res : HandleResultR2 X N .subtract S O,
          ConnectedStage2Core R m n Res.tail ∧
          ∃ (b₁ : ℕ), b₁ ≤ b₂ ∧ frontier Res.tail ⊆ band R m b₁ ∧
            ∃ (hdeep : originalTail R b₁ ⊆ Res.tail), I4ArchFree (minusSide n) Res.tail ∧
              BandRelPi1From (minusSide n) (band R m b₁) (band R m b₂) Res.tail ∧
              ∃ (f : C(UnitDisk, Res.tail)), (∀ z, (f z).val ∈ band R m b₁ ∩ interiorStratum U) ∧
                ∃ (hfF : ∀ z : UnitDisk, z.val ∈ sphere (0 : Disk 2) 1 → (f z).val ∈ frontier Res.tail)
                  (c : integralRelativeHomology 2 unitDiskBoundary),
                  integralRelativeHomologyMap 2 f (fun z hz => Or.inl (hfF z hz)) c =
                    halfSubtractH2Equiv n N hhalf Res (isCompact_frontier_of_compactCompl
                      (isCompact_compactCompl_of_deep R (h := b₁) hdeep)) 0 := by
  obtain ⟨b₁, hbb, hfr, hdeep, hAF, hPi⟩ := hBand
  obtain ⟨p, hpF, hpI⟩ := hp
  refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
    ∅, isOpen_empty, fun i => Fin.elim0 i, empty_subset _, fun Res => ?_⟩
  have hEq : Res.tail = X := by simpa only [sdiff_empty] using Res.outside
  have hCore' : ConnectedStage2Core R m n Res.tail := by rw [hEq]; exact hCore
  have hfr' : frontier Res.tail ⊆ band R m b₁ := by rw [hEq]; exact hfr
  have hdeep' : originalTail R b₁ ⊆ Res.tail := by rw [hEq]; exact hdeep
  have hAF' : I4ArchFree (minusSide n) Res.tail := by rw [hEq]; exact hAF
  have hPi' : BandRelPi1From (minusSide n) (band R m b₁) (band R m b₂) Res.tail := by
    rw [hEq]; exact hPi
  have hpF' : p ∈ frontier Res.tail := by rw [hEq]; exact hpF
  refine ⟨hCore', b₁, hbb, hfr', hdeep', hAF', hPi', ?_⟩
  let f : C(UnitDisk, Res.tail) :=
    ContinuousMap.const UnitDisk ⟨p, Res.closed.frontier_subset hpF'⟩
  refine ⟨f, fun _ => ⟨hfr hpF, hpI⟩, fun _ _ => hpF', 0, ?_⟩
  exact (map_zero _).trans (map_zero _).symm

/-- If `b₂ ≤ k + 1` and any subtracted handle core touches `originalTail R k`, then `b₁ ≤ b₂` with
`originalTail R b₁ ⊆ Res.tail` is FORCED to satisfy `b₁ = b₂`. -/
theorem b1_eq_b2_of_core_above_prev (R : OriginalRealization U) {b₁ b₂ k : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    {S : Fin j → HandleSiteR2 X N .subtract} {O : Set (W U)}
    (Res : HandleResultR2 X N .subtract S O)
    (hbb : b₁ ≤ b₂) (hb₂k : b₂ ≤ k + 1) (hdeep : originalTail R b₁ ⊆ Res.tail)
    {i : Fin j} {w : W U} (hwD : w ∈ (S i).disk) (hwK : R.inputs.level k ≤ R.function w) :
    b₁ = b₂ := by
  have hmono : StrictMono R.inputs.level :=
    strictMono_nat_of_lt_succ fun t => (R.inputs.lower t).trans (R.inputs.upper t)
  by_contra hne
  have hle : b₁ ≤ k := by omega
  have hwY : w ∈ Res.tail := hdeep (le_trans (hmono.monotone hle) hwK)
  exact (Res.core_done i).le_bot ⟨hwD, hwY⟩

/-- If `b₂ ≤ k + 1` and a disk `f` reaches `originalTail R k`, then `b₁ ≤ b₂` with
`∀ z, (f z).val ∈ band R m b₁` is FORCED to satisfy `b₁ = b₂`. -/
theorem b1_eq_b2_of_disk_above_prev (R : OriginalRealization U) {m b₁ b₂ k : ℕ}
    {Y : Set (W U)} (f : C(UnitDisk, Y))
    (hbb : b₁ ≤ b₂) (hb₂k : b₂ ≤ k + 1) (hfB : ∀ z, (f z).val ∈ band R m b₁)
    {z₀ : UnitDisk} (hzK : R.inputs.level k ≤ R.function (f z₀).val) :
    b₁ = b₂ := by
  have hmono : StrictMono R.inputs.level :=
    strictMono_nat_of_lt_succ fun t => (R.inputs.lower t).trans (R.inputs.upper t)
  by_contra hne
  have hle : b₁ ≤ k := by omega
  exact not_lt_of_ge (le_trans (hmono.monotone hle) hzK) (hfB z₀).2

end Poincare4D.H1.Handle.I4U
