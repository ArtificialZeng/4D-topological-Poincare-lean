import I4UStage1R24

/-!
# Compiled T1 Attack & Structural Audit on the R24 Statements (`I4UR24Attack`)

Proves UNCONDITIONALLY (standard axioms only):
1. `subsingleton_frontierSide_of_single_half_one` &
   `connectedStage2Core_and_archFree_of_single_half_one`:
   for ANY single `.half (minusSide n)` 1-handle (`j = 1`, `k = 1`, `O ⊆ band R m b₂`), EVERY
   `Res : HandleResultR2` preserves connected `frontierSide`, `I4ArchFree`, connected `frontier`,
   `FrontierComponentsMeetSide`, `ComponentsMeetFrontier`, and `InvUpTo 3`.
2. `half_prep_holds_at_zero_of_interior_frontier`:
   degenerate case `g = 0` of `I4Stage2ConnectedHalfPrepLeaf` holds via `j = 0, O = ∅` whenever
   `(frontier X ∩ interiorStratum U).Nonempty`.
3. **Top-of-band structural obstruction on `I4Stage2ConnectedHalfPrepLeaf`**:
   - `b1_eq_b2_of_core_above_prev` & `b1_eq_b2_of_disk_above_prev`: when `b₂ = k + 1` (e.g.
     `b₂ = b₁₀ + 1`) and either a handle core or the filling disk `f` meets `originalTail R k`,
     the post-condition `b₁ ≤ b₂` is FORCED to satisfy `b₁ = b₂`.
   - `bandRelPi1From_self_of_single_half_one`: for ANY single `.half s` 1-handle with
     `frontier X ⊆ B₂` and `closure O ⊆ B₂`, `BandRelPi1From s B₂ B₂ Res.tail` IMPLIES
     `BandRelPi1From s B₂ B₂ X`!
   - Thus whenever `g` requires leaving `band R m (b₂ - 1)` while `BandRelPi1From (band R m b₂)
     (band R m b₂) X` fails, NO `j ≤ 1` `.half` 1-handle move with `closure O ⊆ band R m b₂`
     can satisfy `I4Stage2ConnectedHalfPrepLeaf`.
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

/-! ## 1. Single `.half` 1-handle preserves connected frontier, `I4ArchFree`, and `ConnectedStage2Core` -/

theorem subsingleton_frontierSide_of_conn_archFree {s : Side} {X : Set (W U)}
    (hConn : Subsingleton (ConnectedComponents (frontier X))) (hAF : I4ArchFree s X) :
    Subsingleton (ConnectedComponents (frontierSide s X)) :=
  ⟨fun a b => hAF (hConn.allEq _ _)⟩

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

/-! ## 2. Degenerate `g = 0` check for `I4Stage2ConnectedHalfPrepLeaf` -/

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
  refine ⟨hEq ▸ hCore, b₁, hbb, hEq ▸ hfr, hEq ▸ hdeep, hEq ▸ hAF, hEq ▸ hPi, ?_⟩
  let f : C(UnitDisk, Res.tail) :=
    ContinuousMap.const UnitDisk ⟨p, Res.closed.frontier_subset (hEq ▸ hpF)⟩
  refine ⟨f, fun _ => ⟨hfr hpF, hpI⟩, fun _ _ => hEq ▸ hpF, 0, ?_⟩
  rw [map_zero, map_zero]

/-! ## 3. Top-of-band structural obstruction on `I4Stage2ConnectedHalfPrepLeaf` -/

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

/-- Reflection of `BandRelPi1From s B₂ B₂` across ANY single `.half s` 1-handle in `B₂`:
if `Res.tail` satisfies `BandRelPi1From s B₂ B₂`, then `X` ALREADY satisfied `BandRelPi1From s B₂ B₂`! -/
theorem bandRelPi1From_self_of_single_half_one {s : Side} {X B₂ : Set (W U)}
    (N : NeatFrontier U X) (hfrX : frontier X ⊆ B₂)
    {S : Fin 1 → HandleSiteR2 X N .subtract} (hp : (S 0).placement = .half s) (hk : (S 0).k = 1)
    {O : Set (W U)} (hO_cl : closure O ⊆ B₂)
    (Res : HandleResultR2 X N .subtract S O)
    (hResPi : BandRelPi1From s B₂ B₂ Res.tail) :
    BandRelPi1From s B₂ B₂ X := by
  let T := trace .subtract X Res.tail
  have hT_sub : T ⊆ B₂ := trace_subset_of_closure_subset N hfrX hO_cl Res
  have hfrY_sub : frontier Res.tail ⊆ B₂ := fun w hw =>
    hT_sub ⟨Res.nested (Res.closed.frontier_subset hw), hw.2⟩
  have huC : (⋃ i : Fin 1, (Res.cocore i).set) = (Res.cocore 0).set := by
    ext z; simp only [mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun h => ⟨0, h⟩⟩
  obtain ⟨_, Hc, hc0, hTc, hc1, hcfix, hcbot, hctop⟩ := Res.retract_cocore
  rw [huC] at hc1 hcfix
  obtain ⟨f, hf, hinj, hset, hbF, hdY, hsideRead, hflatSide⟩ :=
    cocore_half1_data Res.closed hp hk (Res.cocore 0)
  let D : Set (Disk 3 × ℝ) := closedBall 0 1 ∩ {q | 0 ≤ q.2}
  let Dset : Set (W U) := f '' D
  have hD_sub_B₂ : Dset ⊆ B₂ := fun w hw =>
    hO_cl (subset_closure ((Res.cocore 0).in_support (hset.symm ▸ hw)))
  have hD_sub_T : Dset ⊆ T := fun w hw => by
    have := Res.retract_cocore.1 (Or.inr (mem_iUnion.mpr ⟨0, hset.symm ▸ hw⟩)); exact this
  have hDcomp : IsCompact Dset :=
    ((isCompact_closedBall (0 : Disk 3 × ℝ) 1).inter_right (isClosed_le continuous_const continuous_snd)).image hf
  obtain ⟨Hsc, hHsc0, hHsc1, hHscfix⟩ :=
    half_cocore_strong_retract isClosed_frontier f hf hinj hbF
      (hdY.trans fun _ hw hf' => hw (Res.closed.frontier_subset hf'))
  -- Step 1: Homotopy `H1` on `X ∩ B₂` fixing `Res.tail ∩ B₂`, preserving `sideSet U s`, ending in `CB`
  let XB := (X ∩ B₂ : Set (W U))
  let YB := (Res.tail ∩ B₂ : Set (W U))
  let CB : Set (W U) := (Res.tail ∪ Dset) ∩ B₂
  let H1_raw (p : unitInterval × XB) : W U :=
    if hw : p.2.val ∈ T then Hc (p.1, ⟨p.2.val, hw⟩) else p.2.val
  have hH1_Y (t : unitInterval) (w : XB) (hy : w.val ∈ Res.tail) : H1_raw (t, w) = w.val := by
    dsimp only [H1_raw]; split_ifs with ht
    · exact hcfix t ⟨w.val, ht⟩ (Or.inl (Res.closed.frontier_eq.symm ▸ ⟨hy, ht.2⟩))
    · rfl
  have hH1_mem (p : unitInterval × XB) : H1_raw p ∈ X ∩ B₂ := by
    dsimp only [H1_raw]; split_ifs with ht
    · exact ⟨(hTc p.1 ⟨p.2.val, ht⟩).1, hT_sub (hTc p.1 ⟨p.2.val, ht⟩)⟩
    · exact p.2.property
  have hH1_side (t : unitInterval) (w : XB) (hs : w.val ∈ sideSet U s) : H1_raw (t, w) ∈ sideSet U s := by
    dsimp only [H1_raw]; split_ifs with ht
    · cases s with | bottom => exact hcbot t ⟨w.val, ht⟩ hs | top => exact hctop t ⟨w.val, ht⟩ hs
    · exact hs
  have hH1_cont : Continuous H1_raw := by
    let E1 : Set (unitInterval × XB) := {p | p.2.val ∈ T}
    let E2 : Set (unitInterval × XB) := {p | p.2.val ∈ Res.tail}
    refine continuousOn_univ.mp ((eq_univ_of_forall fun p =>
      if hy : p.2.val ∈ Res.tail then Or.inr hy
      else Or.inl ⟨p.2.property.1, fun hi => hy (interior_subset hi)⟩ : E1 ∪ E2 = univ) ▸
      ContinuousOn.union_of_isClosed ?_ ((continuous_subtype_val.comp continuous_snd).continuousOn.congr
        fun p hp => hH1_Y p.1 p.2 hp)
        (((neat_isClosed N).sdiff isOpen_interior).preimage (continuous_subtype_val.comp continuous_snd))
        (Res.closed.preimage (continuous_subtype_val.comp continuous_snd)))
    rw [continuousOn_iff_continuous_domRestrict]
    exact (Hc.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _))).congr fun p => by
        change Hc (p.val.1, ⟨p.val.2.val, p.property⟩) = H1_raw p.val
        dsimp only [H1_raw]; rw [dite_eq_left (show p.val.2.val ∈ T from p.property)]
  have hH1_end (w : XB) : H1_raw (1, w) ∈ CB := by
    dsimp only [H1_raw]; split_ifs with ht
    · refine ⟨?_, hT_sub (hTc 1 ⟨w.val, ht⟩)⟩
      rcases hc1 ⟨w.val, ht⟩ with hfr | hcoc
      · exact Or.inl (Res.closed.frontier_subset hfr)
      · exact Or.inr (hset ▸ hcoc)
    · exact ⟨Or.inl (by by_contra hn; exact ht ⟨w.property.1, fun hi => hn (interior_subset hi)⟩), w.property.2⟩
  -- Step 2: Homotopy `H2` on `CB` fixing `Res.tail ∩ B₂`, ending in `Res.tail ∩ B₂`
  let H2_raw (p : unitInterval × CB) : W U :=
    if hD : p.2.val ∈ Dset then (Hsc (p.1, ⟨p.2.val, Or.inr hD⟩)).val else p.2.val
  have hH2_Y (t : unitInterval) (w : CB) (hy : w.val ∈ Res.tail) : H2_raw (t, w) = w.val := by
    dsimp only [H2_raw]; split_ifs with hD
    · have hfr : w.val ∈ frontier Res.tail := by
        obtain ⟨q, hq, hfq⟩ := hD
        rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hq.1) with h1 | hlt
        · exact hfq ▸ hbF ⟨q, ⟨mem_sphere_zero_iff_norm.mpr h1, hq⟩, rfl⟩
        · exact False.elim (hdY ⟨q, ⟨mem_ball_zero_iff.mpr hlt, hq⟩, hfq⟩ hy)
      exact congrArg (fun z : (frontier Res.tail ∪ Dset : Set (W U)) => z.val)
        (hHscfix t ⟨w.val, Or.inr hD⟩ hfr)
    · rfl
  have hH2_mem (p : unitInterval × CB) : H2_raw p ∈ X ∩ B₂ := by
    dsimp only [H2_raw]; split_ifs with hD
    · rcases (Hsc (p.1, ⟨p.2.val, Or.inr hD⟩)).property with hfr | hD'
      · exact ⟨Res.nested (Res.closed.frontier_subset hfr), hfrY_sub hfr⟩
      · exact ⟨(hD_sub_T hD').1, hD_sub_B₂ hD'⟩
    · exact ⟨Res.nested (p.2.property.1.resolve_right hD), p.2.property.2⟩
  have hH2_end (w : CB) : H2_raw (1, w) ∈ Res.tail ∩ B₂ := by
    dsimp only [H2_raw]; split_ifs with hD
    · exact ⟨Res.closed.frontier_subset (hHsc1 _), hfrY_sub (hHsc1 _)⟩
    · exact ⟨w.property.1.resolve_right hD, w.property.2⟩
  have hH2_cont : Continuous H2_raw := by
    let S1 : Set (unitInterval × CB) := {p | p.2.val ∈ Dset}
    let S2 : Set (unitInterval × CB) := {p | p.2.val ∈ Res.tail}
    refine continuousOn_univ.mp ((eq_univ_of_forall fun p => p.2.property.1.symm : S1 ∪ S2 = univ) ▸
      ContinuousOn.union_of_isClosed ?_ ((continuous_subtype_val.comp continuous_snd).continuousOn.congr
        fun p hp => hH2_Y p.1 p.2 hp)
        (hDcomp.isClosed.preimage (continuous_subtype_val.comp continuous_snd))
        (Res.closed.preimage (continuous_subtype_val.comp continuous_snd)))
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (Hsc.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk
        fun p => Or.inr p.property)))).congr fun p => by
      change (Hsc (p.val.1, ⟨p.val.2.val, Or.inr p.property⟩)).val = H2_raw p.val
      dsimp only [H2_raw]; rw [dite_eq_left (show p.val.2.val ∈ Dset from p.property)]
  -- Step 3: Walk any point of `X ∩ B₂ ∩ sideSet U s` inside `X ∩ B₂ ∩ sideSet U s` to `Res.tail ∩ B₂ ∩ sideSet U s`
  let XBs := (X ∩ B₂ ∩ sideSet U s : Set (W U))
  let YBs := (Res.tail ∩ B₂ ∩ sideSet U s : Set (W U))
  let iYX : C(YB, XB) := ⟨fun z => ⟨z.val, Res.nested z.property.1, z.property.2⟩,
    continuous_subtype_val.subtype_mk _⟩
  let iSX : C(XBs, XB) := ⟨fun z => ⟨z.val, z.property.1⟩, continuous_subtype_val.subtype_mk _⟩
  let iSYX : C(YBs, XBs) := ⟨fun z => ⟨z.val, ⟨Res.nested z.property.1.1, z.property.1.2⟩, z.property.2⟩,
    continuous_subtype_val.subtype_mk _⟩
  have walkToTail (x : XBs) : ∃ x2 : YBs, Nonempty (Path x (iSYX x2)) := by
    let xB : XB := ⟨x.val, x.property.1⟩
    let x1 : XBs := ⟨H1_raw (1, xB), hH1_mem (1, xB), hH1_side 1 xB x.property.2⟩
    let p1 : Path x x1 :=
      ⟨⟨fun t => ⟨H1_raw (t, xB), hH1_mem (t, xB), hH1_side t xB x.property.2⟩,
        (hH1_cont.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩,
        Subtype.ext (by
          change H1_raw (0, xB) = x.val; dsimp only [H1_raw]; split_ifs with ht
          · exact hc0 ⟨x.val, ht⟩
          · rfl), rfl⟩
    rcases (hH1_end xB).1 with hx1Y | hx1D
    · exact ⟨⟨x1.val, ⟨hx1Y, x1.property.1.2⟩, x1.property.2⟩, ⟨p1⟩⟩
    · obtain ⟨q, hq, hfq⟩ := hx1D
      obtain ⟨-, hq2⟩ := hsideRead q hq s (hfq.symm ▸ x1.property.2)
      have hq1 : q.1 ∈ closedBall (0 : Disk 3) 1 :=
        mem_closedBall_zero_iff.mpr (le_trans (le_max_left _ _)
          (by simpa [Prod.norm_def] using mem_closedBall_zero_iff.mp hq.1))
      let e0 : Disk 3 := PiLp.single 2 ⟨0, by decide⟩ (1 : ℝ)
      have he0S : e0 ∈ sphere (0 : Disk 3) 1 := by simp [e0, PiLp.norm_single]
      have he0_sph : (e0, (0 : ℝ)) ∈ sphere (0 : Disk 3 × ℝ) 1 :=
        mem_sphere_zero_iff_norm.mpr (by
          rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg e0)]
          exact mem_sphere_zero_iff_norm.mp he0S)
      let seg (t : unitInterval) : Disk 3 := (1 - (t : ℝ)) • q.1 + (t : ℝ) • e0
      have hseg (t : unitInterval) : seg t ∈ closedBall (0 : Disk 3) 1 :=
        convex_closedBall 0 1 hq1 (sphere_subset_closedBall he0S)
          (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
      have hsegD (t : unitInterval) : (seg t, (0 : ℝ)) ∈ D :=
        ⟨mem_closedBall_zero_iff.mpr (by
          rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
          exact mem_closedBall_zero_iff.mp (hseg t)), (le_rfl : (0 : ℝ) ≤ 0)⟩
      have hrimF : f (e0, 0) ∈ frontier Res.tail :=
        hbF ⟨(e0, 0), ⟨he0_sph, sphere_subset_closedBall he0_sph, (le_rfl : (0 : ℝ) ≤ 0)⟩, rfl⟩
      let x2 : YBs := ⟨f (e0, 0), ⟨Res.closed.frontier_subset hrimF, hfrY_sub hrimF⟩,
        hflatSide e0 (sphere_subset_closedBall he0S)⟩
      let p2 : Path x1 (iSYX x2) :=
        ⟨⟨fun t => ⟨f (seg t, 0), ⟨(hD_sub_T ⟨_, hsegD t, rfl⟩).1, hD_sub_B₂ ⟨_, hsegD t, rfl⟩⟩,
            hflatSide (seg t) (hseg t)⟩,
          ((hf.comp (((((continuous_const.sub continuous_subtype_val).smul continuous_const).add
            (continuous_subtype_val.smul continuous_const)).prodMk continuous_const))).subtype_mk _)⟩,
          Subtype.ext (by
            change f (seg 0, 0) = x1.val
            have h0 : (seg 0, (0 : ℝ)) = q := Prod.ext (by simp [seg]) hq2.symm
            rw [h0, hfq]),
          Subtype.ext (by
            change f (seg 1, 0) = f (e0, 0)
            have h1 : seg 1 = e0 := by simp [seg]
            rw [h1])⟩
      exact ⟨x2, ⟨p1.trans p2⟩⟩
  -- Step 4: Straighten any path in `X ∩ B₂` between points of `X ∩ B₂ ∩ sideSet U s`
  refine ⟨Subset.rfl, fun x y γ => ?_⟩
  obtain ⟨x2, ⟨βx⟩⟩ := walkToTail x
  obtain ⟨y2, ⟨βy⟩⟩ := walkToTail y
  let γ2 : Path (iYX ⟨x2.val, x2.property.1⟩) (iYX ⟨y2.val, y2.property.1⟩) :=
    (βx.map iSX.continuous).symm.trans (γ.trans (βy.map iSX.continuous))
  let γ2_1 : Path (⟨x2.val, Or.inl x2.property.1.1, x2.property.1.2⟩ : CB)
      ⟨y2.val, Or.inl y2.property.1.1, y2.property.1.2⟩ :=
    ⟨⟨fun t => ⟨H1_raw (1, γ2 t), hH1_end (γ2 t)⟩,
      (hH1_cont.comp (continuous_const.prodMk γ2.continuous)).subtype_mk _⟩,
      Subtype.ext (by change H1_raw (1, γ2 0) = x2.val; rw [γ2.source]; exact hH1_Y 1 _ x2.property.1.1),
      Subtype.ext (by change H1_raw (1, γ2 1) = y2.val; rw [γ2.target]; exact hH1_Y 1 _ y2.property.1.1)⟩
  let γ2_2 : Path (⟨x2.val, x2.property.1⟩ : YB) ⟨y2.val, y2.property.1⟩ :=
    ⟨⟨fun t => ⟨H2_raw (1, γ2_1 t), hH2_end (γ2_1 t)⟩,
      (hH2_cont.comp (continuous_const.prodMk γ2_1.continuous)).subtype_mk _⟩,
      Subtype.ext (by change H2_raw (1, γ2_1 0) = x2.val; rw [γ2_1.source]; exact hH2_Y 1 _ x2.property.1.1),
      Subtype.ext (by change H2_raw (1, γ2_1 1) = y2.val; rw [γ2_1.target]; exact hH2_Y 1 _ y2.property.1.1)⟩
  have hhom1 : γ2.Homotopic (γ2_1.map (continuous_subtype_val.subtype_mk
      fun z => ⟨z.property.1.elim Res.nested (fun hD => (hD_sub_T hD).1), z.property.2⟩ :
        Continuous (fun z : CB => (⟨z.val, z.property.1.elim Res.nested (fun hD => (hD_sub_T hD).1),
          z.property.2⟩ : XB)))) :=
    ⟨{ toFun := fun q => ⟨H1_raw (q.1, γ2 q.2), hH1_mem (q.1, γ2 q.2)⟩
       continuous_toFun := (hH1_cont.comp (continuous_fst.prodMk (γ2.continuous.comp continuous_snd))).subtype_mk _
       map_zero_left := fun t => Subtype.ext (by
         change H1_raw (0, γ2 t) = (γ2 t).val; dsimp only [H1_raw]; split_ifs with ht
         · exact hc0 ⟨(γ2 t).val, ht⟩
         · rfl)
       map_one_left := fun _ => Subtype.ext rfl
       prop' := fun a t ht => Subtype.ext (by
         rcases ht with rfl | rfl
         · change H1_raw (a, γ2 0) = (γ2 0).val; rw [γ2.source]; exact hH1_Y a _ x2.property.1.1
         · change H1_raw (a, γ2 1) = (γ2 1).val; rw [γ2.target]; exact hH1_Y a _ y2.property.1.1) }⟩
  have hhom2 : (γ2_1.map (continuous_subtype_val.subtype_mk
      fun z => ⟨z.property.1.elim Res.nested (fun hD => (hD_sub_T hD).1), z.property.2⟩ :
        Continuous (fun z : CB => (⟨z.val, z.property.1.elim Res.nested (fun hD => (hD_sub_T hD).1),
          z.property.2⟩ : XB)))).Homotopic (γ2_2.map iYX.continuous) :=
    ⟨{ toFun := fun q => ⟨H2_raw (q.1, γ2_1 q.2), hH2_mem (q.1, γ2_1 q.2)⟩
       continuous_toFun := (hH2_cont.comp (continuous_fst.prodMk (γ2_1.continuous.comp continuous_snd))).subtype_mk _
       map_zero_left := fun t => Subtype.ext (by
         change H2_raw (0, γ2_1 t) = (γ2_1 t).val; dsimp only [H2_raw]; split_ifs with hD
         · exact congrArg Subtype.val (hHsc0 ⟨(γ2_1 t).val, Or.inr hD⟩)
         · rfl)
       map_one_left := fun _ => Subtype.ext rfl
       prop' := fun a t ht => Subtype.ext (by
         rcases ht with rfl | rfl
         · change H2_raw (a, γ2_1 0) = (γ2_1 0).val; rw [γ2_1.source]; exact hH2_Y a _ x2.property.1.1
         · change H2_raw (a, γ2_1 1) = (γ2_1 1).val; rw [γ2_1.target]; exact hH2_Y a _ y2.property.1.1) }⟩
  obtain ⟨_, δ2, hδ2⟩ := hResPi.2 x2 y2 γ2_2
  have hγ2_δ2 : γ2.Homotopic ((δ2.map iSYX.continuous).map iSX.continuous) :=
    (hhom1.trans hhom2).trans (by
      have h' := hδ2.map iYX
      convert h' using 1)
  refine ⟨Subset.rfl, βx.trans ((δ2.map iSYX.continuous).trans βy.symm), ?_⟩
  have h1 : γ.Homotopic ((βx.map iSX.continuous).trans (γ2.trans (βy.map iSX.continuous).symm)) := by
    have hL := (Path.Homotopic.trans_symm (βx.map iSX.continuous)).hcomp (Path.Homotopic.refl γ)
    have hR := (Path.Homotopic.refl ((βx.map iSX.continuous).trans ((βx.map iSX.continuous).symm.trans γ))).hcomp
      (Path.Homotopic.trans_symm (βy.map iSX.continuous)).symm
    exact Path.Homotopic.Quotient.eq.mp (by
      change Path.Homotopic.Quotient.mk γ = _
      simp only [γ2, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
      rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl])
  have h2 := ((Path.Homotopic.refl (βx.map iSX.continuous)).hcomp
    (hγ2_δ2.hcomp (Path.Homotopic.refl (βy.map iSX.continuous).symm)))
  have hfinal := h1.trans h2
  convert hfinal using 1
  · ext t; rfl
  · rw [Path.map_trans, Path.map_trans, Path.map_symm]

end Poincare4D.H1.Handle.I4U
