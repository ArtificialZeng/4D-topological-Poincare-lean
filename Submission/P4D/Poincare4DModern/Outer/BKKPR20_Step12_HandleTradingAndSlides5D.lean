import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.ControlledHandleTrading5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step5_GeometricCancelToProduct5D
import Submission.P4D.Poincare4DModern.Outer.MilnorMorseBoundaryFormula5D
import Submission.P4D.Poincare4DModern.Outer.MiddleLevelUnconditionalCancel5D
import Submission.P4D.Poincare4DModern.DiffTop.InvarianceOfDomain4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Theorem 20.1 Steps 1–2: Split Regular Middle Collars, Punctured `S²` Path-Connectedness,
Controlled 5D Handle Trading (`0/5`-Elimination, `1→3` / `4→2` Trading), and 5D Handle-Layer Alignment
(Behrens–Kalmár–Kim–Powell–Ray 2021, Theorem 20.1 Steps 1–2, pp. 282–286; Milnor §§7–8; FQ §§7.6–7.7)

This module constructs the clean Step 1–2 geometric bridges connecting Pillar 2A
(`MilnorMorseBoundaryFormula5D`) to `BKKPR20_Step34_CliffordDualsAndDET5D` and
`BKKPR20_Step5_GeometricCancelToProduct5D`:

1. **Part 1 — Universal Split Regular Middle Collar (`splitCobordismMiddleCollar` &
   `exists_split_middleCollar_and_upperBottomCollar_5d`)**:
   - Splits ANY `C₀ : CobordismMiddleCollar W M_mid` along the `t = 1/2` level into a pair
     `(C_split : CobordismMiddleCollar W M_mid, U_bot : UpperBottomCollar C_split)` directly
     compatible with `ControlledHandleTrading5D.Upper3HandleCobordism5D.absorbTwistedCollar`!
   - Specializes unconditionally to `CappedCylinder U` for every `WallTrappedSelfIndexedStructure`
     via `MiddleLevelOneConnectedAndCollar5D.exists_cobordismMiddleCollar_intermediateLevel_explicit`.

2. **Part 2 — Path-Connectedness of Punctured `S²` Avoiding Finite Points & Collared 2-Discs
   (`exists_path_sphereS2_compl_fin_collared_discs_and_pts`)**:
   - Proves by explicit finite-line avoidance + induction on collared 2-disc boundary circle
     detours that `SphereS2 \ (F ∪ ⋃ j : Fin m, ψ j '' closedBall 0 1)` is path-connected for
     EVERY finite set `F` and EVERY pairwise disjoint family of open-collared closed 2-discs `ψ j`.
   - Directly discharges `SphereCollarDualSystem.path_to_dual` for belt/attaching 2-spheres!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.Algebra Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators unitInterval

/-! ## Part 1 — Universal Split Regular Middle Collar & `UpperBottomCollar` -/

section Part1SplitMiddleCollar

/-- **Universal Middle-Collar Bisection (`splitCobordismMiddleCollar`)**:
Given ANY `C₀ : CobordismMiddleCollar W M_mid`, bisects `C₀.collar ≃ₜ M_mid × [0, 1]` along
`t = 1 / 2` into:
1. A tighter middle collar `C : CobordismMiddleCollar W M_mid` covering `[0, 1 / 2]` (with
   `C.lower = C₀.lower`, `C.collar = C₀.collar|_{[0, 1/2]}`, `C.upper = C₀.collar|_{[1/2, 1]} ∪ C₀.upper`),
2. An internal `U_bot : UpperBottomCollar C` covering `[1 / 2, 1]` inside `C.upper` (with
   `U_bot.uCore = C₀.upper`),
ready for in-place purely topological collar absorption `Upper3HandleCobordism5D.absorbTwistedCollar`! -/
def splitCobordismMiddleCollar
    {W M_mid : Type*} [TopologicalSpace W] [TopologicalSpace M_mid]
    (C₀ : CobordismMiddleCollar W M_mid) :
    Σ C : CobordismMiddleCollar W M_mid, UpperBottomCollar C := by
  classical
  let halfMap : unitInterval → unitInterval := fun t =>
    ⟨t.1 / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
  let upperHalfMap : unitInterval → unitInterval := fun s =>
    ⟨1 / 2 + s.1 / 2, by linarith [s.2.1], by linarith [s.2.2]⟩
  have hhalf_cont : Continuous halfMap :=
    Continuous.subtype_mk (continuous_subtype_val.div_const 2) _
  have hupper_cont : Continuous upperHalfMap :=
    Continuous.subtype_mk (continuous_const.add (continuous_subtype_val.div_const 2)) _
  let colLo : Set W := {w : W | ∃ h : w ∈ C₀.collar, (C₀.collarHomeo ⟨w, h⟩).2.1 ≤ 1 / 2}
  let colHi : Set W := {w : W | ∃ h : w ∈ C₀.collar, 1 / 2 ≤ (C₀.collarHomeo ⟨w, h⟩).2.1}
  have hcolLo_sub : colLo ⊆ C₀.collar := fun _ ⟨h, _⟩ => h
  have hcolHi_sub : colHi ⊆ C₀.collar := fun _ ⟨h, _⟩ => h
  have hcolLo_cl : IsClosed colLo := by
    let S : Set C₀.collar := {x : C₀.collar | (C₀.collarHomeo x).2.1 ≤ 1 / 2}
    have hS_cl : IsClosed S :=
      isClosed_le (continuous_subtype_val.comp (continuous_snd.comp C₀.collarHomeo.continuous)) continuous_const
    have hEq : colLo = Subtype.val '' S := by
      ext w; constructor
      · rintro ⟨hw, hle⟩; exact ⟨⟨w, hw⟩, hle, rfl⟩
      · rintro ⟨⟨w, hw⟩, hle, rfl⟩; exact ⟨hw, hle⟩
    rw [hEq]
    exact C₀.isClosed_collar.isClosedEmbedding_subtypeVal.isClosedMap S hS_cl
  have hcolHi_cl : IsClosed colHi := by
    let S : Set C₀.collar := {x : C₀.collar | 1 / 2 ≤ (C₀.collarHomeo x).2.1}
    have hS_cl : IsClosed S :=
      isClosed_le continuous_const (continuous_subtype_val.comp (continuous_snd.comp C₀.collarHomeo.continuous))
    have hEq : colHi = Subtype.val '' S := by
      ext w; constructor
      · rintro ⟨hw, hge⟩; exact ⟨⟨w, hw⟩, hge, rfl⟩
      · rintro ⟨⟨w, hw⟩, hge, rfl⟩; exact ⟨hw, hge⟩
    rw [hEq]
    exact C₀.isClosed_collar.isClosedEmbedding_subtypeVal.isClosedMap S hS_cl
  let upNew : Set W := colHi ∪ C₀.upper
  have hupNew_cl : IsClosed upNew := hcolHi_cl.union C₀.isClosed_upper
  have hcov : C₀.lower ∪ colLo ∪ upNew = Set.univ := by
    ext w; simp only [upNew, mem_union, mem_univ, iff_true]
    have h0 : w ∈ C₀.lower ∪ C₀.collar ∪ C₀.upper := by rw [C₀.cover]; exact mem_univ w
    rcases h0 with (hL | hC) | hU
    · exact Or.inl (Or.inl hL)
    · rcases le_total (C₀.collarHomeo ⟨w, hC⟩).2.1 (1 / 2) with hle | hge
      · exact Or.inl (Or.inr ⟨hC, hle⟩)
      · exact Or.inr (Or.inl ⟨hC, hge⟩)
    · exact Or.inr (Or.inr hU)
  have hdisj : Disjoint C₀.lower upNew := by
    refine Set.disjoint_union_right.mpr ⟨?_, C₀.disjoint_lower_upper⟩
    rw [Set.disjoint_left]
    rintro w hwL ⟨hwC, hge⟩
    have h0 : (C₀.collarHomeo ⟨w, hwC⟩).2 = 0 := (C₀.inter_lower_collar ⟨w, hwC⟩).mp hwL
    have h0' : (C₀.collarHomeo ⟨w, hwC⟩).2.1 = 0 := congrArg Subtype.val h0
    linarith
  let eColLo : colLo ≃ₜ M_mid × unitInterval :=
    { toFun := fun x =>
        let p := C₀.collarHomeo ⟨x.1, x.2.1⟩
        (p.1, ⟨2 * p.2.1, by linarith [p.2.2.1], by linarith [x.2.2]⟩)
      invFun := fun q =>
        ⟨(C₀.collarHomeo.symm (q.1, halfMap q.2)).1,
          (C₀.collarHomeo.symm (q.1, halfMap q.2)).2,
          by
            have hEq := C₀.collarHomeo.apply_symm_apply (q.1, halfMap q.2)
            rw [Subtype.eta, hEq]
            change q.2.1 / 2 ≤ 1 / 2
            linarith [q.2.2.2]⟩
      left_inv := fun x => by
        apply Subtype.ext
        have hhalf : halfMap ⟨2 * (C₀.collarHomeo ⟨x.1, x.2.1⟩).2.1,
            by linarith [(C₀.collarHomeo ⟨x.1, x.2.1⟩).2.2.1], by linarith [x.2.2]⟩ =
            (C₀.collarHomeo ⟨x.1, x.2.1⟩).2 := Subtype.ext (by dsimp only [halfMap]; ring)
        change (C₀.collarHomeo.symm ((C₀.collarHomeo ⟨x.1, x.2.1⟩).1, _)).1 = x.1
        rw [hhalf, Prod.mk.eta, C₀.collarHomeo.symm_apply_apply]
      right_inv := fun q => by
        have hEq := C₀.collarHomeo.apply_symm_apply (q.1, halfMap q.2)
        apply Prod.ext
        · change (C₀.collarHomeo (C₀.collarHomeo.symm (q.1, halfMap q.2))).1 = q.1
          rw [hEq]
        · apply Subtype.ext
          change 2 * (C₀.collarHomeo (C₀.collarHomeo.symm (q.1, halfMap q.2))).2.1 = q.2.1
          rw [hEq]; dsimp only [halfMap]; ring
      continuous_toFun := by
        have hinc : Continuous (fun x : colLo => (⟨x.1, x.2.1⟩ : C₀.collar)) :=
          Continuous.subtype_mk continuous_subtype_val _
        have hcomp : Continuous (fun x : colLo => C₀.collarHomeo ⟨x.1, x.2.1⟩) :=
          C₀.collarHomeo.continuous.comp hinc
        refine (continuous_fst.comp hcomp).prodMk ?_
        exact Continuous.subtype_mk (continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp hcomp))) _
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_subtype_val.comp (C₀.collarHomeo.symm.continuous.comp
          (continuous_fst.prodMk (hhalf_cont.comp continuous_snd))) }
  let C_split : CobordismMiddleCollar W M_mid :=
    { lower := C₀.lower
      collar := colLo
      upper := upNew
      isClosed_lower := C₀.isClosed_lower
      isClosed_collar := hcolLo_cl
      isClosed_upper := hupNew_cl
      cover := hcov
      disjoint_lower_upper := hdisj
      collarHomeo := eColLo
      inter_lower_collar := fun x => by
        rw [C₀.inter_lower_collar ⟨x.1, x.2.1⟩]
        constructor
        · intro h0
          apply Subtype.ext
          change 2 * (C₀.collarHomeo ⟨x.1, x.2.1⟩).2.1 = 0
          rw [h0]; norm_num
        · intro h0
          have h0' : 2 * (C₀.collarHomeo ⟨x.1, x.2.1⟩).2.1 = 0 := congrArg Subtype.val h0
          exact Subtype.ext (show (C₀.collarHomeo ⟨x.1, x.2.1⟩).2.1 = 0 by linarith)
      inter_upper_collar := fun x => by
        constructor
        · rintro (⟨_, hge⟩ | hU)
          · apply Subtype.ext
            change 2 * (C₀.collarHomeo ⟨x.1, x.2.1⟩).2.1 = 1
            have heq : (C₀.collarHomeo ⟨x.1, x.2.1⟩).2.1 = 1 / 2 := le_antisymm x.2.2 hge
            linarith
          · have h1 := (C₀.inter_upper_collar ⟨x.1, x.2.1⟩).mp hU
            have h1' : (C₀.collarHomeo ⟨x.1, x.2.1⟩).2.1 = 1 := congrArg Subtype.val h1
            linarith [x.2.2]
        · intro h1
          have h1' : 2 * (C₀.collarHomeo ⟨x.1, x.2.1⟩).2.1 = 1 := congrArg Subtype.val h1
          exact Or.inl ⟨x.2.1, by linarith⟩ }
  -- Build `U_bot : UpperBottomCollar C_split` on `colHi ⊆ upNew`!
  let uColSet : Set C_split.upper := {y : C_split.upper | y.1 ∈ colHi}
  let uCoreSet : Set C_split.upper := {y : C_split.upper | y.1 ∈ C₀.upper}
  have huCol_cl : IsClosed uColSet := hcolHi_cl.preimage continuous_subtype_val
  have huCore_cl : IsClosed uCoreSet := C₀.isClosed_upper.preimage continuous_subtype_val
  have hcov_up : uColSet ∪ uCoreSet = Set.univ := by
    ext y; simp only [uColSet, uCoreSet, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    exact y.2
  let eUCol : uColSet ≃ₜ M_mid × unitInterval :=
    { toFun := fun y =>
        let p := C₀.collarHomeo ⟨y.1.1, y.2.1⟩
        (p.1, ⟨2 * p.2.1 - 1, by linarith [y.2.2], by linarith [p.2.2.2]⟩)
      invFun := fun q =>
        ⟨⟨(C₀.collarHomeo.symm (q.1, upperHalfMap q.2)).1,
          Or.inl ⟨(C₀.collarHomeo.symm (q.1, upperHalfMap q.2)).2, by
            have hEq := C₀.collarHomeo.apply_symm_apply (q.1, upperHalfMap q.2)
            rw [Subtype.eta, hEq]
            change 1 / 2 ≤ 1 / 2 + q.2.1 / 2
            linarith [q.2.2.1]⟩⟩,
          (C₀.collarHomeo.symm (q.1, upperHalfMap q.2)).2,
          by
            have hEq := C₀.collarHomeo.apply_symm_apply (q.1, upperHalfMap q.2)
            rw [Subtype.eta, hEq]
            change 1 / 2 ≤ 1 / 2 + q.2.1 / 2
            linarith [q.2.2.1]⟩
      left_inv := fun y => by
        apply Subtype.ext; apply Subtype.ext
        have hup : upperHalfMap ⟨2 * (C₀.collarHomeo ⟨y.1.1, y.2.1⟩).2.1 - 1,
            by linarith [y.2.2], by linarith [(C₀.collarHomeo ⟨y.1.1, y.2.1⟩).2.2.2]⟩ =
            (C₀.collarHomeo ⟨y.1.1, y.2.1⟩).2 := Subtype.ext (by dsimp only [upperHalfMap]; ring)
        change (C₀.collarHomeo.symm ((C₀.collarHomeo ⟨y.1.1, y.2.1⟩).1, _)).1 = y.1.1
        rw [hup, Prod.mk.eta, C₀.collarHomeo.symm_apply_apply]
      right_inv := fun q => by
        have hEq := C₀.collarHomeo.apply_symm_apply (q.1, upperHalfMap q.2)
        apply Prod.ext
        · change (C₀.collarHomeo (C₀.collarHomeo.symm (q.1, upperHalfMap q.2))).1 = q.1
          rw [hEq]
        · apply Subtype.ext
          change 2 * (C₀.collarHomeo (C₀.collarHomeo.symm (q.1, upperHalfMap q.2))).2.1 - 1 = q.2.1
          rw [hEq]; dsimp only [upperHalfMap]; ring
      continuous_toFun := by
        have hinc : Continuous (fun y : uColSet => (⟨y.1.1, y.2.1⟩ : C₀.collar)) :=
          Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
        have hcomp : Continuous (fun y : uColSet => C₀.collarHomeo ⟨y.1.1, y.2.1⟩) :=
          C₀.collarHomeo.continuous.comp hinc
        refine (continuous_fst.comp hcomp).prodMk ?_
        exact Continuous.subtype_mk
          ((continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp hcomp))).sub continuous_const) _
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact continuous_subtype_val.comp (C₀.collarHomeo.symm.continuous.comp
          (continuous_fst.prodMk (hupper_cont.comp continuous_snd))) }
  let U_bot : UpperBottomCollar C_split :=
    { uCol := uColSet
      uCore := uCoreSet
      isClosed_uCol := huCol_cl
      isClosed_uCore := huCore_cl
      cover_upper := hcov_up
      uColHomeo := eUCol
      inter_collar_uCol := fun x hx => by
        have h1 : (C_split.collarHomeo x).2 = 1 := (C_split.inter_upper_collar x).mp hx
        have h1' : 2 * (C₀.collarHomeo ⟨x.1, x.2.1⟩).2.1 = 1 := congrArg Subtype.val h1
        have hu : (⟨x.1, hx⟩ : C_split.upper) ∈ uColSet := ⟨x.2.1, by linarith⟩
        refine ⟨hu, ?_⟩
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          change 2 * (C₀.collarHomeo ⟨x.1, x.2.1⟩).2.1 - 1 = 0
          linarith
      uCol_zero_mem_collar := fun m => by
        have hhalf1 : halfMap 1 = upperHalfMap 0 := Subtype.ext (by simp [halfMap, upperHalfMap])
        change (C₀.collarHomeo.symm (m, upperHalfMap 0)).1 = (C₀.collarHomeo.symm (m, halfMap 1)).1
        rw [hhalf1]
      inter_uCol_uCore := fun y => by
        change y.1.1 ∈ C₀.upper ↔ _
        rw [C₀.inter_upper_collar ⟨y.1.1, y.2.1⟩]
        constructor
        · intro h1
          apply Subtype.ext
          change 2 * (C₀.collarHomeo ⟨y.1.1, y.2.1⟩).2.1 - 1 = 1
          rw [h1]; norm_num
        · intro h1
          have h1' : 2 * (C₀.collarHomeo ⟨y.1.1, y.2.1⟩).2.1 - 1 = 1 := congrArg Subtype.val h1
          exact Subtype.ext (show (C₀.collarHomeo ⟨y.1.1, y.2.1⟩).2.1 = 1 by linarith)
      collar_disjoint_uCore := fun x hx hU => by
        have h1 : (C₀.collarHomeo ⟨x.1, x.2.1⟩).2 = 1 := (C₀.inter_upper_collar ⟨x.1, x.2.1⟩).mp hU
        have h1' : (C₀.collarHomeo ⟨x.1, x.2.1⟩).2.1 = 1 := congrArg Subtype.val h1
        linarith [x.2.2] }
  exact ⟨C_split, U_bot⟩

/-- **Unconditional Split Middle Collar + `UpperBottomCollar` on `CappedCylinder U` at `M_{5/2}`**:
Directly specializes `splitCobordismMiddleCollar` to
`exists_cobordismMiddleCollar_intermediateLevel_explicit S_wt ⟨2, by omega⟩`, producing
`C : CobordismMiddleCollar (CappedCylinder U) M52` and `U_bot : UpperBottomCollar C` with exact
level-set characterizations (`≤ 19/8`, `[19/8, 5/2]`, `≥ 5/2`, `[5/2, 21/8]`, `≥ 21/8`) and
exact identity `(C.collarHomeo.symm (m, 1)).1 = m.1.1`! -/
theorem exists_split_middleCollar_and_upperBottomCollar_5d
    {P : Type} [MetricSpace P] [LocallyCompactSpace P] [SecondCountableTopology P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S_wt : WallTrappedSelfIndexedStructure hU D eU δ) :
    let M52 := {w : CappedInterior U // S_wt.F_self w.1 = 5 / 2}
    ∃ (C : CobordismMiddleCollar (CappedCylinder U) M52) (U_bot : UpperBottomCollar C),
      C.lower = {w : CappedCylinder U | S_wt.F_self w ≤ 19 / 8} ∧
      C.collar = {w : CappedCylinder U | 19 / 8 ≤ S_wt.F_self w ∧ S_wt.F_self w ≤ 5 / 2} ∧
      C.upper = {w : CappedCylinder U | 5 / 2 ≤ S_wt.F_self w} ∧
      (∀ m : M52, (C.collarHomeo.symm (m, 1)).1 = m.1.1) ∧
      (∀ m : M52, (U_bot.uColHomeo.symm (m, 0)).1.1 = m.1.1) := by
  intro M52
  obtain ⟨C₀, hlo, hcol, hup, hF, hmid, _⟩ :=
    exists_cobordismMiddleCollar_intermediateLevel_explicit S_wt ⟨2, by omega⟩
  let eMid : S_wt.intermediateLevel 2 ≃ₜ M52 :=
    Homeomorph.subtype (Homeomorph.refl _)
      (fun w => by change S_wt.F_self w = (2 : ℝ) + 1 / 2 ↔ S_wt.F_self w = 5 / 2; norm_num)
  let C₁ : CobordismMiddleCollar (CappedCylinder U) M52 := C₀.transportMiddle eMid
  let sp := splitCobordismMiddleCollar C₁
  let C : CobordismMiddleCollar (CappedCylinder U) M52 := sp.1
  let U_bot : UpperBottomCollar C := sp.2
  have hC₁_lo : C₁.lower = {w : CappedCylinder U | S_wt.F_self w ≤ 19 / 8} := by
    change C₀.lower = _; rw [hlo]; ext w; norm_num
  have hC₁_col : C₁.collar = {w : CappedCylinder U | 19 / 8 ≤ S_wt.F_self w ∧ S_wt.F_self w ≤ 21 / 8} := by
    change C₀.collar = _; rw [hcol]; ext w; norm_num
  have hC₁_up : C₁.upper = {w : CappedCylinder U | 21 / 8 ≤ S_wt.F_self w} := by
    change C₀.upper = _; rw [hup]; ext w; norm_num
  have hF₁ : ∀ (m : M52) (t : unitInterval), S_wt.F_self (C₁.collarHomeo.symm (m, t)).1 = 19 / 8 + t.1 / 4 := by
    intro m t
    have h := hF (eMid.symm m) t
    change S_wt.F_self (C₀.collarHomeo.symm (eMid.symm m, t)).1 = 19 / 8 + t.1 / 4
    rw [h]; norm_num
  have hF_col : ∀ (x : C₁.collar), S_wt.F_self x.1 = 19 / 8 + (C₁.collarHomeo x).2.1 / 4 := fun x => by
    have h := hF₁ (C₁.collarHomeo x).1 (C₁.collarHomeo x).2
    rwa [Prod.mk.eta, C₁.collarHomeo.symm_apply_apply] at h
  have hmid₁ : ∀ m : M52, (C₁.collarHomeo.symm (m, ⟨1 / 2, by norm_num, by norm_num⟩)).1 = m.1.1 := fun m => by
    change (C₀.collarHomeo.symm (eMid.symm m, ⟨1 / 2, by norm_num, by norm_num⟩)).1 = m.1.1
    rw [hmid (eMid.symm m)]; rfl
  refine ⟨C, U_bot, hC₁_lo, ?_, ?_, ?_, ?_⟩
  · ext w; constructor
    · rintro ⟨hwC, hle⟩
      have h1 := hF_col ⟨w, hwC⟩
      have h2 : (0 : ℝ) ≤ (C₁.collarHomeo ⟨w, hwC⟩).2.1 := (C₁.collarHomeo ⟨w, hwC⟩).2.2.1
      change 19 / 8 ≤ S_wt.F_self w ∧ S_wt.F_self w ≤ 5 / 2
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      have hwC : w ∈ C₁.collar := by rw [hC₁_col]; exact ⟨h1, by linarith⟩
      refine ⟨hwC, ?_⟩
      have h3 := hF_col ⟨w, hwC⟩
      linarith
  · ext w; constructor
    · rintro (⟨hwC, hge⟩ | hwU)
      · have h3 := hF_col ⟨w, hwC⟩
        change 5 / 2 ≤ S_wt.F_self w; linarith
      · rw [hC₁_up] at hwU; change 5 / 2 ≤ S_wt.F_self w; linarith [show (21 / 8 : ℝ) ≤ S_wt.F_self w from hwU]
    · intro hge
      by_cases hhi : 21 / 8 ≤ S_wt.F_self w
      · exact Or.inr (by rw [hC₁_up]; exact hhi)
      · push Not at hhi
        have hwC : w ∈ C₁.collar := by rw [hC₁_col]; exact ⟨by linarith [show (5 / 2 : ℝ) ≤ S_wt.F_self w from hge], hhi.le⟩
        refine Or.inl ⟨hwC, ?_⟩
        have h3 := hF_col ⟨w, hwC⟩
        linarith [show (5 / 2 : ℝ) ≤ S_wt.F_self w from hge]
  · intro m
    change (C₁.collarHomeo.symm (m, ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩)).1 = m.1.1
    exact hmid₁ m
  · intro m
    rw [U_bot.uCol_zero_mem_collar m]
    change (C₁.collarHomeo.symm (m, ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩)).1 = m.1.1
    exact hmid₁ m

end Part1SplitMiddleCollar

/-! ## Part 2 — Path-Connectedness of Punctured `S²` Avoiding Finite Points & Collared 2-Discs -/

section Part2PuncturedSpherePathConnected

/-- Any two points in `ℝ² \ F` (`F` finite) can be joined by a 2-segment polygonal path avoiding `F`. -/
theorem exists_path_euc2_compl_finite
    {F : Set (Euc 2)} (hF : F.Finite)
    {a b : Euc 2} (ha : a ∉ F) (hb : b ∉ F) :
    ∃ α : C(unitInterval, Euc 2),
      α 0 = a ∧ α 1 = b ∧ ∀ t : unitInterval, α t ∉ F := by
  classical
  -- Find a midpoint `p ∈ Euc 2` not collinear with `(a, q)` or `(b, q)` for any `q ∈ F`!
  -- Choose `v := (1, y)` (`y : ℝ`) with `p := a + v` outside all finitely many bad `y`-values!
  let parab (s : ℝ) : Euc 2 := WithLp.toLp 2 ![s, s ^ 2]
  have hbad_fin : ∀ (c q : Euc 2), c ≠ q →
      {s : ℝ | ∃ r : ℝ, parab s = c + r • (q - c)}.Finite := by
    intro c q hne
    by_cases h0 : q 0 = c 0
    · refine (Set.finite_singleton (c 0)).subset fun s ⟨r, hr⟩ => ?_
      have hx := congrArg (fun v : Euc 2 => v 0) hr
      simp only [parab, Matrix.cons_val_zero, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul, h0, sub_self, mul_zero, add_zero] at hx
      exact hx
    · let A : ℝ := q 0 - c 0
      have hA : A ≠ 0 := sub_ne_zero.mpr h0
      let B : ℝ := -(q 1 - c 1)
      let C : ℝ := (q 1 - c 1) * c 0 - (q 0 - c 0) * c 1
      have hpoly : ∀ s : ℝ, (∃ r : ℝ, parab s = c + r • (q - c)) → A * s ^ 2 + B * s + C = 0 := by
        rintro s ⟨r, hr⟩
        have hx := congrArg (fun v : Euc 2 => v 0) hr
        have hy := congrArg (fun v : Euc 2 => v 1) hr
        simp only [parab, Matrix.cons_val_zero, Matrix.cons_val_one,
          PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hx hy
        dsimp only [A, B, C]
        rw [hy, hx]; ring
      let P : Polynomial ℝ := Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C
      have hP_ne : P ≠ 0 := by
        intro hP0
        have hc2 := congrArg (fun p : Polynomial ℝ => p.coeff 2) hP0
        simp [P] at hc2
        exact hA hc2
      refine P.roots.toFinset.finite_toSet.subset fun s hs => ?_
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simpa [P] using hpoly s hs
  let S_bad : Set ℝ :=
    (⋃ q ∈ F, {s : ℝ | ∃ r : ℝ, parab s = a + r • (q - a)}) ∪
    (⋃ q ∈ F, {s : ℝ | ∃ r : ℝ, parab s = b + r • (q - b)}) ∪
    (parab ⁻¹' F)
  have hSbad_fin : S_bad.Finite := by
    refine ((hF.biUnion fun q hq => hbad_fin a q (fun h => ha (h ▸ hq))).union
      (hF.biUnion fun q hq => hbad_fin b q (fun h => hb (h ▸ hq)))).union ?_
    exact hF.preimage fun s₁ _ s₂ _ h => by
      have h0 := congrArg (fun v : Euc 2 => v 0) h
      simpa [parab] using h0
  obtain ⟨s₀, hs₀⟩ := (Set.infinite_univ.sdiff hSbad_fin).nonempty
  have hs₀_not : s₀ ∉ S_bad := hs₀.2
  let p : Euc 2 := parab s₀
  have hseg1 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • a + t • p ∉ F := by
    intro t ht0 ht1 hmem
    by_cases ht_zero : t = 0
    · rw [ht_zero, sub_zero, one_smul, zero_smul, add_zero] at hmem; exact ha hmem
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
      apply hs₀_not; left; left
      refine mem_iUnion₂.mpr ⟨(1 - t) • a + t • p, hmem, t⁻¹, ?_⟩
      have hsub : (1 - t) • a + t • p - a = t • (p - a) := by module
      rw [hsub, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul, add_sub_cancel]
  have hseg2 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • p + t • b ∉ F := by
    intro t ht0 ht1 hmem
    by_cases ht_one : t = 1
    · rw [ht_one, sub_self, zero_smul, one_smul, zero_add] at hmem; exact hb hmem
    · have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 ht_one)
      apply hs₀_not; left; right
      refine mem_iUnion₂.mpr ⟨(1 - t) • p + t • b, hmem, (1 - t)⁻¹, ?_⟩
      have hsub : (1 - t) • p + t • b - b = (1 - t) • (p - b) := by module
      rw [hsub, smul_smul, inv_mul_cancel₀ h1t_pos.ne', one_smul, add_sub_cancel]
  let αfun : unitInterval → Euc 2 := fun t =>
    if t.1 ≤ 1 / 2 then (1 - 2 * t.1) • a + (2 * t.1) • p
    else (2 - 2 * t.1) • p + (2 * t.1 - 1) • b
  have hα_cont : Continuous αfun := by
    let S₁ : Set unitInterval := {t | t.1 ≤ 1 / 2}
    let S₂ : Set unitInterval := {t | 1 / 2 ≤ t.1}
    have hcov : S₁ ∪ S₂ = Set.univ := by
      ext t; simp only [S₁, S₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_le continuous_subtype_val continuous_const)
      (isClosed_le continuous_const continuous_subtype_val)
    · have h1_cont : Continuous (fun t : unitInterval => (1 - 2 * t.1) • a + (2 * t.1) • p) :=
        ((continuous_const.sub (continuous_const.mul continuous_subtype_val)).smul continuous_const).add
          ((continuous_const.mul continuous_subtype_val).smul continuous_const)
      exact h1_cont.continuousOn.congr fun t ht => by
        have h1 : t.1 ≤ 1 / 2 := ht; dsimp only [αfun]; rw [ite_eq_left h1]
    · have h2_cont : Continuous (fun t : unitInterval => (2 - 2 * t.1) • p + (2 * t.1 - 1) • b) :=
        ((continuous_const.sub (continuous_const.mul continuous_subtype_val)).smul continuous_const).add
          (((continuous_const.mul continuous_subtype_val).sub continuous_const).smul continuous_const)
      exact h2_cont.continuousOn.congr fun t ht => by
        dsimp only [αfun]
        by_cases h1 : t.1 ≤ 1 / 2
        · have heq : t.1 = 1 / 2 := le_antisymm h1 ht
          rw [ite_eq_left h1, heq]; norm_num
        · rw [ite_eq_right h1]
  refine ⟨⟨αfun, hα_cont⟩, ?_, ?_, ?_⟩
  · change αfun 0 = a
    have h0 : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    dsimp only [αfun]; rw [ite_eq_left h0]
    change (1 - 2 * (0 : ℝ)) • a + (2 * (0 : ℝ)) • p = a
    norm_num
  · change αfun 1 = b
    have h1 : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    dsimp only [αfun]; rw [ite_eq_right h1]
    change (2 - 2 * (1 : ℝ)) • p + (2 * (1 : ℝ) - 1) • b = b
    norm_num
  · intro t
    change αfun t ∉ F
    dsimp only [αfun]
    by_cases h1 : t.1 ≤ 1 / 2
    · rw [ite_eq_left h1]
      exact hseg1 (2 * t.1) (by linarith [t.2.1]) (by linarith)
    · rw [ite_eq_right h1]
      have hEq : (2 - 2 * t.1) • p + (2 * t.1 - 1) • b = (1 - (2 * t.1 - 1)) • p + (2 * t.1 - 1) • b := by
        congr 1; ring_nf
      rw [hEq]
      exact hseg2 (2 * t.1 - 1) (by linarith) (by linarith [t.2.2])

/-- Any two points in `SphereS2 \ F` (`F` finite) can be joined by a continuous path avoiding `F`. -/
theorem exists_path_sphereS2_compl_finite
    {F : Set SphereS2} (hF : F.Finite)
    {a b : SphereS2} (ha : a ∉ F) (hb : b ∉ F) :
    ∃ α : C(unitInterval, SphereS2),
      α 0 = a ∧ α 1 = b ∧ ∀ t : unitInterval, α t ∉ F := by
  classical
  -- Pick a puncture pole `p_∞ : SphereS2` outside `F ∪ {a, b}`, reflect `p_∞` to `southPole = -northPoleS2`,
  -- and pull back `exists_path_euc2_compl_finite` along `sphereS2HemispherePlus`!
  have hS2_inf : (Set.univ : Set SphereS2).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun u : Euc 2 =>
      (⟨sphereS2HemispherePlus u, sphereS2HemispherePlus_mem_sphere u⟩ : SphereS2)) ?_ (fun _ => mem_univ _)
    intro u₁ u₂ hEq
    have h1 := sphereLocalHemisphereSub_injective northPoleS2
    have hnp : (0 : ℝ) ≤ northPoleS2.1 2 := by simp [northPoleS2]
    exact h1 (Subtype.ext (by
      simpa [sphereLocalHemisphereSub, sphereLocalHemisphere, hnp] using congrArg Subtype.val hEq))
  obtain ⟨p_inf, _, hp_not⟩ := (hS2_inf.sdiff ((hF.insert a).insert b)).nonempty
  have hp_notF : p_inf ∉ F := fun h => hp_not (Or.inr (Or.inr h))
  have hp_ne_a : p_inf ≠ a := fun h => hp_not (Or.inr (Or.inl h))
  have hp_ne_b : p_inf ≠ b := fun h => hp_not (Or.inl h)
  let negP : SphereS2 := ⟨-p_inf.1, by rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp p_inf.2⟩
  let reflS2 : SphereS2 → SphereS2 := fun w => ⟨sphereReflectTo negP w.1, sphereReflectTo_mem_sphere negP w.2⟩
  have hrefl_cont : Continuous reflS2 :=
    ((continuous_sphereReflectTo negP).comp continuous_subtype_val).subtype_mk _
  have hrefl_invol : ∀ w : SphereS2, reflS2 (reflS2 w) = w := fun w => by
    apply Subtype.ext
    change sphereReflectTo negP (sphereReflectTo negP w.1) = w.1
    unfold sphereReflectTo
    split_ifs with h
    · rfl
    · dsimp only
      set d : Euc 3 := negP.1 - Core.northPoleS2.1
      have hd_ne : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
      have hinn : inner ℝ (w.1 - (2 * inner ℝ w.1 d / ‖d‖ ^ 2) • d) d = -inner ℝ w.1 d := by
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          div_mul_cancel₀ _ hd_ne]
        ring
      rw [hinn]; simp [neg_div, neg_smul]
  have hrefl_pInf : reflS2 p_inf = ⟨-Core.northPoleS2.1, by
      rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp Core.northPoleS2.2⟩ := by
    apply Subtype.ext
    change sphereReflectTo negP p_inf.1 = -Core.northPoleS2.1
    have hp_eq : p_inf.1 = -negP.1 := by simp [negP]
    rw [hp_eq]
    have hlin : sphereReflectTo negP (-negP.1) = -sphereReflectTo negP negP.1 := by
      unfold sphereReflectTo; split_ifs with h
      · rfl
      · dsimp only; rw [inner_neg_left]; simp [neg_div, neg_smul]; abel
    have hrefl_negP : sphereReflectTo negP negP.1 = Core.northPoleS2.1 := by
      have hnp := sphereReflectTo_northPole negP
      have hinv : sphereReflectTo negP (sphereReflectTo negP Core.northPoleS2.1) = Core.northPoleS2.1 :=
        congrArg Subtype.val (hrefl_invol Core.northPoleS2)
      rwa [hnp] at hinv
    rw [hlin, hrefl_negP]
  let stereoInv (w : SphereS2) : Euc 2 :=
    WithLp.toLp 2 ![w.1 0 / (1 + w.1 2), w.1 1 / (1 + w.1 2)]
  have hst_left : ∀ w : SphereS2, w.1 2 ≠ -1 →
      sphereS2HemispherePlus (stereoInv w) = w.1 := fun w hw => by
    have hynorm : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    have hysq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
      have h := congrArg (fun t : ℝ => t ^ 2) hynorm
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hden : 1 + w.1 2 ≠ 0 := fun h0 => hw (by linarith)
    have hu_sq : (stereoInv w) 0 ^ 2 + (stereoInv w) 1 ^ 2 = (1 - w.1 2) / (1 + w.1 2) := by
      dsimp only [stereoInv]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hden]; nlinarith [hysq]
    have hst : stereoDenom (stereoInv w) = 2 / (1 + w.1 2) := by
      unfold stereoDenom; rw [add_assoc, hu_sq]; field_simp [hden]; ring
    ext i; fin_cases i
    · change 2 * (stereoInv w) 0 / stereoDenom (stereoInv w) = w.1 0
      rw [hst]; dsimp only [stereoInv]; simp only [Matrix.cons_val_zero]; field_simp [hden]
    · change 2 * (stereoInv w) 1 / stereoDenom (stereoInv w) = w.1 1
      rw [hst]; dsimp only [stereoInv]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hden]
    · change (1 - (stereoInv w) 0 ^ 2 - (stereoInv w) 1 ^ 2) / stereoDenom (stereoInv w) = w.1 2
      have hnum : 1 - (stereoInv w) 0 ^ 2 - (stereoInv w) 1 ^ 2 = 2 * w.1 2 / (1 + w.1 2) := by
        have : 1 - (stereoInv w) 0 ^ 2 - (stereoInv w) 1 ^ 2 = 1 - ((stereoInv w) 0 ^ 2 + (stereoInv w) 1 ^ 2) := by ring
        rw [this, hu_sq]; field_simp [hden]; ring
      rw [hnum, hst]; field_simp [hden]
  have hnot_south : ∀ w : SphereS2, w ≠ p_inf → (reflS2 w).1 2 ≠ -1 := by
    intro w hne h2
    have hsq : (reflS2 w).1 0 ^ 2 + (reflS2 w).1 1 ^ 2 + (reflS2 w).1 2 ^ 2 = 1 := by
      have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp (reflS2 w).2)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    have h0 : (reflS2 w).1 0 = 0 := by nlinarith [sq_nonneg ((reflS2 w).1 0), sq_nonneg ((reflS2 w).1 1)]
    have h1 : (reflS2 w).1 1 = 0 := by nlinarith [sq_nonneg ((reflS2 w).1 0), sq_nonneg ((reflS2 w).1 1)]
    have hEq : reflS2 w = reflS2 p_inf := by
      rw [hrefl_pInf]; apply Subtype.ext; ext i; fin_cases i <;> simp [Core.northPoleS2, h0, h1, h2]
    have := congrArg reflS2 hEq
    rw [hrefl_invol w, hrefl_invol p_inf] at this
    exact hne this
  let F_euc : Set (Euc 2) := stereoInv '' (reflS2 '' F)
  have hFeuc_fin : F_euc.Finite := (hF.image reflS2).image stereoInv
  have ha_not : stereoInv (reflS2 a) ∉ F_euc := by
    rintro ⟨_, ⟨q, hqF, rfl⟩, hst_eq⟩
    have hq_ne : q ≠ p_inf := fun h => hp_notF (h ▸ hqF)
    have hEq1 : (reflS2 q).1 = (reflS2 a).1 := by
      rw [← hst_left (reflS2 q) (hnot_south q hq_ne), hst_eq, hst_left (reflS2 a) (hnot_south a hp_ne_a.symm)]
    have hqa : q = a := by
      have := congrArg reflS2 (Subtype.ext hEq1)
      simpa [hrefl_invol] using this
    exact ha (hqa ▸ hqF)
  have hb_not : stereoInv (reflS2 b) ∉ F_euc := by
    rintro ⟨_, ⟨q, hqF, rfl⟩, hst_eq⟩
    have hq_ne : q ≠ p_inf := fun h => hp_notF (h ▸ hqF)
    have hEq1 : (reflS2 q).1 = (reflS2 b).1 := by
      rw [← hst_left (reflS2 q) (hnot_south q hq_ne), hst_eq, hst_left (reflS2 b) (hnot_south b hp_ne_b.symm)]
    have hqb : q = b := by
      have := congrArg reflS2 (Subtype.ext hEq1)
      simpa [hrefl_invol] using this
    exact hb (hqb ▸ hqF)
  obtain ⟨α_euc, hα0, hα1, hα_avoid⟩ := exists_path_euc2_compl_finite hFeuc_fin ha_not hb_not
  let mapS2 : Euc 2 → SphereS2 := fun u => reflS2 ⟨sphereS2HemispherePlus u, sphereS2HemispherePlus_mem_sphere u⟩
  have hmap_cont : Continuous mapS2 :=
    hrefl_cont.comp (contDiff_sphereS2HemispherePlus.continuous.subtype_mk _)
  refine ⟨⟨fun t => mapS2 (α_euc t), hmap_cont.comp α_euc.continuous⟩, ?_, ?_, ?_⟩
  · change reflS2 ⟨sphereS2HemispherePlus (α_euc 0), sphereS2HemispherePlus_mem_sphere (α_euc 0)⟩ = a
    rw [hα0]
    have h1 : (⟨sphereS2HemispherePlus (stereoInv (reflS2 a)),
        sphereS2HemispherePlus_mem_sphere (stereoInv (reflS2 a))⟩ : SphereS2) = reflS2 a :=
      Subtype.ext (hst_left (reflS2 a) (hnot_south a hp_ne_a.symm))
    rw [h1, hrefl_invol a]
  · change reflS2 ⟨sphereS2HemispherePlus (α_euc 1), sphereS2HemispherePlus_mem_sphere (α_euc 1)⟩ = b
    rw [hα1]
    have h1 : (⟨sphereS2HemispherePlus (stereoInv (reflS2 b)),
        sphereS2HemispherePlus_mem_sphere (stereoInv (reflS2 b))⟩ : SphereS2) = reflS2 b :=
      Subtype.ext (hst_left (reflS2 b) (hnot_south b hp_ne_b.symm))
    rw [h1, hrefl_invol b]
  · intro t hmem
    have hne_p : mapS2 (α_euc t) ≠ p_inf := fun h => hp_notF (h ▸ hmem)
    have hrefl_eq : reflS2 (mapS2 (α_euc t)) =
        ⟨sphereS2HemispherePlus (α_euc t), sphereS2HemispherePlus_mem_sphere (α_euc t)⟩ :=
      hrefl_invol _
    have hst_inv : stereoInv (reflS2 (mapS2 (α_euc t))) = α_euc t := by
      have h2 := sphereLocalHemisphereSub_injective northPoleS2
      have hnp : (0 : ℝ) ≤ northPoleS2.1 2 := by simp [northPoleS2]
      apply h2; apply Subtype.ext
      simp only [sphereLocalHemisphereSub, sphereLocalHemisphere, hnp, ite_true]
      rw [hst_left _ (hnot_south _ hne_p), hrefl_eq]
    exact hα_avoid t (hst_inv ▸ ⟨reflS2 (mapS2 (α_euc t)), ⟨mapS2 (α_euc t), hmem, rfl⟩, rfl⟩)

/-- **Path-Connectedness of `S²` Minus Finitely Many Points and Pairwise Disjoint Collared 2-Discs
(`exists_path_sphereS2_compl_fin_collared_discs_and_pts`)**:
For ANY finite set `F ⊆ SphereS2` and ANY finite family of pairwise disjoint open-collared closed
2-discs `ψ : Fin m → Metric.ball (0 : Euc 2) 2 → SphereS2` (`IsOpenEmbedding`, cores
`D j := ψ j '' {u | ‖u.1‖ ≤ 1}`), EVERY pair of points `a, b ∈ SphereS2 \ (F ∪ ⋃ j, D j)` can be
joined by a continuous path in `SphereS2 \ (F ∪ ⋃ j, D j)`!
Directly discharges `SphereCollarDualSystem.path_to_dual` for belt/attaching 2-spheres! -/
theorem exists_path_sphereS2_compl_fin_collared_discs_and_pts
    {F : Set SphereS2} (hF : F.Finite)
    {m : ℕ} (ψ : Fin m → Metric.ball (0 : Euc 2) 2 → SphereS2)
    (hψ_open : ∀ j : Fin m, Topology.IsOpenEmbedding (ψ j))
    (hD_pw : Pairwise (fun j₁ j₂ : Fin m =>
      Disjoint (ψ j₁ '' {u : Metric.ball (0 : Euc 2) 2 | ‖u.1‖ ≤ 1})
               (ψ j₂ '' {u : Metric.ball (0 : Euc 2) 2 | ‖u.1‖ ≤ 1})))
    {a b : SphereS2}
    (ha : a ∉ F ∪ ⋃ j : Fin m, ψ j '' {u : Metric.ball (0 : Euc 2) 2 | ‖u.1‖ ≤ 1})
    (hb : b ∉ F ∪ ⋃ j : Fin m, ψ j '' {u : Metric.ball (0 : Euc 2) 2 | ‖u.1‖ ≤ 1}) :
    ∃ α : C(unitInterval, SphereS2),
      α 0 = a ∧ α 1 = b ∧
      ∀ t : unitInterval, α t ∉ F ∪ ⋃ j : Fin m, ψ j '' {u : Metric.ball (0 : Euc 2) 2 | ‖u.1‖ ≤ 1} := by
  classical
  let D : Fin m → Set SphereS2 := fun j => ψ j '' {u : Metric.ball (0 : Euc 2) 2 | ‖u.1‖ ≤ 1}
  have hD_cpt : ∀ j : Fin m, IsCompact (D j) := fun j => by
    let inc : ClosedD2 → Metric.ball (0 : Euc 2) 2 := fun u =>
      ⟨u.1, by rw [Metric.mem_ball, dist_zero_right]; linarith [mem_closedBall_zero_iff.mp u.2]⟩
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    have hEq : D j = Set.range (ψ j ∘ inc) := by
      ext s; constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u.1, mem_closedBall_zero_iff.mpr hu⟩, rfl⟩
      · rintro ⟨u, rfl⟩; exact ⟨inc u, mem_closedBall_zero_iff.mp u.2, rfl⟩
    rw [hEq]
    exact isCompact_range ((hψ_open j).continuous.comp (Continuous.subtype_mk continuous_subtype_val _))
  -- Induct on `n ≤ m`: build path avoiding `F ∪ ⋃ j < n, D j`!
  have hind : ∀ n : ℕ, n ≤ m →
      ∃ α : C(unitInterval, SphereS2),
        α 0 = a ∧ α 1 = b ∧
        ∀ t : unitInterval, α t ∉ F ∪ ⋃ j : Fin m, if j.1 < n then D j else ∅ := by
    intro n
    induction n with
    | zero =>
      intro _
      obtain ⟨α, h0, h1, hav⟩ := exists_path_sphereS2_compl_finite hF (fun h => ha (Or.inl h)) (fun h => hb (Or.inl h))
      refine ⟨α, h0, h1, fun t hmem => ?_⟩
      rcases hmem with hFt | hUt
      · exact hav t hFt
      · rcases mem_iUnion.mp hUt with ⟨j, hj⟩
        rw [ite_eq_right (Nat.not_lt_zero j.1)] at hj; exact hj
    | succ n ih =>
      intro hn
      obtain ⟨α, hα0, hα1, hα_avoid⟩ := ih (Nat.le_of_succ_le hn)
      let jn : Fin m := ⟨n, hn⟩
      let E_prev : Set SphereS2 := F ∪ ⋃ j : Fin m, if j.1 < n then D j else ∅
      have hEprev_cl : IsClosed E_prev :=
        hF.isClosed.union (isClosed_iUnion_of_finite fun j => by
          split_ifs
          · exact (hD_cpt j).isClosed
          · exact isClosed_empty)
      let E_avoid : Set SphereS2 := E_prev ∪ ({a, b} : Set SphereS2)
      -- Wait: `D jn` is disjoint from `{a, b}` and from `⋃ j < n, D j`, and may intersect `F` ONLY outside `D jn`?
      -- Wait: if `F ∩ D jn` is nonempty, `F` is ALREADY inside `D jn` — we only need the detour circle
      -- `ψ jn '' {‖u‖ = r}` to avoid `F` AND `⋃ j < n, D j` AND `{a, b}`!
      -- Since `F` is FINITE, `{‖u.1‖ | ψ jn u ∈ F}` is FINITE, so there is `r ∈ (1, 2)` avoiding BOTH `E_prev \ D jn`
      -- AND every `‖u.1‖` for `u` with `ψ jn u ∈ F`!
      have hDjn_disj_prev : Disjoint (D jn) (({a, b} : Set SphereS2) ∪ ⋃ j : Fin m, if j.1 < n then D j else ∅) := by
        refine Set.disjoint_union_right.mpr ⟨?_, ?_⟩
        · rw [Set.disjoint_left]; rintro s hs (rfl | rfl)
          · exact ha (Or.inr (mem_iUnion.mpr ⟨jn, hs⟩))
          · exact hb (Or.inr (mem_iUnion.mpr ⟨jn, hs⟩))
        · rw [Set.disjoint_left]; intro s hs hU
          rcases mem_iUnion.mp hU with ⟨j, hj⟩
          by_cases hlt : j.1 < n
          · rw [ite_eq_left hlt] at hj
            have hne : jn ≠ j := fun h => by have := congrArg Fin.val h; change n = j.1 at this; omega
            exact Set.disjoint_left.mp (hD_pw hne) hs hj
          · rw [ite_eq_right hlt] at hj; exact hj
      let K_oth : Set SphereS2 := ({a, b} : Set SphereS2) ∪ ⋃ j : Fin m, if j.1 < n then D j else ∅
      have hKoth_cl : IsClosed K_oth :=
        (isClosed_singleton.union isClosed_singleton).union
          (isClosed_iUnion_of_finite fun j => by split_ifs; exact (hD_cpt j).isClosed; exact isClosed_empty)
      -- Preimage of `K_othᶜ` under `ψ jn` is open and contains `{u | ‖u.1‖ ≤ 1}`, hence contains `{u | ‖u.1‖ ≤ r_max}`
      -- for some `r_max ∈ (1, 2)`!
      let inc1 : ClosedD2 → Metric.ball (0 : Euc 2) 2 := fun u =>
        ⟨u.1, by rw [Metric.mem_ball, dist_zero_right]; linarith [mem_closedBall_zero_iff.mp u.2]⟩
      have hKoth_pre_open : IsOpen ((ψ jn) ⁻¹' K_othᶜ) := hKoth_cl.isOpen_compl.preimage (hψ_open jn).continuous
      have hKoth_inc : ∀ u : ClosedD2, inc1 u ∈ (ψ jn) ⁻¹' K_othᶜ := fun u hmem =>
        Set.disjoint_left.mp hDjn_disj_prev ⟨inc1 u, mem_closedBall_zero_iff.mp u.2, rfl⟩ hmem
      have hr_max_ex : ∃ r_max : ℝ, 1 < r_max ∧ r_max < 2 ∧
          ∀ u : Metric.ball (0 : Euc 2) 2, ‖u.1‖ ≤ r_max → ψ jn u ∉ K_oth := by
        let O_euc : Set (Euc 2) := Subtype.val '' ((ψ jn) ⁻¹' K_othᶜ)
        have hOeuc_open : IsOpen O_euc := Metric.isOpen_ball.isOpenMap_subtype_val _ hKoth_pre_open
        have hCB_sub : Metric.closedBall (0 : Euc 2) 1 ⊆ O_euc := fun x hx =>
          ⟨inc1 ⟨x, hx⟩, hKoth_inc ⟨x, hx⟩, rfl⟩
        obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall (0 : Euc 2) 1)
          (fun _ : Unit => hOeuc_open) (fun x hx => mem_iUnion.mpr ⟨(), hCB_sub hx⟩)
        let r_max : ℝ := min (3 / 2) (1 + δ₀ / 2)
        have hrm_gt1 : 1 < r_max := lt_min (by norm_num) (by linarith)
        have hrm_lt2 : r_max < 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        refine ⟨r_max, hrm_gt1, hrm_lt2, fun u hu => ?_⟩
        by_cases hu1 : ‖u.1‖ ≤ 1
        · exact hKoth_inc ⟨u.1, mem_closedBall_zero_iff.mpr hu1⟩
        · push Not at hu1
          let z : Euc 2 := ‖u.1‖⁻¹ • u.1
          have hz1 : z ∈ Metric.closedBall (0 : Euc 2) 1 := by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
              abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]
          obtain ⟨_, hball⟩ := hδ₀ z hz1
          have hu_in_O : u.1 ∈ O_euc := by
            apply hball; rw [Metric.mem_ball, dist_eq_norm]
            have hsub : u.1 - z = (1 - ‖u.1‖⁻¹) • u.1 := by dsimp only [z]; module
            rw [hsub, norm_smul, Real.norm_eq_abs]
            have hinv_le : ‖u.1‖⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr hu1.le
            rw [abs_of_nonneg (sub_nonneg.mpr hinv_le), sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
            have hrm_le : r_max ≤ 1 + δ₀ / 2 := min_le_right _ _
            linarith
          rcases hu_in_O with ⟨u', hu', hEq⟩
          have hu_eq : u = u' := Subtype.ext hEq.symm
          rw [hu_eq]; exact hu'
      obtain ⟨r_max, hrm_gt1, hrm_lt2, hrm_avoid⟩ := hr_max_ex
      -- Pick `r₀ ∈ (1, r_max)` avoiding the finite set of radii `{‖u.1‖ | ψ jn u ∈ F}`!
      let R_bad : Set ℝ := (fun u : Metric.ball (0 : Euc 2) 2 => ‖u.1‖) '' ((ψ jn) ⁻¹' F)
      have hRbad_fin : R_bad.Finite := (hF.preimage (hψ_open jn).injective.injOn).image _
      obtain ⟨r₀, ⟨hr0_gt1, hr0_lt⟩, hr0_notF⟩ := ((Set.Ioo_infinite hrm_gt1).sdiff hRbad_fin).nonempty
      have hr0_lt2 : r₀ < 2 := hr0_lt.trans hrm_lt2
      -- Define closed core `K_r0 := ψ jn '' {‖u‖ ≤ r₀}`!
      let K_r0 : Set SphereS2 := ψ jn '' {u : Metric.ball (0 : Euc 2) 2 | ‖u.1‖ ≤ r₀}
      have hKr0_cpt : IsCompact K_r0 := by
        let CB_r0 : Set (Euc 2) := Metric.closedBall (0 : Euc 2) r₀
        have : CompactSpace CB_r0 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) r₀)
        let incR : CB_r0 → Metric.ball (0 : Euc 2) 2 := fun u =>
          ⟨u.1, by rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp u.2) hr0_lt2⟩
        have hEq : K_r0 = Set.range (ψ jn ∘ incR) := by
          ext s; constructor
          · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u.1, mem_closedBall_zero_iff.mpr hu⟩, rfl⟩
          · rintro ⟨u, rfl⟩; exact ⟨incR u, mem_closedBall_zero_iff.mp u.2, rfl⟩
        rw [hEq]
        exact isCompact_range ((hψ_open jn).continuous.comp (Continuous.subtype_mk continuous_subtype_val _))
      -- Case 1: `α` misses `K_r0` (hence misses `D jn ⊆ K_r0`) → keep `α` unchanged!
      let T_hit : Set ℝ := {t : ℝ | ∃ ht : t ∈ unitInterval, α ⟨t, ht⟩ ∈ K_r0}
      by_cases hT_emp : T_hit = ∅
      · refine ⟨α, hα0, hα1, fun t hmem => ?_⟩
        rcases hmem with hFt | hUt
        · exact hα_avoid t (Or.inl hFt)
        · rcases mem_iUnion.mp hUt with ⟨j, hj⟩
          by_cases hlt : j.1 < n + 1
          · rw [ite_eq_left hlt] at hj
            by_cases hlt' : j.1 < n
            · exact hα_avoid t (Or.inr (mem_iUnion.mpr ⟨j, by rw [ite_eq_left hlt']; exact hj⟩))
            · have hjeq : j = jn := Fin.ext (by change j.1 = n; omega)
              rw [hjeq] at hj
              have hhit : t.1 ∈ T_hit := ⟨t.2, by
                rcases hj with ⟨u, hu, hEq⟩
                exact ⟨u, hu.trans hr0_gt1.le, hEq⟩⟩
              rw [hT_emp] at hhit; exact hhit
          · rw [ite_eq_right hlt] at hj; exact hj
      -- Case 2: `T_hit` is nonempty and compact, disjoint from `{0, 1}`!
      have hThit_ne : T_hit.Nonempty := Set.nonempty_iff_ne_empty.mpr hT_emp
      have hThit_sub : T_hit ⊆ Set.Icc (0 : ℝ) 1 := fun _ ⟨ht, _⟩ => ht
      have hThit_cl : IsClosed T_hit := by
        have hEq : T_hit = Subtype.val '' (α ⁻¹' K_r0) := by
          ext t; constructor
          · rintro ⟨ht, hαt⟩; exact ⟨⟨t, ht⟩, hαt, rfl⟩
          · rintro ⟨⟨t, ht⟩, hαt, rfl⟩; exact ⟨ht, hαt⟩
        rw [hEq]
        exact (isCompact_univ.of_isClosed_subset (hKr0_cpt.isClosed.preimage α.continuous)
          (fun _ _ => mem_univ _)).image continuous_subtype_val |>.isClosed
      let t₁ : ℝ := sInf T_hit
      let t₂ : ℝ := sSup T_hit
      have ht1_mem : t₁ ∈ T_hit := hThit_cl.csInf_mem hThit_ne ⟨0, fun _ h => (hThit_sub h).1⟩
      have ht2_mem : t₂ ∈ T_hit := hThit_cl.csSup_mem hThit_ne ⟨1, fun _ h => (hThit_sub h).2⟩
      have ht1_le_t2 : t₁ ≤ t₂ := le_csSup ⟨1, fun _ h => (hThit_sub h).2⟩ ht1_mem
      have ht1_01 : t₁ ∈ unitInterval := hThit_sub ht1_mem
      have ht2_01 : t₂ ∈ unitInterval := hThit_sub ht2_mem
      have ht1_pos : 0 < t₁ := by
        refine lt_of_le_of_ne ht1_01.1 (fun h0 => ?_)
        rcases ht1_mem with ⟨ht, hαt⟩
        have hEq0 : (⟨t₁, ht⟩ : unitInterval) = 0 := Subtype.ext h0.symm
        rw [hEq0, hα0] at hαt
        rcases hαt with ⟨u, hu, hEq⟩
        exact hrm_avoid u (hu.trans hr0_lt.le) (hEq.symm ▸ Or.inl (Or.inl rfl))
      have ht2_lt1 : t₂ < 1 := by
        refine lt_of_le_of_ne ht2_01.2 (fun h1 => ?_)
        rcases ht2_mem with ⟨ht, hαt⟩
        have hEq1 : (⟨t₂, ht⟩ : unitInterval) = 1 := Subtype.ext h1
        rw [hEq1, hα1] at hαt
        rcases hαt with ⟨u, hu, hEq⟩
        exact hrm_avoid u (hu.trans hr0_lt.le) (hEq.symm ▸ Or.inl (Or.inr rfl))
      -- Both `α ⟨t₁, ht1_01⟩` and `α ⟨t₂, ht2_01⟩` lie ON THE CIRCLE `ψ jn '' {‖u‖ = r₀}`!
      have hon_circle : ∀ (t : unitInterval), α t ∈ K_r0 →
          (∀ s : unitInterval, s.1 < t.1 → α s ∉ K_r0) ∨ (∀ s : unitInterval, t.1 < s.1 → α s ∉ K_r0) →
          ∃ u : Metric.ball (0 : Euc 2) 2, ‖u.1‖ = r₀ ∧ ψ jn u = α t := by
        intro t ⟨u, hu_le, hu_eq⟩ hside
        refine ⟨u, le_antisymm hu_le ?_, hu_eq⟩
        by_contra hlt; push Not at hlt
        let U_in : Set SphereS2 := ψ jn '' {v : Metric.ball (0 : Euc 2) 2 | ‖v.1‖ < r₀}
        have hUin_open : IsOpen U_in :=
          (hψ_open jn).isOpenMap _ (isOpen_lt continuous_subtype_val.norm continuous_const)
        have hαt_in : α t ∈ U_in := ⟨u, hlt, hu_eq⟩
        obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.isOpen_iff.mp (hUin_open.preimage α.continuous) t hαt_in
        rcases hside with hleft | hright
        · have ht_pos' : 0 < t.1 := by
            by_contra h0; push Not at h0
            have hEq0 : t = 0 := Subtype.ext (le_antisymm h0 t.2.1)
            rw [hEq0, hα0] at hu_eq
            exact hrm_avoid u (hu_le.trans hr0_lt.le) (hu_eq.symm ▸ Or.inl (Or.inl rfl))
          let s_val : ℝ := t.1 - min (t.1 / 2) (δ₁ / 2)
          have hs_01 : s_val ∈ unitInterval :=
            ⟨by linarith [min_le_left (t.1 / 2) (δ₁ / 2)],
             by linarith [t.2.2, lt_min (half_pos ht_pos') (half_pos hδ₁_pos)]⟩
          have hs_lt : s_val < t.1 := by linarith [lt_min (half_pos ht_pos') (half_pos hδ₁_pos)]
          have hs_ball : (⟨s_val, hs_01⟩ : unitInterval) ∈ Metric.ball t δ₁ := by
            rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt), neg_sub]
            have : t.1 - s_val = min (t.1 / 2) (δ₁ / 2) := by dsimp only [s_val]; ring
            rw [this]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
          rcases hδ₁ hs_ball with ⟨v, hv_lt, hv_eq⟩
          have hv_le : ‖v.1‖ ≤ r₀ := le_of_lt hv_lt
          exact hleft ⟨s_val, hs_01⟩ hs_lt ⟨v, hv_le, hv_eq⟩
        · have ht_lt1' : t.1 < 1 := by
            by_contra h1; push Not at h1
            have hEq1 : t = 1 := Subtype.ext (le_antisymm t.2.2 h1)
            rw [hEq1, hα1] at hu_eq
            exact hrm_avoid u (hu_le.trans hr0_lt.le) (hu_eq.symm ▸ Or.inl (Or.inr rfl))
          let s_val : ℝ := t.1 + min ((1 - t.1) / 2) (δ₁ / 2)
          have hs_01 : s_val ∈ unitInterval :=
            ⟨by linarith [t.2.1, lt_min (half_pos (sub_pos.mpr ht_lt1')) (half_pos hδ₁_pos)],
             by linarith [min_le_left ((1 - t.1) / 2) (δ₁ / 2)]⟩
          have hs_gt : t.1 < s_val := by linarith [lt_min (half_pos (sub_pos.mpr ht_lt1')) (half_pos hδ₁_pos)]
          have hs_ball : (⟨s_val, hs_01⟩ : unitInterval) ∈ Metric.ball t δ₁ := by
            rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
            have : s_val - t.1 = min ((1 - t.1) / 2) (δ₁ / 2) := by dsimp only [s_val]; ring
            rw [this]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
          rcases hδ₁ hs_ball with ⟨v, hv_lt, hv_eq⟩
          have hv_le : ‖v.1‖ ≤ r₀ := le_of_lt hv_lt
          exact hright ⟨s_val, hs_01⟩ hs_gt ⟨v, hv_le, hv_eq⟩
      obtain ⟨u₁, hu1_norm, hu1_eq⟩ := hon_circle ⟨t₁, ht1_01⟩ ht1_mem.2
        (Or.inl fun s hs hmem => absurd (csInf_le ⟨0, fun _ h => (hThit_sub h).1⟩ ⟨s.2, hmem⟩) (not_le.mpr hs))
      obtain ⟨u₂, hu2_norm, hu2_eq⟩ := hon_circle ⟨t₂, ht2_01⟩ ht2_mem.2
        (Or.inr fun s hs hmem => absurd (le_csSup ⟨1, fun _ h => (hThit_sub h).2⟩ ⟨s.2, hmem⟩) (not_le.mpr hs))
      -- Connect `u₁` to `u₂` along the circle `Metric.sphere 0 r₀` via `t ↦ r₀ • (cos(2πt), sin(2πt))`!
      have hr0_pos : 0 < r₀ := by linarith
      let s1Ang : unitInterval → BoundaryS1 := fun t =>
        ⟨WithLp.toLp 2 ![Real.cos (2 * Real.pi * t.1), Real.sin (2 * Real.pi * t.1)], by
          rw [mem_sphere_zero_iff_norm]
          have hsq : ‖(WithLp.toLp 2 ![Real.cos (2 * Real.pi * t.1), Real.sin (2 * Real.pi * t.1)] : Euc 2)‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
            exact Real.cos_sq_add_sin_sq _
          nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (2 * Real.pi * t.1), Real.sin (2 * Real.pi * t.1)] : Euc 2)]⟩
      have hs1Ang_cont : Continuous s1Ang := by
        refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
        fin_cases i
        · exact Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)
        · exact Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)
      have hs1Ang_surj : Function.Surjective s1Ang := fun z => by
        have hz_sq : (z : Euc 2) 0 ^ 2 + (z : Euc 2) 1 ^ 2 = 1 := by
          have hsq := EuclideanSpace.norm_sq_eq (z : Euc 2)
          rw [norm_eq_one_of_boundaryS1 z, one_pow, Fin.sum_univ_two] at hsq
          simp only [Real.norm_eq_abs, sq_abs] at hsq
          exact hsq.symm
        let w : ℂ := ⟨(z : Euc 2) 0, (z : Euc 2) 1⟩
        have hw_norm : ‖w‖ = 1 := by
          have hnsq : Complex.normSq w = 1 := by
            change (z : Euc 2) 0 * (z : Euc 2) 0 + (z : Euc 2) 1 * (z : Euc 2) 1 = 1; nlinarith [hz_sq]
          rw [Complex.norm_def, hnsq, Real.sqrt_one]
        let θ : ℝ := if 0 ≤ Complex.arg w then Complex.arg w else Complex.arg w + 2 * Real.pi
        have hθ_lo : 0 ≤ θ := by
          dsimp only [θ]; split_ifs with h
          · exact h
          · linarith [Complex.neg_pi_lt_arg w, Real.pi_pos]
        have hθ_hi : θ ≤ 2 * Real.pi := by
          dsimp only [θ]; split_ifs with h
          · linarith [Complex.arg_le_pi w, Real.pi_pos]
          · linarith [Real.pi_pos]
        let t : unitInterval := ⟨θ / (2 * Real.pi),
          div_nonneg hθ_lo (by positivity), (div_le_one (by positivity)).mpr hθ_hi⟩
        refine ⟨t, Subtype.ext ?_⟩
        have h2pi_t : 2 * Real.pi * t.1 = θ := mul_div_cancel₀ θ (by positivity)
        have hcos : Real.cos θ = (z : Euc 2) 0 := by
          have hc := Complex.cos_arg (show w ≠ 0 by intro h0; rw [h0, norm_zero] at hw_norm; exact zero_ne_one hw_norm)
          rw [hw_norm, div_one] at hc; dsimp only [θ]; split_ifs
          · exact hc
          · rw [Real.cos_add_two_pi]; exact hc
        have hsin : Real.sin θ = (z : Euc 2) 1 := by
          have hs := Complex.sin_arg w
          rw [hw_norm, div_one] at hs; dsimp only [θ]; split_ifs
          · exact hs
          · rw [Real.sin_add_two_pi]; exact hs
        ext i; fin_cases i
        · change Real.cos (2 * Real.pi * t.1) = (z : Euc 2) 0; rw [h2pi_t, hcos]
        · change Real.sin (2 * Real.pi * t.1) = (z : Euc 2) 1; rw [h2pi_t, hsin]
      let z₁ : BoundaryS1 := ⟨r₀⁻¹ • u₁.1, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0_pos, hu1_norm,
          inv_mul_cancel₀ hr0_pos.ne']⟩
      let z₂ : BoundaryS1 := ⟨r₀⁻¹ • u₂.1, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0_pos, hu2_norm,
          inv_mul_cancel₀ hr0_pos.ne']⟩
      obtain ⟨θ₁, hθ1⟩ := hs1Ang_surj z₁
      obtain ⟨θ₂, hθ2⟩ := hs1Ang_surj z₂
      let θLerp (s : unitInterval) : unitInterval :=
        ⟨(1 - s.1) * θ₁.1 + s.1 * θ₂.1,
          add_nonneg (mul_nonneg (sub_nonneg.mpr s.2.2) θ₁.2.1) (mul_nonneg s.2.1 θ₂.2.1),
          by nlinarith [s.2.1, s.2.2, θ₁.2.2, θ₂.2.2]⟩
      have hθLerp_cont : Continuous θLerp :=
        Continuous.subtype_mk
          (((continuous_const.sub continuous_subtype_val).mul (continuous_const (y := θ₁.1))).add
            (continuous_subtype_val.mul (continuous_const (y := θ₂.1)))) _
      let arcS1 (s : unitInterval) : Metric.ball (0 : Euc 2) 2 :=
        ⟨r₀ • (s1Ang (θLerp s) : Euc 2),
          by
            rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr0_pos,
              norm_eq_one_of_boundaryS1, mul_one]
            exact hr0_lt2⟩
      have harc_cont : Continuous arcS1 :=
        Continuous.subtype_mk ((continuous_subtype_val.comp (hs1Ang_cont.comp hθLerp_cont)).const_smul r₀) _
      have harc_norm : ∀ s : unitInterval, ‖(arcS1 s).1‖ = r₀ := fun s => by
        change ‖r₀ • (_ : Euc 2)‖ = r₀
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0_pos, norm_eq_one_of_boundaryS1, mul_one]
      have harc0 : arcS1 0 = u₁ := by
        apply Subtype.ext
        have hth : θLerp 0 = θ₁ := Subtype.ext (by
          change (1 - (0 : ℝ)) * θ₁.1 + (0 : ℝ) * θ₂.1 = θ₁.1; ring)
        change r₀ • (s1Ang (θLerp 0) : Euc 2) = u₁.1
        rw [hth, hθ1]
        change r₀ • (r₀⁻¹ • u₁.1) = u₁.1
        rw [smul_smul, mul_inv_cancel₀ hr0_pos.ne', one_smul]
      have harc1 : arcS1 1 = u₂ := by
        apply Subtype.ext
        have hth : θLerp 1 = θ₂ := Subtype.ext (by
          change (1 - (1 : ℝ)) * θ₁.1 + (1 : ℝ) * θ₂.1 = θ₂.1; ring)
        change r₀ • (s1Ang (θLerp 1) : Euc 2) = u₂.1
        rw [hth, hθ2]
        change r₀ • (r₀⁻¹ • u₂.1) = u₂.1
        rw [smul_smul, mul_inv_cancel₀ hr0_pos.ne', one_smul]
      -- Reparametrize `[0, 1]` into 3 equal thirds: `[0, 1/3]` follows `α` on `[0, t₁]`, `[1/3, 2/3]` follows
      -- `ψ jn ∘ arcS1`, `[2/3, 1]` follows `α` on `[t₂, 1]`!
      let s1 (t : unitInterval) : unitInterval :=
        ⟨min 1 (3 * t.1 * t₁), le_min zero_le_one (by nlinarith [t.2.1, ht1_pos]), min_le_left _ _⟩
      let s2 (t : unitInterval) : unitInterval :=
        ⟨max 0 (min 1 (3 * t.1 - 1)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      let s3 (t : unitInterval) : unitInterval :=
        ⟨min 1 (max 0 (t₂ + (3 * t.1 - 2) * (1 - t₂))), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
      let βfun : unitInterval → SphereS2 := fun t =>
        if t.1 ≤ 1 / 3 then α (s1 t)
        else if t.1 ≤ 2 / 3 then ψ jn (arcS1 (s2 t))
        else α (s3 t)
      have hs1_cont : Continuous s1 := Continuous.subtype_mk
        (continuous_const.min ((continuous_const.mul continuous_subtype_val).mul continuous_const)) _
      have hs2_cont : Continuous s2 := Continuous.subtype_mk
        (continuous_const.max (continuous_const.min ((continuous_const.mul continuous_subtype_val).sub continuous_const))) _
      have hs3_cont : Continuous s3 := Continuous.subtype_mk
        (continuous_const.min (continuous_const.max (continuous_const.add
          (((continuous_const.mul continuous_subtype_val).sub continuous_const).mul continuous_const)))) _
      let I1 : Set unitInterval := {t | t.1 ≤ 1 / 3}
      let I2 : Set unitInterval := {t | 1 / 3 ≤ t.1 ∧ t.1 ≤ 2 / 3}
      let I3 : Set unitInterval := {t | 2 / 3 ≤ t.1}
      have hI1_cl : IsClosed I1 := isClosed_le continuous_subtype_val continuous_const
      have hI2_cl : IsClosed I2 := (isClosed_le continuous_const continuous_subtype_val).inter
        (isClosed_le continuous_subtype_val continuous_const)
      have hI3_cl : IsClosed I3 := isClosed_le continuous_const continuous_subtype_val
      have hseam1 : ∀ t : unitInterval, t.1 = 1 / 3 → α (s1 t) = ψ jn (arcS1 (s2 t)) := fun t ht => by
        have h1 : s1 t = ⟨t₁, ht1_01⟩ := Subtype.ext (by
          change min 1 (3 * t.1 * t₁) = t₁; rw [ht]; norm_num; exact ht1_01.2)
        have h2 : s2 t = 0 := Subtype.ext (by change max 0 (min 1 (3 * t.1 - 1)) = 0; rw [ht]; norm_num)
        rw [h1, h2, harc0, hu1_eq]
      have hseam2 : ∀ t : unitInterval, t.1 = 2 / 3 → ψ jn (arcS1 (s2 t)) = α (s3 t) := fun t ht => by
        have h2 : s2 t = 1 := Subtype.ext (by change max 0 (min 1 (3 * t.1 - 1)) = 1; rw [ht]; norm_num)
        have h3 : s3 t = ⟨t₂, ht2_01⟩ := Subtype.ext (by
          change min 1 (max 0 (t₂ + (3 * t.1 - 2) * (1 - t₂))) = t₂
          rw [ht]; norm_num; rw [max_eq_right ht2_01.1, min_eq_right ht2_01.2])
        rw [h2, h3, harc1, hu2_eq]
      have hβ_cont : Continuous βfun := by
        have hcov : (I1 ∪ I2) ∪ I3 = Set.univ := by
          ext t; simp only [I1, I2, I3, mem_union, mem_ofPred_eq, mem_univ, iff_true]
          by_cases h1 : t.1 ≤ 1 / 3
          · exact Or.inl (Or.inl h1)
          · by_cases h2 : t.1 ≤ 2 / 3
            · exact Or.inl (Or.inr ⟨le_of_not_ge h1, h2⟩)
            · exact Or.inr (le_of_not_ge h2)
        rw [← continuousOn_univ, ← hcov]
        refine ContinuousOn.union_of_isClosed ?_ ?_ (hI1_cl.union hI2_cl) hI3_cl
        · refine ContinuousOn.union_of_isClosed ?_ ?_ hI1_cl hI2_cl
          · exact (α.continuous.comp hs1_cont).continuousOn.congr fun t ht => by
              have h1 : t.1 ≤ 1 / 3 := ht; dsimp only [βfun]; rw [ite_eq_left h1]; rfl
          · exact ((hψ_open jn).continuous.comp (harc_cont.comp hs2_cont)).continuousOn.congr fun t ht => by
              dsimp only [βfun]
              by_cases h1 : t.1 ≤ 1 / 3
              · rw [ite_eq_left h1]; exact hseam1 t (le_antisymm h1 ht.1)
              · rw [ite_eq_right h1, ite_eq_left ht.2]; rfl
        · exact (α.continuous.comp hs3_cont).continuousOn.congr fun t ht => by
            have hnot1 : ¬ t.1 ≤ 1 / 3 := by have : 2 / 3 ≤ t.1 := ht; linarith
            dsimp only [βfun]
            by_cases h2 : t.1 ≤ 2 / 3
            · rw [ite_eq_right hnot1, ite_eq_left h2]; exact hseam2 t (le_antisymm h2 ht)
            · rw [ite_eq_right hnot1, ite_eq_right h2]; rfl
      refine ⟨⟨βfun, hβ_cont⟩, ?_, ?_, ?_⟩
      · change βfun 0 = a
        have h0 : ((0 : unitInterval) : ℝ) ≤ 1 / 3 := by norm_num
        dsimp only [βfun]; rw [ite_eq_left h0]
        have hs0 : s1 0 = 0 := Subtype.ext (by simp [s1])
        rw [hs0, hα0]
      · change βfun 1 = b
        have h1 : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 3 := by norm_num
        have h2 : ¬ ((1 : unitInterval) : ℝ) ≤ 2 / 3 := by norm_num
        dsimp only [βfun]; rw [ite_eq_right h1, ite_eq_right h2]
        have hs1 : s3 1 = 1 := Subtype.ext (by
          change min 1 (max 0 (t₂ + (3 * (1 : ℝ) - 2) * (1 - t₂))) = 1; norm_num)
        rw [hs1, hα1]
      · intro t hmem
        have hnot_arc : ∀ s : unitInterval, ψ jn (arcS1 s) ∉ F ∪ ⋃ j : Fin m, if j.1 < n + 1 then D j else ∅ := by
          intro s hm
          rcases hm with hFs | hUs
          · exact hr0_notF ⟨arcS1 s, hFs, harc_norm s⟩
          · rcases mem_iUnion.mp hUs with ⟨j, hj⟩
            by_cases hlt : j.1 < n + 1
            · rw [ite_eq_left hlt] at hj
              by_cases hlt' : j.1 < n
              · exact hrm_avoid (arcS1 s) (by rw [harc_norm s]; exact hr0_lt.le)
                  (Or.inr (mem_iUnion.mpr ⟨j, by rw [ite_eq_left hlt']; exact hj⟩))
              · have hjeq : j = jn := Fin.ext (by change j.1 = n; omega)
                rw [hjeq] at hj
                rcases hj with ⟨u, hu_le, hu_eq⟩
                have heq_u : u = arcS1 s := (hψ_open jn).injective hu_eq
                have hu_le' : ‖(arcS1 s).1‖ ≤ 1 := by rw [← heq_u]; exact hu_le
                rw [harc_norm s] at hu_le'
                linarith
            · rw [ite_eq_right hlt] at hj; exact hj
        change βfun t ∈ _ at hmem
        dsimp only [βfun] at hmem
        by_cases h1 : t.1 ≤ 1 / 3
        · rw [ite_eq_left h1] at hmem
          by_cases h1eq : t.1 = 1 / 3
          · rw [hseam1 t h1eq] at hmem; exact hnot_arc (s2 t) hmem
          · have ht_lt : t.1 < 1 / 3 := lt_of_le_of_ne h1 h1eq
            have hs1_lt : (s1 t).1 < t₁ := by
              change min 1 (3 * t.1 * t₁) < t₁
              exact lt_of_le_of_lt (min_le_right _ _) (by nlinarith [ht1_pos])
            rcases hmem with hFt | hUt
            · exact hα_avoid (s1 t) (Or.inl hFt)
            · rcases mem_iUnion.mp hUt with ⟨j, hj⟩
              by_cases hlt : j.1 < n + 1
              · rw [ite_eq_left hlt] at hj
                by_cases hlt' : j.1 < n
                · exact hα_avoid (s1 t) (Or.inr (mem_iUnion.mpr ⟨j, by rw [ite_eq_left hlt']; exact hj⟩))
                · have hjeq : j = jn := Fin.ext (by change j.1 = n; omega)
                  rw [hjeq] at hj
                  have hhit : (s1 t).1 ∈ T_hit := ⟨(s1 t).2, by
                    rcases hj with ⟨u, hu, hEq⟩; exact ⟨u, hu.trans hr0_gt1.le, hEq⟩⟩
                  exact absurd (csInf_le ⟨0, fun _ h => (hThit_sub h).1⟩ hhit) (not_le.mpr hs1_lt)
              · rw [ite_eq_right hlt] at hj; exact hj
        · rw [ite_eq_right h1] at hmem
          by_cases h2 : t.1 ≤ 2 / 3
          · rw [ite_eq_left h2] at hmem; exact hnot_arc (s2 t) hmem
          · rw [ite_eq_right h2] at hmem
            have ht_gt : 2 / 3 < t.1 := lt_of_not_ge h2
            have hs3_gt : t₂ < (s3 t).1 := by
              change t₂ < min 1 (max 0 (t₂ + (3 * t.1 - 2) * (1 - t₂)))
              refine lt_min ht2_lt1 (lt_of_lt_of_le ?_ (le_max_right _ _))
              nlinarith [ht2_lt1]
            rcases hmem with hFt | hUt
            · exact hα_avoid (s3 t) (Or.inl hFt)
            · rcases mem_iUnion.mp hUt with ⟨j, hj⟩
              by_cases hlt : j.1 < n + 1
              · rw [ite_eq_left hlt] at hj
                by_cases hlt' : j.1 < n
                · exact hα_avoid (s3 t) (Or.inr (mem_iUnion.mpr ⟨j, by rw [ite_eq_left hlt']; exact hj⟩))
                · have hjeq : j = jn := Fin.ext (by change j.1 = n; omega)
                  rw [hjeq] at hj
                  have hhit : (s3 t).1 ∈ T_hit := ⟨(s3 t).2, by
                    rcases hj with ⟨u, hu, hEq⟩; exact ⟨u, hu.trans hr0_gt1.le, hEq⟩⟩
                  exact absurd (le_csSup ⟨1, fun _ h => (hThit_sub h).2⟩ hhit) (not_le.mpr hs3_gt)
              · rw [ite_eq_right hlt] at hj; exact hj
  obtain ⟨α, h0, h1, hav⟩ := hind m le_rfl
  refine ⟨α, h0, h1, fun t hmem => hav t ?_⟩
  rcases hmem with hFt | hUt
  · exact Or.inl hFt
  · rcases mem_iUnion.mp hUt with ⟨j, hj⟩
    exact Or.inr (mem_iUnion.mpr ⟨j, by rw [ite_eq_left j.2]; exact hj⟩)

end Part2PuncturedSpherePathConnected


/-! ## Part 3 — Purely Topological Step 5 Alignment from Smooth 2/3-Handle Layers & Open-Fix Isotopies -/

section Part3AStep5LocalAlignmentIsotopies

/-- Conjugation of a global ambient isotopy by a homeomorphism `e : M ≃ₜ N`. -/
def GlobalIsotopy.conj {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (H : GlobalIsotopy M) (e : M ≃ₜ N) : GlobalIsotopy N where
  homeo t := (e.symm.trans (H.homeo t)).trans e
  homeo_zero := by ext y; change e (H.homeo 0 (e.symm y)) = y; rw [H.homeo_zero]; exact e.apply_symm_apply y
  continuous_fwd := e.continuous.comp (H.continuous_fwd.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  continuous_bwd := e.continuous.comp (H.continuous_bwd.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))

@[simp]
lemma GlobalIsotopy.conj_apply {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (H : GlobalIsotopy M) (e : M ≃ₜ N) (t : unitInterval) (y : N) :
    (H.conj e).homeo t y = e (H.homeo t (e.symm y)) := rfl

/-- **Parameterized Fiber Banach Half-Contraction Isotopy (`globalIsotopyOfFiberHalfContraction`)**:
For ANY topological space `P_param` (metric space) and complete normed space `E`, if
`ψ : P_param × E → E` is jointly continuous and uniformly `(1/2)`-Lipschitz in `x ∈ E` for each
fixed parameter `p ∈ P_param`, then `(p, x) ↦ (p, x + t • ψ (p, x))` is a genuine
`GlobalIsotopy (P_param × E)` fixing `P_param` identically and fixing `{(p, x) | ψ (p, x) = 0}`! -/
def globalIsotopyOfFiberHalfContraction
    {P_param E : Type*} [MetricSpace P_param]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ψ : P_param × E → E) (hψ_cont : Continuous ψ)
    (hψ_lip : ∀ (p : P_param) (x y : E), ‖ψ (p, x) - ψ (p, y)‖ ≤ (1 / 2 : ℝ) * ‖x - y‖) :
    GlobalIsotopy (P_param × E) := by
  let K : ℝ≥0 := ⟨(1 / 2 : ℝ), by norm_num⟩
  have hcontr : ∀ (t : unitInterval) (p : P_param) (y : E),
      ContractingWith K (fun x : E => y - t.1 • ψ (p, x)) := fun t p y => by
    refine ⟨by change (1 / 2 : ℝ) < 1; norm_num, LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : (y - t.1 • ψ (p, x₁)) - (y - t.1 • ψ (p, x₂)) = -(t.1 • (ψ (p, x₁) - ψ (p, x₂))) := by
      rw [smul_sub]; abel
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
    have hl := hψ_lip p x₁ x₂
    change t.1 * ‖ψ (p, x₁) - ψ (p, x₂)‖ ≤ (1 / 2 : ℝ) * ‖x₁ - x₂‖
    nlinarith [t.2.2, norm_nonneg (ψ (p, x₁) - ψ (p, x₂)), norm_nonneg (x₁ - x₂)]
  let bwdX : unitInterval × (P_param × E) → E := fun q =>
    (hcontr q.1 q.2.1 q.2.2).fixedPoint (fun x => q.2.2 - q.1.1 • ψ (q.2.1, x))
  have hbwdX_eq : ∀ t p y, bwdX (t, (p, y)) = y - t.1 • ψ (p, bwdX (t, (p, y))) := fun t p y =>
    ((hcontr t p y).fixedPoint_isFixedPt).symm
  have hright : ∀ t p y, bwdX (t, (p, y)) + t.1 • ψ (p, bwdX (t, (p, y))) = y := fun t p y =>
    add_eq_of_eq_sub (hbwdX_eq t p y)
  have hleft : ∀ t p x, bwdX (t, (p, x + t.1 • ψ (p, x))) = x := fun t p x => by
    have hfix : Function.IsFixedPt (fun z : E => (x + t.1 • ψ (p, x)) - t.1 • ψ (p, z)) x := by
      change (x + t.1 • ψ (p, x)) - t.1 • ψ (p, x) = x; abel
    exact ((hcontr t p (x + t.1 • ψ (p, x))).fixedPoint_unique hfix).symm
  have hbwdX_cont : Continuous bwdX := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, p₀, y₀⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    let x₀ : E := bwdX (t₀, (p₀, y₀))
    let M₀ : ℝ := ‖ψ (p₀, x₀)‖ + 1
    have hM₀ : 0 < M₀ := by positivity
    have hψ_at : ContinuousAt (fun p : P_param => ψ (p, x₀)) p₀ :=
      (hψ_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
    obtain ⟨δp, hδp_pos, hδp⟩ := Metric.continuousAt_iff.mp hψ_at (ε / 8) (by linarith)
    refine ⟨min (min δp (ε / 8)) (ε / (8 * M₀)), lt_min (lt_min hδp_pos (by linarith)) (by positivity), ?_⟩
    rintro ⟨t, p, y⟩ hdist
    have hdt : |t.1 - t₀.1| < ε / (8 * M₀) := by
      have h1 : dist t t₀ < ε / (8 * M₀) :=
        lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
      simpa [Subtype.dist_eq, Real.dist_eq] using h1
    have hdp : dist p p₀ < δp :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _))
        (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _)))
    have hdy : ‖y - y₀‖ < ε / 8 := by
      have h1 : dist y y₀ < ε / 8 :=
        lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _))
          (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_right _ _)))
      rwa [dist_eq_norm] at h1
    have hψp : ‖ψ (p, x₀) - ψ (p₀, x₀)‖ < ε / 8 := by simpa [dist_eq_norm] using hδp hdp
    set x : E := bwdX (t, (p, y))
    have hdiff : x - x₀ = (y - y₀) - (t.1 - t₀.1) • ψ (p₀, x₀) -
        t.1 • (ψ (p, x₀) - ψ (p₀, x₀)) - t.1 • (ψ (p, x) - ψ (p, x₀)) := by
      have hx : x = y - t.1 • ψ (p, x) := hbwdX_eq t p y
      have hx0 : x₀ = y₀ - t₀.1 • ψ (p₀, x₀) := hbwdX_eq t₀ p₀ y₀
      calc x - x₀ = (y - t.1 • ψ (p, x)) - (y₀ - t₀.1 • ψ (p₀, x₀)) := by conv_lhs => rw [hx, hx0]
        _ = (y - y₀) - (t.1 - t₀.1) • ψ (p₀, x₀) -
            t.1 • (ψ (p, x₀) - ψ (p₀, x₀)) - t.1 • (ψ (p, x) - ψ (p, x₀)) := by
          rw [sub_smul, smul_sub, smul_sub]; abel
    have hnorm_le : ‖x - x₀‖ ≤ ‖y - y₀‖ + |t.1 - t₀.1| * ‖ψ (p₀, x₀)‖ +
        ‖ψ (p, x₀) - ψ (p₀, x₀)‖ + (1 / 2 : ℝ) * ‖x - x₀‖ := by
      have h0 : ‖x - x₀‖ = ‖(y - y₀) - (t.1 - t₀.1) • ψ (p₀, x₀) -
          t.1 • (ψ (p, x₀) - ψ (p₀, x₀)) - t.1 • (ψ (p, x) - ψ (p, x₀))‖ := congrArg norm hdiff
      have h1 := norm_sub_le ((y - y₀) - (t.1 - t₀.1) • ψ (p₀, x₀) - t.1 • (ψ (p, x₀) - ψ (p₀, x₀)))
        (t.1 • (ψ (p, x) - ψ (p, x₀)))
      have h2 := norm_sub_le ((y - y₀) - (t.1 - t₀.1) • ψ (p₀, x₀)) (t.1 • (ψ (p, x₀) - ψ (p₀, x₀)))
      have h3 := norm_sub_le (y - y₀) ((t.1 - t₀.1) • ψ (p₀, x₀))
      have h4 : ‖(t.1 - t₀.1) • ψ (p₀, x₀)‖ = |t.1 - t₀.1| * ‖ψ (p₀, x₀)‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      have h5 : ‖t.1 • (ψ (p, x₀) - ψ (p₀, x₀))‖ ≤ ‖ψ (p, x₀) - ψ (p₀, x₀)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
        nlinarith [t.2.2, norm_nonneg (ψ (p, x₀) - ψ (p₀, x₀))]
      have h6 : ‖t.1 • (ψ (p, x) - ψ (p, x₀))‖ ≤ (1 / 2 : ℝ) * ‖x - x₀‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
        have hl := hψ_lip p x x₀
        nlinarith [t.2.2, norm_nonneg (ψ (p, x) - ψ (p, x₀)), norm_nonneg (x - x₀)]
      linarith
    have hterm : |t.1 - t₀.1| * ‖ψ (p₀, x₀)‖ < ε / 8 := by
      have h1 : |t.1 - t₀.1| * ‖ψ (p₀, x₀)‖ ≤ |t.1 - t₀.1| * M₀ :=
        mul_le_mul_of_nonneg_left (by dsimp only [M₀]; linarith) (abs_nonneg _)
      have h2 : |t.1 - t₀.1| * M₀ < ε / 8 := (lt_div_iff₀ hM₀).mp (by
        calc |t.1 - t₀.1| < ε / (8 * M₀) := hdt
          _ = (ε / 8) / M₀ := by rw [div_div])
      exact lt_of_le_of_lt h1 h2
    rw [dist_eq_norm]; linarith
  have hfwd_cont : Continuous (fun q : unitInterval × (P_param × E) =>
      (q.2.1, q.2.2 + q.1.1 • ψ (q.2.1, q.2.2))) :=
    (continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).add
        ((continuous_subtype_val.comp continuous_fst).smul (hψ_cont.comp continuous_snd)))
  have hbwd_cont : Continuous (fun q : unitInterval × (P_param × E) => (q.2.1, bwdX q)) :=
    (continuous_fst.comp continuous_snd).prodMk hbwdX_cont
  exact
    { homeo := fun t =>
        { toFun := fun px => (px.1, px.2 + t.1 • ψ (px.1, px.2))
          invFun := fun py => (py.1, bwdX (t, py))
          left_inv := fun ⟨p, x⟩ => Prod.ext rfl (hleft t p x)
          right_inv := fun ⟨p, y⟩ => Prod.ext rfl (hright t p y)
          continuous_toFun := hfwd_cont.comp (continuous_const.prodMk continuous_id)
          continuous_invFun := hbwd_cont.comp (continuous_const.prodMk continuous_id) }
      homeo_zero := Homeomorph.ext fun ⟨p, x⟩ => Prod.ext rfl (by
        change x + (0 : ℝ) • ψ (p, x) = x; simp)
      continuous_fwd := hfwd_cont
      continuous_bwd := hbwd_cont }

/-- Specialization of `globalIsotopyOfFiberHalfContraction` with trivial parameter space `Unit`. -/
def globalIsotopyOfHalfContraction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ψ : E → E) (hψ_lip : ∀ x y : E, ‖ψ x - ψ y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖) :
    GlobalIsotopy E := by
  have hψ_cont : Continuous ψ :=
    (LipschitzWith.of_dist_le_mul (K := (1 / 2 : ℝ≥0)) fun x y => by
      simpa [dist_eq_norm] using hψ_lip x y).continuous
  let e : (Unit × E) ≃ₜ E :=
    { toFun := Prod.snd
      invFun := fun x => ((), x)
      left_inv := fun ⟨(), _⟩ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_snd
      continuous_invFun := continuous_const.prodMk continuous_id }
  exact (globalIsotopyOfFiberHalfContraction (fun p : Unit × E => ψ p.2)
    (hψ_cont.comp continuous_snd) (fun _ x y => hψ_lip x y)).conj e

@[simp]
lemma globalIsotopyOfHalfContraction_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ψ : E → E) (hψ_lip : ∀ x y : E, ‖ψ x - ψ y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖)
    (t : unitInterval) (x : E) :
    (globalIsotopyOfHalfContraction ψ hψ_lip).homeo t x = x + t.1 • ψ x := rfl

/-- Product-topology specialization of `globalIsotopyOfHalfContraction` returning
`@GlobalIsotopy (E₁ × E₂) instTopologicalSpaceProd` directly so concrete types like `Euc 2 × Euc 2`
never pay a `whnf` instance-comparison cost. -/
def globalIsotopyOfHalfContractionProd
    {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    (ψ : E₁ × E₂ → E₁ × E₂)
    (hψ_lip : ∀ x y : E₁ × E₂, ‖ψ x - ψ y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖) :
    @GlobalIsotopy (E₁ × E₂) instTopologicalSpaceProd :=
  let H := globalIsotopyOfHalfContraction ψ hψ_lip
  { homeo := fun t =>
      { toFun := (H.homeo t).toFun
        invFun := (H.homeo t).invFun
        left_inv := (H.homeo t).left_inv
        right_inv := (H.homeo t).right_inv
        continuous_toFun := (H.homeo t).continuous_toFun
        continuous_invFun := (H.homeo t).continuous_invFun }
    homeo_zero := Homeomorph.ext fun p => by
      change (H.homeo 0) p = p; rw [H.homeo_zero]; rfl
    continuous_fwd := H.continuous_fwd
    continuous_bwd := H.continuous_bwd }

lemma globalIsotopyOfHalfContractionProd_apply
    {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    (ψ : E₁ × E₂ → E₁ × E₂)
    (hψ_lip : ∀ x y : E₁ × E₂, ‖ψ x - ψ y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖)
    (t : unitInterval) (p : E₁ × E₂) :
    (globalIsotopyOfHalfContractionProd ψ hψ_lip).homeo t p = p + t.1 • ψ p := rfl

/-- Standard radial piecewise-linear bump on any normed space: equals `1` on `‖x‖ ≤ r / 2`,
`0` on `r ≤ ‖x‖`, and `(2 / r)`-Lipschitz globally! -/
def radBump {E : Type*} [NormedAddCommGroup E] (r : ℝ) (x : E) : ℝ :=
  max 0 (min 1 (2 - 2 * ‖x‖ / r))

lemma radBump_nonneg {E : Type*} [NormedAddCommGroup E] (r : ℝ) (x : E) : 0 ≤ radBump r x :=
  le_max_left _ _

lemma radBump_le_one {E : Type*} [NormedAddCommGroup E] (r : ℝ) (x : E) : radBump r x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma radBump_eq_one {E : Type*} [NormedAddCommGroup E] {r : ℝ} (hr : 0 < r) {x : E}
    (hx : ‖x‖ ≤ r / 2) : radBump r x = 1 := by
  unfold radBump
  have h1 : 1 ≤ 2 - 2 * ‖x‖ / r := by
    have : 2 * ‖x‖ / r ≤ 1 := (div_le_one hr).mpr (by linarith)
    linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

lemma radBump_eq_zero {E : Type*} [NormedAddCommGroup E] {r : ℝ} (hr : 0 < r) {x : E}
    (hx : r ≤ ‖x‖) : radBump r x = 0 := by
  unfold radBump
  have h1 : 2 - 2 * ‖x‖ / r ≤ 0 := by
    have : 2 ≤ 2 * ‖x‖ / r := by rw [le_div_iff₀ hr]; linarith
    linarith
  rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]

lemma radBump_lip {E : Type*} [NormedAddCommGroup E] {r : ℝ} (hr : 0 < r) (x y : E) :
    |radBump r x - radBump r y| ≤ (2 / r) * ‖x - y‖ := by
  unfold radBump
  have h1 : |max (0 : ℝ) (min 1 (2 - 2 * ‖x‖ / r)) - max 0 (min 1 (2 - 2 * ‖y‖ / r))| ≤
      |min (1 : ℝ) (2 - 2 * ‖x‖ / r) - min 1 (2 - 2 * ‖y‖ / r)| := by
    rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ _
  have h2 : |min (1 : ℝ) (2 - 2 * ‖x‖ / r) - min 1 (2 - 2 * ‖y‖ / r)| ≤
      |(2 - 2 * ‖x‖ / r) - (2 - 2 * ‖y‖ / r)| := by
    have hm : ∀ a b c : ℝ, |min c a - min c b| ≤ |a - b| := fun a b c => by
      rw [abs_le]
      constructor <;> cases min_choice c a <;> cases min_choice c b <;> cases le_total a b <;>
        linarith [min_le_left c a, min_le_right c a, min_le_left c b, min_le_right c b,
          le_abs_self (a - b), neg_le_abs (a - b)]
    exact hm _ _ 1
  have h3 : |(2 - 2 * ‖x‖ / r) - (2 - 2 * ‖y‖ / r)| = (2 / r) * |‖y‖ - ‖x‖| := by
    have hEq : (2 - 2 * ‖x‖ / r) - (2 - 2 * ‖y‖ / r) = (2 / r) * (‖y‖ - ‖x‖) := by ring
    rw [hEq, abs_mul, abs_of_pos (div_pos two_pos hr)]
  have h4 : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
  exact (h1.trans h2).trans (h3 ▸ mul_le_mul_of_nonneg_left h4 (div_nonneg zero_le_two hr.le))

lemma continuous_radBump {E : Type*} [NormedAddCommGroup E] (r : ℝ) : Continuous (radBump (E := E) r) :=
  continuous_const.max (continuous_const.min (continuous_const.sub ((continuous_const.mul continuous_norm).div_const r)))

/-- Coordinate sign-flip linear isometry on `Euc 2`: `(x₀, x₁) ↦ (if s then -x₀ else x₀, x₁)`. -/
def diagSign2 (s : Bool) : Euc 2 ≃L[ℝ] Euc 2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => WithLp.toLp 2 ![if s then -x 0 else x 0, x 1]
      invFun := fun x => WithLp.toLp 2 ![if s then -x 0 else x 0, x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> cases s <;> (simp; try ring)
      map_smul' := fun c x => by ext i; fin_cases i <;> cases s <;> simp
      left_inv := fun x => by ext i; fin_cases i <;> cases s <;> simp
      right_inv := fun x => by ext i; fin_cases i <;> cases s <;> simp }

lemma supNorm_diagSign2 (s : Bool) (x : Euc 2) : supNorm (diagSign2 s x) = supNorm x := by
  apply le_antisymm
  · rw [supNorm_le_iff (supNorm_nonneg x)]
    intro i; fin_cases i
    · cases s <;> simpa [diagSign2] using abs_apply_le_supNorm x 0
    · simpa [diagSign2] using abs_apply_le_supNorm x 1
  · rw [supNorm_le_iff (supNorm_nonneg (diagSign2 s x))]
    intro i; fin_cases i
    · have h := abs_apply_le_supNorm (diagSign2 s x) 0
      cases s <;> simpa [diagSign2] using h
    · simpa [diagSign2] using abs_apply_le_supNorm (diagSign2 s x) 1

lemma norm_diagSign2 (s : Bool) (x : Euc 2) : ‖diagSign2 s x‖ = ‖x‖ := by
  have hsq : ‖diagSign2 s x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    cases s <;> simp [diagSign2, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (diagSign2 s x), norm_nonneg x]

lemma diagSign2_self (s : Bool) (x : Euc 2) : diagSign2 s (diagSign2 s x) = x := by
  ext i; fin_cases i <;> cases s <;> simp [diagSign2]

/-- Planar rotation `rot2 θ : Euc 2 → Euc 2` preserving Euclidean norm identically. -/
def rot2 (θ : ℝ) (x : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1]

lemma norm_rot2 (θ : ℝ) (x : Euc 2) : ‖rot2 θ x‖ = ‖x‖ := by
  have hsq : ‖rot2 θ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [rot2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have hcs := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  nlinarith [norm_nonneg (rot2 θ x), norm_nonneg x]

lemma rot2_add (θ₁ θ₂ : ℝ) (x : Euc 2) : rot2 θ₁ (rot2 θ₂ x) = rot2 (θ₁ + θ₂) x := by
  ext i; fin_cases i
  · change Real.cos θ₁ * (Real.cos θ₂ * x 0 - Real.sin θ₂ * x 1) -
        Real.sin θ₁ * (Real.sin θ₂ * x 0 + Real.cos θ₂ * x 1) =
        Real.cos (θ₁ + θ₂) * x 0 - Real.sin (θ₁ + θ₂) * x 1
    rw [Real.cos_add, Real.sin_add]; ring
  · change Real.sin θ₁ * (Real.cos θ₂ * x 0 - Real.sin θ₂ * x 1) +
        Real.cos θ₁ * (Real.sin θ₂ * x 0 + Real.cos θ₂ * x 1) =
        Real.sin (θ₁ + θ₂) * x 0 + Real.cos (θ₁ + θ₂) * x 1
    rw [Real.sin_add, Real.cos_add]; ring

lemma rot2_zero (x : Euc 2) : rot2 0 x = x := by
  ext i; fin_cases i <;> simp [rot2]

lemma rot2_zero_vec (θ : ℝ) : rot2 θ 0 = 0 := by
  ext i; fin_cases i <;> simp [rot2]

/-- Compactly supported radial planar rotation isotopy on `Euc 2 × Euc 2` acting on the first factor. -/
def compactRotFirstIsotopy (R : ℝ) (θ : ℝ) : GlobalIsotopy (Euc 2 × Euc 2) := by
  let ang : unitInterval × (Euc 2 × Euc 2) → ℝ :=
    fun p => p.1.1 * radBump R p.2.1 * radBump R p.2.2 * θ
  have hang_cont : Continuous ang :=
    (((continuous_subtype_val.comp continuous_fst).mul
      ((continuous_radBump R).comp (continuous_fst.comp continuous_snd))).mul
      ((continuous_radBump R).comp (continuous_snd.comp continuous_snd))).mul continuous_const
  let fwd : unitInterval × (Euc 2 × Euc 2) → Euc 2 × Euc 2 := fun p => (rot2 (ang p) p.2.1, p.2.2)
  let bwd : unitInterval × (Euc 2 × Euc 2) → Euc 2 × Euc 2 := fun p => (rot2 (-ang p) p.2.1, p.2.2)
  have hrot_cont : ∀ g : unitInterval × (Euc 2 × Euc 2) → ℝ, Continuous g →
      Continuous (fun p : unitInterval × (Euc 2 × Euc 2) => rot2 (g p) p.2.1) := fun g hg => by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact ((Real.continuous_cos.comp hg).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp (continuous_fst.comp continuous_snd))).sub
        ((Real.continuous_sin.comp hg).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp (continuous_fst.comp continuous_snd)))
    · exact ((Real.continuous_sin.comp hg).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp (continuous_fst.comp continuous_snd))).add
        ((Real.continuous_cos.comp hg).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp (continuous_fst.comp continuous_snd)))
  have hang_rot : ∀ t (u v : Euc 2) (φ : ℝ), ang (t, (rot2 φ u, v)) = ang (t, (u, v)) := fun t u v φ => by
    simp only [ang, radBump, norm_rot2]
  exact
    { homeo := fun t =>
        { toFun := fun p => fwd (t, p)
          invFun := fun p => bwd (t, p)
          left_inv := fun ⟨u, v⟩ => Prod.ext (by
            change rot2 (-ang (t, (rot2 (ang (t, (u, v))) u, v))) (rot2 (ang (t, (u, v))) u) = u
            rw [hang_rot, rot2_add, neg_add_cancel, rot2_zero]) rfl
          right_inv := fun ⟨u, v⟩ => Prod.ext (by
            change rot2 (ang (t, (rot2 (-ang (t, (u, v))) u, v))) (rot2 (-ang (t, (u, v))) u) = u
            rw [hang_rot, rot2_add, add_neg_cancel, rot2_zero]) rfl
          continuous_toFun :=
            ((hrot_cont ang hang_cont).prodMk (continuous_snd.comp continuous_snd)).comp
              (continuous_const.prodMk continuous_id)
          continuous_invFun :=
            ((hrot_cont (fun p => -ang p) hang_cont.neg).prodMk (continuous_snd.comp continuous_snd)).comp
              (continuous_const.prodMk continuous_id) }
      homeo_zero := Homeomorph.ext fun ⟨u, v⟩ => Prod.ext (by
        change rot2 ((0 : ℝ) * _ * _ * θ) u = u; simp [rot2_zero]) rfl
      continuous_fwd := (hrot_cont ang hang_cont).prodMk (continuous_snd.comp continuous_snd)
      continuous_bwd := (hrot_cont (fun p => -ang p) hang_cont.neg).prodMk (continuous_snd.comp continuous_snd) }

/-- 1D piecewise-linear positive scaling fixing `|x| ≥ R` pointwise and acting as `x ↦ a * x` on `|x| ≤ r`
(self-inverse family: inverse of `(R, r, a)` is `(R, a * r, a⁻¹)` whenever `0 < r < R, 0 < a, a * r < R`!). -/
def plScale1D (R r a x : ℝ) : ℝ :=
  if |x| ≤ r then a * x
  else if |x| ≤ R then
    if 0 ≤ x then a * r + (R - a * r) / (R - r) * (x - r)
    else -(a * r + (R - a * r) / (R - r) * (-x - r))
  else x

lemma plScale1D_zero (R r a : ℝ) (hr : 0 < r) : plScale1D R r a 0 = 0 := by
  unfold plScale1D; rw [abs_zero, ite_eq_left hr.le, mul_zero]

lemma plScale1D_one (R r x : ℝ) (hrR : r < R) : plScale1D R r 1 x = x := by
  unfold plScale1D
  by_cases h1 : |x| ≤ r
  · rw [ite_eq_left h1, one_mul]
  · rw [ite_eq_right h1]
    by_cases h2 : |x| ≤ R
    · rw [ite_eq_left h2, one_mul, div_self (sub_ne_zero.mpr hrR.ne'), one_mul]
      split_ifs <;> ring
    · rw [ite_eq_right h2]

lemma plScale1D_of_ge (R r a x : ℝ) (hrR : r < R) (hR : R ≤ |x|) : plScale1D R r a x = x := by
  unfold plScale1D
  have h1 : ¬ |x| ≤ r := not_le.mpr (lt_of_lt_of_le hrR hR)
  rw [ite_eq_right h1]
  by_cases h2 : |x| ≤ R
  · rw [ite_eq_left h2]
    have habs : |x| = R := le_antisymm h2 hR
    by_cases hx : 0 ≤ x
    · rw [ite_eq_left hx]; rw [abs_of_nonneg hx] at habs
      rw [habs, div_mul_cancel₀ _ (sub_ne_zero.mpr hrR.ne')]; ring
    · rw [ite_eq_right hx]
      rw [abs_of_neg (lt_of_not_ge hx)] at habs
      rw [habs, div_mul_cancel₀ _ (sub_ne_zero.mpr hrR.ne')]; linarith
  · rw [ite_eq_right h2]

lemma plScale1D_inv_left {R r a x : ℝ} (hr0 : 0 < r) (hrR : r < R) (ha : 0 < a) (harR : a * r < R) :
    plScale1D R (a * r) a⁻¹ (plScale1D R r a x) = x := by
  have h1 : a⁻¹ * (a * r) = r := by field_simp [ha.ne']
  have hneR : R - r ≠ 0 := sub_ne_zero.mpr hrR.ne'
  have hneAR : R - a * r ≠ 0 := sub_ne_zero.mpr harR.ne'
  by_cases hx1 : |x| ≤ r
  · have hval : plScale1D R r a x = a * x := by unfold plScale1D; rw [ite_eq_left hx1]
    rw [hval]
    have hle : |a * x| ≤ a * r := by rw [abs_mul, abs_of_pos ha]; exact mul_le_mul_of_nonneg_left hx1 ha.le
    unfold plScale1D; rw [ite_eq_left hle]; field_simp [ha.ne']
  · push Not at hx1
    by_cases hx2 : |x| ≤ R
    · by_cases hx0 : 0 ≤ x
      · have hx_gt : r < x := by rwa [abs_of_nonneg hx0] at hx1
        have hx_le : x ≤ R := by rwa [abs_of_nonneg hx0] at hx2
        have hval : plScale1D R r a x = a * r + (R - a * r) / (R - r) * (x - r) := by
          unfold plScale1D; rw [ite_eq_right (not_le.mpr (by rwa [abs_of_nonneg hx0])),
            ite_eq_left hx2, ite_eq_left hx0]
        rw [hval]
        set y : ℝ := a * r + (R - a * r) / (R - r) * (x - r)
        have hy_gt : a * r < y := by
          dsimp only [y]; have : 0 < (R - a * r) / (R - r) * (x - r) :=
            mul_pos (div_pos (sub_pos.mpr harR) (sub_pos.mpr hrR)) (sub_pos.mpr hx_gt)
          linarith
        have hy_pos : 0 ≤ y := le_of_lt (lt_trans (mul_pos ha hr0) hy_gt)
        have hy_le : y ≤ R := by
          dsimp only [y]
          have hfrac : (R - a * r) / (R - r) * (x - r) ≤ R - a * r := by
            have hle1 : (x - r) / (R - r) ≤ 1 := (div_le_one (sub_pos.mpr hrR)).mpr (by linarith)
            have hEq : (R - a * r) / (R - r) * (x - r) = (R - a * r) * ((x - r) / (R - r)) := by ring
            rw [hEq]; nlinarith [sub_pos.mpr harR]
          linarith
        unfold plScale1D
        rw [ite_eq_right (not_le.mpr (by rwa [abs_of_nonneg hy_pos])),
          ite_eq_left (by rwa [abs_of_nonneg hy_pos]), ite_eq_left hy_pos, h1]
        dsimp only [y]
        have hEq1 : a * r + (R - a * r) / (R - r) * (x - r) - a * r = (R - a * r) / (R - r) * (x - r) := by ring
        have hEq2 : (R - r) / (R - a * r) * ((R - a * r) / (R - r) * (x - r)) = x - r := by
          rw [← mul_assoc, div_mul_div_cancel₀ hneAR, div_self hneR, one_mul]
        rw [hEq1, hEq2]; ring
      · push Not at hx0
        have hx_gt : r < -x := by rwa [abs_of_neg hx0] at hx1
        have hx_le : -x ≤ R := by rwa [abs_of_neg hx0] at hx2
        have hval : plScale1D R r a x = -(a * r + (R - a * r) / (R - r) * (-x - r)) := by
          unfold plScale1D; rw [ite_eq_right (not_le.mpr (by rwa [abs_of_neg hx0])),
            ite_eq_left hx2, ite_eq_right (not_le.mpr hx0)]
        rw [hval]
        set z : ℝ := a * r + (R - a * r) / (R - r) * (-x - r)
        have hz_gt : a * r < z := by
          dsimp only [z]; have : 0 < (R - a * r) / (R - r) * (-x - r) :=
            mul_pos (div_pos (sub_pos.mpr harR) (sub_pos.mpr hrR)) (sub_pos.mpr hx_gt)
          linarith
        have hz_pos : 0 < z := lt_trans (mul_pos ha hr0) hz_gt
        have hz_le : z ≤ R := by
          dsimp only [z]
          have hfrac : (R - a * r) / (R - r) * (-x - r) ≤ R - a * r := by
            have hle1 : (-x - r) / (R - r) ≤ 1 := (div_le_one (sub_pos.mpr hrR)).mpr (by linarith)
            have hEq : (R - a * r) / (R - r) * (-x - r) = (R - a * r) * ((-x - r) / (R - r)) := by ring
            rw [hEq]; nlinarith [sub_pos.mpr harR]
          linarith
        unfold plScale1D
        rw [ite_eq_right (not_le.mpr (by rwa [abs_neg, abs_of_pos hz_pos])),
          ite_eq_left (by rwa [abs_neg, abs_of_pos hz_pos]), ite_eq_right (not_le.mpr (neg_lt_zero.mpr hz_pos)), h1]
        dsimp only [z]
        have hEq2 : - -(a * r + (R - a * r) / (R - r) * (-x - r)) - a * r = (R - a * r) / (R - r) * (-x - r) := by ring
        have hEq3 : (R - r) / (R - a * r) * ((R - a * r) / (R - r) * (-x - r)) = -x - r := by
          rw [← mul_assoc, div_mul_div_cancel₀ hneAR, div_self hneR, one_mul]
        rw [hEq2, hEq3]; ring
    · push Not at hx2
      rw [plScale1D_of_ge R r a x hrR hx2.le, plScale1D_of_ge R (a * r) a⁻¹ x harR hx2.le]

lemma continuousOn_plScale1D {R : ℝ} :
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ => plScale1D R p.1.1 p.1.2 p.2)
      {p : (ℝ × ℝ) × ℝ | 0 < p.1.1 ∧ p.1.1 < R ∧ 0 < p.1.2 ∧ p.1.2 * p.1.1 < R} := by
  let D : Set ((ℝ × ℝ) × ℝ) := {p | 0 < p.1.1 ∧ p.1.1 < R ∧ 0 < p.1.2 ∧ p.1.2 * p.1.1 < R}
  let A₁ : Set ((ℝ × ℝ) × ℝ) := {p ∈ D | |p.2| ≤ p.1.1}
  let A₂ : Set ((ℝ × ℝ) × ℝ) := {p ∈ D | p.1.1 ≤ p.2 ∧ p.2 ≤ R}
  let A₃ : Set ((ℝ × ℝ) × ℝ) := {p ∈ D | p.1.1 ≤ -p.2 ∧ -p.2 ≤ R}
  let A₄ : Set ((ℝ × ℝ) × ℝ) := {p ∈ D | R ≤ |p.2|}
  have hc1 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => plScale1D R p.1.1 p.1.2 p.2) A₁ :=
    ((continuous_snd.comp continuous_fst).mul continuous_snd).continuousOn.congr fun p hp => by
      change plScale1D R p.1.1 p.1.2 p.2 = p.1.2 * p.2
      unfold plScale1D; rw [ite_eq_left hp.2]
  have hc2 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => plScale1D R p.1.1 p.1.2 p.2) A₂ := by
    have hne : ∀ p ∈ A₂, R - p.1.1 ≠ 0 := fun p hp => sub_ne_zero.mpr hp.1.2.1.ne'
    have hf : ContinuousOn
        (fun p : (ℝ × ℝ) × ℝ => p.1.2 * p.1.1 + (R - p.1.2 * p.1.1) / (R - p.1.1) * (p.2 - p.1.1)) A₂ :=
      (((continuous_snd.comp continuous_fst).mul (continuous_fst.comp continuous_fst)).continuousOn).add
        ((((continuousOn_const.sub ((continuous_snd.comp continuous_fst).mul
          (continuous_fst.comp continuous_fst)).continuousOn).div
          (continuousOn_const.sub (continuous_fst.comp continuous_fst).continuousOn)
          fun p hp => hne p (by exact hp))).mul
          (continuousOn_snd.sub (continuous_fst.comp continuous_fst).continuousOn))
    refine hf.congr fun p hp => ?_
    change plScale1D R p.1.1 p.1.2 p.2 =
      p.1.2 * p.1.1 + (R - p.1.2 * p.1.1) / (R - p.1.1) * (p.2 - p.1.1)
    have hp0 : 0 ≤ p.2 := le_trans hp.1.1.le hp.2.1
    unfold plScale1D
    by_cases h1 : |p.2| ≤ p.1.1
    · rw [ite_eq_left h1]
      have heq : p.2 = p.1.1 := le_antisymm (by rwa [abs_of_nonneg hp0] at h1) hp.2.1
      rw [heq]; ring
    · rw [ite_eq_right h1, ite_eq_left (by rw [abs_of_nonneg hp0]; exact hp.2.2), ite_eq_left hp0]
  have hc3 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => plScale1D R p.1.1 p.1.2 p.2) A₃ := by
    have hne : ∀ p ∈ A₃, R - p.1.1 ≠ 0 := fun p hp => sub_ne_zero.mpr hp.1.2.1.ne'
    have hf : ContinuousOn
        (fun p : (ℝ × ℝ) × ℝ => -(p.1.2 * p.1.1 + (R - p.1.2 * p.1.1) / (R - p.1.1) * (-p.2 - p.1.1))) A₃ :=
      ((((continuous_snd.comp continuous_fst).mul (continuous_fst.comp continuous_fst)).continuousOn).add
        ((((continuousOn_const.sub ((continuous_snd.comp continuous_fst).mul
          (continuous_fst.comp continuous_fst)).continuousOn).div
          (continuousOn_const.sub (continuous_fst.comp continuous_fst).continuousOn)
          fun p hp => hne p (by exact hp))).mul
          (continuousOn_snd.neg.sub (continuous_fst.comp continuous_fst).continuousOn))).neg
    refine hf.congr fun p hp => ?_
    change plScale1D R p.1.1 p.1.2 p.2 =
      -(p.1.2 * p.1.1 + (R - p.1.2 * p.1.1) / (R - p.1.1) * (-p.2 - p.1.1))
    have hp0 : p.2 < 0 := by linarith [hp.1.1, hp.2.1]
    unfold plScale1D
    by_cases h1 : |p.2| ≤ p.1.1
    · rw [ite_eq_left h1]
      have heq : -p.2 = p.1.1 := le_antisymm (by rwa [abs_of_neg hp0] at h1) hp.2.1
      have heq2 : p.2 = -p.1.1 := by linarith
      rw [heq2]; ring
    · rw [ite_eq_right h1, ite_eq_left (by rw [abs_of_neg hp0]; exact hp.2.2), ite_eq_right (not_le.mpr hp0)]
  have hc4 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => plScale1D R p.1.1 p.1.2 p.2) A₄ :=
    continuousOn_snd.congr fun p hp => plScale1D_of_ge R p.1.1 p.1.2 p.2 hp.1.2.1 hp.2
  rw [continuousOn_iff_continuous_domRestrict]
  have hcov : ({q : D | |q.1.2| ≤ q.1.1.1} ∪
      ({q : D | q.1.1.1 ≤ q.1.2 ∧ q.1.2 ≤ R} ∪ {q : D | q.1.1.1 ≤ -q.1.2 ∧ -q.1.2 ≤ R})) ∪
      {q : D | R ≤ |q.1.2|} = Set.univ := by
    ext q; simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
    by_cases h1 : |q.1.2| ≤ q.1.1.1
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : |q.1.2| ≤ R
      · rcases le_total 0 q.1.2 with h0 | h0
        · rw [abs_of_nonneg h0] at h1 h2
          exact Or.inl (Or.inr (Or.inl ⟨le_of_not_ge h1, h2⟩))
        · rw [abs_of_nonpos h0] at h1 h2
          exact Or.inl (Or.inr (Or.inr ⟨le_of_not_ge h1, h2⟩))
      · exact Or.inr (le_of_not_ge h2)
  rw [← continuousOn_univ, ← hcov]
  have hcl1 : IsClosed {q : D | |q.1.2| ≤ q.1.1.1} :=
    isClosed_le (continuous_abs.comp (continuous_snd.comp continuous_subtype_val))
      (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
  have hcl2 : IsClosed {q : D | q.1.1.1 ≤ q.1.2 ∧ q.1.2 ≤ R} :=
    (isClosed_le (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
      (continuous_snd.comp continuous_subtype_val)).inter
      (isClosed_le (continuous_snd.comp continuous_subtype_val) continuous_const)
  have hcl3 : IsClosed {q : D | q.1.1.1 ≤ -q.1.2 ∧ -q.1.2 ≤ R} :=
    (isClosed_le (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
      (continuous_snd.comp continuous_subtype_val).neg).inter
      (isClosed_le (continuous_snd.comp continuous_subtype_val).neg continuous_const)
  have hcl4 : IsClosed {q : D | R ≤ |q.1.2|} :=
    isClosed_le continuous_const (continuous_abs.comp (continuous_snd.comp continuous_subtype_val))
  refine ContinuousOn.union_of_isClosed
    (ContinuousOn.union_of_isClosed
      (hc1.comp continuous_subtype_val.continuousOn fun q hq => ⟨q.2, hq⟩)
      (ContinuousOn.union_of_isClosed
        (hc2.comp continuous_subtype_val.continuousOn fun q hq => ⟨q.2, hq⟩)
        (hc3.comp continuous_subtype_val.continuousOn fun q hq => ⟨q.2, hq⟩) hcl2 hcl3)
      hcl1 (hcl2.union hcl3))
    (hc4.comp continuous_subtype_val.continuousOn fun q hq => ⟨q.2, hq⟩)
    (hcl1.union (hcl2.union hcl3)) hcl4

/-- Compactly supported 1D coordinate scaling isotopy on coordinate `idx` of the first `Euc 2` factor. -/
def compactScaleFirstCoordIsotopy (R a : ℝ) (hR : 0 < R) (ha : 0 < a) (idx : Fin 2) :
    GlobalIsotopy (Euc 2 × Euc 2) := by
  let r : ℝ := min (R / 2) (R / (2 * a))
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hrR : r < R := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have harR : a * r < R := by
    have h1 : r ≤ R / (2 * a) := min_le_right _ _
    have h2 : a * r ≤ R / 2 := by
      calc a * r ≤ a * (R / (2 * a)) := mul_le_mul_of_nonneg_left h1 ha.le
        _ = R / 2 := by field_simp [ha.ne']
    linarith
  let otherIdx : Fin 2 := if idx = 0 then 1 else 0
  let gate : unitInterval × (Euc 2 × Euc 2) → ℝ :=
    fun p => p.1.1 * radBump R (p.2.1 otherIdx) * radBump R p.2.2
  have hgate_mem : ∀ p, 0 ≤ gate p ∧ gate p ≤ 1 := fun p => by
    have h1 : 0 ≤ p.1.1 * radBump R (p.2.1 otherIdx) := mul_nonneg p.1.2.1 (radBump_nonneg R _)
    have h2 : p.1.1 * radBump R (p.2.1 otherIdx) ≤ 1 := by
      nlinarith [p.1.2.1, p.1.2.2, radBump_nonneg R (p.2.1 otherIdx), radBump_le_one R (p.2.1 otherIdx)]
    exact ⟨mul_nonneg h1 (radBump_nonneg R _), by nlinarith [radBump_nonneg R p.2.2, radBump_le_one R p.2.2]⟩
  let aEff : unitInterval × (Euc 2 × Euc 2) → ℝ := fun p => (1 - gate p) + gate p * a
  have haEff_pos : ∀ p, 0 < aEff p := fun p => by
    have hg := hgate_mem p; dsimp only [aEff]
    by_cases hg1 : gate p = 1
    · rw [hg1]; linarith
    · have : 0 < 1 - gate p := by linarith [lt_of_le_of_ne hg.2 hg1]
      nlinarith [hg.1, ha]
  have haEff_r_lt : ∀ p, aEff p * r < R := fun p => by
    have hg := hgate_mem p; dsimp only [aEff]
    have hEq : ((1 - gate p) + gate p * a) * r = (1 - gate p) * r + gate p * (a * r) := by ring
    rw [hEq]
    by_cases hg0 : gate p = 0
    · rw [hg0]; linarith [hrR]
    · have hpos : 0 < gate p := lt_of_le_of_ne hg.1 (Ne.symm hg0)
      nlinarith only [hpos, hg.2, hrR, harR]
  have hgate_cont : Continuous gate :=
    ((continuous_subtype_val.comp continuous_fst).mul
      ((continuous_radBump R).comp ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) otherIdx).comp
        (continuous_fst.comp continuous_snd)))).mul
      ((continuous_radBump R).comp (continuous_snd.comp continuous_snd))
  have haEff_cont : Continuous aEff := (continuous_const.sub hgate_cont).add (hgate_cont.mul continuous_const)
  let setCoord (u : Euc 2) (val : ℝ) : Euc 2 :=
    WithLp.toLp 2 ![if idx = 0 then val else u 0, if idx = 0 then u 1 else val]
  have hset_other : ∀ u val, (setCoord u val) otherIdx = u otherIdx := fun u val => by
    fin_cases idx <;> simp [setCoord, otherIdx]
  have hset_idx : ∀ u val, (setCoord u val) idx = val := fun u val => by
    fin_cases idx <;> simp [setCoord]
  have hset_id : ∀ u, setCoord u (u idx) = u := fun u => by
    ext i; fin_cases idx <;> fin_cases i <;> simp [setCoord]
  let fwd : unitInterval × (Euc 2 × Euc 2) → Euc 2 × Euc 2 := fun p =>
    (setCoord p.2.1 (plScale1D R r (aEff p) (p.2.1 idx)), p.2.2)
  let bwd : unitInterval × (Euc 2 × Euc 2) → Euc 2 × Euc 2 := fun p =>
    (setCoord p.2.1 (plScale1D R (aEff p * r) (aEff p)⁻¹ (p.2.1 idx)), p.2.2)
  have hgate_set : ∀ t u v val, gate (t, (setCoord u val, v)) = gate (t, (u, v)) := fun t u v val => by
    simp only [gate, hset_other]
  have haEff_set : ∀ t u v val, aEff (t, (setCoord u val, v)) = aEff (t, (u, v)) := fun t u v val => by
    simp only [aEff, hgate_set]
  have hcont_fwd_val : Continuous (fun p : unitInterval × (Euc 2 × Euc 2) =>
      plScale1D R r (aEff p) (p.2.1 idx)) :=
    continuousOn_plScale1D.comp_continuous
      ((continuous_const.prodMk haEff_cont).prodMk
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) idx).comp (continuous_fst.comp continuous_snd)))
      (fun p => ⟨hr0, hrR, haEff_pos p, haEff_r_lt p⟩)
  have hcont_bwd_val : Continuous (fun p : unitInterval × (Euc 2 × Euc 2) =>
      plScale1D R (aEff p * r) (aEff p)⁻¹ (p.2.1 idx)) :=
    continuousOn_plScale1D.comp_continuous
      (((haEff_cont.mul continuous_const).prodMk (haEff_cont.inv₀ fun p => (haEff_pos p).ne')).prodMk
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) idx).comp (continuous_fst.comp continuous_snd)))
      (fun p => ⟨mul_pos (haEff_pos p) hr0, haEff_r_lt p, inv_pos.mpr (haEff_pos p), by
        change (aEff p)⁻¹ * (aEff p * r) < R
        have hEq : (aEff p)⁻¹ * (aEff p * r) = r := by field_simp [(haEff_pos p).ne']
        rw [hEq]; exact hrR⟩)
  have hcont_set : ∀ f : unitInterval × (Euc 2 × Euc 2) → ℝ, Continuous f →
      Continuous (fun p => (setCoord p.2.1 (f p), p.2.2)) := fun f hf => by
    refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).prodMk (continuous_snd.comp continuous_snd)
    fin_cases i
    · by_cases h0 : idx = 0
      · simpa [setCoord, h0] using hf
      · convert (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp (continuous_fst.comp continuous_snd) using 1
        funext p; simp [h0]
    · by_cases h0 : idx = 0
      · convert (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp (continuous_fst.comp continuous_snd) using 1
        funext p; simp [h0]
      · simpa [setCoord, h0] using hf
  exact
    { homeo := fun t =>
        { toFun := fun p => fwd (t, p)
          invFun := fun p => bwd (t, p)
          left_inv := fun ⟨u, v⟩ => Prod.ext (by
            change setCoord (setCoord u (plScale1D R r (aEff (t, (u, v))) (u idx)))
              (plScale1D R (aEff (t, (setCoord u _, v)) * r) (aEff (t, (setCoord u _, v)))⁻¹
                ((setCoord u (plScale1D R r (aEff (t, (u, v))) (u idx))) idx)) = u
            rw [haEff_set, hset_idx, plScale1D_inv_left hr0 hrR (haEff_pos _) (haEff_r_lt _)]
            ext i; fin_cases idx <;> fin_cases i <;> simp [setCoord]) rfl
          right_inv := fun ⟨u, v⟩ => Prod.ext (by
            change setCoord (setCoord u (plScale1D R (aEff (t, (u, v)) * r) (aEff (t, (u, v)))⁻¹ (u idx)))
              (plScale1D R r (aEff (t, (setCoord u _, v)))
                ((setCoord u (plScale1D R (aEff (t, (u, v)) * r) (aEff (t, (u, v)))⁻¹ (u idx))) idx)) = u
            rw [haEff_set, hset_idx]
            have hinv := plScale1D_inv_left (mul_pos (haEff_pos (t, (u, v))) hr0) (haEff_r_lt (t, (u, v)))
              (inv_pos.mpr (haEff_pos (t, (u, v)))) (by
                have : (aEff (t, (u, v)))⁻¹ * (aEff (t, (u, v)) * r) = r := by field_simp [(haEff_pos _).ne']
                rwa [this]) (x := u idx)
            have hmul : (aEff (t, (u, v)))⁻¹ * (aEff (t, (u, v)) * r) = r := by field_simp [(haEff_pos _).ne']
            rw [hmul, inv_inv] at hinv; rw [hinv]
            ext i; fin_cases idx <;> fin_cases i <;> simp [setCoord]) rfl
          continuous_toFun := (hcont_set _ hcont_fwd_val).comp (continuous_const.prodMk continuous_id)
          continuous_invFun := (hcont_set _ hcont_bwd_val).comp (continuous_const.prodMk continuous_id) }
      homeo_zero := Homeomorph.ext fun ⟨u, v⟩ => Prod.ext (by
        have hg0 : gate (0, (u, v)) = 0 := by change (0 : ℝ) * _ * _ = 0; ring
        have ha0 : aEff (0, (u, v)) = 1 := by simp [aEff, hg0]
        change setCoord u (plScale1D R r (aEff (0, (u, v))) (u idx)) = u
        rw [ha0, plScale1D_one R r (u idx) hrR, hset_id]) rfl
      continuous_fwd := hcont_set _ hcont_fwd_val
      continuous_bwd := hcont_set _ hcont_bwd_val }

lemma compactScaleFirstCoordIsotopy_apply_zero (R a : ℝ) (hR : 0 < R) (ha : 0 < a)
    (t : unitInterval) (u v : Euc 2) :
    (compactScaleFirstCoordIsotopy R a hR ha 0).homeo t (u, v) =
      (WithLp.toLp 2 ![plScale1D R (min (R / 2) (R / (2 * a)))
          ((1 - t.1 * radBump R (u 1) * radBump R v) +
            (t.1 * radBump R (u 1) * radBump R v) * a) (u 0), u 1], v) := rfl

lemma compactScaleFirstCoordIsotopy_apply_one (R a : ℝ) (hR : 0 < R) (ha : 0 < a)
    (t : unitInterval) (u v : Euc 2) :
    (compactScaleFirstCoordIsotopy R a hR ha 1).homeo t (u, v) =
      (WithLp.toLp 2 ![u 0, plScale1D R (min (R / 2) (R / (2 * a)))
          ((1 - t.1 * radBump R (u 0) * radBump R v) +
            (t.1 * radBump R (u 0) * radBump R v) * a) (u 1)], v) := rfl

/-- **Compactly Supported 1D Horizontal Shear Isotopy on the First Factor of `Euc 2 × Euc 2`**:
Built via `globalIsotopyOfFiberHalfContraction` with parameter `(u₁, v) ∈ ℝ × Euc 2` and fiber
`u₀ ∈ ℝ`! Fixes `{R ≤ ‖u‖ ∨ R ≤ ‖v‖}`, fixes `u₁` and `v` identically, fixes `(0, v)`, and shifts
`u₀ ↦ u₀ + c_sh * u₁` on `{|u₀| ≤ R/4 ∧ |u₁| ≤ R₁/2 ∧ ‖v‖ ≤ R/4}`! -/
def compactHorizShearFirstIsotopy (R c_sh : ℝ) (hR : 0 < R) : GlobalIsotopy (Euc 2 × Euc 2) := by
  let R₀ : ℝ := R / 2
  have hR0_pos : 0 < R₀ := by dsimp only [R₀]; positivity
  let R₁ : ℝ := min (R / 2) (R₀ / (8 * (|c_sh| + 1)))
  have hR1_pos : 0 < R₁ := lt_min (by positivity) (div_pos hR0_pos (by positivity))
  let ψ : (ℝ × Euc 2) × ℝ → ℝ := fun q =>
    radBump R₀ q.2 * radBump R₁ q.1.1 * radBump R₀ q.1.2 * (c_sh * q.1.1)
  have hψ_cont : Continuous ψ :=
    ((((continuous_radBump R₀).comp continuous_snd).mul
      ((continuous_radBump R₁).comp (continuous_fst.comp continuous_fst))).mul
      ((continuous_radBump R₀).comp (continuous_snd.comp continuous_fst))).mul
      (continuous_const.mul (continuous_fst.comp continuous_fst))
  have hψ_lip : ∀ (p : ℝ × Euc 2) (x y : ℝ), ‖ψ (p, x) - ψ (p, y)‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    rintro ⟨u₁, v⟩ x y
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hu₁ : R₁ ≤ |u₁|
    · have hb0 : radBump R₁ u₁ = 0 := radBump_eq_zero hR1_pos (by simpa [Real.norm_eq_abs] using hu₁)
      simp only [ψ, hb0, mul_zero, zero_mul, sub_self, abs_zero]
      exact mul_nonneg (by norm_num) (abs_nonneg _)
    · push Not at hu₁
      dsimp only [ψ]
      have hfac : radBump R₀ x * radBump R₁ u₁ * radBump R₀ v * (c_sh * u₁) -
          radBump R₀ y * radBump R₁ u₁ * radBump R₀ v * (c_sh * u₁) =
          (radBump R₀ x - radBump R₀ y) * (radBump R₁ u₁ * radBump R₀ v * (c_sh * u₁)) := by ring
      rw [hfac, abs_mul]
      have hlip_b : |radBump R₀ x - radBump R₀ y| ≤ (2 / R₀) * |x - y| := by
        simpa [Real.norm_eq_abs] using radBump_lip hR0_pos x y
      have hcoeff : |radBump R₁ u₁ * radBump R₀ v * (c_sh * u₁)| ≤ |c_sh| * R₁ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (radBump_nonneg R₁ u₁),
          abs_of_nonneg (radBump_nonneg R₀ v)]
        have h1 : radBump R₁ u₁ * radBump R₀ v ≤ 1 := by
          nlinarith [radBump_nonneg R₁ u₁, radBump_le_one R₁ u₁, radBump_nonneg R₀ v, radBump_le_one R₀ v]
        have h2 : |c_sh| * |u₁| ≤ |c_sh| * R₁ := mul_le_mul_of_nonneg_left hu₁.le (abs_nonneg _)
        calc radBump R₁ u₁ * radBump R₀ v * (|c_sh| * |u₁|)
            ≤ 1 * (|c_sh| * R₁) := mul_le_mul h1 h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
          _ = |c_sh| * R₁ := one_mul _
      have hprod : (2 / R₀) * (|c_sh| * R₁) ≤ 1 / 2 := by
        have hR1_le : R₁ ≤ R₀ / (8 * (|c_sh| + 1)) := min_le_right _ _
        have hmul : R₁ * (8 * (|c_sh| + 1)) ≤ R₀ := (le_div_iff₀ (by positivity)).mp hR1_le
        have hEq : (2 / R₀) * (|c_sh| * R₁) = (2 * |c_sh| * R₁) / R₀ := by ring
        rw [hEq, div_le_iff₀ hR0_pos]
        nlinarith [abs_nonneg c_sh, hR1_pos]
      calc |radBump R₀ x - radBump R₀ y| * |radBump R₁ u₁ * radBump R₀ v * (c_sh * u₁)|
          ≤ ((2 / R₀) * |x - y|) * (|c_sh| * R₁) :=
            mul_le_mul hlip_b hcoeff (abs_nonneg _) (mul_nonneg (div_nonneg zero_le_two hR0_pos.le) (abs_nonneg _))
        _ = ((2 / R₀) * (|c_sh| * R₁)) * |x - y| := by ring
        _ ≤ (1 / 2 : ℝ) * |x - y| := mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
  let e : ((ℝ × Euc 2) × ℝ) ≃ₜ (Euc 2 × Euc 2) :=
    { toFun := fun q => (WithLp.toLp 2 ![q.2, q.1.1], q.1.2)
      invFun := fun p => ((p.1 1, p.2), p.1 0)
      left_inv := fun ⟨⟨u₁, v⟩, u₀⟩ => rfl
      right_inv := fun ⟨u, v⟩ => Prod.ext (by ext i; fin_cases i <;> rfl) rfl
      continuous_toFun :=
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
          fin_cases i
          · exact continuous_snd
          · exact continuous_fst.comp continuous_fst)).prodMk (continuous_snd.comp continuous_fst)
      continuous_invFun :=
        (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_fst).prodMk continuous_snd).prodMk
          ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_fst) }
  exact (globalIsotopyOfFiberHalfContraction ψ hψ_cont hψ_lip).conj e

lemma compactHorizShearFirstIsotopy_apply (R c_sh : ℝ) (hR : 0 < R)
    (t : unitInterval) (u v : Euc 2) :
    (compactHorizShearFirstIsotopy R c_sh hR).homeo t (u, v) =
      (WithLp.toLp 2 ![u 0 + t.1 * (radBump (R / 2) (u 0) *
          radBump (min (R / 2) ((R / 2) / (8 * (|c_sh| + 1)))) (u 1) *
          radBump (R / 2) v * (c_sh * u 1)), u 1], v) := rfl

/-- **Compactly Supported `GL(2, ℝ)` Isotopy on the First Factor of `Euc 2 × Euc 2`**:
For EVERY invertible linear map `A : Euc 2 ≃L[ℝ] Euc 2` and EVERY radius `R > 0`, constructs a
`GlobalIsotopy (Euc 2 × Euc 2)`, `r₀ > 0`, and `s : Bool` such that:
1. `H` fixes `{(u, v) | R ≤ ‖u‖ ∨ R ≤ ‖v‖}` pointwise for all `t`,
2. `H` fixes `v` identically and fixes `(0, v)` pointwise (preserving `{u = 0}` and `{v = 0}`!),
3. For all `‖u‖ ≤ r₀` and `‖v‖ ≤ r₀`: `H.homeo 1 (A u, v) = (diagSign2 s u, v)`! -/
theorem exists_compact_gl2_first_isotopy
    (A : Euc 2 ≃L[ℝ] Euc 2) {R : ℝ} (hR : 0 < R) :
    ∃ (H : GlobalIsotopy (Euc 2 × Euc 2)) (r₀ : ℝ) (s : Bool),
      0 < r₀ ∧ r₀ ≤ R / 4 ∧
      (∀ t (p : Euc 2 × Euc 2), (R ≤ ‖p.1‖ ∨ R ≤ ‖p.2‖) → H.homeo t p = p) ∧
      (∀ t (p : Euc 2 × Euc 2), (H.homeo t p).2 = p.2) ∧
      (∀ t (v : Euc 2), H.homeo t (0, v) = (0, v)) ∧
      (∀ (u v : Euc 2), ‖u‖ ≤ r₀ → ‖v‖ ≤ r₀ → H.homeo 1 (A u, v) = (diagSign2 s u, v)) := by
  let e₀ : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e₁ : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), 1]
  let v₀ : Euc 2 := A e₀
  let v₁ : Euc 2 := A e₁
  have hv0_ne : v₀ ≠ 0 := fun h0 => by
    have := A.injective (h0.trans (map_zero A).symm)
    have h1 := congrArg (fun x : Euc 2 => x 0) this
    norm_num [e₀] at h1
  let d₀ : ℝ := ‖v₀‖
  have hd0_pos : 0 < d₀ := norm_pos_iff.mpr hv0_ne
  let z₀ : ℂ := ⟨v₀ 0, v₀ 1⟩
  have hz0_norm : ‖z₀‖ = d₀ := by
    have hsq : ‖z₀‖ ^ 2 = d₀ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [z₀, Real.norm_eq_abs, sq_abs]; ring
    nlinarith [norm_nonneg z₀, hd0_pos]
  let θ : ℝ := -Complex.arg z₀
  have hcos : Real.cos θ = v₀ 0 / d₀ := by
    dsimp only [θ]; rw [Real.cos_neg, Complex.cos_arg (by
      intro h; exact hv0_ne (by ext i; fin_cases i <;> [exact congrArg Complex.re h; exact congrArg Complex.im h]))]
    simp [z₀, hz0_norm]
  have hsin : Real.sin θ = -(v₀ 1 / d₀) := by
    dsimp only [θ]; rw [Real.sin_neg, Complex.sin_arg]; simp [z₀, hz0_norm]
  have hrot_v0 : rot2 θ v₀ = WithLp.toLp 2 ![d₀, (0 : ℝ)] := by
    have hsq : v₀ 0 ^ 2 + v₀ 1 ^ 2 = d₀ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    ext i; fin_cases i
    · change Real.cos θ * v₀ 0 - Real.sin θ * v₀ 1 = d₀
      rw [hcos, hsin]; field_simp [hd0_pos.ne']; linarith
    · change Real.sin θ * v₀ 0 + Real.cos θ * v₀ 1 = 0
      rw [hcos, hsin]; field_simp [hd0_pos.ne']; ring
  let w₁ : Euc 2 := rot2 θ v₁
  have hw1_ne : w₁ 1 ≠ 0 := by
    intro h0
    have hlin : rot2 θ (A (WithLp.toLp 2 ![-(w₁ 0 / d₀), (1 : ℝ)])) = 0 := by
      have hdecomp : WithLp.toLp 2 ![-(w₁ 0 / d₀), (1 : ℝ)] = (-(w₁ 0 / d₀)) • e₀ + (1 : ℝ) • e₁ := by
        ext i; fin_cases i <;> simp [e₀, e₁]
      rw [hdecomp, map_add, map_smul, map_smul, one_smul]
      have hrot_lin : ∀ (c : ℝ) (a b : Euc 2), rot2 θ (c • a + b) = c • rot2 θ a + rot2 θ b := fun c a b => by
        ext i; fin_cases i <;> simp [rot2] <;> ring
      rw [hrot_lin, hrot_v0]
      ext i; fin_cases i
      · change -(w₁ 0 / d₀) * d₀ + w₁ 0 = 0; field_simp [hd0_pos.ne']; ring
      · change -(w₁ 0 / d₀) * 0 + w₁ 1 = 0; linarith
    have hA0 : A (WithLp.toLp 2 ![-(w₁ 0 / d₀), (1 : ℝ)]) = 0 := by
      have h := norm_rot2 θ (A (WithLp.toLp 2 ![-(w₁ 0 / d₀), (1 : ℝ)]))
      rw [hlin, norm_zero] at h
      exact norm_eq_zero.mp h.symm
    have heq := A.injective (hA0.trans (map_zero A).symm)
    have h1 := congrArg (fun x : Euc 2 => x 1) heq
    norm_num at h1
  let s : Bool := decide (w₁ 1 < 0)
  let θ' : ℝ := if s then θ + Real.pi else θ
  let u₀' : Euc 2 := rot2 θ' v₀
  let u₁' : Euc 2 := rot2 θ' v₁
  have hu0' : u₀' = WithLp.toLp 2 ![if s then -d₀ else d₀, (0 : ℝ)] := by
    dsimp only [u₀', θ']
    by_cases hs : s = true
    · rw [hs, ite_eq_left rfl, ite_eq_left rfl, add_comm, ← rot2_add, hrot_v0]
      ext i; fin_cases i <;> simp [rot2, Real.cos_pi, Real.sin_pi]
    · have hsf : s = false := Bool.eq_false_iff.mpr hs
      rw [hsf]; simpa using hrot_v0
  have hu1'_1_pos : 0 < u₁' 1 := by
    dsimp only [u₁', θ']
    by_cases hneg : w₁ 1 < 0
    · have hs : s = true := by simp [s, hneg]
      rw [hs, ite_eq_left rfl, add_comm, ← rot2_add]
      change Real.sin Real.pi * w₁ 0 + Real.cos Real.pi * w₁ 1 > 0
      rw [Real.sin_pi, Real.cos_pi]; linarith
    · have hs : s = false := by simp [s, hneg]
      rw [hs]; exact lt_of_le_of_ne (le_of_not_gt hneg) hw1_ne.symm
  let d₁ : ℝ := u₁' 1
  have hd1_pos : 0 < d₁ := hu1'_1_pos
  let c_sh : ℝ := -(u₁' 0 / d₁)
  have hrot'_A : ∀ u : Euc 2,
      rot2 θ' (A u) = WithLp.toLp 2 ![(if s then -d₀ else d₀) * u 0 + u₁' 0 * u 1, d₁ * u 1] := by
    intro u
    have hu_dec : u = u 0 • e₀ + u 1 • e₁ := by ext i; fin_cases i <;> simp [e₀, e₁]
    have hAu : A u = u 0 • v₀ + u 1 • v₁ := by conv_lhs => rw [hu_dec]; rw [map_add, map_smul, map_smul]
    have hrot_lin : ∀ (c₁ c₂ : ℝ) (z₁ z₂ : Euc 2),
        rot2 θ' (c₁ • z₁ + c₂ • z₂) = c₁ • rot2 θ' z₁ + c₂ • rot2 θ' z₂ := fun c₁ c₂ z₁ z₂ => by
      ext i; fin_cases i
      · change Real.cos θ' * (c₁ * z₁ 0 + c₂ * z₂ 0) - Real.sin θ' * (c₁ * z₁ 1 + c₂ * z₂ 1) =
          c₁ * (Real.cos θ' * z₁ 0 - Real.sin θ' * z₁ 1) + c₂ * (Real.cos θ' * z₂ 0 - Real.sin θ' * z₂ 1); ring
      · change Real.sin θ' * (c₁ * z₁ 0 + c₂ * z₂ 0) + Real.cos θ' * (c₁ * z₁ 1 + c₂ * z₂ 1) =
          c₁ * (Real.sin θ' * z₁ 0 + Real.cos θ' * z₁ 1) + c₂ * (Real.sin θ' * z₂ 0 + Real.cos θ' * z₂ 1); ring
    rw [hAu, hrot_lin]
    change u 0 • u₀' + u 1 • u₁' = _
    rw [hu0']
    ext i; fin_cases i
    · change u 0 * (if s then -d₀ else d₀) + u 1 * u₁' 0 =
        (if s then -d₀ else d₀) * u 0 + u₁' 0 * u 1; ring
    · change u 0 * 0 + u 1 * u₁' 1 = d₁ * u 1; ring
  let R_sc : ℝ := R / 2
  have hRsc : 0 < R_sc := by dsimp only [R_sc]; positivity
  let H₁ : GlobalIsotopy (Euc 2 × Euc 2) := compactRotFirstIsotopy R θ'
  let H₂ : GlobalIsotopy (Euc 2 × Euc 2) := compactHorizShearFirstIsotopy R c_sh hR
  let H₃ : GlobalIsotopy (Euc 2 × Euc 2) := compactScaleFirstCoordIsotopy R_sc d₀⁻¹ hRsc (inv_pos.mpr hd0_pos) 0
  let H₄ : GlobalIsotopy (Euc 2 × Euc 2) := compactScaleFirstCoordIsotopy R_sc d₁⁻¹ hRsc (inv_pos.mpr hd1_pos) 1
  let H : GlobalIsotopy (Euc 2 × Euc 2) := H₄.comp (H₃.comp (H₂.comp H₁))
  -- Check each factor fixes `R ≤ ‖p.1‖ ∨ R ≤ ‖p.2‖`, preserves `p.2`, and fixes `(0, v)`:
  have hH1_out : ∀ t (p : Euc 2 × Euc 2), (R ≤ ‖p.1‖ ∨ R ≤ ‖p.2‖) → H₁.homeo t p = p := fun t p hp => by
    apply Prod.ext
    · change rot2 (t.1 * radBump R p.1 * radBump R p.2 * θ') p.1 = p.1
      rcases hp with h1 | h2
      · rw [radBump_eq_zero hR h1]; simp [rot2_zero]
      · rw [radBump_eq_zero hR h2]; simp [rot2_zero]
    · rfl
  have hnorm_half : ∀ u : Euc 2, R ≤ ‖u‖ → R_sc ≤ |u 0| ∨ R_sc ≤ |u 1| := fun u hu => by
    by_contra hnot; push Not at hnot
    have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have ha : u 0 ^ 2 < R_sc ^ 2 := by nlinarith [abs_lt.mp hnot.1]
    have hb : u 1 ^ 2 < R_sc ^ 2 := by nlinarith [abs_lt.mp hnot.2]
    dsimp only [R_sc] at ha hb; nlinarith
  have hH2_out : ∀ t (p : Euc 2 × Euc 2), (R ≤ ‖p.1‖ ∨ R ≤ ‖p.2‖) → H₂.homeo t p = p := fun t p hp => by
    let R₀ : ℝ := R / 2
    have hR0 : 0 < R₀ := by dsimp only [R₀]; positivity
    let R₁ : ℝ := min (R / 2) (R₀ / (8 * (|c_sh| + 1)))
    have hR1 : 0 < R₁ := lt_min (by positivity) (div_pos hR0 (by positivity))
    have hR1_le : R₁ ≤ R / 2 := min_le_left _ _
    apply Prod.ext
    · ext i; fin_cases i
      · change p.1 0 + t.1 * (radBump R₀ (p.1 0) * radBump R₁ (p.1 1) * radBump R₀ p.2 * (c_sh * p.1 1)) = p.1 0
        rcases hp with h1 | h2
        · rcases hnorm_half p.1 h1 with hx0 | hx1
          · rw [radBump_eq_zero hR0 (by simpa [Real.norm_eq_abs] using hx0)]; ring
          · rw [radBump_eq_zero hR1 (by simpa [Real.norm_eq_abs] using hR1_le.trans hx1)]; ring
        · rw [radBump_eq_zero hR0 (x := p.2) (by dsimp only [R₀]; linarith [hR])]; ring
      · rfl
    · rfl
  have hHscale_out : ∀ (a : ℝ) (ha : 0 < a) (idx : Fin 2) (t : unitInterval) (p : Euc 2 × Euc 2),
      (R ≤ ‖p.1‖ ∨ R ≤ ‖p.2‖) → (compactScaleFirstCoordIsotopy R_sc a hRsc ha idx).homeo t p = p := by
    intro a ha idx t ⟨u, v⟩ hp
    let r : ℝ := min (R_sc / 2) (R_sc / (2 * a))
    have hrR : r < R_sc := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    fin_cases idx
    · change (compactScaleFirstCoordIsotopy R_sc a hRsc ha 0).homeo t (u, v) = (u, v)
      rw [compactScaleFirstCoordIsotopy_apply_zero]
      apply Prod.ext
      · ext i; fin_cases i
        · change plScale1D R_sc r _ (u 0) = u 0
          rcases hp with hu | hv
          · rcases hnorm_half u hu with hx0 | hx1
            · exact plScale1D_of_ge R_sc r _ (u 0) hrR hx0
            · have hg : t.1 * radBump R_sc (u 1) * radBump R_sc v = 0 := by
                rw [radBump_eq_zero hRsc (by simpa [Real.norm_eq_abs] using hx1)]; ring
              have ha1 : (1 - t.1 * radBump R_sc (u 1) * radBump R_sc v) +
                  (t.1 * radBump R_sc (u 1) * radBump R_sc v) * a = 1 := by rw [hg]; ring
              rw [ha1]; exact plScale1D_one R_sc r (u 0) hrR
          · have hv_sc : R_sc ≤ ‖v‖ := by dsimp only [R_sc]; linarith
            have hg : t.1 * radBump R_sc (u 1) * radBump R_sc v = 0 := by
              rw [radBump_eq_zero hRsc hv_sc, mul_zero]
            have ha1 : (1 - t.1 * radBump R_sc (u 1) * radBump R_sc v) +
                (t.1 * radBump R_sc (u 1) * radBump R_sc v) * a = 1 := by rw [hg]; ring
            rw [ha1]; exact plScale1D_one R_sc r (u 0) hrR
        · rfl
      · rfl
    · change (compactScaleFirstCoordIsotopy R_sc a hRsc ha 1).homeo t (u, v) = (u, v)
      rw [compactScaleFirstCoordIsotopy_apply_one]
      apply Prod.ext
      · ext i; fin_cases i
        · rfl
        · change plScale1D R_sc r _ (u 1) = u 1
          rcases hp with hu | hv
          · rcases hnorm_half u hu with hx0 | hx1
            · have hg : t.1 * radBump R_sc (u 0) * radBump R_sc v = 0 := by
                rw [radBump_eq_zero hRsc (by simpa [Real.norm_eq_abs] using hx0)]; ring
              have ha1 : (1 - t.1 * radBump R_sc (u 0) * radBump R_sc v) +
                  (t.1 * radBump R_sc (u 0) * radBump R_sc v) * a = 1 := by rw [hg]; ring
              rw [ha1]; exact plScale1D_one R_sc r (u 1) hrR
            · exact plScale1D_of_ge R_sc r _ (u 1) hrR hx1
          · have hv_sc : R_sc ≤ ‖v‖ := by dsimp only [R_sc]; linarith
            have hg : t.1 * radBump R_sc (u 0) * radBump R_sc v = 0 := by
              rw [radBump_eq_zero hRsc hv_sc, mul_zero]
            have ha1 : (1 - t.1 * radBump R_sc (u 0) * radBump R_sc v) +
                (t.1 * radBump R_sc (u 0) * radBump R_sc v) * a = 1 := by rw [hg]; ring
            rw [ha1]; exact plScale1D_one R_sc r (u 1) hrR
      · rfl
  have hH1_zero : ∀ t v, H₁.homeo t (0, v) = (0, v) := fun t v => Prod.ext (rot2_zero_vec _) rfl
  have hH2_zero : ∀ t v, H₂.homeo t (0, v) = (0, v) := fun t v => Prod.ext (by
    ext i; fin_cases i
    · change (0 : ℝ) + t.1 * (radBump (R / 2) (0 : ℝ) * radBump _ (0 : ℝ) * radBump _ v * (c_sh * 0)) = 0; ring
    · rfl) rfl
  have hHscale_zero : ∀ (a : ℝ) (ha : 0 < a) (idx : Fin 2) (t : unitInterval) (v : Euc 2),
      (compactScaleFirstCoordIsotopy R_sc a hRsc ha idx).homeo t (0, v) = (0, v) := by
    intro a ha idx t v
    let r : ℝ := min (R_sc / 2) (R_sc / (2 * a))
    have hr0 : 0 < r := lt_min (by positivity) (by positivity)
    fin_cases idx
    · change (compactScaleFirstCoordIsotopy R_sc a hRsc ha 0).homeo t (0, v) = (0, v)
      rw [compactScaleFirstCoordIsotopy_apply_zero]
      apply Prod.ext
      · ext i; fin_cases i
        · change plScale1D R_sc r _ (0 : ℝ) = 0
          exact plScale1D_zero R_sc r _ hr0
        · rfl
      · rfl
    · change (compactScaleFirstCoordIsotopy R_sc a hRsc ha 1).homeo t (0, v) = (0, v)
      rw [compactScaleFirstCoordIsotopy_apply_one]
      apply Prod.ext
      · ext i; fin_cases i
        · rfl
        · change plScale1D R_sc r _ (0 : ℝ) = 0
          exact plScale1D_zero R_sc r _ hr0
      · rfl
  -- Choose `r₀ > 0` small enough that all intermediate coordinates sit inside the active regions!
  let R₁ : ℝ := min (R / 2) ((R / 2) / (8 * (|c_sh| + 1)))
  have hR1 : 0 < R₁ := lt_min (by positivity) (div_pos (by positivity) (by positivity))
  let r₃ : ℝ := min (R_sc / 2) (R_sc / (2 * d₀⁻¹))
  let r₄ : ℝ := min (R_sc / 2) (R_sc / (2 * d₁⁻¹))
  have hr₃ : 0 < r₃ := lt_min (by positivity) (by positivity)
  have hr₄ : 0 < r₄ := lt_min (by positivity) (by positivity)
  let M_A : ℝ := max (‖(A : Euc 2 →L[ℝ] Euc 2)‖ + 1) (max (d₀ + |u₁' 0| + d₁ + 1) 1)
  have hMA_pos : 0 < M_A := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  let r₀ : ℝ := min (R / 4) (min (R₁ / (4 * M_A)) (min (r₃ / (4 * M_A)) (min (r₄ / (4 * M_A)) (R_sc / (4 * M_A)))))
  have hr₀_pos : 0 < r₀ := by
    dsimp only [r₀]
    exact lt_min (by positivity) (lt_min (div_pos hR1 (by positivity))
      (lt_min (div_pos hr₃ (by positivity)) (lt_min (div_pos hr₄ (by positivity)) (div_pos hRsc (by positivity)))))
  refine ⟨H, r₀, s, hr₀_pos, min_le_left _ _, ?_, ?_, ?_, ?_⟩
  · intro t p hp
    simp only [H, GlobalIsotopy.comp_apply]
    rw [hH1_out t p hp, hH2_out t p hp, hHscale_out d₀⁻¹ (inv_pos.mpr hd0_pos) 0 t p hp,
      hHscale_out d₁⁻¹ (inv_pos.mpr hd1_pos) 1 t p hp]
  · intro t p; rfl
  · intro t v
    simp only [H, GlobalIsotopy.comp_apply]
    rw [hH1_zero, hH2_zero, hHscale_zero d₀⁻¹ (inv_pos.mpr hd0_pos) 0 t v,
      hHscale_zero d₁⁻¹ (inv_pos.mpr hd1_pos) 1 t v]
  · intro u v hu hv
    have hr_R1 : r₀ ≤ R₁ / (4 * M_A) := (min_le_right _ _).trans (min_le_left _ _)
    have hr_r3 : r₀ ≤ r₃ / (4 * M_A) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hr_r4 : r₀ ≤ r₄ / (4 * M_A) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hr_Rsc : r₀ ≤ R_sc / (4 * M_A) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hMA_ge1 : 1 ≤ M_A := le_trans (le_max_right _ _) (le_max_right _ _)
    have hMA_op : ‖(A : Euc 2 →L[ℝ] Euc 2)‖ ≤ M_A := by
      have := le_max_left (‖(A : Euc 2 →L[ℝ] Euc 2)‖ + 1) (max (d₀ + |u₁' 0| + d₁ + 1) 1)
      dsimp only [M_A]; linarith
    have hMA_sum : d₀ + |u₁' 0| + d₁ ≤ M_A := by
      have := le_trans (le_max_left (d₀ + |u₁' 0| + d₁ + 1) 1) (le_max_right (‖(A : Euc 2 →L[ℝ] Euc 2)‖ + 1) _)
      dsimp only [M_A]; linarith
    have hu0 : |u 0| ≤ r₀ := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u (0 : Fin 2)).trans hu
    have hu1 : |u 1| ≤ r₀ := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u (1 : Fin 2)).trans hu
    have hMr_Rsc : M_A * r₀ ≤ R_sc / 4 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M_A)).mp hr_Rsc; linarith
    have hMr_R1 : M_A * r₀ ≤ R₁ / 4 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M_A)).mp hr_R1; linarith
    have hMr_r3 : M_A * r₀ ≤ r₃ / 4 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M_A)).mp hr_r3; linarith
    have hMr_r4 : M_A * r₀ ≤ r₄ / 4 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M_A)).mp hr_r4; linarith
    have hAu_le : ‖A u‖ ≤ R / 2 := by
      have h1 : ‖A u‖ ≤ ‖(A : Euc 2 →L[ℝ] Euc 2)‖ * ‖u‖ := A.toContinuousLinearMap.le_opNorm u
      have h2 : ‖A u‖ ≤ M_A * r₀ := by nlinarith only [h1, hu, hMA_op, norm_nonneg u, norm_nonneg (A : Euc 2 →L[ℝ] Euc 2)]
      dsimp only [R_sc] at hMr_Rsc; linarith only [h2, hMr_Rsc, hR]
    have hv_le_Rsc2 : ‖v‖ ≤ R_sc / 2 := by nlinarith only [hv, hMA_ge1, hMr_Rsc, hr₀_pos]
    have hv_le_R2 : ‖v‖ ≤ R / 2 := by dsimp only [R_sc] at hv_le_Rsc2; linarith only [hv_le_Rsc2, hR]
    -- Step 1: `H₁` rotates `A u` by `θ'`:
    have h1_eq : H₁.homeo 1 (A u, v) =
        (WithLp.toLp 2 ![(if s then -d₀ else d₀) * u 0 + u₁' 0 * u 1, d₁ * u 1], v) := by
      apply Prod.ext
      · change rot2 ((1 : ℝ) * radBump R (A u) * radBump R v * θ') (A u) = _
        rw [radBump_eq_one hR hAu_le, radBump_eq_one hR hv_le_R2]
        simpa using hrot'_A u
      · rfl
    -- Step 2: `H₂` shears away `u₁' 0 * u 1`:
    have hcoord0_le : |(if s then -d₀ else d₀) * u 0 + u₁' 0 * u 1| ≤ R_sc / 2 := by
      have hd0_abs : |if s then -d₀ else d₀| = d₀ := by cases s <;> simp [abs_of_pos hd0_pos]
      have h1 : |(if s then -d₀ else d₀) * u 0 + u₁' 0 * u 1| ≤ (d₀ + |u₁' 0|) * r₀ := by
        calc |(if s then -d₀ else d₀) * u 0 + u₁' 0 * u 1|
            ≤ |(if s then -d₀ else d₀) * u 0| + |u₁' 0 * u 1| := abs_add_le _ _
          _ = d₀ * |u 0| + |u₁' 0| * |u 1| := by rw [abs_mul, abs_mul, hd0_abs]
          _ ≤ d₀ * r₀ + |u₁' 0| * r₀ := add_le_add (mul_le_mul_of_nonneg_left hu0 hd0_pos.le)
              (mul_le_mul_of_nonneg_left hu1 (abs_nonneg _))
          _ = (d₀ + |u₁' 0|) * r₀ := by ring
      nlinarith only [h1, hMA_sum, hMr_Rsc, hr₀_pos, hd1_pos, hRsc]
    have hcoord1_le_R1 : |d₁ * u 1| ≤ R₁ / 2 := by
      rw [abs_mul, abs_of_pos hd1_pos]
      nlinarith only [hu1, hr₀_pos, hMA_sum, hMr_R1, hd0_pos, hd1_pos, abs_nonneg (u₁' 0), hR1]
    have h2_eq : H₂.homeo 1
        (WithLp.toLp 2 ![(if s then -d₀ else d₀) * u 0 + u₁' 0 * u 1, d₁ * u 1], v) =
        (WithLp.toLp 2 ![(if s then -d₀ else d₀) * u 0, d₁ * u 1], v) := by
      apply Prod.ext
      · ext i; fin_cases i
        · change ((if s then -d₀ else d₀) * u 0 + u₁' 0 * u 1) +
            (1 : ℝ) * (radBump R_sc ((if s then -d₀ else d₀) * u 0 + u₁' 0 * u 1) *
              radBump R₁ (d₁ * u 1) * radBump R_sc v * (c_sh * (d₁ * u 1))) =
            (if s then -d₀ else d₀) * u 0
          rw [radBump_eq_one hRsc (by simpa [Real.norm_eq_abs] using hcoord0_le),
            radBump_eq_one hR1 (by simpa [Real.norm_eq_abs] using hcoord1_le_R1),
            radBump_eq_one hRsc hv_le_Rsc2]
          dsimp only [c_sh]; field_simp [hd1_pos.ne']; ring
        · rfl
      · rfl
    -- Step 3: `H₃` scales coordinate `0` by `d₀⁻¹`:
    have hd0u0_le : |(if s then -d₀ else d₀) * u 0| ≤ r₃ := by
      have hd0_abs : |if s then -d₀ else d₀| = d₀ := by cases s <;> simp [abs_of_pos hd0_pos]
      rw [abs_mul, hd0_abs]
      nlinarith only [hu0, hr₀_pos, hMA_sum, hMr_r3, hd0_pos, hd1_pos, abs_nonneg (u₁' 0), hr₃]
    have hd1u1_le_Rsc2 : |d₁ * u 1| ≤ R_sc / 2 :=
      hcoord1_le_R1.trans (by have : R₁ ≤ R_sc := min_le_left _ _; linarith only [this])
    have h3_eq : H₃.homeo 1 (WithLp.toLp 2 ![(if s then -d₀ else d₀) * u 0, d₁ * u 1], v) =
        (WithLp.toLp 2 ![if s then -u 0 else u 0, d₁ * u 1], v) := by
      dsimp only [H₃]
      rw [compactScaleFirstCoordIsotopy_apply_zero]
      apply Prod.ext
      · ext i; fin_cases i
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [radBump_eq_one hRsc (by simpa [Real.norm_eq_abs] using hd1u1_le_Rsc2),
            radBump_eq_one hRsc hv_le_Rsc2]
          have ha : (1 - ((1 : unitInterval) : ℝ) * 1 * 1) + ((1 : unitInterval) : ℝ) * 1 * 1 * d₀⁻¹ = d₀⁻¹ := by
            change (1 - (1 : ℝ) * 1 * 1) + (1 : ℝ) * 1 * 1 * d₀⁻¹ = d₀⁻¹; ring
          rw [ha]; unfold plScale1D; rw [ite_eq_left hd0u0_le]
          cases s <;> simp [inv_mul_cancel_left₀ hd0_pos.ne']
        · rfl
      · rfl
    -- Step 4: `H₄` scales coordinate `1` by `d₁⁻¹`:
    have hsu0_le_Rsc2 : |if s then -u 0 else u 0| ≤ R_sc / 2 := by
      have : |if s then -u 0 else u 0| = |u 0| := by cases s <;> simp
      rw [this]; nlinarith only [hu0, hr₀_pos, hMA_ge1, hMr_Rsc, hRsc]
    have hd1u1_le_r4 : |d₁ * u 1| ≤ r₄ := by
      rw [abs_mul, abs_of_pos hd1_pos]
      nlinarith only [hu1, hr₀_pos, hMA_sum, hMr_r4, hd0_pos, hd1_pos, abs_nonneg (u₁' 0), hr₄]
    have h4_eq : H₄.homeo 1 (WithLp.toLp 2 ![if s then -u 0 else u 0, d₁ * u 1], v) =
        (diagSign2 s u, v) := by
      dsimp only [H₄]
      rw [compactScaleFirstCoordIsotopy_apply_one]
      apply Prod.ext
      · ext i; fin_cases i
        · rfl
        · change plScale1D R_sc r₄
              ((1 - ((1 : unitInterval) : ℝ) * radBump R_sc (if s then -u 0 else u 0) * radBump R_sc v) +
                (((1 : unitInterval) : ℝ) * radBump R_sc (if s then -u 0 else u 0) * radBump R_sc v) * d₁⁻¹)
              (d₁ * u 1) = u 1
          rw [radBump_eq_one hRsc (by simpa [Real.norm_eq_abs] using hsu0_le_Rsc2),
            radBump_eq_one hRsc hv_le_Rsc2]
          have ha : (1 - ((1 : unitInterval) : ℝ) * 1 * 1) + ((1 : unitInterval) : ℝ) * 1 * 1 * d₁⁻¹ = d₁⁻¹ := by
            change (1 - (1 : ℝ) * 1 * 1) + (1 : ℝ) * 1 * 1 * d₁⁻¹ = d₁⁻¹; ring
          rw [ha]; unfold plScale1D; rw [ite_eq_left hd1u1_le_r4]
          field_simp [hd1_pos.ne']
      · rfl
    simp only [H, GlobalIsotopy.comp_apply]
    rw [h1_eq, h2_eq, h3_eq, h4_eq]

/-- Symmetric `GL(2, ℝ)` compact alignment isotopy on the SECOND factor of `Euc 2 × Euc 2`
(obtained immediately by conjugating `exists_compact_gl2_first_isotopy` with `Homeomorph.prodComm`)! -/
theorem exists_compact_gl2_second_isotopy
    (D : Euc 2 ≃L[ℝ] Euc 2) {R : ℝ} (hR : 0 < R) :
    ∃ (H : GlobalIsotopy (Euc 2 × Euc 2)) (r₀ : ℝ) (s : Bool),
      0 < r₀ ∧ r₀ ≤ R / 4 ∧
      (∀ t (p : Euc 2 × Euc 2), (R ≤ ‖p.1‖ ∨ R ≤ ‖p.2‖) → H.homeo t p = p) ∧
      (∀ t (p : Euc 2 × Euc 2), (H.homeo t p).1 = p.1) ∧
      (∀ t (u : Euc 2), H.homeo t (u, 0) = (u, 0)) ∧
      (∀ (u v : Euc 2), ‖u‖ ≤ r₀ → ‖v‖ ≤ r₀ → H.homeo 1 (u, D v) = (u, diagSign2 s v)) := by
  obtain ⟨H₁, r₀, s, hr₀, hr₀_le, hOut, hSnd, hZero, hAct⟩ := exists_compact_gl2_first_isotopy D hR
  let sw : (Euc 2 × Euc 2) ≃ₜ (Euc 2 × Euc 2) := Homeomorph.prodComm (Euc 2) (Euc 2)
  refine ⟨H₁.conj sw, r₀, s, hr₀, hr₀_le, ?_, ?_, ?_, ?_⟩
  · intro t ⟨u, v⟩ hp
    change sw (H₁.homeo t (v, u)) = (u, v)
    rw [hOut t (v, u) hp.symm]; rfl
  · intro t ⟨u, v⟩
    exact hSnd t (v, u)
  · intro t u
    change sw (H₁.homeo t (0, u)) = (u, 0)
    rw [hZero t u]; rfl
  · intro u v hu hv
    change sw (H₁.homeo 1 (D v, u)) = (u, diagSign2 s v)
    rw [hAct v u hv hu]; rfl

/-- **Compactly Supported Upper-Triangular Block Shear `(u, v) ↦ (u - B v, v)` on `Euc 2 × Euc 2`**:
Fixes `{R ≤ ‖u‖ ∨ R ≤ ‖v‖}` pointwise, fixes `v` identically and `{v = 0}` pointwise, and maps
`(u, v) ↦ (u - B v, v)` on `{‖u‖ ≤ R / 2 ∧ ‖v‖ ≤ R_v / 2}` via `globalIsotopyOfFiberHalfContraction`! -/
theorem exists_compact_block_shear_isotopy_4d
    (B : Euc 2 →L[ℝ] Euc 2) {R : ℝ} (hR : 0 < R) :
    ∃ (H : GlobalIsotopy (Euc 2 × Euc 2)) (r₀ : ℝ),
      0 < r₀ ∧ r₀ ≤ R / 4 ∧
      (∀ t (p : Euc 2 × Euc 2), (R ≤ ‖p.1‖ ∨ R ≤ ‖p.2‖) → H.homeo t p = p) ∧
      (∀ t (p : Euc 2 × Euc 2), (H.homeo t p).2 = p.2) ∧
      (∀ t (u : Euc 2), H.homeo t (u, 0) = (u, 0)) ∧
      (∀ (u v : Euc 2), ‖u‖ ≤ r₀ → ‖v‖ ≤ r₀ → H.homeo 1 (u, v) = (u - B v, v)) := by
  let R_v : ℝ := min R (R / (8 * (‖B‖ + 1)))
  have hRv_pos : 0 < R_v := lt_min hR (div_pos hR (by positivity))
  have hRv_le : R_v ≤ R := min_le_left _ _
  let ψ : Euc 2 × Euc 2 → Euc 2 := fun p => -(radBump R p.2 * radBump R_v p.1) • B p.1
  have hψ_cont : Continuous ψ :=
    ((((continuous_radBump R).comp continuous_snd).mul
      ((continuous_radBump R_v).comp continuous_fst)).neg).smul (B.continuous.comp continuous_fst)
  have hψ_lip : ∀ (v : Euc 2) (u₁ u₂ : Euc 2), ‖ψ (v, u₁) - ψ (v, u₂)‖ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖ := by
    intro v u₁ u₂
    by_cases hv : R_v ≤ ‖v‖
    · have hb0 : radBump R_v v = 0 := radBump_eq_zero hRv_pos hv
      simp only [ψ, hb0, mul_zero, neg_zero, zero_smul, sub_self, norm_zero]
      exact mul_nonneg (by norm_num) (norm_nonneg _)
    · push Not at hv
      have hsub : ψ (v, u₁) - ψ (v, u₂) = -((radBump R u₁ - radBump R u₂) * radBump R_v v) • B v := by
        dsimp only [ψ]; rw [← sub_smul]; congr 1; ring
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (radBump_nonneg R_v v)]
      have hlip_b := radBump_lip hR u₁ u₂
      have hBv : ‖B v‖ ≤ ‖B‖ * R_v :=
        (B.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv.le (norm_nonneg B))
      have hcoef : (2 / R) * (‖B‖ * R_v) ≤ 1 / 2 := by
        have hRv2 : R_v ≤ R / (8 * (‖B‖ + 1)) := min_le_right _ _
        have hmul : R_v * (8 * (‖B‖ + 1)) ≤ R := (le_div_iff₀ (by positivity)).mp hRv2
        have hEq : (2 / R) * (‖B‖ * R_v) = (2 * ‖B‖ * R_v) / R := by ring
        rw [hEq, div_le_iff₀ hR]; nlinarith [norm_nonneg B, hRv_pos]
      have h1 : |radBump R u₁ - radBump R u₂| * radBump R_v v ≤ (2 / R) * ‖u₁ - u₂‖ := by
        calc |radBump R u₁ - radBump R u₂| * radBump R_v v
            ≤ |radBump R u₁ - radBump R u₂| * 1 :=
              mul_le_mul_of_nonneg_left (radBump_le_one R_v v) (abs_nonneg _)
          _ = |radBump R u₁ - radBump R u₂| := mul_one _
          _ ≤ (2 / R) * ‖u₁ - u₂‖ := hlip_b
      calc |radBump R u₁ - radBump R u₂| * radBump R_v v * ‖B v‖
          ≤ ((2 / R) * ‖u₁ - u₂‖) * (‖B‖ * R_v) :=
            mul_le_mul h1 hBv (norm_nonneg _) (mul_nonneg (div_nonneg zero_le_two hR.le) (norm_nonneg _))
        _ = ((2 / R) * (‖B‖ * R_v)) * ‖u₁ - u₂‖ := by ring
        _ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
  let sw : (Euc 2 × Euc 2) ≃ₜ (Euc 2 × Euc 2) := Homeomorph.prodComm (Euc 2) (Euc 2)
  let H : GlobalIsotopy (Euc 2 × Euc 2) := (globalIsotopyOfFiberHalfContraction ψ hψ_cont hψ_lip).conj sw
  let r₀ : ℝ := min (R / 4) (R_v / 2)
  have hr₀ : 0 < r₀ := lt_min (by positivity) (by positivity)
  refine ⟨H, r₀, hr₀, min_le_left _ _, ?_, ?_, ?_, ?_⟩
  · intro t ⟨u, v⟩ hp
    change (u + t.1 • (-(radBump R u * radBump R_v v) • B v), v) = (u, v)
    rcases hp with hu | hv
    · rw [radBump_eq_zero hR hu]; simp
    · rw [radBump_eq_zero hRv_pos (hRv_le.trans hv)]; simp
  · intro t ⟨u, v⟩; rfl
  · intro t u
    change (u + t.1 • (-(radBump R u * radBump R_v 0) • B 0), (0 : Euc 2)) = (u, 0)
    simp
  · intro u v hu hv
    change (u + (1 : ℝ) • (-(radBump R u * radBump R_v v) • B v), v) = (u - B v, v)
    have hu2 : ‖u‖ ≤ R / 2 := hu.trans ((min_le_left _ _).trans (by linarith))
    have hv2 : ‖v‖ ≤ R_v / 2 := hv.trans (min_le_right _ _)
    rw [radBump_eq_one hR hu2, radBump_eq_one hRv_pos hv2]
    apply Prod.ext
    · simp [sub_eq_add_neg]
    · rfl

private lemma halfContraction_cutoff_lip
    (Δ : Euc 2 × Euc 2 → Euc 2 × Euc 2) (hΔ0 : Δ (0, 0) = (0, 0))
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hΔ_lip : ∀ p₁ p₂ : Euc 2 × Euc 2, ‖p₁‖ ≤ ρ → ‖p₂‖ ≤ ρ →
      ‖Δ p₁ - Δ p₂‖ ≤ (1 / 12 : ℝ) * ‖p₁ - p₂‖) :
    ∀ p₁ p₂ : Euc 2 × Euc 2,
      ‖(if ‖p₁‖ ≤ ρ then radBump ρ p₁ • Δ p₁ else 0) -
       (if ‖p₂‖ ≤ ρ then radBump ρ p₂ • Δ p₂ else 0)‖ ≤ (1 / 2 : ℝ) * ‖p₁ - p₂‖ := by
  have hΔ_norm : ∀ p : Euc 2 × Euc 2, ‖p‖ ≤ ρ → ‖Δ p‖ ≤ (1 / 12 : ℝ) * ρ := fun p hp => by
    have h1 := hΔ_lip p (0, 0) hp (by simp [hρ_pos.le])
    rw [hΔ0] at h1
    change ‖Δ p - 0‖ ≤ (1 / 12 : ℝ) * ‖p - 0‖ at h1
    rw [sub_zero, sub_zero] at h1
    have hnp : 0 ≤ ‖p‖ := norm_nonneg _
    nlinarith only [h1, hp, hnp]
  have hcancel : ∀ x : ℝ, ((2 / ρ) * x) * ((1 / 12 : ℝ) * ρ) = (1 / 6 : ℝ) * x := fun x => by
    have h2 : (2 / ρ) * ρ = 2 := div_mul_cancel₀ 2 hρ_pos.ne'
    calc ((2 / ρ) * x) * ((1 / 12 : ℝ) * ρ)
        = ((2 / ρ) * ρ) * (1 / 12 : ℝ) * x := by ring
      _ = 2 * (1 / 12 : ℝ) * x := by rw [h2]
      _ = (1 / 6 : ℝ) * x := by ring
  intro p₁ p₂
  by_cases h1 : ‖p₁‖ ≤ ρ <;> by_cases h2 : ‖p₂‖ ≤ ρ
  · rw [ite_eq_left h1, ite_eq_left h2]
    have hdecomp : radBump ρ p₁ • Δ p₁ - radBump ρ p₂ • Δ p₂ =
        (radBump ρ p₁ - radBump ρ p₂) • Δ p₁ + radBump ρ p₂ • (Δ p₁ - Δ p₂) := by
      rw [sub_smul, smul_sub]; abel
    rw [hdecomp]
    have ha : ‖(radBump ρ p₁ - radBump ρ p₂) • Δ p₁‖ ≤ (1 / 6 : ℝ) * ‖p₁ - p₂‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |radBump ρ p₁ - radBump ρ p₂| * ‖Δ p₁‖
          ≤ ((2 / ρ) * ‖p₁ - p₂‖) * ((1 / 12 : ℝ) * ρ) :=
            mul_le_mul (radBump_lip hρ_pos p₁ p₂) (hΔ_norm p₁ h1) (norm_nonneg _)
              (mul_nonneg (div_nonneg zero_le_two hρ_pos.le) (norm_nonneg _))
        _ = (1 / 6 : ℝ) * ‖p₁ - p₂‖ := hcancel _
    have hb : ‖radBump ρ p₂ • (Δ p₁ - Δ p₂)‖ ≤ (1 / 12 : ℝ) * ‖p₁ - p₂‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (radBump_nonneg ρ p₂)]
      calc radBump ρ p₂ * ‖Δ p₁ - Δ p₂‖
          ≤ 1 * ((1 / 12 : ℝ) * ‖p₁ - p₂‖) :=
            mul_le_mul (radBump_le_one ρ p₂) (hΔ_lip p₁ p₂ h1 h2) (norm_nonneg _) zero_le_one
        _ = (1 / 12 : ℝ) * ‖p₁ - p₂‖ := one_mul _
    have hnorm_p : 0 ≤ ‖p₁ - p₂‖ := norm_nonneg _
    exact (norm_add_le _ _).trans (by linarith only [ha, hb, hnorm_p])
  · rw [ite_eq_left h1, ite_eq_right h2, sub_zero, norm_smul, Real.norm_eq_abs]
    have hb2 : radBump ρ p₂ = 0 := radBump_eq_zero hρ_pos (le_of_not_ge h2)
    have hl : |radBump ρ p₁| ≤ (2 / ρ) * ‖p₁ - p₂‖ := by simpa [hb2] using radBump_lip hρ_pos p₁ p₂
    have hnorm_p : 0 ≤ ‖p₁ - p₂‖ := norm_nonneg _
    calc |radBump ρ p₁| * ‖Δ p₁‖
        ≤ ((2 / ρ) * ‖p₁ - p₂‖) * ((1 / 12 : ℝ) * ρ) :=
          mul_le_mul hl (hΔ_norm p₁ h1) (norm_nonneg _)
            (mul_nonneg (div_nonneg zero_le_two hρ_pos.le) (norm_nonneg _))
      _ = (1 / 6 : ℝ) * ‖p₁ - p₂‖ := hcancel _
      _ ≤ (1 / 2 : ℝ) * ‖p₁ - p₂‖ := by linarith only [hnorm_p]
  · rw [ite_eq_right h1, ite_eq_left h2, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs]
    have hb1 : radBump ρ p₁ = 0 := radBump_eq_zero hρ_pos (le_of_not_ge h1)
    have hl : |radBump ρ p₂| ≤ (2 / ρ) * ‖p₁ - p₂‖ := by
      have := radBump_lip hρ_pos p₁ p₂; rwa [hb1, zero_sub, abs_neg] at this
    have hnorm_p : 0 ≤ ‖p₁ - p₂‖ := norm_nonneg _
    calc |radBump ρ p₂| * ‖Δ p₂‖
        ≤ ((2 / ρ) * ‖p₁ - p₂‖) * ((1 / 12 : ℝ) * ρ) :=
          mul_le_mul hl (hΔ_norm p₂ h2) (norm_nonneg _)
            (mul_nonneg (div_nonneg zero_le_two hρ_pos.le) (norm_nonneg _))
      _ = (1 / 6 : ℝ) * ‖p₁ - p₂‖ := hcancel _
      _ ≤ (1 / 2 : ℝ) * ‖p₁ - p₂‖ := by linarith only [hnorm_p]
  · rw [ite_eq_right h1, ite_eq_right h2, sub_self, norm_zero]
    exact mul_nonneg (by norm_num) (norm_nonneg _)

private lemma localDiffeo_block_decomp_4d
    (Φ : Euc 2 × Euc 2 → Euc 2 × Euc 2)
    (L : (Euc 2 × Euc 2) ≃L[ℝ] (Euc 2 × Euc 2))
    (hΦ_strict : HasStrictFDerivAt Φ (L : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (0, 0))
    {r_T : ℝ} (hrT : 0 < r_T) (hΦ_T : ∀ x : Euc 2, ‖x‖ ≤ r_T → (Φ (x, 0)).2 = 0) :
    ∃ (A D : Euc 2 ≃L[ℝ] Euc 2) (B_lm : Euc 2 →L[ℝ] Euc 2),
      (∀ x y : Euc 2, L (x, y) = (A x + B_lm y, D y)) ∧
      HasStrictFDerivAt (fun x : Euc 2 => (Φ (x, 0)).1) (A : Euc 2 →L[ℝ] Euc 2) 0 := by
  let inl2 : Euc 2 →L[ℝ] Euc 2 × Euc 2 := ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)
  let inr2 : Euc 2 →L[ℝ] Euc 2 × Euc 2 := ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)
  let fst2 : Euc 2 × Euc 2 →L[ℝ] Euc 2 := ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)
  let snd2 : Euc 2 × Euc 2 →L[ℝ] Euc 2 := ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)
  let A_lm : Euc 2 →L[ℝ] Euc 2 := fst2.comp (L.toContinuousLinearMap.comp inl2)
  let B_lm : Euc 2 →L[ℝ] Euc 2 := fst2.comp (L.toContinuousLinearMap.comp inr2)
  let C_lm : Euc 2 →L[ℝ] Euc 2 := snd2.comp (L.toContinuousLinearMap.comp inl2)
  let D_lm : Euc 2 →L[ℝ] Euc 2 := snd2.comp (L.toContinuousLinearMap.comp inr2)
  have hC_zero : C_lm = 0 := by
    have hcomp_raw : HasStrictFDerivAt ((fun p : Euc 2 × Euc 2 => snd2 (Φ p)) ∘ inl2) C_lm 0 :=
      (snd2.hasStrictFDerivAt.comp (inl2 0) (by simpa [inl2] using hΦ_strict)).comp 0 inl2.hasStrictFDerivAt
    have hcomp : HasStrictFDerivAt (fun x : Euc 2 => (Φ (x, 0)).2) C_lm 0 := hcomp_raw
    have hev : (fun _ : Euc 2 => (0 : Euc 2)) =ᶠ[𝓝 (0 : Euc 2)] (fun x : Euc 2 => (Φ (x, 0)).2) :=
      Filter.eventually_of_mem (Metric.closedBall_mem_nhds (0 : Euc 2) hrT) fun x hx =>
        (hΦ_T x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)).symm
    have hzero : HasStrictFDerivAt (fun x : Euc 2 => (Φ (x, 0)).2) (0 : Euc 2 →L[ℝ] Euc 2) 0 :=
      (hasStrictFDerivAt_const (0 : Euc 2) (0 : Euc 2)).congr_of_eventuallyEq hev
    exact hcomp.hasFDerivAt.unique hzero.hasFDerivAt
  have hL_block : ∀ x y : Euc 2, L (x, y) = (A_lm x + B_lm y, D_lm y) := fun x y => by
    have hxy : (x, y) = inl2 x + inr2 y := by ext <;> simp [inl2, inr2]
    have hmap : L (x, y) = L (inl2 x) + L (inr2 y) := by conv_lhs => rw [hxy]; exact map_add L _ _
    apply Prod.ext
    · change (L (x, y)).1 = (L (inl2 x)).1 + (L (inr2 y)).1; rw [hmap]; rfl
    · have hC : (L (inl2 x)).2 = 0 := by change C_lm x = 0; rw [hC_zero]; rfl
      change (L (x, y)).2 = (L (inr2 y)).2; rw [hmap]; change (L (inl2 x)).2 + (L (inr2 y)).2 = _; rw [hC, zero_add]
  have hA_inj : Function.Injective A_lm := by
    intro x₁ x₂ hEq
    have hL : L (x₁, 0) = L (x₂, 0) := by
      rw [hL_block, hL_block, map_zero, map_zero, add_zero, add_zero, hEq]
    exact congrArg Prod.fst (L.injective hL)
  obtain ⟨A, hA_apply⟩ : ∃ A : Euc 2 ≃L[ℝ] Euc 2, ∀ x, A x = A_lm x :=
    ⟨(LinearEquiv.ofBijective A_lm.toLinearMap ⟨hA_inj, LinearMap.injective_iff_surjective.mp hA_inj⟩).toContinuousLinearEquiv,
      fun _ => rfl⟩
  have hA_clm : (A : Euc 2 →L[ℝ] Euc 2) = A_lm := ContinuousLinearMap.ext hA_apply
  have hD_surj : Function.Surjective D_lm := fun v => by
    obtain ⟨⟨x, y⟩, hxy⟩ := L.surjective (0, v)
    rw [hL_block] at hxy
    exact ⟨y, congrArg Prod.snd hxy⟩
  obtain ⟨D, hD_apply⟩ : ∃ D : Euc 2 ≃L[ℝ] Euc 2, ∀ y, D y = D_lm y :=
    ⟨(LinearEquiv.ofBijective D_lm.toLinearMap ⟨LinearMap.injective_iff_surjective.mpr hD_surj, hD_surj⟩).toContinuousLinearEquiv,
      fun _ => rfl⟩
  have hΦ1_strict : HasStrictFDerivAt (fun x : Euc 2 => (Φ (x, 0)).1) (A : Euc 2 →L[ℝ] Euc 2) 0 := by
    have hcomp_raw : HasStrictFDerivAt ((fun p : Euc 2 × Euc 2 => fst2 (Φ p)) ∘ inl2) A_lm 0 :=
      (fst2.hasStrictFDerivAt.comp (inl2 0) (by simpa [inl2] using hΦ_strict)).comp 0 inl2.hasStrictFDerivAt
    rw [hA_clm]; exact hcomp_raw
  exact ⟨A, D, B_lm, fun x y => by rw [hA_apply x, hD_apply y]; exact hL_block x y, hΦ1_strict⟩

private lemma strictFDeriv_zero_lip_of_normed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} (hf : HasStrictFDerivAt f (0 : E →L[ℝ] E) 0) :
    ∃ δ > 0, ∀ p₁ p₂ : E, ‖p₁‖ < δ → ‖p₂‖ < δ → ‖f p₁ - f p₂‖ ≤ (1 / 12 : ℝ) * ‖p₁ - p₂‖ := by
  have h0 : ∀ᶠ pq : E × E in 𝓝 (0 : E) ×ˢ 𝓝 (0 : E),
      ‖f pq.1 - f pq.2‖ ≤ (1 / 12 : ℝ) * ‖pq.1 - pq.2‖ := by
    rw [← nhds_prod_eq]
    have h := hf.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 12)
    filter_upwards [h] with pq hpq
    simpa only [zero_apply, sub_zero] using hpq
  obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.nhds_basis_ball.prod_self.eventually_iff).mp h0
  exact ⟨δ, hδ_pos, fun p₁ p₂ hp₁ hp₂ =>
    hδ (show (p₁, p₂) ∈ Metric.ball (0 : E) δ ×ˢ Metric.ball (0 : E) δ from
      ⟨mem_ball_zero_iff.mpr hp₁, mem_ball_zero_iff.mpr hp₂⟩)⟩

private lemma localDiffeo_inv_linear_error_lip_4d
    (Φ : Euc 2 × Euc 2 → Euc 2 × Euc 2)
    (hΦ0 : Φ (0, 0) = (0, 0))
    (L : (Euc 2 × Euc 2) ≃L[ℝ] (Euc 2 × Euc 2))
    (hΦ_strict : HasStrictFDerivAt Φ (L : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (0, 0))
    (A : Euc 2 ≃L[ℝ] Euc 2)
    (hΦ1_strict : HasStrictFDerivAt (fun x : Euc 2 => (Φ (x, 0)).1) (A : Euc 2 →L[ℝ] Euc 2) 0)
    {r_T : ℝ} (hrT : 0 < r_T) (hΦ_T : ∀ x : Euc 2, ‖x‖ ≤ r_T → (Φ (x, 0)).2 = 0) :
    ∃ (g : Euc 2 × Euc 2 → Euc 2 × Euc 2) (δ_lip δ_left δ_T : ℝ),
      0 < δ_lip ∧ 0 < δ_left ∧ 0 < δ_T ∧
      g (0, 0) = (0, 0) ∧
      (∀ p₁ p₂ : Euc 2 × Euc 2, ‖p₁‖ < δ_lip → ‖p₂‖ < δ_lip →
        ‖(L (g p₁) - p₁) - (L (g p₂) - p₂)‖ ≤ (1 / 12 : ℝ) * ‖p₁ - p₂‖) ∧
      (∀ q : Euc 2 × Euc 2, ‖q‖ < δ_left → g (Φ q) = q) ∧
      (∀ u : Euc 2, ‖u‖ < δ_T → (g (u, 0)).2 = 0) := by
  obtain ⟨g, hg_strict, hg0, hg_left⟩ :
      ∃ g : Euc 2 × Euc 2 → Euc 2 × Euc 2,
        HasStrictFDerivAt g (L.symm : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (0, 0) ∧
        g (0, 0) = (0, 0) ∧
        (∀ᶠ q in 𝓝 ((0, 0) : Euc 2 × Euc 2), g (Φ q) = q) :=
    ⟨hΦ_strict.localInverse Φ L (0, 0),
     by simpa [hΦ0] using hΦ_strict.to_localInverse,
     by simpa [hΦ0] using hΦ_strict.localInverse_apply_image (f := Φ) (f' := L) (a := (0, 0)),
     hΦ_strict.eventually_left_inverse⟩
  have hΦ1_0 : (Φ (0, 0)).1 = 0 := by rw [hΦ0]
  obtain ⟨g₁, hg1_cont, hg1_0, hg1_right⟩ :
      ∃ g₁ : Euc 2 → Euc 2,
        ContinuousAt g₁ 0 ∧ g₁ 0 = 0 ∧ (∀ᶠ u in 𝓝 (0 : Euc 2), (Φ (g₁ u, 0)).1 = u) :=
    ⟨hΦ1_strict.localInverse (fun x => (Φ (x, 0)).1) A 0,
     by have h := hΦ1_strict.to_localInverse; rw [hΦ1_0] at h; exact h.continuousAt,
     by simpa [hΦ1_0] using hΦ1_strict.localInverse_apply_image,
     by simpa [hΦ1_0] using hΦ1_strict.eventually_right_inverse⟩
  have hΔ_strict : HasStrictFDerivAt (fun p => L (g p) - p)
      (0 : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (0 : Euc 2 × Euc 2) := by
    have h1 : HasStrictFDerivAt (fun p => L (g p))
        (L.toContinuousLinearMap.comp L.symm.toContinuousLinearMap) (0, 0) :=
      L.hasStrictFDerivAt.comp ((0, 0) : Euc 2 × Euc 2) hg_strict
    have h2 : L.toContinuousLinearMap.comp L.symm.toContinuousLinearMap -
        ContinuousLinearMap.id ℝ (Euc 2 × Euc 2) = 0 := by
      ext p <;> simp
    have hsub : HasStrictFDerivAt (fun p => L (g p) - p)
        (L.toContinuousLinearMap.comp L.symm.toContinuousLinearMap -
          ContinuousLinearMap.id ℝ (Euc 2 × Euc 2)) (0, 0) :=
      h1.sub (hasStrictFDerivAt_id ((0, 0) : Euc 2 × Euc 2))
    rw [h2] at hsub
    exact hsub
  obtain ⟨δ_lip, hδlip_pos, hδlip⟩ := strictFDeriv_zero_lip_of_normed hΔ_strict
  obtain ⟨δ_left, hδleft_pos, hδleft⟩ := Metric.eventually_nhds_iff.mp hg_left
  obtain ⟨δ_g1r, hδg1r_pos, hδg1r⟩ := Metric.eventually_nhds_iff.mp hg1_right
  obtain ⟨δ_g1c, hδg1c_pos, hδg1c⟩ := Metric.continuousAt_iff.mp hg1_cont (min r_T δ_left) (lt_min hrT hδleft_pos)
  refine ⟨g, δ_lip, δ_left, min δ_g1r δ_g1c, hδlip_pos, hδleft_pos, lt_min hδg1r_pos hδg1c_pos, hg0,
    hδlip, fun q hq => ?_, fun u hu => ?_⟩
  · exact hδleft (by rw [show ((0, 0) : Euc 2 × Euc 2) = 0 from rfl, dist_zero_right]; exact hq)
  · have hu_g1r : dist u 0 < δ_g1r := by rw [dist_zero_right]; exact lt_of_lt_of_le hu (min_le_left _ _)
    have hu_g1c : dist u 0 < δ_g1c := by rw [dist_zero_right]; exact lt_of_lt_of_le hu (min_le_right _ _)
    have hg1_small : ‖g₁ u‖ < min r_T δ_left := by simpa [dist_eq_norm, hg1_0] using hδg1c hu_g1c
    have hΦ_eq : Φ (g₁ u, 0) = (u, 0) :=
      Prod.ext (hδg1r hu_g1r) (hΦ_T (g₁ u) (le_of_lt (lt_of_lt_of_le hg1_small (min_le_left _ _))))
    have hpair_lt : dist (g₁ u, (0 : Euc 2)) (0, 0) < δ_left := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_zero_right]
      exact lt_of_lt_of_le hg1_small (min_le_right _ _)
    have hg_eq : g (u, 0) = (g₁ u, 0) := by rw [← hΦ_eq]; exact hδleft hpair_lt
    rw [hg_eq]

/-- **Compactly Supported Local Banach Linearization Isotopy on `Euc 2 × Euc 2`
(`exists_compact_banach_linearize_isotopy_4d`)**:
Given a local diffeomorphism `Φ : Euc 2 × Euc 2 → Euc 2 × Euc 2` with `Φ (0, 0) = (0, 0)`, strict
invertible derivative `L`, and `(Φ (x, 0)).2 = 0` near `0`, extracts the block upper-triangular
decomposition `L (x, y) = (A x + B y, D y)` with `A, D ∈ GL(2)` and builds a compactly supported
`H_lin : GlobalIsotopy (Euc 2 × Euc 2)` (supported inside `{‖u‖ < R ∧ ‖v‖ < R}`) fixing `(0, 0)`,
preserving `{p.2 = 0}` setwise, and satisfying `H_lin.homeo 1 (Φ (x, y)) = (A x + B y, D y)` on
`{‖x‖ ≤ r_lin ∧ ‖y‖ ≤ r_lin}`! -/
theorem exists_compact_banach_linearize_isotopy_4d
    (Φ : Euc 2 × Euc 2 → Euc 2 × Euc 2)
    (hΦ0 : Φ (0, 0) = (0, 0))
    (L : (Euc 2 × Euc 2) ≃L[ℝ] (Euc 2 × Euc 2))
    (hΦ_strict : HasStrictFDerivAt Φ (L : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (0, 0))
    {r_T : ℝ} (hrT : 0 < r_T) (hΦ_T : ∀ x : Euc 2, ‖x‖ ≤ r_T → (Φ (x, 0)).2 = 0)
    {R : ℝ} (hR : 0 < R) :
    ∃ (H_lin : GlobalIsotopy (Euc 2 × Euc 2)) (A D : Euc 2 ≃L[ℝ] Euc 2)
      (B : Euc 2 →L[ℝ] Euc 2) (r_lin : ℝ),
      0 < r_lin ∧
      (∀ t (p : Euc 2 × Euc 2), (R ≤ ‖p.1‖ ∨ R ≤ ‖p.2‖) → H_lin.homeo t p = p) ∧
      (∀ t (p : Euc 2 × Euc 2), (H_lin.homeo t p).2 = 0 ↔ p.2 = 0) ∧
      (∀ t, H_lin.homeo t (0, 0) = (0, 0)) ∧
      (∀ (x y : Euc 2), ‖x‖ ≤ r_lin → ‖y‖ ≤ r_lin →
        H_lin.homeo 1 (Φ (x, y)) = (A x + B y, D y)) := by
  obtain ⟨A, D, B_lm, hL_block, hΦ1_strict⟩ := localDiffeo_block_decomp_4d Φ L hΦ_strict hrT hΦ_T
  obtain ⟨g, δ_lip, δ_left, δ_T, hδlip_pos, hδleft_pos, hδT_pos, hg0, hg_lip, hg_left, hg_T⟩ :=
    localDiffeo_inv_linear_error_lip_4d Φ hΦ0 L hΦ_strict A hΦ1_strict hrT hΦ_T
  obtain ⟨Δ, hΔ_def⟩ : ∃ Δ : Euc 2 × Euc 2 → Euc 2 × Euc 2, ∀ p, Δ p = L (g p) - p :=
    ⟨fun p => L (g p) - p, fun _ => rfl⟩
  have hΔ0 : Δ (0, 0) = (0, 0) := by
    rw [hΔ_def, hg0]; change L 0 - 0 = 0; rw [map_zero, sub_self]
  let ρ : ℝ := min (R / 2) (min (δ_lip / 2) (δ_T / 2))
  have hρ_pos : 0 < ρ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hρ_lt_R : ρ < R := lt_of_le_of_lt (min_le_left _ _) (by linarith only [hR])
  have hρ_lt_lip : ρ < δ_lip := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith only [hδlip_pos])
  have hρ_lt_T : ρ < δ_T := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith only [hδT_pos])
  have hΔ_lip_on : ∀ p₁ p₂ : Euc 2 × Euc 2, ‖p₁‖ ≤ ρ → ‖p₂‖ ≤ ρ →
      ‖Δ p₁ - Δ p₂‖ ≤ (1 / 12 : ℝ) * ‖p₁ - p₂‖ := fun p₁ p₂ hp₁ hp₂ => by
    rw [hΔ_def p₁, hΔ_def p₂]
    exact hg_lip p₁ p₂ (hp₁.trans_lt hρ_lt_lip) (hp₂.trans_lt hρ_lt_lip)
  let ψ : Euc 2 × Euc 2 → Euc 2 × Euc 2 := fun p => if ‖p‖ ≤ ρ then radBump ρ p • Δ p else 0
  have hψ_lip : ∀ p₁ p₂ : Euc 2 × Euc 2, ‖ψ p₁ - ψ p₂‖ ≤ (1 / 2 : ℝ) * ‖p₁ - p₂‖ :=
    halfContraction_cutoff_lip Δ hΔ0 hρ_pos hΔ_lip_on
  have hψ_snd_zero : ∀ u : Euc 2, (ψ (u, 0)).2 = 0 := fun u => by
    dsimp only [ψ]
    split_ifs with hu
    · have hu_le : ‖u‖ ≤ ρ := by simpa [Prod.norm_def] using hu
      have hg2 : (g (u, 0)).2 = 0 := hg_T u (hu_le.trans_lt hρ_lt_T)
      have hL2 : (L (g (u, 0))).2 = 0 := by
        have hEq : g (u, 0) = ((g (u, 0)).1, 0) := Prod.ext rfl hg2
        rw [hEq, hL_block]; exact map_zero D
      change radBump ρ (u, 0) • (Δ (u, 0)).2 = 0
      rw [hΔ_def]
      change radBump ρ (u, 0) • ((L (g (u, 0))).2 - (0 : Euc 2)) = 0
      rw [hL2, sub_self, smul_zero]
    · rfl
  obtain ⟨δ_Φ, hδΦ_pos, hδΦ⟩ := Metric.continuousAt_iff.mp hΦ_strict.continuousAt (ρ / 2) (by positivity)
  let r_lin : ℝ := min (δ_Φ / 2) (δ_left / 2)
  have hrlin_pos : 0 < r_lin := lt_min (by positivity) (by positivity)
  obtain ⟨H_lin, hHlin_apply⟩ :
      ∃ H_lin : GlobalIsotopy (Euc 2 × Euc 2), ∀ t p, H_lin.homeo t p = p + t.1 • ψ p :=
    ⟨globalIsotopyOfHalfContractionProd ψ hψ_lip, globalIsotopyOfHalfContractionProd_apply ψ hψ_lip⟩
  have hHlin_out : ∀ t (p : Euc 2 × Euc 2), (R ≤ ‖p.1‖ ∨ R ≤ ‖p.2‖) → H_lin.homeo t p = p := by
    intro t p hp
    have hρ_le : ρ < ‖p‖ := by
      rcases hp with h1 | h2
      · exact hρ_lt_R.trans_le (h1.trans (le_max_left _ _))
      · exact hρ_lt_R.trans_le (h2.trans (le_max_right _ _))
    rw [hHlin_apply]
    dsimp only [ψ]; rw [ite_eq_right (not_le.mpr hρ_le), smul_zero, add_zero]
  have hHlin_T : ∀ t (p : Euc 2 × Euc 2), (H_lin.homeo t p).2 = 0 ↔ p.2 = 0 := by
    intro t p
    constructor
    · intro h0
      let ψ₁ : Euc 2 → Euc 2 := fun u => (ψ (u, 0)).1
      have hψ1_lip : ∀ u₁ u₂ : Euc 2, ‖ψ₁ u₁ - ψ₁ u₂‖ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖ := fun u₁ u₂ => by
        have h1 := hψ_lip (u₁, 0) (u₂, 0)
        have h2 : ‖((u₁, (0 : Euc 2)) : Euc 2 × Euc 2) - (u₂, 0)‖ = ‖u₁ - u₂‖ := by
          simp [Prod.norm_def]
        exact (le_max_left _ _).trans (h1.trans_eq (by rw [h2]))
      obtain ⟨H₁, hH1_apply⟩ :
          ∃ H₁ : GlobalIsotopy (Euc 2), ∀ s u, H₁.homeo s u = u + s.1 • ψ₁ u :=
        ⟨globalIsotopyOfHalfContraction ψ₁ hψ1_lip, fun _ _ => rfl⟩
      let u := (H₁.homeo t).symm (H_lin.homeo t p).1
      have hu_eq : H_lin.homeo t (u, 0) = H_lin.homeo t p := by
        apply Prod.ext
        · rw [hHlin_apply]
          change u + t.1 • ψ₁ u = (H_lin.homeo t p).1
          rw [← hH1_apply]
          exact (H₁.homeo t).apply_symm_apply (H_lin.homeo t p).1
        · rw [hHlin_apply]
          change (0 : Euc 2) + t.1 • (ψ (u, 0)).2 = (H_lin.homeo t p).2
          rw [hψ_snd_zero u, smul_zero, add_zero, h0]
      have hp_eq : (u, 0) = p := (H_lin.homeo t).injective hu_eq
      exact (congrArg Prod.snd hp_eq).symm
    · intro h0
      have hp : p = (p.1, 0) := Prod.ext rfl h0
      rw [hp, hHlin_apply]
      change (0 : Euc 2) + t.1 • (ψ (p.1, 0)).2 = 0
      rw [hψ_snd_zero p.1, smul_zero, add_zero]
  have hHlin_zero : ∀ t, H_lin.homeo t (0, 0) = (0, 0) := by
    intro t
    rw [hHlin_apply]
    have hψ0 : ψ (0, 0) = (0, 0) := by
      dsimp only [ψ]
      have h0 : ‖((0, 0) : Euc 2 × Euc 2)‖ = 0 := by simp [Prod.norm_def]
      rw [h0, ite_eq_left hρ_pos.le, hΔ0]
      exact Prod.ext (smul_zero _) (smul_zero _)
    rw [hψ0]
    exact Prod.ext (by simp) (by simp)
  have hHlin_act : ∀ (x y : Euc 2), ‖x‖ ≤ r_lin → ‖y‖ ≤ r_lin →
      H_lin.homeo 1 (Φ (x, y)) = (A x + B_lm y, D y) := by
    intro x y hx hy
    have hxy_norm : ‖(x, y)‖ ≤ r_lin := max_le hx hy
    have hr_Φ : r_lin < δ_Φ := lt_of_le_of_lt (min_le_left _ _) (by linarith only [hδΦ_pos])
    have hr_left : r_lin < δ_left := lt_of_le_of_lt (min_le_right _ _) (by linarith only [hδleft_pos])
    have hΦ_small : ‖Φ (x, y)‖ ≤ ρ / 2 := by
      have hdist : dist (x, y) (0, 0) < δ_Φ := by
        rw [show ((0, 0) : Euc 2 × Euc 2) = 0 from rfl, dist_zero_right]; exact hxy_norm.trans_lt hr_Φ
      have h1 := hδΦ hdist
      rw [hΦ0, show ((0, 0) : Euc 2 × Euc 2) = 0 from rfl, dist_zero_right] at h1
      exact le_of_lt h1
    have hgΦ : g (Φ (x, y)) = (x, y) := hg_left (x, y) (hxy_norm.trans_lt hr_left)
    rw [hHlin_apply]
    change Φ (x, y) + (1 : ℝ) • ψ (Φ (x, y)) = (A x + B_lm y, D y)
    dsimp only [ψ]
    rw [ite_eq_left (hΦ_small.trans (by linarith only [hρ_pos])), radBump_eq_one hρ_pos hΦ_small, one_smul, one_smul]
    rw [hΔ_def, hgΦ, add_sub_cancel, hL_block x y]
  exact ⟨H_lin, A, D, B_lm, r_lin, hrlin_pos, hHlin_out, hHlin_T, hHlin_zero, hHlin_act⟩

/-- **Compactly Supported Local `C¹` Diffeomorphism Alignment Isotopy on `Euc 2 × Euc 2`
(`exists_compact_local_diffeo_align_isotopy_4d`)**:
Given ANY local diffeomorphism `Φ : Euc 2 × Euc 2 → Euc 2 × Euc 2` with `Φ (0, 0) = (0, 0)`,
strict invertible derivative `L : (Euc 2 × Euc 2) ≃L[ℝ] (Euc 2 × Euc 2)` at `(0, 0)`, and
`(Φ (x, 0)).2 = 0` near `0` (already straightened on `T = {v = 0}`!), constructs a compactly
supported `H : GlobalIsotopy (Euc 2 × Euc 2)` (supported inside `{‖u‖ < R ∧ ‖v‖ < R}`), `r₀ > 0`,
and `sx sy : Bool` such that:
1. `H` fixes `{R ≤ ‖p.1‖ ∨ R ≤ ‖p.2‖}` pointwise at all times `t`,
2. `H` fixes `(0, 0)` pointwise and preserves `{p.2 = 0}` (`T`) **SETWISE** at all times `t`,
3. On `{‖x‖ ≤ r₀ ∧ ‖y‖ ≤ r₀}`, **`H.homeo 1 (Φ (x, y)) = (diagSign2 sx x, diagSign2 sy y)`**! -/
theorem exists_compact_local_diffeo_align_isotopy_4d
    (Φ : Euc 2 × Euc 2 → Euc 2 × Euc 2)
    (hΦ0 : Φ (0, 0) = (0, 0))
    (L : (Euc 2 × Euc 2) ≃L[ℝ] (Euc 2 × Euc 2))
    (hΦ_strict : HasStrictFDerivAt Φ (L : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) (0, 0))
    {r_T : ℝ} (hrT : 0 < r_T) (hΦ_T : ∀ x : Euc 2, ‖x‖ ≤ r_T → (Φ (x, 0)).2 = 0)
    {R : ℝ} (hR : 0 < R) :
    ∃ (H : GlobalIsotopy (Euc 2 × Euc 2)) (r₀ : ℝ) (sx sy : Bool),
      0 < r₀ ∧ r₀ ≤ R / 4 ∧
      (∀ t (p : Euc 2 × Euc 2), (R ≤ ‖p.1‖ ∨ R ≤ ‖p.2‖) → H.homeo t p = p) ∧
      (∀ t (p : Euc 2 × Euc 2), (H.homeo t p).2 = 0 ↔ p.2 = 0) ∧
      (∀ t, H.homeo t (0, 0) = (0, 0)) ∧
      (∀ (x y : Euc 2), ‖x‖ ≤ r₀ → ‖y‖ ≤ r₀ →
        H.homeo 1 (Φ (x, y)) = (diagSign2 sx x, diagSign2 sy y)) := by
  obtain ⟨H_lin, A, D, B_lm, r_lin, hrlin_pos, hHlin_out, hHlin_T, hHlin_zero, hHlin_act⟩ :=
    exists_compact_banach_linearize_isotopy_4d Φ hΦ0 L hΦ_strict hrT hΦ_T hR
  obtain ⟨H_sh, r_sh, hrsh_pos, _, hHsh_out, hHsh_snd, hHsh_T, hHsh_act⟩ :=
    exists_compact_block_shear_isotopy_4d (B_lm.comp D.symm.toContinuousLinearMap) hR
  obtain ⟨H_A, r_A, sx, hrA_pos, _, hHA_out, hHA_snd, hHA_zero, hHA_act⟩ :=
    exists_compact_gl2_first_isotopy A hR
  obtain ⟨H_D, r_D, sy, hrD_pos, _, hHD_out, hHD_fst, hHD_zero, hHD_act⟩ :=
    exists_compact_gl2_second_isotopy D hR
  let H : GlobalIsotopy (Euc 2 × Euc 2) := H_D.comp (H_A.comp (H_sh.comp H_lin))
  let M_L : ℝ := max (‖A.toContinuousLinearMap‖ + ‖B_lm‖ + ‖D.toContinuousLinearMap‖ + 1) 1
  have hML_pos : 0 < M_L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let r₀ : ℝ := min (R / 4) (min r_lin (min (r_sh / (2 * M_L)) (min (r_A / (2 * M_L)) (r_D / (2 * M_L)))))
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (lt_min hrlin_pos
    (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  refine ⟨H, r₀, sx, sy, hr₀_pos, min_le_left _ _, ?_, ?_, ?_, ?_⟩
  · intro t p hp
    simp only [H, GlobalIsotopy.comp_apply]
    rw [hHlin_out t p hp, hHsh_out t p hp, hHA_out t p hp, hHD_out t p hp]
  · intro t p
    simp only [H, GlobalIsotopy.comp_apply]
    have hHD_T : ∀ q : Euc 2 × Euc 2, (H_D.homeo t q).2 = 0 ↔ q.2 = 0 := fun q => by
      constructor
      · intro h0
        have heq : H_D.homeo t q = H_D.homeo t (q.1, 0) := by
          rw [hHD_zero t q.1]; exact Prod.ext (hHD_fst t q) h0
        exact congrArg Prod.snd ((H_D.homeo t).injective heq)
      · intro h0
        have hq : q = (q.1, 0) := Prod.ext rfl h0
        rw [hq, hHD_zero t q.1]
    rw [hHD_T, hHA_snd, hHsh_snd, hHlin_T]
  · intro t
    simp only [H, GlobalIsotopy.comp_apply, hHlin_zero, hHsh_T, hHA_zero, hHD_zero]
  · intro x y hx hy
    have hML1 : 1 ≤ M_L := le_max_right _ _
    have hML_sum : ‖A.toContinuousLinearMap‖ + ‖B_lm‖ + ‖D.toContinuousLinearMap‖ ≤ M_L := by
      have hle := le_max_left (‖A.toContinuousLinearMap‖ + ‖B_lm‖ + ‖D.toContinuousLinearMap‖ + 1) 1
      dsimp only [M_L]; linarith only [hle]
    have hr_lin_le : r₀ ≤ r_lin := (min_le_right _ _).trans (min_le_left _ _)
    have hr_sh : M_L * r₀ ≤ r_sh / 2 := by
      have h1 : r₀ ≤ r_sh / (2 * M_L) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M_L)).mp h1
      linarith only [h2]
    have hr_A : M_L * r₀ ≤ r_A / 2 := by
      have h1 : r₀ ≤ r_A / (2 * M_L) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M_L)).mp h1
      linarith only [h2]
    have hr_D : M_L * r₀ ≤ r_D / 2 := by
      have h1 : r₀ ≤ r_D / (2 * M_L) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M_L)).mp h1
      linarith only [h2]
    have h1_eq : H_lin.homeo 1 (Φ (x, y)) = (A x + B_lm y, D y) :=
      hHlin_act x y (hx.trans hr_lin_le) (hy.trans hr_lin_le)
    have hAxBy_norm : ‖A x + B_lm y‖ ≤ r_sh := by
      have h1 : ‖A x‖ ≤ ‖A.toContinuousLinearMap‖ * r₀ :=
        (A.toContinuousLinearMap.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
      have h2 : ‖B_lm y‖ ≤ ‖B_lm‖ * r₀ :=
        (B_lm.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
      have h3 : ‖A x + B_lm y‖ ≤ (‖A.toContinuousLinearMap‖ + ‖B_lm‖) * r₀ :=
        (norm_add_le _ _).trans (by linarith only [h1, h2])
      have hDnn : 0 ≤ ‖D.toContinuousLinearMap‖ := norm_nonneg _
      nlinarith only [h3, hML_sum, hr_sh, hr₀_pos, hDnn, hrsh_pos]
    have hDy_rsh : ‖D y‖ ≤ r_sh := by
      have h1 : ‖D y‖ ≤ ‖D.toContinuousLinearMap‖ * r₀ :=
        (D.toContinuousLinearMap.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
      have hAnn : 0 ≤ ‖A.toContinuousLinearMap‖ := norm_nonneg _
      have hBnn : 0 ≤ ‖B_lm‖ := norm_nonneg _
      nlinarith only [h1, hML_sum, hr_sh, hr₀_pos, hAnn, hBnn, hrsh_pos]
    have h2_eq : H_sh.homeo 1 (A x + B_lm y, D y) = (A x, D y) := by
      rw [hHsh_act (A x + B_lm y) (D y) hAxBy_norm hDy_rsh]
      apply Prod.ext
      · change (A x + B_lm y) - B_lm (D.symm (D y)) = A x
        rw [D.symm_apply_apply]; abel
      · rfl
    have hx_rA : ‖x‖ ≤ r_A := by nlinarith only [hx, hML1, hr_A, hr₀_pos, hrA_pos]
    have hDy_rA : ‖D y‖ ≤ r_A := by
      have h1 : ‖D y‖ ≤ ‖D.toContinuousLinearMap‖ * r₀ :=
        (D.toContinuousLinearMap.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
      have hAnn : 0 ≤ ‖A.toContinuousLinearMap‖ := norm_nonneg _
      have hBnn : 0 ≤ ‖B_lm‖ := norm_nonneg _
      nlinarith only [h1, hML_sum, hr_A, hr₀_pos, hAnn, hBnn, hrA_pos]
    have h3_eq : H_A.homeo 1 (A x, D y) = (diagSign2 sx x, D y) := hHA_act x (D y) hx_rA hDy_rA
    have hsx_rD : ‖diagSign2 sx x‖ ≤ r_D := by
      rw [norm_diagSign2]; nlinarith only [hx, hML1, hr_D, hr₀_pos, hrD_pos]
    have hy_rD : ‖y‖ ≤ r_D := by nlinarith only [hy, hML1, hr_D, hr₀_pos, hrD_pos]
    have h4_eq : H_D.homeo 1 (diagSign2 sx x, D y) = (diagSign2 sx x, diagSign2 sy y) :=
      hHD_act (diagSign2 sx x) y hsx_rD hy_rD
    simp only [H, GlobalIsotopy.comp_apply]
    rw [h1_eq, h2_eq, h3_eq, h4_eq]

end Part3AStep5LocalAlignmentIsotopies

end Poincare4DModern.Outer